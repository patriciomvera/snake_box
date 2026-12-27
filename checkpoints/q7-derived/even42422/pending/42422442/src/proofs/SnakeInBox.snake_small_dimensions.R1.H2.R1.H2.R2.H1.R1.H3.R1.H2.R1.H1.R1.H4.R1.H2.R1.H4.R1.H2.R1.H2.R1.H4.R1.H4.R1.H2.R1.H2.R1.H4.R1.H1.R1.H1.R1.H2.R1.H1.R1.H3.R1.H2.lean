import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s33660 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 57349) (lf 57349)) (node (lf 7046897705) (lf 117660831416406) (lf 7046897705) (lf 7046897705)) (node (lf 48933166964745) (lf 8264916056523206393896) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040927463) (lf 140754334629998) (lf 16040927463) (lf 16040927463))) (node (node (lf 9740205152083120300036) (lf 3178857) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 3020234769) (lf 7379517363785671557136) (lf 3020234769) (lf 3020234769)) (node (lf 53331750395921) (lf 1008900882584829996) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826572574827) (lf 738672807629848598) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 96217938911367) (lf 11543273516) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802102669463) (lf 112161729380396) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348821) (lf 954873080487510088) (lf 53332287348821) (lf 53332287348821)) (node (lf 1103514964915290292) (lf 17180524614) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1810573) (lf 954870334929666092) (lf 1810573) (lf 1810573)) (node (lf 4228309023) (lf 139651667968076) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 137998776270870) (lf 1843297) (lf 1843297)) (lf 9445881521099733975230))) (node (node (node (lf 1138823) (lf 3227973) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 98965710602256) (lf 3154485291) (lf 3154485291)) (node (lf 127557845983428) (lf 7379517376979811090472) (lf 127557845983428) (lf 127557845983428)) (node (lf 132506789404873) (lf 828737103596027912) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2885804043) (lf 3277175) (lf 2885804043) (lf 2885804043)) (node (lf 12282405043) (lf 7822338300747308433424) (lf 12282405043) (lf 12282405043)) (node (lf 16309182611) (lf 963865986091106350) (lf 16309182611) (lf 16309182611)) (node (lf 16040943791) (lf 90165322760228) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956877) (lf 14228676692) (lf 9731956877) (lf 9731956877)) (node (lf 66524816023605) (lf 131953073193006) (lf 66524816023605) (lf 66524816023605)) (node (lf 119311374647496) (lf 9371954913417183887446) (lf 119311374647496) (lf 119311374647496)) (node (lf 140204310421719) (lf 1071986461069115472) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12953313425) (lf 900827139937992756) (lf 12953313425) (lf 12953313425)) (node (lf 4362592313) (lf 16107110512) (lf 4362592313) (lf 4362592313)) (node (lf 827459) (lf 1130511270958104632) (lf 827459) (lf 827459)) (lf 3326211))) (node (node (node (lf 4630683653) (lf 3211601) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125901) (lf 7084261372214724771856) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 918826691282436136) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 1062924286098538504) (lf 16040960235) (lf 16040960235))) (node (node (lf 11610988683) (lf 3383707) (lf 11610988683) (lf 11610988683)) (node (lf 93091568007182266614972436) (lf 94568603549726) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 134705007239381) (lf 8265096207105371308084) (lf 134705007239381) (lf 134705007239381)) (node (lf 141303419363561) (lf 1044936275599687736) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10182981059645083369476) (lf 878297595452440606) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 516123) (lf 109963377180726) (lf 516123) (lf 516123)) (node (lf 2056403) (lf 140754333794312) (lf 2056403) (lf 2056403)) (node (lf 66528440295513) (lf 1153056760375722092) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 88255274414894044026257412) (lf 954870336271843392) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734412161093) (lf 7379472335485979164702) (lf 46734412161093) (lf 46734412161093)) (node (lf 1089999768121016514) (lf 1130537660042870852) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3211535))) (node (node (node (lf 1543626759) (lf 3440987) (lf 1543626759) (lf 1543626759)) (node (lf 131403384971407) (lf 8855211853688846254096) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062962225558880396) (lf 7896071249239915102252) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68726792233005) (lf 972854491232206860) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 25840603766799) (lf 918841536031588368) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002857885867424759956) (lf 98967321215016) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426781003799) (lf 954868682440998976) (lf 65426781003799) (lf 65426781003799)) (node (lf 16309182643) (lf 1098986069003124804) (lf 16309182643) (lf 16309182643))) (node (node (lf 118208171532435) (lf 86869472206878) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389140541) (lf 12885917760) (lf 8389140541) (lf 8389140541)) (node (lf 1826911) (lf 1130493675953225742) (lf 1826911) (lf 1826911)) (lf 14020088513050675347548)) (node (node (lf 12282355847) (lf 112163273244748) (lf 12282355847) (lf 12282355847)) (node (lf 8412634141899923931268) (lf 954849990743326750) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 138005219033168) (lf 15638241445) (lf 15638241445)) (lf 3522847)))) (node (node (node (node (lf 90119) (lf 3359035) (lf 90119) (lf 90119)) (node (lf 12416524453) (lf 123158389555296) (lf 12416524453) (lf 12416524453)) (node (lf 44535120437257) (lf 7084333443002902364200) (lf 44535120437257) (lf 44535120437257)) (node (lf 1958119) (lf 5239505895649074839560) (lf 1958119) (lf 1958119))) (node (node (lf 92918464454789) (lf 3342697) (lf 92918464454789) (lf 92918464454789)) (node (lf 7583670289) (lf 819734305340571664) (lf 7583670289) (lf 7583670289)) (node (lf 62127843385361) (lf 7527091332868290822190) (lf 62127843385361) (lf 62127843385361)) (node (lf 13503521126143666995246) (lf 1062931982679932950) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 6420178585566483398790) (lf 13087653934) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12819292311) (lf 131952938975276) (lf 12819292311) (lf 12819292311)) (node (lf 66526426882121) (lf 954875279510765644) (lf 66526426882121) (lf 66526426882121)) (node (lf 69827109511271) (lf 1108015258624950342) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 10551816850382935736334) (lf 107213927415852) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523341855) (lf 14228062292) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457315920) (lf 1130504672546062372) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 141304358904001))) (node (node (node (lf 1597579) (lf 3211591) (lf 1597579) (lf 1597579)) (node (lf 15772000427) (lf 112159850332176) (lf 15772000427) (lf 15772000427)) (node (lf 127557845983368) (lf 7527172394363048755240) (lf 127557845983368) (lf 127557845983368)) (node (lf 132506789388457) (lf 882780298453483528) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13624254603) (lf 3449251) (lf 13624254603) (lf 13624254603)) (node (lf 16308953267) (lf 918813497142902800) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610181) (lf 7084369478396991160372) (lf 64327403610181) (lf 64327403610181)) (node (lf 17114718383) (lf 1071946878650286116) (lf 17114718383) (lf 17114718383))) (node (node (lf 1204243) (lf 15033983072) (lf 1204243) (lf 1204243)) (node (lf 11511308769138242404392) (lf 100067638165556) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 761939) (lf 123153624793184) (lf 761939) (lf 761939)) (node (lf 140204310323383) (lf 140753863868496) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1843393) (lf 954870335466537012) (lf 1843393) (lf 1843393)) (node (lf 141300197728441) (lf 17046683768) (lf 141300197728441) (lf 141300197728441)) (node (lf 942147) (lf 1130531062167699512) (lf 942147) (lf 942147)) (lf 3547567))) (node (node (node (lf 11074084997) (lf 3391829) (lf 11074084997) (lf 11074084997)) (node (lf 130304812884109) (lf 711647914015047696) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928820162573) (lf 8855446054063609479208) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 8560262102494514708488) (lf 16040943787) (lf 16040943787))) (node (node (lf 95117487743109) (lf 3539327) (lf 95117487743109) (lf 95117487743109)) (node (lf 99517816152213) (lf 105563719991326) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510330671253) (lf 7527136373262611120182) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507124990184) (lf 140749837041720) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12147925125) (lf 878301993499017246) (lf 12147925125) (lf 12147925125)) (node (lf 1548467) (lf 123157516910646) (lf 1548467) (lf 1548467)) (node (lf 6510321749) (lf 1130504670935449612) (lf 6510321749) (lf 6510321749)) (lf 66528306077753)) (node (node (lf 99517145063557) (lf 107215269625920) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926681115941660810297348) (lf 7379481342685233922078) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 138003205521478) (lf 7047258181) (lf 7047258181)) (lf 3195157))) (node (node (node (lf 10134560903) (lf 3375457) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664260750) (lf 7084333429808762830864) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16040681615) (lf 8265042159511796252716) (lf 16040681615) (lf 16040681615)) (node (lf 130307900154029) (lf 9076861010750892507148) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9961448981879765196810) (lf 963877532305375248) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1499191) (lf 116559507521576) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 9371909865326282195008) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329415221) (lf 1062957271447371844) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 118209782210711) (lf 878296496611885096) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559221) (lf 117661166649416) (lf 12953559221) (lf 12953559221)) (node (lf 8523604055) (lf 1130504671472320532) (lf 8523604055) (lf 8523604055)) (lf 114852565098911132447113276)) (node (node (lf 126456052433064) (lf 1008922877850550356) (lf 126456052433064) (lf 126456052433064)) (node (lf 12027664485213765386246) (lf 1008893186003435550) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443547845) (lf 1130537661385048152) (lf 16443547845) (lf 16443547845)) (lf 3309861)))) (node (node (node (node (lf 286731) (lf 3375425) (lf 286731) (lf 286731)) (node (lf 15637881001) (lf 131954482577520) (lf 15637881001) (lf 15637881001)) (node (lf 57730333810761) (lf 783718702192640040) (lf 57730333810761) (lf 57730333810761)) (node (lf 66528037642281) (lf 1152998479547695112) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 756683911430455428) (lf 3244399) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7583834129) (lf 864770301345923088) (lf 7583834129) (lf 7583834129)) (node (lf 12396716465226405969936) (lf 8265006131814288850990) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507192090799) (lf 9076861016248450646038) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1140973577) (lf 12885450816) (lf 1140973577) (lf 1140973577)) (node (lf 1515577) (lf 98967723868206) (lf 1515577) (lf 1515577)) (node (lf 66526963769417) (lf 1080976068808933452) (lf 66526963769417) (lf 66526963769417)) (node (lf 69826975260759) (lf 1062968266563715152) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10671546511) (lf 900827139535339566) (lf 10671546511) (lf 10671546511)) (node (lf 17114341567) (lf 131955757547606) (lf 17114341567) (lf 17114341567)) (node (lf 17248821471) (lf 137999715794980) (lf 17248821471) (lf 17248821471)) (lf 141304291786944))) (node (node (node (lf 872488965) (lf 3342663) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 131951059927056) (lf 1417261) (lf 1417261)) (node (lf 5167996939) (lf 8855337967672552390696) (lf 5167996939) (lf 5167996939)) (node (lf 1080992019110461608) (lf 9002893888271801679880) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 31339638579237) (lf 954842294161932304) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 864790092555223092) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584211049) (lf 8707908128071660404772) (lf 7584211049) (lf 7584211049))) (node (node (lf 12013707411) (lf 983075) (lf 12013707411) (lf 12013707411)) (node (lf 106115288703145) (lf 116560312827956) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827037) (lf 1130504670667014152) (lf 1827037) (lf 1827037)) (node (lf 1144050111280365750) (lf 9076897081329353392216) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 352291) (lf 1144021519816441908) (lf 352291) (lf 352291)) (node (lf 565315) (lf 6715371534432717832222) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 1130538758749208632) (lf 1990885) (lf 1990885)) (lf 3227913))) (node (node (node (lf 13221601413) (lf 3424599) (lf 13221601413) (lf 13221601413)) (node (lf 1062952877763674252) (lf 7084306408210998558736) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827939109294114947084) (lf 7084333445201925619756) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722712141) (lf 1153055654153191432) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 112711552868493) (lf 711647910458277904) (lf 112711552868493) (lf 112711552868493)) (node (lf 103916265447573) (lf 117658348077086) (lf 103916265447573) (lf 103916265447573)) (node (lf 8117540287063797563540) (lf 900819989085880374) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1990771) (lf 1153040264211398712) (lf 1990771) (lf 1990771))) (node (node (lf 954862087049461892) (lf 918821190502998046) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564843) (lf 139650191573046) (lf 1564843) (lf 1564843)) (node (lf 8389369941) (lf 1130522263121756172) (lf 8389369941) (lf 8389369941)) (lf 13872496543863466033208)) (node (node (lf 1026915284316102788) (lf 1080973874818842696) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 112713432342661) (lf 7084369466302363254814) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 138005084799046) (lf 7315693605) (lf 7315693605)) (lf 3211543))) (node (node (node (lf 1237127) (lf 3490145) (lf 1237127) (lf 1237127)) (node (lf 7583686701) (lf 9371729694952907980816) (lf 7583686701) (lf 7583686701)) (node (lf 15973564558) (lf 9371846803936382615596) (lf 15973564558) (lf 15973564558)) (node (lf 130307497500845) (lf 1044913185855504398) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96216999387271) (lf 107212048367632) (lf 96216999387271) (lf 96216999387271)) (node (lf 65424633258007) (lf 11275272232) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116164759) (lf 1144019866925105216) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329300533) (lf 1153040265016705092) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 963870386419851410) (lf 1144021519011135528) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1548469) (lf 13422788680) (lf 1548469) (lf 1548469)) (node (lf 1843423) (lf 1130531059751780372) (lf 1843423) (lf 1843423)) (lf 14093884496544365527102)) (node (node (lf 1384489) (lf 116556554731587) (lf 1384489) (lf 1384489)) (node (lf 44535120453701) (lf 1144001175227432990) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 1130537662458789992) (lf 1892455) (lf 1892455)) (lf 3391789)))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 1106053) (lf 1106053)) (node (lf 128104447385737) (lf 86871082516496) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906181) (lf 7527082322370501181480) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807456308923179341512744) (lf 6789140484234552836104) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 900812294115631238) (lf 3482023) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 11216124835161132302352) (lf 7822320286348798918672) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 16309199059) (lf 7822320302841473335342) (lf 16309199059) (lf 16309199059)) (node (lf 140203907735727) (lf 1153056754604359702) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5435957261) (lf 13690830883) (lf 5435957261) (lf 5435957261)) (node (lf 35737953558569) (lf 112161863598126) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311441764553) (lf 1080980467123880020) (lf 119311441764553) (lf 119311441764553)) (node (lf 113039213253971786519593046) (lf 1062977062656868432) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 999903581552427150) (lf 1008913530592428078) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12819226783) (lf 131956428636256) (lf 12819226783) (lf 12819226783)) (node (lf 17248821465) (lf 1130534359360454692) (lf 17248821465) (lf 17248821465)) (lf 141303352131776))) (node (node (node (lf 1409392645) (lf 3391821) (lf 1409392645) (lf 1409392645)) (node (lf 59926403915789) (lf 6346391609265000529936) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 7822338313941447966760) (lf 13758980235) (lf 13758980235)) (node (lf 1080992018976014504) (lf 1098953083654291464) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 81000834017446539126980612) (lf 3473789) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64325255864341) (lf 9372026932528314974224) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400518164) (lf 900818889574252596) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584194641) (lf 1153056755543883812) (lf 7584194641) (lf 7584194641))) (node (node (lf 14161436819) (lf 1597564) (lf 14161436819) (lf 14161436819)) (node (lf 516157) (lf 12080578612) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 1130531058946473992) (lf 1827027) (lf 1827027)) (node (lf 9372058511608756486326) (lf 1153056760107286632) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88253503491431971867082756) (lf 107214598504502) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1614019) (lf 756691606870229022) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 1130522266879852612) (lf 1892547) (lf 1892547)) (lf 3178765))) (node (node (node (lf 1105927) (lf 3293529) (lf 1105927) (lf 1105927)) (node (lf 3154468879) (lf 6420241635954756255760) (lf 3154468879) (lf 3154468879)) (node (lf 121509793800333) (lf 7379508371979579588652) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930637) (lf 8707538819708075819020) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13758734477) (lf 810727102260609040) (lf 13758734477) (lf 13758734477)) (node (lf 103915996881045) (lf 10604216350) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106587159) (lf 9371954895824997842998) (lf 48934106587159) (lf 48934106587159)) (node (lf 16443662547) (lf 1153055657374416952) (lf 16443662547) (lf 16443662547))) (node (node (lf 10256632915856606773254) (lf 963877533244899358) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2056363) (lf 117660629778496) (lf 2056363) (lf 2056363)) (node (lf 1843421) (lf 1130537656284774412) (lf 1843421) (lf 1843421)) (lf 1040507)) (node (node (lf 11745435783) (lf 954875284275494988) (lf 11745435783) (lf 11745435783)) (node (lf 125908377247941) (lf 7896071241543333707806) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076773038304034852) (lf 138004279394384) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3359007))) (node (node (node (lf 9740205138888510980100) (lf 3228003) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4362461201) (lf 810727105817378832) (lf 4362461201) (lf 4362461201)) (node (lf 53331750395977) (lf 963864886311043116) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080994218401956012) (lf 738671708118220820) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 11745239183) (lf 10603749406) (lf 11745239183) (lf 11745239183)) (node (lf 12416639155) (lf 98967589650476) (lf 12416639155) (lf 12416639155)) (node (lf 1108004270019068054) (lf 9371864833728054919240) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 134706416615636) (lf 118753162035270) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1220749) (lf 878307491996762156) (lf 1220749) (lf 1220749)) (node (lf 4362592303) (lf 123158993305676) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 140754333892628) (lf 14967038111) (lf 14967038111)) (lf 141304358887647)) (node (node (lf 31338833158153) (lf 1080981565829988419) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933703852103) (lf 7379472340983537303592) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986864231) (lf 1108015258624950299) (lf 7986864231) (lf 7986864231)) (lf 3309873))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 90117) (lf 90117)) (node (lf 7046766601) (lf 1144031961552699459) (lf 7046766601) (lf 7046766601)) (node (lf 57729259986953) (lf 774711502937882664) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 1130538762775740532) (lf 16577798375) (lf 16577798375))) (node (node (lf 92918464454791) (lf 3211625) (lf 92918464454791) (lf 92918464454791)) (node (lf 7583670313) (lf 7527091316375616405520) (lf 7583670313) (lf 7583670313)) (node (lf 62127843418129) (lf 1008900882853265452) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826572574823) (lf 1153029266813255702) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10671480967) (lf 13087637548) (lf 10671480967) (lf 10671480967)) (node (lf 12282388631) (lf 116559775957036) (lf 12282388631) (lf 12282388631)) (node (lf 66526426882133) (lf 963880279473832008) (lf 66526426882133) (lf 66526426882133)) (node (lf 134705476960436) (lf 1044953867785797702) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 14832279693) (lf 963864884029186092) (lf 14832279693) (lf 14832279693)) (node (lf 8523341879) (lf 117661971955796) (lf 8523341879) (lf 8523341879)) (node (lf 12986944728738600517712) (lf 1130531059885998102) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9445881521099197104318))) (node (node (node (lf 1204359) (lf 3293509) (lf 1204359) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 100065222246416) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 118760746287240) (lf 8264961092519480180776) (lf 118760746287240) (lf 118760746287240)) (node (lf 132506789404841) (lf 7969822176946659196936) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5033287691) (lf 3309943) (lf 5033287691) (lf 5033287691)) (node (lf 12148170899) (lf 7896125277042280857616) (lf 12148170899) (lf 12148170899)) (node (lf 8929188018558074372242) (lf 8855446057362144362542) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114718439) (lf 972867685371740196) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731956873) (lf 14362001475) (lf 9731956873) (lf 9731956873)) (node (lf 66524279119913) (lf 11677925422) (lf 66524279119913) (lf 66524279119913)) (node (lf 123159866687688) (lf 1080981566635507798) (lf 123159866687688) (lf 123159866687688)) (node (lf 140204310421687) (lf 1099008059235991632) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 15100797073) (lf 918833285130903604) (lf 15100797073) (lf 15100797073)) (node (lf 1441187619047702584) (lf 16107143280) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 876647) (lf 138001057890360) (lf 876647) (lf 876647)) (lf 3350935))) (node (node (node (lf 4630814725) (lf 3244369) (lf 4630814725) (lf 4630814725)) (node (lf 103915460010125) (lf 7526983229984559317008) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551710789) (lf 9371864816135868874792) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 1071931485487497224) (lf 15906726091) (lf 15906726091))) (node (node (lf 13758472331) (lf 3408255) (lf 13758472331) (lf 13758472331)) (node (lf 101716973740197) (lf 95668115193886) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771141) (lf 954862085102796852) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419347177) (lf 1062950674377605176) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12147925139) (lf 810734798842003486) (lf 12147925139) (lf 12147925139)) (node (lf 1007679) (lf 112162400469046) (lf 1007679) (lf 1007679)) (node (lf 2056395) (lf 1130484879725854732) (lf 2056395) (lf 2056395)) (lf 66528440295481)) (node (node (lf 99517413531813) (lf 963875879145463872) (lf 99517413531813) (lf 99517413531813)) (node (lf 55530505150469) (lf 7527046288075924013086) (lf 55530505150469) (lf 55530505150469)) (node (lf 1876069) (lf 1130538759554515012) (lf 1876069) (lf 1876069)) (lf 3244303))) (node (node (node (lf 4764852231) (lf 3490139) (lf 4764852231) (lf 4764852231)) (node (lf 12819226767) (lf 9371720687753653223440) (lf 12819226767) (lf 12819226767)) (node (lf 1062970472097464460) (lf 8265006130714777223212) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110016382146554406048989228) (lf 1062926485121794060) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 25840603750411) (lf 954842291477438480) (lf 25840603750411) (lf 25840603750411)) (node (lf 9002839869819446395028) (lf 105564391079976) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 8855401031261475225664) (lf 65426780905495) (lf 65426780905495)) (node (lf 9224480056519836713138) (lf 140750642266180) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782145171) (lf 107212987891742) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074925) (lf 139650862661696) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 1130504671069667342) (lf 6510338135) (lf 6510338135)) (lf 14020088513050675347516)) (node (node (lf 15503646895) (lf 112163273277516) (lf 15503646895) (lf 15503646895)) (node (lf 8412670170696942895236) (lf 8855401012569777553438) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 17181925456) (lf 16443613413) (lf 16443613413)) (lf 3178789)))) (node (node (node (node (lf 286727) (lf 3391803) (lf 286727) (lf 286727)) (node (lf 11342749833) (lf 131949449314371) (lf 11342749833) (lf 11342749833)) (node (lf 57730333745221) (lf 7527055300772736909352) (lf 57730333745221) (lf 57730333745221)) (node (lf 2023655) (lf 630578719991365640) (lf 2023655) (lf 2023655))) (node (node (lf 110510650499205) (lf 3309933) (lf 110510650499205) (lf 110510650499205)) (node (lf 4362412049) (lf 9371765723749927010320) (lf 4362412049) (lf 4362412049)) (node (lf 62128917192721) (lf 9371765740242601426990) (lf 62128917192721) (lf 62128917192721)) (node (lf 13503584177088541573166) (lf 140747555340310) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 1187857) (lf 12080144436) (lf 1187857) (lf 1187857)) (node (lf 16577454263) (lf 11543707692) (lf 16577454263) (lf 16577454263)) (node (lf 53332287332425) (lf 963882478765523020) (lf 53332287332425) (lf 53332287332425)) (node (lf 69827109511255) (lf 140753863868486) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10551960965571011592206) (lf 107213927448620) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575607) (lf 14228095060) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401323098192) (lf 1130511269615927332) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 141304358772929))) (node (node (node (lf 1597587) (lf 3227975) (lf 1597587) (lf 1597587)) (node (lf 11745452171) (lf 116557896908816) (lf 11745452171) (lf 11745452171)) (node (lf 1044953874296242312) (lf 7822320299542938452008) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 128108474212521) (lf 882780299124572168) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11476787339) (lf 3506553) (lf 11476787339) (lf 11476787339)) (node (lf 16308920467) (lf 9371864802941729341456) (lf 16308920467) (lf 16308920467)) (node (lf 48933972254741) (lf 7379517383576880857140) (lf 48933972254741) (lf 48933972254741)) (node (lf 9372026984762366017710) (lf 1098968476817162276) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1543675923) (lf 16107044899) (lf 1543675923) (lf 1543675923)) (node (lf 106115288719541) (lf 105565196386356) (lf 106115288719541) (lf 106115288719541)) (node (lf 778315) (lf 1144037459111116896) (lf 778315) (lf 778315)) (node (lf 140204310192311) (lf 140753998102608) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15101075601) (lf 963869282075697204) (lf 15101075601) (lf 15101075601)) (node (lf 17248559289) (lf 17046683772) (lf 17248559289) (lf 17248559289)) (node (lf 106994141370981130044981282) (lf 1130533261190987832) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3383707))) (node (node (node (lf 13221568645) (lf 3424597) (lf 13221568645) (lf 13221568645)) (node (lf 846771849111306380) (lf 711647914283483152) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551661581) (lf 1008898683561574440) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 1153040260990173192) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112709673787525) (lf 9663963152) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702322573477) (lf 109961766567966) (lf 134702322573477) (lf 134702322573477)) (node (lf 134705007206549) (lf 7822284278442500816950) (lf 134705007206549) (lf 134705007206549)) (node (lf 140753663541484) (lf 8560262128882793775160) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14295408773) (lf 864777994370547742) (lf 14295408773) (lf 14295408773)) (node (lf 1548459) (lf 131953610063926) (lf 1548459) (lf 1548459)) (node (lf 6510321741) (lf 1130511268005314572) (lf 6510321741) (lf 6510321741)) (lf 66528305946681)) (node (node (lf 125906229469349) (lf 1144021520621748288) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681115943859833552900) (lf 7527055295275178770462) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 138004279394374) (lf 7047258149) (lf 7047258149)) (lf 3277077))) (node (node (node (lf 1122439) (lf 3408225) (lf 1122439) (lf 1122439)) (node (lf 3154485289) (lf 8855220860888101011472) (lf 3154485289) (lf 3154485289)) (node (lf 16040845455) (lf 8855337969871575646252) (lf 16040845455) (lf 16040845455)) (node (lf 132507057823949) (lf 738668409583337486) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9961448981879765196806) (lf 1080943082922860560) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 31339772796951) (lf 117659019165736) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804250415315) (lf 8855446067257749012544) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727597867093) (lf 1098986069003206724) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 118209782145159) (lf 918841537642201128) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559213) (lf 123158724870216) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 1130511268542185492) (lf 6376054815) (lf 6376054815)) (lf 2089087)) (node (node (lf 126455515512966) (lf 1080980466318344259) (lf 126455515512966) (lf 126455515512966)) (node (lf 12027736542807803314182) (lf 9371954882630858309662) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443547813) (lf 1130538760896692312) (lf 16443547813) (lf 16443547813)) (lf 3326245)))) (node (node (node (node (lf 286739) (lf 3408193) (lf 286739) (lf 286739)) (node (lf 15637749897) (lf 1144046259834699888) (lf 15637749897) (lf 15637749897)) (node (lf 48933703852041) (lf 783718702461075496) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129453998121) (lf 639585919246123016) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 900799099506311300) (lf 3285391) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11215908652483279650832) (lf 864770301614358544) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 1728595) (lf 864786794288775214) (lf 1728595) (lf 1728595)) (node (lf 16175194343) (lf 1153051257046138902) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957263) (lf 13087801408) (lf 5435957263) (lf 5435957263)) (node (lf 35737953558581) (lf 100067235512366) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691900403601495457864) (lf 963886876812034132) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 69826975260727) (lf 1098997064119550032) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 14966579351) (lf 918841538044854318) (lf 14966579351) (lf 14966579351)) (node (lf 12819292335) (lf 14362280022) (lf 12819292335) (lf 12819292335)) (node (lf 141302345474265) (lf 1130522264732368932) (lf 141302345474265) (lf 141302345474265)) (lf 141304291655872))) (node (node (node (lf 1409359877) (lf 3244363) (lf 1409359877) (lf 1409359877)) (node (lf 3020201997) (lf 9664659472) (lf 3020201997) (lf 3020201997)) (node (lf 12175328511995280900106) (lf 900812292504485928) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 8855486620552901755048) (lf 74772159971336) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 42334217707533) (lf 3391869) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325255864371) (lf 9371900831738748370960) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632900) (lf 864790092823658548) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584211025) (lf 1153049058962374692) (lf 7584211025) (lf 7584211025))) (node (node (lf 14161191059) (lf 983107) (lf 14161191059) (lf 14161191059)) (node (lf 105565532897460) (lf 117659824472116) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810643) (lf 1130511267736879112) (lf 1810643) (lf 1810643)) (node (lf 1144050111280234678) (lf 1153055659521900632) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 417827) (lf 918841538581725238) (lf 417827) (lf 417827)) (node (lf 581699) (lf 7084306415907579953182) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 140754334187576) (lf 1876163) (lf 1876163)) (lf 3260681))) (node (node (node (lf 11074183301) (lf 3490135) (lf 11074183301) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 7379454313390888255504) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871749) (lf 8264925065921484406828) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792478797) (lf 1153056753664835592) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11610988677) (lf 878288798419763216) (lf 11610988677) (lf 11610988677)) (node (lf 101716973625493) (lf 123155906297886) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406036) (lf 918834387595395126) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986913395) (lf 9076843020541638803512) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237015) (lf 918841536971112478) (lf 1237015) (lf 1237015)) (node (lf 2056383) (lf 109964048269376) (lf 2056383) (lf 2056383)) (node (lf 8389369933) (lf 1130531059214909452) (lf 8389369933) (lf 8389369933)) (lf 13872496543862660726840)) (node (node (lf 1026919682362613892) (lf 109964249989192) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 125908377215173) (lf 8264961087021922041886) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564549) (lf 138005219033158) (lf 7852564549) (lf 7852564549)) (lf 3277079))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 4362461225) (lf 6715425569931664982032) (lf 4362461225) (lf 4362461225)) (node (lf 130856783528078) (lf 8265060173910305767468) (lf 130856783528078) (lf 130856783528078)) (node (lf 1080994218402152652) (lf 140747018469390) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9731956871) (lf 79173159247888) (lf 9731956871) (lf 9731956871)) (node (lf 11437512784544570728498) (lf 11275305000) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 1108007568621101266) (lf 7822338331533634011208) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 68727329169461) (lf 1153049061109858372) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 963870385950048390) (lf 878297596391964716) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548461) (lf 139651399532616) (lf 1548461) (lf 1548461)) (node (lf 17114603743) (lf 1130533258775068692) (lf 17114603743) (lf 17114603743)) (lf 115457101795695841518534718)) (node (node (lf 3825541157) (lf 116561319788628) (lf 3825541157) (lf 3825541157)) (node (lf 48933166964805) (lf 6420241649148895789096) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449944167) (lf 1130538761970434152) (lf 7449944167) (lf 7449944167)) (lf 3457325)))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1138821) (lf 1138821)) (node (lf 128105521160329) (lf 92368640737296) (lf 128105521160329) (lf 128105521160329)) (node (lf 119310502109321) (lf 7822230227550390878248) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807751456828358694338600) (lf 738665111048454152) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 900812294115631236) (lf 3211639) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1466419) (lf 8855337954478412857360) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 918829989817319470) (lf 14295916691) (lf 14295916691)) (node (lf 16175194287) (lf 828752496758816804) (lf 16175194287) (lf 16175194287))) (node (node (lf 5435957257) (lf 13690830915) (lf 5435957257) (lf 5435957257)) (node (lf 66524816023607) (lf 116559910174766) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709622509769) (lf 9372026969911710318676) (lf 123709622509769) (lf 123709622509769)) (node (lf 113039213253971786519593014) (lf 1099005860212703312) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 1302673) (lf 107214061666350) (lf 1302673) (lf 1302673)) (node (lf 17114325167) (lf 15033368672) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214564942040) (lf 1130537657895387172) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3162371))) (node (node (node (lf 2483134469) (lf 3457357) (lf 2483134469) (lf 2483134469)) (node (lf 90673421238057828838834188) (lf 6420178585559972954128) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1925323) (lf 8265060171711282511912) (lf 1925323) (lf 1925323)) (node (lf 1925227) (lf 140746615734280) (lf 1925227) (lf 1925227))) (node (node (lf 9731940491) (lf 3506557) (lf 9731940491) (lf 9731940491)) (node (lf 64324987297813) (lf 1143993478646005776) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530437) (lf 9371846808334429126708) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584161873) (lf 882806687403638840) (lf 7584161873) (lf 7584161873))) (node (node (lf 945853788350218387) (lf 17046683715) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 499763) (lf 12080611380) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 1130533257969762312) (lf 1827019) (lf 1827019)) (node (lf 66528440393833) (lf 9076870070726705397868) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88255274414894044227608610) (lf 1144021519950659638) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1663171) (lf 756691607138664478) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 1130531062973005892) (lf 1990891) (lf 1990891)) (lf 3195149))) (node (node (node (lf 1006706695) (lf 3342681) (lf 1006706695) (lf 1006706695)) (node (lf 7449468943) (lf 7084324422609508073488) (lf 7449468943) (lf 7449468943)) (node (lf 130305886822541) (lf 7527082324569524437036) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930605) (lf 1153003977374351372) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7527046280383705464964) (lf 864770297789153296) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702322458773) (lf 139648580960286) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254343) (lf 918839885421969472) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662515) (lf 107757508804676) (lf 16443662515) (lf 16443662515))) (node (node (lf 10256777031044682629126) (lf 1008913529518686238) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1126004373065187498) (lf 123158187999296) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 14832804045) (lf 1130538755796418572) (lf 14832804045) (lf 14832804045)) (lf 2089211)) (node (node (lf 15503581353) (lf 1008918479804039244) (lf 15503581353) (lf 15503581353)) (node (lf 117111747289221) (lf 864777997927317534) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 138004547862608) (lf 15906709733) (lf 15906709733)) (lf 3408159))) (node (node (node (lf 79791760605864921497911300) (lf 3342691) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7583834159) (lf 810727106085814288) (lf 7583834159) (lf 7583834159)) (node (lf 62127843418185) (lf 963864886579478572) (lf 62127843418185) (lf 62127843418185)) (node (lf 1067481769849749676) (lf 140747421122580) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 96217938911371) (lf 13087522846) (lf 96217938911371) (lf 96217938911371)) (node (lf 12819308727) (lf 100067101294636) (lf 12819308727) (lf 12819308727)) (node (lf 1108007568621101206) (lf 7896161336625625464904) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 134706416615604) (lf 127550328799302) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1548437) (lf 900814488306475052) (lf 1548437) (lf 1548437)) (node (lf 4362592287) (lf 131955086458956) (lf 4362592287) (lf 4362592287)) (node (lf 2089183) (lf 1130493676490096662) (lf 2089183) (lf 2089183)) (lf 141304358887615)) (node (node (lf 57728185999397) (lf 1080981571400237142) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874311) (lf 7527046293573482151976) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927751) (lf 1108015258960576620) (lf 7449927751) (lf 7449927751)) (lf 3195187))))) (node (node (node (node (node (lf 155653) (lf 3277113) (lf 155653) (lf 155653)) (node (lf 57728185999369) (lf 1144031966183538774) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933703852101) (lf 9371720700947792756776) (lf 48933703852101) (lf 48933703852101)) (node (lf 1908967) (lf 140754334679156) (lf 1908967) (lf 1908967))) (node (node (lf 110510650499207) (lf 3260777) (lf 110510650499207) (lf 110510650499207)) (node (lf 4362444817) (lf 8855256889685120040976) (lf 4362444817) (lf 4362444817)) (node (lf 62128917192777) (lf 7084360467899201519662) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574767) (lf 140747555258390) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11745222791) (lf 11677319203) (lf 11745222791) (lf 11745222791)) (node (lf 16577388723) (lf 117659287601196) (lf 16577388723) (lf 16577388723)) (node (lf 53332287348809) (lf 109959485259848) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023543) (lf 140751984590918) (lf 2023543) (lf 2023543))) (node (node (lf 120958896734348) (lf 1008913530458210348) (lf 120958896734348) (lf 120958896734348)) (node (lf 4228243487) (lf 123159530176596) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457348696) (lf 1130537656955863062) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9408965512754617893054))) (node (node (node (lf 1597575) (lf 3342661) (lf 1597575) (lf 1597575)) (node (lf 11745468587) (lf 105562780467216) (lf 11745468587) (lf 11745468587)) (node (lf 127556839309448) (lf 7379562412976084877352) (lf 127556839309448) (lf 127556839309448)) (node (lf 128108608430249) (lf 8560117987306438590472) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9597722763) (lf 3342711) (lf 9597722763) (lf 9597722763)) (node (lf 16308936883) (lf 8855355968876922372112) (lf 16308936883) (lf 16308936883)) (node (lf 1744981) (lf 1008901982096457774) (lf 1744981) (lf 1744981)) (node (lf 140203773452463) (lf 1044925280483409956) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9731940489) (lf 14362894422) (lf 9731940489) (lf 9731940489)) (node (lf 66524816023593) (lf 11677958190) (lf 66524816023593) (lf 66524816023593)) (node (lf 123159866671304) (lf 1080987063925211232) (lf 123159866671304) (lf 123159866671304)) (node (lf 135805995245751) (lf 1108015258624950352) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1581201) (lf 918841538447507508) (lf 1581201) (lf 1581201)) (node (lf 12953575609) (lf 139654083887216) (lf 12953575609) (lf 12953575609)) (node (lf 843843) (lf 972878680487821339) (lf 843843) (lf 843843)) (lf 3416479))) (node (node (node (lf 9463472261) (lf 3293521) (lf 9463472261) (lf 9463472261)) (node (lf 130304812884133) (lf 7822131135164449013776) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162629) (lf 8265096200508301541416) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 1098953083654373384) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552835723) (lf 3441023) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973740181) (lf 98966650126366) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307415701) (lf 1008905280631341108) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153054011731837160) (lf 1098979471933440056) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14295408787) (lf 878300893987373086) (lf 14295408787) (lf 14295408787)) (node (lf 94905178124558540946620442) (lf 116560447045686) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1126021967398977738) (lf 1130485979237498892) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 66528440164409)) (node (node (lf 95119098552453) (lf 1080971125838446656) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681115943860034904130) (lf 7895981169550786134046) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315726437) (lf 140754334285892) (lf 7315726437) (lf 7315726437)) (lf 3326223))) (node (node (node (lf 4764917767) (lf 3539291) (lf 4764917767) (lf 4764917767)) (node (lf 16040583343) (lf 6641611572038928285712) (lf 16040583343) (lf 16040583343)) (node (lf 8707854107422429315212) (lf 7527172396562072010796) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057873101) (lf 1071933684510752780) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 25840603750407) (lf 954870333050617872) (lf 25840603750407) (lf 25840603750407)) (node (lf 9002857884217955877012) (lf 109962437656616) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151174) (lf 963875881427320896) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007157) (lf 972885277557784644) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488007) (lf 107212987924510) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389107765) (lf 112163608428616) (lf 8389107765) (lf 8389107765)) (node (lf 8523620447) (lf 1130531059349127182) (lf 8523620447) (lf 8523620447)) (lf 14020088513050675216444)) (node (node (lf 15503581319) (lf 1144026468625399884) (lf 15503581319) (lf 15503581319)) (node (lf 8412670172895966150788) (lf 963857189998084126) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 1130531064315183192) (lf 15906676933) (lf 15906676933)) (lf 3195173)))) (node (node (node (node (lf 548871) (lf 3522875) (lf 548871) (lf 548871)) (node (lf 15637749925) (lf 131954482544752) (lf 15637749925) (lf 15637749925)) (node (lf 48933166948361) (lf 7822203205952626606120) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908841) (lf 7969624018563054534664) (lf 1908841) (lf 1908841))) (node (node (lf 110512261111941) (lf 3162479) (lf 110512261111941) (lf 110512261111941)) (node (lf 7583834153) (lf 7527136352371890192400) (lf 7583834153) (lf 7583834153)) (node (lf 12396716473473078755400) (lf 7527136368864564609070) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 13503584177088541540398) (lf 1153040261929697302) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 9346855575561) (lf 12214255651) (lf 9346855575561) (lf 9346855575561)) (node (lf 16577388695) (lf 11543740460) (lf 16577388695) (lf 16577388695)) (node (lf 66526963769429) (lf 8855446073854818779212) (lf 66526963769429) (lf 66526963769429)) (node (lf 69827109511223) (lf 140753998102598) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10551960982613777399830) (lf 1144021519279570988) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575599) (lf 139652204838996) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490649) (lf 137999715713060) (lf 141302345490649) (lf 141302345490649)) (lf 141303419248833))) (node (node (node (lf 873778601320824964) (lf 3260743) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 15772016811) (lf 117657408552976) (lf 15772016811) (lf 15772016811)) (node (lf 1663051) (lf 7896107275837910876200) (lf 1663051) (lf 1663051)) (node (lf 132506789159081) (lf 7969876220142187741192) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13624270987) (lf 3187075) (lf 13624270987) (lf 13624270987)) (node (lf 1089971177462849682) (lf 8855391997673941401616) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 64327403610133) (lf 7527136372163099492404) (lf 64327403610133) (lf 64327403610133)) (node (lf 1974385) (lf 1107975676206120996) (lf 1974385) (lf 1974385))) (node (node (lf 3422740499) (lf 16107044931) (lf 3422740499) (lf 3422740499)) (node (lf 101717107974313) (lf 109963242962996) (lf 101717107974313) (lf 101717107974313)) (node (lf 680011) (lf 1130480481410842632) (lf 680011) (lf 680011)) (node (lf 135805189939383) (lf 1153049062452035672) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 123158188507280) (lf 963877534721294388) (lf 123158188507280) (lf 123158188507280)) (node (lf 1153027620231151800) (lf 6346436652957855711262) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892581) (lf 1130534360702631992) (lf 1892581) (lf 1892581)) (lf 3178761))) (node (node (node (lf 10000375941) (lf 3359063) (lf 10000375941) (lf 10000375941)) (node (lf 1062952877763674276) (lf 9371657637358869921808) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114947140) (lf 1008898683830009896) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 1153049057083326472) (lf 1941613) (lf 1941613))) (node (node (lf 11611021453) (lf 9664225296) (lf 11611021453) (lf 11611021453)) (node (lf 134702322573461) (lf 112160789856286) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470204565) (lf 864791192335286326) (lf 134704470204565) (lf 134704470204565)) (node (lf 140753663541480) (lf 9002983986652628320312) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14295670933) (lf 878307491057238046) (lf 14295670933) (lf 14295670933)) (node (lf 2056381) (lf 12214796342) (lf 2056381) (lf 2056381)) (node (lf 8389402717) (lf 137998105100300) (lf 8389402717) (lf 8389402717)) (lf 66527500640313)) (node (node (lf 99517413499013) (lf 918844288233209928) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747322053) (lf 7895990176750040891422) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852630117) (lf 138004547862598) (lf 7852630117) (lf 7852630117)) (lf 3326229))) (node (node (node (lf 10134610055) (lf 3440993) (lf 10134610055) (lf 10134610055)) (node (lf 4362461229) (lf 783705508053106704) (lf 4362461229) (lf 4362461229)) (node (lf 15973728458) (lf 900814491527741484) (lf 15973728458) (lf 15973728458)) (node (lf 132507057823917) (lf 828740402130911246) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96216999387275) (lf 1080971122617221136) (lf 96216999387275) (lf 96216999387275)) (node (lf 65425170178103) (lf 123156577386536) (lf 65425170178103) (lf 65425170178103)) (node (lf 122610110881943) (lf 105561438748736) (lf 122610110881943) (lf 122610110881943)) (node (lf 68727597867061) (lf 140750642348100) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 819742003734659206) (lf 1008913530189774888) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581245) (lf 131954818023496) (lf 1581245) (lf 1581245)) (node (lf 8523603999) (lf 137998641971220) (lf 8523603999) (lf 8523603999)) (lf 14093884496544902529118)) (node (node (lf 126456052383878) (lf 1080980471888609364) (lf 126456052383878) (lf 126456052383878)) (node (lf 98531217821732469624815622) (lf 1080950780309930014) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 140754334449752) (lf 15369543845) (lf 15369543845)) (lf 3457321)))) (node (node (node (node (lf 548883) (lf 3440961) (lf 548883) (lf 548883)) (node (lf 101716168319113) (lf 13087244408) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874249) (lf 9371729708147047514152) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205487820872) (lf 1152999579059339272) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 7379454313395251101828) (lf 3309935) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11216124825265393434640) (lf 9371810759746200797200) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 5839167571) (lf 9371810776238875213870) (lf 5839167571) (lf 5839167571)) (node (lf 132507192058031) (lf 1153052356557783062) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1140957193) (lf 13422362659) (lf 1140957193) (lf 1140957193)) (node (lf 31339772813353) (lf 105564793733166) (lf 31339772813353) (lf 31339772813353)) (node (lf 12691900407449987498056) (lf 1008922872817385556) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 69826975162455) (lf 1108004263508508752) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 12819095695) (lf 954870335063883822) (lf 12819095695) (lf 12819095695)) (node (lf 12819292319) (lf 14362312790) (lf 12819292319) (lf 12819292319)) (node (lf 15101305049) (lf 1130531060825522212) (lf 15101305049) (lf 15101305049)) (lf 1157564758318907584))) (node (node (node (lf 2483101701) (lf 3293515) (lf 2483101701) (lf 2483101701)) (node (lf 7315234853) (lf 9664692240) (lf 7315234853) (lf 7315234853)) (node (lf 1679563) (lf 900812292772921384) (lf 1679563) (lf 1679563)) (node (lf 1049465172316979368) (lf 972852292208869384) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9887652990688889487364) (lf 3416479) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 31339638464533) (lf 1080943083460100112) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762089264516544363790356) (lf 9371810779537410097204) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722695761) (lf 9076861023945032040484) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013723795) (lf 1597560) (lf 12013723795) (lf 12013723795)) (node (lf 101717040857256) (lf 123157382692916) (lf 101717040857256) (lf 101717040857256)) (node (lf 1810635) (lf 137997836664840) (lf 1810635) (lf 1810635)) (node (lf 1112522164304265398) (lf 1153056759033544792) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1351717) (lf 963877534855512118) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 7895963155152276619294) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 138001863196740) (lf 1925351) (lf 1925351)) (lf 3293449))) (node (node (node (lf 13221666949) (lf 3178841) (lf 13221666949) (lf 13221666949)) (node (lf 1062952877763625100) (lf 7527028265980833103888) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 112713566560397) (lf 783720901484331052) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792478765) (lf 639588118269378572) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13758472325) (lf 878296495001272336) (lf 13758472325) (lf 13758472325)) (node (lf 134702591025317) (lf 131951999451166) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002017000365523092) (lf 8265105215404137693238) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852679219) (lf 9076861034940148318264) (lf 7852679219) (lf 7852679219))) (node (node (lf 47830836371475) (lf 954849988058832926) (lf 47830836371475) (lf 47830836371475)) (node (lf 1466539) (lf 112163071557696) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 1130533258238197772) (lf 15101305045) (lf 15101305045)) (lf 13872496542763149099064)) (node (node (lf 1026919682631049348) (lf 109964250021960) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 117111478853765) (lf 819742001653530654) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 17181925446) (lf 7852564517) (lf 7852564517)) (lf 3293463))) (node (node (node (lf 22541129293831) (lf 3539297) (lf 22541129293831) (lf 22541129293831)) (node (lf 3154452497) (lf 7084360451406527102992) (lf 3154452497) (lf 3154452497)) (node (lf 15973728398) (lf 8265096202707324796972) (lf 15973728398) (lf 15973728398)) (node (lf 1080994218402152620) (lf 1153040261392826382) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 96217938927759) (lf 107212048400400) (lf 96217938927759) (lf 96217938927759)) (node (lf 93696104730989123407855638) (lf 139649252048936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 999917878962176150) (lf 8855355999663247949896) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 134706483601589) (lf 9076861041537218084932) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 963870386419851398) (lf 878300894926897196) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564735) (lf 116561923440716) (lf 1564735) (lf 1564735)) (node (lf 1827031) (lf 1130537656821645332) (lf 1827031) (lf 1827031)) (lf 141304358953199)) (node (node (lf 2751766537) (lf 1144030866671910996) (lf 2751766537) (lf 2751766537)) (node (lf 57729259987013) (lf 6641602578033813061672) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986815079) (lf 140754334580840) (lf 7986815079) (lf 7986815079)) (lf 3211569)))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 1204357) (lf 1204357)) (node (lf 1044936279962452104) (lf 94567664025616) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128106595131529) (lf 810740299956912168) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751488355205487591464) (lf 8560027915313891016712) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1138699) (lf 3228023) (lf 1138699) (lf 1138699)) (node (lf 3691421747) (lf 900799098364952592) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 9371864819434403758126) (lf 16309215443) (lf 16309215443)) (node (lf 17114718443) (lf 8560118002699601379364) (lf 17114718443) (lf 17114718443))) (node (node (lf 10035389073414974177288) (lf 13691805772) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 66524279136297) (lf 117659421818926) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709622493385) (lf 1144030862041382996) (lf 123709622493385) (lf 123709622493385)) (node (lf 113038991888536552793096246) (lf 1108013059601662032) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1581215) (lf 1144021519413788718) (lf 1581215) (lf 1581215)) (node (lf 17114325151) (lf 15033401440) (lf 17114325151) (lf 17114325151)) (node (lf 843877) (lf 1130538757407031332) (lf 843877) (lf 843877)) (lf 3195139))) (node (node (node (lf 4630618117) (lf 3490125) (lf 4630618117) (lf 4630618117)) (node (lf 95119232770189) (lf 6641539514444890226704) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663115) (lf 8855355982071061905448) (lf 1663115) (lf 1663115)) (node (lf 7449976939) (lf 972852292208951304) (lf 7449976939) (lf 7449976939))) (node (node (lf 95117487743115) (lf 3539325) (lf 95117487743115) (lf 95117487743115)) (node (lf 93091568025198314593337380) (lf 1143993478646038544) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771155) (lf 8265060178308352278580) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507192107241) (lf 101160439038008) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1220629) (lf 17047249022) (lf 1220629) (lf 1220629)) (node (lf 499739) (lf 139650057355316) (lf 499739) (lf 499739)) (node (lf 2056415) (lf 1130534357481406472) (lf 2056415) (lf 2056415)) (node (lf 66528440393817) (lf 9076897092324469669996) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 88255274378863047984037892) (lf 900827140743299136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 9371702681051725103134) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 1130533261996294212) (lf 1925315) (lf 1925315)) (lf 3244301))) (node (node (node (lf 1543577607) (lf 3359067) (lf 1543577607) (lf 1543577607)) (node (lf 11745452175) (lf 7379472327789397770256) (lf 11745452175) (lf 11745452175)) (node (lf 1062970472097464516) (lf 7822230229749414133804) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129722466349) (lf 738667310071709708) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1171471) (lf 900827137522073616) (lf 1171471) (lf 1171471)) (node (lf 6936804533563976614036) (lf 94569274638376) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 7896161332227578953792) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880275) (lf 972885277557702724) (lf 16577880275) (lf 16577880275))) (node (node (lf 10256777044238822162438) (lf 1080950779504255006) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362575925) (lf 131954281152576) (lf 4362575925) (lf 4362575925)) (node (lf 1810645) (lf 140754333827084) (lf 1810645) (lf 1810645)) (lf 2056435)) (node (node (lf 12282306695) (lf 1080976068271767619) (lf 12282306695) (lf 12282306695)) (node (lf 8412670172896167502018) (lf 918821193724297246) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 138004682096720) (lf 16443580645) (lf 16443580645)) (lf 3440927))) (node (node (node (lf 9740205152082650513412) (lf 3457381) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7583686673) (lf 9371756716550672252944) (lf 7583686673) (lf 7583686673)) (node (lf 44535388905489) (lf 9371909854331165917228) (lf 44535388905489) (lf 44535388905489)) (node (lf 1080994217999302828) (lf 9076861015148939018260) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10671480971) (lf 11274616867) (lf 10671480971) (lf 10671480971)) (node (lf 12416639127) (lf 105564659515436) (lf 12416639127) (lf 12416639127)) (node (lf 1108007568553951382) (lf 8855392028460266979400) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 134706416484532) (lf 129749620490310) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 1810581) (lf 900827139401121836) (lf 1810581) (lf 1810581)) (node (lf 8523358271) (lf 13691191372) (lf 8523358271) (lf 8523358271)) (node (lf 1826975) (lf 1130504671606538262) (lf 1826975) (lf 1826975)) (lf 9445881521099734106334)) (node (node (lf 57727112224777) (lf 117655797940291) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453641) (lf 7822194198753371848744) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 1130538762238869612) (lf 7986798663) (lf 7986798663)) (lf 3424565))))) (node (node (node (node (node (lf 548869) (lf 3309881) (lf 548869) (lf 548869)) (node (lf 10920940896786378424328) (lf 1080987068958376032) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57729796874309) (lf 6641611585233067819048) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 140754334695542) (lf 16577847527) (lf 16577847527))) (node (node (lf 110512261111943) (lf 3309929) (lf 110512261111943) (lf 110512261111943)) (node (lf 7583834157) (lf 819734305072136208) (lf 7583834157) (lf 7583834157)) (node (lf 53331750363153) (lf 7084369475098456277038) (lf 53331750363153) (lf 53331750363153)) (node (lf 110621361578709332567834670) (lf 972859988790345750) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 11745353871) (lf 11677491246) (lf 11745353871) (lf 11745353871)) (node (lf 135801968418967) (lf 123156845821996) (lf 135801968418967) (lf 135801968418967)) (node (lf 66526963769431) (lf 1144024264971583560) (lf 66526963769431) (lf 66526963769431)) (node (lf 69827109511283) (lf 140753058463814) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1302559) (lf 1080971124496269356) (lf 1302559) (lf 1302559)) (node (lf 8523341871) (lf 131955623329876) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348688) (lf 140754333909014) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141304358904033))) (node (node (node (lf 1204363) (lf 3162439) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 109960827043856) (lf 11611234443) (lf 11611234443)) (node (lf 1044953874296242312) (lf 8265006128515753967656) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132506789388489) (lf 9076626821371245559816) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476770955) (lf 3424633) (lf 11476770955) (lf 11476770955)) (node (lf 12282388627) (lf 918813496874467344) (lf 12282388627) (lf 12282388627)) (node (lf 51133264076821) (lf 1080959576402952238) (lf 51133264076821) (lf 51133264076821)) (node (lf 16040911023) (lf 1062939679261327396) (lf 16040911023) (lf 16040911023))) (node (node (lf 79724123619464) (lf 15033172035) (lf 79724123619464) (lf 79724123619464)) (node (lf 11511056563710617616424) (lf 139649654702126) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 778333) (lf 1080987064193646688) (lf 778333) (lf 778333)) (node (lf 140204310323415) (lf 140753326932048) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1843345) (lf 954862082686738484) (lf 1843345) (lf 1843345)) (node (lf 17248559295) (lf 1015928) (lf 17248559295) (lf 17248559295)) (node (lf 876611) (lf 1130522266074546232) (lf 876611) (lf 876611)) (lf 3449251))) (node (node (node (lf 10000343173) (lf 3375445) (lf 10000343173) (lf 10000343173)) (node (lf 130303739076749) (lf 8855148803294062952464) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 8265105207707556298792) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 140746615816200) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731940485) (lf 3506559) (lf 9731940485) (lf 9731940485)) (node (lf 134702591025331) (lf 100066161770526) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704738771093) (lf 1008905280899776564) (lf 134704738771093) (lf 134704738771093)) (node (lf 1153054011731837160) (lf 1107986671322398776) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 117110136283283) (lf 819741998096760862) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564861) (lf 117659958689846) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 1130493675819008012) (lf 1810525) (lf 1810525)) (lf 66528306077785)) (node (node (lf 125905692598437) (lf 107215269593152) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681079912863791333380) (lf 6715398556030482104350) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 16844980294) (lf 7852597349) (lf 7852597349)) (lf 3522833))) (node (node (node (lf 9597689991) (lf 3318163) (lf 9597689991) (lf 9597689991)) (node (lf 16040452239) (lf 6715398548333900709904) (lf 16040452239) (lf 16040452239)) (node (lf 1062970472097415308) (lf 7822320301741961707564) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507057873069) (lf 140746884251660) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9961448974183116652550) (lf 963849490866397200) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002857885867424645268) (lf 112161460944936) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103366625961301253300994070) (lf 963875881695756352) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329415253) (lf 1044942872669454404) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 118208171532423) (lf 1144021518340046878) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389107757) (lf 116561655005256) (lf 8389107757) (lf 8389107757)) (node (lf 6510338079) (lf 1130493676355878932) (lf 6510338079) (lf 6510338079)) (lf 14020088513050138345532)) (node (node (lf 100067236446342) (lf 963886881576763476) (lf 100067236446342) (lf 100067236446342)) (node (lf 12027736550504451858498) (lf 9371909846634584522782) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906676901) (lf 1130533263338471512) (lf 15906676901) (lf 15906676901)) (lf 3227941)))) (node (node (node (node (lf 155659) (lf 3350935) (lf 155659) (lf 155659)) (node (lf 12416524425) (lf 131949717749827) (lf 12416524425) (lf 12416524425)) (node (lf 57729259970569) (lf 8264925063722461151272) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 9076428662987640897544) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 110512261177481) (lf 3211631) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583637521) (lf 8855301925681393827856) (lf 7583637521) (lf 7583637521)) (node (lf 12396644407632368042000) (lf 7822284274044454305838) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16175194347) (lf 1153049058022850582) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140973581) (lf 12214362166) (lf 1140973581) (lf 1140973581)) (node (lf 9076653869361651925142) (lf 139649520484396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426865737) (lf 1008918475039309900) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528440148023) (lf 1044953867785797712) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10551960982613777399822) (lf 878307492130979886) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575583) (lf 123159664394326) (lf 12953575583) (lf 12953575583)) (node (lf 15101321433) (lf 90168208523300) (lf 15101321433) (lf 15101321433)) (lf 141304291786976))) (node (node (node (lf 1089541) (lf 3293511) (lf 1089541) (lf 1089541)) (node (lf 1053937981860438154) (lf 123154966773776) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7181279307) (lf 8265042157312772997160) (lf 7181279307) (lf 7181279307)) (node (lf 1080992019110461640) (lf 8560172030501967134728) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 909820592747806859) (lf 3219847) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1482805) (lf 954842293893496848) (lf 1482805) (lf 1482805)) (node (lf 64327672045637) (lf 7822284277342989189172) (lf 64327672045637) (lf 64327672045637)) (node (lf 7584211053) (lf 140748494864420) (lf 7584211053) (lf 7584211053))) (node (node (lf 10134659219) (lf 16107724912) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719529) (lf 112162266251316) (lf 106115288719529) (lf 106115288719529)) (node (lf 104576584825608356753915930) (lf 1130493675550572552) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144050111280365782) (lf 9076861052532334362712) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 303139) (lf 107214464286772) (lf 303139) (lf 303139)) (node (lf 1597507) (lf 6641584558137745408030) (lf 1597507) (lf 1597507)) (node (lf 1925349) (lf 1130537659237564472) (lf 1925349) (lf 1925349)) (lf 3211529))) (node (node (node (lf 11074117765) (lf 3408215) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 6346436645261274316816) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344237589254090412032012) (lf 9371954888128416448552) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930667) (lf 9076861008551869251592) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13758505101) (lf 13087408144) (lf 13758505101) (lf 13758505101)) (node (lf 103916265447589) (lf 116558836432926) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834406084) (lf 9371810780636921724982) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140753663525096) (lf 9076770962947600744504) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 117110136283269) (lf 900827138461597726) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564851) (lf 12214829110) (lf 1564851) (lf 1564851)) (node (lf 6241820749) (lf 137998105182220) (lf 6241820749) (lf 6241820749)) (lf 13872496543863466164312)) (node (node (lf 125906229502117) (lf 963880284506996808) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840344261) (lf 9371756724247253647390) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 138004682096710) (lf 7315693637) (lf 7315693637)) (lf 3162391))) (node (node (node (lf 1171591) (lf 3473761) (lf 1171591) (lf 1171591)) (node (lf 3154485265) (lf 783705508321542160) (lf 3154485265) (lf 3154485265)) (node (lf 14899822734) (lf 900814491796176940) (lf 14899822734) (lf 14899822734)) (node (lf 132507057627309) (lf 972855590743834638) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9731956875) (lf 79172890812432) (lf 9731956875) (lf 9731956875)) (node (lf 65424767508503) (lf 131952670539816) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415255) (lf 1144019866925072448) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528305913909) (lf 8560262135479863541828) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 963857191810515078) (lf 107213659013160) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12685058221) (lf 13422755912) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 1130522263658627092) (lf 15101321431) (lf 15101321431)) (lf 14093884496544902398014)) (node (node (lf 126456052433030) (lf 116561319755860) (lf 126456052433030) (lf 126456052433030)) (node (lf 1646665) (lf 1144001175227400222) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 1130533264412213352) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3195179)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128105521160357) (lf 139651063988348) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333745161) (lf 7379508369780556333096) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807751488355205487820840) (lf 1153003977105915912) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 900812293645844612) (lf 3342703) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11216124835161132335120) (lf 7527172381168909221904) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 14430150867) (lf 7527172397661583638574) (lf 14430150867) (lf 14430150867)) (node (lf 17114734831) (lf 1153055655092715542) (lf 17114734831) (lf 17114734831))) (node (node (lf 44531361882121) (lf 13423370312) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524279136309) (lf 109962840309806) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709622509781) (lf 1008922873085821012) (lf 123709622509781) (lf 123709622509781)) (node (lf 69826975031351) (lf 140751984590928) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14966579343) (lf 963865983540813870) (lf 14966579343) (lf 14966579343)) (node (lf 17114325175) (lf 139652339056726) (lf 17114325175) (lf 17114325175)) (node (lf 17248821469) (lf 1130533259848810532) (lf 17248821469) (lf 17248821469)) (lf 1157564758318907584))) (node (node (node (lf 4630585349) (lf 3375437) (lf 4630585349) (lf 4630585349)) (node (lf 7315234829) (lf 139647641436176) (lf 7315234829) (lf 7315234829)) (node (lf 15772262603) (lf 9371846801737359360040) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110232232) (lf 1044909887320539144) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9887797105876965343236) (lf 3441021) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64325255864357) (lf 1080943083728535568) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632852) (lf 7896107282434980642868) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584194665) (lf 1153055656032239652) (lf 7584194665) (lf 7584194665))) (node (node (lf 14161207443) (lf 1015875) (lf 14161207443) (lf 14161207443)) (node (lf 105565532897448) (lf 131953475846196) (lf 105565532897448) (lf 105565532897448)) (node (lf 2056413) (lf 137997836746760) (lf 2056413) (lf 2056413)) (node (lf 1144050110474928310) (lf 9076861061328427384936) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 55528894275589) (lf 1080963973643788342) (lf 55528894275589) (lf 55528894275589)) (node (lf 680003) (lf 8264898036627138740254) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 138001863278660) (lf 1990887) (lf 1990887)) (lf 3326217))) (node (node (node (lf 13221798021) (lf 3211609) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 7895963147455695224848) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 9371729710346070769708) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930661) (lf 1152999579327774732) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 112711552835717) (lf 878297594512916496) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702591025301) (lf 10604183582) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 1008906380142968886) (lf 1761367) (lf 1761367)) (node (lf 16577896691) (lf 9076897063737167347768) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832447049751) (lf 963857187447791646) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056371) (lf 116561118134336) (lf 2056371) (lf 2056371)) (node (lf 15101305037) (lf 1130534357749841932) (lf 15101305037) (lf 15101305037)) (lf 1024123)) (node (node (lf 12282355881) (lf 1144024269602144328) (lf 12282355881) (lf 12282355881)) (node (lf 125907571875973) (lf 7822284265248361283614) (lf 125907571875973) (lf 125907571875973)) (node (lf 6778560549) (lf 138003205521488) (lf 6778560549) (lf 6778560549)) (lf 3326231))) (node (node (node (lf 9740061023700435124228) (lf 3195235) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7583686697) (lf 7822230214356251344912) (lf 7583686697) (lf 7583686697)) (node (lf 130856783528078) (lf 954857687324721196) (lf 130856783528078) (lf 130856783528078)) (node (lf 8855504637150434525356) (lf 9076861011850404134926) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671497359) (lf 1144021517400522768) (lf 10671497359) (lf 10671497359)) (node (lf 11437512784544503578646) (lf 95669054717996) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798002144061571222) (lf 918844283200045128) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 134705544077493) (lf 1153051260133146692) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 253979) (lf 878301994438541356) (lf 253979) (lf 253979)) (node (lf 4362592311) (lf 117661435084876) (lf 4362592311) (lf 4362592311)) (node (lf 17114587351) (lf 1130538756333289492) (lf 17114587351) (lf 17114587351)) (lf 141304358953183)) (node (node (lf 7046766629) (lf 1008923970718318659) (lf 7046766629) (lf 7046766629)) (node (lf 40136939708425) (lf 7084324435803647606824) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 1130537662727225452) (lf 7047274567) (lf 7047274567)) (lf 3244337)))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 95667175669776) (lf 1400875) (lf 1400875)) (node (lf 128107668906121) (lf 810740300225347624) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807751488355205353373736) (lf 1153011673687425032) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1006739467) (lf 3252619) (lf 1006739467) (lf 1006739467)) (node (lf 92487031301390908245950482) (lf 9371846788543219826704) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430134419) (lf 954858786836348974) (lf 14430134419) (lf 14430134419)) (node (lf 140203773485231) (lf 882795692287361060) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 79724190736521) (lf 14227767363) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953542185) (lf 123156980039726) (lf 35737953542185) (lf 35737953542185)) (node (lf 123159866687700) (lf 1008923972329013334) (lf 123159866687700) (lf 123159866687700)) (node (lf 113039213249465437307715638) (lf 140753058463824) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1843359) (lf 819754092724666420) (lf 1843359) (lf 1843359)) (node (lf 1581121) (lf 139653010145376) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 140754334023716) (lf 942181) (lf 942181)) (lf 3219847))) (node (node (node (lf 2483200005) (lf 3178833) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125925) (lf 6715326490739862650896) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772246155) (lf 918826691014000680) (lf 15772246155) (lf 15772246155)) (node (lf 7449960523) (lf 1044909887320621064) (lf 7449960523) (lf 7449960523))) (node (node (lf 112709673787531) (lf 3359103) (lf 112709673787531) (lf 112709673787531)) (node (lf 93091568025198314593337364) (lf 92369580261406) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 117112149942421) (lf 918833288083767348) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419363565) (lf 972878680488017976) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1243022085866012676) (lf 878296495940796446) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 516147) (lf 105565330604086) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 1130537656016338952) (lf 1728715) (lf 1728715)) (node (lf 66528440393785) (lf 1153055660864077932) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 88255274414891845003001860) (lf 918841539252813888) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 7084324430306089467934) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 1130534361507938372) (lf 1990851) (lf 1990851)) (lf 3162383))) (node (node (node (lf 4764803079) (lf 3391835) (lf 4764803079) (lf 4764803079)) (node (lf 16040452267) (lf 7527046280379342618640) (lf 16040452267) (lf 16040452267)) (node (lf 990904631520952460) (lf 7379517379178834346028) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68726792429613) (lf 8707691942095406694412) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 17043571204107) (lf 918813493921603600) (lf 17043571204107) (lf 17043571204107)) (node (lf 9002857885867424759972) (lf 95668786282536) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254295) (lf 954868682172563520) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880243) (lf 1044942872669372484) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615985488019) (lf 1080971123556745246) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575917) (lf 12885884992) (lf 4362575917) (lf 4362575917)) (node (lf 1810637) (lf 1130484879860072462) (lf 1810637) (lf 1810637)) (lf 2056427)) (node (node (lf 15503646889) (lf 1080976073842098252) (lf 15503646889) (lf 15503646889)) (node (lf 7822338331541218279556) (lf 9371864810638310735902) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 138005084799056) (lf 15638241477) (lf 15638241477)) (lf 3490079))) (node (node (node (lf 9740205152083120300038) (lf 3424615) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 4362444841) (lf 7084369458605781860368) (lf 4362444841) (lf 4362444841)) (node (lf 62128917192781) (lf 8855446056262632734764) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 1153051256911921172) (lf 1957999) (lf 1957999))) (node (node (lf 11745222795) (lf 11274838056) (lf 11745222795) (lf 11745222795)) (node (lf 16577405111) (lf 109962706092076) (lf 16577405111) (lf 16577405111)) (node (lf 1777753) (lf 954873080219074632) (lf 1777753) (lf 1777753)) (node (lf 1103514964915290292) (lf 134148203872326) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1548429) (lf 918841537910636588) (lf 1548429) (lf 1548429)) (node (lf 4228309039) (lf 13691224140) (lf 4228309039) (lf 4228309039)) (node (lf 17114587295) (lf 1130511268676403222) (lf 17114587295) (lf 17114587295)) (lf 9445881521099734106302)) (node (node (lf 3825541129) (lf 117660831383638) (lf 3825541129) (lf 3825541129)) (node (lf 57730333745223) (lf 7895981175048344272936) (lf 57730333745223) (lf 57730333745223)) (node (lf 13208400242012188368966) (lf 140754334613612) (lf 13208400242012188368966) (lf 13208400242012188368966)) (lf 3473717))))))
set_option maxRecDepth 524288 in
private def p33660 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42ac740830d03da07bc84190ad024e42c474f803721670f242559084a1630c3430283b90bbe01441f183e1094a156c05f8513005a135c09781371f6e134a857c3b30bfa136c1f650ad8c0a0c340f681ef21062a72855cea100be3a8c03f87b7101e20c4854c3b3214f13741f450a5a10201f2851cfb71d5542867c38828a13f203c418509d8b323aba84dc6070eea40c484cc5bb0d55425e2e2861aa12b423c30d50938c36424676b908fa0062202846c675211716ec37c50898762174c25483c8a107075c0f88423085241fe70d83ef08323a8483f90831d51421e41388ad0f5a421a841cea100be420c843c07d20eb00cc83a908582f239e2841c5fb00be42063db880f10623b5a0a0c2b9028141fe70d8ea300be099c735811100fe1edc407883109f6135c26d8ead0e661dd475744fb87660fa227cc4f90a7213ea83ec6d70bd2170283dc4ab0791415e1d8806507ea138c838905702b941e62f484c3201520661dc8818a0ef00dc03e5075806a00c472e5057a0ae20b2839c4dd16d141c62fe84e307d941be825805f20db221c835c07d20d3219c3da506780d2025a832c045023e40ea831c5dd0c694186030809f002d3fce0d78ff2a0bf1be4152867ca0bb05cc0b8801d01ee024a3e1c89f0f85416e00e801902d9416600c816ea0af224c3e9505584360b9e20f809a85c70b9c1a482e2a0a705dc3ac856507121dbc7a5818ca0a315d42794f918af61a5c3be417587363e420b8c175004605c2381c31f16720c9459546fd886a11ba33ec7030b621bf233cc67d0b5e19e2827c55708cd1fce45c88990fe5338637686ef19c1413623a846d015a0422825c5f70c3512fe25f8544a0931b5c37d50438dae17a437d4f1b8166398a762cec520863c6c7875047825e05ba822c5ad0b5e1aaa821cec51d813c6e3a58f1aa083203c44442398bca3dc20dec1af007608e40de4ec59d8a3c4c3a48ebe9d8b1d343a38ec4a07f0534170503d814a042281dc0a501b51cde3ad87928e671ccc2db8736a073182c0f75037871a3e62406c3451036203281ac8c5100722a440150338e1e1c2c5a850318c0e1dd4398502f877216c425083e50aba0514269502d8e621cbc18684f4a05712643715029844e00b2813c7750d55409676b9017a02a01fa798c05f202d3b5e1d983ea9d9f3b5c3a487471d9d3b5e76b874d1e61408e150835aa04318242e0501f8ae211ba80ec20f0c1201ac0f54e0f80ce3fba53dc1190236383a53bd01d14f61bac53b501d8dda1bbc558501b8976402a3f2c07b0fca22bc3d747f7913e1fda422c86710894066801883ea02f0ecc1f5807b202b209c45687aca02710541fd8d34a02336bc15a8d7498371bac60d500f896622dc425c8a910954036354810908dd402e1dc841b00960f8a804c4190c5d22ce30086308f4b22cc3d2886b0b09229e45b87510f4f1e9c45350078a9a1d82802c3b1078d400e4568826a00306bc0de47638eae1d8a7ffc06901253ff60ff8a1a8ec31d5c3b04ffb945a288c0ab8a189feb1d747fa4ff98762172420383c69fef3e343f34ff58db215127f9c2b50b9600fc0df4ff18b92102c30d4fef844a02ac0844fed8afe0e743c14feb8ab60f3422f4fe98eb615dc39587809fcf0d9c33087669fcb21c4439881689d30e443c142d589d23e043ee4215809217ac16a821503a5026e04d801901313f8e034809887bf01541ef479f802e1e7c3ce4fe18b0e1dc47efc8bf10d13f761cd87849fb7177c1ee46338bc208343194fd985fa08440f64fd78d6217cc30e4fd58b9606f27e9c72b0f2d3f4630281ec9f9f02ac12e81089f9b15640d64fcb85520d6a7e4c55b08c53c760c88fc902113c5602a81509d8f3c5475f8ec10e823b1a78acf151e1e1d1478e4f158e9a1d0c78a4fc9804e05ba3c2c75b0f093f1e2ad85449f8b08941254fc3915e1f22446c8ad11193f067dc88829f7f17b402b83e09f7b219c4114fbb832205b401381089f7322bc3f24fb78dae1cd23f5c13106b51e8e3d187ea9f0715141a681848fb33e0c3ec4fb58aae3e527d9c1c500593e7e7cf87d89f6319fc13447ab8fb21eac7d7c8690b0d3eb63ad81ef0c12182c3c24fab8c1607b27d4c13502d93e9e097816c9f4b067c5644fa38d523e8608382689f3f23044344f9d829605140164f9b820e3e6611282689f2f156c2684f95886a117a7c9cf850b0d3e463ad857b0d521e0a7c7c8211f1b227c3de4f8b8dae1be27c4c55708bd3e1e457881e909b21a4460884c8fe322d43f84f859ea221aa7c1c8c11161214e43988529f031e9c4284f7f95b63df60ce8b629ef7208c43387e89ef30dac7b34f778a26207c45788568eff1d6c3bf4f75903e22bc4414f738dda0d943b24f718c8219d27b7c7fd115222da7b6c2250ce2071c12646398b5a1cc231bc6370b5a18e27b5c6070e613da645f88b09ecf08941284a5d94ba2a6c1428c6a9ecb3d6c1d14f6383860dbc1254f6187760ef42a24f5f85423d76112836f06b52976143829114b93d6e7a888129eb3177431748198bd20f8a3d4c7a910313d5e1cd838d0f213d56097802c9ea7125c2694f51916a22ca7a7c8111e9b23043ec4f4b918e1f7e43987de917f230445f4f4986de09327a3c8bf11822042732ce630d5e39927a2c1770ace0dec0c6458b886e11722c4c58b0a4e16227a1c43b08d9) (ReplayFast.packedGroup 6 0xbbc0198e811cf206447d343e98c0a3a8c02f85c31b220fa431681971d3e00dc2e990ad00f9427e02f859d21724292846c43508e5421631e8662a1071b7c398407582560572002c605000a07c40f6807503fe0a3c0888e9b1cd60bfc7568ea1100f18140f881eb04ce3aa42fc8257219a1164753882f0c7a4232002cea1000a3ab402f81151cba116441388ad0f5a421402f807c88b317f476b4005800a3a82193c45b07c100160028115210a3972002c6032182017c08a8e5d022239ac00285db0c06042c0398d91064e3a8c03e87af0f6e22bc407881f1062427c8538e9f03da07bc8418196864f017c03e805f0766180c3db880f10620c9c0f782671d5217ec1f543278f6a219c40387b7101e20c43d788af103e0ba419390bc88ab116422a8544a10b00cc84250d18aea1512859c4b11d5500160028ea0a13f00dc1d8811521663972002cea70c060ecc02f909f03d607b4174830d1d02434403e800521723a8c26e815d0fa6224c41683ed0bf6044475482671cd5434612b87b7101e225c0888e6b04ce3aa431e86af0bf61a22862c5fb1dad427e02f83b30216364408881151cd639748628ea307d218a431681971d3e00dc03e87af115e207c8594197814a0ee402883e107c600b422c84550936065a1f4cea300be180c03983e91d3e108c01b862f00fa17743d78eab115e207c84443e99d4602941d986030772177c028862f005a420c09481ef207a0ba418681871d02056426e87d7213e0fa2862d0d11d5e3644314862d21b23a7c85c90c4a1b30ee402883e107c6116422a84bb032f15142ba8197207a15ec0eb8732a1a342e486c85df21a1436685c86032012434674f8eaf218b166402f83b300fa1ebc3db88af101e207c41883c907d2129426b851e85273a9414990d103e2170c30281ed0c6218d417490c51d5a07fc74d8fd91d02436474f85cf21b742fc75350d988323a8c1248ea0a18b181486881f12189435e2e98eaaa1ab017c76b50d380be42ba185c57b0f090c16182830b06b543468688ea0a15b42b475550d180be167481250ad8dae16842ce87b7101e20c41f684d709ba42b27abc4d70a410a4e7528f57052509262fe8248a19f22bc43b85aaa19b176c0f890b0a18b43140f650cb8bbe18d2862c2ff03fe3a6a846c68910ce22527abcea103fe3a6c0f88f568493017c1d984dd04920fb27abc05f076618147ec81ed1d020ba417f8ead20e2138c124c827105a22b444987ad0fa601e4002815c8103432c84682490482417c7ab835a80ff01fc0008080a1833a6c10890b585fe07b2343c3b1006e0f22149cea50c0a1a1c2ed8293216a3a6a149cea50c0a3a8402f86870bb601cc1498ea300fe1edc4078831214e07b40f79083217e18ba853d0af1d5a0ecc85342939d4a18143438ea100be0ecc2ed90b900f61ebc3db88af101e207c4188293217e402474f83c70882430486250cba11a08947b1867ca1830ba486042939d42017c85c807b0f6a219c4038293169a42f630285db065242c40eb90bca1570ee485542939d420a4c74d85db0c0a42d610890b1a17e18c2149c05f216a3a8c85c807b0f6a219c3fc88070f6e203c41887af115e207c1d985db0c0a0c9c174831b03de095c149829904621ab48048e9f078e110433b85bb0c823aa42fd83ed1d5e1c3c8588eac864f181485c83b30bb642fc8048e9f07920f1c2528441064e3ab439f8eab2193422c33943278c0a42fc85c805f07660c9c1d985db20123a7c1e3844121833abc8588fd38b7619ca193d0b90bb618148048e9f079212947578f8b1d561bbc193839f0b323f4c28f50bf8d863aba856c735061a3a0280bc22d06b5132e26586f88d0f3a9c7528ea1202e3a9402f90b900f61a1c30287b7101e20c41d990ad1d0241c475690bf0bf63aa475787750d8243240eb86310b624302864c3b30d5616ec860c3e909ae1cba85fd0bf1d4942ae02a90aaa15b017c85c807b0f6e203c44b90bb218941fe2d586c121591a1e860805f217201ec3db880f112e20c41d9807320fe3a0483886871d5941fe3da88670ff21edc407889710621ebc457881f20fe3a6c863c6051fb141fe1d990bb1d5a17f439f83ed1d563abc387860503da177483f839f0b322d043168798a0ff18140f7825705320a4c356865d0c5e41fc1e38e9ea18342e486090c59d5a17f479850c3894a13141e48e9ea183017c85c807b0f6a219c40387b7101e225c418868705d20bfc74d8329073e42fc2fd8ea91d5e16643ba86c10f2d42fe85c8f30a17b2dbc591862d04f62e82343c605076607bc12b8eaf0d0e17ec75487750e66135c1f4468787660fb426b87330ed61dd4754863d0d5e1a1a85dc605061a13bc0f7873304ae1dac75787751d5218f435785fb0d0d42e60178037006639e474f84c50772177c855c41907c5405e750805f1d4642ac85a8e9b0c0a08440f682ff202d42de3608eaea16b017c1d987450e9601fc7578ead1d561edc30186d7101e20c485890a7861a429c74050b187661cd481884d71d5217ec1f650179d5a405c85750aba1563a9a856c63d1d5142ae750805f1d4601fc3db880f106242bc75687b510ce1fe43028073215639ac8548e81061a07bc12b82671d5242b43578121052a08dc72e50ab9d42017c751807f0f6e203c41890af1d5a216c3d788af103e18141d9807301ba)) (q (ReplayFast.packedGroup 6 0x44416241979d0202d475286051d3600141f781411c36084c856863520c63a7c2ed8eab1d4e025c02380451cf20b8c72e815b0572112c59882d1165d05067358ea51d3600141f783f7217207fc0888e9f00ee0ee42ef87af115e1eec3e4814107c63f6c02884411cba02de04f80b6816b3a9400283ef032e02d475684cb0bbe3a7c1fb8e1b0426048c7f144cb9d4a181400283ef0c6a084c70d83f709963a7a3e6c4c52155132e00283ef09961ed675785990a491ece46088090689132e74d84c5098639e41718eab05721cfc59c40b59d4a181400283ef09de0c3439a81ed0b6207c4109862f1c360fdc85c8e9f016a0b1603b87b7101e225c85d90da832f3a943028e9b076600141f78e81032e3ab42fe84e305de0b1470d82130c6a07ac83185c30bb6099c7558ea71d521b4c39f80138c7a1c7444d88a5115e203c43b87d70b56004c0ae42c585de138c2fe800507de3a941fb90b903fe3a7c1dc85df058a0f8c85580511cf23974095811502ba01dc3e988930f650b1617784c302823aac3e686d30e7e203c452871c832f3a943028e9b000a0fbc0cb8213215a18d40f590631d3e176c12e8eab1d4e0b1402380451cf20b8c72e824f02b60ae4225823718b63174168c55b08cd0b1600283ef012d065e7408ea50c0a3a6c00283ef1c360fdc85c81ff1d3e0ee42ef90090c6a1ab405a80770f5e1ed43d688af10ce22b43e487f90f9e05041f190ab00a239740cb82e903de095c85f8fd90529065e7408e79025600141f78f5702b9050625284c5098639e4755812b028102d66c8810b022a065c72e4005800a01ac05a417f82fe402c74f40b59d4a02d400242978ae2166a124c6d70e5d056e2ef85dd21663a7a05ace1b00e23a042658ea300de39ac05a82110c0a3a8402c811109ba364414b815b000639e41248335066e07a416282d1071a095c1ad825f1d5242c4862424985d20bfc1248eac899702d485c806f1cd601c474082110c0a3a8402c8111052f0ecc6c880790f6e203c4189071218a3ab475482ff066a0cdc0f48369071a097c1ad82c5054a39e439a84d702b700cc0ad40b580d6386c0378e6b0222386c83a8ea11c3602d475180711d02137402c815b899601e205ac07100de39ac740805902b6044485c83b300f21ebc3db88af101e207c3dd8831218a3aa414b81791cba027c05a80b70462110440384191d3e112c75385db0c821af433b4807944e069c292429782fe430a0adc06f1cd642e402c815b022201e20adc3b300b21ebc3db87ad115e203c456881f0f3a20c43e790711d5a056c20c8e9f052e12941e487ed8b3a3b5a265c7b7101e20c427d415b9cf204ac0378e6b0c0a016448a82c1002e418c36b81dd03b21cd458b84d701c6056a14bce79040e3aac2e984b10791081e2ee8f8a8133011c0494005852e001470d8ea50132431c0028e1b1d4a0a5c04c810b20aa081a04ccea102163a6c2658e8104260264048841f083a011c7518e9f0fda39e2265c3b30216019410980990122201c20f841d008e3a8c74f8e7909ba132a3f6c3b30c0a07b4174830d1d5a17f426d87450fd9201e1748fd08997132c40385c30b9e429c75347ff808e02423f6c4ab0082144c42b8859115e219c40f88a30792167c38e44cb825612ac0ae85130fae203c42d42c19cf23a6c75582e305722cb214bcea5000a386c14b90c71d4a001470d8ea1052e132c20f82079d423a8c74084dd00ca3a940028e1b04360c441d9860503da0ba417f8ead09f241c45758b93105a081c39e88930fda3aac3e9889902ba1ffc096812b058239e416b8b328997086c2654fd9846e3a9a7bbc3b907c5132e31b83b30c0a3f640f6863520c63a0417482ff0b86176c75580651d5a3a9c36985fd09c641c4414882d115e224c43b87d302ba004c83f8eae852f0a5c2e182130996107474f85cf1eee3a9a858c0e70f8620aa853c7451d5e3ab436190ca9eef181485844cb8c0a18d214bce9b1d42429c2658e8104263ddc14b50cb8c0618c27bbc41f1d463a8430281ed03d60c34756874509b628cc0458b93126a058c01680ed045602bc3dec53f0a7613ca14bc2971cb9132e750821300ca429c72e8e9b0766181485681ed03d63a7c1748297083e3a8c26e88071cf2011c0488ea1076642b474f82e900ca107c75184dd100e39e430281531d363a8c72e8e9f007a0e4c09184cb172624d427c87250f7a177475584a91eee42223dec6310b8208b4348826889973a7c72e874b0e8a3aac7568eaf0bba1b5c26586310d821b0c1348ea708ce0894225823716010a5e8568e9f007a18140f58257076618dc31a86ad0bb63a9c22583c710462084433889f0ff21ef411b829501720a5c04f83251cd6048c54e50a7a14e07c4860c045024a024285ec045024a024a85bd0b71d5142b63028213083a432a853c213213f049450d4807808212ac09583c902ba2074149c8ad0f9d0016752800505250fa6177871c864f0ee4028832682ff131426390d71d3d0016750800503e2017c0ff828f02223a6c735860503da0bfc4038eac800b364408881151cd639740028e9b0c0a08440f581ed04c6097417c817f06b5001608580051d42044473581151cba427c751859f0b3a36448538ead0c060fa40f581ed04ba05fc18250a780be42bc26d8745105e209c43388ad11461eb438e807d05d2) (ReplayFast.packedGroup 6 0x7b41e4c5b70df102764118039041e01ac7508005013a0fbc1fa809700963a7a04ec8230072083c03588911d5a39e40028ea1013a1cec7578eab20f23a7c1608e810256415c17482ed87560cda160c0051046083c03588911d5a1cec7558d9105fa079c0f68335066e18241b482c7071a0d6c12e815a813b208c107806b11223ab400285f707660a4c740812b09c641c4414882f105a22bc433889310ee221c45187d302ba0ba40f381ed0c123aa41768ea91d5a0b0404e8b928527208c107806b11223ab400285f707660bf40f381ed0c123aa414984d709da0fb47ee8829105e22bc4338877110e228c16082ed9d56171c36986150e321a0449885aa8583208c00285f7076641e44988b4d17523a7c38985c90b561a0430a429384ae208c0b88173030e0074048810b01ea39ac862882b0f8603aa04ec5771fb900e6750809d1d46001474d874d07fe39e42fb83b3104601ac01c8ead0c160a4c74084dd07da20bc413882d10ce22b4449888710aa1f4c289807509560ba474f81ed20720ee40f88e1a852739e474d80391d5a182c411806b000a1d341ff85f707660fac82081f1016e3a7c1dc889b1c3502de0208ff11eea41ea01cc0050e9a0ffc41184db215e20a44178827115e219c45687bb110e228c42a85130a2a129425384ad09563aac74f85e90772012c1f284411046012c411806b000a17dc14980912182042c0918e5d1cd600e405b4293800a363c0f8861b0c3a167c358871d0e320bb40a0409d813a39e474d8823000a3a841fa8e9f20f23aac15c82e3000a3a6c4118ea107ea3a7c83c8eab0e922ce204ece791046027474082931d3e01a474d8ea105820fac1e48eac87d70c347d543c99cf23a6c1498e9f0582001474d874304022bc2160c0050b9217dc1d981f105823ab43a19084858307c4277830d0c160f22149c82320f2106c160409d9d42208c035809d1cf204ac74d8823000a0804572841b1d3e1724020879d1d5a182c0f682e9000a08041f588930fa6057426b815903d623f41d98823052639ac3e5880f0f42005c83080df213e39723e5c0051062222486288cb20950a4e00285f704ce3aa435890910c31027675081f11cf204ac74d80050bee0ecc411809d1cd60a4c20d808f1d3e1724020879d1d5a245430583eb11261f2c3e983c909ae0fb40ae882f10ce221c8258317027d0f2602080050b9217dc1d98fe10c36220c457881f079212c485149159cf204ac00285f707660ba40ef81d707d6224c3e9815d02b2135c48a80df01c23b5c482879f1051245674d8a1f04b628cc465d07f1d510a4e73c812b000a17dc1d98823122a42f472e803920c242743d0880f1062148c26b83ec813b00140f88e7902563a6c2fb83b31046048c149841b1d3e1724020809d0f3a3ab4305903904ce3aa435886191106220445788ad103e209c1e483ed0962135c851479d85de415a04ec0050b9207c42fb83b305d2075c1f588930fa605640c38109013a3b5c414882f115e219c3ce8887002e1864482827d11950fae00285f7076620b41f54293800a39e40958e9b1046364404982c10036012c74f85c905262d041778ead0c161b5c81c8b6f0e621cd41338263063615dc754878316a61ac43c48b6c8527289c0f882e903ae2c5c084827d030e18640ac8293110142de29f84fca16b0bfc859c60b03d142ae2be90a7886a11b2424c8b5109141ee1d885c920f5330e1d98cc2899310ec33944bf899212fa328c0050c36170c2e38eab0dae133437c463b800a0ec42e483c70b561864220863b0d5a194475385e30ce5421e1d883c8a10b226c825507f800a1d247558eaf0dae41d63ba872ea08301c418690389fc300143a490a29fb3178c7c54fd18bee3b5a70dc0051fe2386c74f4f578b8e1d1c8254ea581fe00b270dc0051fae186c75485c70d4241f47554cc389ba0fb2428c4e50a5e21444548860997f00143a48eab1d5e131c2cc851e98bb17242f986b10c31316e2e3873b209522962fb909091372204456882707d5224630590b490473a8470d805f000a100c2fb83b310460faa447c6430a89216e7ba904a90b31edc820861890af1aa47ee4823800a100c101908690131adc30c48078f5a01da23ac6890b56223c4578876828315947f040b58a162e22009c5f90025001605a800500d6386a002cea50c0a3a8400283f71d3e3a942ef83ef0c6a08440028ea108023a8c05a805900e201bc0a08e8088e310d42a2415b88e214ec23a40b59d42056c05a47f98096025a3ebc0e70f7f22b43df47cf913e22420adc3b3000a0fbc75287cf04361f3404b8e790096011474f8e5d0c0a056a331c2370b9e112c842415b800a0fbc75286370d5a18d42e185db1d4e08dc225815b1046219c44586630c7a42da3e7cea50c0a386c752800507de0fdc74f85df042218d205ac0b51d411f3602380968f93177c3e6415b8bbe3a7c2e1815b00820f2a265c04b05a3048c04942c58096024a0cbc57b1ec102d600283ef1d4a18140cb8ea3016a017c0318e1b1cd6084c0f580f90135065e0028ea508020fcc70d90ad1d3d02d674d800507de3a9405a8e6b032e0b1475684cb0bbe17742ed8e9f1d563a9c1fb873f1c36084c8338047008a39e41718e5d02b60ae42258cc305a232fa162cea50c0a00141f784ef061a07b439a81f1042616c470d862f2172))) (q (q (ReplayFast.packedGroup 6 0x1fb480248a18afa1bf244fc821100a1aec248489b9eea222244cc8890b9201044418f87210d224e2838b68912310f423948898b92186243fc73b0c2d21f62238ff890f717941ee48798d761ae475848778a7214fc2374873887a00b2438c0bb0059219e30481ea90cb14c443048638ae21bf2430c53508dd217e305902c90bb100c83743a98b8a0ea23fcc4190ff1215e00e902e90ab01b47dd484380da3c7241ec3ff1ead198e357866290770ee483e4839876641c2381c39f0e0520d60d78fd490671d5c7f3482f8bbe4022416c1a91f4906260bb8188831f05dc0c747698eae1da20ddc1af037507060d781c0837306bc0dc41bf835e06fa1e2c3b107890f2e1d883ca831b05dc0c6418b82ee062a1f6c3b307d91dce3ac87728edf1d643b7476d8eb21db240dc7571ee51d963ab87648ecf1d5c3b347718eb21dc2389c40b0e251f8640d87e08f8f206c3e347cb90e61f2a413c87310e1203e439883c8f8b203c3e247b7901e1eda3cdc8670f35208e433882e8fab219c3ea45d99132176240fc899107517fe45485fe8ffb22a43fe47c3916a1f0a1a2c8b50689202e45a88388fa723043e9480191822002404c893114110ce44f8432900b227c421429f915e0a7a111c8af0445005e45680168bff21fc2ff45d990fa17622d5c87b0b551fee43c85aa8a5f219429747ef90c214ba3e9c85d0a5d1f2e431852e8f87217c2974433906610ca3cdc83508650d164058344853f1fec14f42238fde088a00bc79b002d1ed603190c48f0701a486047818802434a3bec75d205506f62e881bc8e3b1d6c7c846e383f63fca1efc3b907bd13a63ad84e88c970ee47ed46338c0a18ca265c06f1f9d129e3ae86e289471d6c3be43eb8eb61e021f3c75b0f050f961dc83e487c71d7c32543e1877a128a1eec3b907c10f1e1dc83dc85db01c41f542938af6215a12ac071218d02061cb8fe880731d6c7f6400b87723efa002c71d001607c400282011d5e3a6c17e82ec80173a8401c80631cd6208c38e806904aa0a4c005809101de03e40f581e70b72058c016400b800a02041f78ea1076617dc12a84d707ce20bc43388870072208c38e806905260fac7568c5b1d5620a4457881f10ee0004005860d0096011474f84211cba17241e385190896129a149c08107de3a841d980050bee095426b83e7105e219c44385750072018c735871d1046083c74d82930f76187484b8fd70b86171c2e486ad1d4e3aa47558e9f0c1211a432083b90ce6170422b8ff484ab3a8401c80631cd6208c38e806904aa048c0c887b5012109560408ea10072018c73588230e3a01a404781911e3a075c0b840819d4200e40318e6b10461c74034808105263a6c10782fd1fc6025c07b905a810309542ba84d71d4200e40318e6b10461c74034800507c63a8c04087bb07ea132c74f47bb8bee0ecc84a83e687c7135c411871d1d4200e40318e6b000a17dc1d984ff07fe0f9c4178867110e412c7f88fd70b863a7c75483b90096099c1f19041092e13ca12acea10072018c73588230e3a01a412a8fe3012e03dc3dac01d02dd095638e8ea10072208c03480631cd641740eb812310461c74750803900c639ac0348f1c816f102c05b424f849e0d2c12a47a18a6a11ca3cec69b0d911c76740803900ca3a8238cc69b0d991c4e020907a8da319043394293800a1d341498ea28ca3012c21043278bca0c9a277c3931ebd0ca6107806b203a182412f82650e2505fe15781508103208c00285c70b923aac83c8e9e8073208c002808100723a8c3a687411d360b04756403980723a84002817f07de0fd474f84c50f690b06035820f112105fe41180390102011c750800500d60b04740817f1d36083c44887cd1d5a106c39d8e9f1d56131c16b833502a20ba4094905682ff00e40bf8081000a3a842fb87490e863aac75684c7065220bc43388871fb23a9c1d4c20110110ca600285f707660fb426b8cbe8583020400282c11d360a4e3a18ead0c1613bc1868fe081033a841498ea3104600e4023806b01023a6c107889101223ab426d8b930da213e2040c293000a18347508ea307fe2dbc21080390bee0ecc0408e8109ba0fb45c9882f09f2219c44382010ca1020614980050c1a3a8475183ff16de108401c812f075220bc4338887000a0ffc5b785f710463644100832915e23d5c84b861d0b86023c7558ea70d5a28cc2668eaf04fa020459146d185fa066c7d343a9904601ac00283ff0bee0ecc1f690af09ae3ab418681728527208c01c8ea105260fbc00283f51d3e131480585e50a4a3a9c002860d0d6e2e842cc86ce852705fc41180050bee0ecc03586d11d36083c44882931d5a3a04838882f10ce221c30a8823041e2bc403580051b2209dc358828d16463aa47578b5f0c12099412f83a90e2707b417cc2f906b50ca60358b6f0bee0ecc1008af10c36023c4408885146622b44498827100a0fb426b817305d2075c194827916451b460bf80050bee0ecc100908482ff208c00285c30b9205fa31dc3ab0359145621a84628a2715d437e44ad8c0e41d2253cea70c76178c36886f8813b012c20d906680eb19047a14039807239e40028ea1104601ac10788911d5a027475183ff09b61d048578827105a22b444988550fa6144c25284ad09563aac74f85e9094e0ba417e80751d01129e411820f00d6) (ReplayFast.packedGroup 6 0xb9c1078ed485cf3fcc173432982f239f2173c2e71fe6185c09283288c2f42b430b43299cd20ca47928ef508c2111c5734ff38426185a194c6171bfa07cc1948eb485cf085417386179e6e185c7924f75a00a3dd430c4617842a185c3a48f3d20f23bd41008ff31e1221f620386bb113639a402288891102400c0358ed700c639dc08f887ca03b047c0494ff39fe6415c79b4ff38be2085420f8f251fe607c40f986350bc23ad27f9c215083e17c41888dfd00d642b410983291dea1f348318eb51cfa0b8c15a8c1707e23c227f6c03b046640027b9c1791cd12a8e02082b5037d185e10a806b205e3cdc100861707de106c7848f251dea17dc35d885b0b9239a47f680451ee6018c73b887d88ce407404846179fe6082c75a8617056a39f410a82b71e7a41e477a806b013240bc79b820120163c94203861d11063e1c43e8aa28c2f40bc79b8ff304163ad42e58617205639f230bcff304163ad48178f370402172c3718fb911063c9435d861720af17dc7844ff39fe601ac3e68e7d20ae0ae415a8f3d1d6a01242f581d2a0af01ac8178f370402025c02580491dea415c75a502f9fe601ac10a8dfd083e084c19486050f9a3ad48318e7d03e63cf415d8c1c9fe708548178ff31e6e107c109860520c53fce10a902f20f23bd4157806b0402172482b8eb50092082c7f950578b92010c0df8fb92016220c30e84071e4940be15783111e7a40bc75a82e30baa40ae784806b1d6a07cc82b82131e6e40ac1fd8f24a05717dc825888311023ee4801902a9f83010c1fa81bf1f82412a82bc215008e1f34048841f1e123fb479b502f9e7a01ac6fe804904160ca479b82010b8e3fce7848091012e3fb62fb821507de106c8258f251dea220442d90031cd2047c73b80631dad2ffe1b78f66842b2ffc75a820b042a2ffc75a80491f7f01ac04b4329843201240359008858b17840e842159e120854162808f010a2ffc75a80491bfa40242104215858a023c1f78bff1d6a01240858dfd0bda10740e981d11e6e3c941b786bb0bee3fb473b80631dae208c4438125042a39a4100809f1daa3efc1948f3a9fdb048c162421597fe3ad4797883d0c3a3cf43a682151da93c767dc88830c312ffe5ff8e9114ae06d41628f2f024a39a412782331e3a023c56e4f1d9cd208cc0da824f1e393a8624b90d097ff0b1409281b51e5e39a412782331e3a39a411981b5049e054c75082c51e5e10740478f0909f23cdc26e81f717fd3c767928aff07f23c22750cef50086175c162810b1e5e048c0928e771e4a39a42028233088e027c78e4aa3824a39a2465c0430bae40b415a88250f4606fa162cf2f058a3c247508fed1d6a232c017804b008e011477a8e7d1cd20fcc25582331545232e79782c51e123fb44658ff31e6d40b625590869fe701a4109809091973ad475085f707fe172c4658ff31daa1d3430d888311023e1c7dc90030dc639f4097817f1dea40ac15782b702a2133479e502b837e000476b48cb805e012c02380451dea39f473484ab0466232a7f9c20f1d513fb6162804904163aa2750c1f114ae3ad40248ea894af07dc0f98f3704aa3b52465c1f708162a8a162cf09058a3cbc27c8f251d2239dc0898ea0858b0b14734804500ce02447488f2f03e2082c75a88cb07de083c1098ed51e6e1d342e58f0900ca13742fb83ed211e412a465c2c51cd2019c02280928e8f180446542c59e5e3fcc73b874700ce295c1628ef494af026c03380b114ae3fb4119901d84163ad27f6c09315fe3a9e024824e9547175c8008f7b210d295e2028f248e8f3c247978e911fe639dc7f6901d07de019426e84f914ae2a8c79b85f70e8e423c1f64aa38162107477a8f2508c2111c551474780ce08040fb8ed51d6a219c10a8f3b1e7a1ac43a38ea69fdb3fb480ec1191e49402e35d8f249fdb02c41058feca01318142f08ff983da07ac0e984ef03a13fce0878e911e5e3c2427c8ea09fe317b40e94fed9d6a093c1198a1c9fd309b450e4fe78bda07427f1c57521193f86024809088cf010c2e5861911063e1c7dc900520021104118906482ff010c84381bf094a05fa230c4610a6a119a7eec66f0d91216e2e4885b10f932fe7ca84350a6211b2415c5f707f63b5c4159003100a220465f4fdb84ce3f5630481ee90cf099c433489b913621f27e7c4a10dbe04ea661c0651985227e223889f10f91c4e12086450e253f0e1c583ac907f16143e1886a8fdb1244420883f1f0e400c3f64fbf80c61ed412d90b09f770a8416e4fab8c1607aa7d2c17905c503ae11685c081d314e429f8472801303ac00480e89f231f3c12d86889f1f13341f24f738bee17248494f5f8afa0662324c6490e27029c11746158e263dd430a4f579742141c5c84f1d81723e3c8024eb18c02176c35e86309d5f156c756c43508b93aae1cb835a9d5301a40484ea78b8e1852751c5e507c93a8626e8a2c9d3f141c5164e9b85de137c5a34e81886a3faa73cc147027539ae2e387490c3521f601e887c895b1b5c2564cbf892218642208cbe9cbb15f41ca81989c37012c2ef83dc9b231a6c0ad4d8f8c0618d265fc5c307b9316e76b908f0c392456151813a91fb3f0c3e848cb8d8218ba30fc2a70275187630f859d0c3923062f285149033133440c48b59a06055c66848af8afe0662456c439015d22a66c685448fdb)) (q (ReplayFast.packedGroup 6 0x3bd473e85e1097e3dda0c1c1831e1202747278f2507fa0ac42ea87be8307000c02d8f09013a393c79283fd08d211ac15880310d1a17546fe87af0f5a3ee48018ed70b3a01bc10682111d6a3b547f68035037e39a415a80a51cfa01340c18f610a8a04cc016468b856200c434685d500b6027472783ef0d160ee420c8f091e5e1bfc3d787ad1f72400c76b84fb0b3a1374037820d04223a4475a8ed51fda00d40df8e69056a02940288f551cf91efe08d807a8dff3c941f785d5013a393c08d807e8d1702747278ef5006e00c4346862b07de0ac42ea805b000611ac2348f251e12046c03d8f310f5e16747c38fb9200a421c22384a5041a08447348eb51daa06fc0078aa3055e3cf473e86ff03063fd2266cfed022a1f92158c09d0562393a018c09d1c9e00c4158c05f1e1100c60188f08853304c415640319e6e17dc04e8e4f08061efc01780371dea00cc73e80311cd23b5c3458eb50bda02747278f37080617dc4118887099a0b4c14c85d5098a0ac2266c68b1d6a17b479b85d51daa39ac26647bf813a393c79b84030bee42043df47c980de3f6a3dfc5d5013a01f4727468b813a393c79b8f09080617dc02f80350d151a36001859f00b51a2e85285d580b6000c0f8859f80de219a266cf3d05b6133414cc1d501b20f92050c04f03a101de2f6868c80b702747278e7700b6000c088859f0f7e3cdc03b8ed5053208443fb8f3d014239f42ea8eb50bc222ca2eac1f50baa0aec3eb40a18f7e3cdc03b8ed5013a393c0508eb503ea1a2a050c05301411a2e3df8f3700ee3b5410882990b3e02747278e770222016c34587e920d201ec1f786368d17000c2cf87bf1e6e01dc76a87f71e7a175440c40778f7e3cdc2cf809d1c9e39dc08880030c12016c0ff88071d6a00d47f987af1f721a2c74887c900ee3bd415a85d71cfa20667f68f728d1701c43df8f37013a393c0ff88071d6a00d473b805b02223fcc3d78fb9001e3cf42ee8f870b3e000c3048077056a39f4097862f07de1a2c734824f0466049c50e468b8d16013477a817f8bae05fa403c7bf1e6e167c00185e1041a22ca3e4c09d1c9e07fc2ef811100b600d403b82b51fe60adc73e87ad1e7a1f24266805520063cbc7bb83ef21523c223fbc5dd042222ca345c04d0772133401680c307c901de04e8e4f03fe00d4088805b00ee1ebc7dc800f1e7a1eb480181bf0b3a3d6404e8e4f00b60fbc34547bf8f7e027472782030b3e402c57747f180e20bf40f647d7837e1fa483480768f7f3c2404e8e4f080617dc73b805b022242040f8809d00fe393a3dcc5cb1fd91ed62f6805707c9167e73b80030b3e3cdc3608f408b3f0274727811104060274727805b1e12100c2fb9024842b17dc20180350b96168a02cc22f06b5000e2cf82151cd23cec0018f370be6016404e8e4f1e4a1ee478447b1822a01fa346c0571eed1a2e76b8f088b47216403d459f80063cdc04e859f1c9d08560018f37013a393c10a859f882a3c9210ac2151e110ca6443906900fd0ac62668f2f107a3cf210ac09d1c9e08540198328842b000c79b809d1c9e017c79d85f300b24292001c09d1c9e000c08d8f2480073c2410a82b11dea3cec78485fb013a393c00180591bfa01bc2cf8eb5006a3cc22cfc05700210e8602a881885633cec78485fb013a393c02c80371e610046106900880073cec73b800320060044784400380063b5414c809d1c9e044402d8059100d0a6604e8e4f005e00d40198eb51cfa028610b85e100130b4c0e94003813a393c08880591e760024001803700663bd473e87c91e5e02843d6807f08263c92050c09d1c9e044412d805b0fad004610a87b4801f0adc57340099e7637ec6fc805904b60274727811110fa016c7f987af0f5a22343d887f70f7e00240738011001e028414c86b31e490a667dc82950532168c1af83a10ada1dbc46188c70fe20d143ef823b056206340df82eb0b3e0a7a2d1c68b0b461a3243ec09d1c9e044479d825b00b60164018809f10fa3fce04e80771c9d3efe2eb900495cf17540df4a5787ee3b5a44fc5fb0f7300c408b8f308c2f10dc1f1407985420c3a02ccf3b013a393c02c87b91e6e227c03c8e69009e185a44fc3ef03e2027472781f51d6a18142f0863480f31ee479b802f013a393c0ff81f5022a3b5475a825500ae3a4477a805d00f21ec44028f25013a393c08a86b3088e124243ec7d70f591fb603890088f7302741018e4e80b3027472780590c2f07d475a4215813a393c1fe8f2480b3085402c8ed4842b02740ff8e4e80b33cec79281f1013a393c6fe811b04063cdc2f0900903a6016403782d31e1239dc73e83fd00661ed480a8078813b027410a81f105cf01ac86042159e120274022821505ce3b5430b85f71e6e107c10d8fbe8c2f027410a82e71daa185c79b812520a9185e035809d008a0b9c76a8617041e025a30bc21508363c9443e8ef4813b185c04e412b8d760fec30c409d9e4a085404e804b08363efa04ece69023202747488ef5076200f422387ed113e39dc04f806100d602747488e690f9a025c73e804902563ad40d78233002e1ee405c489f8246026a3f6c21507de107c7848f3700ca1aec3f6409d9cd2085430b809d1dea295c1f7841f1e4a3cdc08c889e94af39a410a8617013a3bd483380491d6a093c52b82331e4a111c2308bfa8c2f) (q (ReplayFast.packedGroup 6 0x45de29f845ca2eb0dbc0a680d90309424e32c9092a2e7072c10e5171838608947a4516f839617028b6c2a11d6945ae0bc82dca2d31a3c34985c0a2cf070c10e516586de073c8b1c2250499458634886950b8113360fa84cc82831d640a0485d87ea2172871c36121c543d620090f49c9f15947274fc18bae3f0242dc3fb10b504ae2fb812a8fdb08343f6489b880e226a804c3872011230621a88c0a243171c890510184f2440252bc05f14ad17162ef85c49d6b0dbc75a421583fa0852816c0412059224e2888892853f06cc14f42238362088a219c3b508651e6e1da879aa2ab15b48aa483d870620f28a8c571211940ae2b891429f7f155c28a4ecf80863efa41cc55120551da61b3876880cb019441c4ecd9d9e1cec3a187411d993f9e2be915083ab179c0ea4f8f8bd23e3a70dc0571fcd027610c809c883b107470d515f87123d3445f856d22aa0634382815309ed45762a5847f0b0d456e0a58184a2b315b44588f4d117e063c8abc25b213145561c4876e907b15a441e51538ada3d3445f818d05de1dba8a8c399020e06628a7c5650b092306460845ea29b0a8c73b44e98f1213a28a5c0f702b545263cc8174a28f0dbc06684ef0a6e06126a8cd510a8945160b48e5ca287155c2cd42d585aa06328a0c5670eb2161c0a088690cfe3d3481b80dd031d44fe2c2913d9fbe1dba89dc57f073a0faa89cc697007144de1aa83490386093273bc269014a39da89ac36f10fa0b7a899c36110cd44c60379038a25f015425f8fdaa25b16040d6512b8f56063a3bfc39b0d321dfa894c2dd028640a2457c7371bc5115e1ce88ae83ab013c12381d488a7114c22b8544a24f178c87e485d806e17242fb807d10ba1ebc3d68f872006421c28183eca24b00d42e5885c82ff3e1c7dc817e9f1f01547c747f980d6084c3fc51238ab610d475050c98bc64322890c5f50e76186a88fcf8722253dee2eb80431ef5447602185d7200141ae01285c09ef740147bd900095472a8c83587e8a237099c2374aa38bae2a8a88cc8250f6e01fa88bd0911cd544561948c5ca22717248024f939f261d9a888cf850ecd443e02785e7048e0742886c06708dd41ce27a90728fcb1f94800510b80de11ba884c20500fd3d3e2b6818e8feb3d3c1d142958f721fd414a489f87fa227a883c6b113a1060e02185d703063dec8025105824611ba881c0f9024d37e61258678951f15b46fc4a5994b2440452d8271151d4406136827b14c1296652c8a6b050e29a287fc5fb1e6142e602990b8842b017c10a47b983ee1ee21f6c05f07d943f63209020a1f70ee421350f98bea1d0430d50f7839a092a87ac05f21e707e403e50f18b6a19ea2d5c7a30b55171620c86348173027c08780b88b47017c35b85c50406100c2fb85a29117222c7de90048feb3ee43fa50ef8ace4312876c60503d543ae1bd83a29e3b07dc78e8834a1d3142c2868a9ca1cf199433585c0a1cb17942f184cea1c715347b28766a1c3041c6c846478ebe191c2a250df82c2059c01650dd89f213f424b8524a1b7125c28c84d0a1730b6c85c50d9845609a286bc3b907761172869c565101e3f7c2c2480f8706203a866c435219a11723e3c7c710e943463108420a19b17a41d08f77219703540c250c78a7e14ec27b50c5831e430e7cf8584a17f22fc7a683892132063c33f80dd08ed42de2ba90b708ed414e24b85750a32414427a870502a6414a85dcee71c7e0fdc77d4e7d8eae39f285cc5eb03a942c62ba8476a15f03e434d82689067152c7348832a1531e1c7e9c699215139f67e9876690a71dbc42983211cf942b6306874ea1530e6c1f350a58dda1bbc68050a38a9a206a84fc49f0275427603781e6a1330e242b68770a12f10f405750958b6e4262849c5530ecd423e0ec81e10669421636e83e0a1031b7c14c4fb181ba3ec283fc57b09d141f630386aaa0f715242868582a0eb04f425b480f8aca203a3b4c6610aa61da2838c553106541be37982bea0c31a6c07c84728ea3140c3758750a0bb10f407780aea0af19f479950558e461ca481ac66d0cce1702792c5691e4940be1be876ea0570d9437987649157209c4554ff383860a8c16e40c981923fca80ac22501f21aa480a5025844a40561cd8268a017070c16e50098d0a1dc27f9c0bd00593fb615082e09fb717947bb4fd38f9622ea3ebc56d103111363eb844c9ee70bd47b7d0350edd0afe1b282bf0ec91f7640187dc9e8307a4351815a9e7b18240f44f3b8d320e6c03782689e6f22fc3b84f2f854e126c09d4f258e161dba784c24b1deb179c0e94ed58c9a1d9a75ac1c305bd3a4624b84f49cfb1bbc3a84e7780de00b2734c8bb104e160a727c8190dd6230c7a890069bfb19bc068825097930e1c1c48bc89bf7141c2c44df987121dbc573cf4b031d0afe7b782be911b230c7a8881a90fb0d54126487b86a20932433c5510dd61d9242ccf690ec9214e3d388c49097212c25944bd897a151241ec7170edd20661c1880f8e1a1dba403c29d0f651fde42988c68faf203c45d47bf916e1e9c3aa46ff9172207c228468d84961a2e11486728bab015443d446b8bc63f4c37d4469898e19f2158c1530e0a0c3a0c1c5d71fd902762f0804903a1016e021800f1ef64222018c06d1ea9000e345803100b6000c04e8e4f1bfa11ac2348183005e00d401b80331d6a) (ReplayFast.packedGroup 6 0x13bc3ad878f22ca24a45f44bd399ae1c2c66a47ff829e042c0ce87ff06de0eb41128f590f1e1a6c81b91c301ba182c3028bd316922e7c1c08f4f0fbe231c3eb8b9a97a72f4c5f54be989de1d743af85c097a72edc5e98be9063a1c3471382031da53d6635482930c16470a623c1790495308e8e6902093d30fd4719499986de497a0a7d24f029e2d6a4b6c17922f1256e2418450829f053c198928a899308fc1ad430b808a02420a7d24f029e2d6a0c4d1e31ebd053e5ce836f029e070c0ce81890542077475a82dd0dca49b40bc814d02fa050c7b1824f06b240a43268fd91332256c7b089e9061e03842b0855102a6062c3ec87608313070c1b783ad0312087430281ef00de0c2c16e920f02f2093c361878f0af61322185c1c30312087430281ef00e200941aa82a5226e3d8c2ed86c321fa03640bc82e31eb243243c7830b0e6a1ddc8ce418983860dbc035924b03de16e492e8f6306aa44a20a7c14f03122c7a439cd31040234e20c4c36f075a308c150818900e225b4187418986de0eb461182a124da07ac305830f04ea06223d0c5310f4106260a981eb0c1216e49108bb7070a06243ef88c724e247943c48c4b189e49d4623857502c621cc23b527183d6182408588430aea4132611cc23163d49be360815aa41f0dbc942414fa4de0a84938836f24de0a8403881910326057c0f585b70b7216b43049235241e0d6c81481cd029e1be416f52358a8611da8f2c27d04ea31223ffc06b0ffd132623786fd099125b613a836f05424854382896d24422edc5478c4f0eb6463c39487230eee48d40e791e50bc6093a947c1111c414a367f7903d04a14a2e58f827515d9308e13e8275184631249108bb70f12312c627870d151d4a262ba846c8fff0dbc3ff90c10122073416e928786aa092a925c1c306de011c022924aa45f15d491751758aba45d2942c1cf0bba0b7a941c60b00de07aa7a5cf4b15a54a06033927d012149fe3018730a4fb006c084527b87c2151293cc56b071220f40ab921aa4ef0e147a55275870e3c92939c2c906b549c6187860b03d601bc7af526f83ce42740388f5ea4db0dbc0e6814905b94976069925ca4d7493c5ad5269808a092a92fd25f01211dce3828772a4cf01b47f75265839e44d2931c0691d52498600e8172a4bf430487b4691a2ca1a4434a9161239b1d748e6525d86de05e406091cf05b9496e16e81791ec540e610e806b20713f560358fd49e971a148dc8f4b2131493e1cf924f23b949662b49008a4af042c0d6525586de471c06c82d30495494e82d8ea89f4308947d0525187323d728b2c66d22c9493e0859249044a06b47d0c3991f414936069824aa4973d8c1aa82dca49309e458f524781b248ca8cac55d232949162ba83970e5648da921c071216d490606c91dea47f21dc27a523d8afe0e747d6523b86c21d9291cc72b0f0948de34b8784a3d747ac5cd5235a2d60d6a7d0c69b1f41489e33f9226a467070c12752318cde093a116c22d23a148be8e284f4a45b072416e522b83920b8a8f0c6a50c16465a7d6cfad23c2465a906c697241948a62bd908ca44f037484652258af6488e34b846ca443303c0708bb6a43f4624464521d81ba056a8a6c34f06aa453290dcf4b03190ac68aa82b1031948662be869b020e423261dcc49212630ea908c37d24213ec684c8fb11e9d3e6e3548f9aa42f0d3c16e52158ebe08a41ad52138cfe03747f151b98ada46e2908c8b1117a454e8a99188a38f03648e3520f86de0d6c16e81cd205148362bd83e6a4171b9475a51e38206478a904c385031d481e7a887669d4b0414752520585463d7207dc10101f53f3e1b882a3028604ec1708fcf09361be2865c14921954616070838523093d0684e8f40a40714d40c25201a07a006481d51ff89a61b943b251fd8aba3d828b5c36f047a45aa8fdc36f0cda073c12951f980e207aa8fbc6f905c147d60a18149005947ce2bd90a6a3e32e6c18d8b48a343156c8d051ef879a11828f6c6e5207f0dc481f51eb864a2bb28f4c6410499479e1b783550592092a8f2c36f05be0b840e7817d1ec217028f1c0fd00593eb68208fad00de115a651c2790522328a8f0c7c91f5a01c40cc51df8abe14528eec2911731476e1cb857b07d547665c7815715a5475e1aa834b05bd03ee07d802ca3ab0eec23b51d385be0b8402981d098e7196c6394f9b87363e6a8e8c43b07c53fe6112836f04d22ffc12680a500de070c0e68ff91eba16e48e7c2a3005947367ae82a50b81472e2ad83cd22ee133a8e4cf4d031d471e2af8184a31f1ca48c751c58a7e11b28e1d1c104d103ae1b882a107361d6c394872301d60d6a8e0c06f03d9415634b857b072e41543c251bf9fde40f47b151bd854a0d6a8ddc3b9084146e6070818ea36f0f4c37b85eea36b16c42d68734a36715740c251b1877611b28cdc36f233546be0388faca35b3d8481451ab829a45e28d4c05107c9469e0138172a34b1b742e051a380d6079a8d0c3cd08b9467e055822ea33b1464748519b849a4666161835aa32f15fc1ce8784a32b05340c251938d4a17028c8c28b052231228c7c7230b8145f62ad917ca31b08a430b518b86ee3d928c4c7a90745461e31686c8a30b15ac0c7518386f6063a8c0c37301b209428bfc39506b545f61e68eaca2f7055c2b5818ca2f30dbc0e1913705c9))))) (q (q (q (ReplayFast.packedGroup 6 0x1a8c3c240d781ae092a970c6e1093e0ab296fc313256508ee1be823aa5bb12842534e11a5b2046408d8e10a5b739cc0888e46a5b3399c08a8e46a5af1d74155835aa5ab3d3445f8fb089730d7496743c18a1e0f0425c52d386ca424a968c5ad0d554b3e1be92cd86420e8a965c811117e3c92964c70d07060c5c14e9155118a200c17952c78dae1cc291cc39724714b161c5832f07594b0e3549024a5831e240ba52bd9e9a22fc15883551f614ae62f0824ea5670ddc1d152b1871a4ac27d8c3891f614ac61128f58a2f70e048bd4ff19162206a3eec3992565015e02b8ff085eb055c2b582f50fba0632957c0eb166938962ee86fa9a570e341d64d2183ee07d47124d1f877a0ee42674cd9809e013416e4bd39a3e2f4c66c4d1f9a3e34ac3878d209a3f1c3438b8d1e9f470e647d151938d3e464a930d29924c2036a94ec64308ed4a66010801901b5497e2b6838903193d3e1c48f4ea4ab1884212523f97362e142878b6aa3e347c45ad51f38d5247ca915c69b211934363308d0ca1b315fc0838f97886a1aa42394e5f8456030c4564c4f8bc21774171414f8aea48fa075c14f01d60cc49624c458a32125c573c3cd1f2d281e2f18674930b182c39a40eb81d6053e0a78b07050a2d6a11dd21f0ee103ae0758b9c843f08ac84b40eba4be0dc41c6823b05420eb40a780eb05c205240a1821f0f1e1d6c1ad822b130a4ac210fc371054240fc92f838d033a488492a81d706ce087a075c23b0542497c1c68371075a03ac95c925f06e20e3411d80eb140e06740a792211cbe458492a925f0dee075c1b382a1043f0a0410f4a0784be46f210fcc4b188a313c94c40eb8476497c1c68371075a053c10f80eb130b26141448a0681d71e3c1508371052603ac94b814915cd087e92f823b029e087c72fc2a10b7e16cc37c8e5983ae0b3210fd25f04760e34372925506ce497c1b882a1202e053c72c9195029a1bdc37a82cd01620b7496092bb036a193410f4e5985420dc492f814f15ce052494b82dd0df2013c8de818504ba1e82627cc4f05622eda573c2a106e22b9c0a181d70fe52b9e75290d884772e7492a823b255d185e2bb8784859b0dc48ca814d253908ee92f823b0d3624a40a78b0724be0e3416682a52456461a166c3711252497c1c6901705c20b7c0a48143258a072c95d822b03b200b211dd25f0d3608ea165d099071215b4573423b833a0dc49108929029e2c1c92f838d075a08ec1aa82a505460b341658269258601bc7d4918703b61cc430b92c7232a417c2f18e5f1cb24af400152c79cee011410e90b98d8618a411692c08c2f0d54134806f054624a4326866116f2157c8658617229a4b1a11dc929029e2c1c92f838d258a48b411d814302fa05e485c81d925920dc480b802d04560d6c95d85e31aaa08cc6cb52c98c9a198428a8b78a58f00b41158439257617a423252c5829e2c1c8c3c28115d91fce16e929703a108ee1b8814f160e4b0c16e81b5252e497c1c690170dca0d9c95d9187043f087c3b187f304754b0e05880b3030a157c5bc5187a4be0e341b89017252e4aec115922d029e2c1c085864d0cc22de42af818506e24b0437a818101b6461c86652c18b824afe31186c8a5770dc48de92baa57b0bbc5a4522ba57a0d5415182691d4a052491552bd86e2405c16f81cb2577076c2e050178ebe405a95cc78f0eb6097c1ad46a18d421a9c2e052b7892e146495ac55b079a133a178c8bf18461d641c081771e9a22fc7a782f101ba1ecc10f826882bf05940af802ca567041c7f380712551436686c92b183c200b2178c3830ada4554178818ca55f0a245cc51bd8eba46f2956c04d009e0b8a955d2ab18020a2462452ab85020a3c63f52a984d218240f650cb8abe0dc486552a78c5a1b32952c13b031118e636b86390df14a8e24b84d509a6146419352a18fee139294fc49f0a8948b61b8814924591d3e382874ea53b4a5c05082dca53721dc27e42b18ada0e2415852999162219a158cf4d117e0ac294bc2dd0bd60b82934c57b24d14a5638284fca2ff0a848bf516f829a40fc17182a522dd4a4e16f85e723a54a461b38866a517087403581eea50b179c7b8416d80da05b2938c579033149ae2bf92698d2e429a92fc14f163e09bc583525b8ab6117292ac14f160d493e1c8920ca497182c398522187221e241d6520f8722483a02cc543015a10ec02c521b8bd21172907c789241947ae2bf8f60a3231c3c24a82d58ad60b52675d191184e0a3c67551e5893e13f28e8c4250a4947360c9816502be46b28ced1eb16b545e61238184a2532e647fcc27d163d21ee43d83ac9da7181c27e44c986de0b0c2644eb186de07349264e2786de07349344e1f8c121aaa348c57b07ce0fac34e918e829f053c348838d0732495a66bc0c1015d308e33f909897d71c2c5474691a4d6053c1d2814f06a20d3c1b7869125152fa681a8999a3a217023ffc43525111a460e1925a8b630e242b6921b2131053e935814f044a042c3ff833124aa2fac2d885ad0b6a18240f2860513322bb4366867317d23fe22d8c331065607b4012822523861a441b781750d422bb461185b1039e1cc41268eb117362e645a486111e721c345cf4cd59c9a07dc70f4beb87561ffa5f4cd41040637d23ffc14f044a1ffc0e18f6303b224a492e47ff86de053c1d687ff03c6) (ReplayFast.packedGroup 6 0x1b241e482a115012a76980903a950328e475f8f111c7a39840ff8237022a293a51ccd0915322a7451c8a810ace431423c838115050f2654f86350792474a54fc5dd0bc20b7a54cc11b02323832540ca8115322a5c54f854f21a52a7698c8a9ca6570eac72753298d8611742ef8f769edf0b0c3c942f79ede0bda990c54d1fbb15245c54ea39f0a1d92162c2c50c5a160421284291c9e0cc410e87b5086a4a2428f4a4394c629c41368a94858b4c8452182c5084a1b247ee8ea2858b189c31086c31c9e290c990858124820f94211851f0aea46c403782c4a64f0e1c1c18bc6a64b152c2a489d8a64725244b390d312c5290e99085811486109421486c90a3e1794944843507c9290e31386210d860dc499092fd0586160452183ab074e417c0a181790a2a0f94211851f0aea46c47a18ea50b761702990c58105864bf41b88149030a1e4c1d59300a5fb14c497e513f8aca44fa82fc1d120bd49ee1518357054a49ea7b2c371239e47d417049998abe1172162c6c306e206741d583a7058a3fbc7b242c586e20b1482f814323ea3a9405585bb1331417e3f9905f05c5393e1618a438b021e4a51cca39148a28fc5268a43149629243308e4ea63f43bc98ec38907022d4285cc6f521714c6e00582e2a63311e455353178a2228ca98ac0cb005943c62368f430a7e14d433d86f709a939e61518e78a18716b4878418b8ace430c0c553138dee0b7a3bec6f50ef93d060378f40955315342a58aa8a623386c26882db099d4c3e21583cd07a619ea00dc01b0032042274fce9f146512f626084bca61b1794364530b866e0b8a984d25503dd46a631684289f1f3be478784031c793d062bd8f411f560e5c3c24bdb9f1e0b7a5d8c5e523510c7618e8bdb17720c6c5d84f9f9f3e0632976c567218606328ccd2ed0a0e14345c142cf859e4662755c75b05423aaa983c5630b094c160c8813a94ab121c23c8a54a6072b942888af0a5db2e4c2808b889fb30cdc16f4ce59fb233942868cdc97bb15342a58bdca5d7153491d4a51a5da294266dc54d0a96336a161c2c325e143a61b88c51a39e0d6a604c8270b0d2abe8748aaf0a222a625fbc111022638f2528cc0925d629445fb4c0998a230241408a68a6033364956905f0bc6177436452ff8b6e16b437c52f78cde4902979cad70a1a2b3a7b2d1bd17d1321e1c28381190d2f0e89983611ec928e651c84811785467e2b3837b225516ee1b885bb233e46f25edc32506322f52161c6970af60dc4161812101e603bc8d891f525fd2f463fa818e97670e14877431d97662f6c18e8bd085870b0c3c4912ca3ef254c49f907112c9471e520826f177d325e2438481192d46b62408c2894a309ac1378a509a1315342a585491a113f66283850119bd3eb606681ac91272d5c2868b5e91232c2c2838b048ea3159c1bd90c48daf224c5c9850516dd0c0617086d711550b0e16183010af60e747cd8fac86030c0416183710eb60e7434b91970af60a84391872911220d6c90a81031fb21d448d688aba52e47da3a8c57b248a1d6c1b8839d05860a8434b91970e461ca41ad92151fb20c0444881031f361c140cd878906220cb48d691c723aa28945b08b5f16aa2d645ab84810a0e22ac3a851d5a3aa287c977c2731435475613c828b15bd46b60a1817d23593f661b8814d232a157411e8f6105ca1bdc2e04fcf904e1622180c2c30d2e465c1b88149039a30ec069824b06aa0b947ec824e85874bcc97783710eb60e7434b9197247a0a841ad92f711220c0493582c291231a5c2bd91d511210c0607e919f0b7a16bc8f1815f1f9d0b0e1b8875b073a0a841ad872303360c0422b919f207616f42d791950586062437c814305c94bde1508697232e1c8c0cd92f7065a4bb25f9c28504f20a2c5f952eda5f64bb450f52a594660c6c51142c386e20b0c169835b030a467c0c885330b7a4a92325c62d0c954bfe0c292fd8a6a11b297dc279050a2bda97cc48709022d92448c4571122057a97bc371029248b494b82e1059a1be297ac56309c94bbe97792f3820e4bc634b815aa5df066c3c492ae915722ac2c451a78042469a976c26d04e6293a975c27504d6296a957cafd162a09bc51252ab917e3d3411283931f6149f60d28a2ea49b06945db8a2ea3b30db496251a59ed21d9a894c6ed16692ede5db81752251331e8ec8b48998317ac37d48079982201c6634cc18dda3302551c0371545343668685c0a303019c93e8092a2b7008c0b64f4b838a4932675c55d09a1009e1838cea8047009c01181089db33d848d285449a1b41ac014810899d704d436f82ac989b0c5c76c42f587020bd2625c373238d2ede5cf92af1e962edc6754c3b8aba0dcc069915a976f2e649558f4b1a1a08941c6819d051e312c6268bb70dda0d9496a88b118761d8c3269180a5d301c47d44d0d833a2e6458f83871a1946e61c391b8a5573d2c95552bd87264af2660c6eb19814776029824a9e9747747a552e782d23f9a972c3610ecd4b262ae8ea09e972d6c0758b3506da4b140ce8ad3173e2d249648b9a9a4f19bc8c04d0f8b5a179c9454d0d973e3d2c58f4c7f9ee219049684c7398e6343c641865d1a4d31ce63f865918e531fe6868c7e81af071406b52e380de40f268bc3970af64b8c34e8784900f1bbc68b437f86fe201a36dc6db0df54b8e2bd85c1231e)) (q (ReplayFast.packedGroup 6 0x19cc3af888ea24b0d848a7913f10d621d47a887a9114f48ec39f83a28967229c91d44438a1a1bac2a98757092a158c83d886910d621247a884b30eca1d8419e84430fa543ee15286a1229943d684c90f19fbe1622876c3891e4943361ae92cca18b158c2838584a17f01bc8764aa1a5062a82264c387227d0b4e264853705a5217602f885c83fb07f489250b9806a43d210fc0ff043d0aae15592dca1170e248a04e7d86c239f2835c57508dd417e2b690be9f2715347c9485386fa214a7d2c37123ea473c1724f9f8bba49927bbc85f09e53cde79b899d1766259a79bce2307123b361c389409d970de48ac4e238aca388c2c24c8b86fa0de41bb8c8a9d8f434c5934ebf8afa03dc8464e0995ae141c56840b58a2202d25f3c3670ec92f6e16185810f2606940054a818aca159c5de4a53a42241c251cc361240d21ce090815a8c77177c51c40778aca159c2b18be68017294c2c081ad15021a3c349869b0d821afc03b8a530016160443984352196157c4cc924121ae2f6c0a684c307b218ec171916f03a12f6e289851e90e70eac1b88581074e21cc1508bdb1532053481f8e09252e1bd48b585c106b60eec72ec53d08dd2f6e29284250f6a2f6c16e4e0986e22a640a6903f19b24a5c37a80db00524082439c371074e3cf40f79173004241ac8de9167045d16ee0708bb2895b15942b38a4c8793038490441eb8222043c0898e0a83d314f491a40ab8aea13d203bc5bb0156002c75f8a810d7e1a6c3498e5d0756459c1d3924103d607a403882a1061e053c25686d7226a40fc03b83c88b77002c937442b8236046470443df9f3e161a055c00b058616040558a810f260da434d86c10d7e0e9c2ae814d153219248de842b07be10d486b899907b245a21efc87707bd10ae87d842b07a645a21efc4d309a21bdc02883dc81572a04349869b0d7e19fc2dd8a53058616040d683a71cba21cc68480ab25e63b141ef8389028121ce1b884350abe433422e851500ee3e92055c371015619240bc9299237a22ac15081ee815702ac4394ec5975214445b94bb188b62ec275fca53225916ee52985ba9cbb39745404be98b8208a45f442d386de0b4c8bc4bf797ee39ba743d31b09a939e629f853509a539763608428981330244634e4fa27a161a711cf3710d121362c2884d09cd38362b2902e95430bb472e90b2953b10f42374a818016056a2ddc5810c75002e00586c10b76393c1d591670b3d16ee995800b0d1e1a4c34d86c11c9e0e9c52985bb1a1a45cc2cf48b5884a0ee41e785c0845b1ed4212401186fa0502005c00b2656160411682c30f2622d4082838d044a0dbc0a68a9918760044361824722ce497416e85b915410046364824d07aa004245ac00b14a64b8c54c43d58a7a150c236422da656002c1618581045a22d454c837101fe04143648793074e0f5454e843515020f342124a9da18640ec66c804f043a2a821eaca990aba05341b883d5064e13441de8539093600b486590f087ab46ec1ea48b58b02002c1168a530d9205342ae8a992402116c21a846d084a14e42ba852309a108b60058a5326561b0c11684350ab6145492d90d7014a0f6c9718105239e3d9485c82cc845b002c361932b153a08b445a4cf38aea46c245ac14d1532313c45a903b0dea007c557c6050b812a861aa82a123852a760058a5324022a661b8919495034a242914a5fa62e289a52ac49b1cf11df6152877c90e728a451b8a27146a159423c883314390f56215930f07aa1d7c3228c50858b238423c88dc80b321cc0ff82031b51002e02c92f714a6393c1d583a71a1201641b782c501ba0b0c0378fef237a002c75880ff22ca1be47b291b10a7a15d427786d7263e4c8a005c5811c9e0e9c02c836f14a60b141d5806f1fde46f4292800b251a46fc81e810923f61b0c05686f907924a2436b43c987920f1c7878e3d1dca3b142078c3294a706747274a3980a23dda1efc3df155d27ce2a6854913e522d6956903a8ccb152c2a48aa08c970e2487743e3a38a13f21efc487090233cc2868cf6878f29548d68a528017002c1e383df0bd20b8a1e4c3c903fe080472443c99c46080c76540ab953238f408a8e6080b30b1405586d70aea429c055858105861e4c0ce92f30ace0e9c1628aaf0792037497c8d090b0e21a44358f4d1ea23d3c0c78bab06720e043b3864d00b22d42055d32b07920dc42c082c50a4a037416180ab219610d42af93290d9219ac3328fdb00de1e4c7ca83a7033a05e481e84cb03ae076c8de92bb0e621be44558fa909f2192c1f18ec71d0e3e3c45a89628c97234c4728549263d0f8e08d84871c923b344e941cb8c4607ba055c3c906e2160499582c30f260e9c0ce80ab0d86430c10e806f099607240e5867b0ebe16f41ad8c51054203fc0f740ab8b020b0c3c9819d074e4cac1b88a9d07920b1429280dd0d92192c02c8a391c7a3b947308f11089608dc08a8a5e80b31b243148623054201bc0eb83710b76343402c810901560f8a1e4d32b058a03741618e0d15022abc97c83710b021e4c684819d25e6159c2c3886910d63d347a88f4f031e2eac19c83810ece193436483c905422d42706c371219610d42af93290d9219ac7ed905f02f23e52540c58126560b1429282c306e203742c08793033a2a7454090c31c1a4a4c15091c09c1b178c845867a9503) (q (ReplayFast.packedGroup 6 0x1f26e0c3b91b82222a2cbc3bb07720ef4848888b0b2e164403e8544a1230ee42cc858f0b2a37147b050778c2a0ee476d840b04263bea5d9c5b90b6618ba30ac615077241da4f4c40f13d1254e6f580f901ba254c5d98992a10f40ec091926ea0ef41dc71483f91c5541de20283f31c6518562068614a0170a841b7900aa077009400f8092a02706c40d983449fef0e148bc4fd78b32163c2ca8de31ec13b062118d7d084139ae09184229c070eec91147778b7216fc3bb872e9be71664776458d8b2616347b04deb877615f407b846e93f727ec2c24dd786fa0e8a6e0c5910b2e3d824fdc5650ac6159c2b083bb12b22814236846f0d2e03dc4fd848b11d124964928501124136be49a8507124936b6490850d126935f631680909ac7234c24089528e831d6c2b98f608c2b0ee420984011db50bee2fa840b0b921d0430a42f985f60be2322c6410c8a09a26adc06b0f99330602e8cc08fcb017c01a87e49a23172c30c4cc1806a43ca224c3670cb615343b34447846600ec22481bd1fee02e20c1c4470305316e0f98ec0914b172c0fb812a9137190496886729063010c84348239b661d346fa4821998635f2402d20724ca37aa3dbc59926311ec62408d108d0f18241ea45ed8a321ed22f5c11f061516761c3854d227d018e0318fd089871b041ea40338a7a150c236853d0a8600cc2cf846e85ff1d743ad860b05fe1cc2004c053001112466fa873b1c09116647a865911c10ca66e180030896356a16dd2ad1a6a0fd46994205a0264c6c69b41d580ce397203fcdcb1b760fc46ec407d80fa01fc6e483f11bad01fe20283f31b8d01f66da8db707f236e2019c07d006608341058d351b9610546e3407d80fa00cc6e3407d80fa00cc104820d03e2368c6e5811b0d7601fc6da92010c16374c3a183290c3901fe03f85eb006607546e6820d1b9601f408d81f10ebe081422084470cf6091c6a642058b9200dc88c900483ab0834019807f0bd6372c35d820b0ebe150c3ae85370c9a075422e84251b6a11144e68cf520421b220eac07d0066046c1068dcb0412368c0f892010be20ca41d441c996e22d943308afe80ff01fc03e8033041207c40ea8da31ba2046c1948e6a80ff00cc1068dcb03e20834104803300fa17c4900820b00fe08143af875d0be6046c0e485e70b8210946e789d10d7e37520e4cdab039237da102c6bb03ab00cc1068dca80ff1ae40f8807f1b4236ec6e0811b03931d2430e888720d2442203fc59d006e11148028821100a046c248407d8066082c69a4033841600cc03f8d331a6e083410580331a72172403e85f703e21aec095889b110622046968f87200647140e485e71a7507262fb875f1fa247140008d3b2226091c0e4407f8ebe150c3ae853d077217b4810846c80fb08341058033263e34e2019c20d00664c5c106803303e201f441887b7260201fa03ec07d240217c486a407d841a00cc02f8dbb006e07540f8807c83ab017c3d6900303aa11646f941d580be4c8c26b84fa8393110433d403383e21d7c3ae85f7080600cc1dc85ed2402408430581c9114a39ac7eb874d0e8637ac9668e02839300cc900860b0ebe1d742f683b92042100c2fb805f041207c46d68db10d62130c62d4033880617dc02f820903e242440198da11b5e172442e81d50392070c102888902561ab496e8db2840b00dc44188871f0e41a4889807b0882042c08a81111a9240ec6b14033a12207c401982db10ba100c02f82050d5a1aec96e8e0485b7017c0f8875d0bd641dc3d78f870df2129434341d58eba3302019d0911b82100c2fb805f03e23b5c41888230f6e221c03e87b1075200cc6a58dbd1ad60b6c0ea47398eba1d6c305830d0e71424620185f700be08240f89091222e3682848c1f10412100c2fb805f10ba424495d53238eba1d6c99152bb8bee222473586ad25754c8e305872ea63f404c69b46878b92103c343531b8806371a98cc3ab0e6d39762a18e5ca61f4c3c6dd531787fa3762987c4091bb14c0608d8dd8a5ff1c2c70352dda532375a452c40300be2292966c5ed0eba4aca261c73b240e36bc26192fea577369c94c8db2a567130c37c5077881e41da956c403081e36d24ddd0031fa126e66e283f71a8126d64dd89b50e1626e294cc75b0b321e3a93fc75d0eb649fa949c4c70df14a0e6d987431c0d49963a0874d1b61497692e83fb080e36d292ecdc707ea36da91ad23507ea0ffc6dc52359b92102c6da521fa43e0ffc1fd8dd6a43f37242088dc6a20b150c29e910501250b4603382d0a413048c42a52078e861d046d352018ebe1d741dc85ed0b813f5e30e8fd70d7637728e9cdcb1b760fdc69c409580d6083c04a42c988fe19647c9429985920a628e2c3f1088a173c76b80012009470e7f292b2a24b0df42a69124a37f1a140a05179891603848bc51ad86ce196c7c951798ace1534895506d86364aca7e3c4351f8d081601b82050bee41b44444ef180d21f32445c88b1de20fe48bc5195819e1182445cee31e0a10148bc4663889600f44458662a2f33bb41f98f009de33bc41f88f16a2e7487c817516f8aca3024817516b8ace161c7ef9154954b45ac54d8479154945ae243848119e9393e2b28e4ea2b3156c267514d890a122c54b487b86d621ea8a0c351075944f632c8f3ea26b15640c24f538aaa145c7a9488fa1ca) (ReplayFast.packedGroup 6 0x5ec1ab803305be0cb45098a05136a07b2502ca7b1bc126d64da870d0e1e2812509c5b90b7e1cbc1dc88f711c223a4478870b065125fe2de85b30ce615641b98f61058f00cc12642658b7216f4355836d0cfe09943c789290b7a16cc33992bb09fe0b1c2a38de30b123f0c0d682250b66007c1c6836b075a09348cd821703a50b1e95d83bb01f211bc2b0857509fe0b1a132c9290b7216f435592bb06da13fc33f83bb04ca151c07c846f0ac215d43c782c7834a0b1a3a1c3891c450b1e49491890b0a474c4348705117e1db450989cb142e45344b34265925216f42d986730b721aac95d836d0cfe1e3c78f8f2712fe1d0c7958265058d1d0e2dc83bb0b7e1cbc2ba911a858f378c8c484ff0b660eec2df873b0e863ca476486f90df612f416385611eba3f0c2c1497f92fe28528fbc3b91dda3c041fa8f1ea3a716144348f4d117e47dc50989e523a611fc78051f79c4642648fb51d39426272c4f28967140a3d1423f84e31e550b6e16d91d2a3ef0df44a650778aca159c4b34fc390d221ac45f8f5123ee42648898a16932300cc1ac834d04990db61b692bb1bd618541dc8fc30846274446e827d13213f0e8438929077a0db41dd857d08de06440558daf0b7216f495d86ab0eb637ac012801f01263f0c89b92ad0f323c5a7e1c19d06db421c33f85bd0b7216cc1dc8fc320ee108c2108631011e086c80686ab06da0e343c783ac9f87421c30a92cb129e26f44e8837b1f8621a4494894f0ace26f4143915d12fa2734966c3bb0772157c06c845ea597421c2dc85b30772108c2108631011e06b27e1c8bf1e9a421c49483bb0ace063c84c80dd1f8611ba95dc3bb0afa041c23745478a8e23b424089de9a3f157468f52ada10e24a42dc85b30772108c2108631011e4034956854788fe151a956c9df090237ac47649fb93f616228a6c54d0ace1e942de85b30ce615341b08767212609ec44b89931c070dcc701500d8af600941dd8029201a11b2242c48511da121c4e844858916121446e4aa5954a11fc8a652258772489485d83f524cb100c715522587723b6c4f48efaa42f0eec1dc86bd1331481e2bd913693eb0e6c4fa51eb86421bb438284b29fcb3f941d151c38586483262dc1f718b546262a6854b13c544de2af8f609c5b0cac7165109877648927e1c57b12793bde1d2835a9cff485c1d64e03819a3d9a675c75b23d50cfe1dd83b90cde470a15fc3210dda0d8440d82bf117a0cfc8c44a0987760ee42af8a01819e117a4ffc0cf153127d634c826893df3d6c87549e78abe033c0c249db819a3d8a4d4c37d135126c61dc83bd19d526b61958fc290530da441449a986ba4b2c96749a18f2e2eda17ac29d062e1c3c17a4995a26e3ad24a9cef7096205f473f48e591ca265413c89c090530a8419582e08a8f122c47044af8a8e276c4a9886487db120423f85470776233c497886525fa37ac8308e0301ba19fc79b43af870e388a0e0cf6122121d6c2dc85bf134212940e0872f0a3e381c0f686eb142e1c2c50041ed8eb616fc2dc872f1c0e3754015802513fe138c6c3819f02dd070626b834d00660d5c4d084a50056007c1dc8dc5096235e40a882df240e44242e98dd50b7200941de89a907de12bc50a86e705fe13f470385fd05fa070441483ed1a82083c0f641c1877237140198d9f008606bc2de85b3075e3e1c7dc90cf1d9e070432a8441046219ec6ff44af8a360d340198357094a00ac00f83b91b8a12c46bc815105be12bc27f875b0b7216fc3758a09142e26b43828731065627244d7c37d227d26b61a6803306ae0b7c1de84fd1c0e095424849a9a4ca275437589d2934344241dc8dc50ba600cc1a683571342481c4d482df135a49941dc8dc50066367c02185b9077a20c441287a3037e07c417f87f109f926b64f7875b13ea16e42df89e70e5e4bfa4d0c3b9077a13540a692ad135a146493289a0935b1d6c4d889af0b7216fc39792ff13594ab60198d9f077237142e98dd50eb616e401580250b7e0adc6d992ad07de1464418872f103a381c80180651b0e0bf40b952ada4ca275437689d2a4cb37541dc92239b8a0fc46f152078066367c015801f055e0aec0a88d78a2130ee46e283bd099e44246f6520187760ef47028544a38b22c441c51c38abe036423251b190d645e67a88838924b24942c251198902161a843c5592232421c2b88dc10d82166a88cc571223215642cd5119a22e06a43c851178ab21d02889c9e520e22632843c3b9084241de30a8916941b3da4899498792ce03844ce497f941a19644f04897912e277c3308986912f196432d897e911715bc27a47c5912e1f140734615a0ee444c1f785b90b66445c317907707de18544459113210e445a83bd1130c2a0fbc012801f07e6101483b809691170ee444551178772445c76f84111db5445e1ff83f91dcd444e30a83b9222e44641099112a23318541dc8edd222e084c78184071df1445e30a83ef004a007c04b5113a2263b941fa8f0ea2270fec1f88eee9f9f3f3c45d4e2d86d2488230ac6151c59442625489209c5b0ee48848e2d1c6a0fc471e5109877244241fe84091db944261dc8ee507ee3be21efc56707020f7a879d1c30b11435e4ec86eb13c143562ab90d69b8315c48d845978e16000a03ec59707760ef403e8fd70b32163c2ca83f11baa151203ecdc10772)))) (q (q (ReplayFast.packedGroup 6 0x18d41dc803d02de3ba477e809d0056084c72083f7034a01920b7c5bd0b6619ea04ec5bd0b6602744788676813b00f4015807d07723bf47908ee91e320fd4478910680cb27344be801f0052036c78d88dc807b00f4015817b125216e42d980652212462431a858f0c2a13fc04e816f131626342b2858310d221ac45f8f511032206c4bb897507160cbc15082b1127d05be0bd892900ca00ac2c7861509fe02742d985b90c6a4624884816f13ca278c2b2858310d221ac45f8f5110322f9c40d89b30dca435c4d2832f054240fa0b7c661127101960158bb2807b23c4225402b8b66007c1dc88e9007a1094015800504160742015c3b9007a108427f84250b7a16cc1de867711d20fbc44b817b125200ac01283bb0b7e112c2c68efd1dd23c642eb878f013a18c479186f9094a130428c84bd106233ac3bb881d02de000c80180651d1118c63a4873b1d860b04001409d80fa0eec50a89e1131220cc2b0846c807b0ef4474803d0772108c04e80050b7a16cc33b807d0b72007c0148631011e036c49786631cc916362de85b30cee163201ec01f0052069406d841f0b7a16cc1de867711d20fbc03e85b9077218c40f8844b1dfa3c847748e631c8217ec01e81151e6124fe0ce893e8cc708cc48143bd82f624a488488e907de01f42de85b3003e0ee4014867b034a036c4a68423084a13fc31681d1000a0ef40fa8e431c1638ac72085cf0cc5253600f81a5004a35f447843bd877a15944b848e9834a01f40ad80dd077611b42be857b0ac223a427f817b1252358c8c490ef0b0a0e244358a171ea2444a478c07d0b7a16cc33d86c891d30ee4211842102f624a4012801f11ca35f42a348e580fa056c1dc8e6a912f01f41ea4779804a0ee48dd84230c5a43023a0c0331b26362c2548d9a8b1f27344be866113a915662b284b18a9a0d9c1b6c7a50ecd0b1e0198235000907061ac82c6832f0fec20a8e2882f7370403ec197125206a40cb8929222e01f44e585590b1e3d840198359069a24e40bd867f03821afc258824d21aa25344bc89bf21323da483841c180fa065c49485590b1e3d8484385b30b7e0ee40e08dc51baa378c1f8836d137901f60cb8929033e01f2258c197033e24a203ec07d09610db628e86f880fb0df449c858f032e24a42ac90870cfe01f47eb8599212207043728741116222fc1b690990a36253a3a0c361210e1d8c91d864d088a154486a89cd0a3a27622c7c1971252163c84341c1838248021f6c3590066092a1b6d0990ee215a44ac419787da1d042588565032e19fc1b6819d23121de21f6c9130e8212c40cb867f07da24723bccc0921323b343b847418e8237ac47d84b10aca065c33f83bb21320e2446387df031e037423785751b5e462471147418cfe12c43a0817b032e238434d88d7070e152c71182c5004a007c1dc84ff1d811d060cb817b09021a6c4c9874104f226fa3a0c481032e12c40bd869b132619fc2b283870ee2231c3ef91b9033a358a162c2c50902121c4e6472f82a206122cbd29305b9164e7768f0107ee391a258c17b221224f2257c369135911ee2b2876c87db152c008436d8d3605ea0cbc197088205ec35683bb0772485c2af899908be1afc7768f011e3e47dc2fb85c904ca001488781f111123dd44408001137509962e4804303ee3dd20cbc3bb077226640cb817b0d7a19bc32691090cfe0ee45048265142e23dc2a6848713ae108434d84ff130e3cda132c17b04ca231c3ef836d12ca23d48dc869b13350db613288c70fbe230c7a8817b0a9a1d9c1b3893f11aa46e434d897284cb15940bd867f21321dc41c3869b128109868d29098832f37ac0bd864d0cde06741308197131623d414289c8832f15340cb876684c305ec337819d221222c445f8261131a272c1369219133909860bd867f0aca1dc41be83870d36263a0cbc36106ce25e20bec0f5255105ee0be817b0eb6065c2bf9136832f05ec0be8a09201905f60bd826102fa0db4494857b0eb6151c7b084ff07da12ba0bec26502f612c423d817d0eb6481c3ad844b032e16cc2df83b90aba1be479f895313da270414389808b1b112c79344b184ca05ec1b687790962164c3cc44b18eb63d8223dc17d08b316f42d986748897225c508898b0cba278a132c1a504ca05ea1dec96912d620cc4b7417d82f605f40d28265833a40320bec17b222e1e640be83b91dda4b343ad85bd0b6616fc2bd900d1ec203342ae86f90ce6399c7948f270896435c4f1417d82f6445c3cc83b91dda16cc2df8ceb0aba1be479482651bd605f447284b11cf50996354817a84c305ec1b685950e8107b60688fb482f724bc0bd85bd0b6607b486a92cd0ce907b60f6817b0b7216f435592bb06da13fc33f892904c24b34144898c84c3122c87a92cd051224fa0f6c17b0b7216f435583bb0772233c07c8865140105ee2dc85bd0d560db42d983bb0b7e19cc132857108de098407c817b03da147428d872f125e0ef447b88f108b2165c47443bd8b6616fc37c89391fae120c2cc859521ae48020f6c3bd03da277c476847d23ee4a642c641ed8b7a16cc33981ed11c223c422c847b0c1e3c620f6d03b03d90ef64e889cd11ba120c7eb41eda44a11f424489de82f716642de85b30ce616e4015801f077616fc1de80290c5e18c428e851b083e1be4397897f01b615647c18f6102a2) (ReplayFast.packedGroup 6 0x375404b8df502fa164c6f6858d1af200cc6cf84c71b8a175c1f9902d103a400c2cb8d410956150429b84d104aa11a41608d87004a33ea2cbc78105fe381a2c9c0971bea07e4263817d0b1a07c429b85410c0a11a483184d50a41131e00580971bea177c248c75f0eba2aba0bec0971bea07e41088dd5012e37d40be85931bda18142e2922282fb025c6fa81f90eb605f426b8211264630dc97f8c3282fb05f404b8df503f211a629e854104aa0bfc27e430d80863e1c7dc88310de606fa0bec0971bea07e41088c2c812f07e417f80971a82381c186817c875331c43868c5e82fb375400584030bee00cc6cf85cb0c1a1d740be904b1a22124435886b71c02449c6ff417d880600cc6cf805f006a221c834807b0236378a04bc30d03f20d641a9809700d2083c17e809b20ce468c0be905a812f381c6ea853d0a82361c27e84e31baa07e4107806b185a025c1fa804b1b890c3601981f71b3d07f633e84a5106107e62348df503f20c341d48d410066367c0fe8dd488d307e41868db30066367c1d48d41069a0d5c2348ded098e381416f82b7197210046ea44c780161d7c3ae85dd155d11a60058db30b7207e418683a900661d7c3ae834d06ae165c16f8cb90c0a17046ea85df13710c366d9830d24fe381c39f87451c0a165c6f6430d9b6600cc3ae834d0eb60d5c6fa88230e924a0c6f68e050e6218e42d684c683f3375400583a91b6600cc6cf875f06b21d741a6835703f237d430285c10bba177c2ed8a9f1c0a26e46ff824d056e08d462c41f99b6600cc6cf83a91a8207e401a875d0a7a0d4c3ad83570a82100c2e5830d1b0e0c3c66087af1f72217c23481be861b00cc6cf83a91a820c3494181fc875301ac6d985b3075216e40198d9f03e60d3429b83570a82165c70282df0ff2084c3e68c1f183a135460d459780661d741a683570b2d16e60198d9f0eba0abc15b8e251c09165e2ee85971c490ea66d985b308d20ea2263d049098e0b72234c0331b3e0abc15b82b51c0a11a46bc43a99bea16cc6ea85f70066367c2e58db303e616e483c8dc500860fd40df87e91f723ef44418831200a18641d484a508821ab48648dfe8b7337d46ea8db300660d341ab8e0505be1d2465c83fb1bc516ce3ae853d0eb615047bb8ded1baa164c2d98db30e72381c3a284db1a0516ce6ea8ded0a7a15048398d868b270fe46f1458f808e3ffa2c6c1f10066367c0fa8d5b1a81160e0058251049a02947d945618722185a1a5c35506960b7214ac1f704660a522a3c00b017e4c52063c00b018e21c222ccae315e20c8457043bb99ca2d6a19dc00b0bce43f200ec01d20b105ee19d83a280570c4495e401f8e16214a005c00b02f624a2005c00b09fe007c68f8dad0015007e00584ff003e36b40a689b0803f16cc2df86fa8017002c48983bb127a160400f802a877724d4892893880fb15e40d6402b80564032014c48b0b1100962718e06803f05ec4948deb004a007c3ad857b23f9007e00f84ff0a8d007e83b801f1412037407c918900521612012c02502f624a488489f3003e37ac03e8dad01ba03e483b89fb005321a47a6802911f501f603e8cf2804b009488b8921004a002c2de85b30b7e24a46d687990df20eec4e289c7139228243758673227a26fa1ddc07d007224bc49c88fb14124532012c07d1b8224a41dd802512790eee5049324804b37ac4949077077621a445f8f4d1bd624a483b807d02b6037407c8f4f004a11622a3c61511ca245a1ddc07d07764a2449244c18ea2096c71144778ae6128a015c07d221200ac01c44598016257c8c189c48057002c3cc40299e9e063c1c2899c804b259c8048940801706940ce800b259a00aa005c17b12521164470854b0016151c469802b004a00a423b8109201a422c47b447782f624a422c88e10a96002c2a388ed005601f41dd903708ee235c2bd8385237e23da17bc29d05ed1166015817b125211642a592cd123911660ce817b12521304806907708b221a47a6856111f511660bd84591251158603e802b206e03747a7893c8983002c03e85bd0b7216cc1dd85bf1a1a11dc2bd84c0877b0e2c1de44c1925e24f447d9277121112f62b290088963122c242c387237d0cfe066824a803f01f40ad400ba21224f4015817b125206940ce833f221241dc22c8869117e3d342428225071a21ac7a88025003e3ec44b289631032206c4a4894503ae12bc048800a890b01f42de85b90b6616fc686815a88b301f41dd8585251236ba19fc02b02f624a419f91888897159488c43bd865601e21dcc6eb17cd0b16385916a83a315345f3416f87560872032cfdf20f500f640d85071cd100ae481802b00fa0ee465f807d25fa0ee40158ead0c9a056c06e83bb08da15ec855803d251201940bd8929125e1de427f816f12ca15341b3911113f505be27f893d12721534325409d81f2056a032c02b14120a24467403d922e00ac01e806500fa21cc04e803d02f624a42dc85b3090a18bc912409d805600f40328025217901961dc845908c100f60158897226e15841dd83b91332193450489170c2a13fc0bd892900ca121c81d803c80cb235425888f4807b0ee491286c30b2500ae0bd8929005600f41629189077601f40ad80dd08da15d42bd80f91bd60194291861480cb275c5e4894f139e274c28390ee807b00ac2dc85b3013a)) (q (ReplayFast.packedGroup 6 0x5e0018033069a0d5c020806b012e005c16e90bd006636541ac834d1aa6092c1198af8802f025c020803300d636546d481f30016011c0198d95035e0d642a18093024604946b280af1aa63764223809f005a00ec1198def025204bc0dc8d830fc61f9c0308f8d002e02e41d884410baa36ea04bc041006601ac6ca8da903e60ad404b8d711b7601fc02380331b2a024c0928d530306376204bc0331b2a0adc15a8df1074235c2020c0331b2a36a40f9834d06ae34e410e809705be37c415b8c17261e00cc6ca804117ea08d4119813a812f00cc6ca8d39006a36a40f98dcb012e017c0fc8dbb0bae2a8c2668d7102f2354a04bcd391b960b6c20080971bc907e6019875d069a0d5c0f4c3a10bd20b7437d413b9aa60c9c6f740978eba17a4959407fa4ba01fa017cd531a9e0fec6a64003805e150c29e910d000600bc0259104805f000c0208097004a00cc09d81e903f2001443c8d951b2e34bc6c6811b0406017c2d1802f105507e63ad81f9040a07dc6388215110622047dc9003106a000401a8fd11a6908560fb82151bb6371c35b85f71a2108560fb86bb114a1874688870905fe374a0fccdd91bde34e46e5811b0ba207d41fe87e483d301043af85e50cea1afc1ea413b808200cc3af813b0bca0c9c33a86ad0d7e07a40028d951a5e36346a38d990406227a0f4c2331aa6353c6968d4d0236085209dc033027607a408d81f91b2e37bc6e686bb042907e60f4811b012a014401982350d7236546c6820300be20aa0f4c0331a5e08d469d413b858e376a04ac033012a07e46cb4095846a08cc6aa404180660d641a6824b064e0702001c097006601046ca8dd91b76175c0018231012a34e4204811b03ea1f946e5409586b20d34019813a8007025c0208dbb1bb2009411b80970082000c01282550f6e00cc6ca81f51a7207c46ad8d7100d636ec1ac83530a6e15046f284d10956319c141823304d602546a98c990d7e07a41344255812e01046dd80331b2a175c0218003004a1d7c3ae85370a821edc6f282550cf6110476788250f4606fc15786fb1be2133c25482af0eba1c046808df10dda33fa12ac0971bca00cc6ca85d7008614dc2a085e321ca37c484484a9104a1e8c0df90a519fd02566f2875f0a6e150433a8a0721ca37c42548cfc8083000c01280330ebe01040028db70086175c0fb80951bba17cc358825524ba3174132888308823e1c7dc867b106206fc2f184a51bbe42941868d0484ab00cc00281f71b6e010c11888351f72220c92e8c5c812b36dc01980050ebe1afc04a8d37081e0b041188679140e11046ef8ecf1f0e220c12a42c1881e1afc019800500861d7c7bd883508823ee433988830bc6377c12ad1210b1902560ea803306b2150c1a6853705810106001802500660d642a1834d0a6e010412a80950d7e0754160c45f1bf107560ea8e5d03d3011480e4095880e00cc0f48d9903ee02541e241e98d7600cc0f482d703e2356c1608d671b3a0bec3db8d9285af17cc20386bb0a6e150416b87b70e82133c1078c2a85af00cc3ae85e30df21bec25282d71132359a0f4c5f3080e1aec3af81f703060994688844111063ee488e82310cf6178c222846703d111162e4804308d235621e2c0331b32060c6ab4255804a000c02084070d761d7c2a1853d0eb60f1412a8d3d0d7e446c70f4255806634bc0fb80430b921d7c2f98c5d04ca220c2208f871f7220c488e81bf046219ec2f182551a7d0f1601280030082101c35d80330a8614f429b8541006e046c10183c5088a1afc6cc90ff115111162038a9b004a1d6c22243c58236009420386bb0eb60f1454d84458756069c3ca43c58d76046c10a8203080e1afc88a8dce84ab0c3412a40418066362c02082331a960f146998095808a049404a43c58066362c35d83c4808300cc6c586bb008234cc1e2c11b042a36d2020c359069a00cc020813b8496002c02283570a82083c6ad806b012a419c09d80c8808300cc6c581f70d760f146998041041e2fe21e2c0331b16105401a8c6b106a1afc7dc8dbf110617cc6884003812e009401983590a860d3429b875b049a11740018d8b1b7636f40d785d1046a07dc1e28c6f18e231944bd8bf918da194c1078d3305fe00d46e188350bea1c1c2d543c59b7601063db9234800714dc2a1845d012e00cc00180410bde0f142638445000a497426144458016131c35b80330ebe1d74222840719ea130c3648d9b0b82181c6ce873b19ed131e0198359069a09346ca8dd9046a111463283f11b950f16005875f0eba131a020c097000614dc2a1845d00660d641a6824d078a01042fa925d0b1a1114632823505fe36722c6c2ff1bc10f16012803306b20d3412680971b2a376411a844518ca08de20287b71bc9010629b854308ba00cc1ac834d049a497435b85cf0066130c002844518ca08dc6a3804104060a046978125152d010601986191eea220c0208f871ace0f1416b84a50cf9130e35b85cf008608d478e40038066376c6cb8def0d76010c2eb81f7080e130c001888911063e1c7dc8831037e1294157867c800717d417f80028987002c6f780330ebe1d742f78df70986131e2f885c0898700cc6cb85d70086222444184699f0e3ee41868831037e09563778d0483f308dc6a34097804a1d6c1ea86c1012d05f62618636812f0eac3c8402583f2) (q (ReplayFast.packedGroup 6 0x2ff46008bad0aca120483d92d510d10c361c68369075a06ac2a1853d0eb641843c742ff8a06464217dc7f503190bde0c3925685d71414243858885b7053c0ad81530cfe16c216bc8391f0a41ea163c6a9206d0b062b1820485771c9c390803a8573159c1e442b58aca15243d28838853f08947b3833b04950a5611280c101fe425a132ceb1037d09562b9878b07220faa122c7c50d1108fe24b9050846f15dc25142358dda0c8425942338d461a7401d421f847e09141ad421590ee4142026c3fb091a40647e8400b814a0134005412d825a0bac14f87d102b908162a4858483fb0f4406a845e806315ec21d869d08e5002e005803083f7002c87d41f980163d920f4c00b1f4907560058be88393002c8e741c1801631420dfc00b21d106f600591f482bf002c0af41bb8016345a0dcc00b0d4106be00591928313002c8b4417f801606220bec00b0d2104ee0058ea4825f002c8f140fb801603ea095c00b231d049600590548193002c73b40bb801643f205cc00b224d02de00590348133002c8b040978016437a03fc00b21cd018e0058f9c80b7002c0644055801640a201fc00b204100ee00585c0805b002c016402f86d239fa012c5f50b8e21fa010c54d0aca44fc2c283391d45005e2a6856506d9000e00b860d000600cc04b821d0042009434391f8804b005c30680030066025c10e80210a8614f41a9835722160102010c017005e081400580250006005c010860d006600bc10e805909fe1d7c3ae834d0eb60d5c6198c35186e1664617854d0aca434c2c28c2110d6078c7a885c11036305c9898524805f009400b8021005e01ac94c84ff00660d641a683530eb6166485e87370a4a092c01d8123034209a433f86bf012a31a46378c71178215343a1403b80160d641a68033049601ac3af85430eba14dc3ad85410132026c04981db03ae012c2e0873108be13542f1809518da0ea41948c64805f01ac94c86ad04ae183401985430a7a14dc2a0807f009642f4049802f02160a5445483fb0009008600b800300c6016c00180330eba0d341ab81e90016016c00181b900660d5c1a682df197202e402a8021007601c47aa403b837200cc1ab834d00060b7c65c875b1a0e00ec29e83530a8200fc27b830f1a06334438b83151b6100fe29e875b0eba150442f4021800606e40198357069a0b7c65c80b9007607c400b8353004200fc0208179043d01067d5830f03cd00fe0f8860d1de2016201dc03b007e15042a180330a7a14dc45480410006005c03181b9016e1c142798d02816f002c01d803f0a82150c019853d0a6e22a402080170006018c0dc875f0eba367430585c10b861eea020c03309ae136c26e8d9d0e7235ea01fc00b0006005c031805b037200cc3af875d069a14f43ad83570a82172c05b85e90742170416e85f10c16186c27988831f72010460b8cbb196e06fc0ef803f19561c5c6bb40418016005c2e5800300c606e43ae875f00b602dc2f485c10742182c01d80410176136c3dd40bb9b460ad46b64041808236c205bc00b002e172c00180630076016c0dc80330ebe1d741a6853d0eb60d5c2a082df016e17942e085f10c16186c27988811a0630cc6838cb9200615a40ef813b1986334426d838305ed02de0198357069a000c16f801700c606e405b8dab1bee0adc65c40b78006005c2e580630076016c0dc80b7027602e42fb904b00aa220c44088871f72400c83481bd198602ec0bc8d488177002c15b90b91ab2361469f8071025e00b405d8092816f00cc1ab834d00060b7c0dc82350382316201dc05b0372005c00180330a8614f429b85411b26369c2e581fb1b92018c82588831f721b8c6b783a11bd205f400781bb0076354419380b680b706e400b800300b636e40198d931b4e07ec2e5875d1b92018c7e0904b055e05f44418f871f7220c488e84a50e02178c05bc2351bcd016e0dc8017000604ac2e5806300b636846da81fb0bee412c4418881110e3ee480190690dc6330c85c8d6b1afe34cc023807101261ee40928d4a80b7018c02d8da303ee17dc2e5885d209602dc6988883110235a40bf90031041018e3ae853d0eb6150442f880480b7172c3ae853d0eb615043a681fb00b6018c0d7885d1ba2072402185cb0eba3e1c7dc8831223a06fc25282af0e02178c11a8dcc835f172c69a8d3f1f82412c15788831f0e07f2031c1fb0b961d7429e875b0a82018c0d781c9910643e442f8dd2835f016c6e880430eba3e1c7dc88311d9e44740df84a5088208c415787010bc607246e6406383f6232c02d874d0b961d7429b85410bee3f0482582af110622047c390031062330c252806303f235d40d787010bc607520fcc17f1b01018e2e5904b11063ee488e82311f0e3b3c22088812006216c03181f91a8a350c0bfc12f008e05fa0fcd06502f2357a095c00b0066150c29e85370a8236246c588a90e9a17242fb8005040204ac42d80b71102351c6b39003009a330c0318d7b1ac2029401841d59ae635dc2fa84c28373487c00b41af8cfa410c268417d9b4e0adc6f4413b9ba20adc6d14017802e00943ad813b02fa060e314879103521e3a09dc00b092104a63af85db0ce502e601980b91b12366c15c8d668173404415b82bb1ad1027e3608636812f075472e80670246024c02385410a6e14f42a18f82808300cc6ce82b51aed) (ReplayFast.packedGroup 6 0x19642269092811f067c0474741833e23e239cc31b17850f5e055922f029e127424f86c1084206241eb812e8e1f1b943b386c38c9a472a047c08f11f1162e2c5803a8d43069c466452f82ee0edc1da852f0fc206322f4c2db0ad703740c78a8f0fbe1c144638c230a4f1ef4944440f829a3d4a1a9c36121d5095615d84d30bd2436a047c9370e120e7c387891f04aa15ac491808f06a5095649b82550e121d5c35081770e72149c3ed86770aa6246c0d3840f0d862332293c70906f6063c06e89330e06154c48d81a7119a09e429389068e7324dc12a87090e1e247c1bd8361073e24ec49987070aa6246c0d388cd04f2241c39c818f01ba15c41a9922b0f211ce67a687df1022231c8758745205d1c3e3ab8177076e0ed42a8870f0fa622c489989328e1f0dec2b6856b1276248c4998bc30636243c18a9245120e09ec496470983522442383c75702ee0edc1da87d30f8622c4461923b0e7a4552381c3610eae05dc1db83b50fa6204445890eb0e9648ea1f4c37b0b52169446187db102645540c683e921d5095635083b31e0a09544918937126606a448886fb011e247a37dc3b1076e1bac2a8900f2265023e488856f0d42125c047893b0f0e24b437d8287120209ec80a8906811f24dc488836112661dac8af8791102243ac83684b906220c94487890b11fe18b40eb890704f209b44668901011e459a380c1a70df70a4446646ef8eae0edc1da87cb1cfa231c35787708dc714cc14b425584aa24ca272c70f0702055c16a42558d420ecc49b82550aa6246c0d481a712222334272893b081e1b0e148892c8a4f1aa48a844e58a4e1fdc876425582ee15ac3ab83b707660ed43e187cb1026213c45d84e50e0a1c2c49d825512221ade1b0837b114d1a860bb84ff0a3614744918933123e15ac49b855107620edc1da87570dd6212c3f746878af23a422d7c36920450b360bc91dd02a108762bd923683ef071c314821c809f0e5454c819d03361a1c2d7819f033a1a1c1b882a1029a2a642ae8395202e0b340fb917f009e1bdc37a81e300750b36343819d15c61a847f382cd0d0e2a641ca8bf30d421ada166c19d03361a1c54c8395059a16be35086b714a10b36343819b14360dc41ca82a1202e067c0ce819b029a09fc0fb84ef143907de3ae80330e6e165c17281f70dee37d4302803a820303ec0cc40a1953205341b882cd047a0b72027c0a7072a0a84172804f047a386c0af80a109aa29542d78539005a08bc08081988d6f034c34846a185fa1a1c54c82a106e20b3466c80c102bd1a1e54c814d05420dc4196922d05ba00cc8bf80a70d0e057c52a469194aa05fa343c2a1065a48b40ee802c81430a847f682e5065a02821a4c22506920a9c1268f67009e00b222cc70308b111ce7a688bf08e519ee4b692328cf3154c2254677876a0edc3e145278a52149c38584e48ceb0c6c18b8b2a8cc72ce41898b5e8ca7201c6628d150de634a2325c54d111a203a321c37d06c244942a683a30e8a1d2c42c8e0c8c6b152c22546318a9a1b5c2c2431986322d4a30ec29d20dd186e38b89ae8c2f15c485346158c824a722fac5e30c8600ea2f9c2c3227117c606791de8bdf159c2ea45558aaa14742cd45d78d2e48a22eac48b2359174642c90ec8b9f054c94a45cb838e458a184c6cd0c821b3a181c30906060d6a03dc2a7213d00d601a85cb0f5a1f8c440807b20020a2430c45c989323f1a121c243047a0c122e2c1e10b8a0a7a2e3cc5b0009171611285c180660cfa2dfc321095516f627f84d2843f00cc10f41fd8abe07f217fc38105fd16e620389e88b6700cc3f643538aaa0d4a2d6c0471d5116ae1b58d2a83d70e6c0f545a38cd246322cbc0331b3d164e8d392608b1b0e6c7ac41d58312075229ec5db1a1d13de2ed8f9e859f00cc167417d872e05f226dc57705760faa267c4970a3202aa266c5752455131e6fd8fdf21d9130e2a68af2897f054c85b44b3844a349a255cfe50b0912a60689230894728e4409449187360d6a19fc373067d11ce8ab8f4e88d32f6c07544678a3613e2207c573081d11962b990a888bb0c4c223c36123161d92222c54d08570d8419089ef1035103e3c3914287ab153497583c59f0a431217fc15705fd0ea6286820487433d44851436d8a9a16121abc56706ce0b221a9c51d052d0d3627984f50e0a054c7b9433b8a9a4312194c4bf08c90c563958292861b1c9c11b429f87260894134837306b60a9c154829f03ff0304069802c83d71a643c2411583d610ac70981151ca907ee05d826880b30c341c680591eba08940ff8f49039e013c0fd41ff861a03640ff830d048e0b8c2f18329071a016411292050ce6190418a4329861a0e341128369237a0164902916501320c5606980c8861b0164277838d1eba08941b48f630496073418681c901fe4aa2186c369044a092c1c68bff0bce46f40dc806f206d07fe112805906d20e340bc91e706b507ce0f9830d040207fc70e430d83e63a741018e1883e707cc690405986d20d5c01982dd06b2311c0d4836906ae00cc16e817906d20d5c01982dd02920da41ab803305ba050c1b4835700660b7c3ae805915321be204ac0fb04d101661c68369061a0d5c01982df06b2150c29b85e9153e1bdc2f1809508ca067402c806b005a03fc057405980660d643ad8059043a293c6018c0517f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x159431884b1044a0e345ca854d15a24b54434858709162e42258c6190a9a12c458e9277172112c65e684b117c518c60e88a2d0c6208941c684b30dde2b4496a88690cf11bbe259838d044a2f9468592d510d218d2318c1d1145a18c45688b1d23723d3443492f70cf319e45bb4631945a2f9465091b91e9a21a431a92f71a1500be0e18f6302f200ba0e8c1d1171d18665f28ca124ee348a0e8ca2d0dde0e345ca8ad1160a0d9c0e882f1168e075c37d41d18aca2e4c1b386c51706153443488b10c6a18c42c281d10ece2ddc27f86188df70a0457546ef945a2c141378b1c869302dc1a4412b86d63aac195812b039e475a09ac13502e51b164338f85075105ce03881728d871abc00846a1902221a445883a306da1d2c97546198dca1b0a306c055212d16a61b088191e8e41b22d3c225072613bc8de85a5932216860f180b68b370cc402c452f8fb6230c8aa925f0e0a054c1de4527872e1cac1f442e989fe0ba228bc6270d9d139e1cb87230f09131639581ea89731cf43b244b586f62f0a226c799176d0fa62bd85a8876f22fc09f43b58abe10d42ba851303fa151407780f3093e00b21a0c579086a144c2a281fd093e04ba19ec373019a0612006c579012e0662003c007001a249a005c4970a2610d4573800b1fd50ba686390b0827f1dc43b7867f0e0a149a06ac0c301aa00b2014c55f086a144c0fe928900da00b411980a51181003649b813f001a0ba449d88f9033a066c48888cd0052141c49940298052247c28689328053248c1b0875b0a9a448c48d8745125a44e416192451266242c014890f05df1bb422342e98a9a159c174870312650ba62b387570a9a05dc1da83b70fa621a40c380070b0e0ba40d688cd091624ec907892c85d30694488413f801a04fc0cd819d05d2233448884810916246c177892c827f003409f833d02ee23e219ec5650a9a1d5c1db83b50f86230c47c8389098904fe49184d70aca15343ab800d076e16942d383b505d204fc466819b034a23e4488817707121c1c1b087c30dde230c3ed83e90ee23d3c7c8889c827f04fc240848b033a246c496891105df4bdc90c92fa85d315942a68757076e0ed42c3886910d622fc3e98f5106820cf43b2876f0e7a24ca09fc5650a9a1d5c1db83b511f205dc3e987c310d2230c3ed867921323d3c909891a801b00342cd8937027e15343ac84b5119a23e40ce891104f20a14148890712023e84496413f8a9a1d640cd84b511f101e62ae849700f1005639584fc801b003400a893680f3146426940298642242a00ac007002a27dc4fe802913860ba428b4029800e27dc17484e71406001c4fb82e912ae0e7401485a113f2470c4d540159276166c174875b0b36153400a8079073a066c477852f11b612e489188df089a23ac10e91c305dd01e62a689610a5e252c1b0807912ba49144a3831b06ee41b422390e3102a1bb432687a70c1a250a03cc96112961bec4aa875b089a448c4a8401580f2005447c40799266166c2d0813f06220c6c487872b072e186403c890a8c3305a447c413f8df61d6c2a682910c32204c40a88171ea21e9c41392e50b12193424087010c1a04fc89189dc8c1b1a8434b82c30e0a1b1430687528e03269c89189a28d431a5c38e91970586250a30cc361073e15dc83683a306ea186439589b72386267a30cc0070b530fac3c286970f3116862a685a90b4a168437682350642206c223871f052222dc45d88090f4e209c44287550b120a2c24386188cef07ac3cc459b800e249a226c47f0899139e4ab819b11cd00a61748957005221ac7a8844904f2260c7cd8996896b0edc1da81770ace20fa1d9c49f02c2050c48a42e98ace0ba21a1c36120d90bbe8f588d885d305dc1da83b70eae15343e1886b06d905664f381ac801b001c493800d0a9a24da00ac19d12210036003892707660edc00692f51f0221b4983400d926e00344878007124e158c1db83b30b36139c0ab82ef11f206741a18910801b12d43ab8007124e158c1db83b505d219dc3508757000e249c2d48015001a0edc2d283b5030e05640ce87d50b0a20fc48888a310d60cf41a1871b1ea21cfc3b2459b800e166c4934677800e19dc49344b5896a24ca350c8f902ee20fa1a1c54d06c20d0a1e2c54d078a206a1a1c3b7076a12ac1a08343107d19de1d983b70ac621322cdcf8110da16122a7c04b1fb514be0ce81a511a112d625a83410e91001e00387088a2f06744ab44b58eb20edc1d983b50ad21c2c4284437886e00ea003c007123612d435092f7050a2402262c52f0763137c8aa40078e0224b41d8800708ef1e1c2b9869725fa166a1d8c19f127624dc1d8856d11f10ec62a988f90eb20edc1da81770f961f0c46387db02bb42647a7808f8cfe4872003c007127611040ae8517096a15cc3c3808f07620ecc34b847707ce0d1c1cb91b51dc613141ee80512269145e0ae808f0a4112e647788e30df623ca25ac7011259057628b891f09fe24cc37d8936827f282c4f586fb141d001e3a0856d02ee0df43ac84ff07620edc1da87770a9e1f4c33b852f1022211c4619155123e12d427f8015001a001c3a6893309ae12e4386813f11fa05722a7c54f0aa627c23bbc4ff0a2e1d363a68932889b0ec41da83610aa611323a6c37d12461d261db83b30ad21c2c9508f248e8b0ec41da8483089b) (ReplayFast.packedGroup 6 0x18e494d410d85ae01942c081ad00260ecc2bc8373021a06143c98533012a0dd40ca812f039a13f497e860704a6112c1aa82e51f16081c2f186ce88970dcc8de91fb03a90dd61b987ec812b0dcc0c28537012a04043e884ef039a1e54127410d85ae01942c081ad00260ecc2bc814902022024292812f02fe45141a88375212e06f4684879308962e042408e731cce04347238087234512de37584b6901316040d68013076605240978581035a15e416b914509f213d4074849d1ed5201e01992728fdb21940c242d78b0206b430581910af20dcc16b886103091f8e85d85b924ca3b6a3cad0c926150b5e2c08013035a064416b42538d56226c12942d782920b5a305c0c10fc501962c081ad00260ecc2bc83731876013c0a68a990182025c08086870a321a441a790dd1542182c0e192c705c9004e2c081ad00ca157c06c87ed100e4bdc3ca852506823e544578d5d0836004a403c065189603642af882b0fda019462580d90abe160440481ac8fdb01943d6c0d9100d01960328581035a061c3f68fe70f5a3dfc5d48bab167a2e34593832106f22f0a3d6c7ed1fce125c2ae8c3b0d0e13fc28c800310623a842c4843d10d621d47a887a910661eb48a28103025e018c30f4833996a33bc8518cf08fdb05a40c882d71876061c3f68f7e85af059c0b082d6904b20940974831890e120467c472f8a66127c397482385222e923d6cc8b1752433459e410187320402032c581035a15e4032855f01b2312c97b88231fce1eb424f87fb0ffe3b4c355482b8f5a209624f80aa8f5b201c3d64823900e20260b087ac900f448c740800280431bb401047fb8c8e168a3fac3d922b11f9e02a88ac80cb019437dc54d0a962dfa032c065187616040d687e702c21bea3f3c065092e16040d685791fce208427e87050d0e13fc2648b1480cb342403247e381a6025a3eac27905222c823e8c2251009112e2b283e30faa21a445f87710fea1dba1f1c8771041094e114825280cb16040d685790896224c03281691fce1f441c384c91c461c1433f83e28f9f4794097406591260ccc03287e30fcd112e2b28581035a0df43fd8793089605a48a287cf101211644038811102e22fc4138e0d0ee2453c382867f09fe431c94447cf82d215e424f88208897112c3e748098cfa15940ca8191025e208c40487051c1a231c41386350b0e122c5bd48098cfa208c069880510120d541148673104a0c3c1078e10904b0ccc29e4823900a20241aa82290c9a19b441187051c1a230c4638f51104e4b9431a8b7e9047208c01d81890c461b32411c49d094d208605584fd09fe207638289ae903313fc0a74815893a13f2404c0d3038a093a3fdc7fb08b2201c4088817117e209c706914f0e0a13fc0838214900f0df414583a306ba0d8460f47fb844a20143fd839901f60a54006480586e63d2a3fdc1611fcd1fe61ae92de8fef2ea42868b8c8feb1c1433f90b68fa334246498c85191e1f4464647ef8a3204fa3f6cb81171a2d4459e8ba909021434189835d21e501962c08793066632c433e80648fcf33b468490d319991f8e1578581056a1e4c33e806519bd1f861458abe8f9f09e4588444b9a121f842258b7f0f9e2d0a3f0c2791635112e225886b04f23d4441c8b248fab18d45aa47d190723e1422547cf86261bcc22345619e7a42cc2b045a58b4a0be23e6ca3d147e192c52447bf954e11fc55a4323864618443df468b8496093c2ed868a8f8b1bb43798b888f7322c41dbc4ff076d1bee097816705af025c02a86fa80cb019466787b9196901962b280651992332c6548ccd09020b5a032c5650f72203c6568065195d1ee66708c4c8f6f15945cb47af901e2d1a3d6cf151f291eae730810f1cdd18360a2860d00c51e968cc8b8e8f47026436546dd8c421b321f0c6dd026e0f823cfc32d03860a84755834b03ba49b4113814300591e2e90892e4860b0c1436f898480cb1204032478585723d3443485670a9644623c0c7891fa51de63ad8435052615ec84285448eef0e6c8e147558a9a161c7c290708ea70d9c362471f8ace1eac15c41d183a22e52302c6050d99074651681d10e3e067c5688279163a0a445c88465172e15b41458aeb03ae2d1c2d48b928da71b4c3a6c6890f9e1d023a4c75d1f950a661b980d918960d6c14c82528e8b070c7a44013822e3502003c00700251d0600387fa8e7f001c867473d800e1e7a38fcb5903520742333cfbf1fb63ed2302c5db06d616ac11290370cce084430291c100761d7417c471b8cb2256a387c75d0371046608c8e568e130e5c383c787241918c6372876083a318c40e88a2d16b20a445c88279163a3e841428b048e0308941cc875b0afe07ac8f0835b0dbe0c1439a42a3872a3d7c380815f0a860d6466b4095844a0dcc1cc9165237a3ac404c8269012a050c90282a30a824c12381c0d924611c060af91cd0df710f466b444f81620efc22746ef81b23a0233cc3cd0a4639e2318c19d03a118661b282c883a307440d6459b8e1e1d9223ac00706ce0e242a68587028221a443588bf1ea245545f387670da617e42e6865508e912c606e85d683a32e3c51681d109622e54568859b17220a3c575459b8ace15345c88b93091617542c38b0510d63d4440d859b166512c60e88a2d172a2b4458e8ff7172107460e8920f172d07465c781d1145a)) (q (ReplayFast.packedGroup 6 0x71c0ea4847861e082c943416386d605ac0b1822d00f6023402a8f63059a480c4234885a1a6132464447ab808a160429284ed0c5a004c44c822c89db1eac2858815008a13b4009422d845a05ba276c4ed074e221244ccfd502b522162c091af0f1d1eae0228013253216042928115010e02343d588851119225e2bb872b09fa0ef4397488d8aea21940ad887709fa0054396885a910b0dac41947ab8f5620562ba815b10ee426c27e47ab808a16042928013111a0452022c5130f560114285c1dd00f501163d5888310e6053c009850b008a01a4049862d042a40e43da84208a17221468492f917ee142c38f819d25e51eae009811511060e9c439836b0f56021c0468897102a0d5402a8163061e1c94396820b016e093a40ac24b04a21d243da8814912f053c00981150f562236043836b033a3e9c3f647ab8026220c684878925f21eac3fb850b070e22260a0867f02b52216211842900a218ac1f2407b83fe05e40b1807a910715d40ad846f0f7a10ec3039026910313e424e903090bf456c0554651832a39ca2bcc6511d51066613e885e815315e40cc816701260034054811490ff4b5c01d48799fc2092a213c5750a26109c3da84971d22410482848738756004a438c4c310a519161c6822506d63de42f386450ce51a36346824e90c32b6c38f8b2683cf427479e81e72166490a42fcc0d182620e4603485d9c96044473a450b9636142c58b443f845200b421f88468c2b179c12886150ce5216e32386aa90b32a043b68bbd0e3e3052429cadf0e3e2afa428c24b0bce0022427c023003605422f3c2510bce092a426d0510a831504970835a9097150c9444847805a07fc05748358a9a152c64d483382c60154181482b81a6006c08a48218916120461e481d88fe121240ad0d1016d2026210804b08511fee2bb8fd28feb4a7c09d45338a6645da3f3c189214d073e0e78627236d0c365ed86510de5051e0a38ae685871bdc3fa42378aea0dbc34b82c323860c3491c829d046e0d3c39081d5039e1bdc7ec47cf831211b2262c57709891ec639584f88f2b18a436445e989fe4bcc3fb856706f617a2381c4810e3d1bce2ba83d7012e03f454e46879e9a22fc334cf4f244e4262325c3f71e3e20bc7764463886a11b44608232818b118c062802c89231d6c11284908c730dec8664207840e312a30fd2a514490d062af83408c171a5c97e45e3954a3c5a298c567225500562bb80148897122c2408b7a8317112c0c544eb89161ec2225c66305310d360b5816300590a7634b871d061a1c8405b81d50c521b1a01ad0030069004e2c0801303590a665a683211651094e2408b7c846b0a445a5417f8a6e0a62009c0130b0205fa0c5c663167d05fe7cd839d07d21cac91e4149829232c467686f319bd05266708cb30dd632ba04ac27d16b901f63868a3280cb0df4434915310e9008652288391479004e04a80210b02004c032814914be2aa403e40958b0206b404a8519092e00840098065155215e48a2817f04a6062c53e8abd15762a2c376845c831715941be818b150e29e4331829d0699062e5108a350c96288a0bfca990c161a1a04ac0210026019404a416994ee3cca04ac581155202540a4d145035902560e6807d946e15942c288750f5228cc8698a7f0c862a2203cd0db208601e2010c0210b0201940098373035a0644343814902d1008627f809501ba160400980651552149424b817f089600840c5870500fa13f2010c235135e2a4c548802114e908d654a8abd157608d453e444b987615741b98581030a051431c417f82fe2a621baca450a1a292204ac375012a1604032801309d605a62c087930cca073433e8a3708963ccc0d6816914ee13e440e8a9086eb02541b98149829216041ba84eb835a0644343437581a603742c08065002619940e6818b035a13e41d980fb0e0507361ba8a2a829316040d6857903220ecc27a8533030a0524097409581ba1604032801309fe1464332809501a6062c0e68179035a19942bc87cf146e13fc38284eb0bc626bc07d861f04a5062e00981530c16062c5208a491496449452641cd8b0202540bfc0d302fd025600980650a3219941b98581012a06140d685330a62064451b8821144902562c081ad039a3f9c2c081ad0af2073404a801300ca146433284ff06e6178c38284fd0a7e127424f872f1e2a011c029866924aa474431381d48cd3093c44d92888cc719d433140958026019428c866509fe0dcc2c08669030a06b4299853103220ecc27e80950e071c142f14669828605242c08639825e06b22f1ca37135e132453445378ce219a401d44638fce00b2225c3330cfa3ccc7688a770cc62a1a1bac50d14650196032851285af15342a48ab080cb160403281ac84a72a545498a9114fe192c53a406580ca312c2bc8003040f03642af8435021901962c081ad0abe0194019834080cb160403281cd832206b2032c0650b0206b42bc8c4b01b2157c1b98703040e073424f87fb09fa3f1483e87fe840f03642af83d11f2907360a885190d0d01966258581035a432c0a1812e802701940098512832b044c0878e668027004c03290cb0b0205fe0d683b3025d043622f912f08c501962c081ad00260ecc1b9806505ae04340bc80d3025e05fc1a791450af2073419b81c3032907364558301102906568a2857905ca) (q (ReplayFast.packedGroup 6 0x2467d4924b09f901ce00d82930e4e1c8400982c7020a037418a92b10d5208947d187890eb60e341b583ab00b20d6c0bf85411f52420402b84cf015613fc225857525fa3d0c0c282bb016218ac08e80730459015e0098059062a0a4c1b5875b071a08942c0835b21020b1c0828fa31f524ac439387210d5215d49178525259215747a181850576172c2fa92a2808b176c95c40418aee48e200dc04500260dac02b801b00ce0c2c7f0804106b2092a00dc01300361e2402b83a7015215d4022851302b621dc937867f0d7e044408a84ff0a323d7c27e8d090e0a02442408199193a16ec5ef41999c4613241c48bca8123162443488bf08f6218200dc0450b02066400d404180ce0e9c1d5836b0bd63f840f9824b06aa010200dc58100260114054805700360244240848b0a262dea048c3ab012206660e5878e8123220c20f85c71fc201a4024c88d1029006e0098057008a01240338091033a006a024c05700260e9c0548575008a144c0ad88770cfe01243c4926f0d7e130c08884ff022a3d7c27e8a810e0a161443488bf10b21db42408c42822b1e0c7538ea8822315e40a740498a260114441882109fe162443488bf078e011405485131042220c27f858910d63d4402b851910ee056c00983ab0aea0dac3ba84fd0f063aa42d6861500920d2c0cc8aee80af004c1d383ab015201142c081150222090c22a84690606120402b86c10c4e18840ea87ff251214fc4258575002607cc267922f09fa34245c08b7d09fe1c14392888483e706441ee40578756109402b81f286070c0c2cf87fe88ab090c11e4303a17e109421485ed0b8d090e08a80450395044608a80a90aea01142c08243060611a40888481097a19bc3ff89910d1e1b043498425116a015c24e8455049d12f66208c191816310c61f90a306ca15941c388b10d8a22fc3f78c388223160423481110322133c1eb84ff15e62bd457482b515c10c0e11e8243802601143c4830309162bba08ac0130aea01142c0846f02b621dc08a8543097a090c36086010f1e1dd48fc84fc897b02a42ba846f087a004c08a8513074e01142c084bd0f1e11a493784250852014427f8519001a04442408c411886306415a8c38897b02a40ad857508de10f400981150a260e9c1d580450f12220c41084ff0a321624438886b001a3d445778051084a22cc27b819887bb006c1b5885524ce01b42d7928d207a3c221e3caef15be12f457a40a9802601140548575033a167c0fbc06f2099072e2cf8f408153011404d80a882232a0426181cb0b0e21ac7a881112146304c38f8bba8223301c38f8bae815302a40098003008a045408881f724de090e1d5857503e6079c43b8427048613f20fbc5750006081c1e341118152004c1d581f70606080493781108607011426187cf10a508f62c0878e815315d405486fd154902a6022863700260eac08881f704020114054887083ef4a3c73641119c7e044473840a989860454058863700260e9c2ba80d926061624435846f101610b405480510fc630c461a871b1851072e608871f1771011602281cb00ce004c1b587cf1c1e40f411e411d8b121f1c08e41cb83960114009887306d616042c183dd03ee14648d441f78aea07dc00183030db50f763e781cb092e01141ee851910bd0f760228855039616043e780130b0611a42ba92f70f12125c1d3836b0f6213f427f870507b91b6e86e87250e5a07522c1c49706d606742ba85830a32217c28584f28b0715d424b86db1056142c27e44eda26243720e5c045002616040e592f703750c1e24e873083770e9c1b581bb0f921ffa0e5c1cb008a004c1d3887306d60c1c0fb862d00de05bc01984ed0606077c312874906b602dc153858289db004c0e583070c5a05bc3da804500de4c22183c581008a004c1d3836b09da06ee0ce81bb0f1e006c9718896837701b4933903d251a1d242f3824b043e0c1c0dd878e89db072c022801306d621543d587cf0e5e070c03784ec8e5f15d4971872f104b44c427e47cf833a004a36dc57500de07bc304904c8397000c022887300260dac2c085250db607dc0e583030aea02ac29f849d0f9d0c0e03681911fde0c0a0e5c0130db616042928045074e0dac42a81cb104a1ec623480ab0a8201bc7f746db8b021494022801306d61b6c41585250db61ec43c7482b800601b40c8882b10651b6e42a913109f1142e395878e847b082c1254045913208f4022801306d61b6c043808d00f6142a36dc899047a011461d81dd0125163e213858f23650f7636d856507ba4554993876e87bb230c4638f510fbe209c1ee8c970b111b6e418858910d221ac7a688bf1ea21b6a44cc899047921f6035809289a3012c02384d08f5b01a4748450b8aba18340c2423d808a1eb411e850b0229109e0b5807a847b0114009823d0a3221f4316842690fb146444146db87ba2b0c8aa8b2687bb0ae45ee84c917e22f3c8518bee847b004c4398847039607dc1ee80450b0204540fb800308d221940bc8497074e0dac26a86db24de0d6c11e816e839700640e281cb02dd211e00983a70b0220543c78577235d1eae00c81c509d918961aa8229061e1c9401d4427884e05ba276c16f0c4a07ba022c5130089058e187820d10f901160228013074e21cc1b585810a4a13b431687ab02c608b4043807b108e1c9439680b7049e) (ReplayFast.packedGroup 6 0x11e023834b1c4d0246009920f002901ee1d681e70aea42d417e84fc802b002400a8a1f04ee28c203cc04b07c9006e3df809121a6006c23f8a8280d34bf426840418a96207200ac009002a286a018c685075d006e5428ab921a62ad200ac01b00260dac00a92c5033a456c01884970aea2092018c04100260dac00a92c5033a002401840418036004c00a857506d64b141c8913107d500c616b80408037004c00a802f00360dac01883ad06a20e4403484970aea1464279855d0a2601e40bc86148063005400d8031002600bc0348497003615d428c84f318761574289888f00f205e4306824f010e085c2144069802600540ce851306d64b140048665008307342568a37146616148698a1910d211cc5334031802600bc2ba83ef001208c41c883e70d3a08a42e181c70c5600c428c83d3084100c60f88a330cfa29dc75b8f0b0fca083c728401b802a006c0048003002600bc8918a5f0b021494018402f86d600ba018ca330cfa05a200dc58100360054009836b0aea01041d6835107222014034886510ee00c2020c20f003500c60ad860710b5006e009836b002a006c1d683910aea056c4328877208a4254323803e803700540048a5f00260e940188aa51552006a018c575154a07c4004823107d600c439382bb0b86071c7808e470bc600143f284030c9500560098581002a010403d86ef037501ee0208015002616040019123037501a6049806921b901062ba86fd002b004c1b585810f9e04741c5801500de132c946903d0bce1d2405d80410f1d0056009836b023a0cbc1c5858101320054046808700f6082c125835506b220cc285830e802b16043c78099023a1604009836b10ee220c00a858f0a490266009811d0232077c088862b041a02642ba836b247208cc345849d032904662c0811d03be004c08c86330f1e0dac197838b0e5618bc34585db084e058a08cc003023a07740ef801306d60cbc1c5816f038e0714419862502320d6c01d82a7087d04763e7801306d6211c011806f09964a3481e824703de3d8c2db82ad074e087a088c22d0a3210a204cc5750552056a048cab908fe2aaa00dca31146e121450f4009802600241b5801b071a16ac0888091044a047404c85a5066902661c6822522ca090404c860483a726448cd4129840607d4759411d8e9246f419a411180260dac00d80090b560e3404881db044a08240ec8fc522c607fc96b80b68123004c00d80090b5608941b580910222044e62580d910a104460488013003600242d580d7871a08941b580d70222312c06c8fc500661fac09d411186620dac11280d71eda0e3481b811d0c12082496b81d3007501ae03581288123004c1b58009022604140488129022107de1b5822505f104a611282e710f1044604881130026002400d84d703ee0fbc0888035932204a46a08df51baa165c101805f0bee00d427d4111820a03fc2d5838d044a0dac1ad81111c2107a608280ff0aea16ac1c6822506d609041698eb1049607a409d81812192127c28c888e83ef02440048113020a03fc009801b0b560e34112836b0556000c1ad811181a607fc0df82a7066902460098009071a0dac1128113020e006c3e8813b25ae4b142d583310a8207c408281750aea135c08883ef04120844925809122c6405c1ad8df51baa381c23586731c0a170c39d87ba82230024009838d0226041c00d87d106d64b1411285ab066205d4001811106b5044e0098009003607dc32282e7022507de0098009003616ac107811280130c0c0098009033a4a040fb40098036002406c8e10860707dc009836b00364b140048303033a456c267836b18960364427833122823d8a181c1f70aea004c1b5801b258a160442a84ec83ef144c004402f8662450401740098f9e0024181857503ed0c0e004815a858f0c1c27c42ab954a4b62121c6410c021af435540098012090c2cf42479fde40f412542438012004c1b5801b258a1f22120c99106d6466c1d642298722136a0e9c22923d1065639281d282330e2c3a440098012006c08c811300d60c2a004c0090036004c0ca86bd0226086c10c887a8227044c96d4195832a002400d8241048e1b3a120c19500260dac00d92c500121a4c94583310d9e02dc120875d0486044c15586df1ded0aae24e875d01a615d415592c90f7a13f428c8ffe855719f497c82ab010e07fa089c11b022638520cac01b0233065408c865085531aac21d846e83a7109c27e40098552002406982c70026006c44d8349208a0dac25781d306050d2616382a9212a004c00d819d0aea3dac22592db24a64a6a004c2c7208a004c00d836b11361a341288351075a00243f642a98026006c1b592c505510c0e12682291c3d0b1e00d80810553112c121cfd525b506be2d182250aea06bc3c792390b1906be1128f6d01ae076c43f813a81530784054835a818b089406b82251eda07640d792d7018907ce18a878e82ff152c845411da11e0312039c38d023a2644112919b06d60d6c2a08072823b19bc3c741158d3605fc07f903680e715d408a81050239006e0398013003616040e5c7cf03330a543c7817f8aea0e34112836b0d364a2481b884b0a7e04141ad80a9023b3ea404886df09f904462ba838d044a0dac2a08115020a044409d41158aea40dc35392e9210613f2088d2d7012102a615481e30691)))) (q (q (ReplayFast.packedGroup 6 0x56c9448f4301ba14fc03680970ea213fc3de82bb0c4e4c34210409795b22b5c5618ac7159e0de439c408f86fa023a024cba116422b545b683790ace025c0248b4b06362e8c1b08bc305f62e1c0dfc153099d025e56a8ba5011f023c82985e880932e843958081009213fc2869051092e2e1a045c54b002a120423c807b037e004c0e28565012e03dc045914516de2dc42d48b40812f002450e826d143d022e1be857501ee056c23783e30cfe10f404b8e23011613fc2118051024d07160cd8a36837f005423f8481033628c20ddc54d06c212aa0d7c37906fa32720b7c56711861f6c43591552132497c7a785850e0a19fc0a980dd05d101ee5aa801500f611e45a9412da0e22bf203dccdb025a05bc2c08527025a15d466d8015162a01ec56483850d2e182c0ad92891e86037429f90ef00da224a0cccb55090228920cac5e50d9d035e1c4819480db15d4267851900da3e9c12a84f28027160429380d7002644e20cac5751e9a22fc0c7818d01ba054c0ad88770cfe1dcc27e416f962a2b245b1838720a6224c047d0ef011e388a096cb55002a12040cd8a2480934bb402490ee80f72d5423f8b5c803719649724015802a04b400d837b0ace01ec58c854b0b0e467c008916f10d2037433f87051e9a12fc0c6401580f60054593401b80f6006c561412d80f62c52072c0cd153101ee37d801b002a01ec096856709ae161c072886908e62eaa096cacd15b62b5c2a585650b0e21d43d4864315b101ee00a801b16aa2d8c564854b070e05040478530802b00540b7807b0ace20d42c388750f5221ac7a88b19164a0d843aa876515ee1b94591835306220d84222906d064a2c44589916d15bd01ee0b7801509ae01ec37d80e516fd01ee2a5807a81cb0dec2b3858710d23d340c688750f5221ac7a8919f01ca05dc3ab83610eca0d4c12c880d0daa0acc096407b802a05bc2b3919f00f61a5c90e407b8b0e21d43d485810f32020403d827b17460d0c5d0416f80362b3400d8ac3002a006c039837904da2b0456b8ad90a9616042938ac702de0c6c11b8bc3159d05be56b866305de2b12039c27b15a9005658a8cdb0036005400491c70ace1c7c0398a8c802b16042938cdb02de005406e8b5503324bc40ca41998ace04520caccdb0ace161c4358f5116c22d7432c8619200e2cac0668a9916ae1bac5af416f80362b22024c0dd02a601220b4c2791fd1058e1368b0c823b09ec5d141198eaa41c4330852b0dfd04565aa8b610eaa2bf2089c26f15f9035e34b914a8037035c0cd801b143d035e0cd800901ae006c7f4411184da2c2206bc19b00362892054c27115f9026697d8a1e812709b4587409184f62e9203ec27b16f501ee13d8b4a80e72a4c3aa8a5a80df393c02bcb3f0e1a2d7a00dc0570012006a034cb0b101e2bea02bc00925f500d618d8b12802b14c48cf8c86802700542c08f6f002500be52c8021a5f6006e57e826f162900562c081ad066600542c0800900261e4c2ba8697232e3d0c15d86270d9214f452840158b0206b400d80150aea1604276401b8b02005422b8792802b21542c0801325e21e4a009c5810f310026009801506d60e3400d83ad001208941b580d7022500260098015003600243fd8fa1022900260098015003600241c6836b075a4b1403584d703ee000c1f780348013004c00a801b071a089401080ff020a002475881bf03d2000a004c013002a006c08380dd02ea0dac1c683ad044a002419a87d102762aa451b8a3525ae1f341c4924b21de13fc4264021803600540ba8575002616041b5838d075a089400490370d4e015c01791bd0fba1fc47b590dd1552133c0108a3680af002400d801502ea004c1b5838d075a0cd410491631f8a1f3c0c08179155211ac51b92a30041011e11280a88037004c00d80150f1216047d08198804300540048013206e19fc01084ff05b60dd2010c7430121006e00980150b02006c02c832b06624ac43c7401b802a1604009801b0f1e0a4c1b583ab00ae124401384ce8037004c00a822500121604010805906560cc40e692b10fba01cc332801b008e28da010c013002a160401081ca808f422c0484021802600541c6822500120dac2c08fa325861aa418a81cd146603740d78a771462008423f8a2880430b5c2c4886b1ea20084298833907021d945444015802600540238110802b1f3c0238013002a01bc004924f146e01a40b18a5e80d3002400a801300de011c92787cf023212b424b836b0b0a21ac7a8811d00fa0e2c962807a808f01a404c806f092e004c00a836b0aea2f6c0238519099e41443d6904d0d7e1b04349868f039e4a34210803b10ca20ec3928fa709a5011e04d81c30662011c43e4069813201bc009801517b6024c28c806881270e3c04d81c30662011c3488167012501a624b8bdb061a1bcc3608068813301bc004801500261f3c3c48a37023202640b1d0531431046697b8aa88133002400a801314be1e243e78a37095a1614434886b117e3d4404c867f02320e2497690ef02a6037445f91550e0a42da08eca6d14de428c5324119949228f48518a4a80fb12b42c28a3710d613247a8807d150e29cc8518a88822300bc25781e6812329248698a3e80430084525406f80120b5c0e687cf012212b42c28869117e28dc04c867f0aea4134037815a8133388c84c83871475) (ReplayFast.packedGroup 6 0xe5c8e14071872e1d6c1b782a106b6089c90a832b24da04ac0fc80710779040e2ae8185089e1352060c0cd065a070c7b1834b044e07740de40558aba03341b98054808f0b4c1ca83731ece2644060804681fb30ec2ae82a30322040c07e812f00c63cba00ec3bd003a01c482387f2835f424c19c8f24833320f45e3927517a9015661d8185028a0214031805520b90216079806f810a049a034c70b0991004e034806f16aa004c0cc40d7850a28a2009c30300d22dec0378b55035e004c80a80d6835f0a1c58040d780d2035c5c04199801228a41428b0081af01a45bf86fb00de2d545be80b386c20df42b291250c861a8440988bf1ea212e47064081810213143cc406f80de01a45bd801301ae2e040cc800914522c045bf85d50ace02cc566419980d2035c0cc8b8081af01a45be806f16f60694514848b033a2b3405a8869035e08a42c4406f80d2004c03790e1159901be034801305562e042b2806f060628a42438b6501ae21a45be81af8aca01a482983a916e902761d0886a80df067400982ab00d22e0403481a500121ab400982570aca24645668b7f08ea2c02034c09d002606bc03490e1002901a604e80130166004c04e92e7035e01a4153819d050a152c5b18b3f070601ba153c54b146e15942c388750f5206741538a2480d34b9c0048a1d161e18d443488bf00d10ab61438a30854f0d7c14292a51bad06be0cd809c82330a1c5d240b38d52041c0ad409d813a02cc5648119001228641428ac08233066404e801301662b6c56c8ac906c2159415482c915a902ce04e8013035e0aac153800914322b0456c8ad5016611fc08c42a780260ab40d7c09d15b615940d28009143206bc560420380122b0456a8289143106be17d8ad8822b1a6c944409d835e16040d68115035e02742a580150ace161c4358f510012004c1048203062a0a9c16d830f0ace161c4358f51001228745868afb051e401c1ef8add0dca1bac0a9833105de2c0a16dc56705b60c3e3aa828914690b6e586861915f10a9e5d391ad161506be04e8199855a004a08ac013013a0e6c2b382ab098a0c0c00481150332120451a8a332386111451041158a96161c08a88750f5206bc3aa835f174e41b45a741af961a2c2c1a18afa813b16040d781ad035e0a9c2b3854b013a2d8c5d2915d10d63d4400d8baa813b004c16d8869117e426433f809c861b0c4495e8afa86170a1c0328b4a835f0a9c0d28009002a06bc5d28a3705122c3a16dc5670a96004c2c284ff01f20b6a153c2a7060644b2153c3030012159c1538a3717562c3c17dc4810ea90a9e00480130ace152c1c482fb054e393c3aa8a35174e1c345a7830783ae0a0457942a789020a9a17dc3890a9628745868b0b090218d4727886910d61c347a88afb10360bec95e43038552004a17dc32b15f10be61988d2a85df125c2ae814d099e3a1a174c6950db90b9e112833e85b30e4c1b98225019a3d9c169c7490b41052e0a5814501da03c401642c18066011a15dc8b120e1073e8a381cf067d0ab6354809c855715dc3c042a981f23642123c32b00b1085e96a8ff0837f0e3411290ae8027085c58c86fb037e085c0098a29048e2dec245871f0481091e10b81bf1452004c9078b8116fa091c288850d16ca2dd48298240848f16ec120c19d159908de2458fcf089108c6463813e845314445b242178026152c123847f0902090411881bf045229ac11b88b111763d344138217033a291a114c1bf0482091c240854b002608a45379071241e3d44538816f033a28ea114c1bf048208c412384810a96004c154920f045222c445d8f4d104e085c0ce8a4c855306fc120824709020e1c153c2a71469085e2b38385031e06342c280dd042d0a9e2b2836720e2198445883b7002d093e27f813e8483091c24081bf0481091e12782a7048e02cc59281198a960462123c2a7049e06fc009824714dd0a9e12781bf00122bda13bc19d15b1093e00981bf049e09bc12780090a961c7c0ce8ac084ab2c2c2868b02849f090451a82478eaa159c0ce8a188483002450e4237956e41c4530422d84de2b02114cabd20e2298a10bc153103108469078b26841f2b648388ac0841b2b5c2888aca841741c457940898112049a104cb0920e22e8a101c6590cba2c320fbcb170a222c8a0d7c54b035d06fe0d28012816b22fc7a6857520be497c05a9154835f15942c388691e9a15d482f916b24be02d629f85ce80f702d45b7850d16cd005623f84811461004e03d8015002606bc5bf8b8116fa0d842b281be802701ec00a8b1906f2004c566856716fe0d8437d858116fa149c22286c516862cbc5ba831b088e05342ae849709561b942de4013802a2c6403d827b00262dea0f7c675167d07a61b7879e83cf13ac3df400b8a32002a00ac4410029077e3368794839f0b6440341cb86de3fca0e3c501058107161cf845881430d540504097871616ba045c75d0b9101f600481d080db0dec17d404980fa2c6200ac54b002a11fc23c857500f6022c024806d162e2dbc56583790ace2dc41b0826d088a1a843628aff165a2d9c11b849716e6457c27f9124811f0de4260406d802a01ec23c847f0a96022c024806d012e0df42b2808f15b22b5c1b081bfa24a0edc350409797562b6c5d483610ace0dec35086c51e9a2e340df8f4480db15d492286970c16)) (q (ReplayFast.packedGroup 6 0x69c3c38b15070a2d7c5128b610aa61a5c383871d068e0e5c3828b3f03ba0a7495386cb0d9a074423b8b530c464614284815705ea148423e80b70fb60b54595814d09321bd4405810283bb1c1c1cb878721661c7201ac1bf0162035c19f803523a9050e562840f159d00d601a8143065e0d0a0a1c56d06b62c945918553085616a45888b1306de070c150832d05ba0b7c372923b1162050c7a682b11e9e07741a880dd03fe425c0de435b86b6154c1b082791d9628cc40d91330ece1d945108a2b0c9a1b948d54035806a0e9c01a8394874f2b7c1458a1e872b09e49774035806a0d0c01a832f833e09e450c403586f60cbc1d38b25164600d4589855306c2111c1d1842b0dca204c1ca8b10874f0d6c1b08553065e09e45198a2308560c6c8368a21088e204c37283959ea23b5433d435b84f228d2197c32f0e122c9a197c2790e1228da15ec6e5094d035e0df80b106b60af45aa8b010552035a15ec2bd15fa0aa4512846516c62d8483888b1117e0a04571882d22aa075c02b42bd855211941ca8b0f16162c3450e828b15ba0cbc2b685a905790e961428a34872b0aa40cf83a705520e54142835f14660e941db881120da0eb21dbc8bf22aa1c341d6c1d714450e561548394874f0a1450c43a584fe286a1cac465071f0a1451b437793522cea1adc33f06b50dd613c8a2886b74abc0b48098869709b457c433f834e06fa18ac26d164506fe058833f06963e840588315067e0d2c5ce8b790aa606fc51780eb166a08941c68ad325822e7c10b8b9a86970c540ce8b79173a154c58f831501622b4c1a58a2f01d62cd49078b9f23721f6c7a8881b17350d2e0d28314867f02c419f834b166a03ac1548a2e869702c418a833f16f206745838b9d15a606945178b9b0dda1da445888bf241e2e7c3eb8b4903ae461a19fcb1f062a2c1c137927c866b0d7c529431596b62de40588b9b062a28bc0758b35066a2e742a9842b0dda0a14569845d160e011c5a4433596b602c45bc8315249228ba18ac315067e2e742a98fa116b62e74569837b05b20cd219fc31517362d6c583835f173a41c445e87a920da2d240cd8ad306a6075c8ce433597362d6c5a491f1067e44a4223431583362d6c58f837917362b4c18a8b07173a154c2158b35066a0cfe5cd8b5b23e22f0c0728b84866b2e6c5ad80cd153203045c2919d17850c565ad826d163d0bbe13e8ac2857b075c57d41ef850e0bba0dac279146d04e6309813883030a4457141398c1e2bc2087cb1516460c9456f4035962a00d459140d381a62c543ea8a1e81a709ec13e8a248163043c0f78b9901622c1c0d28289145d02c619a81ef173a2de45cc810f062a28bc0758b3525a622c40588b9f033a0e9c5699277163e089496a40b1821e07bc5bc8b99062a28bc2418b9d0cb203ac59a92d311720e443ad881f11623d341b58553033a2b4c0da80b101a60604228842d0a560f242bd8b1f0a8a089424886a9027203220dac1ef021e2de45cc8315145e2e740758b3525a62e6c1478aed116e1ff41b58ff9173a1bb41b284911f8a0a6c0da82bd062e075c5a4433583de2edc5178315834a043a0f7c1a9021d07061478af2821f043c0e08ba316c207bc1438b0c83df2e8c5b081ef04f62c920f7cb61202a0c520e0c10f038207bc5cc827b22922c7a0f7c10f0382069c0f7833516f50bf61b9849083df1d6c0f78a3105fa2d2c1cb8ba106ea0a14584855308562cdc1508f5d0fa90bf61ba8ba106ee154c1b0831b20da2f0c2238811170e1b943768f4d166e45ec2078b9083df09ec0f7833f05fa0d0e0cf8ac2867f0d6c142832f833e2b0217ec1ef05223e6c50c42ef852228720f7c361212622f43d4827b0eb60a1c1a98291143a287c0f78a2309de28cc1908a2083df22f43d4906d146507060878b5b034e2d745aa8a2505de2bf40e0838f03dd0bbe1448a24838320b45ae8a25038207be13e8b1483832cfc1c083730eb60e6c248829b05de2004149870516be0d0c14a822506e61f440ec81c103de0bca177c6590aa622c49698761165608941cd83730eb60a545af86eb051e2d5c5718c3b03b20702087c10f173e2d8c5d28291034e28da087c34b021e2e740d3832e821f0d2c19f82ef16b60e544168b55167e0bf42b78a25090619642a983ad106e0e9446387df1e9e03740878451085a11ba1d6c8bf074b015c8aa4395872a20b21d0c28915f90e565129277162a0e3e0eb8343851e2b8a177c33f06960cd41a18291144628bc177835b833e286219fc33f034e2d6a19fc34b067e069c5bc433f83360df41438361212622c413d88bd0f520e8c188833f034e2b4c1778b48867f0d6c19f92bd034e2b4a1adc1a7163d0d2e5ae8b9906962d2c1ad8375833e2b521adcba316ba15b42d48ba08697069c51882791642075c1a4c28b15dd0d0e148827b051a287c0eb8a1a867f0cfc0d180f50b8a2c1a19fc1a3163d0ce61398aee866b0a44514432f96c20c561488a34861f2e54181cbab24f22d3a17ed27916b22e44177c55306c2484400d42db8a9a4b92063ca9903ae078405080c705fa2952169c1a503a1011e1ca8373044a011a153cc7b04da3282151c6c90e521c8c02281d484533eb454c41f9826a115a0c2cbed1f36329a081c52d020504be00981d080b71d6c1cd9205044a0dbc4fa8f3b01da016c87b81c08257) (q (ReplayFast.packedGroup 6 0x2ab43758ab4872b004c2af85770eb610d42a2849d00ce01ec7ee85bb1469019e2bb875b0abe10d494f85130ffe1a8c34e823308c605e406a8c4f00ce22d2153cad504fa2862101c10d005e080c0d282a6841b004c27f92f305860832153c01300e200bc9078575075a0fb497982a717de0ebc19cc67f0ffd0a9e01780130aea483c00483ad00d32b0456c8acf00d22b6a13ac3690729080e0d28202821b0434038802f04ea2b445c9856703a22e541b0826d0d8a2c140728b8284eb2d64086c01304ea0ce40868071086e07441c2858113fe1e9421d90ef01ba09b497b85d7054e31e40598c7c887715342a48d12886f09d419c810d00e207441c289ff19ba33942a490ef01ba4bdc2eb85f118c233a4326855919cd09d6086802f04e90ce6086802f00e209d40e88bd904e609b45da8339178909d689682750be21d74425866b0311109e2a48030884715342a48d1887db15342a48be084eb0dc413a421189161c7a086c071084608441ad80cd06e2004c2af89e707da0432108c21106b70d6c5ac421186e2004c4f3855f021a17c43ad8c7f1095019635986b904c1001e1bd83610ace15341b6875125da005c4d78e2310d60194030865f1ea2001c37392ea80e301c458841f793fe06b2087c743242643ba038c02f021e06940388ac303ee04bc5918a1f16321204263821083ef01c45918ac303ee4bdc57b41f7964a159c1b386c5163605340fb854d0ace16144358f5117ce1b944148b13241e3b1a1cac331244101c61ca812f15862c8c50f8b211632158c225915d0a96131c434886b164e3d347a8917b16262c9421386590c6201c21cacb23086e002403e917518960e542b182db027a16144358849164a05ec58d4437958610b62b38427943e2c8457b85d516490f8e3ad80970996144a16dc54d0a92327a087c02f08462c542138013163a2b0c5918b190ac60f8c1bd854b0b0a21ac7a88b2507aa06ec16d90710dca0c44087864d132a2bda213cb1513fe2b0c5918b251636159c1b086c483ef07dc1ca4423805e44b2161c55b079a125c95b90d105861bd403f858a87c7135c1ca8b22805f0674017406986ce0f8a017c069005e2c52034c069005e0674595440f8a0e1c2c2ce4069833601a21f3c53f07cd01a60ce806887cf156c33c84d4812b13fc95a86d680d301a401785f3012a28921dccb6116ae2bf41dc8b5e87cb141c5af43518a0e0d42034c19b00d10f8e2b286c480d300bc03443df8cfe4232034c19d16c22d8c2a68b5f07be01a40e843df944a002408943dd889228721e9cb0310ce2c2a1e3c83d167d002e89180030016133a1e0cb8d0d8a2ea21dbc50117190ed62be837586ea429a1d6d12306ea212a034c50700d10e9e13d8b36872b141c58e43758d2610d4045818900fe0f6492d41f7988a07da1adc27b17210ce60e184a883d302cc5ca80570a0e13220c2c27b067100be0cd81e9162207a450f81e906b60dd42f9802f00fa158c0c283610d8a2c8458d82c922ea2c620c2c5f3030e0a440c2402f86ea0e7c2f9802e86eb0dd403e8b270a0e0df43859125227e20d42a49175193d0dd61428c550a9a31540598c5686b72c8c0f4c27903d228821a9c54d01650d46385913e83d309e41bc835100fa00242b18e9f146628d42a680b3037628dc1928a1b063607a4511435184f20e7c5198a350a9a02cc88085f314850d3e7a8859a868f1c5c72743438cde491a19fc07d25f50cbe1428af885bb1ca4391807f05b90bce34c86cc847310d42ad8fc904723e5213ac55f04e90b7e2af810c85bb11847e483d9086d0b5671f8f8f07fe38ca0eac1d503124afa15ec5750d0d0a9613f826d181d0a762ba866884eb04344f3426387b6117a113c57b01f23e5a086c575019e10d41da810c842f0d5415281fa83ff03cc01641dd86422f420d9c22720b906c60d881b30f65072e37683650ba106fe38b8b4c81631a14058417b892a12da0a1c37d141a3c92088c6eb092a41d2054c0a902222d72054c27b0151040e150920b247500d601a81a9037d035e585870b160902c6591870b1639015e5d3870b172900d60df80b101ae00d40818b5500ae3e84564405796c211945b18b5f0aa6050c02b8a8f01ba36420a1c2250726085c0a18b2a8207040c2328b8116fe05ec7d08acc82f72df42b685a91686075c112839325aa20441a981c502870dbc2d3410385523e84232810315ae2b6c50c8ad902862b1c0eb87e08287154c1be85a90636111c2b48bc30dca1bb40a181d082070aa434d822508ca040c2a9817b03960774519828b15e107760ee826302b5077696a8269102222c406e86b7151d072e2b6869b044a075c0ef81cb03160d4c408881303b622fc96a8f5103aa40bc1a7826324761c1407482bc8397076411287451ec6193497288bd0f520a540ff8353037a0c440e5417b88ca040c2a98ba9146e10ac59e817b05162bd20bdc361044a075c3a28b510c9a128c8364103946a2eac5d38103169e075c1458af2820715b41bd870d063640bc46288c910061ea40bd82f2806b06fc01a8b551632069c1ba4035837e02c406b8035105a2d7c0d38a2516c2154c58a838501c2040c5b1856d23722a3c3ed87df00ae1c2c4248f51118e074440d8b2b03ba2d4c14e827515c50a76150837303860cb416e8eb5027a053437283c116ad077628d813e8207) (ReplayFast.packedGroup 6 0x29e0948cd48113032c044400d81ea0e64938816702c200342a380a6826f2b9418c8b40826b0f1c5b140b980fe3cd204bc4d70e6601fc2c0851f23323cd203fd033037e2ea2027c2e900fe145c3d1403980720abc8708066807f309461a8c33226630aa01cc2af00ce041c157806704a600fc04b84d70b020dc40cd81d7009e157454c814d01721d6c2bf80392276115c0fc84910d3e1a948da85930e6a3b6437a83e681730abc0338fe7009e025c26b82af00ce00fc0eb87330efa053454c819b06e20e6409a81370b2608947cc81c3049a02e4172413783261bf2027c2af00ce00fc0eb8253012e135c2c0851f233237b415780671fce00fc0bd819b026a494402781e71f0a0b1a027c253012e135c8cc85810a3e0abc0338fe7032637b42af84350a8a04dc0b9403f83d20abc0338fe7012e135c1578067033a057c1b88399029a013c19b813501424a5c80b803f04d1057e0cd8253033a025c26b82af00ce160428f91991bda057c124858910d63d441538165053e0b1e2b184d7072a07bc06d42a7866e498c7688e4b10ba3ff20afc19b033a432c72f8ea902be392c42e83371ffa3b4214dcba717420b245be42638dee1bd40dc42538b0206743cc4249802a112c51441f9854207e2117c75b0f1d00fe8de803e83d30abc0838066831b0b1c27a417b86d20be2095c27f15d503ee112836f21ed029e11588ac812f066c157806703a2004c1cc83b3219603ec72f800c80e714045ba406780e6019c038802f0256029c0d2818d06560a841c584d7045e05ec43481e9012e158c26b86fb0b0a431474f870316f908be56b8ad9081e2b6a0c6c38b06560694150826302f621a40cc417b9e9a0ac48c28a36814f01cc907812b00e6019c038802f014d04462c290c51eae45745be40a7834a029a06dc20916f5029e0cc832b05420da40bd8eab153205340508cd9014e3eec0e180db031a04420ccc56309ae066414d822e833316142c4854d054d0636434886b1e9a3d448c28a3107ba28d20bdc32b05420da42b184d7233207a4434886b1e9a21240cc8385230a06345198a3505ae28ac0a9817b077a04f4180419995ae286456c8111159e2b342258442825701cc0d2802f00e2019c124812b10d222c426b856303d208bc0cc83030a9a16148628e9f04a61b5c27f854d22ea22441b3859a83332b5c19d8ad882573d3445f812b03322b6a170cb4d24f22ea2153cba3091628d214dcf5709163a7a131cad515ae286456d848b0a0e43c492c424984920694039424980e6483c017806700e209240f388691e9a04ac15341e78df608bc86281e6849301cc0338071005e09241c884d7022204ac7a6886903d215ec83f83eb011646d411942498abe04440958f4d10d207a48ba814d075615ec21a808b08da08cc37b83d905c64a14756422f8ac637ec2c3854d174d07a60e3856309ae46642c2854d171504ae8bd82b9144504462b18ad515ae286456c848b0a0e15342ea8589158221ac8ba8c4b1092044456741038ab610d407980ef0a8e098c01640e58eb615ec2384097a2ea38b419582a106d22a640a690cb207e030c7dd8033012e1924389822f0b6a09241de85b30d9101ce1d6806700e200bc0818073025603940388067075a00bc08180730256135c2c0829b17560bfc0f4412b86f2158c26b9199025615341b084c1078104ae26b919906f204ac5c48ba90a921302095c4d717162eac2a481e880e700bc038806700e60eb408182e102560a6c072c279146609b40728b0a85370d842a6875702ee0de42b1850707aa43140dd87510dca21ac1888259068a0a6c81f412b85c2040c2c08ba70a0e04ac17fc1f70df504ae1bc92ed02ae04aa170c10302ee0de42b184d723320bfc3ab854d06c20db40dd875110d60c44139826d04b221247a883d3068a4b9491d836f0536193437282e1132a04f4574817b15e10bfe5d38b8b05fe04ae0958b4e8207158c56b850715b20de42a6836d037621ac188831b064a09b47a88ac7157e040c56043ad80e200bc564807300ce0e145b0854d07ca2d7c976835102ae2d8c0958b3e830b2cfc93c8b6282b30dc40ac40a983ee2f5a039c06700e200bc05483ad06f21604114807304f6108c5c382790a0228c4976818502ae03045a543ad96ba2b245b08ff7144a15341c284d70b0208a45ab83bb038e4bb4018886d02ae2d8c3d38b3f01820e5c5718b5f07d21bac308874e810b02145b643958b022d7457e8b61235a122c23f854d089228945aa88bb13fe209c1dd8584821b2d0c93c8b80815302a40384067821a019c16942038cd61b3a033c20300ce0694086425589fe004c2b383af0fed08c65d182711619019e0868071005e019c0098071070a159c9078575075a08c416b83e30b0a21a43438a368463004c2ba8009075a159c1e48f4d10d209542dd82050a9a09bc63b406780ce004c1c2800b072a0f8c118854d0a92108c93b8d1c87c713fc0098567146e0ebe2b58512846313fc1c28567079208443ef823117490e56009806700160e141ca83ae84ab00240e6826f04a90ebe009838521de037428943958a92159c28987ff01ba19fc0c78f4d0fbe21a4463858921322acc2458d1a80cf004c005801307c6019c198856080cf004c2af85770eb600242b383950a9a10d42a2849d00ce01ec2dd858510d63d4450e844917ce))))) (q (q (q (ReplayFast.packedGroup 6 0x3a6c8aa809480d3004c5688ac900d201aa037c007055e019c02c901500fe16043cc8007007201bc0548229012d01be03f85810f32001c157806700b2089401c80d11ec60cdc8ba806f0c6e01ec2928f2d1da2080406181368153004c03f8007055e019c02c822516b22e4414689db15d501fe0d2805880d72b6c30d8ac680b30abc03380070072160402c82470359016601c8581035a001c004807d06de0abc0338225071a01648de81d300d6459496080b703f61ccc03f80ff07560794703826480d7001c157806700b20cc49588007055e019c02c838d044a0b3c198807d00120dbc01c873300fe0eac0358eb91ca606640fa886902ca2afa00ac75b073648141b7849106de089406880af01f609442f380b90059001e00a82af00ce1ddc00340a1825a2d5202bc0131c11001e0038013007201dc02b82af00ce028444880bf0152141c56b8b7d17522e9c8388755090222c40638e9e815302fc02b8007002600e4157806715a204bc5cb80a9018e22c205fc0a1007202fc28382e115ad02fe00386fb002600e4568812f17262e5c5ca81a50166006a050c007002600e403b8057055e019c2c080a10df61614434886b117e3d4407680c9035a02a405f80c7170241c458740c78726031c96a40bf974e43b45d540a996ee2e548388b048143001c009803900ee1bec2c2886910d63d347a880ed020a4c748bd80a1172d015e00a82af00ce1ddc02b40a3960a0cd45a34057800e004c01c80150d5a0abc03382572332015a050c013003a152c2c2913f10d201fc45f87af172502561db8b9680d32b3c2808ad0809f05dc2c288691e9a21ac1c48e23227e3d3c92f90130c7a17e438884e10e8220fc0518432800f00e42c0806903ee01a40038015055e019c0508699055613a43c486d70a72013c37a8094814301a400384ff0072028456b8ba716162ea42a6836701521b5c5c9859b24f23d442978b4c81532e9c2a6803915ae156c24b80bf1ea202a205fc8c30fb60a72050c0070a0e0b4c01c8015000e141c0508511055e019c1c680690ab613fc24b82c31d8a2dc457f836701ae02fc5a040d78a9a0abc03382f1116202a60a691fe814308345684069802a0abc0338777000e00e49798069233101be0578159019e06f4078806e80d302843fb40078b02001c01c81f7002a0abc03380690d32001c2ad82ab04ea13a47168789015214e43bf866b01ae180c6c78fb7079a053426a40d78f120bca034c581000e00e40fb8069000e0324005830f0a9a035c1708b9281af4c7497682d302ae0d445a840c9855e019c05fc2a106563962034c015000e00e4157806715ae01a43bb8ada81531a64155827509d238b43c4853b0efe1b1c8d091b51b1d01a601c8ac115b20d9c2a6856521a602a42c28ac710d60a841958f5123da1d92003c0150d5a00e4157806704ae001c3bb8057a64201a403b81770b0a036c435875907123d44711913f0bf2015c06b8367002e1d9480986550b9a1b4a003c015055e019c3bb84d7264200e415780670b0201a42b3858510d221ac7a68f5101b63d3c06e80bf0772056472f81bd03c203245c48ba7000e2c2a064d32121a6032205fc03900d2159c06d9321017d036e5d48bab161e1d4c5c640bf855e02fc03340c9969e2d143a98afa80d301a456b40bf8ace1614434838d25aa097c12e8fe2815315342b2858510d63d4401c8581224a2efc1b38867015102861c4825481071a6c3ff403f97462c341438b60803b004c0868b76803706145ac4015807200fc00986fb0192158c05f886b1ea200541ca80db050e2c3400d8b00802b00fc37d8039019202fc4358f5110d23d34076917b020a0a8415780670726158c19582b1003a05845c081a50029007601f86fb0072032405f886b1ea221a47a680ed22f6041419583710542004c15780671d56075c11580a1003a020c180410596862bec8388b4e81db083c56640c980262b445bb8b91160a0d5c5ca40bf8ac6004c08840a786f60e0459f409b8936051a01fc09b13fe0abc033809b015e00fc1b889e7010707840de403f814e00e41578067013602bc05f837113ce06f407880cf00de00fc0788083024d00fe03d85810a4a0cdc31b8ed11e5a0c741008567098616144358f51007e030e09c8aee817f069404d40af845603b421c80bf015d02e60788216814f026c1578067044e026c2c081a50f2d007615083690039026e06182af00ce05d415780670b0200e40d680c302f604140a680b9013601dc06481d0813713fc2ad8497188a4c4404d8637014e4c0a05cc0c30b0200e40d684af055e019c08290cb029a002c0e8873302e2295409d81730a4602e20b9c55b079a056c43b826309a9059e71d84e31ca5030e082858100720abc03381ad071a08bc1d580c30f1d032674f88911eae141c2ea8ba681872a6406190cb0af61aa47e3849b005a03240ec80a0820b0abc033810502ea160401c855f020a06b41d58369055e019c0b3857b086a0a4c072877924f604cc1804167a196157c082875b055e019c2bb86a902ce4232082c0390b0206b4082823d095d0416082823d012e0742082c2af00ce0da4289855f219610d407f810502ce06f40e4875d0ebe00cc1728a0724361be20b3c575086a1fd20b2d2d515e905865878b810eaa2eaa0afc28516c104a61fe8f0281973ce478384e31d1d) (ReplayFast.packedGroup 6 0x1c00f8039165602f459e819b16762b14258854d000e1d442838b38817b001c01c8b2b167615340598b388127007c003807125ee0d2a027c54d0eae158c027403fa5ee024a01cc1d3003e066c01f80cf06ba158c2c080a101b60f145c48ad70072028c1cb82dd07d102861ae801f174e2b6425881b6807f074c05e84d7003e018405389a9014612cc01f80a0817b074c26b81c3003e01844d4826d25ee2c2a051cb4d078a2d3a050c1dd15f9025e561826d159102161e28ba080c72cf4030cbab078a2ea202ac157165e2e045bf81cb16f901262a58b27164604dc590401f834a007a015c61916c1007e003801f1656074c0c2401f800e07a400980491666007c594805b1671007e0158049000e2cec0f4856700262ccc1bd801f0a0e06ec0eb81c4809307a402a8013009101561ae815703d20dec2b3810d00722d3400fc02b003e2c2c01fc27f03ae2bc200fc01f202a00ae0f48567007e00ac02a81648057001c0154055807e07a42b3835d02ae0dec086829a807f001c0f48013007e2ccc024cb95088a2e4a01fc1e906f6001c00f8567007e01c459d826d15f215ec34b8b390a0e016c0dd8b29038a049427381df03a900fe0ab81e906f6004c1ae810d007e2c2c13681c8807f07a42b3835d0072055c1bd810d003e2d341cb80cd0d2e0494151821c80570e9c038401f803e2d8c0f48013172e001c59e835d1702152c1bd8084803f07a41c481f7000e004c00f8049165d007e00381e900aa007c59b80651675007e02a8157003e07a42b3835d02ca018c030803f00ca082401588b080c749e41818065169501861ae81e90ace075c955881110d243ac8ae831f15dd01560ab801f000e07a4009806316662cec93c83611652015403082bb15f1018e0ab801f03d2004c0318b95012e2c1405181d70255025e0f4801305b2380c5a3864d0331018e1ae8157003e07a42b3927900aa018c04b8105025e1612031c1e906ba055c00981d703ba0184458827f0415018605c92bd0622035a02ac157003e07a416c8e030606193406192e4809307d45bb402ba4f202e406b802b0619007e00381e90026007c5c08b97164e2d8c59e8bab04da036c0738b0f171a11e402a8b72803f07a4064801f03ca01240f0800700c2018c020855d166e2e8c047c0db170d007e0ab81e90192001c00f8b55030a2cac5b080db06ca2d5c0478afd018e0282047c55d16aa30ec02a833d16a6051423c81551111007e0ab800703d2004c00f8b19165e2ddc5bf826d01b6023c5808b750a0a01545b2401f83d203240038013017a007c5998b9504da3b2c0738b05107211e45c1805516d1007e0f480c9017a1ab40ab80070ace042c136801f15f202fc07d847916620154596401f82ae07a406480bd04da004c04781dd000e07a42b38013003e015436b40bd82ae07a40098071163a2c941ae80db163602f407f8af6817b157419e8c3b028a01540aa8b1708f22222042c10d1751018e0f081e90ace042c2a58061008209b458480cd067a02f407d80bf170e11e4042806280c3152c0f081e90ace042c038890516420d7423f915d050e14c40a08e4f10d221ac43786af0d021a0c3588f4d01723d1403080d683ef2d540c281d98a9607620fac9a916f9079e1a88ad682cb004c5c881e702c907a60cd8007158a004c5688ad9078a2b5a0f3c619172907965aa8b1500822d720f0c013163a2e44020816483bb2c1458789a9161507661a88b5e83a72d840e7c3c516bd072658e8b25078a2c8a0e1cb1d02932c5459389a91645007e00985812332147c3c9867d1e661f140a48bab172a2e9c00f8b8a837f019c0178ac4829b47240a641bd86f204320dbc56706f607720d9d0cd1eb6428a0ccc3610f15055605e81fe81cf15343ab837b0ace05dc1ae919f0b0e09644358875068a3d443d4923b056643aa030c75900c205dc27081550e221f0c21880e70f82088c39f873d068a0f0c0db82b30bb101961b0854d0ace01943618f92803f140c00f419380262b420c2c01316b1034e35680d282f7154430e4139a64604e20b9c249006905960098b7680f701ec91f407f8ab601fa064c37b01910566684803482af1bec01a4067855e019a05ec0bd0365031613380c4829b0d8435041478af6118a09cc355060904de23f82c4825f02e4458412d871243bc26f8a8e8223159c2ea871f08e9035e2b280d6821b158c28385be81ff031c83840fb8eb20dec0bb81c7092a140443487d309821d4471189af25da10bc21880610bf20912078c63f0d121e6c44a40658a9a019206dd1b1038d035e1be84aa81930e241c28c94815f230c3ed886b015e1612063c661018722c405c8016817f467c12d801081733d3445f80af8762497a01cc313007102a605389a919a5029e41e8f470ff1025e434886b117e3d4441e8104812b1bac2e8407f89360392027c0170cbe013a03bc0e117d5016e283805a80df06e409d826880d703e4035402b86f60d7c2b38585095601bc015886880df0d7c2b3830b0b0901b621a906080d71aa43d040698976114a02dc38102ae139429492ec8073055c036401b8afe19dc89d4007800e0abc033805900360e4c11281ce80370164003836f055e019c11280390b0201fc0378dfd00b6004c37d80770452380c3268069014e006c18790e306c21d9c45888bb1e9a22fc4138f450b0a)) (q (ReplayFast.packedGroup 6 0x3d44003878500aa01ce5d38b6f0a9a0d9476a917c80c7001c004806280ab002402a404983a201060058012801b003402080730112031458d807108821ab402481d1164a20e415e88b0818b0104044838900e6159c15c87df118e1dc433f80c5018e1ffc0e840c789ae2e2c2a691990b75031615c87df118e3d3443483890ace071c102824f03a102260048b2700120ae47a68869171a159c00487f7040901ce00981d100e603140384073802601cc0e84041818e01040448a2d07120b5c0e6810e8113001c04440c78026074403380899456288406d8a3480e705643c280730b7500360068ad501120034177409980122b6a044ca19001b001c044800d164101261c487590ace05dc2a48501092a44fc8778e23107e1c5406f80f0801b012406380a10019012600680c70092026404482db09160e2429881410cfe03747f181d0818f0264024848b098e022459140c59636036c592409980b60226024800d011249dc04c842301420e1402482b90fbe231c0448f2524ee2e8204cc04901120384547870524ee16ec04c84ff047e3d5a05ed2c903a102662dd84ff05721f7c46392771e9a21a41c28567013204fc5c84099838e2e1a044c08900122e92044c04905723d34434800d0422122c04c80890143002c0e840898a92022204cc0091bf62ea2044c0091719012650f8a21008200340248a31070a159c80488c70fbe063c06e851314590126020800d088228d407f80318a9a0d943ac83850ace05dc8048685090a00c446188c5118e16c413084df09ba13647a89013025a195c32786b50f961d9407184330dd217fc3a04041801228da006c00d00822c6400981d10012012202dc009164d01063c2804124ee2dea020c78500122e02006ca1f001228dc5188041145100260038099001202f42bf802f03d6016c00f803901ea115c1768b330112003202dc009017a00bc86c805b001202f401780990026288414280a115f102f6074801f044e002403881bf00b603a405e856706f2007c04c8009167212c40a640bd80122cea04cc007017a035c0048b3700b600241488a2081030e6c3ad855f0132020202dc05b00122caa05ec067001201c41d3800900b6019c59540998736157c0678373067a30ec1738f6702963bd4062902481030dcc040833c812f175457e4081844a1fac166402b80562d52013c1ef1462006e1428b08801302642a680810eb60dcc004801f13ce04f400d82bf004e0b7c5c9402781020264004801b003e15341b989e7027a0afc068875b01b6025c5c4401b803e0dcc4f3805b0eb62d7c1e282df16b10026040837301320d94157805b001201f407d8563078a036c5af8b8901d2006c14d870104f2072200dc57f1876016c5af85811896051413c8b2300360bf401381008133020404c8b25202a020404c8b25044a2e9c02d8b6106ba28d40048291174627d406e81b715b202861b987008133020402d8b610132066c5d38379219a205c413835d146a01f417581bd16e2055c37793208133020402d8b61174e0de48668817104e1d6c56c856704f20ea451a8b8b003e034404bc57b1d02081a040c05b0132007c0408b0b044e0c545af4081813202842a6805b0b020f1437680c7085611740cd80bd15a2025c0408ac6818f028485188b1078a026400f83650eae016c57e8b59044e016c2c080c703362b22063c1770a4e031a04cc09914662c2c02d828516bd0266050854d00b616041e286ed03a204940d9845d06f202640408afb050a288a092c0a121460f140e88013116203a41b28757055e016c3ad858115fa436400583410a4e031c44985250666062c6d240e980b644b2050c0a10336016c5b083a5161902865868ad9174e016c5b0835d036e037431c8125146a007c0678567102e209c1d48b8b0eb602842bd823901d23f1a092c05b02bd031e58a80c7167d02f65608afd088a2c2a02dc0bd00b6035e113801e80b702f402d800906d60a4c09c849080b7067402d920f019b001c59d8af914422cdc2f78ac480b7035c02d8f9b0179016e06b807d0ac6049490780cd010a016c1b283c50535016e05e805b169e075c0e040d7824a004c06b81d0824b47cc05e409d8a9a46b42c3809d1615035e90780cd010a035c086c2891619035e2b185d5078a2c2a05ec0bd0342035a01ec563174600f45d040d781ae002405e810d024a00bc13e81c8824b02f401780d7001203340e8410d81ae00240e880bd005e483c042c085174502f606b81a5001202f4082c1c900e102f606b81a5001207442b18067241e1d6c05e80ff020a3fdc2458ac501b618641b28acf159a3e4c2ae8c4b01b219342bd8435065104160d2800901f6074207fc54d166e28c41b280fe817b035c0d2800903a2483c5d18ad9146a46141088f4d02ae4c8443480d905d602f207fc10b166e2b5406d871f057216ec5c38173090e1f6c27f834f16d903ee0668a2081cf428c376832281af0674907875b034a039c06b842c81cf06940038ad7158a2b645608ad514320f1411b819305a6448c97940d7834a001c11880d7166e3fdc51040d78ace06941b280d71fee0b2451980cd14521b1416991231455035e5d08a3121461f6415c40cd946a0f14519405980b22882064c5630f6d031e110837e818718a410140bf81f2133201cc1a50071016e56c805b174d02f67408b708073) (q (ReplayFast.packedGroup 6 0x45bc43587150e223d443b280630ecd0076004835d005e00c42b2801f02162d3c053831303a208ec19c8012802f020c0e84009803e042c00b81d1001a00ac017803d0106002200bc03f0a9a00c42b283c5002e16145af801d033a022200ec02f006249e40514009803e1204004801d04822d5201ec03f0a9a00c42b2801f0216161c4358f512146005c03e8b5f033a00f200bc869117e00fc2a6802f00561ab4018800d04ae002441e8135033a2b1c1c48016807f00bc015801f021600345b0804103a2020c009403980620e0c015801f0216003403e84b30e2e055c727402f803e00c40178039007e15340598285161500fe00f8285161900f62a685650b0e21ac7a890a3161624c401f4039803e042c01c81d1002600ac041800c807300e41b2802f0062007c1e280db007a12042438b7d16be2c2c5c4819d00e62b5c45880b9009d00f601c83c50a9a00bc018801f007a2c2c498819d007f044456b403d839e00e6017801f001a0c1c586402f801a00bc015c031003e042c0158039007e08d4053807d004d00e60188565003e042c024803900ce007c0188565009200e4015810b007a2e8c5848b4b05f62dec0ce8ad524f2074400580b5238a2e1a01ec0490062159400f848b013a00c4015801f091600f40068565009200e41c6810b161a2d3c1b1805303a2067456c800b26420162029c0310056007c2b28049007201060048040807b159401e8164809300ac0188007003e042c03e80490916014c59d8b290a9a0e0c1a34049803e042c03e802b00622d745a592790091014e00f810b00fa00c42b2800d0012122c01e80d900a615341b28f930b0e19344348f79117e04d2029c01f021601f40048b6100830c0c13b403d8aca055c2c38869117e20f45a78619168500ae00f810b005600fc01e8026807f001c1488b36807b00ac00f810b00fa00fc042402b8062159400f810b005600e4033801f0056003401e848b00b62c2201ec01f006215940158039007a2e8c4958b090a9a0444024403d803e00c42b2802b013a043201ccb61012e2d72015c02b001a00ce1c98373044a1d2462580d90496179c01980530fd601ba015c01f001a00ac0eb80608057055c0188565003e042c0b9858710d63d4443488bf002607440038055007a00e40158041033a03b202acb3b166e2cbc0d78b3880731604004878f003e042c00981d102e6055c0188565007a00ac01c91d9033a015456b8ad900ae039a033c19d0199019659c80a716990186148834880b7075c1408aee80b30bc47d7405595e2131c55f4049833a2b52020c00d098e2c2c0eb828315e100e60068389098e019c0bf8b7c80630034004803115b6010401c9219174900e601f8038808300240188adb1efa00245c0854b003e004c06484810b0e21d43d4803115b6001c59e800d0ff22d4401f8ba5008e0a14587403f8522007a01cc0091efe00c600f8567006200240038b3d17560d94085806117520744362800b171900c62b38009000e2cf400f810b001a004c5c081d10a9612042c388691e9a45ec5a88bab02c218645d2802f86e60a5411283930e92078c16080b70499007e004802f034a001c00f8b3b167a2ce41a98b2a803f066c0d280310072007c006803f15ae2d7c5c98ba700ca02fc5d0403f834a00c401c801f008200fc1be81b300162e5201fc4a5034a00fc00f40418aca4c84020835d06fa0c8405984ab0a1a2e2a020cb6111260ad45ab4039833600e4042804115ae2d7c0328ba680830f144d48b60806306940048bab17522d8c222819b15b500be0048007146e28cc02c8a3501f615941b28a2d0d8a0104515400d801a0674018800d0336287c58a833f001a00bc0188009029100fe5ac800b16ad00c6006819d007e042c0188387001a00bc02a805b0092074400582790aca2d5c41c87b90569012601f805b001a00bc1e2804880b700fc13c8b6080ab00fc02a805a80cf07645aa405b84f2044a02ac03f001a042c00981d1006200bc02a854b02b22d5407e80a880ab042c00981d1070e0d44024c27916bd00fe01f800d03362894024807d02d10126006819b006200bc02480db1456029c51180fd02d10126006819b146900fe0ce800c80630034004819b036a061c0048f7e801b0034018803f15b215340d28ac901662b5a01fc09900630034018803f0092069458a8065164200e458e801f0a9a01c4005816f22f22c6a024c031164900fe02d8031807e02440068067006200e40248067034a024c595404986ca007c2a681a50be219343b38f511d9605bc5ac403180aa00c4024801f034a002c1ad404986ca153400f80491ea23b542f84055874e0694595403186ca00c400f854d034a17c432687671ea23b2c0b780ae8063007c2208031011d00fe0068055001206945b1803f003d024600680c50122007c97b8162818b047404840af8b02338c66e83bb084d02460d28b6080ab003404881a500a90246004809080ab00245b1400d801a015456140898a0e2b5a02ac00d00aa0224116838700fa2b642a681e68113003404c4055801a2862024c567015d003600680550092135c082401786ca1d642b3817710d221ac45f80b903623d443b8876f002e1d9438a871100c718f4378874c80ab00340248007001a03ec15c87df118e018c8768b3905721f7c463806321da3d3443482eb0fb6) (ReplayFast.packedGroup 6 0xf2a037c07700ca086c2ef862b00de3b94715812d1db501be047806f02263be2047ce33021e38f203bc0350bbe176c75785db0bbe18ac05a852480db177c2ed8ead006901960328629003501962ef85db00ca465401a4065806a18ac09f804f0bbe176c05a4057816a00d2024c0491dfe39140898eea8093012477081291c61012609c8162800f001c024806504d6015a019c39d006a4364019801b241e1c1c34b809701463afc13c804e80671ab4019801100da007c07d406d806a436401980110346034a019c19f003900460d2806d006a4bdc0d4804f003601c40088091011e067405782f5011201b4019803480db06940d480a9011e00d404a807100da483c04280730e160d9c07680af21da230c4628f510f4e01dc05180ff0dda056207fc7630c9a45f43ce8135215901de0d4806d241e0214038808f012a013c0768077015d03b61da803480db06a403640e181c202a204ac1a9011e02a40ce80af013201c404a806d80da02a2070c28900350256907808500e60d9c04a40338066022e13e80a28037022c3b5801b01c21e4200dc0e1011601f43b58b5d034e067c51880b10035022e018808b01c306a403e408b81c228c403e8573006a03dc08c813b01b2312c1b987d105fa076c7b391e7026214dc0458150816300d40b480b1086a03640fe80ed0c2e218c38780fe816300d42b8902b02ca00c401a851d0a36074443180dd01622b545f58ba0816302c456b8ad9159e050c41640b1859602c45474169806a15c40b2c003040d04660698a310faa2d72036c04f051201f2018c16916c602140368b0f02ca042c01a8031174a09ec08c416582d22d8c51b8823006a01b497b8b0e82330594593406d82d22d8c08c816916c60e3c0b48b6300da09b4593406d810a01b401a4169835202120b2c03510c603e451b40f781ee009c1d08a24827704ec145828f16b904ee0c08aee81ff04ec00b80ff0c2d058e71c810d1c89058635a804c82bf1b8c44540a1a032028204ac551012905660088090806319bc018415780fa196c054414d8c0e20ea06fc56901bd02861f780a082970fbc802414987de3b5a029c3ef00a501be206806e828b102c03741418a1e01ba09fc48900dd04e6204806e826f101c03741358a1201ba097c40300dd04b6200806e82570ffc037412987fa01ba092c3fb00dd04761fc806e82270fdc037411187ea01ba087c3f300dd04361f8806e820f10540374105882201ba000c3fb000103f62ba80fc807b1af401e410389e20f8206dc0391db1029e202806e80b3036c0544007800e029c1398058820302e402740ff894206e207bc02716b903c60d2804e8003014c02688410002447a036c57100d9033621480cd00dd038e21280e300dd039e054828700f901be03781a901ce2d4a075c003040e00d2073c0e715fe0a1407540e781d6039c5b68035096609e458b40eb81d6289a073c035000601bc2b8820701cd03ae0d3806e81d349a401a40e78d5a069c52e40cd81ce03ac07480f11c690106030865b0081005e2ab8435002d01ee2af803480574bdc01a401d806a067407b800b00560d0439b80cd003900ae0ce80f701f6149403d80ff012e49ac86c802a81ff1e4c066905681fb19ac3f340fb8336013a07bc01101ee144c01a40f5865a402a076c67101d903c607583fb1c9103b61e7904e81d7039c074841107f238da074c415082604a2073c2d51f1e105c2008efa81c7038c3f185b9032d038e3f180e308120fc471b40e39c5e0ff476f40e1834e01f206fc70b06fa45ca06bc4410069030604b827b0145015602a828d05060192008c011009d02d62ab8eac80cf019c37580608167035c05a80b3012e01c41908091018202a413681d70145036e13680a281af025c038804f0642033e008809080ff01fc08185d680ab015c02c828700a902062ef8194801b1ccc3c9800d1d31005600a8080800f001c15240cd800e194a026c0070099032600389a0818f001c66340c5800e493205cc007176d02de0038c72816b001c8f840b3800e4672057c00715a502a60038b06814f001c62940a3800e2c7a050c007091d02760038d288133001c5c24097800e2d6a049c007197902460038b34811f001c5c74089800e2d22042c007173d01f60038b9880e7001c5ce4071800e2e6a037c00716d5019e0038c8280cb001c6314063800e31d2030c0071901016e0038aec80b3001c6004057800e309a02ac0071891014e003848c809f001c5174049800e3242023c007194901060038d24807f0634349922e807b176c36840398eba1d7c01d4035800e00d2018c0d11f7d00be18b817a8057001c651401f800e113200ec67d1c09005e2b8854480270df47924011800e03aa006c00717a5002608388a0800f003400f8007005600240088b2b002612cc19740138062001c0048b3b0a9a0044595801f021600340098b2f03a212048b7828b0e2e2b840eb8b288023001c0048b3b001a00ac0088b2f09662be41b3854d0062159400f810b16721b14598819d158a0e241a880a0802300ac006838d000e002459d80310aca007c24086350eaa21a457c822500724b54594804715890026015801f021600340088017006200bc004801d0a9a02cc0038064802300c4004801d0a9a0d74017802b0d5a007c085800d04ae004c0e880a7121a2d0c24086350022)))) (q (q (ReplayFast.packedGroup 6 0xc403a8a19145628cc5128a3507122f0c1b088670622187c4588ecb257a287a03ac035001a019c03a8ac9050a09e456084b3158501d602b800d01d200c403a87db00fe3d4403b407f80d203aa03bc07716be2d8457e929116ad01de1428b0d161644cc581407580d200d40068f4f01ba4bdc915802080af026401a40418082015a030c0d51531016631680108033059c0304005803212740358083000a003c31d8092800b01ac02780e30c0210d44cc80e301fa0012008c01100771a6c02c402b87ae023a008c02b002100e600f8069245e056c826816b10a9004600f801114a21a4c03286cb009e430a008c07500ca00d4027868f00ee00e401d8017093a004203bc03d0cd602047564075803e294202fc06b029d00b60468087005901263ae84a1002d00de58d8b2510ce2c8a000ce8b006a00047418d87006e01242ef8e85023a04a474680971c2d012601b8e8f024a3a1201bc0011d060184039400180020efc03f4001806a00f42208001077e361c03b8e17006e3a140248e950c0201a40488435002e176c03a803b01b61b6474c8e970bfa174c52b90a10295012602f80350882046c0244077806a000420f80728003000435d8e8e800300d42208e8f00023a12030c41b1c2e3a1402f8e8b08323a3c01a844100c2045c72d80a702c23a4a030c035083610642208e171d0a017c74785f700c23a2a037c06f00d601da042c033009d012e01a80f702320dcc06c8fc4805f00bc042800f0126012c43e4085810a015a056c06b011d02ae08a88548153007c0e840a7976201b419340a3810e0332050cfcd00a9027e0398034813b00f428a804f0d7e01ca04cc06906e9021604c800f010901fe03f8e848133003c04e810d026e3c1a042c08501323c7a049c0a10126027c0948e4c81433c7c780812f1c8d027e0928092813b021477181251de502660888f00812f406c00b40939e0e041c71d407f9d06043474540578126015a021c2d100fd010603980410086429a04ac8810155024e04a81050125025604a811d014e3b7a04acee7021e3bea049c0570256051476d405780ae3b9476e81251ddd015e02b8ef902223c3a02bc10d026e3c0a003c057000d024605a800680ab0154003408f82be001a045c0b1000d022680f8006802f005c00340859be6001a041c667000d01fe431800680fb1554003407988ce001a03bd143000d01ce815800680e320b4003406f8ade001a036c51d000d01ae28d800680d315c40034067833e001a032c78d000d016e2ca800680831644003403d8aae001a017c01b000e00d430b802f0be200d2017c0070cfe00d42ab803d1f2a068c0329103024e016c06e80ef01e600bc1e8802d008200c407284a1028d01061658ac304f62b22017c007006a00f42ab88c11f2a019401780cd0ae201041ed85210006005c24e80ba8083000c0204065800e048c431403d806a00bc22d803d01c500ce3008004805f00cc017803480671ab402c86010066001c01a882f1f6a04844314033800e01642b88035228618042ab806510c6048c09088c10a2a00e40194065800e00d402c85710086450a02dc1ab000d016601a804f8c2e001a024c5fb00c101060348fda807b001c2ab8f95023e218a019c03d048500be00380f910c5007e0d38006803b12cc01a4015800e1e44058400f8b32001a006c1a9000f003c04b8035001a01f400e804f003e0304146801500b6075c003401f801a01f4054800f003d001631b80050c5d007e1438096801b0074078800c801f0074078400d812e0074027800d010a00cc03f8034801b0e7c039836106fa02cc1d188111e9a22fc0ae8049015d001e006800f003e001a007c01f001a003a00fc01f005601f41468096803f016c006c793006a003400e804f01a217c497b8c4b00fa007c16f83590b81007e024801d009e031c0b88e8b0d661aec74a8e8f04860b9c10c9102801b025c01a805901ce007402780bf0019001e00e804f0552001a006c049018e05c4006401d803e02bc00e810b0081007e17b8011006a007c04192f7014609bc054401f81c2007c0088035086a135c03880b9045e033c08580bd189601cc04c8065027a00bc0444065802201f4045810b03e60402031c00b00690186050814880af02b40528f8880ab146c14b401d803a0042024c19d03360102023cad915ae2b3c0a18ac88083025c0d6804f006a0a1402080a8806701cc0d280330166025c04c8071096a02ba022c41d261a01e201ec2330d8200f47b880d103da0f4400b812709420552021c09f000a1d1a020c04f033a00cc97b80c8801f015403e40058bb6003c032800500de18a476480c50165003e2ef8056800b176c2ef80570c5201f4002804f0082001402785db0c52007c1b585cb001d010614480a8800b01b403786290306001403285df0bb61774315853500d6010402280d10069010603e804300fa010405b807324b6196c031806702823c4a021cec31e463c443a5806104e2011a007c08b00f90016109806500de177c31580910bbe18ac2ee80490bc2019400282b7001e060c314807d0af618ac001806f0bbe176c29280730cb2023c27b80930a663f1a007c5e100ca001403785df0bb6177431585c303e23b0c7748f230086003c3f48fbd0a4a129406b807681233aec75e81131c41023e31481568083010404e40778086) (ReplayFast.packedGroup 5 0x81a000c2790001006e14880008033001c3c84013800e006a008c06900ee10d43ad807b00221cac94f849d005201e2007c00d16bd000601a80012482003a000c01f0042001c00f867100260e7c000801900e6013c3bd823300ee1b8410f804a80432874003801f055a004a00ec01d0042153c0204021800e013c01980cc803b02448ef863b019a477c048805100850066003800100e6004c1cf87908003007c0008019000e0214017401980da28aa002c01f0a4210d401e807720d612748f981472302001481e400180d200040018207001f001c00f8027002500060338001000e007c00780131462022c1438a1c8003019c252801f00d201ac21a800f02ea01dc0009085004611ba000c01f00d6003c03b801923b63fec000401982e2040c8ed4013803e0034512401180d201bc035803d086a144c3ff8067253e05b404a4007803e004402b80e9004a0744015802d006a00c400e89a90286006404380071456288403f8060800f007c015805701d200c4003802503a2007400988c31ea200b41b089a9006a01940088279007200ec0108037162219bc07a817923dd00e600f802b004a0744016836101d200c400e8279050a037c2b485a9006a004457d8b13053219bc8b8401d803e00ac519828504f22c2c00e8b22805b007c016802b004a0744074803106ee2e9a016c01f005600d451a828500ea2c32015c00700ca2d7c00f802b000e00940e8806501d200c45129275118e1f7c8c28070805700ec0038065162900960318069003e00ac0128007001e015c02c80e9085200fc90480ab0d3610d4016402b804a00e401580a5000e003c047402d800e003c02b805908420114066402b803e00b4003800f00ae04240c8802a8073075c008402d800e003c02b805901460042012cd9100ce001c007805700b20044214805f010200e410a868f0112144c404814d087a00b41a688572061006602b8059000e003c21440078032007c034800d00ae01ec02a81d1000e210c033815300fa03a401a8031008e0f7c2d84007800e00d200cc08300ad001e00f80690092009404981d10022030c220805700b20c24366809f00b61ab437e8097000e106c00c800101960174271804c800f015c02c801101c6001c01640498022030c02b80590d9a01240c4402580ae016400880c306121b3404f805b012e3c34034805700b23c1c780801101861104366809f00b607c435684350312014c7fa88451e16221c012409780d2181c21a80da809b01347954093815a015a047c09d0069023601e87788107016438c408180d6108203fc06d013501de01e80e480eb0d0c0084057803e015c006806701d2)) (q (ReplayFast.packedGroup 2 0xd40068187002a01cc05484ff0016009c920817500ee19c4249817d09ca2c4c0008b3e8017003401240038006003401a802100490016008800b000a007200cc75b0031003e007801b0025005600f80a0800f007c00380148053007c0038118804f001c00f808a804b007c00380f68047007c069402180d2) (q (ReplayFast.packedGroup 1 0x4006800280030004006801300362b22001c0090051000600680130006009401a800d0002006400b8187000e1bbc6258005026602340114001801e) (ReplayFast.packedGroup 0 0x6a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33660 : (runProg 6 (evenMask 217) (s33660,get4 s33660 0) p33660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h64 h76 h78 h80 h83 h88 h99 h103 h104 h124 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s33660 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1007 24),(R Z4688 u126 126),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1827,Z5322,Z1827,Z1827⟩,⟨(R u113 Z2602 113),(R Z6700 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3793,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u24 Z1213 24),Z4839,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2045,(R Z5500 u124 124),Z2045,Z2045⟩,⟨Z2789,(R Z7312 u104 104),Z2789,Z2789⟩⟩,⟨⟨Z343,(R (R Z4063 u12 12) u76 76),Z343,Z343⟩,⟨Z1396,(R (R Z4957 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2243,(R Z5772 u126 126),Z2243,Z2243⟩,⟨(R Z2997 u126 126),(R (R (R Z7775 u64 64) u99 99) u104 104),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4344,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u29 Z1565 29),(R (R Z5028 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,(R Z6264 u104 104),Z2435,Z2435⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3635,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),(R (R Z4738 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1865 u99 99) u104 104),Z5353,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2660,(R Z6831 u104 104),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z206 1),Z3855,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1281 93),Z4869,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2128 109),(R Z5575 u126 126),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2829 103),(R (R Z7531 u99 99) u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z4096 u12 12) u76 76),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1426,(R (R Z4975 u12 12) u76 76),Z1426,Z1426⟩,⟨(R (R Z2292 u76 76) u124 124),Z5856,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3037,(R Z7808 u104 104),Z3037,Z3037⟩⟩,⟨⟨(R u80 Z811 80),Z4432,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u24 Z1611 24),(R (R (R Z5051 u12 12) u76 76) u124 124),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u49 Z2493 49),Z6496,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3690,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1131,Z4773,Z1131,Z1131⟩,⟨Z1924,(R Z5388 u126 126),Z1924,Z1924⟩,⟨(R u113 Z2708 113),(R Z6858 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3881,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1331,(R (R Z4922 u12 12) u76 76),Z1331,Z1331⟩,⟨Z2174,Z5633,Z2174,Z2174⟩,⟨Z2871,(R Z7706 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R Z483 u12 12),Z4200,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1475 29),(R (R Z4992 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2323 109),(R Z6028 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3060,(R Z7848 u64 64),Z3060,Z3060⟩⟩,⟨⟨Z908,Z4528,Z908,Z908⟩,⟨Z1723,Z5212,Z1723,Z1723⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6560,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3737,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1190,Z4809,Z1190,Z1190⟩,⟨(R Z1973 u104 104),Z5458,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2754,(R Z7009 u104 104),Z2754,Z2754⟩⟩,⟨⟨Z308,Z4016,Z308,Z308⟩,⟨Z1356,(R (R Z4939 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2205,(R Z5736 u126 126),Z2205,Z2205⟩,⟨(R u113 Z2939 113),(R Z7738 u99 99),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z551,(R Z4243 u124 124),Z551,Z551⟩,⟨(R u29 Z1504 29),(R (R (R Z5010 u12 12) u76 76) u126 126),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2382,Z6116,Z2382,Z2382⟩,(R Z3179 u64 64)⟩,⟨⟨(R u83 Z979 83),(R Z4612 u124 124),(R u83 Z979 83),(R u83 Z979 83)⟩,⟨Z1761,(R Z5296 u126 126),Z1761,Z1761⟩,⟨(R u113 Z2552 113),(R Z6624 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3589,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u83 Z1017 83),(R Z4704 u126 126),(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1831,Z5329,Z1831,Z1831⟩,⟨(R u113 (R u83 Z2614 83) 113),Z6713,(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩⟩,⟨⟨Z179,Z3800,Z179,Z179⟩,⟨(R u24 Z1217 24),(R Z4847 u126 126),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2049,Z5523,Z2049,Z2049⟩,⟨(R Z2810 u39 39),(R Z7372 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z347,(R (R Z4068 u12 12) u76 76),Z347,Z347⟩,⟨(R u83 Z1403 83),(R (R Z4962 u12 12) u76 76),(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2250,(R Z5800 u126 126),Z2250,Z2250⟩,⟨Z3004,(R Z7789 u99 99),Z3004,Z3004⟩⟩,⟨⟨(R Z745 u16 16),(R Z4360 u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1569 29),(R (R (R Z5039 u12 12) u76 76) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6360,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1077 93),(R (R Z4742 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1869 u99 99) u104 104),Z5373,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2667,(R Z6839 u99 99),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z227 65),Z3861,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1293 93),(R Z4874 u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2150,Z5587,Z2150,Z2150⟩,⟨(R u103 Z2833 103),(R Z7542 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z406,(R (R Z4104 u12 12) u76 76),Z406,Z406⟩,⟨(R Z1438 u12 12),(R (R Z4979 u12 12) u76 76),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u45 Z2298 45),(R (R Z5866 u124 124) u126 126),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3043,(R (R Z7816 u64 64) u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4444,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1645,(R (R (R Z5055 u12 12) u76 76) u124 124),Z1645,Z1645⟩,⟨(R u49 Z2502 49),Z6512,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1141,(R Z4781 u124 124),Z1141,Z1141⟩,⟨Z1940,Z5408,Z1940,Z1940⟩,⟨(R u113 Z2720 113),Z6863,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z285,Z3886,Z285,Z285⟩,⟨Z1341,(R (R Z4926 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2180,Z5654,Z2180,Z2180⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7711 u64 64) u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u78 Z502 78),Z4208,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1485 93),(R (R Z4997 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2330 45),Z6060,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3067⟩,⟨⟨Z923,(R Z4548 u126 126),Z923,Z923⟩,⟨Z1736,Z5225,Z1736,Z1736⟩,⟨(R u49 Z2525 49),(R Z6576 u99 99),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1198 u88 88),Z4815,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2019 103),Z5468,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2770,Z7029,Z2770,Z2770⟩⟩,⟨⟨(R Z324 u39 39),Z4028,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1360,(R (R Z4945 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2212,Z5742,Z2212,Z2212⟩,⟨Z2953,(R Z7743 u104 104),Z2953,Z2953⟩⟩,⟨⟨Z557,Z4256,Z557,Z557⟩,⟨(R u93 Z1527 93),(R (R Z5015 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2394 45),Z6192,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3183⟩,⟨⟨(R u83 (R Z984 u81 81) 83),Z4656,(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨(R Z1787 u39 39),(R Z5304 u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2556 113),Z6644,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3614,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u83 Z1024 83),(R Z4716 u126 126),(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z1835,(R Z5337 u124 124),Z1835,Z1835⟩,⟨Z2646,(R Z6730 u64 64),Z2646,Z2646⟩⟩,⟨⟨(R Z188 u76 76),Z3821,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z1221 24),(R Z4856 u124 124),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R Z2053 u39 39),Z5537,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2817,Z7390,Z2817,Z2817⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4079 u12 12) u76 76),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1413,(R (R Z4966 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2259,(R Z5811 u124 124),Z2259,Z2259⟩,⟨Z3011,(R Z7798 u104 104),Z3011,Z3011⟩⟩,⟨⟨(R u80 Z755 80),Z4384,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1583 93),(R (R Z5043 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u80 Z2471 80),(R Z6372 u104 104),(R u80 Z2471 80),(R u80 Z2471 80)⟩,(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,(R (R Z4747 u12 12) u76 76),Z1095,Z1095⟩,⟨(R u45 Z1880 45),Z5378,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2676 u124 124),Z6845,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z247,Z3873,Z247,Z247⟩,⟨Z1309,(R Z4887 u126 126),Z1309,Z1309⟩,⟨Z2156,(R Z5605 u124 124),Z2156,Z2156⟩,⟨(R u24 Z2847 24),Z7552,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4109 u12 12) u76 76) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1450,(R (R Z4984 u12 12) u76 76),Z1450,Z1450⟩,⟨(R u109 Z2313 109),Z5988,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3047 u124 124),Z7830,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4468,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5196,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2508 113),Z6528,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1145 u88 88),Z4788,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1948,Z5420,Z1948,Z1948⟩,⟨Z2737,(R Z6882 u64 64),Z2737,Z2737⟩⟩,⟨⟨Z289,Z3983,Z289,Z289⟩,⟨Z1345,(R (R Z4931 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2184,(R Z5669 u124 124),Z2184,Z2184⟩,⟨Z2893,(R Z7717 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R Z509 u76 76),Z4219,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1490 93),(R (R Z5001 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2335 45),Z6076,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z932 u81 81),Z4576,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1751,Z5247,Z1751,Z1751⟩,⟨(R u49 Z2529 49),(R Z6592 u99 99),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3424⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z3762,(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨(R u24 Z1205 24),Z4825,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z5472,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨Z2779,(R Z7146 u104 104),Z2779,Z2779⟩⟩,⟨⟨Z332,(R Z4040 u124 124),Z332,Z332⟩,⟨Z1376,(R (R (R Z4949 u12 12) u76 76) u124 124),Z1376,Z1376⟩,⟨Z2231,(R Z5752 u126 126),Z2231,Z2231⟩,⟨Z2964,(R Z7753 u64 64),Z2964,Z2964⟩⟩,⟨⟨(R Z561 u76 76),Z4312,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R (R Z5019 u12 12) u76 76) u126 126),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6212,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z989,(R Z4667 u126 126),Z989,Z989⟩,⟨Z1819,(R Z5312 u126 126),Z1819,Z1819⟩,⟨Z2575,Z6664,Z2575,Z2575⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1031,(R (R Z4734 u12 12) u76 76),Z1031,Z1031⟩,⟨Z1858,Z5343,Z1858,Z1858⟩,⟨Z2651,Z6795,Z2651,Z2651⟩⟩,⟨⟨(R Z192 u76 76),Z3830,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u24 Z1226 24),Z4861,(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨(R u109 Z2115 109),Z5544,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2822,(R Z7397 u64 64),Z2822,Z2822⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4085 u12 12) u76 76),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1418,(R (R Z4970 u12 12) u76 76),Z1418,Z1418⟩,⟨Z2270,(R Z5848 u126 126),Z2270,Z2270⟩,⟨Z3020,(R Z7803 u104 104),Z3020,Z3020⟩⟩,⟨⟨(R Z776 u77 77),Z4404,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1593 93),(R (R Z5047 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u80 Z2480 80),Z6388,(R u80 Z2480 80),(R u80 Z2480 80)⟩,(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3672,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,Z4769,Z1114,Z1114⟩,⟨(R u109 Z1906 109),Z5383,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2680 u124 124),(R Z6853 u99 99),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z270,Z3877,Z270,Z270⟩,⟨Z1323,Z4900,Z1323,Z1323⟩,⟨Z2162,(R Z5614 u124 124),Z2162,Z2162⟩,⟨(R u24 Z2856 24),(R Z7566 u64 64),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4116 u12 12) u76 76) u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1468 29),(R (R (R Z4988 u12 12) u76 76) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),Z6008,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3051,(R Z7842 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z904,(R Z4504 u124 124),Z904,Z904⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5205 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2513 113),Z6544,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3372⟩⟩,⟨⟨⟨Z88,Z3730,Z88,Z88⟩,⟨(R u24 Z1151 24),Z4799,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1968,Z5433,Z1968,Z1968⟩,⟨Z2748,Z6927,Z2748,Z2748⟩⟩,⟨⟨(R u78 Z293 78),Z3999,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1350,(R (R (R Z4935 u12 12) u76 76) u126 126),Z1350,Z1350⟩,⟨Z2193,Z5701,Z2193,Z2193⟩,⟨(R u113 Z2927 113),(R Z7731 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z533 u12 12),Z4232,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1497 93),(R (R Z5006 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6092,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u83 Z968 83),Z4596,(R u83 Z968 83),(R u83 Z968 83)⟩,⟨Z1755,Z5262,Z1755,Z1755⟩,⟨Z2548,(R Z6608 u104 104),Z2548,Z2548⟩,Z3460⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3769,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u24 Z1209 24),(R Z4835 u124 124),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2041,(R Z5496 u124 124),Z2041,Z2041⟩,⟨(R Z2784 u126 126),(R Z7207 u104 104),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4055 u12 12) u76 76),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u83 Z1388 83),(R (R Z4953 u12 12) u76 76),(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨(R Z2239 u99 99),Z5760,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7769 u99 99) u104 104),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4328,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u29 Z1555 29),(R (R Z5024 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2421 109),(R Z6232 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3245⟩,⟨⟨Z1003,Z4679,Z1003,Z1003⟩,⟨Z1823,Z5317,Z1823,Z1823⟩,⟨(R u49 Z2586 49),Z6681,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1008 24),Z4691,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1828,(R Z5324 u124 124),Z1828,Z1828⟩,⟨(R u113 Z2603 113),Z6704,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z173,Z3794,Z173,Z173⟩,⟨(R u24 Z1214 24),Z4840,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2046,(R Z5501 u126 126),Z2046,Z2046⟩,⟨Z2792,(R Z7361 u64 64),Z2792,Z2792⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4064 u12 12) u76 76),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u83 Z1400 83),(R (R Z4959 u12 12) u76 76),(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨Z2245,(R Z5776 u124 124),Z2245,Z2245⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7776 u99 99),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z715 78),Z4347,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u29 Z1566 29),(R (R Z5036 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2456 u64 64),Z6272,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3261⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3639,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1065,(R (R Z4739 u12 12) u76 76),Z1065,Z1065⟩,⟨(R (R Z1866 u99 99) u104 104),Z5358,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2661,Z6832,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z207 1),Z3856,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1286 93),Z4870,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2133,Z5577,Z2133,Z2133⟩,⟨(R u103 Z2830 103),(R Z7539 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4099 u12 12) u76 76),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1428,(R (R (R Z4976 u12 12) u76 76) u124 124),Z1428,Z1428⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5858 u126 126),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3038,(R Z7809 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R u80 Z812 80),Z4435,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z5052 u12 12) u76 76) u126 126),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2495 49),(R Z6500 u99 99),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3691,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1138,Z4775,Z1138,Z1138⟩,⟨Z1930,Z5389,Z1930,Z1930⟩,⟨(R u113 Z2713 113),(R Z6859 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3882,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1335,(R (R Z4923 u12 12) u76 76),Z1335,Z1335⟩,⟨Z2176,(R Z5635 u124 124),Z2176,Z2176⟩,⟨Z2877,(R Z7707 u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u78 Z491 78),Z4203,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u29 Z1476 29),(R (R Z4993 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2325 109),Z6036,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3061⟩,⟨⟨Z920,Z4531,Z920,Z920⟩,⟨Z1731,Z5213,Z1731,Z1731⟩,⟨Z2522,Z6564,Z2522,Z2522⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3739,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u83 Z1191 83),Z4812,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R Z1974 u104 104),Z5459,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2757,(R Z7011 u104 104),Z2757,Z2757⟩⟩,⟨⟨Z314,Z4023,Z314,Z314⟩,⟨Z1357,(R (R Z4941 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2209,Z5739,Z2209,Z2209⟩,⟨Z2942,(R (R Z7740 u64 64) u99 99),Z2942,Z2942⟩⟩,⟨⟨Z554,(R Z4244 u124 124),Z554,Z554⟩,⟨(R u29 Z1505 29),(R (R Z5011 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),Z6128,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u83 Z980 83),(R Z4616 u126 126),(R u83 Z980 83),(R u83 Z980 83)⟩,⟨Z1762,Z5299,Z1762,Z1762⟩,⟨(R u113 Z2553 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3591,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u83 Z1018 83),(R Z4711 u124 124),(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1832,Z5331,Z1832,Z1832⟩,⟨(R u113 (R u83 Z2616 83) 113),(R Z6723 u104 104),(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩⟩,⟨⟨Z180,Z3816,Z180,Z180⟩,⟨(R u24 Z1218 24),Z4848,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2050,Z5531,Z2050,Z2050⟩,⟨(R Z2811 u39 39),(R (R Z7376 u64 64) u104 104),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z353,(R (R Z4071 u12 12) u76 76),Z353,Z353⟩,⟨(R u83 Z1404 83),(R (R (R Z4963 u12 12) u76 76) u124 124),(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2253,(R Z5805 u126 126),Z2253,Z2253⟩,⟨Z3005,(R (R Z7795 u64 64) u99 99),Z3005,Z3005⟩⟩,⟨⟨(R Z746 u16 16),(R Z4364 u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1580 93),(R (R (R Z5040 u12 12) u76 76) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6364,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1082 93),(R (R Z4744 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1870 u104 104),Z5375,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2670,(R Z6840 u104 104),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z232 65),Z3863,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1299 93),Z4875,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2151,Z5588,Z2151,Z2151⟩,⟨Z2835,(R Z7543 u104 104),Z2835,Z2835⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4105 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1440,(R (R Z4980 u12 12) u76 76),Z1440,Z1440⟩,⟨(R u45 Z2303 45),(R Z5867 u124 124),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3044,(R (R Z7817 u64 64) u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u80 Z823 80),Z4447,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u80 Z1651 80),(R (R (R Z5056 u12 12) u76 76) u126 126),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2505 49),Z6516,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1142 u88 88),(R Z4782 u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1943,(R Z5409 u124 124),Z1943,Z1943⟩,⟨Z2731,(R Z6868 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z286,(R (R Z3973 u12 12) u76 76),Z286,Z286⟩,⟨Z1342,(R (R Z4927 u12 12) u76 76),Z1342,Z1342⟩,⟨Z2181,Z5656,Z2181,Z2181⟩,⟨(R (R Z2890 u88 88) u104 104),Z7712,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u78 Z503 78),Z4211,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u93 Z1486 93),(R (R Z4998 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2331 45),Z6064,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3068⟩,⟨⟨Z924,Z4552,Z924,Z924⟩,⟨Z1737,Z5226,Z1737,Z1737⟩,⟨(R u49 Z2526 49),(R Z6580 u99 99),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z3759,(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨(R u24 Z1202 24),Z4822,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u103 Z2023 103),Z5469,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2772,(R Z7087 u104 104),Z2772,Z2772⟩⟩,⟨⟨(R Z325 u39 39),Z4035,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1363,(R (R Z4946 u12 12) u76 76),Z1363,Z1363⟩,⟨Z2218,Z5743,Z2218,Z2218⟩,⟨Z2958,(R Z7745 u104 104),Z2958,Z2958⟩⟩,⟨⟨Z558,Z4280,Z558,Z558⟩,⟨(R u93 Z1528 93),(R (R Z5016 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),Z6196,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3211⟩,⟨⟨(R u83 (R Z985 u81 81) 83),Z4659,(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,⟨(R Z1788 u39 39),Z5306,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2557 113),Z6648,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3615,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u83 Z1025 83),Z4720,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z1836,(R Z5338 u126 126),Z1836,Z1836⟩,⟨Z2647,(R Z6740 u104 104),Z2647,Z2647⟩⟩,⟨⟨(R Z189 u76 76),Z3823,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u24 Z1222 24),(R Z4857 u126 126),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2083,(R Z5540 u126 126),Z2083,Z2083⟩,⟨(R u103 Z2819 103),(R Z7391 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u24 Z363 24),(R (R Z4080 u12 12) u76 76),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1414,(R (R Z4967 u12 12) u76 76),Z1414,Z1414⟩,⟨(R Z2266 u12 12),(R Z5841 u126 126),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3012,(R Z7800 u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u80 Z757 80),Z4388,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1590 93),(R (R (R Z5044 u12 12) u76 76) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2473,Z6376,Z2473,Z2473⟩,(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3665,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1107 24),(R (R (R Z4748 u12 12) u76 76) u124 124),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1894 u39 39),(R Z5379 u124 124),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2677,(R (R Z6848 u99 99) u104 104),Z2677,Z2677⟩⟩,⟨⟨Z263,Z3874,Z263,Z263⟩,⟨Z1311,Z4888,Z1311,Z1311⟩,⟨Z2157,(R Z5606 u126 126),Z2157,Z2157⟩,⟨(R u24 Z2850 24),(R Z7556 u64 64),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4111 u12 12) u76 76) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z4985 u12 12) u76 76),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2314 109),Z5992,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3048 u124 124),(R Z7831 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4480,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5197,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2509 113),(R Z6532 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1146,Z4789,Z1146,Z1146⟩,⟨Z1956,Z5426,Z1956,Z1956⟩,⟨Z2742,(R Z6883 u64 64),Z2742,Z2742⟩⟩,⟨⟨(R u78 Z290 78),Z3984,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1347,(R (R Z4932 u12 12) u76 76),Z1347,Z1347⟩,⟨Z2185,(R Z5677 u124 124),Z2185,Z2185⟩,⟨(R u49 Z2895 49),Z7721,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z512,Z4220,Z512,Z512⟩,⟨(R u93 Z1492 93),(R (R Z5002 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2337 45),Z6080,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z933 u81 81),(R Z4580 u124 124),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1752,Z5253,Z1752,Z1752⟩,⟨(R u49 Z2530 49),(R Z6596 u99 99),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3427⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨(R u24 Z1206 24),Z4826,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5476,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2781 u126 126),(R (R Z7151 u64 64) u104 104),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4043 u126 126),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1382 u19 19),(R (R (R Z4950 u12 12) u76 76) u126 126),(R Z1382 u19 19),(R Z1382 u19 19)⟩,⟨(R Z2236 u99 99),Z5754,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2965,(R Z7758 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R Z562 u76 76),Z4316,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z5020 u12 12) u76 76),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2411 109),Z6216,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3237⟩,⟨⟨(R u24 Z1000 24),(R Z4668 u126 126),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1820,Z5313,Z1820,Z1820⟩,⟨(R u49 Z2576 49),Z6668,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1035,(R (R Z4735 u12 12) u76 76),Z1035,Z1035⟩,⟨Z1859,Z5345,Z1859,Z1859⟩,⟨Z2652,(R Z6798 u104 104),Z2652,Z2652⟩⟩,⟨⟨(R Z193 u76 76),Z3852,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1254,Z4864,Z1254,Z1254⟩,⟨(R u109 Z2116 109),(R Z5557 u126 126),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2823 103),(R Z7514 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4087 u12 12) u76 76),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1420,(R (R Z4972 u12 12) u76 76),Z1420,Z1420⟩,⟨Z2273,Z5849,Z2273,Z2273⟩,⟨Z3021,(R Z7805 u104 104),Z3021,Z3021⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R Z4416 u126 126),(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨(R u93 Z1594 93),(R (R (R Z5048 u12 12) u76 76) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2482 u104 104),Z6392,(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3675,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1120,Z4770,Z1120,Z1120⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5385,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2681,(R (R Z6855 u64 64) u99 99),Z2681,Z2681⟩⟩,⟨⟨(R u78 Z275 78),Z3878,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1327,(R Z4902 u124 124),Z1327,Z1327⟩,⟨Z2164,Z5616,Z2164,Z2164⟩,⟨(R u24 Z2859 24),(R Z7689 u104 104),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4119 u12 12) u76 76),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1469 29),(R (R (R Z4989 u12 12) u76 76) u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),Z6012,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3054,Z7844,Z3054,Z3054⟩⟩,⟨⟨Z905,Z4512,Z905,Z905⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5206 u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),Z6548,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3732,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1158 24),Z4802,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1969,Z5434,Z1969,Z1969⟩,⟨Z2749,(R Z6931 u64 64),Z2749,Z2749⟩⟩,⟨⟨Z296,Z4007,Z296,Z296⟩,⟨Z1353,(R (R Z4936 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2197,(R Z5723 u126 126),Z2197,Z2197⟩,⟨(R u113 Z2928 113),(R (R Z7733 u99 99) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z534 u12 12),Z4236,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5007 u12 12) u76 76),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2360 109),Z6096,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u83 Z969 83),Z4604,(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z1756,(R Z5265 u124 124),Z1756,Z1756⟩,⟨(R u113 Z2549 113),(R Z6612 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3462⟩⟩,⟨⟨⟨Z164,Z3774,Z164,Z164⟩,⟨(R u24 Z1210 24),(R Z4836 u126 126),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2042,(R Z5497 u126 126),Z2042,Z2042⟩,⟨(R Z2785 u126 126),(R (R Z7271 u64 64) u104 104),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z340,(R (R Z4056 u12 12) u76 76),Z340,Z340⟩,⟨(R u83 Z1391 83),(R (R Z4954 u12 12) u76 76),(R u83 Z1391 83),(R u83 Z1391 83)⟩,⟨(R Z2240 u99 99),Z5768,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7770 u99 99) u104 104),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4331,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u29 Z1556 29),(R (R Z5025 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6240,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3246⟩,⟨⟨Z1004,Z4680,Z1004,Z1004⟩,⟨Z1824,Z5318,Z1824,Z1824⟩,⟨(R u49 Z2587 49),Z6683,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3585,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1009,Z4692,Z1009,Z1009⟩,⟨Z1829,Z5326,Z1829,Z1829⟩,⟨(R u113 (R u83 Z2605 83) 113),(R Z6708 u64 64),(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩⟩,⟨⟨Z174,Z3797,Z174,Z174⟩,⟨(R u24 Z1215 24),Z4845,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2047,Z5510,Z2047,Z2047⟩,⟨Z2796,(R (R Z7369 u64 64) u99 99),Z2796,Z2796⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4065 u12 12) u76 76),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u83 Z1401 83),(R (R Z4960 u12 12) u76 76),(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨Z2247,(R (R Z5786 u124 124) u126 126),Z2247,Z2247⟩,⟨Z2999,(R (R Z7781 u64 64) u99 99),Z2999,Z2999⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4352,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1567 29),(R (R Z5037 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6284,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3641,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1070 93),(R (R Z4740 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1867 u99 99) u104 104),Z5363,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2664,Z6833,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z221 65),Z3857,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),Z4872,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2136,(R Z5578 u124 124),Z2136,Z2136⟩,⟨Z2831,(R Z7540 u104 104),Z2831,Z2831⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z4100 u12 12) u76 76),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1431,(R (R (R Z4977 u12 12) u76 76) u126 126),Z1431,Z1431⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z5863 u124 124),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3041,(R Z7810 u104 104),Z3041,Z3041⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z4436,(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨(R u80 Z1638 80),(R (R Z5053 u12 12) u76 76),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2497 49),Z6505,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3694,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1139,Z4777,Z1139,Z1139⟩,⟨Z1936,Z5398,Z1936,Z1936⟩,⟨(R u113 Z2714 113),(R Z6860 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z283,Z3883,Z283,Z283⟩,⟨Z1336,(R (R Z4924 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2177,(R Z5644 u124 124),Z2177,Z2177⟩,⟨(R Z2887 u104 104),(R Z7709 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u78 Z492 78),Z4204,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u29 Z1483 29),(R (R Z4995 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6040,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3062⟩,⟨⟨Z921,Z4540,Z921,Z921⟩,⟨Z1733,Z5216,Z1733,Z1733⟩,⟨(R u49 Z2523 49),(R Z6568 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3741,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u83 Z1192 83),Z4813,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z1975,Z5464,Z1975,Z1975⟩,⟨Z2763,(R Z7012 u104 104),Z2763,Z2763⟩⟩,⟨⟨Z317,Z4024,Z317,Z317⟩,⟨Z1358,(R (R Z4942 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2210,(R Z5740 u124 124),Z2210,Z2210⟩,⟨Z2946,(R Z7741 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z555,(R Z4248 u126 126),Z555,Z555⟩,⟨(R u29 Z1507 29),(R (R Z5012 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2385 45),Z6148,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u83 Z981 83),Z4620,(R u83 Z981 83),(R u83 Z981 83)⟩,⟨Z1763,(R Z5301 u126 126),Z1763,Z1763⟩,⟨(R u113 Z2554 113),Z6632,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3596,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u83 Z1019 83),(R Z4712 u124 124),(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨Z1833,Z5333,Z1833,Z1833⟩,⟨Z2628,Z6724,Z2628,Z2628⟩⟩,⟨⟨Z183,Z3818,Z183,Z183⟩,⟨(R u24 Z1219 24),Z4850,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R Z2051 u39 39),Z5533,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2812 u39 39),(R Z7382 u64 64),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z354,(R (R Z4073 u12 12) u76 76),Z354,Z354⟩,⟨(R u83 Z1406 83),(R (R (R Z4964 u12 12) u76 76) u126 126),(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2254,Z5807,Z2254,Z2254⟩,⟨Z3006,(R (R Z7796 u64 64) u99 99),Z3006,Z3006⟩⟩,⟨⟨(R Z747 u16 16),Z4368,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z5041 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2467,(R Z6368 u99 99),Z2467,Z2467⟩,Z3310⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3647,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u93 Z1083 93),(R (R Z4745 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1871,Z5376,Z1871,Z1871⟩,⟨Z2673,Z6841,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z233 65),Z3866,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1304 u81 81),Z4885,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2152,Z5599,Z2152,Z2152⟩,⟨Z2840,(R Z7544 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4107 u12 12) u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1441,(R (R Z4981 u12 12) u76 76),Z1441,Z1441⟩,⟨(R u45 Z2306 45),Z5956,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3045,(R Z7822 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z4448,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R Z1654 u88 88),Z5193,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2506 113),Z6520,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1143 u88 88),Z4783,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1945,(R Z5410 u126 126),Z1945,Z1945⟩,⟨Z2734,(R Z6873 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z3975 u12 12) u76 76),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1343,(R (R Z4928 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2182,(R Z5661 u126 126),Z2182,Z2182⟩,⟨(R (R Z2891 u88 88) u104 104),Z7715,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u78 Z504 78),Z4212,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u93 Z1488 93),(R (R (R Z4999 u12 12) u76 76) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2332 45),(R Z6068 u99 99),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3072⟩,⟨⟨Z926,Z4556,Z926,Z926⟩,⟨Z1749,Z5229,Z1749,Z1749⟩,⟨(R u49 Z2527 49),(R Z6584 u99 99),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3760,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1203 24),(R Z4823 u124 124),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),(R Z5470 u124 124),(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨Z2773,(R Z7120 u104 104),Z2773,Z2773⟩⟩,⟨⟨Z329,Z4036,Z329,Z329⟩,⟨Z1367,(R (R Z4947 u12 12) u76 76),Z1367,Z1367⟩,⟨Z2222,(R (R Z5750 u124 124) u126 126),Z2222,Z2222⟩,⟨Z2959,(R (R Z7747 u64 64) u104 104),Z2959,Z2959⟩⟩,⟨⟨(R Z559 u76 76),Z4296,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R (R Z5017 u12 12) u76 76),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u45 Z2398 45),(R Z6200 u99 99),(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u83 (R Z986 u81 81) 83),Z4660,(R u83 (R Z986 u81 81) 83),(R u83 (R Z986 u81 81) 83)⟩,⟨Z1789,(R Z5308 u126 126),Z1789,Z1789⟩,⟨(R u113 Z2558 113),(R Z6652 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3616,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1029,(R (R Z4724 u124 124) u126 126),Z1029,Z1029⟩,⟨Z1837,Z5339,Z1837,Z1837⟩,⟨Z2649,(R Z6747 u64 64),Z2649,Z2649⟩⟩,⟨⟨Z190,Z3824,Z190,Z190⟩,⟨(R u24 Z1224 24),Z4858,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨(R u45 Z2084 45),Z5541,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2820,(R Z7394 u64 64),Z2820,Z2820⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4081 u12 12) u76 76),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1415,(R (R Z4968 u12 12) u76 76),Z1415,Z1415⟩,⟨(R Z2267 u12 12),(R Z5844 u124 124),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3016,(R Z7801 u104 104),Z3016,Z3016⟩⟩,⟨⟨(R u80 Z758 80),Z4396,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1591 93),(R (R (R Z5045 u12 12) u76 76) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2474 80),Z6380,(R u80 Z2474 80),(R u80 Z2474 80)⟩,(R Z3314 u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3668,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1108 24),(R (R (R Z4749 u12 12) u76 76) u126 126),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5380 u126 126),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2678 u124 124),(R Z6849 u99 99),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z268 u14 14),Z3875,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1321,(R Z4898 u124 124),Z1321,Z1321⟩,⟨Z2158,Z5607,Z2158,Z2158⟩,⟨Z2852,Z7559,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4112 u12 12) u76 76) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z4986 u12 12) u76 76),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2315 109),(R Z5996 u99 99),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3049 u124 124),(R Z7832 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z883,Z4492,Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5202,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),(R Z6536 u99 99),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3725,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1147 u88 88),Z4790,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1957,(R Z5429 u126 126),Z1957,Z1957⟩,⟨Z2743,(R Z6893 u104 104),Z2743,Z2743⟩⟩,⟨⟨(R u78 Z291 78),Z3992,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1348,(R (R Z4933 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2187,Z5693,Z2187,Z2187⟩,⟨(R u49 Z2902 49),Z7725,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z525,Z4227,Z525,Z525⟩,⟨(R u93 Z1493 93),(R (R Z5003 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),Z6084,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3078 u64 64)⟩,⟨⟨(R Z934 u81 81),(R Z4584 u126 126),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1753,(R Z5255 u124 124),Z1753,Z1753⟩,⟨(R u49 Z2531 49),(R (R Z6600 u64 64) u99 99),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3428⟩⟩,⟨⟨⟨Z147,Z3764,Z147,Z147⟩,⟨(R u24 Z1207 24),Z4827,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),Z5489,(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨(R Z2782 u126 126),(R Z7157 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z334,(R Z4044 u126 126),Z334,Z334⟩,⟨Z1383,(R (R Z4951 u12 12) u76 76),Z1383,Z1383⟩,⟨(R Z2237 u99 99),Z5757,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z2982,Z7761,Z2982,Z2982⟩⟩,⟨⟨(R Z563 u76 76),Z4320,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1553,(R (R Z5022 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6224,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3242⟩,⟨⟨(R u24 Z1001 24),Z4672,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1821,Z5314,Z1821,Z1821⟩,⟨(R u49 Z2577 49),(R Z6672 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1041 u88 88),(R (R Z4736 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1860,(R Z5349 u124 124),Z1860,Z1860⟩,⟨Z2653,Z6800,Z2653,Z2653⟩⟩,⟨⟨Z194,Z3853,Z194,Z194⟩,⟨(R u29 Z1255 29),(R Z4865 u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),Z5558,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2827 103),Z7516,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4088 u12 12) u76 76),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1422,(R (R Z4973 u12 12) u76 76),Z1422,Z1422⟩,⟨Z2279,(R Z5852 u126 126),Z2279,Z2279⟩,⟨Z3023,(R Z7806 u104 104),Z3023,Z3023⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4420,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u93 Z1595 93),(R (R (R Z5049 u12 12) u76 76) u126 126),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2490 49),Z6396,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3677,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1127,Z4771,Z1127,Z1127⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5386,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2682 49),(R Z6856 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z276,Z3879,Z276,Z276⟩,⟨Z1329,(R Z4903 u126 126),Z1329,Z1329⟩,⟨Z2165,Z5620,Z2165,Z2165⟩,⟨Z2867,(R (R Z7697 u99 99) u104 104),Z2867,Z2867⟩⟩,⟨⟨Z459,(R (R Z4120 u12 12) u76 76),Z459,Z459⟩,⟨(R u29 Z1471 29),(R (R Z4990 u12 12) u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2320 109),Z6016,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3055,Z7846,Z3055,Z3055⟩⟩,⟨⟨Z906,Z4516,Z906,Z906⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5207,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),Z6552,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3733,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u83 Z1186 83),Z4803,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨(R Z1971 u104 104),Z5436,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2750,(R Z6951 u104 104),Z2750,Z2750⟩⟩,⟨⟨Z300,Z4012,Z300,Z300⟩,⟨Z1354,(R (R Z4937 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2198,Z5732,Z2198,Z2198⟩,⟨(R u113 Z2933 113),(R Z7734 u99 99),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z536 u12 12),Z4239,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1501 29),(R (R Z5008 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6100 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u83 Z970 83),Z4607,(R u83 Z970 83),(R u83 Z970 83)⟩,⟨Z1759,(R Z5283 u126 126),Z1759,Z1759⟩,⟨(R u113 Z2550 113),(R Z6616 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3463⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3780,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u24 Z1211 24),Z4837,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2043,Z5498,Z2043,Z2043⟩,⟨(R Z2786 u126 126),Z7285,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4057 u12 12) u76 76),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u83 Z1394 83),(R (R Z4955 u12 12) u76 76),(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R Z2241 u99 99),Z5770,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z7771 u99 99) u104 104),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4332,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u29 Z1557 29),(R (R (R Z5026 u12 12) u76 76) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6252,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3258⟩,⟨⟨Z1005,(R Z4683 u124 124),Z1005,Z1005⟩,⟨Z1825,Z5320,Z1825,Z1825⟩,⟨(R u49 Z2589 49),Z6684,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3586,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1013 u19 19),Z4696,(R Z1013 u19 19),(R Z1013 u19 19)⟩,⟨Z1830,Z5327,Z1830,Z1830⟩,⟨(R u113 Z2612 113),(R Z6712 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z177,Z3799,Z177,Z177⟩,⟨(R u24 Z1216 24),(R Z4846 u124 124),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2048,Z5521,Z2048,Z2048⟩,⟨Z2809,(R Z7370 u104 104),Z2809,Z2809⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4067 u12 12) u76 76),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1402,(R (R Z4961 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2248,(R Z5787 u124 124),Z2248,Z2248⟩,⟨Z3000,(R (R Z7786 u64 64) u99 99),Z3000,Z3000⟩⟩,⟨⟨Z724,Z4356,Z724,Z724⟩,⟨(R u29 Z1568 29),(R (R Z5038 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6292 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3298⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),(R (R Z4741 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1868 u99 99),Z5368,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2666,Z6837,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z226 65),Z3860,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1292 93),(R Z4873 u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2149,(R Z5582 u126 126),Z2149,Z2149⟩,⟨(R u103 Z2832 103),(R Z7541 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4103 u12 12) u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1434 u12 12),(R (R Z4978 u12 12) u76 76),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u45 Z2297 45),(R Z5864 u126 126),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3042,(R (R Z7811 u64 64) u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),Z4443,(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨(R u80 Z1642 80),(R (R (R (R Z5054 u12 12) u76 76) u124 124) u126 126),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2500 49),Z6508,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3707,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1140,Z4780,Z1140,Z1140⟩,⟨Z1937,Z5403,Z1937,Z1937⟩,⟨(R u113 Z2719 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z284 78),Z3885,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1337,(R (R Z4925 u12 12) u76 76),Z1337,Z1337⟩,⟨Z2178,(R Z5645 u126 126),Z2178,Z2178⟩,⟨(R Z2888 u88 88),(R Z7710 u104 104),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z495,Z4207,Z495,Z495⟩,⟨(R u93 Z1484 93),(R (R Z4996 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,Z6048,Z2329,Z2329⟩,Z3066⟩,⟨⟨Z922,(R Z4544 u124 124),Z922,Z922⟩,⟨Z1735,Z5223,Z1735,Z1735⟩,⟨(R u49 Z2524 49),(R (R Z6572 u99 99) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u83 Z1193 83),Z4814,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R Z1976 u104 104),Z5466,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2764,(R (R Z7015 u64 64) u104 104),Z2764,Z2764⟩⟩,⟨⟨(R Z323 u39 39),Z4027,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1359,(R (R Z4943 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2211,(R Z5741 u126 126),Z2211,Z2211⟩,⟨Z2952,(R Z7742 u104 104),Z2952,Z2952⟩⟩,⟨⟨Z556,Z4252,Z556,Z556⟩,⟨(R u29 Z1509 29),(R (R Z5014 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2386 45),Z6180,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u83 (R Z983 u81 81) 83),Z4652,(R u83 (R Z983 u81 81) 83),(R u83 (R Z983 u81 81) 83)⟩,⟨(R Z1786 u39 39),Z5302,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2555 113),Z6636,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u83 Z1023 83),(R Z4715 u126 126),(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1834,Z5335,Z1834,Z1834⟩,⟨Z2645,Z6729,Z2645,Z2645⟩⟩,⟨⟨Z186,Z3820,Z186,Z186⟩,⟨(R u24 Z1220 24),Z4855,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨(R Z2052 u39 39),Z5535,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u103 Z2816 103),(R Z7387 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4075 u12 12) u76 76),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1409,(R (R Z4965 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2256,(R Z5809 u126 126),Z2256,Z2256⟩,⟨Z3009,(R Z7797 u104 104),Z3009,Z3009⟩⟩,⟨⟨(R Z748 u16 16),Z4380,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z5042 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u80 Z2468 80),(R Z6371 u104 104),(R u80 Z2468 80),(R u80 Z2468 80)⟩,(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨⟨Z35,Z3649,Z35,Z35⟩,⟨(R Z1091 u81 81),(R (R Z4746 u12 12) u76 76),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u45 Z1879 45),Z5377,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2675 u124 124),Z6842,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z244 u77 77),Z3868,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1307,(R Z4886 u124 124),Z1307,Z1307⟩,⟨Z2153,Z5601,Z2153,Z2153⟩,⟨(R u24 Z2844 24),(R (R Z7545 u64 64) u104 104),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4108 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1444,(R (R Z4982 u12 12) u76 76),Z1444,Z1444⟩,⟨(R u45 Z2312 45),Z5976,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3046 u124 124),Z7825,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4460 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1659,Z5195,Z1659,Z1659⟩,⟨(R u113 Z2507 113),Z6524,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3718,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1144 u88 88),Z4784,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1946,Z5411,Z1946,Z1946⟩,⟨Z2736,Z6876,Z2736,Z2736⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z3976 u12 12) u76 76),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1344,(R (R Z4930 u12 12) u76 76),Z1344,Z1344⟩,⟨Z2183,Z5662,Z2183,Z2183⟩,⟨(R (R Z2892 u88 88) u104 104),Z7716,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z505,Z4216,Z505,Z505⟩,⟨(R u93 Z1489 93),(R (R (R Z5000 u12 12) u76 76) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2334 45),(R Z6072 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3073 u64 64)⟩,⟨⟨Z927,Z4568,Z927,Z927⟩,⟨Z1750,Z5246,Z1750,Z1750⟩,⟨(R u49 Z2528 49),(R Z6588 u99 99),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3422⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3761,(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨(R u24 Z1204 24),(R Z4824 u126 126),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),(R Z5471 u126 126),(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨Z2776,(R Z7145 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R u103 Z330 103),(R Z4039 u124 124),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1370,(R (R Z4948 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2225,(R Z5751 u124 124),Z2225,Z2225⟩,⟨Z2962,Z7748,Z2962,Z2962⟩⟩,⟨⟨(R Z560 u76 76),(R Z4308 u126 126),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1531 93),(R (R (R Z5018 u12 12) u76 76) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),Z6208,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u83 (R Z988 u81 81) 83),(R Z4664 u124 124),(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨Z1818,(R Z5311 u124 124),Z1818,Z1818⟩,⟨Z2574,Z6656,Z2574,Z2574⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1030,(R Z4732 u126 126),Z1030,Z1030⟩,⟨Z1838,Z5342,Z1838,Z1838⟩,⟨Z2650,(R Z6778 u64 64),Z2650,Z2650⟩⟩,⟨⟨(R Z191 u76 76),Z3825,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u24 Z1225 24),Z4859,(R u24 Z1225 24),(R u24 Z1225 24)⟩,⟨(R u109 Z2110 109),Z5542,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2821 103),(R Z7396 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z366,(R (R Z4084 u12 12) u76 76),Z366,Z366⟩,⟨Z1417,(R (R Z4969 u12 12) u76 76),Z1417,Z1417⟩,⟨Z2269,(R Z5845 u126 126),Z2269,Z2269⟩,⟨Z3018,(R (R Z7802 u64 64) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u80 Z759 80),Z4399,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1592 93),(R (R Z5046 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2477 80),Z6384,(R u80 Z2477 80),(R u80 Z2477 80)⟩,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3671,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1111 24),(R (R Z4750 u12 12) u76 76),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z1905 109),Z5381,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2679 u124 124),(R Z6850 u99 99),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z269 u14 14),Z3876,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1322,(R Z4899 u126 126),Z1322,Z1322⟩,⟨Z2159,Z5611,Z2159,Z2159⟩,⟨(R u24 Z2853 24),(R Z7565 u64 64),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4115 u12 12) u76 76) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R Z4987 u12 12) u76 76),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2316 109),(R Z6000 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3050 u124 124),Z7835,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z903,Z4499,Z903,Z903⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5203,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),(R Z6540 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3726,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1148,Z4793,Z1148,Z1148⟩,⟨Z1967,Z5430,Z1967,Z1967⟩,⟨Z2745,(R Z6900 u64 64),Z2745,Z2745⟩⟩,⟨⟨Z292,Z3996,Z292,Z292⟩,⟨Z1349,(R (R (R Z4934 u12 12) u76 76) u124 124),Z1349,Z1349⟩,⟨Z2189,(R Z5699 u124 124),Z2189,Z2189⟩,⟨(R u113 Z2921 113),Z7730,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z531,Z4231,Z531,Z531⟩,⟨(R u93 Z1495 93),(R (R Z5005 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2357 109),Z6088,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u83 Z967 83),Z4588,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1754,Z5261,Z1754,Z1754⟩,⟨(R u49 Z2532 49),(R Z6604 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3430⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3767,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u24 Z1208 24),Z4831,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z5492 u126 126),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2783,Z7165,Z2783,Z2783⟩⟩,⟨⟨(R u103 Z335 103),Z4048,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1386 u19 19),(R (R Z4952 u12 12) u76 76),(R Z1386 u19 19),(R Z1386 u19 19)⟩,⟨Z2238,(R Z5758 u124 124),Z2238,Z2238⟩,⟨Z2992,(R Z7762 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4324,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1554 29),(R (R Z5023 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2420 109),Z6228,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3243⟩,⟨⟨(R u24 Z1002 24),Z4675,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1822,Z5316,Z1822,Z1822⟩,⟨(R u49 Z2578 49),Z6680,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1042,(R (R Z4737 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1864,(R Z5350 u126 126),Z1864,Z1864⟩,⟨Z2654,(R Z6805 u64 64),Z2654,Z2654⟩⟩,⟨⟨(R u1 Z195 1),Z3854,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1278,Z4867,Z1278,Z1278⟩,⟨(R u109 Z2122 109),(R Z5570 u126 126),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2828,(R Z7523 u104 104),Z2828,Z2828⟩⟩,⟨⟨Z380,(R (R Z4095 u12 12) u76 76),Z380,Z380⟩,⟨Z1424,(R (R Z4974 u12 12) u76 76),Z1424,Z1424⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5854 u124 124),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3025,(R (R Z7807 u64 64) u104 104),Z3025,Z3025⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4423,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1606,(R (R Z5050 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u49 Z2492 49),(R Z6400 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3689,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1128,Z4772,Z1128,Z1128⟩,⟨(R u109 Z1917 109),(R Z5387 u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2693 49),(R Z6857 u104 104),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z277,Z3880,Z277,Z277⟩,⟨Z1330,(R (R Z4921 u12 12) u76 76),Z1330,Z1330⟩,⟨Z2171,(R Z5622 u124 124),Z2171,Z2171⟩,⟨Z2868,(R Z7705 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4196,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u29 Z1473 29),(R (R Z4991 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),Z6020,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3056,(R Z7847 u64 64),Z3056,Z3056⟩⟩,⟨⟨Z907,Z4520,Z907,Z907⟩,⟨Z1712,Z5211,Z1712,Z1712⟩,⟨(R u113 Z2518 113),Z6556,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u83 Z1187 83),Z4804,(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨(R Z1972 u104 104),Z5444,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2752,Z6987,Z2752,Z2752⟩⟩,⟨⟨Z302,Z4015,Z302,Z302⟩,⟨Z1355,(R (R Z4938 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2199,(R Z5735 u124 124),Z2199,Z2199⟩,⟨(R u113 Z2934 113),(R Z7735 u99 99),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z550,Z4240,Z550,Z550⟩,⟨(R u29 Z1502 29),(R (R (R Z5009 u12 12) u76 76) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6104,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u83 Z971 83),Z4608,(R u83 Z971 83),(R u83 Z971 83)⟩,⟨Z1760,Z5284,Z1760,Z1760⟩,⟨(R u113 Z2551 113),(R Z6620 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3465⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3787,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u24 Z1212 24),Z4838,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2044,Z5499,Z2044,Z2044⟩,⟨Z2787,(R Z7286 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4059 u12 12) u76 76),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u83 Z1395 83),(R (R Z4956 u12 12) u76 76),(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2242,(R Z5771 u124 124),Z2242,Z2242⟩,⟨(R Z2996 u124 124),(R (R Z7773 u99 99) u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4336,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u29 Z1564 29),(R (R (R Z5027 u12 12) u76 76) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2424 109),Z6256,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3259⟩,⟨⟨(R u24 Z1006 24),(R Z4684 u124 124),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1826,Z5321,Z1826,Z1826⟩,⟨(R Z2600 u19 19),(R Z6688 u64 64),(R Z2600 u19 19),(R Z2600 u19 19)⟩,Z3568⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33660 ok33660)
