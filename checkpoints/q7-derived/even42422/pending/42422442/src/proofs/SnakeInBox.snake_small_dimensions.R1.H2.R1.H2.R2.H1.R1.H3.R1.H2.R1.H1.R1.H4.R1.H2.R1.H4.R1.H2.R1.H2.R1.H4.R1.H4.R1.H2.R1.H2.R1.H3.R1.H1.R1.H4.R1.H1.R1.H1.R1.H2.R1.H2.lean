import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s29545 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 11543273516) (lf 286725) (lf 286725)) (node (lf 11363716799950764670996) (lf 756691604454309918) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 778267) (lf 129752774959212) (lf 778267) (lf 778267)) (node (lf 113038991888536552793096246) (lf 127555697704968) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 7748434236364146507923) (lf 900827139401121836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564861) (lf 9371756729744811786280) (lf 1564861) (lf 1564861)) (node (lf 1925283) (lf 138005219033100) (lf 1925283) (lf 1925283)) (node (lf 16980549869) (lf 130854232637488) (lf 16980549869) (lf 16980549869))) (node (node (lf 29140078338053) (lf 95668115193886) (lf 29140078338053) (lf 29140078338053)) (node (lf 581699) (lf 7527091332868290822190) (lf 581699) (lf 581699)) (node (lf 136904835899561) (lf 1130531060825522212) (lf 136904835899561) (lf 136904835899561)) (lf 3211559)) (node (node (lf 15772016811) (lf 139650057355316) (lf 15772016811) (lf 15772016811)) (node (lf 12249124504285601153036) (lf 100062001217590) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129856946281) (lf 138003206406212) (lf 62129856946281) (lf 62129856946281)) (lf 3375457))) (node (node (node (lf 2483101701) (lf 13691805772) (lf 2483101701) (lf 2483101701)) (node (lf 65424633258023) (lf 9297969747952281223198) (lf 65424633258023) (lf 65424633258023)) (node (lf 1663131) (lf 16845832200) (lf 1663131) (lf 1663131)) (node (lf 140204310192311) (lf 118757322309646) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3691241495) (lf 900815593925050414) (lf 3691241495) (lf 3691241495)) (node (lf 4362575925) (lf 9298059825442386935848) (lf 4362575925) (lf 4362575925)) (node (lf 15638241477) (lf 129752774836238) (lf 15638241477) (lf 15638241477)) (node (lf 17114833137) (lf 1098986073566904388) (lf 17114833137) (lf 17114833137))) (node (node (lf 8412526037914533249156) (lf 100066832859176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026932878649893058) (lf 9150503890549486485550) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040943787) (lf 118758397141030) (lf 16040943787) (lf 16040943787)) (lf 3375413)) (node (node (lf 26941189349415) (lf 12885688384) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728595) (lf 1080969471202164800) (lf 1728595) (lf 1728595)) (node (lf 16175177961) (lf 1130533262130511942) (lf 16175177961) (lf 16175177961)) (lf 3342697))) (node (node (node (lf 2617368583) (lf 16107044931) (lf 2617368583) (lf 2617368583)) (node (lf 135801968320663) (lf 1134993975838146590) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376054863) (lf 138004682096648) (lf 6376054863) (lf 6376054863)) (node (lf 136905775554777) (lf 1044936278686892054) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 963870385950048390) (lf 105564055699520) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592287) (lf 7084360466799689891884) (lf 4362592287) (lf 4362592287)) (node (lf 7449927719) (lf 891797948303196180) (lf 7449927719) (lf 7449927719)) (node (lf 3187075) (lf 9076861042636729712710) (lf 3187075) (lf 3187075))) (node (node (lf 127005875364007) (lf 112161729380396) (lf 127005875364007) (lf 127005875364007)) (node (lf 963880284776317062) (lf 7379562419573154644020) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 132507057627309) (lf 108862053597232) (lf 132507057627309) (lf 132507057627309)) (lf 3506497)) (node (node (lf 130854635823274) (lf 688206) (lf 130854635823274) (lf 130854635823274)) (node (lf 12544308438262509764628) (lf 1135019264605585484) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 68727597867093) (lf 1062977065811017832) (lf 68727597867093) (lf 68727597867093)) (lf 3309943))) (node (node (node (lf 1207006482449645572) (lf 1144003926154002462) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 136902151184553) (lf 6641611585233067819048) (lf 136902151184553) (lf 136902151184553)) (node (lf 942183) (lf 12349300748) (lf 942183) (lf 942183)) (node (lf 16711884985) (lf 1044953871812460580) (lf 16711884985) (lf 16711884985))) (node (node (lf 10551960982613777399830) (lf 139651063988308) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325167) (lf 8855355984270085161004) (lf 17114325167) (lf 17114325167)) (node (lf 66528037642341) (lf 138003206029334) (lf 66528037642341) (lf 66528037642341)) (lf 3195149)) (node (node (lf 57727649128457) (lf 117659421818926) (lf 57727649128457) (lf 57727649128457)) (node (lf 15638012101) (lf 98962489638964) (lf 15638012101) (lf 15638012101)) (node (lf 62129856700463) (lf 108864000450630) (lf 62129856700463) (lf 62129856700463)) (lf 3457357)) (node (node (lf 11216124835161333661736) (lf 138552827412566) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 9076798002144061571270) (lf 136347495694420) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135043461982863540) (lf 1108016360619688046) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 13087653934) (lf 1204357) (lf 1204357)) (node (lf 101716973625493) (lf 6641602572536254922782) (lf 101716973625493) (lf 101716973625493)) (node (lf 104576584825608356753915930) (lf 16844439560) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905775538391) (lf 127557845188616) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 3556941829) (lf 107213927071788) (lf 3556941829) (lf 3556941829)) (node (lf 2056381) (lf 819747497601056808) (lf 2056381) (lf 2056381)) (node (lf 1876069) (lf 137999849668622) (lf 1876069) (lf 1876069)) (node (lf 9335178535360133824700) (lf 118760409694256) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 99517413531813) (lf 112160789856286) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630403) (lf 8855256906177794457646) (lf 1630403) (lf 1630403)) (node (lf 136904835670185) (lf 1130534359360454692) (lf 136904835670185) (lf 136904835670185)) (lf 3375405)) (node (node (lf 59926672416805) (lf 12214501430) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062970472097464516) (lf 1144014369366736950) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1657386792662171752) (lf 1130533261996294212) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3490145))) (node (node (node (lf 4630683653) (lf 1335380) (lf 4630683653) (lf 4630683653)) (node (lf 11437512784544503578662) (lf 819741999237611550) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321741) (lf 108856348991496) (lf 6510321741) (lf 6510321741)) (node (lf 9372063017957968232630) (lf 127557845188622) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 47830836371475) (lf 1144021519413788718) (lf 47830836371475) (lf 47830836371475)) (node (lf 8389107765) (lf 1144006672785244200) (lf 8389107765) (lf 8389107765)) (node (lf 15906676901) (lf 134150821412878) (lf 15906676901) (lf 15906676901)) (node (lf 17114734785) (lf 1107994372333289542) (lf 17114734785) (lf 17114734785))) (node (node (lf 88858040197222780681601030) (lf 11274928168) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1026932878448541828) (lf 95663954706478) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 68727060930637) (lf 1062940781927301158) (lf 68727060930637) (lf 68727060930637)) (lf 3359031)) (node (node (lf 61026184060943) (lf 139650862661696) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430134419) (lf 963880277863219272) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 1130537660177088582) (lf 7986913395) (lf 7986913395)) (lf 3244399))) (node (node (node (lf 4765048839) (lf 16912769148) (lf 4765048839) (lf 4765048839)) (node (lf 9076626847213796245654) (lf 1144001175227203614) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6375989279) (lf 138005219033096) (lf 6375989279) (lf 6375989279)) (node (lf 16712130745) (lf 1071975468637208598) (lf 16712130745) (lf 16712130745))) (node (node (lf 153933104447496) (lf 1080976073842098252) (lf 153933104447496) (lf 153933104447496)) (node (lf 8523341879) (lf 9297969755648862617644) (lf 8523341879) (lf 8523341879)) (node (lf 16577798375) (lf 1044920335634071572) (lf 16577798375) (lf 16577798375)) (node (lf 3318163) (lf 1108015265201700972) (lf 3318163) (lf 3318163))) (node (node (lf 8486322021408760414342) (lf 11543511084) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1646665) (lf 9150449850652492824628) (lf 1646665) (lf 1646665)) (node (lf 139104127393965) (lf 127553751547952) (lf 139104127393965) (lf 139104127393965)) (lf 3195205)) (node (node (lf 35737416622125) (lf 16643981390) (lf 35737416622125) (lf 35737416622125)) (node (lf 65427317907527) (lf 9298239989218691383372) (lf 65427317907527) (lf 65427317907527)) (node (lf 68727329300565) (lf 1099005862830047336) (lf 68727329300565) (lf 68727329300565)) (lf 3539321))) (node (node (node (lf 43433863536647) (lf 900827139132686376) (lf 43433863536647) (lf 43433863536647)) (node (lf 1116998273120764072) (lf 783718699374067752) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 106994141370981130044981282) (lf 138001997414412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1024123) (lf 118758396264486) (lf 1024123) (lf 1024123))) (node (node (lf 999903581552459926) (lf 1144031966183538774) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1441187619047702576) (lf 1080958476085739564) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 66527500509225) (lf 1071941933532561430) (lf 66527500509225) (lf 66527500509225)) (lf 3424537)) (node (node (lf 128105521160357) (lf 138550143057966) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663051) (lf 1135006070466150452) (lf 1663051) (lf 1663051)) (node (lf 132507192090799) (lf 127555698122856) (lf 132507192090799) (lf 132507192090799)) (lf 3342675)) (node (node (lf 12148170899) (lf 16912449632) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061472918) (lf 1080981565830070358) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 101166075904008) (lf 2023543) (lf 2023543)) (lf 3539327)))) (node (node (node (node (lf 1335431) (lf 12215148598) (lf 1335431) (lf 1335431)) (node (lf 134702322458773) (lf 7895990176750040891422) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810587) (lf 137998775795720) (lf 1810587) (lf 1810587)) (node (lf 140204444672183) (lf 1108015258624950280) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10000416900) (lf 1116987276527599660) (lf 10000416900) (lf 10000416900)) (node (lf 2056383) (lf 7379562412976084877352) (lf 2056383) (lf 2056383)) (node (lf 7047258149) (lf 16845832206) (lf 7047258149) (lf 7047258149)) (node (lf 14093884496544902529086) (lf 127557845188656) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 125906229469349) (lf 10603986974) (lf 125906229469349) (lf 125906229469349)) (node (lf 46734412161093) (lf 864786792409727022) (lf 46734412161093) (lf 46734412161093)) (node (lf 9150634525732254580904) (lf 91269867372582) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3408175)) (node (node (lf 90673421238059478307651620) (lf 136351656640566) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 61028197523471) (lf 918839882334961728) (lf 61028197523471) (lf 61028197523471)) (node (lf 1657386792527921200) (lf 1130537660042870852) (lf 1657386792527921200) (lf 1657386792527921200)) (lf 3195235))) (node (node (node (lf 13221798021) (lf 14362001475) (lf 13221798021) (lf 13221798021)) (node (lf 101717107957927) (lf 9150503881753393463326) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369933) (lf 14496784392) (lf 8389369933) (lf 8389369933)) (node (lf 2039929) (lf 118757188304916) (lf 2039929) (lf 2039929))) (node (node (lf 118209782145171) (lf 98966985932852) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980123837) (lf 1144006672785342504) (lf 16980123837) (lf 16980123837)) (node (lf 9003074085041038983332) (lf 747682760227078164) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 16712081601) (lf 135254427238518) (lf 16712081601) (lf 16712081601))) (node (node (lf 88859811120685952352403462) (lf 131952670539816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630687948871) (lf 8855401021365870575662) (lf 56630687948871) (lf 56630687948871)) (node (lf 68726792233005) (lf 1098969578946330662) (lf 68726792233005) (lf 68726792233005)) (lf 3359035)) (node (node (lf 61026049777679) (lf 13690847308) (lf 61026049777679) (lf 61026049777679)) (node (lf 46734814781461) (lf 1117002666804510792) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662515) (lf 138004280311912) (lf 16443662515) (lf 16443662515)) (lf 3457393))) (node (node (node (lf 108862792450183) (lf 17046683715) (lf 108862792450183) (lf 108862792450183)) (node (lf 101717107974313) (lf 6641602578033813061672) (lf 101717107974313) (lf 101717107974313)) (node (lf 17114587295) (lf 137998641561612) (lf 17114587295) (lf 17114587295)) (node (lf 16712114409) (lf 972868789983297572) (lf 16712114409) (lf 16712114409))) (node (node (lf 1269787) (lf 13087014990) (lf 1269787) (lf 1269787)) (node (lf 12953575607) (lf 819749696624312364) (lf 12953575607) (lf 12953575607)) (node (lf 16040911047) (lf 738675561106538518) (lf 16040911047) (lf 16040911047)) (lf 3547567)) (node (node (lf 22542605918217) (lf 139649520484396) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 918833286473154612) (lf 57729259970569) (lf 57729259970569)) (node (lf 9298240007368015970476) (lf 130852286480432) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3162439)) (node (node (lf 62126769446959) (lf 786516) (lf 62126769446959) (lf 62126769446959)) (node (lf 12618104422856248573974) (lf 1080981565829988430) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104933028083) (lf 1071986464089030764) (lf 139104933028083) (lf 139104933028083)) (lf 3391869))) (node (node (node (lf 1543675923) (lf 1080971124227833896) (lf 1543675923) (lf 1543675923)) (node (lf 499739) (lf 9297942731852075089960) (lf 499739) (lf 499739)) (node (lf 1876163) (lf 138004279394316) (lf 1876163) (lf 1876163)) (node (lf 2089211) (lf 1044953871946678310) (lf 2089211) (lf 2089211))) (node (node (lf 319523) (lf 1117024657037197347) (lf 319523) (lf 319523)) (node (lf 175926223011888) (lf 1116987273641721900) (lf 175926223011888) (lf 175926223011888)) (node (lf 108807751456828358694338600) (lf 137999715532836) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3473695)) (node (node (lf 127555698237606) (lf 112162266251316) (lf 127555698237606) (lf 127555698237606)) (node (lf 15772262603) (lf 7527136373262611120182) (lf 15772262603) (lf 15772262603)) (node (lf 140203773452463) (lf 130854233006190) (lf 140203773452463) (lf 140203773452463)) (lf 3424599)) (node (node (lf 16308920467) (lf 139654083887216) (lf 16308920467) (lf 16308920467)) (node (lf 16644776150) (lf 1117024657037197408) (lf 16644776150) (lf 16644776150)) (node (lf 66528440279095) (lf 12348424200) (lf 66528440279095) (lf 66528440279095)) (lf 139651063988259)))) (node (node (node (node (lf 7158066364012550996100) (lf 12886237248) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9002839869819446395028) (lf 7084360459103108497438) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728715) (lf 137999849668616) (lf 1728715) (lf 1728715)) (node (lf 140204310421719) (lf 118760409694220) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1237015) (lf 1144021519279570988) (lf 1237015) (lf 1237015)) (node (lf 1400987) (lf 900812290088566824) (lf 1400987) (lf 1400987)) (node (lf 7852564517) (lf 138001997414414) (lf 7852564517) (lf 7852564517)) (node (lf 17114783967) (lf 1108015258624950320) (lf 17114783967) (lf 17114783967))) (node (node (lf 125906229436549) (lf 139648580960286) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681079912863791333380) (lf 918829986730311726) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315742795) (lf 882796796832153638) (lf 7315742795) (lf 7315742795)) (lf 3178801)) (node (node (lf 129754989961386) (lf 112163071557696) (lf 129754989961386) (lf 129754989961386)) (node (lf 1679561) (lf 105559559356480) (lf 1679561) (lf 1679561)) (node (lf 16175194345) (lf 138003206422598) (lf 16175194345) (lf 16175194345)) (lf 3211625))) (node (node (node (lf 1543577607) (lf 786499) (lf 1543577607) (lf 1543577607)) (node (lf 100617327796375) (lf 1080950779504345118) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510338135) (lf 138004279394312) (lf 6510338135) (lf 6510338135)) (node (lf 206716307161192) (lf 972867689532129302) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 118209782145159) (lf 1144013272338382900) (lf 118209782145159) (lf 118209782145159)) (node (lf 1135012671898681516) (lf 7527055302971760164908) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 7047274567) (lf 101165002088468) (lf 7047274567) (lf 7047274567)) (node (lf 139654890127552) (lf 972886384317087812) (lf 139654890127552) (lf 139654890127552))) (node (node (lf 100616656707719) (lf 95669054717996) (lf 100616656707719) (lf 100616656707719)) (node (lf 98531217821732469624815622) (lf 9372080992216517935150) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104127639725) (lf 12349300784) (lf 139104127639725) (lf 139104127639725)) (lf 3375425)) (node (node (lf 131404458746023) (lf 131955086458956) (lf 131404458746023) (lf 131404458746023)) (node (lf 12544308438262509879364) (lf 112156629123148) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9224480056519836713138) (lf 138004682965102) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3162487))) (node (node (node (lf 1006739467) (lf 810737553727979550) (lf 1006739467) (lf 1006739467)) (node (lf 136901614297257) (lf 8855211866882985787432) (lf 136901614297257) (lf 136901614297257)) (node (lf 193520556818524) (lf 91269867290636) (lf 193520556818524) (lf 193520556818524)) (node (lf 136905641238713) (lf 1044936279626416164) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1269899) (lf 117660831105108) (lf 1269899) (lf 1269899)) (node (lf 12819292335) (lf 7527172396562072010796) (lf 12819292335) (lf 12819292335)) (node (lf 15503777959) (lf 138001058545686) (lf 15503777959) (lf 15503777959)) (lf 3227913)) (node (node (lf 57727112241161) (lf 109962840309806) (lf 57727112241161) (lf 57727112241161)) (node (lf 14564270279) (lf 1080962874132250676) (lf 14564270279) (lf 14564270279)) (node (lf 69826572574827) (lf 135250333057072) (lf 69826572574827) (lf 69826572574827)) (lf 3293511)) (node (node (lf 62126769446953) (lf 17046683732) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311441649815) (lf 139646433230926) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641205941) (lf 1108015261108060268) (lf 136905641205941) (lf 136905641205941)) (lf 3506557))) (node (node (node (lf 12013707411) (lf 878297596391964716) (lf 12013707411) (lf 12013707411)) (node (lf 516123) (lf 7379508369780556333096) (lf 516123) (lf 516123)) (node (lf 1892547) (lf 138004682096652) (lf 1892547) (lf 1892547)) (node (lf 14020088513050675347548) (lf 108863999754288) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1400995) (lf 1135043456478969976) (lf 1400995) (lf 1400995)) (node (lf 1581245) (lf 7527082325669036064814) (lf 1581245) (lf 1581245)) (node (lf 132506789404841) (lf 891802896575283236) (lf 132506789404841) (lf 132506789404841)) (lf 3195173)) (node (node (lf 11745468587) (lf 12080382004) (lf 11745468587) (lf 11745468587)) (node (lf 59928551710789) (lf 9298023804341949300790) (lf 59928551710789) (lf 59928551710789)) (node (lf 1144046262788374702) (lf 138005219573878) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3391835)) (node (node (lf 64324987297813) (lf 6346436652957855711262) (lf 64324987297813) (lf 64324987297813)) (node (lf 761939) (lf 1144050653250650208) (lf 761939) (lf 761939)) (node (lf 69826975162423) (lf 127550328537096) (lf 69826975162423) (lf 69826975162423)) (lf 11275624488))))) (node (node (node (node (node (lf 90119) (lf 13087637548) (lf 90119) (lf 90119)) (node (lf 99517816152213) (lf 756691605259616286) (lf 99517816152213) (lf 99517816152213)) (node (lf 680011) (lf 10401972232) (lf 680011) (lf 680011)) (node (lf 113039213253971785714155574) (lf 129754720993288) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 1220629) (lf 918828892922937388) (lf 1220629) (lf 1220629)) (node (lf 1548467) (lf 7084369471799921393704) (lf 1548467) (lf 1548467)) (node (lf 1990851) (lf 85222217662478) (lf 1990851) (lf 1990851)) (node (lf 16980549821) (lf 134152767569968) (lf 16980549821) (lf 16980549821))) (node (node (lf 88255274378863047984037892) (lf 98966650126366) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 614467) (lf 819750794927980590) (lf 614467) (lf 614467)) (node (lf 128108474212521) (lf 1062939682415673380) (lf 128108474212521) (lf 128108474212521)) (lf 3227943)) (node (node (lf 8633859947400709554314) (lf 105565330604086) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980293) (lf 1116992771199713334) (lf 13758980293) (lf 13758980293)) (node (lf 62129856946225) (lf 1044942876092203076) (lf 62129856946225) (lf 62129856946225)) (lf 3408225))) (node (node (node (lf 4630585349) (lf 1335374) (lf 4630585349) (lf 4630585349)) (node (lf 65425170161703) (lf 7379517371482252951582) (lf 65425170161703) (lf 65425170161703)) (node (lf 9224371956932425629850) (lf 107756703145992) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 135805189939383) (lf 118758396182542) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 5838725143) (lf 900815587818102830) (lf 5838725143) (lf 5838725143)) (node (lf 4362575917) (lf 9371846801737359360040) (lf 4362575917) (lf 4362575917)) (node (lf 15638241445) (lf 138004547862542) (lf 15638241445) (lf 15638241445)) (node (lf 17114833089) (lf 118760544862278) (lf 17114833089) (lf 17114833089))) (node (node (lf 8412526040113556504708) (lf 105564391079976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 918844288368394372) (lf 9298077843139431333934) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9224444023324234301610) (lf 138003206160422) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391797)) (node (node (lf 26941189349391) (lf 131954281152576) (lf 26941189349391) (lf 26941189349391)) (node (lf 5839167571) (lf 9298276011418640646208) (lf 5839167571) (lf 5839167571)) (node (lf 1974509) (lf 1071965573368102982) (lf 1974509) (lf 1974509)) (lf 3359083))) (node (node (node (lf 4764852231) (lf 16107724912) (lf 4764852231) (lf 4764852231)) (node (lf 7010591510958326464662) (lf 9371909846634584522782) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8523604055) (lf 134150821412872) (lf 8523604055) (lf 8523604055)) (node (lf 136905775554745) (lf 1071957876451164182) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 963870386419851398) (lf 963877535526600768) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8523358271) (lf 810742496161595436) (lf 8523358271) (lf 8523358271)) (node (lf 7986798663) (lf 1130512368053829652) (lf 7986798663) (lf 7986798663)) (node (lf 3195139) (lf 1071984269159415912) (lf 3195139) (lf 3195139))) (node (node (lf 6715398561535624495238) (lf 11543363628) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1035937878814244998) (lf 864790089736650804) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 139104127590605) (lf 138001997414448) (lf 139104127590605) (lf 139104127590605)) (lf 3522881)) (node (node (lf 130854635823270) (lf 14362001486) (lf 130854635823270) (lf 130854635823270)) (node (lf 1761367) (lf 8855401037858544992332) (lf 1761367) (lf 1761367)) (node (lf 68727597867061) (lf 1130533264412213352) (lf 68727597867061) (lf 68727597867061)) (lf 3375481))) (node (node (node (lf 9887797121270128132100) (lf 774711505823563816) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 864792845495992488) (lf 6715398561528040243240) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 843843) (lf 16845832204) (lf 843843) (lf 843843)) (node (lf 136904835801273) (lf 1108004266595762212) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10551960982613777399822) (lf 117660831187030) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325151) (lf 9150503889449974857772) (lf 17114325151) (lf 17114325151)) (node (lf 66528037642313) (lf 1044920335768289302) (lf 66528037642313) (lf 66528037642313)) (lf 3244301)) (node (node (lf 101716168335525) (lf 11677728814) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906181) (lf 1080962874132299828) (lf 128107668906181) (lf 128107668906181)) (node (lf 69826438324303) (lf 138001998348358) (lf 69826438324303) (lf 69826438324303)) (lf 3359055)) (node (node (lf 1466419) (lf 139652339056726) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 138546787385428) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1117027414004498612) (lf 1130538762373087342) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 12080021539) (lf 1335429) (lf 1335429)) (node (lf 134702591025317) (lf 6715398556030482104350) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827037) (lf 85222083428360) (lf 1827037) (lf 1827037)) (node (lf 136905775538359) (lf 130856380121096) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 5704425477) (lf 963864889196724268) (lf 5704425477) (lf 5704425477)) (node (lf 1564851) (lf 8855256902879259574312) (lf 1564851) (lf 1564851)) (node (lf 7315726437) (lf 10402267150) (lf 7315726437) (lf 7315726437)) (node (lf 2089087) (lf 1044942872669356080) (lf 2089087) (lf 2089087))) (node (node (lf 95119098552453) (lf 10603839518) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663171) (lf 9150404811357684154414) (lf 1663171) (lf 1663171)) (node (lf 9150666052579048063176) (lf 1098968479434702884) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3391789)) (node (node (lf 59926672416781) (lf 117659958689846) (lf 59926672416781) (lf 59926672416781)) (node (lf 61028197556295) (lf 7896107289032050409536) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577312605488510992432) (lf 1071964473856475204) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 688195) (lf 4630814725) (lf 4630814725)) (node (lf 11437512784544503578646) (lf 900806792127774750) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8389402717) (lf 108862053597192) (lf 8389402717) (lf 8389402717)) (node (lf 9150697582724241866934) (lf 1108015258624950286) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 47832447049751) (lf 819754099167117364) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107757) (lf 963862685677174824) (lf 8389107757) (lf 8389107757)) (node (lf 16443547845) (lf 138005084798990) (lf 16443547845) (lf 16443547845)) (node (lf 16980582641) (lf 127557845844072) (lf 16980582641) (lf 16980582641))) (node (node (lf 88859811120685952419553314) (lf 11274977320) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1630279) (lf 1144009971320078382) (lf 1630279) (lf 1630279)) (node (lf 68727060930605) (lf 1130533259983028262) (lf 68727060930605) (lf 68727060930605)) (lf 3408183)) (node (node (lf 25841409253391) (lf 13422461000) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309182611) (lf 9298122893429356281928) (lf 16309182611) (lf 16309182611)) (node (lf 7986896979) (lf 1107994370387132486) (lf 7986896979) (lf 7986896979)) (lf 3285391))) (node (node (node (lf 11208417415) (lf 16912449603) (lf 11208417415) (lf 11208417415)) (node (lf 9076653869361651826838) (lf 9150666011339979096094) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8523603999) (lf 10401988620) (lf 8523603999) (lf 8523603999)) (node (lf 136905775456473) (lf 9076861016248450646038) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 18790662164) (lf 1144026468625399884) (lf 18790662164) (lf 18790662164)) (node (lf 4228243487) (lf 7379517379178834346028) (lf 4228243487) (lf 4228243487)) (node (lf 15638257863) (lf 1130531059751780372) (lf 15638257863) (lf 15638257863)) (node (lf 3326211) (lf 9076861061328427384936) (lf 3326211) (lf 3326211))) (node (node (lf 8486322024707295297670) (lf 131952938975276) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 9298023803242437673012) (lf 57729259987013) (lf 57729259987013)) (node (lf 9298240007368016167116) (lf 138004279394352) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3227973)) (node (node (lf 62125695688749) (lf 16912449614) (lf 62125695688749) (lf 62125695688749)) (node (lf 65426780905495) (lf 9372026965513663807564) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329169461) (lf 1130537662458789992) (lf 68727329169461) (lf 68727329169461)) (lf 3187075))) (node (node (node (lf 43433863667727) (lf 92365419511843) (lf 43433863667727) (lf 43433863667727)) (node (lf 516157) (lf 783718699776720936) (lf 516157) (lf 516157)) (node (lf 1892581) (lf 14496784396) (lf 1892581) (lf 1892581)) (node (lf 1040507) (lf 1044926379994775590) (lf 1040507) (lf 1040507))) (node (node (lf 1581215) (lf 131952334995552) (lf 1581215) (lf 1581215)) (node (lf 175926223028284) (lf 1135001672419491884) (lf 175926223028284) (lf 175926223028284)) (node (lf 108807751488355205487820872) (lf 1130534358420930582) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3359007)) (node (node (lf 101166412513444) (lf 139649654702126) (lf 101166412513444) (lf 101166412513444)) (node (lf 5302231115) (lf 1144013269855109172) (lf 5302231115) (lf 5302231115)) (node (lf 132507192058031) (lf 138004280049768) (lf 132507192058031) (lf 132507192058031)) (lf 3391829)) (node (node (lf 16308936883) (lf 17046683744) (lf 16308936883) (lf 16308936883)) (node (lf 9076798001593970114710) (lf 1117010363385905238) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69827109511283) (lf 91262686642184) (lf 69827109511283) (lf 69827109511283)) (lf 13086867491)))) (node (node (node (node (lf 1597575) (lf 12214362166) (lf 1597575) (lf 1597575)) (node (lf 6936804533563976614036) (lf 783713203023888414) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827027) (lf 90170355646472) (lf 1827027) (lf 1827027)) (node (lf 136905775440087) (lf 118757188075532) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 12080816274) (lf 1116987273641484332) (lf 12080816274) (lf 12080816274)) (node (lf 1466539) (lf 864783493874843688) (lf 1466539) (lf 1466539)) (node (lf 7315693637) (lf 107762541953038) (lf 7315693637) (lf 7315693637)) (node (lf 14093884496544902398014) (lf 130856380121136) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 99517413499013) (lf 131951999451166) (lf 99517413499013) (lf 99517413499013)) (node (lf 55531042086981) (lf 900815588220796974) (lf 55531042086981) (lf 55531042086981)) (node (lf 9150666052579047833768) (lf 137999849750566) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3457327)) (node (node (lf 103365704237220) (lf 138550679928886) (lf 103365704237220) (lf 103365704237220)) (node (lf 12322920488879339946054) (lf 7896125303430559924288) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 132507192107241) (lf 1107993270875504708) (lf 132507192107241) (lf 132507192107241)) (lf 3309923))) (node (node (node (lf 107763146588293) (lf 14362894422) (lf 107763146588293) (lf 107763146588293)) (node (lf 101717107859607) (lf 9298077834343338311710) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353229) (lf 14496522248) (lf 16980353229) (lf 16980353229)) (node (lf 66528440393833) (lf 1098959680723877908) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 100615985488007) (lf 98966986031156) (lf 100615985488007) (lf 100615985488007)) (node (lf 12685058221) (lf 9372026945722454507560) (lf 12685058221) (lf 12685058221)) (node (lf 1892455) (lf 1130494775867523092) (lf 1892455) (lf 1892455)) (node (lf 139654890193136) (lf 1062977067757174888) (lf 139654890193136) (lf 139654890193136))) (node (node (lf 100617059377319) (lf 136350717116456) (lf 100617059377319) (lf 100617059377319)) (node (lf 47834057990151) (lf 9371909855430677545006) (lf 47834057990151) (lf 47834057990151)) (node (lf 110016382146554406048989228) (lf 1130537658029604902) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3391803)) (node (node (lf 91277957943850287122169894) (lf 13690896460) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 64327672045637) (lf 9372062992111659581512) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880275) (lf 129756868862060) (lf 16577880275) (lf 16577880275)) (lf 3482023))) (node (node (node (lf 4899282953) (lf 17047249022) (lf 4899282953) (lf 4899282953)) (node (lf 136901614297269) (lf 7379472340983537303592) (lf 136901614297269) (lf 136901614297269)) (node (lf 193520556818524) (lf 85222217662476) (lf 193520556818524) (lf 193520556818524)) (node (lf 16712114393) (lf 101166076002340) (lf 16712114393) (lf 16712114393))) (node (node (lf 253979) (lf 131954482479182) (lf 253979) (lf 253979)) (node (lf 12953575599) (lf 8855256905078282829868) (lf 12953575599) (lf 12953575599)) (node (lf 16040911015) (lf 747682760361295894) (lf 16040911015) (lf 16040911015)) (lf 3383707)) (node (node (lf 57727112241189) (lf 98967723868206) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490512069) (lf 98961684283444) (lf 13490512069) (lf 13490512069)) (node (lf 9298226494919463764140) (lf 138004682096688) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3211591)) (node (node (lf 35737416605737) (lf 16107044948) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311441748167) (lf 1135024762163740750) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641320629) (lf 1130534364192292972) (lf 136905641320629) (lf 136905641320629)) (lf 3416479))) (node (node (node (lf 3422724115) (lf 1134999476013858856) (lf 3422724115) (lf 3422724115)) (node (lf 1007677) (lf 9371729708147047514152) (lf 1007677) (lf 1007677)) (node (lf 1876131) (lf 129752774836236) (lf 1876131) (lf 1876131)) (node (lf 2056435) (lf 1071975469710950438) (lf 2056435) (lf 2056435))) (node (node (lf 417827) (lf 1117024662070427760) (lf 417827) (lf 417827)) (node (lf 12953575609) (lf 1135001672419639340) (lf 12953575609) (lf 12953575609)) (node (lf 108807751488355205487591464) (lf 101166076878884) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3490079)) (node (node (lf 127555698237604) (lf 12080234548) (lf 127555698237604) (lf 127555698237604)) (node (lf 13758980235) (lf 864791189248278582) (lf 13758980235) (lf 13758980235)) (node (lf 1144046262788374758) (lf 138004682702958) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3490135)) (node (node (lf 8929043885775664726162) (lf 138555109113976) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 136354006221000) (lf 1135039055815114848) (lf 136354006221000) (lf 136354006221000)) (node (lf 66528440148023) (lf 107756703318024) (lf 66528440148023) (lf 66528440148023)) (lf 10940039198)))) (node (node (node (node (lf 1089541) (lf 12885450816) (lf 1089541) (lf 1089541)) (node (lf 9002857884217955877012) (lf 810734799580200990) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056403) (lf 10402267144) (lf 2056403) (lf 2056403)) (node (lf 140204310421687) (lf 127557845188620) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 2080563219) (lf 819750800632234030) (lf 2080563219) (lf 2080563219)) (node (lf 2056363) (lf 7896107275837910876200) (lf 2056363) (lf 2056363)) (node (lf 6778560549) (lf 14496784398) (lf 6778560549) (lf 6778560549)) (node (lf 17114718431) (lf 891820490707484740) (lf 17114718431) (lf 17114718431))) (node (node (lf 6641602578041397330052) (lf 94569274638376) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115941660810297348) (lf 918829987132964910) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 109412288176133265261412394) (lf 1130511269750145062) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3211569)) (node (node (lf 1062952877763674276) (lf 12885540928) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1974477) (lf 1116998268757901376) (lf 1974477) (lf 1974477)) (node (lf 16175194345) (lf 1044943975603830854) (lf 16175194345) (lf 16175194345)) (lf 3228009))) (node (node (node (lf 2617319431) (lf 1597536) (lf 2617319431) (lf 2617319431)) (node (lf 135801968418983) (lf 1116979577060179998) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510338127) (lf 129752774836232) (lf 6510338127) (lf 6510338127)) (node (lf 206716307144808) (lf 101165136478230) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 819742003734659206) (lf 878307492667850806) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564735) (lf 783720898799976492) (lf 1564735) (lf 1564735)) (node (lf 7047274535) (lf 101165002874900) (lf 7047274535) (lf 7047274535)) (node (lf 139654621692096) (lf 1044953873959944260) (lf 139654621692096) (lf 139654621692096))) (node (node (lf 127005875314855) (lf 98967589650476) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217821735768159698950) (lf 7084369478396991160372) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307900154029) (lf 16845832240) (lf 130307900154029) (lf 130307900154029)) (lf 3408193)) (node (node (lf 104465350082726) (lf 136353133035596) (lf 104465350082726) (lf 104465350082726)) (node (lf 12544200348022960848916) (lf 1117004865827618892) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2007157) (lf 138005085618292) (lf 2007157) (lf 2007157)) (lf 3211639))) (node (node (node (lf 5033287691) (lf 878307491057238046) (lf 5033287691) (lf 5033287691)) (node (lf 106115288703145) (lf 9150359772062875484200) (lf 106115288703145) (lf 106115288703145)) (node (lf 23623114846) (lf 137999849668620) (lf 23623114846) (lf 23623114846)) (node (lf 136905641107641) (lf 1062950678135930916) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1302559) (lf 131954482479188) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 918828887218683948) (lf 12819292319) (lf 12819292319)) (node (lf 9076870068535266164902) (lf 882790749182656534) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293449)) (node (node (lf 26940786647049) (lf 112161863598126) (lf 26940786647049) (lf 26940786647049)) (node (lf 15638012103) (lf 1116991671688085556) (lf 15638012103) (lf 15638012103)) (node (lf 62129856929871) (lf 138005219033136) (lf 62129856929871) (lf 62129856929871)) (lf 3342663)) (node (node (lf 11215908654132681343016) (lf 14362083414) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 135804250415255) (lf 1135039055815114830) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664461493) (lf 1130538762238869612) (lf 139104664461493) (lf 139104664461493)) (lf 3539325))) (node (node (node (lf 14161191059) (lf 810742501865848876) (lf 14161191059) (lf 14161191059)) (node (lf 1007679) (lf 810740298346299432) (lf 1007679) (lf 1007679)) (node (lf 1892515) (lf 134150821412876) (lf 1892515) (lf 1892515)) (node (lf 14020088513050675347516) (lf 14497022000) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1466531) (lf 1144052856904466556) (lf 1466531) (lf 1466531)) (node (lf 1581241) (lf 810743596881182766) (lf 1581241) (lf 1581241)) (node (lf 136904835915977) (lf 1130512369127571492) (lf 136904835915977) (lf 136904835915977)) (lf 3227941)) (node (node (lf 11611234443) (lf 131953475846196) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 900819987475267638) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144046262788341934) (lf 891820488761327684) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3440987)) (node (node (lf 11363464594523139899412) (lf 6715371534432717832222) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 761931) (lf 10402881548) (lf 761931) (lf 761931)) (node (lf 69826975031351) (lf 107764488110088) (lf 69826975031351) (lf 69826975031351)) (lf 13087604776))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 11678277678) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 134702322573477) (lf 8855193846986918133790) (lf 134702322573477) (lf 134702322573477)) (node (lf 1007699) (lf 16844423176) (lf 1007699) (lf 1007699)) (node (lf 113039213249465437307715638) (lf 118760409694216) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 3556941843) (lf 918841537910636588) (lf 3556941843) (lf 3556941843)) (node (lf 1548459) (lf 7379517376979811090472) (lf 1548459) (lf 1548459)) (node (lf 1990819) (lf 90170355646478) (lf 1990819) (lf 1990819)) (node (lf 16980484317) (lf 135252279214128) (lf 16980484317) (lf 16980484317))) (node (node (lf 88255274414891845003001860) (lf 100066161770526) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 680003) (lf 7896026214343152943150) (lf 680003) (lf 680003)) (node (lf 136905372803241) (lf 1130533259848810532) (lf 136905372803241) (lf 136905372803241)) (lf 3309863)) (node (node (lf 1417261) (lf 112162400469046) (lf 1417261) (lf 1417261)) (node (lf 14832738501) (lf 1135007169977630774) (lf 14832738501) (lf 14832738501)) (node (lf 62129856913457) (lf 1130531062973005892) (lf 62129856913457) (lf 62129856913457)) (lf 3440993))) (node (node (node (lf 2483134469) (lf 639043) (lf 2483134469) (lf 2483134469)) (node (lf 65424633159703) (lf 7527091324072197799966) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810525) (lf 107762541953032) (lf 1810525) (lf 1810525)) (node (lf 9372063017957968363734) (lf 12348424206) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 5838921751) (lf 900827139535339566) (lf 5838921751) (lf 5838921751)) (node (lf 8389140541) (lf 1080956277062484008) (lf 8389140541) (lf 8389140541)) (node (lf 16443613413) (lf 130852286480398) (lf 16443613413) (lf 16443613413)) (node (lf 17114800369) (lf 1044943977549987910) (lf 17114800369) (lf 17114800369))) (node (node (lf 1368103) (lf 109962437656616) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 9371864819434403758126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941613) (lf 1044926383417786406) (lf 1941613) (lf 1941613)) (lf 3424565)) (node (node (lf 26941189316623) (lf 136352327729216) (lf 26941189316623) (lf 26941189316623)) (node (lf 102158438002440724053245970) (lf 9372081002112122585152) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1974505) (lf 1130534361642156102) (lf 1974505) (lf 1974505)) (lf 3391851))) (node (node (node (lf 2617434119) (lf 16644333688) (lf 2617434119) (lf 2617434119)) (node (lf 9076653869361651925158) (lf 1080950779504492574) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376054815) (lf 138005084798984) (lf 6376054815) (lf 6376054815)) (node (lf 16712130793) (lf 1098979474215436310) (lf 16712130793) (lf 16712130793))) (node (node (lf 7896026205551422750854) (lf 1135012670153392192) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309039) (lf 7896017206044386557996) (lf 4228309039) (lf 4228309039)) (node (lf 6912794663) (lf 118757658886164) (lf 6912794663) (lf 6912794663)) (node (lf 3219847) (lf 1099005866923688040) (lf 3219847) (lf 3219847))) (node (node (lf 8486322024707362447522) (lf 11543412780) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8486466154191170060422) (lf 864790090139303988) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104127590573) (lf 14496784432) (lf 139104127590573) (lf 139104127590573)) (lf 3547567)) (node (node (lf 1071961176664260774) (lf 786510) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426781003847) (lf 1080976068271931468) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528306044981) (lf 1071984265065775208) (lf 66528306044981) (lf 66528306044981)) (lf 3424633))) (node (node (node (lf 43432789794827) (lf 783718697226534947) (lf 43432789794827) (lf 43432789794827)) (node (lf 1116998273120780468) (lf 7084333443002902364200) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 843811) (lf 107762541953036) (lf 843811) (lf 843811)) (node (lf 9187586568371679461560) (lf 9076861023945032040484) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 86441664369572064459407374) (lf 1080981571400237142) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1581121) (lf 9298077842039919706156) (lf 1581121) (lf 1581121)) (node (lf 66528037642281) (lf 1130531059885998102) (lf 66528037642281) (lf 66528037642281)) (lf 3162383)) (node (node (lf 128104447402149) (lf 131953073193006) (lf 128104447402149) (lf 128104447402149)) (node (lf 15638143177) (lf 1080962874132398132) (lf 15638143177) (lf 15638143177)) (node (lf 69826438094895) (lf 14497022107) (lf 69826438094895) (lf 69826438094895)) (lf 3457359)) (node (node (lf 3691421747) (lf 16107044960) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571222) (lf 1144046255204073556) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135041812513980596) (lf 14495629320) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 3473791)))) (node (node (node (node (lf 1597573) (lf 12080930868) (lf 1597573) (lf 1597573)) (node (lf 134702591025301) (lf 7527055295275178770462) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810643) (lf 137998641561608) (lf 1810643) (lf 1810643)) (node (lf 140204444672231) (lf 134154915053576) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 5704687637) (lf 1080958479508570156) (lf 5704687637) (lf 5704687637)) (node (lf 1564843) (lf 9297978760649094119464) (lf 1564843) (lf 1564843)) (node (lf 7852597349) (lf 16844718094) (lf 7852597349) (lf 7852597349)) (node (lf 69826975227999) (lf 118760543928368) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 125905692598437) (lf 10603888670) (lf 125905692598437) (lf 125905692598437)) (node (lf 1728707) (lf 9371765740242601426990) (lf 1728707) (lf 1728707)) (node (lf 9150666052579048063144) (lf 1130537657895387172) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3457325)) (node (node (lf 59926403915789) (lf 12214599734) (lf 59926403915789) (lf 59926403915789)) (node (lf 43435743043599) (lf 8855337980866691924032) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657386792662171696) (lf 1130534361507938372) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3539297))) (node (node (node (lf 11074183301) (lf 1597524) (lf 11074183301) (lf 11074183301)) (node (lf 11437512780695877238806) (lf 8855337962174994251806) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241820749) (lf 138001997414408) (lf 6241820749) (lf 6241820749)) (node (lf 9372063017957162926262) (lf 738671705970737172) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 100615985488019) (lf 864790088797028387) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559221) (lf 1080956277062631464) (lf 12953559221) (lf 12953559221)) (node (lf 16443547813) (lf 135250333057038) (lf 16443547813) (lf 16443547813)) (node (lf 16980582593) (lf 130856380727406) (lf 16980582593) (lf 16980582593))) (node (node (lf 88859811084653856798556166) (lf 117659019165736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47834058006599) (lf 1080959575597416494) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129722466349) (lf 1071947981182058534) (lf 62129722466349) (lf 62129722466349)) (lf 3424567)) (node (node (lf 61026049810447) (lf 117661166649416) (lf 61026049810447) (lf 61026049810447)) (node (lf 1089988771729391762) (lf 9371909869724328706120) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577896691) (lf 1130538759688732742) (lf 16577896691) (lf 16577896691)) (lf 3375473))) (node (node (node (lf 13355901063) (lf 16913031292) (lf 13355901063) (lf 13355901063)) (node (lf 9076653868811560468630) (lf 9372026940224896368670) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114587351) (lf 16844439564) (lf 17114587351) (lf 17114587351)) (node (lf 136905775456441) (lf 747687701318516772) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 18790662152) (lf 13086916686) (lf 18790662152) (lf 18790662152)) (node (lf 8523341871) (lf 7527091331768779194412) (lf 8523341871) (lf 8523341871)) (node (lf 15638257831) (lf 1062934734143586324) (lf 15638257831) (lf 15638257831)) (node (lf 3449251) (lf 9076870070726705397868) (lf 3449251) (lf 3449251))) (node (node (lf 1384489) (lf 136350985551916) (lf 1384489) (lf 1384489)) (node (lf 40136939708425) (lf 9371846808334429126708) (lf 40136939708425) (lf 40136939708425)) (node (lf 9298240007368016167084) (lf 129752774836272) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3293509)) (node (node (lf 35737416622121) (lf 17046683726) (lf 35737416622121) (lf 35737416622121)) (node (lf 12617996332616565440534) (lf 138546787287118) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 112434676557187077582389332) (lf 1108013062084804712) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3219847))) (node (node (node (lf 9961448981879698046982) (lf 92369916264488) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 499763) (lf 783718700582027304) (lf 499763) (lf 499763)) (node (lf 1925349) (lf 16846094348) (lf 1925349) (lf 1925349)) (node (lf 1007723) (lf 118759605190694) (lf 1007723) (lf 1007723))) (node (node (lf 1573022) (lf 131954482479200) (lf 1573022) (lf 1573022)) (node (lf 1441187619047702576) (lf 963864884700430380) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 108807751488355205487820840) (lf 747687708499165220) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3408159)) (node (node (lf 1044936279962468516) (lf 100067638165556) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7181279307) (lf 9372080995515052818484) (lf 7181279307) (lf 7181279307)) (node (lf 140203907735727) (lf 129754721378412) (lf 140203907735727) (lf 140203907735727)) (lf 3424597)) (node (node (lf 12282388627) (lf 136355548954736) (lf 12282388627) (lf 12282388627)) (node (lf 136903762043081) (lf 1144031961552781398) (lf 136903762043081) (lf 136903762043081)) (node (lf 69827109511255) (lf 101166210138120) (lf 69827109511255) (lf 69827109511255)) (lf 117660831105059)))) (node (node (node (node (lf 1335443) (lf 13087719478) (lf 1335443) (lf 1335443)) (node (lf 9002857885867424759972) (lf 9150368773764572102686) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056415) (lf 137999715434504) (lf 2056415) (lf 2056415)) (node (lf 136905775440055) (lf 118757322309644) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 98966046916740) (lf 1135014320024813612) (lf 98966046916740) (lf 98966046916740)) (node (lf 1466523) (lf 9150449844055423057960) (lf 1466523) (lf 1466523)) (node (lf 7315693605) (lf 138001863180302) (lf 7315693605) (lf 7315693605)) (node (lf 14093884496544365527102) (lf 134154915053616) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 125906229502117) (lf 136350046027806) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412128261) (lf 8855337970971087274030) (lf 46734412128261) (lf 46734412128261)) (node (lf 9150666052578913616040) (lf 101166211096614) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3506479)) (node (node (lf 1062952877763674276) (lf 139650191573046) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12322848423038629232654) (lf 918839883542921280) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16175194349) (lf 1130538759554515012) (lf 16175194349) (lf 16175194349)) (lf 3342691))) (node (node (node (lf 1105927) (lf 786467) (lf 1105927) (lf 1105927)) (node (lf 135802102669479) (lf 9371864810638310735902) (lf 135802102669479) (lf 135802102669479)) (node (lf 16913244364) (lf 16846094344) (lf 16913244364) (lf 16913244364)) (node (lf 1693419988264583272) (lf 1071957876316946452) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 118208171532423) (lf 1116991674574110772) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980091061) (lf 6641611587432091074604) (lf 16980091061) (lf 16980091061)) (node (lf 7449944167) (lf 85222083657748) (lf 7449944167) (lf 7449944167)) (node (lf 1144052860462170304) (lf 1099008063799459948) (lf 1144052860462170304) (lf 1144052860462170304))) (node (node (lf 96218610196615) (lf 138549740404776) (lf 96218610196615) (lf 96218610196615)) (node (lf 98530627489893313900199942) (lf 1080959575597514798) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507057873069) (lf 1107976778201088038) (lf 132507057873069) (lf 132507057873069)) (lf 3506491)) (node (node (lf 91277957943850287122169870) (lf 117661435084876) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132995510293) (lf 9372081006510169096264) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880243) (lf 138004548747372) (lf 16577880243) (lf 16577880243)) (lf 3195253))) (node (node (node (lf 9740205152082650513412) (lf 774708756708950046) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 106115288719529) (lf 7527046293573482151976) (lf 106115288719529) (lf 106115288719529)) (node (lf 193520556818524) (lf 90170355646476) (lf 193520556818524) (lf 193520556818524)) (node (lf 16712114361) (lf 118758262046756) (lf 16712114361) (lf 16712114361))) (node (node (lf 1302683) (lf 138551552344142) (lf 1302683) (lf 1302683)) (node (lf 12953575583) (lf 9297978762848117375020) (lf 12953575583) (lf 12953575583)) (node (lf 16577781959) (lf 1130494776001740822) (lf 16577781959) (lf 16577781959)) (lf 3178761)) (node (node (lf 26940786663433) (lf 100067235512366) (lf 26940786663433) (lf 26940786663433)) (node (lf 119310502125765) (lf 963869282075787316) (lf 119310502125765) (lf 119310502125765)) (node (lf 9298240007367613317292) (lf 134150821412912) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3227975)) (node (node (lf 62125695672361) (lf 16643981396) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110881991) (lf 1144031961552699470) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664576181) (lf 1099008061853302892) (lf 139104664576181) (lf 139104664576181)) (lf 3441021))) (node (node (node (lf 5570207763) (lf 1144006675268616232) (lf 5570207763) (lf 5570207763)) (node (lf 516147) (lf 6715425583125804515368) (lf 516147) (lf 516147)) (node (lf 1925351) (lf 138004547862540) (lf 1925351) (lf 1925351)) (node (lf 2056427) (lf 9076861025044543668262) (lf 2056427) (lf 2056427))) (node (node (lf 1351843) (lf 1135039060579942512) (lf 1351843) (lf 1351843)) (node (lf 1581247) (lf 1144008871808598060) (lf 1581247) (lf 1581247)) (node (lf 108807751488355205353373736) (lf 138001058660388) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3522847)) (node (node (lf 1400875) (lf 12080283700) (lf 1400875) (lf 1400875)) (node (lf 1053954476615417994) (lf 8855301946572114755638) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9372026984762366017710) (lf 138005085356148) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3539287)) (node (node (lf 1482805) (lf 139654620758136) (lf 1482805) (lf 1482805)) (node (lf 16644776136) (lf 1144046255204073568) (lf 16644776136) (lf 16644776136)) (node (lf 69826975260759) (lf 108856349163528) (lf 69826975260759) (lf 69826975260759)) (lf 10603749406)))) (node (node (node (node (lf 872488965) (lf 13087801408) (lf 872488965) (lf 872488965)) (node (lf 9002857885867424645268) (lf 810734800788160542) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728667) (lf 16844718088) (lf 1728667) (lf 1728667)) (node (lf 140204310323415) (lf 134154915053580) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 3691175955) (lf 864786796906020910) (lf 3691175955) (lf 3691175955)) (node (lf 2056347) (lf 900812290893873192) (lf 2056347) (lf 2056347)) (node (lf 15906709733) (lf 127553751547918) (lf 15906709733) (lf 15906709733)) (node (lf 9408965512754617893054) (lf 118760410644548) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8412526040113757855906) (lf 95668786282536) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115943859833552900) (lf 918829987938271278) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040960235) (lf 891803996086911014) (lf 16040960235) (lf 16040960235)) (lf 3244337)) (node (node (lf 129754989961380) (lf 12885590080) (lf 129754989961380) (lf 129754989961380)) (node (lf 1974473) (lf 1135012667535818816) (lf 1974473) (lf 1974473)) (node (lf 1974511) (lf 1130531063107223622) (lf 1974511) (lf 1974511)) (lf 3260777))) (node (node (node (lf 4764803079) (lf 16107044899) (lf 4764803079) (lf 4764803079)) (node (lf 105015642742935) (lf 1144001175227056158) (lf 105015642742935) (lf 105015642742935)) (node (lf 8523620447) (lf 138004547862536) (lf 8523620447) (lf 8523620447)) (node (lf 16712130805) (lf 118757322522646) (lf 16712130805) (lf 16712130805))) (node (node (lf 963857191810515078) (lf 918841539252813888) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362592311) (lf 783720899605282860) (lf 4362592311) (lf 4362592311)) (node (lf 7986864231) (lf 138001058529300) (lf 7986864231) (lf 7986864231)) (node (lf 138555110064320) (lf 9076861041537218084932) (lf 138555110064320) (lf 138555110064320))) (node (node (lf 127004935774343) (lf 100067101294636) (lf 127004935774343) (lf 127004935774343)) (node (lf 127008023060679) (lf 819754093462863924) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507057823917) (lf 107762541953072) (lf 132507057823917) (lf 132507057823917)) (lf 3440961)) (node (node (lf 1071961176664260774) (lf 138552156323916) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12544308438262509879316) (lf 1135019264605536332) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 66528306159701) (lf 135254427000950) (lf 66528306159701) (lf 66528306159701)) (lf 3252619))) (node (node (node (lf 111062084173963) (lf 900806791724818462) (lf 111062084173963) (lf 111062084173963)) (node (lf 136902151184565) (lf 9297933724652820332584) (lf 136902151184565) (lf 136902151184565)) (node (lf 23623114844) (lf 10402267148) (lf 23623114844) (lf 23623114844)) (node (lf 16712016089) (lf 1098979475154960420) (lf 16712016089) (lf 16712016089))) (node (node (lf 10551816850382935736334) (lf 136350381572180) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17114325175) (lf 918828887621337132) (lf 17114325175) (lf 17114325175)) (node (lf 1908841) (lf 1130511268676403222) (lf 1908841) (lf 1908841)) (lf 3326217)) (node (node (lf 57727649128485) (lf 11677581358) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107668906183) (lf 1135006070466002996) (lf 128107668906183) (lf 128107668906183)) (node (lf 69826572574799) (lf 107764488822852) (lf 69826572574799) (lf 69826572574799)) (lf 3293515)) (node (node (lf 91882494649641645491191848) (lf 131955757547606) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 135804116164759) (lf 1144046255204073550) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135043461982863588) (lf 1099009161364930670) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3359103))) (node (node (node (lf 12013723795) (lf 819749701120606252) (lf 12013723795) (lf 12013723795)) (node (lf 417835) (lf 8855247895680004816936) (lf 417835) (lf 417835)) (node (lf 1990891) (lf 138005084798988) (lf 1990891) (lf 1990891)) (node (lf 14020088513050675216444) (lf 127555697705008) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1351717) (lf 92369580261406) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 7084369475098456277038) (lf 1597507) (lf 1597507)) (node (lf 136904835915945) (lf 118758262923300) (lf 136904835915945) (lf 136904835915945)) (lf 3309861)) (node (node (lf 15772000427) (lf 136351522422836) (lf 15772000427) (lf 15772000427)) (node (lf 12249124504285601153092) (lf 9371846809433940754486) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1144045712696983726) (lf 1130512371275055172) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3473755)) (node (node (lf 11363716799950764785700) (lf 7379454321087469649950) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 761883) (lf 16845832219) (lf 761883) (lf 761883)) (node (lf 113039213253971786519593046) (lf 108863999754248) (lf 113039213253971786519593046) (lf 113039213253971786519593046)) (lf 11543085091))))) (node (node (node (node (node (lf 1106053) (lf 11677491246) (lf 1106053) (lf 1106053)) (node (lf 103916265447573) (lf 9371702681051725103134) (lf 103916265447573) (lf 103916265447573)) (node (lf 679963) (lf 10401988616) (lf 679963) (lf 679963)) (node (lf 140204444672243) (lf 118760543928328) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 5704425491) (lf 94568939372588) (lf 5704425491) (lf 5704425491)) (node (lf 1548443) (lf 819747496795750440) (lf 1548443) (lf 1548443)) (node (lf 8929278100447367282850) (lf 91269867290638) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 16980353213) (lf 891820483057057840) (lf 16980353213) (lf 16980353213))) (node (node (lf 88255274414894044026257412) (lf 105563719991326) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 819750796135940142) (lf 1614019) (lf 1614019)) (node (lf 132506789159081) (lf 1071946881670430756) (lf 132506789159081) (lf 132506789159081)) (lf 3326247)) (node (node (lf 26941055082509) (lf 12214452278) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906480325) (lf 1144014369366638646) (lf 15906480325) (lf 15906480325)) (node (lf 62129722695729) (lf 1062957274601717828) (lf 62129722695729) (lf 62129722695729)) (lf 3473761))) (node (node (node (lf 4630618117) (lf 1597518) (lf 4630618117) (lf 4630618117)) (node (lf 11437260579116744491030) (lf 819741998834958366) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510321749) (lf 138001863180296) (lf 6510321749) (lf 6510321749)) (node (lf 9372063017957968363702) (lf 130854232637454) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 30238650327059) (lf 1080971124630487086) (lf 30238650327059) (lf 30238650327059)) (node (lf 4094074925) (lf 1116985074618368040) (lf 4094074925) (lf 4094074925)) (node (lf 15906676933) (lf 138004682096654) (lf 15906676933) (lf 15906676933)) (node (lf 17114800321) (lf 1098987173078532166) (lf 17114800321) (lf 17114800321))) (node (node (lf 30239724216359) (lf 112161460944936) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026930679425286276) (lf 963865983540903982) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68726792478797) (lf 1130531060959739942) (lf 68726792478797) (lf 68726792478797)) (lf 3522869)) (node (node (lf 61026184060967) (lf 138551351017536) (lf 61026184060967) (lf 61026184060967)) (node (lf 16309215443) (lf 1144024264971288648) (lf 16309215443) (lf 16309215443)) (node (lf 1990771) (lf 1098987171132375110) (lf 1990771) (lf 1990771)) (lf 3309933))) (node (node (node (lf 4764917767) (lf 16644595832) (lf 4764917767) (lf 4764917767)) (node (lf 9076653869361651925142) (lf 1116979577060327454) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523604047) (lf 135250333057032) (lf 8523604047) (lf 8523604047)) (node (lf 16712130777) (lf 972886381230080022) (lf 16712130777) (lf 16712130777))) (node (node (lf 1543675913) (lf 112163272949836) (lf 1543675913) (lf 1543675913)) (node (lf 4228309023) (lf 810742497369554988) (lf 4228309023) (lf 4228309023)) (node (lf 16040927463) (lf 138003206012948) (lf 16040927463) (lf 16040927463)) (node (lf 3293443) (lf 1099008065946943596) (lf 3293443) (lf 3293443))) (node (node (lf 8486285992611741450374) (lf 117659287601196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035945575395639430) (lf 8855301945472603127860) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 130307497500845) (lf 16846094384) (lf 130307497500845) (lf 130307497500845)) (lf 3178821)) (node (node (lf 26941189365801) (lf 16107044942) (lf 26941189365801) (lf 26941189365801)) (node (lf 47834326425623) (lf 1135019264605683788) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528305913909) (lf 1130534363923857512) (lf 66528305913909) (lf 66528305913909)) (lf 3449251))) (node (node (node (lf 43433863536651) (lf 819747494782369827) (lf 43433863536651) (lf 43433863536651)) (node (lf 1116998273120780456) (lf 7379481348182792060968) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 942115) (lf 108862053597196) (lf 942115) (lf 942115)) (node (lf 2056315) (lf 101166210220070) (lf 2056315) (lf 2056315))) (node (node (lf 12819095703) (lf 1135024766928781398) (lf 12819095703) (lf 12819095703)) (node (lf 1441187619047702576) (lf 9371864818334892130348) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 62129453998121) (lf 1062934734277804054) (lf 62129453998121) (lf 62129453998121)) (lf 3244303)) (node (node (lf 128105521160359) (lf 136351119769646) (lf 128105521160359) (lf 128105521160359)) (node (lf 1044953874296258756) (lf 1116991671688233012) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 110620845065368920025317422) (lf 16846094520) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3539279)) (node (node (lf 12282405043) (lf 16643981408) (lf 12282405043) (lf 12282405043)) (node (lf 9076770979996205891734) (lf 1144052852273938516) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1135043461982748852) (lf 90163174998024) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 3506559)))) (node (node (node (node (lf 1204359) (lf 13087703092) (lf 1204359) (lf 1204359)) (node (lf 103915996881045) (lf 783713201815928862) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056413) (lf 85222217662472) (lf 2056413) (lf 2056413)) (node (lf 140204444672215) (lf 135254426697736) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 98966046916740) (lf 1080971124496269356) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564827) (lf 9371765736944066543656) (lf 1564827) (lf 1564827)) (node (lf 7047258181) (lf 12349300750) (lf 7047258181) (lf 7047258181)) (node (lf 14093884496544902529118) (lf 1044943972181000240) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 99517145063557) (lf 117658348077086) (lf 99517145063557) (lf 99517145063557)) (node (lf 1613893) (lf 7379562416274619760686) (lf 1613893) (lf 1613893)) (node (lf 8855486620552901755048) (lf 1107975678689460260) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359023)) (node (node (lf 90671650296583557193433100) (lf 131953610063926) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 52232104501263) (lf 9371846814931498893376) (lf 52232104501263) (lf 52232104501263)) (node (lf 1657386792662138928) (lf 1098986071620747332) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 3162467))) (node (node (node (lf 13221666949) (lf 14362632278) (lf 13221666949) (lf 13221666949)) (node (lf 11437512784544503480342) (lf 9371846796239801221150) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8389369941) (lf 14495735816) (lf 8389369941) (lf 8389369941)) (node (lf 9372058511608756486326) (lf 101165002260500) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118208171532435) (lf 864790095440904244) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953559213) (lf 1116985074618466344) (lf 12953559213) (lf 12953559213)) (node (lf 15369543845) (lf 738675560972320788) (lf 15369543845) (lf 15369543845)) (node (lf 16980517057) (lf 134154915610740) (lf 16980517057) (lf 16980517057))) (node (node (lf 88859811120682653817520134) (lf 11275075624) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630151028807) (lf 1135002771931168814) (lf 56630151028807) (lf 56630151028807)) (node (lf 59930162339885) (lf 1130534359494672422) (lf 59930162339885) (lf 59930162339885)) (lf 3506487)) (node (node (lf 34637770711055) (lf 13422559304) (lf 34637770711055) (lf 34637770711055)) (node (lf 64327135158341) (lf 1080973869248675912) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662547) (lf 127557845606504) (lf 16443662547) (lf 16443662547)) (lf 3408241))) (node (node (node (lf 13356032135) (lf 17046986878) (lf 13356032135) (lf 13356032135)) (node (lf 106115288719541) (lf 6420241649148895789096) (lf 106115288719541) (lf 106115288719541)) (node (lf 14967038111) (lf 85222083428364) (lf 14967038111) (lf 14967038111)) (node (lf 136905775325369) (lf 828753601907441700) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 18790645768) (lf 117660831105102) (lf 18790645768) (lf 18790645768)) (node (lf 8523341855) (lf 819749695416352812) (lf 8523341855) (lf 8523341855)) (node (lf 16577847527) (lf 1071941933398343700) (lf 16577847527) (lf 16577847527)) (node (lf 3482023) (lf 9076897092324469669996) (lf 3482023) (lf 3482023))) (node (node (lf 26940786663461) (lf 138550008840236) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259986953) (lf 918833285265195060) (lf 57729259986953) (lf 57729259986953)) (node (lf 8855504637150434525356) (lf 138004547862576) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3342661)) (node (node (lf 62125695688745) (lf 14362001492) (lf 62125695688745) (lf 62125695688745)) (node (lf 12618104422856248672278) (lf 117654187327566) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 112434528969722038816768052) (lf 1130538761970434152) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3375485))) (node (node (node (lf 9961593105863866925062) (lf 1080956280485314600) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 499755) (lf 8855220874082240544808) (lf 499755) (lf 499755)) (node (lf 1990885) (lf 127553751547916) (lf 1990885) (lf 1990885)) (node (lf 2072827) (lf 1044936279760633894) (lf 2072827) (lf 2072827))) (node (node (lf 303139) (lf 139651063988320) (lf 303139) (lf 303139)) (node (lf 175926223028272) (lf 1080958476085887020) (lf 175926223028272) (lf 175926223028272)) (node (lf 108807456308923179341512744) (lf 90170355744804) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3440927)) (node (node (lf 127554691580068) (lf 105565196386356) (lf 127554691580068) (lf 127554691580068)) (node (lf 99740291179273090748661770) (lf 7379562420672666271798) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203773485231) (lf 138004548485228) (lf 140203773485231) (lf 140203773485231)) (lf 3359063)) (node (node (lf 16308953267) (lf 138554572243056) (lf 16308953267) (lf 16308953267)) (node (lf 14564376776) (lf 9372026971011221946454) (lf 14564376776) (lf 14564376776)) (node (lf 69827109511223) (lf 118758396182536) (lf 69827109511223) (lf 69827109511223)) (lf 131954482479139)))) (node (node (node (node (lf 1597587) (lf 12885426211) (lf 1597587) (lf 1597587)) (node (lf 9002857885867424759956) (lf 9371729702649489375262) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1826971) (lf 91269867290632) (lf 1826971) (lf 1826971)) (node (lf 136905775308983) (lf 134152767569932) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12080816260) (lf 1144008874291871788) (lf 12080816260) (lf 12080816260)) (node (lf 2056371) (lf 900812289685913640) (lf 2056371) (lf 2056371)) (node (lf 7852564549) (lf 108862053597198) (lf 7852564549) (lf 7852564549)) (node (lf 17114783983) (lf 135254426697776) (lf 17114783983) (lf 17114783983))) (node (node (lf 125905692565637) (lf 138549069316126) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681115943860034904130) (lf 9371846805035894243374) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449976939) (lf 138001058676774) (lf 7449976939) (lf 7449976939)) (lf 3522863)) (node (node (lf 129753983303844) (lf 109964048269376) (lf 129753983303844) (lf 129753983303844)) (node (lf 12322920488879339945998) (lf 9298077853035035983936) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194349) (lf 118760544624710) (lf 16175194349) (lf 16175194349)) (lf 3178857))) (node (node (node (lf 1006706695) (lf 1335392) (lf 1006706695) (lf 1006706695)) (node (lf 135802102669463) (lf 963857187447881758) (lf 135802102669463) (lf 135802102669463)) (node (lf 1826911) (lf 127553751547912) (lf 1826911) (lf 1826911)) (node (lf 206716307161204) (lf 9076861015148939018260) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 118209782210711) (lf 1135006073083625524) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091053) (lf 7379481350381815316524) (lf 16980091053) (lf 16980091053)) (node (lf 7986815079) (lf 137998641790996) (lf 7986815079) (lf 7986815079)) (node (lf 139654890193088) (lf 1108015263054217324) (lf 139654890193088) (lf 139654890193088))) (node (node (lf 127005338443943) (lf 139649252048936) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217785703672605851654) (lf 1144009971320225838) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104127639757) (lf 1130538757541249062) (lf 139104127639757) (lf 139104127639757)) (lf 3350935)) (node (node (lf 131403384971431) (lf 13690994764) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135043605) (lf 963882476215320652) (lf 64327135043605) (lf 64327135043605)) (node (lf 16309182643) (lf 130856380489838) (lf 16309182643) (lf 16309182643)) (lf 3309941))) (node (node (node (lf 1138699) (lf 878296495940796446) (lf 1138699) (lf 1138699)) (node (lf 136902151184567) (lf 774711500119310376) (lf 136902151184567) (lf 136902151184567)) (node (lf 193520556818524) (lf 137999715434508) (lf 193520556818524) (lf 193520556818524)) (node (lf 136905641238745) (lf 1044925280483147812) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1269907) (lf 139651063988302) (lf 1269907) (lf 1269907)) (node (lf 17114341567) (lf 864785692898099244) (lf 17114341567) (lf 17114341567)) (node (lf 16577781927) (lf 85222217875478) (lf 16577781927) (lf 16577781927)) (lf 3211529)) (node (node (lf 57727649128487) (lf 105564793733166) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595147973) (lf 98962489589812) (lf 128106595147973) (lf 128106595147973)) (node (lf 1957999) (lf 138005084799024) (lf 1957999) (lf 1957999)) (lf 3260743)) (node (node (lf 62126769446957) (lf 16912449620) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804250415303) (lf 131948912312398) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104933028021) (lf 1130537662727225452) (lf 139104933028021) (lf 139104933028021)) (lf 3473789))) (node (node (node (lf 10134659219) (lf 783720904101576748) (lf 10134659219) (lf 10134659219)) (node (lf 516139) (lf 7084360464600666636328) (lf 516139) (lf 516139)) (node (lf 1990887) (lf 130852286480396) (lf 1990887) (lf 1990887)) (node (lf 2072701) (lf 107764488110128) (lf 2072701) (lf 2072701))) (node (node (lf 1368227) (lf 1144046259834699888) (lf 1368227) (lf 1368227)) (node (lf 12953559225) (lf 7084360467899201519662) (lf 12953559225) (lf 12953559225)) (node (lf 136905372803303) (lf 882795697320525860) (lf 136905372803303) (lf 136905372803303)) (lf 3178789)) (node (node (lf 3154485291) (lf 117659824472116) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 9150449851752004452406) (lf 1679437) (lf 1679437)) (node (lf 1080995317913796782) (lf 135252279517302) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3359067)) (node (node (lf 64324987412517) (lf 139654889193596) (lf 64324987412517) (lf 64324987412517)) (node (lf 778333) (lf 1135043453861691488) (lf 778333) (lf 778333)) (node (lf 69826975260727) (lf 14495907848) (lf 69826975260727) (lf 69826975260727)) (lf 13087522846)))) (node (node (node (node (lf 1409359877) (lf 13423370312) (lf 1409359877) (lf 1409359877)) (node (lf 1499191) (lf 8855247890182446678046) (lf 1499191) (lf 1499191)) (node (lf 2056395) (lf 12349300744) (lf 2056395) (lf 2056395)) (node (lf 140204310323383) (lf 1108015258624950284) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 2080563207) (lf 900815587817930787) (lf 2080563207) (lf 2080563207)) (node (lf 9224227824150015983770) (lf 8855337967672552390696) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443580645) (lf 138004279394318) (lf 16443580645) (lf 16443580645)) (node (lf 17114833145) (lf 1044942878038360132) (lf 17114833145) (lf 17114833145))) (node (node (lf 8412490009117514285188) (lf 98967321215016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907840311429) (lf 8855355985369596788782) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906726059) (lf 1130512369261789222) (lf 15906726059) (lf 15906726059)) (lf 3309873)) (node (node (lf 1433647) (lf 117660629778496) (lf 1433647) (lf 1433647)) (node (lf 16107798728) (lf 9371909865326282195008) (lf 16107798728) (lf 16107798728)) (node (lf 16175177961) (lf 1062958374113345606) (lf 16175177961) (lf 16175177961)) (lf 3309929))) (node (node (node (lf 1543626759) (lf 16107462768) (lf 1543626759) (lf 1543626759)) (node (lf 135802505322663) (lf 1080950779504394270) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510338079) (lf 130852286480392) (lf 6510338079) (lf 6510338079)) (node (lf 136905775554793) (lf 118759605059606) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 963870386419851410) (lf 107215269249088) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362592303) (lf 6715425585324827770924) (lf 4362592303) (lf 4362592303)) (node (lf 7449927751) (lf 882790749048438804) (lf 7449927751) (lf 7449927751)) (node (lf 3162371) (lf 1044953874094161990) (lf 3162371) (lf 3162371))) (node (node (lf 100617059360903) (lf 105564659515436) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575462789314) (lf 819754094670823476) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 139104396091565) (lf 138001863180336) (lf 139104396091565) (lf 139104396091565)) (lf 3473729)) (node (node (lf 130853629149350) (lf 139651667968076) (lf 130853629149350) (lf 130853629149350)) (node (lf 12544308434414017740820) (lf 1144026463994495052) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 68727329415253) (lf 138005219836022) (lf 68727329415253) (lf 68727329415253)) (lf 3277175))) (node (node (node (lf 1206988890263601156) (lf 107212987547678) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 136901614280873) (lf 9371720700947792756776) (lf 136901614280873) (lf 136901614280873)) (node (lf 843877) (lf 16844718092) (lf 843877) (lf 843877)) (node (lf 16712016057) (lf 972886382169604132) (lf 16712016057) (lf 16712016057))) (node (node (lf 10551960965571011592206) (lf 138549404860500) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819226783) (lf 918828888426643500) (lf 12819226783) (lf 12819226783)) (node (lf 66528037642343) (lf 891797948437413910) (lf 66528037642343) (lf 66528037642343)) (lf 3178765)) (node (node (lf 57727112224777) (lf 11677630510) (lf 57727112224777) (lf 57727112224777)) (node (lf 14564270277) (lf 1144013269854961716) (lf 14564270277) (lf 14564270277)) (node (lf 69826572574767) (lf 138001864130628) (lf 69826572574767) (lf 69826572574767)) (lf 3391821)) (node (node (lf 11216124826914795126824) (lf 136353804124246) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 135804116066455) (lf 1144031961552699476) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298276040563618513076) (lf 1130537662861443182) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3383707))) (node (node (node (lf 14161207443) (lf 864785697394393132) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558540946620442) (lf 9297969753449839362088) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1925315) (lf 135250333057036) (lf 1925315) (lf 1925315)) (node (lf 14020088513050138345532) (lf 129754720993328) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 29140078370853) (lf 94568603549726) (lf 29140078370853) (lf 29140078370853)) (node (lf 565315) (lf 7379517380278345973806) (lf 565315) (lf 565315)) (node (lf 128108608430249) (lf 1044925283906158628) (lf 128108608430249) (lf 128108608430249)) (lf 3162407)) (node (node (lf 11745452171) (lf 138550545711156) (lf 11745452171) (lf 11745452171)) (node (lf 12249052438445024641036) (lf 918834384776822838) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1974385) (lf 118760410406980) (lf 1974385) (lf 1974385)) (lf 3318163)) (node (node (lf 11363716799950764785684) (lf 756691604051656734) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 778323) (lf 16846094363) (lf 778323) (lf 778323)) (node (lf 113039213253971786519461942) (lf 14497021960) (lf 113039213253971786519461942) (lf 113039213253971786519461942)) (lf 11544059948))))))
set_option maxRecDepth 524288 in
private def p29545 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a5c2b95011805e3dea807c79f0db71dfc36d80549e5f013c797500d8d02152a7dcc6dd1f7213ba805cfb90db9402638384690e6e1e527e4c04d1f913dae265834386120d241a147bd887a3daa2e7c497076e173a372c7cb0dc91ea63de87a88a67062c249837b0a651cc63ef873104fd3f9e07881551fcd401e1c88ff9200b12fc1c88fa6a00701ac7c9500188fa15da7ffc0f70edd3ff61578192864f0c1c1934ffb9f4e3fe603786e70ea93fde264850c8e33143424381810ad2070237fc7190dfd08de11b82668a67145c2994fc989960c241ae8fc89feb11e423d80189fc33f843ac423f8c0e121a11dc23b047e0a7a3c8c7cd0f2211a23a6c4c306023f4c1e587590c0a1dfc3e0414981ee0522364c6c90e991ee63e587b89f3712847cd4ff38a3a153a7f8c23502913fbe17f802306353fb628e85769fd3164c26385768827104c34081791df615527cdc3071fd1180e0c0829e8bff3e6c3a444618c0611842ff4fe9805e3fa27f5c0f1098a04ba7afc4cd1ebd3fa61b183269fcf06940964fd59faa1c1a776c00700263bb27f2c007001e02427f1cf290ea53f863bf87049fbf008c18c4fdd891613c27edc1a70259104e34083e98a9a11f42ee43e787ce104c1f44fd9809e3cda7ebc5ad0956121a022c22500893f5639b87a109d93f4e26183cb0671092e3bf86da84930924145824a9fa3127c32b85109f9f127c32c8510808b03c40224fcd81e20694096806d1f971c0c373c7bd0dcd3f261ec83449583002400380ba867f001c05e404589760114097421d86120cfa10cc21d050608623b7c04f0edd1eee1eb833e8bfb11a42fe87910f9a1eea2f3c3610942142a2f0c0c316960aac56040c3854a0a841518ac8817f030c00780be8aab179c23785e08aa3155423685508e1b1ecc3864fc78b86171c5ce4fc5897213c27e1c1770369048e25781229f8316b42ef4fbf85b2090a7dec48500313eee03b80bc9f731cdc3d0410381de00940c681029f6f19c433786b68c5b16b42f146298c5211dc3164fb585a63cd27d9c22b0fc61cb63e3872c9f63133c34b86269f5f189c312824107c53eb611b83e28f6b1f343da4fab81f205ec00c4f93807a3e4a7d4c4c51f4f0c0419b4fa58602012419c4fa383ce0a7a7d0c2870532064a7cfc0f709a6121a7cec57b0da91be602a86f91f371f3436b471d8f7a1c727ccc4ef1f2f04b47cac57b0f2d1c663e587189f270c0419b875180aa1d443e586d49f2305e40dd476d8f8e1db23d7c6690f5d16ce24386730b66108a7c7c3630a153e36263850c9f170afc17447c5857e0baa366c6cd0f893e2621586789f0f0bfc18c4f858f961d427c1c0ef020519ee334867a9f0306ec2bb4f7f8cd20aa433d45af8ce616ba7bec57702f20a7a2d7c5af08453dee03b809086ff0dac214837e9ef3034c16380a101c13dde06982cb00d6038a7abc2bf1ead3dd633585ed0d1d3dce15585310cfd3dc622c82ed1edf1e243c587409edb109c2294097879e3c9437740938126002404b46c5805e0c8a361c0050d8a1b0a1a3c04d068d3dae22c86951ed33b8c3c04f678f0a1ba63e386e8868f0c241ef84d5068d3d96170869c9ec712841904f61894605942874f5f81ee08cc0b381489ebb161425a84f29eb712440814f4586123d120f7c1ef053d3d660f382449eaf0a941764f55805e02527a9c07701811a76338869c86830c241a047b7860e03d401880188d931b243db4f51994e32942114f4f895e00c41924f4d8efe1d327a5c7cd0df10d061ec835906813d261ad8f4789963cfa7a2c3d906b20d127a1c079053d017606c805c9e7f0c241a14f3786123cfa375cf370dd51bc62ab81c0872b0e54367c6cf0de119e633486789e8314742b9414b8ce2052c26984d70d393cfe26c83429e7b135c0a44f3b81ee052a79cc07d01753cde3ef87809e6b05e40e04f3386120d1a798cf2708b13cbe18484d9068d3cb607b84d902953cae0bc853f03311d2e3a586e38f7a1b8a3b1c7df0ec51c9e2d685dc8da31b443934f298f9a1d223b7c4d902911d963ef876e8d9f1b3c3b2470b8fa61c2a793c7d10f051dce3c587729e4b1b343b8472f8ee61e2c3974f238e9a1dfc37e4f2188660e2278fc2af1e093c763a487cd0f313c6e2e182a90cf91f763ee858c9e331c943e387d49e2f133c2b9451582f206f2289c51308d6145278ac47708fa15ca789c46b08da15ca788c4cf0c4d1f763ee87df0f593c3e1678a229e1b16343d8c6cf0f613c2e33584470aba1a3a784c24d05260712783c0f901f60a7a782c17903313b76335855d1db93c0e37f87cb0e8d3c0633782b70a921a2277fc4e50b1d3bf677882ea9df7042415981928e471f4c3914ef986160c342114ef787460f3a77ac1e71de705e4159829e9de31f4439d46d38da61dbc1e74eef83ca08aa776c4ab064d3bae37b857b8f961bfa2bcc57908ea15ea3c7c2e90e871b443a147178da21c5a360c6c10f1e11a2389c7b30e251c3e3ef870e8f5f163433f87af0fa31f4c3e84ee98e723b9e3ef86ea9dcb1f9c379c78b0de53b8e3ef87dc9dc30acc0ca4edf88d21e5c3e5878e9dbb0b0c22386951db70bb476cc7dd0fbe1ce276bc43b087e28ea178c43b08b10bbe178826b05dd3b56069843f0582038222ec1d10ac2163a22dc45d07ee116a769c2bd05dd3b4629182990845) (q (ReplayFast.packedGroup 6 0x1ba831d08d1cc9407e25c834f004212441e94ecd86920d3c80f8ec0870b11f423685e280df3b34831806f1d96387c1c2908f1cca3a6484ac491096a16148279058a123007401b8054a11f424436a857b1d9a418c708908f1cea00ec7ed8e98a11f01bc7658ecd211e4244125879f070a3b340378ecb096a418c7b984ef1d7a122424680311d9e3adc105816302411dbe0b1876ea123384484880371c55424e1ec8355068942461c28e111c3e0074831805487ab00c419343d39f7201521c2c3d3070a392a1e9c06f1d9638441a78ec106823b221c2c34900de3b2c708834f1d823b241a88ebd1bb637640638e370d8a0fbc1c1838507aa0f4c211508f8b0a3a62846c1631d6d422e03b90898412023a3b0c48f0ebb40747c3842d07460e043b0875c9fb713047ed406f9d323b347088e2b006e06a4844857b0dca41fc73a908b00de016470f508b87223b040278f48a1133adc8428e11006e418c36a805506923b24843c66307e94216708801b0042007c7328e37210705a425190818412048283fc4c10f2941f624f86510a1541ee24d8f86a0e7130400e9072a0f30d84287452386e2148a83bc1e7048d41d63a786dd00a941ce0d8805520e33e740965063a0be418c7658e111d3205540ad8e751d6e39947af802d20df4174725506d8cc60d94289506b8996198c1ae8510a0d338440638e4b1f923b22833c0c71c95419670880c71d6e082471b50639c22058474c506189b2051a82fce1120be39940ad8e98a0bf384475b905f1cea055474c505f829a384474c81611d96128c7af81211c96082482ec0c71c6d416e31883f2a0b300940c38f82a0af12b4090505588d63cfa829c2b31e094146251811ea09f3d2c3cc84ee9fcf131c7f3504d8292051c0908ef5023d412e1468198a09312bc08f5047897605640964e638d2e1f4a71cce631c71411616d8246a08707d404950418dc2018281fc63107e140f622b903b8e661e0a7fcc0431f5206a47fc503983ce084a81bc4d7028d1e7630087790f3940d60c08486a0671e6427550319e3a13aa817c09b0d851d2e2498059004e062c031874b1f0d40b606d80eca057131c24e85930a1940a616e829ea04f134479947718c921dc21dac5ad0c7a0ed23c9c51d0f25409624b901ca0372a6c05189fca033123c1d85005834a04b23e6c1a50f993fae32e85129cc70f2c7314fe78b32142a7f0ce4f02ae394a27ac1d71db913ce27a845f09e53f5e3cb84ea9fa711440744fcd86e601727e5ccf919f6108a784c2d91e113ebe149824c9f1f3dcc24780290f323ca480e4f758082069425d812c9ee7123c2774f5b9fc23e6278dc65d07e51f2e3e58f969da3129c19247df8a02192c32b85b9090d1f4e78a83b48f9b01bc7e5812c8f971d6c383812c8f8f19743bd47bf843e02fa1a2c4d90689104e252841280ff3be403f47b389ae3eba3d5c0411f990ec625d83b08e9312ec3a4474d808e1d320a5c0f702951e9633a8ed08f4700dc80c45338b0614ca3cac03b1fcd1e4e1838fd68f170c047e9478981de3d6a3bfc6691ee51df62218f748ef712847c740dd81a60372071c0d301c5041e0778106820b03bc082431785fe0c5a18ec2ff0639039606980e481c3034c07040df81a6037a098c0f1026104a6078812886730c0419c412d81e204b2095c0f102551a4633586908d2719ac349468f8cd61a3a3a2c6691e3519f6334867c866b0c0419a433b86020cea33fc6690cfd1a5633586948deb1d1437a47378f161e22365c7370d951b7639b86dc86df1dfc1b746c78efe1b1a3acc77f0eb11d863d987608e4b1f1c39247778fa61dda399c7d30e651afe3e986be8ebf1f4c3af451b8fbe146a39ac7df0e691ca63ef87288ef31eac3df46e18f9a1b82002c7cb0009146e3d1851a8eef1e9428d44698f2a11a23b4c79308d110263bd84088ebb1df420447358eee1022399c77908110e963b483a486df1d741b7427f8e6a09fa35fc73304fd001635f80048d8f1b1c00246cb8d9600121f4c681094a0fa27d4c04320093e660248fea824703d40914103892a040a7cbc0491f513dde2248f768d8b0c1c3624341809a0d027b1c3071ec53d160268f449ec313347b0408181ae02022dcc6730b71060e07c8182828f03dc0a3414581ee05121bac30b06e9048607a8120823b03d408e411f81ea047a0a1c0f702850c8e183832286530c1c19445238cea148a1a2c309068907ce07d81f2875b0c341d6411b81ea046a074c0d501d11a263378688864b0c1c1924321860e0c8279ec04b1e793d7e0258f5e9e5b013c7964f4f860e3d3a780c4331e010676149828d0489065e0cb828503390ec60ab83b09f2b134479f4ef585b23bd27aec07d01811c1e39b87068ee31a5c314474982ae03c47ae81a71f2d0ed6267901a876303c40d385851f310cde7ca84ee863711347b2431980520c0438087070f9a1cdc3a4875b06320c6c19c8337076a0ec4220836b08121dc41e74f3d81ee090479e502381ee08d426b81449fe303dc7f850218cc20fca3ddc4d50f75407e0278f3e8ed71e0c2d7c7d30ed501fe2d7842300fe0eb280ec2ff063504be078812ea0371a5c312476f81ee1dba7edc0f11fb51dc63b887c70ef53f7e17f848f1fbd1dbe119876ea03312ec7f35017891e12d42c284eea02b12343198fc49fe3135c7f850138a3a) (ReplayFast.packedGroup 6 0x1044012837b1af644446c1859b111e14a444a86891c2241f40a68349184a444e01e8e4aa22306242c3859d111d22062388309060e44440c5888506f633dc6bd811f02ca30946c1834f0b0e22041ce888ea223315408f816318c1443e63b8c7309160a1c14c819918ba035c14780d918b206f40d388790312315407a87b7003231941848c6700920d2c1d8487981ae036443c8877003144360c48c54a217036406b87b718ca00b46018c4f06a23e3c1db8c7b095a31840b1910881bf028c06f510984160472883c42b1dfa19fa882c2bd044e0bac396873ca20703e407b81baa20302bc05a8018a1ff0fd41f350fd827605ba87dc17f0381433621490cca1f317542ed8486a1ef10f483190f59ed2115a5cfc439087a2e7a879c47708d6178a831c2c920c51bae375845aa1e3038c877c6eb08ad0b5616a82e30d753fce2cb8ff2a1db04cc0df43bd87460ef20e1c285050204d40dd41bf83860a340df477f88523cc43bf50eb826609223ebc1330fab06740de472583ae1f72386c5c3055614ac33d87d50fae1c9438690d6a1d3135c0a250e788561d12040c3a9010106d60bb806b03691db63b687d4a1cb0b3c2258694a1c7139431d47c98f9218ea870c2a701fe080286fc4a9023d1c5e0da8717072d4376218867e8e2b1c540da50db84da089a86cc4a902391cae35f872b044d1c563798714a1af075407f819104fa07f286ac55f0d21434e0f281fca1a3047425684a90d11418e21e9062a19f10c43bf50cd86d60e023eec2c30aba111c3ee47c98da21f223b6c76d077942a622190a8a1970b0c34950ab888e42aa864c2a90b9619f23b9c773079d431e0bc82e10381431622482cf2155430e0848212a183157c34a50bf821205aa85ec1e7042d42ee2538326a17317a404c8248a0cb112c8325041885e18dc820867c85d30ba485bcef10cfd42d62ae87dca1670dac1be4f1985523c6433e50b18e5a1bba857c4d3028939ae0a88e6aa15b04fc0dd50ab8aba1a52854c5ed0d25428e27290a2a14f04248528681032942960848214a147073c73e50a18b76085a114c1270451427e1b583968fbb1f7434a509d8d9e0e5a84dc5650d293c6678c81fea1331f443a2508d8436421e1498194a10b10bc2e0867ca10714c44f7506f85a60702834c5fb0d25419e052822aa0cb0b24831c5ef0d25417e78984c70a1d417626681448e2f1c5c3b350418d9a1f523b9c7730fcd4096256811ca0031f54366863a9da30dd42114ecf805e3b4208dc02d02353b2e04c85e9048d3b2609981ba9d83095412b85129d7b128c08e4eb7954a01ac5374e998936416273ac49f1c213996262812c8ea31d4419c4e4b8df2416271bc02300a938ae01086f9212d387e01c80549c23131c2cc86510a191b6e2cd850e835f08240494079876e409203ac6db0e0901be70880791cea01bc03a815120be00b47324075835e3844715803700ea3af401180550daa15ec03c8e751c3e3adc0d78e111c5600dc03a8ebd0046015436b8f4b00de01e473a845f09763b2c8218ecd1cc9387e8028e9887ab0164094832380da029c36141af80ea3af47088ec906a23b2c1a490871d6d01d670f80751d9601bc01783d500f239d425d8e111c56016419183771c6e1c040d74e379c22007482043d586920f52397c47720010f5603c8e751c2238ac03a8ecb0976056484886d50af606be3ca8e9880eb0d8403784a1005e0c9a037ceb71c6e3b2470880c700dd01ce25783d480df38ac7678ecb1c22007c01b80791cea056482e80550daa15ec82380f1097604bc0d780731d8201bc2688f451c9501ce00f803700aa1b547c286d706023e4c19c838f00ce1b0c038807500e608ac39783cea0bb3844037834f1d8213447a290669d9f384400f80791cea38ac01b806f098e3b3c732815120d23b0476484c50cc63a648028705049601541a68ebd20b7166c2f34ecf9d3205a4251806f098e384400f80791cea38ac01b815520d23b0476484c50cc61e54288870506921b6a03cce1100f23b2c75b8f5f1c96417403c8ecb1d6e3a6470890431cca056c7675043805a420a767c0791d963adc0b39085211a384471580371d9e1bf412580550692144c3318ec89d9f01bc84680791d963adc6ed8ecf09324214766d0430209376e24f81670cb23e3217bc165024108362578031209901e682d806f09a60834708807920dd08460258233029101e682d806f09a601e4106c04b029208cc75b4079841a384471580371d32392c03c80931d9e1234708816103ea376c36b8f4b05ee041410842f785ee38426edce1100aa0bde0108211a0ca3992106c06f09a63b34708407980f2083475b40799c563a6482d81b91cca084403c8094842338440b0802f1c3e3af484b83510dfa092c84841b9805a12b4108812080f3416c03784d31bb637640078079028e05240dc81b7048e0a7c10682f70caa09a282dd05b1d8238447158e99006e01bc269804f068638440b0906300aa1b5c7a58eb702c6399484b8e1ea0c7418c708505b9c223b2484c8ebd20c60d7c82d848909220f54732505b9c220d3c25c8e2b006e3a640b080550daa3e1419c83c306be092c3cf905b1f89426676484b91c220d3c74c81611c5600dc011848f00aa1b541258f850f3e0ce47e283c3207d418e0109062a12f124482c508f895e00c4194508d8b3a))) (q (q (ReplayFast.packedGroup 6 0xa1c14c819901ae0a3c06c8147029244343db84a31d7a442c23e85690e323d841298349191e35743a5c37b0e954436679859b20da33f2885c4c7001a035c143829501b21edc01684a31d7a3e7c6578c8f1aba085c1bd85d30e960d242884caf852a10747f88cae9bb70a5420e8c5518de318425184cd1fe2376a3d3c7a71e9a3e1a7e8c5a70d81376e2438cafa21216e2573cf4b0e352b6e61280311825159e14c828f0382159a441c23315811ea61b28fd08dff08cc6b04567804a0a1c14c81990ace223c3d485831106304c56d8ae70dfe33b2573c56711062b6c60982870532066401287a90b06223c00d8ae71bb63cec657909382ce33ca83cc43f21e132be00d8c1302e633fc1198cd1007241e402a8351018e33dc0178caea0f3160c36c871d110232126edc4b309b2133467c8cff007a122c1a783d295cf293c0d48c8495b7304c0a68e1102c2051c2668cfe9107159c441814d1c22056c0ae8147099a30da441c883050e0a640cc80250ace1ea4447858302061bec38e81e105ca225606a80ec91070a1c14c8199004a159c3d4888f00363154601849502b63e0c37b857b1106225462c803b1fb522562c18c55092a006c0ad8f831e961e6444a8c6f02ce318244ac4b509de0d441a78c6518ce31ac0179093189e031c6294883850e0a640cc9079149d22060d481de8f53223c6838c3f0f52056c48d485786f629523d4c7a9005e30fc66780d701aa031c6b88ce90176095407647a998ee108420883890f52362a2b3c2870532066421080d7082203643db83890ace362c42b8c768e9f13340a345678822108406c80d70f6e0e24012802d050e0a640cc85170b061d3c4408c03189e159c62c81470966133463781612215159e0aa85669103062c440837b1572221c55c8417051e051c26b869d15ce159456d48818316160c61288811a32051c26c84cd1af6360c1a7816114a60e7452c4881834e0554527474f8b06036406b87b7029a1d3c0c58857184a220468c86ff834e130401d81df0dfe04b2440c0d901ae1edc43cc1631ab9215e0c587a986f625023a7c14d0b06145c0168c03189e159c62c816518de12d48854567834e130401d812d0e061ea42b38c6b18960e4463380c70682314a012c2870532066421080d7051e104406c8025110603d407e87b711121d3c00c83890612215c43c818b110231dc6328c6718b2443c0de8583034e31bc453850718060d34452487986120a641478c731ba2361c6cf8879037a34a40d3880890f312fc013814d02ca30ec6e0834d007a01542c2900b1ee5215e14382990332220c3a78025051e215c6e88895038221e244ac1a91941215e14382990332104421080d901ae220c3db838901ea00643a780fd004a0a3c44081bd10ad220e01282870532066406b828f01b2220c6ed8895037a03dc00c888f1005225644780d701b221e488688571ba2340c0d38d2901ee006423c8147029a225242bc87901ae036444380f700320c1c42b510d90f231dc83cc1a91895223e447910d18e5376e4418025050e0a640cc842101ae0a3c20880d907120c1c00c80f7037a221c43c888f1bb631ca447c1870316340a443c8870352069469648878842105c208841d190e069c7a84883804a0a1c14c81990842035c147841101b2353462e8d5119de220c0c68389060e006407b81bd1a2221e41abc1b11915009614382990332108406b841101b203540128d4d18ba1d3c677818d11060e24183801901ee11ec42a8d11111e05341ab81031a821bdc26280490af604b4443806b1915223e07b8d1108f611cc43181531a92166c83c488399de063406b80d911060dec69e8307003203dc2398d11064a0d8460d816f02a2218a3a7cc5d1a9a0a1c14c819901ae036407a87b71112006469e814d06120dec24980271a8244447c3874f18361b744475111869a306a6edcc59189631540d2818910f1222606b80d9222100966ed82870532066401280d701b222240c4818b18aa03d400c847f08f20a6414781bb0b3a15da888c11f01ea11c400c4889850e0a640cc80251bb64444208842107122222442c2c105d5220e06b80d91106221400c48898532035c14780d901aa06ec43c88570032221c42a91131105215e06a8889110a215c889c06b19260dec6255111850e0a640cc80d701b20c1c3ff80189c2338440a7815b182d384667681551825376e14382990332009406b80d918e634a4708801901ea11cc23d8d03030e053c43191111b0e0d5c6cf91131bb61c047a5909720b2370424c859b0a1619446ea511381ea0d840b743579e7e0d5c0b75111850e0a640cc8d2901ea340c0a78c73030e218c74c86f70af6376c6cf8f4902dd376e26280491bb538461438299033200946948c73060e0c246c38d9f004e131402491111a06061c24d814f1f06384437b51119a520c246cf8049098a0c1c6c3802708e2047c0a68c3b069a413e02a86d51c2315ec6edd0051941009606b80d901ee0064238802518e6376c681811f02c635b26edc89502b630ea44ac3071b0e126c01383091b3e30ec1a69112911f00f402a4025882210841838389061222040c48495110a00946328c670056223c637858709720d2c0ae904f0f11223e2088421060e0e240c48885004a0a1c2cd888f0a5222543448ddb18c100960c4849508e20c2418384d3050e) (ReplayFast.packedGroup 6 0x147428587df0a1d125665a8c1b01aa12cc26384cd099635446888d410076031c66b81e107862b0410f8f990e0a1d6419d83911915078606b80d50179040e0a681511a7234442668d4506c6198c2884025804a041c0f08d3d006233bc60d8d45020605340af81511a9234e468884a106c6198c266851082070a1c14c8199004a041c6a68c5d03c234f46a28031005e32d400d85e71a9233bc08186fd0496306c1af84950cae350401e834f00a9195e7a2831c892b352467781031e961e6437b857b031a125460d8417051e12cc32b834f1a821c6426c84d51aa234440b78d590d3a160401d812f14be17bc276465799de063460d80d701aa294c06390fd0176335a2f3c03119de353462e81030dee15ec0178cb51836002c00680d50bce195c6a084cd1a223e64063821f1582335a32bc4a119de353408186f7092a03bc65a85e71a821ea41808d4d0842105c208841d0f4a35442438517097e3f422f3cfc9063b031c66b41e1820e31746a68025050e0a640cc842108220c3c249837b07120c740c68cef1a8a00b465a8c1b0036179c0f08f870e8e15ec32b811d095a35541db89b28caf00b465a8c1b01ae03540a680c719ae34e456080bd02c6087c1ec8d111f3235020f0c34906a20d340f08d488bcf00b465a8c1b01aa031c66b8d391582093c076431d882210841878389020e31746a6837b050e0a640cc894083c33d1c6a04107820e30ec08382870532066401281e11b0e0034005801b18e60c74681802d0bce37041a88161091e328401b90910daa092c6d9857b1f0a1e7c7ba8d29202e374432b84f10c621c646cf833907860fc238cc3591f29195e25b84b91bb2367c1eb83590689179e6c3831d1a06195c2f38349069a3d1c6cf465789460a3c0a68155023a34a46b684cd028e32bc38c81488bcf361c18e8d03094633342f386d70daa3ca42bd80791baa195c6cf871f1a5205948848d6c8e3f13143ca8ca08caf128c2658db30cae0d7428881691ad9179e06380551b66339c01e8fc91b3d0c760ad8e990dfa092c18e8dc10bce367c01e834d00a90c760ad8e990dfa092c1a8831c8bcf056c74c86fd04963dac18ed09119410786639801b006200bc4478d03187633340ad831d1b66031c67381e11b821e2437b857b01ae035456080bd1ada087c1ec82331b3e3e6469441e1818e339c06a8fc91b3e2b046b6821f1ebe34a40768f9905ca3b04381857f0e3a078218ecc3b0062340c0ad801b063a1b5c7a590971b820d8c6d9431d8692015401e8db306aa367a083c107063a30c22b3c05900c5041e18e828705320664601818b08421044083830f06f60e244a04107804a159c18e8c030316006c56d8c25005e0d7c6058107180e016443c4107892a03f40c58103020e0534708815d03f2307c2698c371f9e310a18ec567063a179c63384d11e7e0d6463545e7863a159c012801b1896215c63784c70e3e179c1a68c6518d61ea62cd87c68bcf006c42b8c6f007a015436b86d51e523d2c2bd85e70f52059462c84c52009179e62a84950bcd1ea600d80d701b21edc0168c65189e01e463587a918f51c7e637802500160034143829903320a3c0a6815502b6316462a8ddb18c2051c0a484a3023a11f438cc2530e31179e4478f8318a90c762b3802500360a1c14c8199063a179c38f8c9d10af00f42c3848b02c20d3c25c83d28e3f062c00d80590e3e215c6c1803119fe056c08188798df61b8c02f4857869a1d2a38fc587091605841a784b91f7242422f3c01b0bce062c6cd858702c21c7c380871b03be067c42b802f1982325c7ba8d1d018e134c79d86ff19bd215e2108411071235ec1bd835115c20e7456c471f8916108406b84170822107406c8f291e96040c7e587b71af60dec1a88f868bcf108420884d11e7e0d241a9838910ae062c3a585e71b06067c2c3816103be4244125871e90af062c6498c9d06f6161c1ce8ae08bcf00dc3a58d830bce05840d290470ef73e7484845e7806e360c68c848b02c2051c725887919ed0c7642b815b092a416437e824b0ace009400d8f49063a392c848803d192d0c762cd8a55098e0d2418e834d0ef635fc2f3865f1ac91dee2cd8411098e108452e86630ef62b761c4839e94bb1f1c6ae431d88220a1c344815b092a416437e8f4d0316006c14c81991b4e365c32e842108221dec1c48d7b06f60c7457185c115c929560ad849520b21bec37184c70316006c24f8a5500c6000c02c8e4b0692166c2858659191d295600d8a5506c20ddc7b14a5586f61254263859b20fa056c1a4835b1c9600f46bd48578ace062c01282870532066421080d708220364849885714aa1edc0b4838912820dec6ae4a558316006c143829903321044676816b007629743448d0b15ba0ddc1bd8a5519ee14247b14add898e1084208859b15ba0e2432f85e695bb2b9432f8ae30b822b7252ec14d093e196452a84c70b36179c2858cf70692124c83a8f8694ab131c1bd905b19ed215e849818b0ace0a1c14c819910ae384473a84c708420a1c208868914ba166452c852914aa0e241cc84a10a1d215e0c58567004a0a1c14c81990842035c20880d90f6e00b4251838910ae4424344910b02aa34646588d3106f60edc56e510b94aa2974294859b14b1215e0c58d151aba055442b5093a2160594849510b8ace131c012800b001a)) (q (ReplayFast.packedGroup 6 0x30ac1a58c2487d300fc1a480c5004a0fa43168351069e11046358c6518ce0e1c7678c5288831bfc2208d8a8dff0584220858519ee324c0c3909715ce220237dc4411af518b61f480c5180630fc6098585030e057484b86fb0e3a22046034441894e21e21f4c03f018a009414c828f07d230fc2c28c07038206a42d1896487d3036406b87b7018a00941a88d8b0b0a168c6c58299051e070464981a912c900fe06280d701b200fc0b083e90f6e110400e87df0c5a1bfc25c803d00aa1b541258f850f3e297452a83c30eae362c247903f09e11d5e80b8fa9192518b63ef803f018a0fa422080d901ae1edc0b0875714aa1e8436e862c94ab36dc80b8d7e8c5b00748488055193600e43168c828dff007406c80d70f6e058406a8da31af6405c3cf824b00aa00ec01c8d1d19be1bfc05d47df81b2035c1f487b7181e311c01f80c50882007401284a915c605843ef871914aa134c68e803b00aa325c36a857b0f452956247851d003a404c6d584b714aa1b5c1258f290f3e3e1c27883770c66152c3408da68fbf2b8c1f48c0f01b2035c3db84dd1b2e3e543ef8d64988f35fc38c8d7a981f009428e803f018a0fa4220801d01b2035c3db84a915c6058425c803d00aa1b5c36a824b0dc23e143cf8a5d0786303c623848d1b1e1a042a6854b030a0ddc2b38c92988f12e406b80d509e218c47318d930f1602f466d4c0f807e03141f4844102c2007425c803d00aa1b547c28a5d0786092c3cf86d71e520cac06c80d70f6e2b8c26e848f1f0e13c41bb903f06ce0e7a220c0d901ae1edc0628161004a14946358c650046303c63b87190882319c25c803d0ea1303e0628585181d110601187190882319a1f4c0c5007e0584012852505320a1c0c98c470b0a0fa46358c5518ee008438c8c67097200f402a86d51f0a29742208ad995b63192220c03d09722fec0b080d11f26015422086d71e52312c1c6876087d303146238585050e0a640c98ae3007e058426e8025003a323c65684b9007a38ac02a8cfd1a0e1b541258f850f3e29741e18cb106be33dc24784f10c620fa47318d0b0c662b62658c0d701aa02f48108cd102e6406a647c0c502c2108420b8411083a323c38c8d071c5600dc7a84c4795c6031401f816109ba0094623801d196232b46878c8f991e33f2687c359153e330679b816e996312e401e877900aa33f4125879f09de3dcc2448cf706be21e2623c0c502c231ac62a849100422b8406281610e3231dc25a84ef2016311a656c1610842105c208841d1f9638ac01b8c96991f058471580371935311e02a8039188d303e0b08c0f0612035c06c80f5003200b4629cc4f018e311e3168c52981f035c06c8c6715c212e401e87b718ca008c8078f7295c7168c0124ae198aa319c3bcc03d203d1d5e062835905320a3c79f84d9037a221c4ac403f804a168c3ab803f187e03142c28c3106b230fc14c828f180e07040d48b148eaf031401f8c3f180630ac302cc0708c301641c88ff8807f30c40628025082e107428e859515c205340ae81571826305c60f80f50952134c0a48ff10422087c6038c47181e12dc01f871918560fac1e5878b0eae15cc3bc868b08c2181427285a711ca121a570c02515c230946188c03018a165428e8719185612e463d8c4715c6323c0218c06991f035c06a878b0672303c63fc3c301792b8e013848f0ea61d647948f4b0f3e3e1c571901506ee304c62184a9201931ee2ca84cf20252b960218ffa95c7057484b4ae198060314012829901ae0a1c06c87b70326304c0ae9095187e2b6e28e8595094e0e1c2a747df804a12a407a851d01ae0a5420e80d9063a0d9c00c84d1090e404c2dc86550fbd2b660b08c7f1a1e38ac01b8cac94bf297c26984cf1a69297e6f084d71a59297601e833894ab424464b48839ae2404c6bb47a981ae00b4048471f8a3a3e7a18ec30706120d9a081d0bb1a7903160818d490e3e031460d815f02b233bc69c8d11005a32d406a8883063903160818d490f520094062834918360d4469e8879870e0c82316c0d701aa0f6405e40c58206352438f88790f52006c6a280251836031402a862d1a7121e624784911a7a00c4677462d8dae3d2c794801b10f23564327862d1a7a29540168cb500f235542d6820b0bc5295600d8cef1d9a00ca316c01b006200bc6778cb5020a07d40fc862d1aa921e6125879f096e13bc278857f0c6218cc6aa87df8d020a6414383e90aaa044c0c940c581ae035401e803b007235046888cd707b203141198d388f531c7c00d8d4502063524012848908d6129c2548d3d0f5200cc6a48c1b06a233bc3ef86fd1d991f7e1258055007a00e46a08f4519ad1ea6677815f18351c7e06b80d90f520064238871e8f4b05340af8d39210233ba38fcd45004a198c69e80d901ae1ea400c871f0f4a35543e38cb5076e20b23e3c0d701211ea60818d4901ea33bc07b8d1102a605bc3fc47a58f4a196c69c47a58d02177238fc0d701b2120c7de4663894e0d7c1c383248207040c32b802506c6351232bc0d701b23fd2081c1031a8912561cc850e8207040c012814d0b4241b469c41039a8a040c69e8c5d092a131c26684cb1aa234446a08c1b00920d348398c8a892b00941b1c65d093a16841b2850a8207009424e8031005e33bc60d81031a8a0d8c24a859f0bcf197428545118b26) (ReplayFast.packedGroup 6 0x7840198c6f1b8a30dc012844108ce34940aa803b1fb61c043828f4b049632741a18657005e00b46c183e919fd119e18480d701b203dc26c8019005e00b46c18cff02b63a6437e824b193a0d0e1a190908883009401f8033186e031463781e11b8a0a6406b8287051e036422081c1193a06a423384950f6e064c67f81871982293a24ac0c5007e00cc61b80250532078414784410382119c6378c9d1b8a33246c184951e6e349224ac2ff00b200dc00e80f11fb61c046d786c3068201c46714467829a05548308d2488830d646d74025807e00cc0128d9a86c7035c0169088804b00fc0198c3703c2371463780c5004a360c1a68440804b0094253838706c636ba220c46119390d8e1af832080670784062802505320a1c24e85a10066064c1b18c03187e119c2a78c2b0c0a0d2422044678cae042c61883651fd50d8e14382990066064c01285a1093a0784062828f0382119c24a836506c63d8428788870996299c0aa87cc892b119c062829903c20a3c0e080d901ae0a1c01981930f6e02f401285a10842105c208841d10f212cc26684cb0992221c3e687550d3a055424a8a7314de29a42ae8f5090f3119c062829903c20a3c0e082870066064c01285a1093a153c3aa8147110e1f340aa891c8f9b31646968d1d08c2321a3aac1e1018a0a6414781c101b2035c1438033032603d408581650032221c404454f81ea035c06c830906b6153a233c0d901ae0a1c14c803303261edc07a80250b4212741a484670e9a0c24265854f8032042c2874467850e0a640198193004a16841a480d901ae1edc24e854f06c6143c26584139ac20d346ae4363804a168414382990066064c0f080c51ec2221c14781c101ea035c06c810b1012006205ec01d00463192019c1e105320a3c0e0803303c200941cc85a1093a03147a480bd110e0d8a05ec0d7082e0a3c14a841d01aa13340a381671e76142c322865d01790d8e012841306c600cc1cc8f4908ce1d344ac454f82d241b2233c65d07e900ce01284130b42127406b80d90a9e11fc24084750032119c32f850d02d200cc44a825b0125119e43c802508260d8c0628467029a1d5452a4467804a16842a8887901b2035c24e854f08fe120400c801b08ea104c1b181e1018a0a6414787cd08ce00b40de8ae70a161ab44438ab712ae25940eb8ab915760c446ae4ab7956e2c540eb8b0e95cf0d241b2835b165a1b5c36a8f291f0a301c5738d7e980f369c6ee8fa919512cb602a803d1ac12b9e03c8cc48f9b0a1c14a8879042a009420980d901ae168424e854f08fe12043e6801895c7341c67c84bf1f2529ae52a8c611ac23574679803d0936392a52ac15b19e521e601285a10d0215423e6c0930065125601b87950e0a092c7a4874d00a9104e24e838706c20c821b1c1e1187e300c01285a1093a03141b1854d0aa211d424a8413182e13046038059008221e43e6814d1c22442460f487987223d246154413818a0784012849d0b42300c1b185510a9a11d424a8a550732143c01286510825125643c8c1f02ce125252ac14702ce307a43ccc251886125c61f8c17180e010452a8879183d295660b8c131c2241647758fda90f305a424a4363984a30fc2d0849d05320a3c1b18467182e06f40d38c1f02d244248218c4318160edc55d8b2d03aa29aa3aac287052a3af4444802d042d119e1438295099a05942868ebd111205242eb802d04a6085a1b1c3630b42307c0b3906d18610d8e6098187187e0a641478c17037a069c49c41e1804a14742cb81e108ce0d8a3a6cd97069a35fa37fc021003a3152233c49d1fe61534263857307321a7c28543e982b63a621b1c02503c22b6c01f80c518de30dc6c1801d06c60fa467f8e990dfa092c23390911939119e1a4834d1f2a366a1f4cc370b2e12a41f48467006e3272233c4a91fe60ddc28e85970a9a0d8c56d8d8300aa1b5c7948f87092e1a046e443638a3a05340aa815b1a4a33fc6b480f709a612a44448caf001a121a0f0c0250b2e00fc0628299050e06140c984a907d20d8c37f8c6f1b5e007406c80d70f6e360c38c8d9b007a119c259865709a600b46928cc902aa031c02a8ce30daa07847c283c314b9119e38c8d9b007a0bfc00e85970a3a21e46e68a55029a05546928d69028e05241088c9d033e087c67180590f161d4c3aa86e70ae601b4345809b0e9a119c3614a55898600f406b80d500aa1b547c2878b14ba31fc67148798e32366c2cb887915c6295417286970d752b8e0a681551a4a3fc46b44a55807a007402a88810db2067c38e81da9103165c7f648798c9e35a23d0c4c70ae51bfe01f80250b2e0a1c14c819309520fa43d08879083a131c14382990326009425480f50b2e147414a86510b72121c2b9800d098e00941438299032612a42cb851d0d3e1bfc2a54879898e12a42cb851d01aa142c1cc854b0ae61f7e35180ec8f43131c0128597050e0a640c984a90c8a14340b285970a3a131c14c828f1f011bfe37f8efb09291bfe0908509103d18b6303857286c700fc0128c3706c630c205ec3e1017a091a1b1c4c706c50fa606c80d70f6e0d247ca83e9186e131c220c50b0cba30c21f4c34907d20d346cd8d97098e179a1f4c3491b06131c285865d1afd00fe012829901ae0a1c06c803f07d211043db819315b511061a48f9508820d441a78c468883)))) (q (q (q (ReplayFast.packedGroup 6 0xd8c3ae856103961e246e2475d9f42009401a80d5112a38ac0c3865919391bde6428fa91a0d119e37f8a5714d22b8c0c381cb11290d8e5708d41191635246a884b507223e4a083c05f0dfe3e8401280350066027428e859715b6041c5708d491a7a015424786d71e523e1c2bb837708d63fca083c05f013a165c019891d1f420354083889514b228140c38eb71909041e0e5891a80bf0094027810702de0a3c14c81bb006a001c019809d007e119c02f8d2519da344462c83631a31119e1a990ba80bf009401a805f1aa237146838c771b160d8e1a88e2a80bf1bfc7d08025006a0d5c382824b00aa1bdc0d88a4f06c6017c1a8846686c735241a88d3c86af13047ed83570259041e14780250532013c0dd804d006a001c019809d020e05c401f86c906c6354469e8d111916352462e835120e50d8e01983630eba329464e8c872032324a3aec54f0daa092c2bd879f0eba1e8c83f8dc48ebb349469690171a311b261a9844086c702741a484410d920d4466d8363018e32fa37bcc9d06a2324a364cce306c6031c664454f80aa42442a741078d92352462e80251916013c68880350066027437b9073020e354237bc34906a2110469e46c9804a0a3c14c804f037600cc08388871239192e798867e88830e1c7a74107851e009414c804f0376027401fc51d09a2165c2bb4033813a053401986570c9612a40128007020e04841048ab7009611040b0803f199111060198657156e009402584408c97192c6a4815f19dd192e0b0815b19fd11060198cd71a92057c67784a9004a001c3d280c71969041e6b481611a7100ce0a681070066132424e85a10a1a192c6b241078066053424e85a1020d00ce220814d0cae0094025804d0d9200cc0298b0f004a00d4326815518ba322c0d88059200e3502326c7cd1a211106220828f099a105c263869d0c9a195c364859f05f61aea326c657099a197c3644441829a173c0a6849d0c9a009400381210026195c07a8299051e0a5420e824708821b240a281c10a3a121c2e985b88d9334540aa8d388883053424e84408c9b053419a84cd0c9a173c60f464d866a05343268cef14aa13342e7c49d0b9d1936266849d029a056c69c85cf8cbe11022cdc299051e070481143359c223444677815118350c3e310824c83371b242e7413987222b92083c64d1fed029e048821a813b02740538dc106ca36ca053cc3b013a029c6cf83591b65029e37b803d0972029c6c38023091e02741a48c0101a231cc65090911f261b5c36a824b071e0e341c88f290af63e143cf8dd1203a3e1c52e84f109de30ac21683c3074618c439a87ad027234a42c681070096339c731878b00dd04e63ca858c825300f401180551f261b5c36a838f071a3ca47c2875d14b9029e04e835f1b65027665080a71a5202741878d87004a001c14c8287051e0a540948ce7009a30ec6cf834f1b8236cc7cd8eed199a375409c8d030336086c0fc8d4d037606944478ab482733e6c14c828702720664824413985320a1c14a81690332085c09141299876009400380c70f8e3332053c09d061e361c012804f0096367c61d8ce7069e37046038db2813b0c3c6c38025006a001c14c828701aa166c61d8129009e012c6508d9f19ce0c046a6819918e6007484880590dae1b547c283350272029c42e8a23013a1b0a19aca532092223a053c301006a04e409a80a70d861194801889e814f029c0548aff00d60cd2094cca11a5230ec2cd80250252339c0268d9f098a3534639877b0f2904a66948c3b0b36009401a8d4d18e6069400e909100b204a436a459b98761bdc2cd8dc08def05846a6459b804a001c0a68299050e35340cc815b20a2340a187c0251a9a30940258c3b19ce0c3c0b0815b1b82302c681430f804a309461d80231a9a32840278d9f0dee00d402a86d70daa3d2c7c28fa91ba20c3c22f84b91b82166c7b08d03111e3e0a187c025184a013c6cf8ca10dee30ec011803500aa1b547c28fa91ba2092c3cf830f0842104456e8c2b8afe166c7b98dc0984b353437b8025006a34a461d802302aa30946cf84c5209d30966a68d291876055401186f7004a00d40268ca119ce069402a86d502520164639407580ea1e5237bcc3b06a20d340118dc11b3e36cc6128d03093600940098007181e34a46818151009a339c65080351a9a0694639805920b204a437b4c25894635b40b4906a982f018437186d898270d347d34c0f81ae036407b804f00311be637c8f82980f3e6c6034c0b9ada410c603c0c71999118e0a88054825303c4372857b025a04a40368463014e0012601c44b01c522260168888965b122c0ac84ee961f35440aa8d2c95cf3ba41754ae19a920d3c6a04abb809e418255bcab71a2205846924ab782aa05646a44959889641947728f78912b2b846374857803a215a019c0110026131c0194511893a00440098295083a131c28848798a16132c20b841d043a191432e83e48f6f0b9407647559e9e1bf61c381988cb327e40358a568caf035407682fb183d181630783e08a9f035c00f86ff2112313a24acf231f0d119e637818719fd017e02f8c648883167c28643438842105c208841d18ce061c7e541e18a3a3fa202fc18719ed000e001805e818b341c6b89043199d00fe0638ce28067127414a841d0a3a40ac24386590c9a16e2012c03f018a) (ReplayFast.packedGroup 6 0x852096c2a5210904a61e28732820f183411f410385c63f4a068c22f04ea08b2062c03b208d02f61eb86288153147404ec4d10ae501c634086b280c712dc31984f080bf0cdc096403f870e152a019c04900c5004632b809d00be168404e80a9002200fc02f80bd006613341a4849d0bcd00ce04e805f00220d240198103004900ce04e80a9002200fc02f80bd018a034403881a70065031668e834d0cc6346205ec1070e9900ce008803f013a017c054810701a201c401980bd0b4203141a68d1d00763f6c38086e10692077c1bb8c970cba319c2b38513068605a420940c59af600f468c8e650e0a1d641b08d7b007a0d24649839106760f0c78d40719b460d346c586631b6d00fe02f8011004a013404e849d09960d242d0887880230344054809d00be1274019829901ae0a3c06c85a1017a004418484cb181e0d6c0dd850b007e221c4508019006a013414782990376221c44f88a3052a015436b86d50af61b94038835718b2321c66981290cbe090c57f40718842105c208841d18ee34b47a883d519d1004620b80710822108420e809d00be02a40838d7b18ce034405e8033004a00d402a86d71e960fa47e586d50dca15ec17f8299051e325c00880591b4607041ab81a91a3a01b40b2804b10ca40bc66f407180be01c400e801f0dfe313c8218c60817b041c05e4071813a017c05480710023131c28e859305320a3c7c080250022127426380130a3a121c2c98295083a031481581670b72174c2e882f71f4215320b3c011093a131c009851d090e164c316412980b20c8a062c4c70b261474094802480e3059c01e803300aa1b542bd86d7004a0c04068805f0842105c208841d0672012c1c7845f08ca12fc63b8f5119d2392c02c86c300e203121c7cf93071e0d946db438f87220d9464d4361897e13146964167813a017c0128103007a00cc02a86d50af60344054849d0b42041c19c84cd1ec20cac287816714d50ce6195864d110e3992081c0110026127428e8593098e121c2858573052a1074303907d0b71034602f80d106ca3512068c09d00be02a40838d3d004603446a08103007a00cc01280550daa35147c285111aa23ea464541df8b420e7a083c3612175040e1a4834d02050346012804d19ae02a406b80c7012232d2054c0070049018e26287ca80bf017c05480d11b36325c6a0803318ce02740ef90910daa15ec7ba8d1d0dae1b8400e80590952009401a8011000e004c14a841d00c6319c64b8033013a368c0ef9073020e1f320efc34906a211046bd41078b0a06a404e84a90066424436c871d03be061408f81631ac1034604e80a90952017c0128035000e00cc083834f0972119c068801d00aa3e4c36b86d504961b847c2879f071e322c64d8339194a198c3ab43398096320c2ab8338871f0094025809d095200440038013052a107402c8391067233a4031c51d09a6165c7cf85770ae604d4090811f030a018c1bb854b21f21a5c2dc4339897200d419c83c3024a02743c58a5f071e153c6db84991b79153e0928a5f000e02743318d8b1b2612662cb9012871f049452f84b9013a12a4003801300660a5420e848f1ee63f142bf8631071e058c090820b093216e438f8de08933398c2cd438f8afe220a068c4b9069e00cc04e80d117f6312c24c86d70daa3ca47c28fa706720e341c78c6b0cc602f43b08c648933153c6304467804a001c04e8467017a00743318c6a88cf009402884b9069e00d401980d500aa1b542bd8f8506720f0c2338499190d119e1a784b9004a00d401980550daa3e1419c83c304961e7c2bd86d71e520a3c14c81bb00a2001c06a8fa908ce344424cc7bf1f31119e019834f013a3dd43e6851d0b2e15dc52f90151a62348434086630a9634641b1c377027b123c7c34107804a00d40038033013a35246378c9d003a1d7402a86d50af6041c671804b1a4a13143ca4107813a352464e8c6f004a001c3ae84611b8a00d4019801d00aa1b547c280a900be02643c580511b9a134c083819f0a3a1a5c2ca8574820f0274003875d08c23714269851d006a12a40838185023e165c094c1350aed041e04e801d0066015436a86d91f0a1c743c581df1b9a15fc80940a980be009401a8033013a0a6414780d51f421bfc23380550dae1b547a58f85027a0c04083819f037604fc0e0804b026a04a46a48cff18de327467180ef1c96061c02c86c308be27e4054833882530c04012803500661bfc02a86d50dca3e147d084b9067204a46428c5519a2016403680a90156219c0024129804a00d401980550daa3e1425c833906021b9436b80ef0252322c62e8cd700b21b0c054806c8253124401984b9013a03447158bfb189604a456c413d9b3635041a1878919f1041e012810702de04f401a80330dfe027402f846700aa1b547c284990cb21bdc3bc83631c56161463b46599102027224cc02502de04f4025803500661bfc04e805f08ce015436a8f850dae3d2c0088d4919fe31bc64e8ce31d32392c230878b1b0612646e28dcd0f263722233c025000e1d741a48d9b06a21bea083c6ff1f42017c01280070066027406a810706c6119c3ae8343192e1964527475d869e0d346d786631b05119e019805f0dfe041c1b18421082e3e8401280350822107402a86d51f0a119c48e875d0dee3f2a3aec025006a1bfc02a86d71e96)) (q (ReplayFast.packedGroup 6 0x33b61678cec9adb04cc16c8f909ad304cc16c85148fd30b0c3f44d65875616e26b0c1e52209336e16f847b090215cc66d4d5d8906005c0f946f19dc61bc26acc5cb085e023478c4d558886111c5e74d51854235126a6c08d13a13526154864c9a4b03d407b816c97eb09f40f18d2497af2f5c5fa8b3697af2f5c59a8b298aba2ca25ebc55f17ad34760528d1c9a8b0b0c1754d41857a0b0c5c44d3d813217a42ab8f08980f0b746034d398b8e07fa61fc4cb090d2fd661f8bf49a2316ec6884c8785b6321a69ac133045e06fc65ac293196934c628481709a5b0b6409982551a5a1bcc3f3835721ca17a42ab87d49a5b0954167844b01c20264694cd29045d348616387291a4134a614983429a4b091409281b29a4306ec09282269a3b0b242fd8fb30675346611c81ba9a2b3b8c20682930de1344607e81fc81570b1c0554d0fa1d242bc34e4d0b859242aa683c49f0bbd340e0ae815b1c012fe66818bf90be62fb2681c5ef0bf62faa67fc2c3215533f615181908d2715bc349449b89a615ca082c49b020933e615a87930d1133de7bd8ccc99e70ad400690f919df085c01682149807112c16780e091df0b3c60148ed91de23b42ae88d099d31394674908499db0bac77485f899d317048004bc58a622f12673c4a3093e08620e2c1750389338e2ab81be99bf11f423a862a894b12942a647e98fd21a5265ac6971969336e07c80f70379335e09f81be99a71ec42c54cd1889a1a72667c15f1be133361098ca1023d3326254854c998b04dc0df4cc183ce17642e9862c8c0719d43014cbf8d2e0a7c65ac1b7048902ce05980ad003132c624a8caf809606ea3a6c6730e9912560e081bb09a60522082c495020932b62f9906685db0a8c1764ca98dde1ba40654ca58b76020c1de4c2b85b630aa56ec5bb15b9103622582cf1dce3b8c2064ca1842612b410b465783ce195a64ec1770d211e4e10a84a90f25326e1559084992f060c14f4c938fce1bcc17b4221859a1c3c1104c8f889e03a2645c611048d032637480c8990f113c05b80e88d2315843484c8588a23be2625c4c71895025e2228096990716a40cd4c7398e6395c7358df898e731cc0ac815f1c9931fe1498205032931de0a18e66960f0b145834c739bce054c6f54c6f88f211fc2b94c6b89ca39f2633c4cd0a1931960b081551cdd31861d386090ba61e8a62ec6f718b3192435e4419859e112c20c90e498ab079c1214c538bba0852627cf8d0a1a312e264869c95bf155c56f4c47875a108a621c2cd21512f5e2b28bd6987f15845ec420384060a7a61dc1e70c22091208ac11502cd1c561708714986f110c2ba4c3185be3bca615c617016e091a612c0a1045517e62258f788bef17dc2fc8c1f8d823f5a60dd0e91e5a050c02583e698270af4175414b88a20b8c0a54c0f83d201dc1094c0b854a19f2603c6210d39300609281be97f717a41ab4b2d888e2712587c2a312912c1e2f790d495ff0acc843821295cb04240cb47158ae215bc38a4ae38a82065a570c4e30c752b7e2f4869c956b049c55a4add81fa085256cc2e10ae206f426b86f6956f1a0410b4ab59cce417473e4a6b8aae17a437b4a69888e426a52fc13304891fa633687e894b33f641f34a579ffe0f9a20ccee501c110361ab8ecb01c10e2620684190711295607d8778949f05e4511c2e10ada0702378c6f121c927e633a817d053d23ae15981150bb20852110c2210365228e2dd8218914313740b8489f8a5605dc0c848958b76146a447c505110f04240b6488382ea0652440c0d703d23bca43cc3db07e1219e2e0904090cb258c093892e90bb18cc0cd41478096051a3e6c5dd042d1f2e1608ae705ed1f1e28e81948297052c02580e88f7f029406547bd824e399a3ddc293050a0a643bb47ad85260a1410a47a5870e0d9a3d1c1eb0b71066e0cd80288f27085410b802d023d1e2e47588ed090d1e262958ade8ef710c44db431b8c1e0c6a3bcc1e900311c561598ef31e0e07ac24346919eee0b2c38a43738c3e1a421b8c135037d060e1b8837303051dde7839035053d1d5e15f87568ec3026409280d08ebb04240b74757857a2c1a3a6c1eb053d1c06237846b0c551bfe025814a8df709f40d946f788a20b8c34e46938ae2121a348c61b090d19b63a182ea8cb315bc291465785b60a7a055c0ab088a03820efc2b30212077c10d464d8a524372088c11102e518b6243860b0282091230ac1e70a3516fe2df87908c17182c30a84868c1b078c10b460783ce41122f3c10902e515a62b4856b090d174633587bc80e3194c038459b89762cb22c9c2a5220d15d616690c080c71234031454f807a304a06fc44501bd146e15990a48a23057c3bc40418082401224cc66d0a350e9618283a488cf19b43bb436f86060dba1abc44b06ad0cee164833a88cb00ac83d445f80923992210c4ad221101e621790c8805300a403c441382ae3dd2200c3090f75011e023878a87d33ac43198eae87ab00c48244345809e0d12091c03102450e3e8628f6905e10d86214845886b710f485a4357859e1a4a1a1c1331f7d0cee2219068867310f422b433781423b52191cc6d18d6108a04bc09701c1088677186950d221004110873085ef111405180e0852b0b24787423f88ae3da4349422f85b23b22116cf6f08b1077e1498283021206520b3c2b3210e) (ReplayFast.packedGroup 6 0x1344095475b9f92136c3648dd28983161c2cd412b9f9203140cf867109b616742bc4075806605a46a58c391a4e04ac03a8fc9096613043828795193d130601d84c080eb2c0c095803302d230e4693803b1a96053433a829b052219c46c280230376327c2be84b300e91b763ad86dd1f012c0e095803302d230e40a68b029613008c7c04b039a4e00ec6a58dc71fb61c14260c24b1eea31c2200c2fb1f6d04ae58b803302d2349c6a5814d05360a441a48da31b0a3ecc6d88f5b037a371c0d38d2709820bfc1488671052e0d042008ce5049a373c1128b0b161a2c0c2f585630aba04ac58484930b46370a7adc67505360a4433884d1037615f26d1c34900e530fe3318198962f00cc0b486611b612c5614d82890d920662454c6730ce2189431383c3043e3d6c3d348a78cea19cc1848c3e914b19d420f829d082a103c6ca8d7d061216ca265c4cb02e113e633786310c66368c6ba40338066357c7e488a11ad613f427c8fd08a0f19bc33884ff8c621aca019c17118423fac6b1834d1a2e053414d82910ce203d42518d3b0a0e13e427f84c7037a35cc0d38033162e157458a45079a76345c0a68675053619cc1488671090e3fc40de8d73034e00cc45488a50aba141c4534ff18b3219c46374feb8cea19cc07a8309114235ac2518c3e813b19d4338809c9fd336646c08db909a23f22317c3d70c5d3f861a783511af93f5e245858109d93f4e6d8834f18693f4633786710d653f3e61a8d99069a36027e5c5bb0a4a19e27e4c6750ce603d418384af090d3f0633a86711a2e357c25d90171ee635cc2bf809c9f7b374c80b8d889f7312e425d8d1e8067069c0194fb39b3a36141a68c389f4b123c2468d909f4314a47754f9f891e0d2c7e24f9d8c7e3f0202fc4bb00bd34661498d189f370ce47c6cf6f182510c6161842b08613e0e2af85d0993b01ac64e4ef3855614ac77547158ce21c526e0c43f085643c2381c2d91b811b8e01184932039159e1598ef313f215da020c0410ace1b8c3814f75803a3dd2231c02108c53e0601d8f7582aa01523d3c4c51f4914ce1bd80270f4e14ca7b5c43d21ea432a7b4c0ff1ca53d8e7018e7f02b6396a7afc0a1058e371268ec1e51a393d360eb82ec9e9710f41528f49858619b61dc845888630a9419c83b98cda1e321bcc5c1086219a41d184391eda1e043c185af0fa20ee433e867904e20de439a4f3b854a075c29590b705d93ce62eb8ec09e6f1634791c7b10f0d3c661758f0f9b261d02784cf6908b5148e29b85229dfb0a841754e8b80d64272743c43908ad1a4603586908edb01e42e5876c81cb0b3c0724d65859a08fa61dce8b06a20d3c7434a6984a630ea447c25f111d01c62d180708cb3060432c477b88561dea14cc2cd14d107c60f88d64850f0a640088525050e0662778c2b3214d3bb615390d69dd710ac3254ed59cd205647484ecf9ef22a3a08ac49f022936ae16182bf057a2c326d3cdab1b4e39a2258c2ab0cf9046608c84b09d9b10f421f8a069d93433c49f4a43887a10fc21c8a429d4b0b0417b4e8f80963eea6fec4d9090d37ee6fd834b1bf93a2e745834d1d1d3a7e74f834d1d4937fe6ff8e7a9cd73994725ce051cd638226fcce4b1c12055c6f74df39bf237cc1a58df49d830ad43444ebb887a432a75cc43d05863dc275bc45b1d5f3dbc177407b80f60242739c0f51ce53aae0ac8d129d330b0c2e84db79b6e34ea749c0530199195e06a86569b6f30840b08d6a98cb31946db4e659cca3aec1a68ebe9ce703e40ca4e6f9cca3814735c34b1c0d39961a783511d71398e21484271635154e25485529caf14940084dff9bfe05847554c6d9b3231b461a8db510ae36c2726c49f09460852725c15502c239c2716c25b0d6d2e762158427173938ae151894c9c2338fc75882251cd937ae21484271365379e2f7898a9bc3109c4954c7f856631fa463c429084e231a6eec2b521f21a2211fc43d047d31966328ddd02ae37b26eecc651c01376e1658dc49bab03d46ea4dd98856109c4eb4dd581ee05aa6e8c2b32119373615282ea9b930a8c152894e9b8b10fc87780e09b830dcc34e4dbd8ce2079c814415f9b7a3f840a9815f1bd936f672c8e6f02a23802255c4ab0bb936de7338df102b239f26d9c5c11f1128ce215842914652e5e2158429172d1de67838779053d36be77882ee9b5706a40d28e729b4f06c47494da388ee11ac2ee4c5381ea03ec242847318a5367e09682a51df92f062158429084e2f026cdc43f058243c2650c2170b5a1f3665087cc9b2f38f46fb80c71c61364e39b845a9abb0b2c0698d5c9b1f0b2c17b4d8b838e05dc0d94d8781fe07547164d5d9dce1ca439880dd0356089a118c29f046206ea2d8cd5d0b612f8e25685de96c32d845f18b6896c3170c5b04d8384b204cc0ce822e8453049c37d82289a43034c4884d1581423482649c04b1e71309616c8d1496c317045b041ff854207fa095c0f1201204aa5f9c2a50cfd2f1e0d082268b6713542d94bc5811a0ef2579c5f90bde1bbc39681e518492bbe1678c93215107de3e8867b03231c2c35f81f703211e263c48bc715e614b45f9478995de14a43c44aef978a2bba2d8c5b10d2535fe15b829e91071cc407e88829af712a42a54d778a7215141b94d718c221a725f1c5c717c504360868547032d16de2db83a903e5))) (q (q (ReplayFast.packedGroup 6 0x68431984f90256119c6dd41a1882a0c2407a840f0cea107c14e84af0b6600c41ea84671b7d059631886730ce2360405481a11b2902a631886331abe04ac6c8403380e600c46c080a91b2200cc68d8fff009e0d1410f8f9507860f5c6c68d95096a05942d4879c8067049425d803b1eb636340b287970af604bc10f8341006633741128d9482cb13b42c28d3e81530db46af4071806a0d24338848b00e636047d280711b1101d601a8349015100d603a835101ea00d42608c190ce619d4184848709a21054207841f053a16cc6248c3500620a4414b8341182209341128c4118320a6c14881bd183a055c0b2403580ea0d441a484ad0952123c17f8291052e415401a804d009e304460c8c35187a311460484bb1eb6310428b81b108d231241af8243006511a607885a9044a11a4383813080eb110403a8c38888303d425188a680eb0d24018829b052236c46b5835f1b9e0d0467280751ffe349c1128f5b1b8e352c0de815502cb069c531407586be0a4414b8fd9049900ce339867109aa18ba018c03300620d247ec85bc806300c401981631ac600cc0b18d3b00661364279844102c605342f2864f0066059403a464f809e336401c8b0d202e35cc38c8d668bcb3d146b344f389e600cc0b18d5e89e700c4019816301ea13ca2dec0310066058c6b144f3895e358c260c6750ce60c246fe44418066058c61041238b3a15ca018c03302c600c461040958cea19bc2a58377180a009c09e40018a4e00043c8403180660594018807582c635aa018c03300ea00c40b18d3b1ace198c63188571add01d61a784b9007a00cc0b1814d1abe2c347cf803f9ee618c42bf8fd0806705340198075007e30640918d1b06a20ec47dc8d1f1a46110469b864f09821e647948094898319bc3388f730afe1aca04ac03f00ea30640918d1b06a200cc0a68d2306da34cc04a879e8883348c1b68d3306a2018c3cc87971e523e14014804719663354209c02d21150ec61a88d2306da34cc1af8d3700c61e643cf8f29012b092c04a435f8ce619c432781a0812b008c0148cb3005a082404a80771c3e3352091c03f00660a6c144835f1a3e1b240cc8b0902450d7e01f80751a263064691835f0882316c42b8d2a815301cc613403f80ea02a460e803f0f2e15ec2098c08817b0d2c014403f806602a43378671017a309c01f8631186a38b42de412b8ce619bc3ad403f815202f461384af00ea12ec0a686750cde04ac7ee84f3187a15fc01f412b815202f46138c1d00ea12ec0a68349076213b4245812a8763161c095c441187902f601980a9183a01d425d814d091e02f4622812b1f3e13b461685851eb63102095cc350ce619c43188633189204ac1a58c2d034313541eb862482570534339866f0ce23dcc80b857f18821ad412a8f10817b02a4019836d186902a60198b0300ea04ac2bd879701520d3c0a68033017a0684382824b00763dd47d283b100c631f21d8c075025615ec3cb814d01520d3c25d84ef0afe3f14318803b006606841d8870504963dd42608c81099e31e2260c6750ce215cc4548de283430d3c25d8b03034102f603a80a9069e04ac2bd8797097600cc0a685e5017a06865858d56817b00cc03a812b0e0a092c2bd879701520d3c2f287590f4e0f0c01d8f750982107c20a840f083602f40d085bd064506863188fc9065601d401981690ce2094408487950c5218cc26d8adb00dd02f603a8033029a3f142468dbb0f2a16f2054c12b0af61e5c03a814d017a06846a384bb0ce236041a88f73202e13042bf8db91b3202a46da4353891e0d447f741a18cb601cc0d083531a85196e3648d98834301cc1a483530982368205ec033017a2c242de40bd80660db4095857b0f2e1c14125803b00ea12ec05e834906b2350c7ba8c68817b3e940a680bd06a213c431883f4817b3e940a6866f0ce234fc6be8d911eb636342c284ed0c6218cc6ca80bd04aa1ada095c03b00ea00cc0a6812b06a20d3c0d0865b1613097c12d8fb68cb7196c2de8d3e8cb73f6c2de8d7d1eb636322dec12308cf00c414d8289187d0db6339866f0416196c5f141a19a8e3f6c7f4412b80662c0c0a6803300ea04ac58b81a10f3e092c584814d006601d40958b17082632520d0cfa5029a00ec7ed84bb025e087c062819f098213bc278857f0c62119c03185bd00460bfc06281d10342053401d8fdb097604bc0788f810dae092c794813d06da3fba2dec6730ce236547888d8c88cf19c42bc8dde86db19bc33885c70b8216f43b4836d08ce1f845838ba504b62db258bc4bb007604bc10f86711a7e123c5818d57161a13c403186311ab6351c05e8b0b1a852c36011900e960719cc3378b16825701d4019814d0cea107c339829d082a103c33780f5060e12bc0958b03161a16cc6ad80631aae2c5e105865517c52c3658184bb1a862c2c2f28d56961719bc338848d09de3f142bf84fe8bcb12bc339866f04161792581c79f049632348488c5e8f2b082c63e475b84162f8a095c14d00763f6c03a84131f92329c2688c991f92053403a84bb082600ec7ed812b0f2e1e7c1258f75194e133c2688f85025e03140cf803302d20a6c14486710f4e15e42cb8c6d06be32040cc85f30bf6048c12f8bb28257053401d8fdb1f9200c403a803302d2130409584cf1ba6198c6dc412b898200ec7ed8fc90eb6) (ReplayFast.packedGroup 6 0x3e5c3d383c30fa618a46dc821f026215942b08be4808304ac6dd8d811b6200cc1ce8041198e02f461a412b8c8604aa020c57f091e19cc20a8671083600a40208f291a461e643d9863109d502f601980310cde06e41048dbb03ba2a8454c85cb14f101062bf83b71f1e055c6a34001806a0cac0008367036201042bf84c3006a00cc1b68225035e30e4622848f0c6613ac3cc87971e523e1405e8047181a104c60841af836206bc02081b1044a0db4261803500660c5c6e58ccb00521d1c7c28210862f008c01e836d098600cc24783230f321e7c794824b00aa00cc0b083170052355a18bc161196d0896019836d006a36147d284c30afe02a427587971f0a309c108ca5d078619841f84001836201042bf84c3006a00cc112836d000236140548fa509d61e5c7c283d7184d00061b684c300660d2c1c8848f0002104c1088c4506461e5c7c28316864715fc01984eb09de0584191431789860f5a108c48f0afe130c31983b709d61e5c7c283d7181900061c8848f0afe0d2c018836d09860c040198001027208446228c0d0c6640c40144211885a3fba000c48f006600c423584a9042200046228dd71a663fbc78e859a8003123c2d4863309d61e6479487b506a6407418b85cd000230f21c8c03506960db426180331b9630e41c8842d8e8e3e141ebca5d07860fba1c8c0330052104c665434b882a17a420d832b07d60fba191c6331aad08962f48035065600cc0188415083636c41f08c35044a33841e581dd153508966c080410afe00d46d881b1186a00cc01881dd082a0cac2f4841b07c2130c3388f7315462a6c3cb85fb0af63e6454282331a4507760b08d46836306c401a8d6a8363357c02080351b6e123c2bf84c3060200cc01886670ce23dcc3cc87971e523e145fe8c21004629742a78353027a0f241e2842d06d61cd43c08455156217d42d1859d1ade35cc43585170f2106a601e8e36808301046c0819b1abd01060908040833719847e841218cde19c417d86b8808304840cd8041006a00cc01885070ce219bc6db8a9f1f3e2a8c5508a9d0f3210ac21e8f290ba209ac7758fa10b0e06a20cdc03503363f443308d6b03363f443308041036219d4338849b1ae506c60cd8fd10cc218c40208d5f036235cc33885788363067c68b8c21018a05642bd87971f3d066e01a832b06cd04e60169080808304842f48557006a0cac02084db08d6130c0198415083604e46c083e1091e066c0d88db50b02077427587990f2e3ca47c2804719c2012c1198f53198e00a45818dba83bb18c431980711b7506c624780330cea107c20a840f0cde19c420d854b0646351c1bb80270b0a3e1c794879909fe13aa0cdcd670273048401a804108d619bc3388fd103361ae431886611f4a04e40d880311b6e24c20d8c581036104e61728035006600c433a866f0a9633240c283770ce236dc7e287990f363ca438e81a90b0a04e455941a9983a3f7c69f41398b0a07742b28aa4824300d46d881a91fa1010602081390242066e3298fd0824300c407a86730cea121c0068121006a066c112850703ea08241a585070066161465b8d3f1906355a1a5c66111e508966db88710b0a34ea0cdc5070062003409081f5006619d43378d851b9616a40cd8ccb041208946e1854b1b6e0e644344225806208946db8870827300d4254813903621604112c5831a9506c601a8dc30b0a353a09cc0350a0e12a424484c3006604e46e184eb0f2e3e147d48ca28273141c2568489008200d4019866f0ce204e435981a98cc235aa09cc51709860c0427587971f0a3ea441e86c10b5232aa020c4c30bd200d41958301006600c420a841b1b6236041f0848f008212a42568db51b76160428b85a90c6613ac3cc87970f223e1407888f1008e348c332821119c1010624780330cea107c3398415081e19bc338841b01ea121c0208db50a960c8c6a38377004e16147c388f711ca3ca42f690328083160428b87ef11ee23942f685f5183d00d62518225007a00d41b2839d0732068409c84fb0c8a36fc02086511b75010633886750ae636e46c08bff01ea19cc24386670cde010447a88f711b61e2c46488d3085e1a341d7845306d640ea020c4bf060200cc33780410aba15647d388d5119a1fac3a985c90b7d04e601a839d1fa101c6339866f0bb901063378671119623ec2948db4806b00c4251807105220a6c0e08033006a317c63c8c4d03520e4458940358062128c03882910536070411280330cea107c3398289082a103c20d80f5006a0664828800d000e121c3a784b30272354c7a88d8d0e96374a01ac01d0062128c0388291053607040198675083e1054207866f083616840d0803519923d841bb84b3030a04e46a98d2f1ea2055402041398696344c6468059036204e21a5c461191205540d38a66844b00c42d282250a260d9461a42258cba30d20d0c6750cde16842a54071898e1b6a019c07100660d240398fcf00eb19bc338865d0b4a1aca038c07500663ecc6ce80711fa505967f08c2d0696309a03ac033069200c414d828900ea3f3c3aa83d480eb01d41a7834b00e2309a03ac033185a0d446be80718062119c1ea40358b42143a019c075006a11040198d8500622c541ea4033806a0d240388165006605840ac81a11fb2346a0d0c0f5095e13046894165806218c40b283d51f92)) (q (ReplayFast.packedGroup 6 0x191470783cb079223447b680c90f0900f6098830706120d2423c84711cde381c7068e09092e142c01e88e311b20ebc02d88cf08760cbc34588e3084e1fb43188307061239bc7048c2f18660bf43228f6d0d4e1a7c70787810f06230c47385a90bfa1cd43e882a50a3219fa02dc8e911ca11fc23c88cf0ae6039a01ec47108f20d2418383091cde382428586311c1a381c6178c33026211fc186813906ee00f470783e107ce10dc226844f013215cc70588ed00b6233446d855d11c1016e2d484c3092e0ebc1d9805b11a60e2c81d8f6c80b70bf402d87f10bfa156c46b405b85fa15742ac8f6d0fd6217c3b487811dce1cd4072805b06dd00f618383091cde38241a4847108f200f209cc349073d04c61838e0481cf1574705409d902a04bc429843d084a02740738457109a1e0477188271a161aac42140e7902a005c00980c10176039c0978853059210f404c8425001a0fb42e884571ef620b440f85570f021e0c3c28ee30fa21ba441380791d260a6440787fb1012097c79a81c110060a4c14290a1096104be353869f103a21341528f8d08b504ae41d800d1ef602642128411081e11c409587810f063b9c77187650fa201e44078253025e039c05b883308720e8c1e785e9104e3d6409888530532202477a81331006047c45184b08263079c208840f08f21a9437b88430ace00cc401412f90761fdc076843f01c21a9c16788528257115c02f843f016e1fda04ec42508160c2400b8013061a030440a83e1013a17a442982c9047d048e7b380ca8237079c15990c281e307447ab409d86120c343024063839e3bfa02fc457087610e4467404f9d2e0f2c71e40418a3a147c0e0403d8c8a142a010c03d00421be201acc3b1be500ce155852b085619fa018c031155e2fc42738bb0806300c455684e3153900c627284e9175d0006018800107aa423c14d82890df9000e69d81571a2d00060008035000630e42208c2c800700d40018001006600c40208d7d1b3a0bfc24984a300be410c5818cc31b5200a43a3804f0b4a197c286404f8966131c26484cd1b4a36b468f85170b5203c43604041888200d46b58035008211046a580631b8e00cc018829b0522013c69381bd034e299c1ac8db0808311046a58db702aa013c6934035800200d40208d7d1b1a018e2ce809c808300d402086750ce2046c0318c40823700046164041806a00040208da500be36642ce819a80bf00046b14041806a000c245803300620104581805f1bbe046c2bf81208237008c17f848b0cde19c408d8d2f01e212ec0ac803b0b361e643cb8db91e5215ec1ac835f0dc604f40978aa11546378c2e085270bed046e7ff821f046a378c25b86330b5213ac3cb8db90f720d6430083c30689017e33a867109a215f42b9819f0afe013c02f81611d55017e01983b10076017a020c03500820d6401f8d72808300d433a867100c636e201ac0351a760104001858102361e5c2bd8033183a013c6898159162d046e0018033183a013c2cd8d12808300046a14035806a12d40018581091600cc0208c2702c213bc3cb857b012a346c0278d5e812b069c062404f8062105420d84d91ffe013c3b782351e7e3ccc1ac83e48083000c24580330a6601046028033091614cc2928161202e1e64794803300620a6c1448199084231f40148c510412046a020c0030066122c2998c62806b000c2458001006635f42998c688007000401a8d7d1b4230b46348027024636746a180330cea19c40b08003202e36942cb8041012a0ddc68f813d0bfe3e0204ac5970935000e634802700661e643cf8f290dc2092c04a8055030a000a091cd43095200cc0d085a1185a048c68f83991ec1048e33a867102aa00ec7c086d50af63f6c3d08da4806b00cc33a867301ea0c2422080351b0a370c2548c710982121c6a580271a4e12cc2688dc7034e30e4054c155007641c47c040358cea19c401a806389a2048a01fcfd91eb500d607a803f00c61304254803480c701146898159183901160ab8161183100fe03180450152353c01f8f1d012902a633a866f0152374c664839b025502a601990170f323ca404a8033006236d41ac8924812b00cc01890df0256006c1b14063800200cc07a8d891b1a34fc25484c1114a346c05487490076309a022c309006619d420f829d082a103c07a8045007e3ef480b84a9098216cc7e08de31606018c6ef403f891e00cc6a984b5007e13c2022c0330f323ca40228d4f18be009c09e83770b460102022c7970af60c2433a841f053a105420780f5012a374c25484c10b6634bc6f1804519d60d046dc40958f323ca42478033006216140988a9f06b236d42548041012a0ddc0118f8682630a6c14485a3033104ae33a866f0aa501c633a829b052219c42b9857909a606ea020c6750cde35ea01acc3d02c2353a000c0411ace01c40958041000200d401981310c8e35e2098c48d097219bc33886b30afe36dc277879f0496357c0d48c20825700d40208d6a80e300040958dbf1b7612b431e8070825701046ba84ad00820004339866f1af219042ee4041808202f63308400809319cc33884d7046a189a020c001006a0cac01980310ce61054338841b1b6236046df84b9025636ec02086490092331c09c846b0c4a3eb43134049865619cc20d8671082a1ecc691804900520edc3a3857b1f0a) (ReplayFast.packedGroup 6 0x3b7a05ec489024a02f4000829b051219bc33882fb024210042d1825904be06540618bb516fa2e3c5a682a5014a3582061c3e10586030c17587390e823b8c39b833b08b62dea1f0cb411a3a2dba05ec049082a19bc338841b017a0f845d68bab05f62e2c2188ba8891319c4238815d00923f6423f8479154619bc550848385f62a742188a9088ff02f461a447982ba00041a7816519f636646d684410cc2066c23485a31b523684319818914b50576000815d02c23052024c649009111c620086611a8d11a6339866f0955119e0008491091a34320c5c15d029e349a0c3c001030e062c68241878312061c63a40a9803a02a2220c00105360a240c9442d817a36c20c5c18b18ad10964fe8aa314ce04f454b43c98002344c678815118390ee62d2812086bf0d7c1dc8b310aba2cca1dcc5650ac22fba1afcbd5164e157c5e84353850e3bd21a6c2d719a10d06149828504250cfe00684a90e3d0c8e004833e861b252429689e48613074c177413d85323b947bb409d8ca63c02037c5ed2195017e161843d08560ee201ec2df1e69004e215835e801b209c02f839d103e00343378013004a017c1ce803d07de01bc19180ed089e3be4643839b107610ec463845506821e04771835306120c3442990cb0bd202741f5400d909a20ec02f835308760e6c46384550f060d043e887811dc60a9433f8525027a0f240068f0505023cd209ec83b06a6231c21d84550f061f44152878d0e86351409e434b85863732183c2cd044b15942e8405f9076089402f806f001a0c2418380ed0dee17a422d87850d9a0d341a5836709ba18e4423422580de089440e438b85be07021b7c2a305d5089641d836f04490d06037881c844b214c16185d1104e1574421406f868201bc41d842b08522084112884c868320ec075834101d61fdc41d84590f023b9c037800d1f6a0e2a207c2d1081d10861278f58882710f42ba4411859a3e0a108c2d30a29069e282817080df20ec037835304220e6c4638803104211543c187d1219e1abc426406f90760dbc208805f0646200c40f845b07321e0c03787d1034e1a8c426441181d620ec1b788530fee10f422c87811dc6210c8628826881f093c83b43ed859e0bda1f3c42b09610f5e17d8e7c87970bec0b943c990a60a644044211887a0f2a0d3c67f0556200a09cc29b034d04a67278e5302aa37a2006c83b001a08442ab88c702723a6409441398422231c0068557027104a610888c7001a10f42ab85d108b20b3c1e48129190e216a006c00d06a6214a1e5c43b11ad0f2616182c9117504a633585570f021e0c77187630d2a1a3c13c82c3117a230c45f836b02520e4a09cc1390ba10ec621e868e87230b242e842118736003209cc2cf0421005e1608f4c801b005c0068c6f0aae1a6c09c883b00be1af4219881d1006210c0378390827319c409c8ef88723075c18e432b87320fd2037c8430a5a208200bc0eb18de20ec3518dd90d361a5c353806f06120c341f8882d08b6211c3fb83eb0f0602643e88dc504d64214426400d98de20ec02f847f08f2003419580eb0aee05e435e86850d0e0662006c843027211fc23c83910aee20ec1cc8341118e11543c187d1076231bc338847f08f215dc17082b702f20a7c2388013001a06ec00b904d0325005e0bc8017090608bc77d81f2876311fc238854b1e3e0f2440e439198de20ec02f83f500dd0c7679b845a834f00040ca412f859e1742095c1651f6501be23f84790ae601bc41d803d002619c4095812f004a207c77c8399089a0e44426412f907604ac037803d084a207440f8827087611643c187d107320f24421412b907600f42ab8843103e209c1cc831d118e208426e82f10f0e1ec42c485250a5a200c15b812a80df00f40378399103d04ae23f8479034d01be637812b1076017c22d87870f62211c23884830bba11fc2a58843109a2084294806e82571a8c637406f8aae3b1c2c486970c6601ba02fc3b101d6207434f812f07620cac212805f0f1a1d0c3c187d1109a20b40d88079102a203c129812b04950f264268821054a1932095c013002e0304426812b105904be1d8845106120c3430783eb016e04bc40a43b9854a3dc21dbc2a118250ece2158f5e87631a9c0764391908620744198821054a10e47d0438b904e3ddc404436f884e20b21b6c6470ded0d8e0518dc486470d24191435f88ae0d6615283b8865703541954353873a1a941a6c323103d0d2e43c8102868b42643c14341887610fc42f432f9c9238f47238e2108c23852195c67119090c8e1fa803c846b08d474f8e00862f17a483b430b85421f2a0eec2ad03b90bf62eb829d856a085a125c1e705ba322a11acdfb069e0d4474d422586160c1c2a48f20842303ac3fb41dd83ce093c10b41b1854a304a0d7c1e7049e06a61688242834f3c142bb41a1859a17420acc2dd14d104f646590cf113104e60098024826305740a78e70809f013c74640e785a63e4202dc2dd1a6900f61838309007a39942d2805a81cb364c3ec405b81ca11c41838309007a399423c834900b5039601e8309060e3a8c1a68e9c80b7197c285403d807a169402d40c9889a108a02dc309060e392a01ec34908f20c24183803d1cde41f4704403d8612381c01e805b065a233202dce0d02620edc1a4847108f20c1c1848e6f1c12142c01e8e07065a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x74441f414f81ee03d4094814f02b637b2299c53f1ce5148e1298214837b03dc07c81bc849b0b64126451d8abe1062260c30f115d06f617081bc88630944260430f90920a9441b842b061e20bc3e58e870fe61e343a182eb057e141c402430f909220dc218884f054a03dc07d851d10220c3c16e86210fe6093416080990a4514764248837085614740d8452785ca40b228ec7410e6e1472291c43f0969147e7938e8689df194432a8d2487cf13bc13a8d5885eb10fc7bc42b98856302a077c0ef05ea2112077c0ef0b7637540018473090a18c415c85df04a220646e487ff1022304c39d87d110920f9c41b45118be618da0d4c0d503510ae600182b901d913fe67190e489e721f442a8959112d0ae6001881901aa03bc15c868303510ae628384fe82bf0a8c3ff40ef906e0ae407782b501f603d40af821a81df1444077850709e513fe3ff8805109e072417787391dc60a6441144f389fe116c3c6874305d60afc402430f85b603dc07d80b7061d0ae607780d505ea000c27982b903521ada279c0ef0a0e14446ea825109e6372417587410e6e2124215851d88ae10ec41141bd8ada06f2077c7f305ea03bc4224519887e145e215845682df109c7af40ef8a2203bc160800b002a03ec07a809104360ad44148d9f109103be28884ff01ee03d4442873d0d9a05bc26e863b01de2032288c003103114262f4863885eb000c17a88188a0f03dc07c82df03750bd617a800301d913fe15082a310f50bd63ff84ff1baa1a7c12c80f701ea0bd441b82a319b636ac17587391dc6201441f8413109d13fe6ea825f01aa000c15c81a90d7203dc07a82f58a0a05ba110c66b02ee157c11041a98ce20b8c783418b887e06261558fa080070bd4001415f8016005404841219cba3a0c0c48eb481df171c4144003866a19bc42483350316000c00a800b011e03ac23984850cde177c33882fb024222d445988b910b210ac16789591b8a22ac04c81a880070bec19a866f0ce21ac400180451a4a057c439887510da21bc061c43d1de5000e24084730cde1534001850901de03dc07a8863018634ea0c5c335051203ec07a818b09fe0974328821489ff0cd4144866f05f6314a1e4c0f70791062e27f818b066913fe12d8d2483171fe4022c0f701ea01146a58cf102a6344a022c0f701ea01140c58d0082bf03dc07a815e866b03e407d82f9053e0bec07a80f7066a13ee6ea87f889f313e447c88b70b8e237a27cc4f91162170445a41579ca2055c73041519be2054473344f98b86172c46e44f3857a0afc44d41a981ee03ec0d444f185820b0c43044ef89b601e2276c829011a2032275ce391cbd136e3ed87431df9136611682ee89ab15b434e44c182663d6206cc0d701b2440c00c44bf850e12fa0cdc1c1033606ea25fc2ad02f20b4c3a6833f1f6912ee25d83d7199e394a25dcd031cb205846f4415f82da057c43144b99ebe24f225acae701c112ae334842f0e65126e0c08522892f3ba47bb449383923e2a248c49f0e4d123e21c8f6c8917187430c802085d30a94174433f82f20cfa244c1791e6a0cfe0dd8f05067e064a243cca901c1120e7738f7688ff3a2c7bb4479899216d40104475898a1b7452e447180b2305c848419588ea094c0f3847708d60652234c3a308720f32233c5ad0c7a18aa006c00d0e05118e0068ddc8883003452a442d801a1de2212c00d1aed02ce00680b2882b00346604401801a1a4a1f0c00d0e290dce0068776852300343dd4223801a0dca083c00d020d066e006871e832b00343164165801a15a2095c00d0c1501de00691008093003487c403f801a3eaa010c00d090d006600680188007065401f80490042000c0b284dd00020a6c14482910cde19c414b86470ca6091410a816d037601dc68b8c911a7606945398a7114da29845318a6508560aa47cd407785360a440dd800109ba05b414b824500061ac403b8d170cde19c46bc8c911a76088c0d28a7314e229b4537842b0b0a174203bc001052e0a2410a866f0ce229d45468a8f15162a2469d82a90b0e01c6215843d0c95008602484dd007e00040b980710256051c26980770ce236dc551866f1542299c7ec8a970aca0a646d28d0918821f8424887d1153a008401985108257012426e803f000205cc6db807700e21054148867101d2109203bc071007e01240b28fd909ba0004144866f0ce20a5c6db8173025611040ca8653042a01dc35c819b14c229fc5408a7714a229ec1dcc1c900bd066e090839b0d8901de00082970512194c10a8647082a106c358819b00ee04820cdc66f0ce2298453e8a7f150229ec166842b1f0506561fa8164831b10bc3b64071831a167403840779eaa0fbc03b83ea831b0a6c14881c0830f1f3c7bf40758e86304a024c04900ea059601f8d668187030c60a800102b633d20aec6511a0d04860008cf51aea07e465e4095893a0252077c001030e33c462f818d1a9d030e0a78d16812b167c2a640499ad600fe1dc842d080201242388001077211fc0b780450c621954324866108ce030c23c8dbf1a4600fc25b8db90b0a3f5404a40c3809211c400083b902de011433786711542120c55140bd8076118a024c47f08e23f640ae8049000202f40b2834f0882366467d8dad0cc2066c23480ef092212dc2ce85a31b5236946d086330b5206247eb85171126) (ReplayFast.packedGroup 6 0x5ec05945159ef2262a11dc17905be035433884510d4a10842b68ad9053e14542da823b0c55141e2f3875d04a2052a27dc8811dea030227cc2ab0b4513ce1548fa089df095402d434588560d1428c44ed89ca164226dc4e50f924382260c40f1d1e0a42247cee317f5122e37686ef0d7e1cb45e3447b889211ea242c127039a399a23dc56100d63ddc367909e88030ad42928681080111ce16181d11db615d2221c1d11d6d01f603e844288c70b0c151829903923b6a083c10701e1112e8428f271ed911160e882bf1ee1110e02580c0884b159474c44158aba3a62137c1d104dd1026165806b1b81100610d80fd19f90ffe07e820087931bb43f08357180617a404c840e8783138c22e43bf813241da1ddc621081d0e5630b840e868f0d1c08143558c26182400a433582fe02ca187c2dd0c361a72182c3a70f4506d62b082cb03690c0e227802101d10c0626d8bf285ff14ac2c042d59ede06c2071cf092189031e21d877e802f20e41808839002e10f433583050606038c06380eb1035038e41c8017087a0b52063c2ff0fe9005e42880171036038c428801710360cd441c80c70fea10fc1874335907210ac071c6a31095005e41c8851018e1fd400b884101c61a844254301884e20aa071c43f0669005e42880c70fea20e421f830106062094071845b100e1e043c682e10ec61d0c1c980170aae3cd440040c7818e20c4075881b1072116c412878d0e860b8c1aa8841190e204c35081b110950d5641c843b06020c0c3c0878d0ec61d0c1c985570ac2321c40388131e6a0af47a68800861f19a4187433581a60c0c182866908561ccc3c18516861f0c1418182ff81a640f2063c0c710550b56182830308ae0b543c0827304e21cd2179c42b0a3e1d1216ac305060619b413c827b2079081e0eb82ee818f20e4103844305fe109c16a82f3018e308a179c20705aa109c22183c305e60fbc0638c2e85e7081c16a842708860c0417980c788ae0bfc18283010f021e0c3b285af079a031c1dd42f398520d54617416584a6059216ac427088619ac18283032079081e1038305060220e442887f50872123c3c08765079a0a7604c8102835302340d44207860a0c0c06984450146081c3ba8f250dea038413d8409084e20e2071c2cb01c506a62e381a88503312c28542638a922b92071c06b01c509361368cac8447079c61540e386020c0c224839501c5081e182830101460f320e3c2ad1f4506a61df83f90781055e0658ecb0c6d04c60988156832b16ec3e882b8831b0764177416583ce0a720afc079031a1f641ff87371ed904ae5b08b6717c2172c5fb411589fa0424770811502ce05f42e9801482530b6412a87d6820f1d0439b843d0a2d000e00184f281f7000c24540f980060652006c003001903de001846281eb000c21240b3800602ca077c0030829039e0018400814f000c11140778006041a024c00302c90116001812a8043000c03b40198006012200ac0030041002e00c8003802a002c094800301de053407c80450cbe09a41e480ed0cae0ad4126404581de03d400a80f718e5005600581290006057c073400b8252000c077814d04ce002c355824c801703bc0a6800b01ea04a400182670caa098c00a80fb008a0a0405340458252000c07680ef029a04a400182670cbe06a4022864904c6035437b8f07056a1ae20d4c44b0a0e04a400180ec825304a407740e781ce06a2001c0ef029a11ec00182af038e39cc2e78044838f0bcc19a40e781de074c07341a981de22740e380e682bf0b6488140ef8b5203b4187800b002a03bc35b847309f606a4103808e81df03543fc80ef01f203ec0af82d5096911ce076830f0b661fe40778473090a1adc0d482b30bbe13b427c8e32861f1fe407c80ef1df616a407a8193056e13040058015011e16cc27784ed061e38cc46285cb118116ce3fc80ef030a039a2d8c60f0ded16a607c80f51ffa000a2d1c52b0b4509be2b0806b04de366a2d1c42b0f5d120615e8f3a8897120423d8576829f3b8c773844b029e03822d0c42b1e6201e20a8c2b31b79053e85c8356825303dc07a8129029e054211ec4330d1107b611e8239053d02060f680808b37082c82b45978012001c0604047808e3f8c014436586ca3c6a2c0c2ab03ae36bc33f457d8b3a1ae2244c2b70cde0b640bc828703de12222bdc5491e0206e40cb456985ba32d220ac253082901be21e806e89ab0354618428b8516346224fc1cb19390a6e0e5829a88f303ec23c442185c21352148c2d10841092e129824a851b127c7ce4289851a0a4209cc28902710646153819084630b641184229858a08a22adc27517e9156607d85b0882b0b6420a4553854235822a7c2c715e514ce0058cf285370aac44f420d9f92083208ac49d02290a4614d829089e711347b2849b091509be15f83f707f60e5c38b876704de1e3a241c4830f0113c615b85490331057e15b853281cf057c07c80f51ffa057c0738e73056e0936187881881cf039c0af8819049a153c40244b58cde35fa126c53f061d039e126815f01ee039c40c424d82be03e407a830f056e064a0dec2e1053d057e001887f01de218c0ec81cd111a21dc283800310fe06f4278889710aa03dc07c815f112213cc16c81ba82bf154c445844b01ee03ec0af8ced096a21f404c86170499154e0af87ca8a9f)) (q (ReplayFast.packedGroup 6 0x1a223a4c2a30cd91d1e15e898e8e4f109c38c471f858219b238ec2a513791c66150866c8e0f14a45f9470585421fa22dec93712a217244ca4157868216ec0418156896f3ddc48c431583520c4618a83130b7900ae15385c7011a06a431b863b0402033c870802b06260c4425b83d28d371e343a187c4895709440848f5902761b2a183c30701d90d2e4d389a9087a24fc3bf8998860f0d2c25583070e0a2c8c34d8b19087611643c1878d0fa21d0c0d88b01163604b40af8b2104462be2382c34b09560c1c382843b13611c165e082bf08b21e343a18dcd13790d2e18384ab069514d64b490cf12710d2e29a870512ba10a421d84590f1a1d0c4b4834b12d51c1615f8707057e10a4212870513ed14d629a871712ba10a421d84590f1a1d0c64385468e2f372438ac2bf1e3114d629a895d057e1c1e4e58705854a3c62333c66713de1c0e0d8898e8ccf07440788ed3132514d6214843b08b2321c3c687430a6a151e4b481b112a914d6214843b08b21e343a182bf1dfa3adc31381d105d60a944bf893513de14d457244ab89560c1c2a3895b136226fc2b28deb1d31151e25583070a8e10a4333895d087611643c68743127225ac37cc2a31a89199e21486671286273415181c91d71199e15f84290876109422c878d0e8625440e482ec8a8f10a425583070df2199c4ae86ff139a10f47b584590bd21e343a18efd12e61aac4e48eb721ee07344c3892905b602dc2a346ff938e10444e646f9885212ac18386f90dfe1aac4b3896b21ee321c4aa46ff8a7e10a421d84590f1a1d0c21282bf1dfa260475b81cd15ca24da37cc429087611643c08ee30df21bf64b28cff12d51be621484251d6e07444f844ab89560c1c350895d1d6e07444e344ab89560c1c350895b1d6e07444dc44ab885210ec22c8c870f1a1d0c18384ab0df2255449c82a318251be625586a1060e172e75b84b383a207244a544ab885210ec22c8c870f1a1d0c18384b3095625541db8952895710a421d84590f02321c3c6874306d61a84337844f01aa3adc4aa8965182607641398271123a12ac39a44b3860e10ec21484590f1a1d0c3c0836b057e3bf43508eb7096607444bd44b3857e1a84337844f01aa3adc0e881cd0cda09cc1388735126212ae1d08ae51df605ec29c43af8ac21b82183c99b060e255a1bdc6a50876268c4d38ef3127d0c1e1bd84b313322e5c183843b06d61a9422a87830fa21d7c4d189a7133a193429482711f120df41d784aa86f7266c4cc895709660dec21d8b970aab11543c187d11d92269a1bdc43b09662e5c1bd84590f023b8c14c89a886f712cc35e86f90a6a321c2e5826506f514f64d389a521ce25ba1bdd08f0a7a155475a8e1706f63a822e5c2b30a6a0b8c2e544b39332255c25986ab09661a7c21489a3082226a2259c4b312ad1b7636e89a8896712cc214899b060f0c1c4d444b38d42266c4d18429087611643c387b10ac21b843c08763213e01a4033836b072612cc49f46e18a5a1b82259c10301321e1437482b70196205c066801f0966021c4ce44b38aea1d4c08182e3190e113c37f83c30dfa1bdc1cf84cb069212cc52e46fd8c323ec41ed8da689270a8c24946f98a6a065a37ad0f505311b8e1ce83f48dc3072c2c646dd930643dc4d246db98c2176400a46d199ce1432367c0990775190630b86408d9711dc2bb46c98876427a23bc17d0f8d0fae226869707d50a565158a2d145e0a5485540098012042c23b45398d0a14e476846c78c420a42064c67101911b162f4855707611b0e0f585cc89973fb4265464f889a301a320c6210d65107620e8966899719042bb441d92d21d144a941539fb2054a040c0b10101054e26581710c9e05aa098c1311caa39a40a98e908837107420d454b85a605e41578f1f095201042a540d781ae3d0a360c1090d6b1eb477d439581320e52254c1990952064a29dc1ef0a7516de21d84f28837106c2db829e8d3710ac2148b228d270e9c2db89f900291a3e15489a68d1b023422a81fb0da21e32345c06b20f1120e24182f08d07175c34182fc8d0f079c30b82d904a641dc10b868399de3dea1f0c44d0a7215141f080fb1ec919ce5608f7a8ccf0b0c15f8b2a81ef10cc07b46639e4e0bc232dc0e70005194e213899c8c9f128c285464b8aca266a321c2a1088919060be8198837b19c40bc81bc8c5f169463241f388d611bc23681f31ef918b605c80b1001518ae0cb819902c63eba2e5c199032e05ec08983028a7b14f45a48ba30b962e6a29ecfc7169617045a245358a6a14f407d85950ded189e0e682ee88ef07cc23b81488447094c111454784a241da29dc5470a7600521c4c38907c5186e2eb8f008c2b18f4324821684070004101405d816a008401f805c82bf02340af45b9874e16e2114c5ef0451184e09382268c1f10ac21d856108a63c8c77f460b8ada0c6a304c1091df6065c34087ac8c0b10343c045ff89ba0f2a2fec5c70c7501f603e81ba8bef0adc79545f5854225da2f2c5611f85177e21489b48b9b151429c80148b9309642eb861483ff171c04681fe8b5316a44b045bf93ba00cc4a345b3887e16ca2dec5810b4516d64ef8de713c516ce21d8a36888f111c3f441ef8ce607ba2d4c9e30532270a00bc0170d95001600b80048b47005c3b44591802e1e422c0c0170d8d15d600b86c28a3f) (ReplayFast.packedGroup 6 0x12f42d78723059e19ac069818b06d601942b187330b5608c4153827f01e6160400b87c10b460e943008313035108c64a687fd062a25120c5c9c9128600ac4e04189887e0b4c0bc84f8802308c400881170d4e062448c8913087a3e84779874f097e23fa0c4c6a7087e13cc0c58ee71ef21d5412b8c2513e206244a84755931e062449e44f3887e1a9c1698179097e14644f884f31301146621f84f98de2062a1fdc257081908c6358801083171e041b04011822e13e41fd818b04620044183c913060e23fa008c67105a610a428c8f5f0f061f4486790e7129624f449d85290c9e079c12782ad002232fa118c45b0f061f448738755055e05e425f84291ebe116c3c187d121ce1e1c3d887811dce19c4118897b12da016c294864f123e155c272858883171d6c4f68915031625323adc671085205e476b84590f023b9c4f689150a5213cc7bc801112fa071c4c844f98d520fee08b84f90eb60fea3b4c4290a323d7c3c087830fa2433c873876912a10fee33b842907f610f487b84570f021e0c3e890cf21ce23fc3b4c93d1276093c612475b88b61e043c187d121ce1a2c3aac4bf12051a2e0bc82d30de212fc4c044f9822e13e434589f48463240c4bd843f1ef214a44b6801104611a2e21e877f129913e676b82d306c205e43c089f50de2245225dc561039613e2063c9c7018e252a23fc2c5024e362a1fdc9f7139a031c4a843f78a5a420a183c0e5006508e68738970828f10ec155844a822f12ec08b83070eb608e458c8b250876116c3c087831dce1f440a38b0101d63de450641478d4e2c8416b8b1f16321a8c310864f1646439c3478af915720ab4255814684731d6c25d8117060e08e4215868b01d610ac1fb83fb0ed2158423f8a350d4628ca345cbc90d462f2a11cc75b022e0c1c11c86a7177e0bc43c08ee71eee1d5211cc307022e1d6c11c80eb1211183e0e7860e84730b2c11c868b0ed32ef43518bbe84730b2c2048bbb177e14647af8dc50f062dfc04c87d10c4208e23adc4bb022e0c1c3b48b19163e398c1c7875a8977045c4ad8307022e1da437f80eb09751bfe37f89be89770c1c08b84bb0ed3045c18380eb136204f4484475b81d628323aac0eb14691bfe3518bc08dc31a9c4df44bb92120b2c83c806b0d522efa11cc40f21ce2d3a0a7c987081e25ca097c94d21ee24f208bc117029e12ec1834117860e04bc353814f022e03ac11c46c7887610f451e42398852246420882cd0ba2159451c412f829e045c097830701d6116c3c187d1122e244c29489151b6624320d6c9170e9e1934489414f835a053c214843f08b21e04773811704720c1c353812f05a2095c124895d087e10a44b2838f0d8e2ce2124c1e7081a25aa0d6c14f085210fc22c87811dce06b421f82399ef225520d6c307025e045c0a786b3085210fc22c87830fa206b4310864f060e1d2c3aa8146835b1884207874a829f0c1c09781170472053c21f842908b21e0477382cb01c202647bb864f0c42155c20781ad04922ba456184f315d50926310864f055e0bec12484d3099506b63c387b10f061f4486786e117b5053e21f842908b21e047738f770dfd045e1ce814f060e045c25d414f860e053c08b86a712d6045c3ad8429087e11640d687808eb710a421f84590f023b8c1ab85e91dce300c04c8307025e053c08b86b1081e10fc4b289690d8f13cc4a944bb81d624020d6cee70bf2255208bc307029e045c0d686a70ed106b618381170d8e03ac25d41178d8e06b4183814f0d4e1d6c214841101b6045a3b4c0eb12311b1e18386b1029d06b6183814f0d6206b407586a70d8d1d9e48b90cf11fd053e0a78307073e1aa43b387690eda03ac50b476d885203ac50590f714291da6183839f029e1da43b380eb0d5224623b4c76708b61e047718429053203ac51390f714751d9e11c84290eb91d6e21484b79ebe265211cc4290eb5053e0a7845b0f023b8c18380eb073e1aa411c8767123108e60a781ad88b61e04773830701d60e7c354812f085212dc075845b0f0208e416590791dce3ddc77182d121ca06b417d866b01a61cdc3c0840d03c609fc4e582a912e508e677382d10d52093c11c476781d60a64485423983ce103425b414f860e03ac1cf86a9025e1d9c18382fb12d6240422d87811dc60c1c16882cf06ae10340a785e904722aec87f47679202095422d87830fa21e0416886a9085225ac20681e708391d767af89548dff10a437f40bb809602ea363c4bb1231051e16b824f0d8e41dc26981468eb7116c3c08ee71eee1d667af89868eab0ab405c86c7027615dc29080251b791d3e15489028e9710a420e4117885212ec7af898e807f17340cc819702fa00fc08b8014896f12dc4e644bb8852244c208890088e300643d1412f89760c1c23886af025e1d3c3a585610abe2732097c6af0e9e10a43aa8759141e04bc595475988b61e04771896b218a24023aac42908221d5423d89cc8eab104448c475388760d823a7c45b0f023b8c77389650e9e0a644e3474f949a3ddc5ee474b92d615744ae44bb8d460c1a238c0eb060d00260038008884b10a4212411584be045200ec01d08e1083e17d84ba8407083c101468f88763bca0e3c2d1038d18fe15184f4847308e4649449185421a3a218c63f09210a3e16c843081f30b6407c40d9851e0362344c2b70a7e))) (q (q (ReplayFast.packedGroup 6 0x3163e886ff137e25c43518745137900ae01380091212116c3c08ee3136243144dc40278d6203ac00481170d5226fc21e86af178211643c08ee7004e00ac7bc8984805728c487b8a24804f10f43578bc108b21e0c3e880270f02093c6128908804f26f411c89ba80233abc178400986ea04bc0088429022e321c01580090d3e009c6e4809b057a304c39d87410fa21cdc22c843b062a0a2c2c98aea8137026c4c3843b0efe264a04dcad5159e2b4c21d8fa0804f040c05a8099190e0b7c0bc849503763bec09280270aa6026c0d8897e813710a439d87410fa21cdc22c843b16ba1c1c5ac40278852261c21d83610f061f4404d40098056004408b8c8706ea04bc004802705463adc78c805d83ae1d1a02bc9c9006f10ec3bf89f2804f040c04c844f190e0f0c4a68eb708b61e043c2878d0ec61ca43748743128624f415e8c1304da252c11581d9006d00260158011025e045c08180b5015e026422780eb190e0dd433882df01aa10a40cf8179218e12540dd8557029a3bec09282650d7a1a5c15b84b503263c140f9841b0ab20024292853900ba015c1cf83690692076c062845b138e1e0c3c387850ebe1ec4374838106fa1624066802709be0fa47c983d91d4e18cc75441db81b610a421d83610f021e0c3c287630ebe1ba436483930702010c03686e7019a1b6484840c59706154c5ad402b825e004408b81030132113c0758c8706ea0f0c0ed802b0852067c4cd843b06c21e043c187870f0a1d8c394875f0f621ba436689a51306268c296818b019a032c859839f069200dc06886370c7203147818028806f03341b5843b0bd217c47b285570d920e4c01b81fc83b7004408b80eb06ea04bc34f831b0aae266c21d836b06c21e043c287630e521ba4364839300860dec08180b5013203ac64382df078605e424a81bb029a3bec09281db01a2130c0fec0cd0196007c1cf83490ea1076e5ba8b7916e616dc59d402b825e0044075837507ba0f8449f811708b61e1c3d887830e461e043948103016a02bc04c80eb190e0b7c06a819f02f200ac86382b7096a12540dd89830aae064c782833f03c60534085812501fa14942d3822700ba034413b826b06d217c424c89a30b1a16240ed84e10c661c6c0fe88ad0b210f8607589a487bb03ac35e4375825e004408b80c9889e10842b686a105be03541c5810321f606041ee8375086a03221b7c2a703ca023469c410f821e05ca16ad0f7124104be08b8011025e0dbc16a8c8707c20b7c6478099190e10a421e82c31d3211642ab87810f1a1ca43a18475131e3d3449e4475980211d216ac2df085205e479a81bb0aae00fc74c82d4807f134c64780af016a00fa16acc8702f20b7c64780b5092a3bec0dd812501320b521b7c01101d626a4008812f01d6321c214843d08b21e0477189831346342c4cd403f856e3c5401f4315a19e272a097c12f022e004464380eb05be323c04c80b5062a0dbc1f0c95105460f821b7c099085210f41618e9908b2155c3c0878d037e1ca43a1812508ea0dbc49e44758586089c1368d44869703ac4cd412f822e004464380eb05be323c04c80b5025e0c54355834a862b0b7c21481790bee3cd40dd84950aae049477d83151d320b564ca8553139a2db421d82d506c10c5621489a90722260a097c011022e321c23a85f7062a10a409782a307c20a8c2148452825f04bc4a8447587f60042229c43d1e910fee07586b687c33c641d2c2bd13290c5600880eb190e10a436e43138ad63312188c133045e06fc0c0819d0c4615ca145caeb0a522ba213fc13321d60a2c122423185f630920c8cee31dce300c27f809914ad062616c8fa281e7001436a4011802203b2058c93d219e264a04dc98f0e0e264a015c28707c2414a00bcd0b13f5004600b8011022e00ac356891680571a9c01582d30a320a4c356843f06c21e0477383fb1ef2264a015c6ad13ed005e0088117002e00ac4898915122e02043518918810310a421e90f708a624143c087871dc61ec424488ff0a5a062c47e813304aa08bc0df86c5033900ae00b8011022e10a4015808101e610fc0c486a312a227c44fa852d06c21e1c3c287b10dd21b340c5893702660954117829302fe06040ce81911f7e188c4c080b90162026a0c8c3c3052606747df85e901320f7c1ed8639019603347518e6d1cf6138c044847483170754276418993ee253c4f7864f07ee155c18e81d5029f13bc49a40818852045c04080f3813e1a8c25b409f9ebe264a040c4890a9500ae21f8017022e0b4c214851901021e043c187851dce1ba43668f790056263c1c7898680573b8c1ab85e91dce300c04f80990b5e1c8c0bc8175059e19ac06984291a5a103c0a7802b071e06244b9852d08520e3c167866b01a624a4391870b01e50626214838f128500ae0bc894b12f600ac4e9414f8e461c2c4f6894d12fa24cc29680f383aa0644776409b8a66002a040c43f06c1005e008801700cb1abc48b40178d52004400b801b8d5e27da00bc43f00220d8421f87811dce3de400b86af1325005e08b82d30f021bc477184ff02fe05d40c48c25049e04fc3c08ee71806026c04f80991dc60d5c87288ef087e3de43c286cd0dd21e0c3af87370afe10a41e180930102002c00d80170bd212f4214897d1276202c0a789750bd601942b183110b0242cc29785a2802f) (ReplayFast.packedGroup 6 0x4944fa888f13e1061634d845682af278c21c83a5032504e6214823103ce278c21c84570f023b9c7528157027219bc48c84d512d504e6214843908ae1e047738ea502ae1e0c3e881e7123225ac4fb84d5054a19fc292813882af115c3c687430f0a1b3437481e70566087c0c28627048e19bc48c89370b7a0b6c32b810904a2146c0ab89f4848f0afc00989f68457079c16d80d5096a05ec15989f9045508c6118896b091226044fb83e713b108c621482bf13c610e40c9c4570f1a1d0c77e8980811f006c0c9808f046210a419c878d0e863dac2fd82470df224f2123c42906721e343a18f6b0bd20b0c15d824709263d34176896503a60a3c498424783ce10a47b585e9018a0dd4123866f056a09dc2eb825319de23fc49c8607066a195a1bac42906721e04771841312950aee21483390f1a1d0c37c82470d5609de2148f6b0bda2532123c42906721e343a18dc91a89064e047801b0012064c3a08737087a0aea0c9c6f9128d023e00d8009048e023c13b84291ed617ec19c87811dc60b0c2e8855706ea25540bc838b03250dd62148f6b0bda17ec19c83750f023b8c209898e86eb1aac4c84277885209dc21e842913ba0d8474c84110f02155c4b08ee7007a0d4e28a890e84ef1aac2da8f6a811f091c118801b001209dc1ba842904ee0ce43c687430f023b8c0f3866f05660b941a9837b08261aec2eb85c904a60594677808f12390dee2148f6b0bda27b42e4893086a7189c0c6835312c90dd629f86ab08520ce43c687431ed617b457283751266189c4b3427788520dec13b842905860ce42e887810aae3b8c1c08391125a35a44b04391831a27721c0c41313b90dee29f83390f1a1d0c1ba8ae5125a189c4b043758cde0d4a1b4c2a51f421c0a145c51f0c0d091e00d80090852091c062842906721e343a182c30ba2155c14582c305d60a944b4803d122d0a2e21484251e96272a123c43d048e0a2a15dcf6d139d0a2e161823985d60a944f042318036002411c828b04620aec214897b062b10544b942bb88523dac2f686ab12f90a2e6a88277887a091e3a0873706c108e600d842906721e343a18d5112fe10a47a54231887a10a422c878d0e8635444bb41a784b204cc0d341658bae0592116c5fb0ee5084620782910646012c7dd8ccc825f0504108410b8332065c149817b021602cc123402b960a3de4508401b803600ac09789a88457094c2eb88eb19de01140599076825f10a400480eb1486278c22b87810f0e1d943d889f112320d8c0518027096e0aec135896b1f4227dc356848913ea2544296818b126e095413f85e91dee2762040c1cf09ca39ec1b28e7c8057006c004802b133e10a421e84570f021d8c7718783134604bc4cd402b887a10a4075822b08ae1e047718193085210f422b87830fa203144898411120200ac47f877f122e02043568914805712fc244802b122d08ae075843d08522774487836108221e044b08ee71ef208c44c541db995e13ea097c66b06d6157478590ab07260f1413c873280571d3c326401b88520024015801b0d622e7c4d4899f025e115c3c087830fa2076c49f90cf0d56269a0edc7631dc60b7c33584291e6a266c2ab836b0d2a0ec41c98279078a1cd200dc02b0852002400d8b9f1352267c4d284570bda43dc3c0878513063b8c366877d0aae43b4491863909d20e744cb401b81d6006a01bc9c9006e253200dc42903b6278c48c89f504561da400d422b9d0e1e0425b84890d160bcc4fb41db948610a40ed822b018a115c47f87830fa2433c032422b921e277c3b486af13c1076e169842902f2076c062891521ee241425f848912060bcc48b41db89f2243a015c429001200ac0ed80eb1352255c0fec2cd0c9617420f9c9930efe24f20edc4290d6204ba0c9c0c506762412097c9a9133e241c062c2cf06c500ae2148009025e031407589a90056267a062c12f018a290c22b87811dc6064c5778c431201064e52184570f023b8c2d4412f87c2045e4b389df004e2452015c02b12ad035e07589a8818b278c4b58027123100ae2f68d64804f0b2c1b14009818a045c004812f004e00ac16f8c87191e026405a89b901ae076c4a081930e761f440f98033137e1a7c4de41f38012045c097802b190e009c16f8c8f013202d406b81db03261d0439b843d1eda26ca06bc98502f206ec24a81251df6154c4b8408f8cde0b640bc82b706a6035c04740278012009c4cc412f818a045c00480271bd6182c09785f70056321c4cc81db137e3e6c4c2412f822e03143058009004e00ac4df8c871bd610f44cc89bd130a08b40d840c58012009c062802b190e04bc4cc81db1e1e064a0edc2a31281064e609805d159904be08b8009018a00ac097866f05be323c05a8099190e113c06a83c302f20adc79a81bb092a3c14254855709a6053477d85250d0a1a4c211836908b61e043c387850ec61ec437489bb137226c42c4843b07260e5c26f804303f904be06280270d790176175805d05dd032615e8012818b045c00480c5005603244df40c58012009c062802b190e26644dd898512820a8c8318ed91a89031608b85f71782045c0bc8027001200ac1c58c870aae3a641c88b70805703b4013c0eb0012009c01586e0804f00ac00489090012009c08b843f0dfe11643c189bb1372031425f89b1137e2504351868f1379)) (q (ReplayFast.packedGroup 6 0xde2d989e1054a087c7d089dd149e064a015c02b0036002401b80570136267c214843908ae1e1c3d880ab127e1a844d181ad130600ec34f89a48077029429684290872115c3c187850d9a1ba43c387b10ebe1e043b28729031614443df85f3029e034431c80cd079e0f4401d84c508be12342718403080a101c18c837c835b14b415a82e301aa19c40f3869f0cae26940c5892304a206b40a7895702fe180c14780b30c3e14ca0d6c34312ae053e1d7899a815710a40a7409b81da015e075801b006e00ac0d686a30036076c35384290872115c3c187d10ece10a421c84570f023b9c1b180ab04d60c2404d84290872115c3c387b1049e016c0ef83f70efe015c49a818b13dd077e214836304d610e44a58fa1129d076e354801a835b00ac00d86a30036002435481f282ab1e0c3e88947219e278201bc02b0036002401b80eb02aa267c4b7869f05d900de01b80ec82ab10a44cf814f8872155201bc02b00361a8c00d86a70012006c354829d085206b41b1826b0872115c3c387b10f06076c0ef803702aa3e844a783f70316053a14ec6a303e508c64bb808d139d07ce487843f06c21e0c3e885bf13c1077e21484570f061f443b38f5f03e5076e214843908ae1e0c3e88767004e10720aac7d113de25ec87389ec81030b14309402b810200ac118801b001203b40ef810305c60354338815502f2076a0aac14b02aa09de084825f02d505560a58429133e10e422b87850dd20a7449180cd04ee319432e8e7b02aa39b213bc6610cbe37e476a41df803603b417180d50ce200240ef823b82f2076c08141df8012077c00d80ed08a20b8c1598429029608ec4cf843908ae1e14374827702120a7406580830a0e312c199847700320cc46e8433385c6114462586f708ce337c3808479043509de214843908ae1e1436686e90f021ca41338333014a09dc5328a95058a1efc2888cad010616ec30642778196020c13b433396ea2bf45bb806315050cc6361821a84771af40efc01b01da00243528429133e10e422b87850dd20acc11d814b1306029419882b30476114417180cb0106141c625859f0b32077c23386f68663099c317892284ef319462586d0846303ac25f8333085210e422b8231120a029400480bf0f0a1ba417d827711fa38fc1b285e684ef033471d8e3f02c20d94720402b8102006c004802b0852267c13b843902f20b8422b87830fa2260c7af890701aa00f42b6810303760cc40258f5d096909de214899f0872115c3c187d1066a0cc434f8335085210e422b89830f0a1b343c0872904ee11440a582e304ca0ce45a38b4915ee17cc0318639114229da19cc0a5067217cc4d243358d4a1a8419a43399dde0b144ab4335885210e422b87830fa214f2015c08100560ccc00d86a3003603ac5278429087206b41b18f5f04d6263c7d089928667002407585b306c21e0477383528057020400d86a30012006c01586a9046203ac0d6c4290872115c3c187d1035908c621480270eb900ae07585b306c21e04773802b13863ddc4874081803619c411881e7010212fc26a80ec810302041188009133e10a421c845703ce0acc00d82dd06660ce434f833501aa11444fc811712ae268c4d280631245045e0f382dd04a2045a19cc333085210e422b87830fa2079c1598335048e268c4d3899d0a520de433c89a50b76148a19ac42904ed0cce35084290872115c3c185af03ce0acc0768333048e085410985bb01060ef44ce433384a6269c4d283791339091e33882b30cae05ec08980b30205045e28d80190c3e04ec7ac40818462091c214843908ae1e0c3e8824f03ce006c00486a70d461aa407583091202045c48989170a52020433c889511f90c26214843906c6009c13589691f422592123c231049e006c35386a901d6116c214800912c2091c6ed890e848f002400d82dd013241dc2f489610f0a1b340f38429022e277431b80810b76146c49642318462006c0048247133e10a421c84570f061f440bc848914460cc2123c23100361224354854a8463006c0048231048e10a421c84570f061f4411880eb06121a7c352833192de268c6a489a6861308c4075896f05db10a421c84570f0616bc4d282bb133903ce07980548577171c5e2424781d6267a118c429046209dc353824684ef241c0138956848f091c214843908ae1e0c3e886a90d4606b2123c4290872115c01387830fa21a8c3a54029805218ea118c193043f16cc1b041938f023b9c48789611eee270a031c7850d9a1e1c3d884e500c604e656f8638811f079c12881090426329428d401b811e006c21480090272064c4f1899512a210e415e87488327002400d808f027210a44f1843908ae1e043c1878d1dce1f443a18ea512322544867849313ee25ac0c982ef0cde0ad432b817f03ce035416d860303a6075c49b89f104a20c4c69485330165064e214813913c610e422b878d0e862544249896b0f021e1436686e90ec6260477e830905de09e413d893703ae04cc4f881bf034e27342ab89f506d60e4c81e83c506660cb419883c70c6e18e406680cb0b8a02241e941578872061209cc4290272055c4f1843908ae1e043c68ee70e521d0c7528193123225ac4ca817905be0af405281bb1826049486d41938872115c3c687430f021ca415f8627030a09b44ca8937014a3b4c1138cad03a2) (ReplayFast.packedGroup 6 0x76e3408792835b2c4423d8b988323123c0c84193861a252439289c4830b0adc782416585ba35c20abc0fb060905560ec81d114d9054644282eb057e284a0a7c55f0fca1c4c3f1872d045104b602f821c822f13340df40d182fa0062058c2690312099a02fc4d11fb206fa01dc13b217d00de021803b0d3e017c01b80d10162010c063803b003600244dd8999022e04b44a081d70d4226e2096c6a102a226e40e8895a822f17cc05284391da6136439c83f90da5034607680b18162010e01b8bc10086006c02f89bd1d0e1e343a1801b0362266202fc01b00be2612063c03b018e1a7c063805f0036002405889b512e226140f28999057a0edc39c89bb0e5232b2063cbc1018e017c00d80371d0e1e343a180eb133203440d88984818f017c00d8bc112123d7c4c2405f80be00ec00d80b113321a844dc8eb703b2075c0e88927128235b44ad40b18d4600ea02fc03b0ce2006c0048bc1008626d474387810f061e3477387d10e8626f44cc8ea51212035402f80b1137200cc07889411dea256a058c01b0076002402189b513322f0474387811dce3a9448489bd0872004c15f805712b5017e4de897107ce26ca02ac6110dee056426981e701aa0b743388566808703ac5e08009003600ec4da8e870f061f4402a8043137a24240198027128212fc4ad40558012006c4da803b0036015435389ba80871aa44dc403b8076006c4df403b80da00ec021801b0012017c4c2806f887a0b242fd80b107f208fa021c0c700de00ec021806d0036045c16d812d056a079c12989991bd61a0c18b8f6a825b10f400d8999137225c415087e90aba26c208bc43d022e0594041890901460b3c243411792122664185897080df00ec036801b137237ac74387811dc626ec2f6806f1e162e42063c03b00da006c004805f97862e4c2ef8415176d00ee075803a80872f04004801b00da26d47438783008626f43e889b900be2662021c0eb0085017e161805f17e6160c2e840b186760294116406d9bd601b400d8009016226d44df8f6b0bda1aac4dd40b18e3a26d44df84391e9101b600d806d007502ae0bf800a80db03ac4cc4055937a0bcc4b8403b806e006c6f5803a808700dc00d8bc100773a1c3c08ee712120fb44df40378012006c4da402b8b5a00ec2f1402983ca020200fc2b301aa0b6c12981e7217a33bc10a89f911d6080c022828a8037006c055869f015600dc015801b001202c4214843908ae1e343a1801f040e10a421c84570f06007c15186a1138e19b41b5827904f61ccc1d189d2803f10a421c84570f023b9c752878d0e861e1436686e90f061d7c3b188ff128625341b58eb7018e1a844a5818d0206026406580cd003e155c2c285090ded007e00f836b08721b241c98043065a015436b86d51e521b940368059219a0dfc2c38028818f10e422b8783030a09cc138873307462512058c429128e270c151843b0cda02c475b82bf057a075c4b0898b00ae2772058c90f087e1c7a055c0370056372400d8429001202ac08b843908ae1e0c3c687d10e86304c09682ef0a6a02c4063870703ae253a063c057018e27ba02bc4510ada108402b8102825b37242148156822f270c21d815506c1015e0df90ed1e7900de00d80370d3e10a4004801b005600dc02b843908ae1e343a187810e521a84096814f031a02ac06a82e3035a05444b3891d022e064c4aa4117856e045a0d6c0ab01aa002400d802b006e1a8402b812d056e06b40bc81bd03b6077e171807d0205076e06a82b702f20b8c0f78ad90b9a3c120d6c4290872115c3c185af12a6259c15d895e83270af41268c12829f002400d802b006e1a8402b812d085210e422b87810e5219c43db80d5029e27b44b284d51dea078c4c782bd1959053e214843908ae1e0c2d789ed12f60aec4e9412d885210e422b87811dce3a9409680d505c6110c214843908ae1e343a182bf1dfa25ec214843908ae1e343a18627057e1e0439482b713da24c478c826d195a045c4c7412d8886244a02bc6a100ae04b40a7896102a30b8c06a86710475045e0f389f9022d053e2d9896106c21e043c68ee70e8627740c6890f125a0cdc6b6898a825b110c4ee405780ae0afc15e898b0912258202bc5f51e3100ee2568196806f00ac00d86710852002401b843908ae1e043c68ee70e521d0c752803b025a053c0a882b300ae05e448b84d50cae078c4f78993031a0af40528227126a049413b4057856610a421c84570f1a1d0c02b82e312d2189c33389350c2212ac37b4151885210e422b878d0e8627bc068818d02a235b449a415192d2190c4bf414f885210e422b87811dce3a943c687430f061f441528fa1057216ec0a8814f1225054621c82a51f4225ec2d089d2829f0da406a815104a6091c3d6412d807600ac17286bc8077006c352803a81a31e343a18993076e25fa055c7b70055015e214843908ae1e047738ea5122d00ee01d8a4f003500ee004801b005600dc01d8969085210e415f89cb06d619b41398271207a0e8c4eb403b8852002400d802b006e10e422b87830fa200ec4b3812d12bd00ee214843908ae0afc1ac4037806e1a9402b87830075015e3e8805713c1026e21d844480af10a438389dc80771d4c4e1403785ca1af401b8429007615b401e403b807610ec5e98b27054a1c5201dc4590f1a1d0c11c82bf12c1)))) (q (q (q (ReplayFast.packedGroup 6 0xfc0028c7f056e412c0a7803b01aa001425a817b004203da0a7c62917f20fc475840f7991e03da07dc197000903de31483f11c2103a600280b7007e034405982670a7e0adc074821705260662074c03f000a02dc06880b304ce14fc0b38113056e3dec82580050d12102c074803a816700ec06a803f000a0adc33781e705b6195c4fc817b01ee006407d81130b3602cc83b84d7048503ee002853f032d03de33782b70cae05ec16d853f0d12102c0cb8113016603a2068c0b70076017435d80d104ce03d60a58e6710ca2632068c005007e1aec01d8247032e001435d852501ea00ec37b8557016e01744d089e5125e279c17784e519a61cfa05bc005007e042405b85d704be1ad205bc005007e02dc29f8ae4816f001401f896313ce1aec5728525000a00ec01f89a113ca0744177873f0e7a1ec4366850709ba18e4535858a807700fc00280ed097e0014076803b007e034435686af0d46263405b8a131492291c501814f1489034612d8608816f279c4ac89ea8077001401f848901da093c35682b70d5e00ec03086a3016e29145098a472146280a05bc03f000a122412786ad0d5e00ec15b82d103ce02dc2dd89e513d603ec20687c2816f093c0f381dd19de3dec04881af081e003c81b403b83ce00ec77880d10a35017602e8155166a0734556405d96222e840e78a92807f00fc07586ad007e017405b8b3f16ce28744ac86a316d502de05b80f700bb0014244805c81ef27ac07b898c80bb00fc357803f01d6017205bc6a3007d01764db89e512c6244423d89c4807f2684002805d0bee25e4002805d035a1a7c05b898d1a8205e4076838b05be06ec092803f05be0a844f282eb0aa61ce4052818f1dc6342c5e741ad8d76017405b898d12f20174170800502f203b408181bb02a30264085c1250aa502de244800480bb26844bc805d0d56017434f89eb12c602dc4f2405d8216017413280050eae024c6a686a1197632e44b1853f05420adc77e87390e763b8c391815103ca220c0fd415183e62e22085c05d13ca258c132809303a23534717405d934201744bc8963058606b477e405d8406268402e89e512c625e405bc1d105423b744e2405d80ba1a7c4f5405d9342279c4b18979057e017477e89eb000a279439f87b1138a1174272892f0ac207442c6852512220adc16e81b3016e1884315810a80bb054402e8ba082a3081c4b181f901b60a840a889c4840f036c5dc8b51040e2c720fccb6508f62d5a0d9c97907e2024c6a689e512c60744718414f960e073c0a741ad8e723b8c14c89c481e71abc07640059292001435580050d5e03cc4d0418f813202946478bec81e7063c4f382a301e60b0c17587391dc626342f78b2d2195063e07680f3190e279c16182a305d61ce477190a913b5062e2ab8c008307017c79f40f79222153c4f340f38406001600289e480c3093c0f38e4d0a1a319c2648290800b0184075800480c301844a4408b83aa0bec7b440619222022c07680610d5a27ac4f389591319022e07682b10116079c12786ad045203cc6968c250f86076c07b823d0b7603ee4f390e3125d03de49789b703aa14b473f40f380c227aa045c0ed00c2022c4bc89eb1a5a024c6a682fb125e075471740bd9a9a38d2045c0ed00c2022c17d8093043a35342bc8e350abe2ca2045cb37093e2f62044c433051e094410f822d1d81001600289a080c3001435189a080bb06b45ca400593ca25245878239011600140eb8b0f031626dc219869f0112000c02e87390e761cf4394870b0dd21b344c689e713b6144403080bc81131a7c4c689e712f2304c39d87230111018615e8cad04fa0182045c005161e022c3ab8f4d0e72075c4f5896304422632045c7b7000a1d5c0eb8b0f05ce1ce439f873d0e1e1ec4374869f0eae075c41a8963131a279c12689c50ac2019c034847f020602641e089d1010f032c066808b010e03ca05ec5bb1d8102261b789d080c31efc656808303c61002002cb0f0f6e062c4db800500c208e2042c133045e360c0df81811e2d018616d80d503ae11440818061056a079c6de860302ea003417781e701321cec39e870b0dd2100404180ca801b10cc76080f70bb615c4006406183ae0bbc39e86e9020602644bc8d4d019500163db8005161e321c07d40058f6e11440c589b7161e001411d82b50cde10cc22880d51b7a060c2118103016e02b41d640058d3e075c41a896312f2279c15f817709261ce439d873d0e1e1c2c37486cd138a09342b0806700d206cc08180990196033404480850aea001436b86df00c2063c0fc8ae10179087610e8a1c84d33ce435d422d85c2176c11640fb93d6355407d424d92c617944e2423b8e5e0c3a11cc9eb09ea271207dc9eb08e6258a001c0030a6e150c32d80fb0baa0c12001c4331d82196407b85db0ae2000a116c5d5045a039c7ac849b02820062116c6970936029a114c963093e271210fc5370a86029a10ecafb093e2d5a0c9c54301ed062e4f289490a5a075c0c589eb0fba27120c5c69f13ca25240c985270316244422881d70a5a0a8c02e898d0e721cfc39487b1138a0ebc2c689630aae3d9408185e90ec206fa0c5c9e51292279c0eb852d05de1cfc3d889c5075e16340c589630aae43b44974193832627aa103c2a102a3125c0a8419b852607ac0cd42038d4227aa0f9c2991701) (ReplayFast.packedGroup 6 0x1e0c12d8ae50fa23f2c36040f781ea244c48b84bb121503d635180f18d8e242c48c890d084e1bd206fca4b089628fa06ecbcd027a2f9a069c42713b204f44e040c9884e2432063c42b13c102f647f8033122d02b621584271481021e21389d281031bac7bb4069884e257a033c3a30146109c21f80d308aa37143c0878304f63b9c3b2873301ba037a00fc953000e007c03186ad0d4e24044b4842b087e115c033878104ba0b441244067920225a41d98954803f001c03189671202007c03382d103ce093c21f895f12d618147b6406792aa25644b5401f92021a8c21f80671ebe25a44aa801f04d60d8c6e286cf12c1019e2158427165d018e00380ec80ab24e40eb8964803f02f44b3400781d6001c00f8956800f03ac003801f12dd010e1a390270ded00ee4a18ef31395001e063801f000e00ec04e80eb006e015435e854915ca010c329806680ab032435e400781d6194c01d809d000e015403180679346266c4c1899f1246158417882c5014a049c0e787810e1e1ca4040400780aa052c0034063806e00ec04e834b087603ac32984570f0e1ec44d185b10aae01540a580eb00c6149418e81cf000e248a031c5b10aae03ac57283991246265c0e784e70b1d00ee01b80f500c603dc228823b01d6321c0f382e30ce2035407882b5086600ec056810280c703d407d80eb0ca6114417189a3133624fc40b89a5133a260c2b082f103960b1403187810f0e1e1438787b10dd217942c7806700d2138c0818099010d03ee07a80f78d4203ac4d3899b127e26940a3899c81e303c44d340f581d61a7c4d380eb013a03c64d1899b097624fa074c0a50be60f3a003c10904be1a7c0b6800703c2045206ec38d08d102ce14c80b2818f007c07589a9133a109c0fe40b38826271a036c2cd082642a44f6403b883e325a00fc01f12a600ec00f844312f500ee00f839b018d007e00f803b006e01b405986a112ca257c21380dd12c210e426c81d703b224e4131891c81bb0b9464380c912aa257449c82bd08761d22059c06d05ca25ac4af842708a60a8c49c839b016501b64b482a500da258421c80bd8896257a036c969054a10ac6438955057a19b421d895c8087091c0cb403b806e007c4b3806d12c210e4021839b12ca1a7c4b4803b0a2e25543c180550fa200cc49c404380da258421c896b0086257478486fc80870b0c021406d844601b434f89690a8e10ac3a0873705e22572036c22312d601b44b2895f084e10544ae406d887a255415e80438d56004c4b4401f803e00dc0368043017a15245728eb703a2073449840bd8086172a056c0ad188d01b602182e50c621af2021c06d0d42010c15f806d0c621a8406880dd0876114417182e5002602f42a08ae315ca091c1338d0f126a12144c940bd88760afc6e480bc81bb270c4e58439002503461cd8008817b3764336406d85ca18c435d839b00d9012e21e843b1399007e00f8037009602f434f82e50a922b9402380c913be24cc7438f6f0c4d03262a48ae50af61a7c1718c8704ce152457f811309e205ec18140bd80961a7c71586a1057e12cc4e4843b008e3dc2025c71700960b9435e80bd057e032478780f08193004c21d89c681031bec04040bd80aa27bc4c981d11da61d0439b80b79bb20bc44e5404b8736010a00fc04b003d02ce219854904d1012e04e804b05ca1aec30d8036813b0e6c01b404b8096027401b82e5086609a44a889f10a4a072424989cd0e7e1584786409d8d5627d2025c09d009610f4715847313d9012e15a85d7006e08f4292843d057e02cc0e8847306b6012a059c94b08c6271a04ec6ab129a118c4e4401f813a02cc4fb89f5085602dc4f18e8700761e0c00f8994816f27dc2158223132a06c43a0873705e22732059c0370166041c21582bf073608944e340b3887a272c14c87e70e6e3db44eb409d857e372404e894f12a2250c2158224813b0afc0e4809d13ee2734215843b1ee1027623183b913950176215897e80970a8c4a14047884e275201fc42b1e762b0a00fc195003d00ee21c80c8806b034c050848b01ba06940d1872a80430aa433481f6800f1bdc32286bc800b008400282b7000e3c042a48197006a082c78286a30d5e2f5c2bc86ad06563ab201ac02101d600140038021056e152478286a30d5e2f5c2bc82fb012602f45ab8afb143a04f45b54021800a001c780854900420adc78280350d56027432a857917ae3ab201ac00700420e6c35d4021800a03b400382b70a923c1478086a1032e008457282470416017407a4021800a0adc0038f010a923c14076869f0d42065c25690f30bc6132c2d686f6800f001415b803f00760354003817907160b7c007c74d067d001e01d80eb004202dc002803f007608ac355805d12c626344978127000e003c84783290a8a065a007c005007e02dc010803b0456175c355805d12c624bc4c68127000e034400780b31e5a051487484cd0286012c01a80470cc2365a023ce831cee38ec7178e79008e3a12059c0b31ccd003e0488209001e31da068c005056e00fc05b8021007608ac2eb86ab00ba258c497898d024e001c06882190cc2197c7348f2d006a0d9c4d740d18122003c0f48143042a02ce3308e68800f001c08981431cce197c6394021816e001401f80d10a7e1a840598267131a03a407d8113029e00843718c1a8043)) (q (ReplayFast.packedGroup 6 0x25645004017802e27fa02ccee70de23b3a00bca07002e2812028c1e70312000410a4043826a0142020c0411535002601b839b00110106542806f1545008e14481c0801f180c077400d85260a146774009801207d401380eb001a088c12980f9001e114412581590c22059404c81330ade03bc1cc83ef0cca143c67380830246116a007c25303ce003c35c82b5086609a404281da801b00340fa80270046040c04c80090d3e003c075863105be01fc020854d19920254253804319620a4c14287ad043619843248c5d1fca0e647ca808e801b07d401380230cb2040c004800d04be0164322865109fa1404055801503d631843d18597018201ec0e1821680b3097c081804300ee1bdc07385d318c207c433280c1038601b2021c25f022100360fa80270046040c007800905be32c4142800d0526197c3288cef19ed00360fa802705be008c0818cb1050a002434f800f01d618c402c8597008600347bd839907de03a430a865518ba086c0db83d51cd6017c6fc80f080bf022471840598cb2040c16f8c61063602d4057857101ce016436d831f0231013e7b689aa804703ac35c843304d2150c0fa80270cde00242eb82b5001e18c416f80d503360a7c02f80b300fa198412f865f0c920e6405880230436020c04883871cd626b4492804f02b613aa011c1f5004e08241ea8d971cd602a44d68925014a008c0e98aca8163165c7bd811f0435024606786e90f0a116a03ec1f5004e03ac35c843300be02cc16f82690a86066c29b80090bae0ad400781db05fa1a0c6778091073242ec03e80ab8c8a13f40f8801480fb0e641f780eb0cca17a463d83ef08b639ac3c0832f1dc626b405280231d762df202fc1f5004e0b7c07586b90cde035415a843304d2150c0cd829f0a6e00242eb863118c2323c1aa828901321a0c330825f0cbe01f402f80a9870e023e22d8e6b0f0a1ba449280cd019602246fc8161036e38a470d8ebf08c23b0a044ce891d2a320c74b407d867a1e92036c25f05be0354338800d053e0db41f781b71a61016605584948013002401b4023814a2dba004c39b0011007614781330fa606fa004c009006d003614981e703bd002600483c301d61af421981f5004e1aec00680d505be0ad4044810300fa180c0478ec10a86165c0218099004610e40cf8f7b043605a40b181bf0ee215c407385a708e20e8422d87810f1a02a43b28743079e0f341f880b109860fc40a6845106ee036c1cc805900da38a400e8e1a816337dc74882ef069e0e645c640a9886607d401380d505be0ad400483c30112040c03e8603011e3b042a181bf01ce169c2ab85971ef6010c04c8439033e1e043c387650f620f3c1e68525063a162402cc4c307e20534228837701b60e641c3806d0162007471180a91bc9007602c87ab003a37ba058ce131c32217470e402381d61aec0818009078607d401380eb0d7a1aec006808905be01f42cb8022811f176c2ea801901ce3312011c2b51ef62adc047400d83ea009c07586bb08a21af415a83771fa200241e180d50206010c07d8267046e02c477a81e704661bdc0c085570ae2003400c85cf0a4a0fc40828131043640441b38e6b0046294c54f81d7152104161ea83671cd6116c3c68743124a37e4177831d171903ee35d81030d7a0ad416f800f011e03a40f381da81e324d449889290d1e246a074c59719ee01f6149807c801303ac00440239bee3a2472a80230209037e1028ec081bb00b41078de1126e0b544994009806e0e6c00440b385be3cbc0df81bb1e2a3c4c2688288801f0b7c06a81790566003c01e400980121af203fc0410949002601b86bb001201fa047c4331d8219642ed85d50032039c37b84d7037d010e026804280ff0fc40fa802702060e6409689ad08a210cc33782df01aa01b4760865900fe006462583831cd501b62a18387050239aa004c1f5004e002400186ba80c705fc7e640278166018c00f800700da1ab404780270856109c35380dc811f018c003801f016601b435886a70d5a02b474387811dc6246461b891280db023c16582f7004e1bcc3f3806c818f02044e5406d884e376435786a300da2762047c08f0d5e02b474387811dc6031c48a8c431231031e354808f81e20ab421c80c708563a1c3c187850b5e1f4436680df01d223fc489890d122a023c2e090e311f903a62158e870f021d941e183f1017e03a451480a505f638fa074c43907462454074890481bf00cc15580de818f1a8c48b40b38166001c00f8063018e1aa435780fb121d031e00f800700c602cc083890f018e120c4e14107921e1a8c1af80d3020e06845f741078d46034c040841117a9006e1bb801a81a327c409e89c68167007c03180d101661aa408340fb859610fc089842b01f5044e4e5813d13ed041e0698106816702cc00f40f5887e3d7c49e8ef3131d027e6ec809e816703d40594107859610fc07dd07908ae01ac3c0875905a2079c127840d139902ce07d806b087e034c22b87811dc602cc4e640fb8596034c83c40f581ea03ec035842b0596371404c83bb0eb103ee07a82cb1b8103d635182cb1bb241e40358dc51ebe02641dd8b84817b02f448940d180c6007c00380d10d5a1a9c48c80ad0342159448540d180c6007c00380d101e903de155844b121903d648980f501ee02b448a88ff122e242c30782f111fa) (ReplayFast.packedGroup 6 0x6c0238039006e019c0fa80890056253400889c88113006c023803905423b5c38f89148073006c00b89a48037015403381f5006e00ac01b839b00360a8478c845b1d6e09d43c1872303fe25140eb89d2803700dc1cd80171346022400d845b133a24fc3c187850b8e0a9c26d87230b5e1ba436682010352032c06785fd02020d44232803920e900ae1cd82b70a923c04782838521e615dc01586f680f701dc4864067802e027435e405581da005e04a803701d6005c00486a300aa1a9c033805d12063d7c4b64067802e02540bc82af03321494075806708560aa433f86630151019e04a80eb006e005c3518055050e0abc16b867102f20a7c0f18993122e116c68a878080ab0b5c0528571025d005e3518016806701540198e8680ab000c562868f16a9005e353801700060154033845b00671e0c3e880331275019e001809d12f5015603d801781d6027400b809f01223b5c0594017802e113404a80eb013a0b5c4f7894f122e27cc22d87810f0e1e1477387b10d9a0bd44c9862100aa03c412a827e802f03ac00b803b8156278200bc0eb002e027422d80b10f0600ec3e880bd00ce275c059c0911de6253202cc059141101562728054816327bc17989ec814b05e41578f1f050e14ea04ac6a3004e0254003801f120625fc2048972812b1a9c0758095014a02a2055c9df068a243a054c9c9068a242a052c42b0122259c2418914813f244c1a289ec812b25a407580c7122d024607290e6811f155c2ad4089811a2672041c93f12de03fc491407f806e0274003845b00870a843c1878d0e461d0c77e82ef04ea0afc02189690a92065c6888f0080fb15240c2407b800625fa03bc4391eda109c2e3876b178901ce21389d880db0b643ea4061855a018202fc25900bd009e0fa802680c7109c346405f85c2184452f4059943e286c3478a2080ab075409c858e8023075c008404f857a2cf2021c4b300a9010621589f2803b16946ff400985c20acc0048287037900261598179033212a40cd400383ea009c0048003097e03b200cc5d1047e34f46e240158586004a001c01d0082005400181f5004e10fc21584570f061f443c086b100321aa41278c2513ea254464d89d880331abc21f842b08ae1e0c3e88f5f131200642e089908083005400186b100121aa448a8009123210f407b88fe802b000c354801500061abc0fa80270082093c21f8dd908ae1e0461289f68083005400186af013d005600186af0012245a001c00901da005400480030d4e0104021891313de27c421580c513b9010e00a80030d4e27c400480030082005448982cf13de10ac7af8dc5072a263a00ac0030d4e01040218015009e37644a380c512a1013e00a8043087e01040278dd913ee00cc3ec87371eda3a1c5ef404f8086000c12e8041087e07d40138dd900b230943c08456802b010c00a8951087e07d401382d30006097402781e7081a1e047b68944809f01046ec84b8802b000c630804303ea009c020804f002a10fc04f80330f9e1f64773873705ea3db45c3404f800631840fa802700c6005607c8617009e005433a805e80c7010402cc0c3013d013e15685d90d0d010e00488ff0082002404789168083000c356801d801203b2001c003006d005e21c85b2800707d40138003003a005c128805a803b000c00487df08b61e0c3e88dd9001201ec05e40199bb2027c7af84b11279005e00180090fbe01f2001c6b308661aec17d81f5004e000c0048017003a079c1568cf90baa00643128141035e0c8c67b401983ce0ab410840178012000c05f86290d6601b435d82fb03ea009c16982ad1fa20e640968063002e010c012804f021e05c40058441085a04dc3018289075611c200bc45b0f023b8c0fa8027025a1aec17d82d30012290c1f885131bfe010400b8e6b00b201cc19380dd0681000e7e881f5004e006400186bd055a0bec03b864f077615a405c8025031101de0fa80270032000c35e807705f611347e8800900fe02241fa80830a16128424e8ce70ce63f947a38388811301fc0fa80270032000c35e82fb1fa2020c2818089052607ac073906e811301fc0fa80271fa2006400186bd05f6020c28180771bb20ab422682e1011211f430c83a702ae16ec04a809107c9025603f81f5004e3f4400c80030d7a0bec041850305c20ab403b808908fa055c2dd8619069a0e9c6ec835d07d6024604c8091087e371422b826b058e1e0c3e8867d132502460048307122d023e347890a811317741b987cd0f520852041c2ad05c2043c0888171026a036404181eb0882039c87d408380ee0b841b9829f0c3206dc1a6407f83ea009c00c800300fb1af417d83990a260fd46ff80f080f703d404f40778ae218741a640198d661aec17d81f5004e3f4400c831103ce01b421982fb05a60ab467c85d500be188c1b98289215a009202fc1e705a60ab41488141027e00941b940198d6601b40fa802707320064027c50b1fce045a00cc6bb05f60cac1cc805f0d6601b40fa80270d760bec087832708660b4c1568fd10012054c0b883cb1cd604d409b80d900ee43ec24d84410016006400a8217075216e433983e30bd210dc02787811dc60a541ab8ba702de2df202fc00903ea009c2898dff1d9a017c7b687811dc6005c0c8893680ef3c547a080df06e501b6235846d0325017e5438aa71552))) (q (q (ReplayFast.packedGroup 6 0x1af40ac86b880cb316434e4019803201240e8806e8097040c17181791df632c2009c0550026019468e804a8033072c0eb80188113007c2ae803a810f007c1968062810b0aac33f8083885e00ca040c02b002e1c3401b400f85a60ab40f3800f0429000614b8001042501fe03f859d0ded01fe07586a50bd2000c034802b007e0a9403ec867006501ee735817118ca008a002c03b027a007a001c003000901de001812a8063000c018407580063482039c0030f1101c60018d4080df000c55e4069800627a2033c003131901960018aec80c7000c4ed405f80062faa02ec00317d10166001891080ab000c563404f80062da2025c00315a101260018ad6808f000c578404380062aaa020c003129100fe00189a08077000c4f54039800626da01bc00312f100ce00189d08057000c4f34027800624ba011c0031539007e00189c48037000c4b1401980062c4200bc00313c900560018bf08027000c57a40118092008a003c9af0007000c01b839b002225ec0098011000e017400b83151301001e0088037000e0e6c4bd40078022001c009c96f01d600444818017002226040718972800f0044003803700fa0152008c01b087a00640088037000e007c00980eb122e02b4154807108ae14943c18f1f0fa20e6c05e40138022006400d801f087a001c2488015059201bc013801305be323c04c802b173a1fa40c585528057004400d8019003e10f40154013922e004c483402793c2004c4cf4015887a264c00a8982803f007c01380eb0191009e01382c90d5e174407589130aba242a013c0eb1209007e21e866b000e007c1fe802705920794037803300720b7c64780990ca60a846a887e90aa61ce42ab8125038a1cc201cc007006e01f447f8907121618fc1cd8912806700dc003807d133e251c4e1863f07362772013c01f084e262200fc037087a115c3c687431aa2260c16485d1133615741cd89a28037006400b891901ae006c00b89f7055210ac00880271329006e00c8011002e265448c804b01ae001c01b807d002e254415382bd003619b200cc0110032007c6ec8037073600ca00fc019002240b435786ad003e25644f680e3139100ce7af801f931e038c4c340198022005c4ca86eb05e9004600f8033002203ac02189168023001c019801f002210f401f801f01b6004401980390076376400c4039800e10f401c803f84ae30943c08dd908ad00e60628aef008100ce00f8011087a3764015c03908ad007e003803700fa004401986af0d5a00ac075843d000e032448688ff122a244c22b808d054e171c3c184db0e46007c47e402b8066001c35680370d5e0ac40158093086601f40088d2d21a200fc00c8427010e2514045892a80330b3c01b8007047e371400c85e901320e641fa8a58807f251c11889dd1b0e24b2019c02b002210f40768c87133e0b0c4e78727133d00ae008802b0d5a00cc075807b122900ce0628aef008d00ae04e8037000e01f4008843d002e116c3c0878d1dc61d0c6a8899d127e266c4d18077054e42ac4d28275010a020c03140118066005c003803700fa254415389d9005600444d480eb0d5e246435689f1087e27d47b685c70f061e1426d87230d9a24dc10085fd01fa17fa008c01b002e001c01b807d12a20e6c4f88011139900ce00b89d902be27da00fc3ff003d009e15e804b0cd9007e12a813302d5001e0278027003e001c019843d007e35443a087371eda257a01fc02712ad00ce013803280731e343a18d510071009e00f80eb004e007c003843d00b23db44ce803f138101663c0878d1dc61d0c14c8d511335013e075801e805702344ec4027803e03ac00d8017003e001c4d482bf00961c6200fc01f1202007c013802b1206010e0af890c805700ac00f802701920b3421e89030e3210444838065122500fe2b287048057007c00b8918803f00ac01f801f02be257a01fc03f005601a4167801f087e25a44ae8719071e255c3578964807f00ac019c01712d500ae0158033004e04f44b9815f138100ae01380330856005c015815f13b100ae1658017005500ce019813d007e03cc4e5403f8066005c069841101a100ce00b82cb003641e403589cc805741e40358b5e803701cc00bc09d0006005c00d897a802f017c021801b002e017401585e100ce00cc01f82f10d1e1e3403a8abe807f013c01f40338086017c00d805d0056019c02c8c870065019e00d8ac900222d7202cc05d00b225fc1608f3b127500ae015801b00be0174021897f054a25cc178878d0e860634609891f1ada25b202fc01b12f600ac021803700fa006c02aceb703ae24ea021c01b002e25ba015c01b003e00ac01380070086110c50f403f807e2d72021c02b004e006c00f804316b201ac6cd842716c5010e21f826f03a213642138b528057006c00f8007002e009c50c80811685006e01b839b00fe057c4e9807f02be10ac02a80430206026400d869f05c6019c150802b138205e421d82f11dd606ec3c68525024a1d0c7828553031a0a0c4c4805f125501fe02a81030132006c34f89cb1bb2275c178808d0245010e03382a1008610ac0af895f13a6026c4e0404380fe019c01b8043016d01fe02a80670cee01fa033c01700361a7c01cc9a702be2672015cdd90056057c4e982ff128900ae4f789cb0022253a00dc037003600ac1cd89ec8057) (ReplayFast.packedGroup 6 0xec022855f077e1062008c24f004e03ac0188017005601846354005801e009c07580690062005c15480050d4e00ac6748032800b03ac0028058801f03ac02c800500d2008401b8255001e0104157819f01d600c400b80590d4e00ac2e180470f9e35247bf803900860434149817d0022007c09d806b0ac2132c71340479dce3ddc00f40438a4a0662010c2d104aa003c02082af01d600c402c81e70a360424010804302ea36f472b8ee08087003c02082d101d60164034803104aa079c28d80210d4e00ac2dd82cb002e010c02385e90c42018c0518d8f0dda1bbc04b87d10d9a0fe431a85870cf1011e33881e700960b4414884c10276193c1438566808703ac02c8031002e1a4400f4021802e00ec359855f083218f41df400f84aa03ac02c82cb00d200c400b866900ea0b4415581cb02ee003c01b82ad03ce00f4773870f081a1cc417b803b00c61884047864e801f05dc00b81cb00d214ac02c82cb00ea0084388800f003d00f629587090f9e0a6c56e867a8063000400d80590062007a01ac02b00ce2564354803a806304f401d80db0d5203b2017c019005b019c0508058804b303c05d4023829a13940e78ab480270aac020401185ba022a007c1cb03690036162803480171a9400b86a7003203b2003c019002e0e6c00c801700160e74003400b8032005c00682df191e02d41a481830022002c1a4846b09ee0c84012400b8032005c00682df191e02d4643807f01d6000c00581490afa06fa005c019002e003416f8c8f016a0d240c18011190e02443bd80af00fe03ac2828013001e00fc03882eb0e761f4433e85bb0b3a009487d81c11e9e002c1498285005e086c01b806500cd004e001857d1e6900460018019002e01fc1fd400d8032005c1ce839b000e04b4006805708a21a9408184210b4a0fcc2cb87010085003600c801707360e74096800701d6000c16f802d062600c404886b70a0a167479a90fb03820dc401f80130022097c0b9800d00463d3c0058e6b0c8e07c2009c0710ef6004c01b803d060100c60168019002e03ac00181a70d6d00b600c8017073a04b400380eb05be009c029859d1e6a00fc043804103a637d2012c2350cc239aa008c5d90ba60042011c50502220c4c008401d85f61ef200ac449003d003e15282ab0091000601280eb00b2000401d8091001e17a41ab87e10fa200c2000c00f0d321a5c3548611009a024400082d305f20bec00a90c705f6000c013801d204a43640288073073200b200ac003051a313c251849d1e0a009c7b18015008e008c02a40478b8604840204015808e14ac00a404d84aa016c12a800f000604cc87681710c8a16643594043864a39aa007c2fb000200dc026800301d6003c036812905b20004034802700b2005c021803b0ce2193c34e86a705f2018c20b80810056028c02084e50b8605e40f681ef1c820574722404381d60164001804300d1013600180eb0d52009403480590076010e61287cf006301e40194025800200da011c04f0a5625ea007c2f9000600c40008023004a003c0218133004e0134028859d00e5014673f8eb302c2380a026c027001e00dc2cc8ebd00e6396c07f804080870b640dd8031836e0672012c0230006000416c81bb045e050401290251d7a04741cd839908da00b43538572804b08bc012402d80ee0fd40188ec4804b16741cc8027041e144c353905e80470b640bc828703de0cfa007c5950aa1000625f82ad049e00040118291051e003c0db804d037239d400ec20f004d003e0118291028204fc07580010982103c001824f05b243ec1a6801d0c5a1acc0168025001d008e25f80230482010c020404d826604fc0f3821511120142011c001000603ac12781e7055a12fc16c8c550046017434b806f076a3eec1918215009a06ec290807b0d66191c3228045095e017a03dc6970d621664312817108de047a037c6970006185c2ce86b280bb03ac00080230006335c00e86411f75008e267862319ae3eea000c2ad03ce000430a824f00060172000c2ad049e079c10b8001000603ac25f82d90522103c147813f0282333401283230c06071c07781b7069a1acc00ec003049e335c15686b100de40e402e8025052204a410685a5073a0fd47ec801d1cd6008a037c00303ce093c66b80eb055a0b6487d8fbb0c5a33bc016802f00de04a401385a5041d01be12083df07b610c402fc36700f5010e20785e901220aac02186b100fa00aa02ec1e71941010e075805900861a9c01d83c90fa2005c29580848087093c0f383430006018435983bb00de017c02e804303aa31aa037c0a307e238fa032c2df191e05440df403d8a6200e200cc093007a006c048806f057e14ac075803d00ca006404182e880df0104032c0eb007e025401b82b3012200f400d81d1054a03ac001857f003e3b742b0803b00ca132c26984c70d7a01bc033809904be198401381271cd102663de8887004d019622882e300ca3a0204ac0950121012e128811a807b0264020804b0126024401e8557054a007c223803a8133024c025803b0c7e007a025c09d0136024c081809905be019c0208179009606ec0858036813b024c048809b00ce020c240409b8122024c04d804101060bfa04dc091012619c406a8ef5006e02561f38032812703ac01f4091800601a2046c525032d022e053824480df)) (q (ReplayFast.packedGroup 4 0x28400787cf0019003e1638ee7002a0382006cc9b0065002e004801b000e0164000806701421ac400b86a70076022420c4009800203ac02c800900561ac43538017007600bc28e40098c6203ac02c80050082000401a8017093e007a002c0eb0002019c002802b055e000c034805912b200ec16b800b003605e4004803703ca170c0218d15030d002e000802d00b2019c002802b000601a4334800b006e079415485c31aba1c843e790d30cf603f4046400b800a000402c8035002e003412d800a801b067c0008067000a00ac01384e5039e0f5c82e801c8017001402c8001006a005c0cf802b00ce0abc01180270016158400f400b821200b42f390bf004a13343658e42800b00040758059005a001435884bf002e006c28e800e800b0004075802d00b201d400180690cd2019c01b81e50552001400d82c5001600ec008800d0bf2009c37686ef04c21afc396822703563892008c06700b200b42fc90b100510016002800f8d4e00ea002c00100ce001c02c82c7005a0b4c01b81e50bf21bbc3968227024a3e42000c003000a000400d400581d601a4018801700b20b440078027039e00840208013000a00dc15681e7049e004401e86a7081a00ea010c2af01d600c400b800f004e073c02c82d1050e001401b81e7049e27e400886a711d6) (ReplayFast.packedGroup 1 0x1400f80070036002401d8565000200fc0018069054a111a004c01900fe005a002c0ed00030004033800300d2001402080090036001c02c800b0056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29545 : (runProg 6 (evenMask 217) (s29545,get4 s29545 0) p29545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h28 h44 h64 h72 h76 h78 h80 h88 h103 h104 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u112 := (R u128 (R u104 (R u80 Z2481 80) 104) 128)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29545 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4131 u14 14) u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1333 u28 28),(R Z5201 u106 106),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u45 Z2305 45),Z5935,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3023,(R (R Z6833 u28 28) u68 68),Z3023,Z3023⟩⟩,⟨⟨Z455,Z4332,Z455,Z455⟩,⟨(R u93 Z1484 93),Z5351,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2517 113),(R Z6096 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u128 Z3195 128),(R (R Z7639 u28 28) u88 88),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z900,(R (R Z5059 u14 14) u78 78),Z900,Z900⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5523,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2669,Z6380,Z2669,Z2669⟩,Z3500⟩,⟨⟨(R u93 Z1083 93),(R (R Z5126 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1948 u40 40),(R (R Z5682 u103 103) u112 112),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2841,(R Z6544 u44 44),Z2841,Z2841⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4156 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1375,Z5245,Z1375,Z1375⟩,⟨(R u109 Z2326 109),(R (R Z5988 u28 28) u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3044,(R (R Z7061 u44 44) u71 71),Z3044,Z3044⟩⟩,⟨⟨(R u12 Z518 12),Z4382,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1501 29),Z5380,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2551 113),(R Z6150 u71 71),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u128 Z3292 128),(R Z7694 u28 28),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨Z933,(R (R Z5076 u14 14) u78 78),Z933,Z933⟩,⟨(R Z1759 u106 106),Z5556,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2720 113),(R Z6422 u44 44),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3563⟩,⟨⟨Z1149,(R (R (R Z5143 u14 14) u78 78) u112 112),Z1149,Z1149⟩,⟨Z2083,(R Z5743 u112 112),Z2083,Z2083⟩,⟨(R u104 Z2878 104),Z6584,(R u104 Z2878 104),(R u104 Z2878 104)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4175 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1406,(R Z5296 u106 106),Z1406,Z1406⟩,⟨(R u45 Z2393 45),(R Z6016 u68 68),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3081,(R Z7347 u28 28),Z3081,Z3081⟩⟩,⟨⟨(R Z562 u76 76),(R Z4526 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1556 29),Z5432,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2588 49),Z6198,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3318,Z7789,Z3318,Z3318⟩⟩,⟨⟨Z980,(R (R Z5093 u14 14) u78 78),Z980,Z980⟩,⟨(R Z1813 u103 103),Z5598,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2776,(R Z6458 u88 88),Z2776,Z2776⟩,Z3618⟩,⟨⟨(R (R Z1198 u71 71) u88 88),(R (R (R (R Z5165 u14 14) u78 78) u103 103) u106 106),(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨(R Z2162 u44 44),(R Z5800 u106 106),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2958,Z6654,Z2958,Z2958⟩,Z3856⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),Z4250,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1457,Z5327,Z1457,Z1457⟩,⟨(R u49 Z2496 49),(R (R Z6058 u28 28) u70 70),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u128 Z3097 128),(R Z7546 u44 44),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4672 u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1594 93),Z5477,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2639,(R Z6268 u44 44),Z2639,Z2639⟩,Z3373⟩,⟨⟨Z1008,(R (R Z5109 u14 14) u78 78),Z1008,Z1008⟩,⟨(R u104 Z1856 104),(R (R Z5633 u106 106) u112 112),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2797,(R Z6498 u28 28),Z2797,Z2797⟩,Z3675⟩,⟨⟨(R Z1227 u8 8),(R (R Z5181 u14 14) u78 78),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2236,(R (R Z5844 u106 106) u112 112),Z2236,Z2236⟩,⟨(R Z2995 u106 106),Z6694,(R Z2995 u106 106),(R Z2995 u106 106)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4136 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1347,Z5209,Z1347,Z1347⟩,⟨(R u45 Z2312 45),(R (R Z5960 u68 68) u71 71),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3028,(R (R Z6863 u44 44) u68 68),Z3028,Z3028⟩⟩,⟨⟨(R u12 Z473 12),(R Z4340 u103 103),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u93 Z1488 93),(R Z5358 u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2522,(R Z6120 u71 71),Z2522,Z2522⟩,⟨Z3209,(R (R Z7645 u44 44) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z920,(R (R Z5064 u14 14) u78 78),Z920,Z920⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5528,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2674,Z6388,Z2674,Z2674⟩,Z3527⟩,⟨⟨Z1108,(R (R (R Z5131 u14 14) u78 78) u106 106),Z1108,Z1108⟩,⟨(R Z1975 u70 70),(R Z5701 u112 112),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R (R Z2861 u40 40) u64 64),Z6552,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4162 u14 14) u78 78) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1382 u28 28),(R Z5251 u106 106),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2331 45),(R Z5993 u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3048,(R (R Z7152 u44 44) u71 71),Z3048,Z3048⟩⟩,⟨⟨Z525,Z4420,Z525,Z525⟩,⟨(R u29 Z1507 29),(R Z5402 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2555 113),(R Z6158 u71 71),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u128 Z3299 128),(R Z7703 u28 28),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨Z957,(R (R (R Z5080 u14 14) u78 78) u103 103),Z957,Z957⟩,⟨(R Z1763 u106 106),(R (R Z5561 u103 103) u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2748,Z6430,Z2748,Z2748⟩,Z3572⟩,⟨⟨Z1158,(R (R Z5147 u14 14) u78 78),Z1158,Z1158⟩,⟨(R u109 Z2122 109),(R Z5774 u112 112),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),Z6592,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4182 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1410,(R Z5306 u112 112),Z1410,Z1410⟩,⟨(R u45 Z2397 45),(R Z6024 u68 68),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u128 Z3085 128),(R Z7379 u44 44),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4608,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1566 29),Z5441,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2603 113),Z6210,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3326,(R Z7825 u44 44),Z3326,Z3326⟩⟩,⟨⟨Z986,(R (R (R Z5097 u14 14) u78 78) u112 112),Z986,Z986⟩,⟨Z1818,Z5605,Z1818,Z1818⟩,⟨Z2780,(R Z6470 u88 88),Z2780,Z2780⟩,Z3633⟩,⟨⟨Z1203,(R (R (R Z5169 u14 14) u78 78) u103 103),Z1203,Z1203⟩,⟨Z2206,Z5812,Z2206,Z2206⟩,⟨Z2963,Z6662,Z2963,Z2963⟩,Z3864⟩⟩,⟨⟨⟨Z319,Z4276,Z319,Z319⟩,⟨(R Z1465 u76 76),(R Z5332 u103 103),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u49 Z2505 49),(R Z6068 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7571 u44 44) u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z776 u71 71),Z4692,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5484 u103 103),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2648,Z6278,Z2648,Z2648⟩,Z3434⟩,⟨⟨Z1030,(R (R Z5113 u14 14) u78 78),Z1030,Z1030⟩,⟨Z1871,(R Z5645 u112 112),Z1871,Z1871⟩,⟨Z2817,(R Z6510 u28 28),Z2817,Z2817⟩,Z3706⟩,⟨⟨(R u93 Z1286 93),(R (R (R Z5185 u14 14) u78 78) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2240,(R Z5853 u112 112),Z2240,Z2240⟩,⟨Z2999,(R (R Z6795 u28 28) u68 68),Z2999,Z2999⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4142 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1353,Z5229,Z1353,Z1353⟩,⟨(R u109 Z2317 109),(R Z5968 u68 68),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3032,(R Z6876 u68 68),Z3032,Z3032⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4358,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1492 93),Z5363,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2526 49),(R (R Z6128 u28 28) u71 71),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3233 u64 64),(R (R Z7667 u44 44) u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z924,(R (R (R Z5068 u14 14) u78 78) u112 112),Z924,Z924⟩,⟨Z1723,(R Z5537 u112 112),Z1723,Z1723⟩,⟨Z2678,(R Z6402 u88 88),Z2678,Z2678⟩,Z3538⟩,⟨⟨Z1117,(R (R Z5135 u14 14) u78 78),Z1117,Z1117⟩,⟨Z1996,(R Z5717 u103 103),Z1996,Z1996⟩,⟨(R (R Z2866 u40 40) u64 64),Z6560,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4167 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1388,Z5282,Z1388,Z1388⟩,⟨(R u45 Z2337 45),(R (R Z6002 u44 44) u68 68),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3052,(R (R Z7231 u44 44) u88 88),Z3052,Z3052⟩⟩,⟨⟨Z554,(R Z4442 u106 106),Z554,Z554⟩,⟨(R u93 Z1530 93),(R Z5411 u112 112),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2574,Z6182,Z2574,Z2574⟩,⟨(R u128 Z3308 128),(R (R Z7716 u28 28) u44 44),(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩,⟨⟨Z962,(R (R Z5084 u14 14) u78 78),Z962,Z962⟩,⟨Z1782,Z5573,Z1782,Z1782⟩,⟨Z2754,Z6438,Z2754,Z2754⟩,Z3589⟩,⟨⟨Z1167,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1167,Z1167⟩,⟨Z2145,(R Z5780 u112 112),Z2145,Z2145⟩,⟨(R u113 Z2928 113),(R Z6632 u44 44),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R (R Z4187 u14 14) u78 78),(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨Z1441,Z5314,Z1441,Z1441⟩,⟨(R u109 Z2424 109),(R Z6036 u70 70),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u128 Z3089 128),(R Z7494 u44 44),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z618,(R (R Z4632 u103 103) u112 112),Z618,Z618⟩,⟨(R u93 Z1580 93),(R Z5449 u112 112),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2613 113),Z6238,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3339⟩,⟨⟨Z992,(R (R Z5101 u14 14) u78 78),Z992,Z992⟩,⟨Z1834,(R Z5620 u112 112),Z1834,Z1834⟩,⟨Z2784,(R Z6478 u88 88),Z2784,Z2784⟩,Z3642⟩,⟨⟨Z1210,(R (R (R (R Z5173 u14 14) u78 78) u106 106) u112 112),Z1210,Z1210⟩,⟨(R Z2214 u44 44),(R Z5824 u103 103),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2973,Z6674,Z2973,Z2973⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4300,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1471 29),Z5338,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2509 113),(R Z6080 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7612 u44 44),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4709,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5500 u112 112),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2652,(R Z6356 u88 88),Z2652,Z2652⟩,Z3464⟩,⟨⟨(R (R Z1040 u68 68) u88 88),(R (R Z5118 u14 14) u78 78),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R u109 Z1905 109),Z5654,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2831,(R Z6518 u28 28),Z2831,Z2831⟩,Z3719⟩,⟨⟨(R u93 Z1299 93),(R (R Z5189 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z5863 u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3008,(R (R (R Z6818 u28 28) u68 68) u88 88),Z3008,Z3008⟩,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4146 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1357,Z5236,Z1357,Z1357⟩,⟨(R u109 Z2322 109),(R Z5980 u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3037,(R (R Z6994 u44 44) u70 70),Z3037,Z3037⟩⟩,⟨⟨Z512,Z4368,Z512,Z512⟩,⟨(R u93 Z1496 93),(R Z5375 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2531 49),(R Z6136 u71 71),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u128 Z3243 128),(R Z7680 u88 88),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z929,(R (R Z5072 u14 14) u78 78),Z929,Z929⟩,⟨Z1735,(R Z5551 u103 103),Z1735,Z1735⟩,⟨(R u49 Z2687 49),Z6410,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3545⟩,⟨⟨(R (R Z1145 u70 70) u88 88),(R (R Z5139 u14 14) u78 78),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R u104 (R u72 Z2069 72) 104),(R (R Z5727 u103 103) u112 112),(R u104 (R u72 Z2069 72) 104),(R u104 (R u72 Z2069 72) 104)⟩,⟨(R u128 Z2871 128),(R Z6576 u44 44),(R u128 Z2871 128),(R u128 Z2871 128)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4171 u14 14) u78 78) u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1400,(R Z5288 u103 103),Z1400,Z1400⟩,⟨(R u45 Z2383 45),(R Z6008 u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),(R Z7313 u44 44),(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z558,Z4466,Z558,Z558⟩,⟨(R Z1552 u78 78),Z5422,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2578 49),(R Z6189 u28 28),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R u128 (R Z3314 u112 112) 128),(R Z7734 u44 44),(R u128 (R Z3314 u112 112) 128),(R u128 (R Z3314 u112 112) 128)⟩⟩,⟨⟨Z970,(R (R Z5088 u14 14) u78 78),Z970,Z970⟩,⟨Z1789,Z5586,Z1789,Z1789⟩,⟨Z2769,(R (R Z6450 u28 28) u88 88),Z2769,Z2769⟩,Z3614⟩,⟨⟨Z1192,(R (R Z5161 u14 14) u78 78),Z1192,Z1192⟩,⟨(R Z2157 u44 44),(R (R Z5791 u103 103) u112 112),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2942,(R Z6640 u44 44),Z2942,Z2942⟩,Z3850⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4202,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1448,Z5323,Z1448,Z1448⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6050 u70 70),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3093,(R Z7516 u28 28),Z3093,Z3093⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4652 u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1590 93),Z5464,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2617 113),(R Z6252 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3353⟩,⟨⟨Z999,(R (R Z5105 u14 14) u78 78),Z999,Z999⟩,⟨(R u104 Z1849 104),(R Z5628 u103 103),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2789,(R Z6486 u88 88),Z2789,Z2789⟩,Z3649⟩,⟨⟨Z1219,(R (R (R Z5177 u14 14) u78 78) u106 106),Z1219,Z1219⟩,⟨Z2224,(R (R Z5831 u103 103) u112 112),Z2224,Z2224⟩,⟨Z2987,Z6682,Z2987,Z2987⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z440 65),Z4316,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1475 29),Z5342,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2513 113),(R Z6088 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3179 u64 64),(R (R Z7634 u28 28) u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4722,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5512,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨Z2661,Z6366,Z2661,Z2661⟩,Z3489⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z5122 u14 14) u78 78) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1930,Z5661,Z1930,Z1930⟩,⟨(R Z2837 u103 103),(R Z6528 u28 28),(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z3735⟩,⟨⟨Z1327,Z5193,Z1327,Z1327⟩,⟨(R u45 Z2298 45),(R Z5867 u112 112),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3017,(R (R Z6823 u68 68) u88 88),Z3017,Z3017⟩,(R (R Z4126 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4132 u14 14) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1341,(R Z5203 u112 112),Z1341,Z1341⟩,⟨(R u45 Z2306 45),(R (R Z5954 u68 68) u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3024,(R (R Z6834 u28 28) u68 68),Z3024,Z3024⟩⟩,⟨⟨Z459,Z4334,Z459,Z459⟩,⟨(R u93 Z1485 93),Z5352,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2518 113),(R Z6106 u71 71),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u128 Z3197 128),(R (R Z7640 u28 28) u88 88),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z906,(R (R Z5060 u14 14) u78 78),Z906,Z906⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5524 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2670,Z6382,Z2670,Z2670⟩,Z3501⟩,⟨⟨Z1091,(R (R Z5127 u14 14) u78 78),Z1091,Z1091⟩,⟨(R u104 Z1951 104),(R Z5684 u103 103),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2844,Z6546,Z2844,Z2844⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4158 u14 14) u78 78) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1378,Z5248,Z1378,Z1378⟩,⟨(R u109 Z2328 109),(R Z5989 u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3045,(R (R Z7100 u44 44) u71 71),Z3045,Z3045⟩⟩,⟨⟨(R u12 Z519 12),Z4383,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1502 29),Z5381,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2552 113),(R Z6152 u71 71),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u128 Z3294 128),(R (R Z7698 u28 28) u44 44),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨Z934,(R (R Z5077 u14 14) u78 78),Z934,Z934⟩,⟨(R Z1760 u106 106),Z5557,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2731,(R Z6424 u44 44),Z2731,Z2731⟩,Z3564⟩,⟨⟨Z1151,(R (R Z5144 u14 14) u78 78),Z1151,Z1151⟩,⟨(R u45 Z2084 45),Z5750,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u128 (R u104 Z2880 104) 128),Z6586,(R u128 (R u104 Z2880 104) 128),(R u128 (R u104 Z2880 104) 128)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4176 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1407,Z5302,Z1407,Z1407⟩,⟨(R u45 Z2394 45),(R Z6018 u68 68),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3082,(R Z7349 u28 28),Z3082,Z3082⟩⟩,⟨⟨(R Z563 u76 76),Z4532,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1557 29),(R Z5435 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2589 49),Z6200,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3319,(R Z7819 u44 44),Z3319,Z3319⟩⟩,⟨⟨Z983,(R (R (R Z5094 u14 14) u78 78) u103 103),Z983,Z983⟩,⟨(R Z1814 u103 103),(R Z5600 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2777,(R Z6460 u88 88),Z2777,Z2777⟩,Z3619⟩,⟨⟨(R (R Z1199 u71 71) u88 88),(R (R (R Z5166 u14 14) u78 78) u103 103),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨Z2189,Z5803,Z2189,Z2189⟩,⟨Z2959,Z6656,Z2959,Z2959⟩,Z3858⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4254,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1460 u76 76),Z5328,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u49 Z2497 49),(R (R Z6060 u28 28) u70 70),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3098,(R Z7550 u44 44),Z3098,Z3098⟩⟩,⟨⟨(R Z748 u16 16),(R Z4676 u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1595 93),Z5478,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2645,Z6270,Z2645,Z2645⟩,Z3375⟩,⟨⟨Z1017,(R (R (R Z5110 u14 14) u78 78) u112 112),Z1017,Z1017⟩,⟨Z1858,(R Z5634 u106 106),Z1858,Z1858⟩,⟨Z2801,(R Z6500 u28 28),Z2801,Z2801⟩,Z3680⟩,⟨⟨Z1254,(R (R Z5182 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2237,(R (R Z5845 u106 106) u112 112),Z2237,Z2237⟩,⟨(R Z2996 u106 106),Z6696,(R Z2996 u106 106),(R Z2996 u106 106)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4137 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1348,Z5223,Z1348,Z1348⟩,⟨(R u109 Z2313 109),(R Z5962 u68 68),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3029,(R (R Z6865 u44 44) u68 68),Z3029,Z3029⟩⟩,⟨⟨(R u12 Z474 12),Z4346,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u93 Z1489 93),Z5359,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2523 49),(R (R Z6122 u71 71) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3211,(R Z7646 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z921,(R (R (R Z5065 u14 14) u78 78) u103 103),Z921,Z921⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5529,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2675,Z6390,Z2675,Z2675⟩,Z3528⟩,⟨⟨Z1111,(R (R Z5132 u14 14) u78 78),Z1111,Z1111⟩,⟨Z1989,Z5711,Z1989,Z1989⟩,⟨(R Z2862 u64 64),Z6554,(R Z2862 u64 64),(R Z2862 u64 64)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4163 u14 14) u78 78) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1383 u28 28),(R Z5269 u103 103),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2332 45),(R Z5994 u68 68),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3049,(R Z7165 u71 71),Z3049,Z3049⟩⟩,⟨⟨Z531,Z4422,Z531,Z531⟩,⟨(R u29 Z1509 29),(R Z5403 u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2556 113),(R Z6160 u71 71),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u128 Z3301 128),(R (R Z7712 u28 28) u44 44),(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩,⟨⟨Z958,(R (R (R Z5081 u14 14) u78 78) u106 106),Z958,Z958⟩,⟨Z1765,(R Z5565 u103 103),Z1765,Z1765⟩,⟨Z2749,Z6432,Z2749,Z2749⟩,Z3574⟩,⟨⟨Z1160,(R (R (R Z5150 u14 14) u78 78) u106 106),Z1160,Z1160⟩,⟨(R u109 Z2128 109),Z5777,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u49 Z2907 49),Z6594,(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4183 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1411,Z5307,Z1411,Z1411⟩,⟨(R u45 Z2398 45),(R (R Z6030 u70 70) u71 71),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3086,Z7390,Z3086,Z3086⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4620,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1567 29),Z5444,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2604 113),Z6212,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3327,Z7835,Z3327,Z3327⟩⟩,⟨⟨Z988,(R (R Z5098 u14 14) u78 78),Z988,Z988⟩,⟨Z1821,Z5606,Z1821,Z1821⟩,⟨Z2781,(R Z6472 u88 88),Z2781,Z2781⟩,Z3635⟩,⟨⟨Z1205,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1205,Z1205⟩,⟨Z2209,Z5813,Z2209,Z2209⟩,⟨Z2965,Z6664,Z2965,Z2965⟩,Z3866⟩⟩,⟨⟨⟨Z320,(R Z4293 u112 112),Z320,Z320⟩,⟨(R u29 Z1468 29),(R Z5333 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2506 113),(R (R Z6074 u44 44) u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7572 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4694 u112 112),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5486 u103 103),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2649,Z6280,Z2649,Z2649⟩,Z3460⟩,⟨⟨(R (R Z1036 u68 68) u88 88),(R (R Z5114 u14 14) u78 78),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u45 Z1873 45),(R Z5646 u112 112),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2820,(R Z6512 u28 28),Z2820,Z2820⟩,Z3708⟩,⟨⟨(R u93 Z1287 93),(R (R (R Z5186 u14 14) u78 78) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2241,(R Z5854 u112 112),Z2241,Z2241⟩,⟨Z3000,(R (R Z6806 u68 68) u88 88),Z3000,Z3000⟩,(R Z3942 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4143 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1354,(R Z5230 u112 112),Z1354,Z1354⟩,⟨(R u109 Z2318 109),(R Z5974 u68 68),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3033,(R (R Z6910 u44 44) u70 70),Z3033,Z3033⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4359,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1493 93),(R Z5368 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2528 49),(R Z6130 u71 71),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3234 u64 64),(R (R Z7669 u44 44) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z926,(R (R Z5069 u14 14) u78 78),Z926,Z926⟩,⟨Z1729,(R Z5543 u103 103),Z1729,Z1729⟩,⟨Z2679,(R Z6404 u88 88),Z2679,Z2679⟩,Z3540⟩,⟨⟨(R (R Z1142 u70 70) u88 88),(R (R Z5136 u14 14) u78 78),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R Z1998 u40 40),Z5719,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2867,Z6562,Z2867,Z2867⟩,Z3773⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),(R (R Z4168 u14 14) u78 78),(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨Z1394,Z5283,Z1394,Z1394⟩,⟨(R u109 Z2363 109),(R (R Z6003 u44 44) u68 68),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3054,(R Z7235 u88 88),Z3054,Z3054⟩⟩,⟨⟨Z555,(R Z4450 u112 112),Z555,Z555⟩,⟨(R u93 Z1531 93),Z5414,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2575,Z6184,Z2575,Z2575⟩,⟨(R u128 (R Z3311 u112 112) 128),(R Z7718 u28 28),(R u128 (R Z3311 u112 112) 128),(R u128 (R Z3311 u112 112) 128)⟩⟩,⟨⟨Z967,(R (R Z5085 u14 14) u78 78),Z967,Z967⟩,⟨Z1783,Z5576,Z1783,Z1783⟩,⟨Z2757,Z6440,Z2757,Z2757⟩,Z3591⟩,⟨⟨Z1170,(R (R (R Z5158 u14 14) u78 78) u106 106),Z1170,Z1170⟩,⟨Z2153,Z5787,Z2153,Z2153⟩,⟨(R u113 Z2933 113),(R Z6634 u44 44),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4188 u14 14) u78 78),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1443,Z5317,Z1443,Z1443⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R Z6038 u70 70),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨(R u128 Z3090 128),(R (R Z7501 u28 28) u88 88),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4636 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1581 93),Z5450,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2614 113),Z6242,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3341⟩,⟨⟨Z993,(R (R Z5102 u14 14) u78 78),Z993,Z993⟩,⟨(R u104 Z1845 104),(R (R Z5625 u103 103) u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2785,(R Z6480 u88 88),Z2785,Z2785⟩,Z3644⟩,⟨⟨Z1212,(R (R (R Z5174 u14 14) u78 78) u106 106),Z1212,Z1212⟩,⟨Z2217,(R Z5826 u103 103),Z2217,Z2217⟩,⟨Z2976,Z6676,Z2976,Z2976⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4306,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1472 29),Z5339,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2510 113),(R Z6082 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7614 u44 44),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4712,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u128 Z1639 128),(R Z5501 u112 112),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨Z2653,(R Z6358 u28 28),Z2653,Z2653⟩,Z3465⟩,⟨⟨(R (R Z1041 u68 68) u88 88),(R (R (R Z5119 u14 14) u78 78) u103 103),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u109 Z1906 109),(R Z5655 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2834 u103 103),(R Z6520 u28 28),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z3722⟩,⟨⟨Z1304,(R (R Z5190 u14 14) u78 78),Z1304,Z1304⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z5864 u112 112),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3009,(R (R Z6819 u68 68) u88 88),Z3009,Z3009⟩,(R (R Z4122 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4147 u14 14) u78 78),Z35,Z35⟩,⟨Z1358,(R Z5239 u103 103),Z1358,Z1358⟩,⟨(R u109 Z2323 109),(R (R Z5982 u68 68) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3038,(R (R Z7016 u44 44) u70 70),Z3038,Z3038⟩⟩,⟨⟨(R u12 Z513 12),Z4374,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1497 93),Z5376,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2532 49),(R (R Z6142 u44 44) u71 71),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u128 Z3245 128),(R Z7688 u28 28),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z930,(R (R Z5073 u14 14) u78 78),Z930,Z930⟩,⟨Z1736,(R Z5552 u106 106),Z1736,Z1736⟩,⟨Z2705,Z6412,Z2705,Z2705⟩,Z3546⟩,⟨⟨(R Z1146 u70 70),(R (R (R Z5140 u14 14) u78 78) u103 103),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u104 (R u72 Z2072 72) 104),(R Z5735 u106 106),(R u104 (R u72 Z2072 72) 104),(R u104 (R u72 Z2072 72) 104)⟩,⟨(R u104 Z2872 104),Z6578,(R u104 Z2872 104),(R u104 Z2872 104)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4172 u14 14) u78 78) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1401,(R Z5289 u103 103),Z1401,Z1401⟩,⟨(R u45 Z2384 45),(R Z6010 u68 68),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R Z7332 u28 28) u88 88),(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z559 u76 76),Z4472,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1553,(R Z5424 u106 106),Z1553,Z1553⟩,⟨(R u49 Z2579 49),(R Z6191 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R u128 (R Z3315 u112 112) 128),(R Z7748 u44 44),(R u128 (R Z3315 u112 112) 128),(R u128 (R Z3315 u112 112) 128)⟩⟩,⟨⟨Z971,(R (R Z5089 u14 14) u78 78),Z971,Z971⟩,⟨Z1791,Z5587,Z1791,Z1791⟩,⟨Z2770,(R (R Z6452 u28 28) u88 88),Z2770,Z2770⟩,Z3615⟩,⟨⟨(R (R Z1195 u71 71) u88 88),(R (R Z5162 u14 14) u78 78),(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨(R Z2158 u44 44),(R Z5793 u103 103),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2946,(R Z6644 u44 44),Z2946,Z2946⟩,Z3852⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4212,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1450,Z5324,Z1450,Z1450⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R Z6052 u70 70),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,⟨Z3094,(R Z7517 u28 28),Z3094,Z3094⟩⟩,⟨⟨Z724,(R Z4660 u106 106),Z724,Z724⟩,⟨(R u93 Z1591 93),(R Z5473 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2626,Z6254,Z2626,Z2626⟩,Z3357⟩,⟨⟨Z1001,(R (R Z5106 u14 14) u78 78),Z1001,Z1001⟩,⟨(R u104 Z1850 104),(R Z5629 u103 103),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2790,(R Z6488 u88 88),Z2790,Z2790⟩,Z3651⟩,⟨⟨(R Z1222 u8 8),(R (R (R Z5178 u14 14) u78 78) u112 112),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2225,(R Z5833 u103 103),Z2225,Z2225⟩,⟨Z2990,Z6684,Z2990,Z2990⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4318,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1476 29),(R Z5347 u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2514 113),(R Z6090 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3180 u64 64),(R (R (R Z7636 u28 28) u44 44) u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4732,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5516 u112 112),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨Z2662,Z6368,Z2662,Z2662⟩,Z3491⟩,⟨⟨(R u93 Z1076 93),(R (R Z5123 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1943,(R Z5667 u112 112),Z1943,Z1943⟩,⟨(R Z2838 u103 103),Z6534,(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z3737⟩,⟨⟨(R Z1328 u28 28),Z5196,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u45 Z2299 45),(R Z5879 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3018,(R (R Z6829 u28 28) u68 68),Z3018,Z3018⟩,(R (R Z4128 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4134 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1342,Z5204,Z1342,Z1342⟩,⟨(R u45 Z2307 45),(R (R Z5956 u68 68) u70 70),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3025,(R (R Z6841 u44 44) u68 68),Z3025,Z3025⟩⟩,⟨⟨(R u12 Z462 12),Z4336,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u93 Z1486 93),Z5353,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2519 113),(R Z6114 u71 71),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u128 Z3198 128),(R (R Z7641 u28 28) u88 88),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z907,(R (R Z5061 u14 14) u78 78),Z907,Z907⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5526,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2672,Z6384,Z2672,Z2672⟩,Z3505⟩,⟨⟨Z1095,(R (R Z5129 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u104 Z1961 104),(R Z5685 u103 103),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2847,Z6548,Z2847,Z2847⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4159 u14 14) u78 78) u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1380,Z5249,Z1380,Z1380⟩,⟨Z2329,(R Z5990 u68 68),Z2329,Z2329⟩,⟨Z3046,(R (R (R Z7107 u28 28) u71 71) u88 88),Z3046,Z3046⟩⟩,⟨⟨(R u12 Z522 12),Z4384,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1504 29),(R Z5393 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2553 113),(R Z6154 u71 71),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u128 Z3295 128),(R Z7699 u28 28),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨Z936,(R (R Z5078 u14 14) u78 78),Z936,Z936⟩,⟨Z1761,Z5558,Z1761,Z1761⟩,⟨Z2734,Z6426,Z2734,Z2734⟩,Z3566⟩,⟨⟨Z1154,(R (R Z5145 u14 14) u78 78),Z1154,Z1154⟩,⟨Z2107,Z5752,Z2107,Z2107⟩,⟨(R u128 (R u104 Z2883 104) 128),Z6588,(R u128 (R u104 Z2883 104) 128),(R u128 (R u104 Z2883 104) 128)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4178 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1408,(R Z5303 u112 112),Z1408,Z1408⟩,⟨(R u45 Z2395 45),(R Z6020 u68 68),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 Z3083 128),(R Z7350 u28 28),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z564,Z4546,Z564,Z564⟩,⟨(R u29 Z1564 29),Z5437,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2591 49),(R Z6206 u44 44),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3320,(R Z7820 u44 44),Z3320,Z3320⟩⟩,⟨⟨Z984,(R (R (R Z5095 u14 14) u78 78) u106 106),Z984,Z984⟩,⟨Z1815,(R Z5601 u106 106),Z1815,Z1815⟩,⟨Z2778,(R (R Z6466 u44 44) u88 88),Z2778,Z2778⟩,Z3620⟩,⟨⟨(R Z1200 u71 71),(R (R (R (R Z5167 u14 14) u78 78) u103 103) u112 112),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z2203,(R Z5807 u112 112),Z2203,Z2203⟩,⟨Z2961,Z6658,Z2961,Z2961⟩,Z3860⟩⟩,⟨⟨⟨Z315,Z4257,Z315,Z315⟩,⟨(R Z1462 u76 76),Z5329,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u49 Z2498 49),(R Z6062 u70 70),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3102,Z7559,Z3102,Z3102⟩⟩,⟨⟨Z750,Z4680,Z750,Z750⟩,⟨Z1606,Z5479,Z1606,Z1606⟩,⟨Z2646,Z6272,Z2646,Z2646⟩,Z3382⟩,⟨⟨Z1019,(R (R Z5111 u14 14) u78 78),Z1019,Z1019⟩,⟨(R u104 Z1861 104),(R Z5643 u112 112),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2807,(R (R Z6506 u28 28) u44 44),Z2807,Z2807⟩,Z3684⟩,⟨⟨(R u29 Z1255 29),(R (R (R Z5183 u14 14) u78 78) u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2238,(R Z5849 u106 106),Z2238,Z2238⟩,⟨(R Z2997 u106 106),(R (R (R Z6741 u44 44) u68 68) u71 71),(R Z2997 u106 106),(R Z2997 u106 106)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4138 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1349,Z5226,Z1349,Z1349⟩,⟨(R u109 Z2314 109),(R Z5964 u68 68),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3030,(R (R Z6866 u44 44) u68 68),Z3030,Z3030⟩⟩,⟨⟨(R u12 Z475 12),Z4354,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1490 93),Z5361,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2524 49),(R (R Z6124 u71 71) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3228,(R (R Z7653 u44 44) u88 88),Z3228,Z3228⟩⟩,⟨⟨Z922,(R (R (R Z5066 u14 14) u78 78) u106 106),Z922,Z922⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5531,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2676,Z6392,Z2676,Z2676⟩,Z3531⟩,⟨⟨Z1114,(R (R (R Z5133 u14 14) u78 78) u112 112),Z1114,Z1114⟩,⟨Z1990,Z5713,Z1990,Z1990⟩,⟨(R (R Z2864 u40 40) u64 64),Z6556,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4164 u14 14) u78 78) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1384 u28 28),Z5273,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2334 45),(R Z5996 u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3050,(R Z7203 u88 88),Z3050,Z3050⟩⟩,⟨⟨Z550,Z4425,Z550,Z550⟩,⟨(R u93 Z1527 93),(R Z5408 u112 112),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2557 113),(R Z6162 u71 71),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u128 Z3303 128),(R (R Z7714 u28 28) u44 44),(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩,⟨⟨Z959,(R (R Z5082 u14 14) u78 78),Z959,Z959⟩,⟨Z1770,(R Z5568 u106 106),Z1770,Z1770⟩,⟨Z2750,Z6434,Z2750,Z2750⟩,Z3575⟩,⟨⟨Z1164,(R (R Z5151 u14 14) u78 78),Z1164,Z1164⟩,⟨(R Z2133 u106 106),Z5778,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2921 113),Z6596,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4184 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1412,Z5309,Z1412,Z1412⟩,⟨(R u109 Z2420 109),(R (R Z6032 u70 70) u71 71),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3087,(R Z7489 u88 88),Z3087,Z3087⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R Z4624 u103 103) u106 106),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1568 29),Z5445,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2605 113),Z6214,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3333,Z7844,Z3333,Z3333⟩⟩,⟨⟨Z989,(R (R Z5099 u14 14) u78 78),Z989,Z989⟩,⟨Z1822,Z5616,Z1822,Z1822⟩,⟨Z2782,(R Z6474 u88 88),Z2782,Z2782⟩,Z3639⟩,⟨⟨Z1206,(R (R (R Z5171 u14 14) u78 78) u103 103),Z1206,Z1206⟩,⟨(R Z2211 u44 44),(R (R Z5821 u103 103) u106 106),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2967,Z6666,Z2967,Z2967⟩,Z3868⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z4294 u112 112),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1469 29),(R Z5335 u112 112),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2507 113),(R (R Z6076 u44 44) u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7581 u28 28) u44 44),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R u80 (R (R Z826 u76 76) u78 78) 80) u112 112),(R Z4696 u112 112),(R (R u80 (R (R Z826 u76 76) u78 78) 80) u112 112),(R (R u80 (R (R Z826 u76 76) u78 78) 80) u112 112)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5494 u112 112),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2650,Z6350,Z2650,Z2650⟩,Z3462⟩,⟨⟨(R Z1037 u88 88),(R (R Z5115 u14 14) u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u45 Z1879 45),Z5652,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2822,(R Z6514 u28 28),Z2822,Z2822⟩,Z3710⟩,⟨⟨(R u93 Z1292 93),(R (R Z5187 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2276,(R Z5856 u112 112),Z2276,Z2276⟩,⟨Z3005,(R (R Z6807 u28 28) u68 68),Z3005,Z3005⟩,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4144 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1355,Z5232,Z1355,Z1355⟩,⟨(R u109 Z2320 109),(R Z5976 u68 68),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3034,(R (R Z6925 u44 44) u70 70),Z3034,Z3034⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4364,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1494 93),Z5370,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2529 49),(R Z6132 u71 71),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3235 u64 64),(R (R Z7670 u44 44) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z927,(R (R Z5070 u14 14) u78 78),Z927,Z927⟩,⟨Z1730,Z5547,Z1730,Z1730⟩,⟨Z2680,(R Z6406 u28 28),Z2680,Z2680⟩,Z3542⟩,⟨⟨(R Z1143 u88 88),(R (R Z5137 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1999 u40 40),(R Z5720 u112 112),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u128 Z2868 128),Z6564,(R u128 Z2868 128),(R u128 Z2868 128)⟩,Z3774⟩⟩,⟨⟨⟨Z88,(R (R (R Z4169 u14 14) u78 78) u112 112),Z88,Z88⟩,⟨Z1395,Z5284,Z1395,Z1395⟩,⟨(R (R (R Z2381 u78 78) u106 106) u112 112),(R (R Z6004 u44 44) u68 68),(R (R (R Z2381 u78 78) u106 106) u112 112),(R (R (R Z2381 u78 78) u106 106) u112 112)⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z7244 u28 28),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z556,Z4458,Z556,Z556⟩,⟨(R u93 Z1533 93),Z5418,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2576 49),(R Z6186 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R u128 Z3312 128),(R Z7724 u28 28),(R u128 Z3312 128),(R u128 Z3312 128)⟩⟩,⟨⟨Z968,(R (R Z5086 u14 14) u78 78),Z968,Z968⟩,⟨Z1787,(R Z5577 u112 112),Z1787,Z1787⟩,⟨Z2764,Z6442,Z2764,Z2764⟩,Z3595⟩,⟨⟨Z1172,(R (R Z5159 u14 14) u78 78),Z1172,Z1172⟩,⟨Z2154,Z5788,Z2154,Z2154⟩,⟨(R u113 Z2934 113),(R Z6636 u44 44),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3843⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4194,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1444,Z5318,Z1444,Z1444⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R Z6046 u70 70),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨(R u128 Z3091 128),(R (R Z7505 u44 44) u88 88),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4644 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1582 93),Z5452,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2615 113),Z6244,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3351⟩,⟨⟨Z995,(R (R Z5103 u14 14) u78 78),Z995,Z995⟩,⟨Z1846,(R Z5626 u103 103),Z1846,Z1846⟩,⟨Z2786,(R Z6482 u88 88),Z2786,Z2786⟩,Z3645⟩,⟨⟨Z1214,(R (R (R Z5175 u14 14) u78 78) u106 106),Z1214,Z1214⟩,⟨Z2220,(R Z5827 u103 103),Z2220,Z2220⟩,⟨Z2979,Z6678,Z2979,Z2979⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4310,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1473 29),Z5340,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2511 113),(R Z6084 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7625,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4716,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5502 u112 112),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨Z2654,(R Z6360 u28 28),Z2654,Z2654⟩,Z3467⟩,⟨⟨Z1042,(R (R (R Z5120 u14 14) u78 78) u106 106),Z1042,Z1042⟩,⟨(R Z1920 u103 103),Z5659,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2835,(R Z6524 u28 28),Z2835,Z2835⟩,Z3724⟩,⟨⟨Z1307,(R (R Z5191 u14 14) u78 78),Z1307,Z1307⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z5865 u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3011,(R (R Z6820 u68 68) u88 88),Z3011,Z3011⟩,(R (R Z4123 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4148 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1359,(R Z5242 u112 112),Z1359,Z1359⟩,⟨(R u109 Z2324 109),(R (R Z5984 u68 68) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3042,(R (R Z7019 u44 44) u70 70),Z3042,Z3042⟩⟩,⟨⟨(R u12 Z515 12),Z4378,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1498 93),(R Z5377 u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2549 113),(R Z6146 u71 71),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3263,(R (R Z7690 u28 28) u44 44),Z3263,Z3263⟩⟩,⟨⟨Z931,(R (R Z5074 u14 14) u78 78),Z931,Z931⟩,⟨Z1737,(R Z5554 u112 112),Z1737,Z1737⟩,⟨(R u113 Z2708 113),Z6414,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3547⟩,⟨⟨(R (R Z1147 u70 70) u88 88),(R (R (R Z5141 u14 14) u78 78) u106 106),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u104 (R u72 Z2075 72) 104),(R Z5736 u106 106),(R u104 (R u72 Z2075 72) 104),(R u104 (R u72 Z2075 72) 104)⟩,⟨(R u128 (R u104 Z2874 104) 128),Z6580,(R u128 (R u104 Z2874 104) 128),(R u128 (R u104 Z2874 104) 128)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4173 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1403,(R Z5291 u103 103),Z1403,Z1403⟩,⟨(R u45 Z2385 45),(R Z6012 u68 68),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u128 Z3079 128),(R (R Z7336 u44 44) u88 88),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R Z560 u76 76),Z4520,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1554 29),(R Z5426 u112 112),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2586 49),(R Z6192 u28 28),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R u128 (R Z3316 u112 112) 128),Z7761,(R u128 (R Z3316 u112 112) 128),(R u128 (R Z3316 u112 112) 128)⟩⟩,⟨⟨Z972,(R (R Z5090 u14 14) u78 78),Z972,Z972⟩,⟨Z1799,(R Z5590 u103 103),Z1799,Z1799⟩,⟨Z2773,(R Z6454 u88 88),Z2773,Z2773⟩,Z3616⟩,⟨⟨(R Z1196 u88 88),(R (R Z5163 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2159 u44 44),(R Z5794 u103 103),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2949,(R Z6646 u44 44),Z2949,Z2949⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z4213,(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨Z1452,Z5325,Z1452,Z1452⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R Z6054 u70 70) u88 88),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,⟨(R u128 Z3095 128),(R Z7519 u28 28),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4662 u106 106),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1592 93),(R Z5474 u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2628,Z6256,Z2628,Z2628⟩,Z3359⟩,⟨⟨Z1002,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1002,Z1002⟩,⟨Z1852,(R Z5630 u103 103),Z1852,Z1852⟩,⟨Z2795,(R Z6494 u28 28),Z2795,Z2795⟩,Z3668⟩,⟨⟨Z1223,(R (R Z5179 u14 14) u78 78),Z1223,Z1223⟩,⟨Z2231,(R Z5834 u103 103),Z2231,Z2231⟩,⟨(R Z2993 u106 106),Z6690,(R Z2993 u106 106),(R Z2993 u106 106)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z446 65),Z4322,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1477 29),Z5348,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2515 113),(R Z6092 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3181 u64 64),(R (R Z7637 u28 28) u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z883,(R (R Z5057 u14 14) u78 78),Z883,Z883⟩,⟨Z1659,Z5521,Z1659,Z1659⟩,⟨Z2663,(R Z6374 u44 44),Z2663,Z2663⟩,Z3495⟩,⟨⟨(R u93 Z1077 93),(R (R Z5124 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1945 u40 40),Z5671,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2839 u103 103),Z6536,(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3738⟩,⟨⟨(R Z1329 u28 28),Z5198,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u45 Z2301 45),(R Z5910 u28 28),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3020,(R (R Z6830 u28 28) u68 68),Z3020,Z3020⟩,(R (R Z4129 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4135 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1345,Z5207,Z1345,Z1345⟩,⟨(R u45 Z2308 45),(R (R Z5958 u68 68) u71 71),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3026,(R (R Z6849 u44 44) u68 68),Z3026,Z3026⟩⟩,⟨⟨(R u12 Z463 12),(R Z4338 u103 103),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u93 Z1487 93),(R Z5356 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2521 113),(R Z6118 u71 71),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u128 Z3200 128),(R Z7643 u88 88),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z908,(R (R Z5062 u14 14) u78 78),Z908,Z908⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5527 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2673,Z6386,Z2673,Z2673⟩,Z3506⟩,⟨⟨Z1107,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1107,Z1107⟩,⟨(R u104 Z1962 104),(R Z5692 u106 106),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2853,Z6550,Z2853,Z2853⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4160 u14 14) u78 78) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1381 u28 28),(R Z5250 u103 103),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2330 45),(R Z5992 u68 68),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3047,(R (R Z7124 u28 28) u71 71),Z3047,Z3047⟩⟩,⟨⟨Z524,Z4408,Z524,Z524⟩,⟨(R u29 Z1505 29),(R Z5400 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2554 113),(R Z6156 u71 71),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u128 Z3297 128),(R Z7702 u28 28),(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩,⟨⟨Z941,(R (R Z5079 u14 14) u78 78),Z941,Z941⟩,⟨(R Z1762 u106 106),(R Z5560 u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2742,Z6428,Z2742,Z2742⟩,Z3570⟩,⟨⟨Z1155,(R (R Z5146 u14 14) u78 78),Z1155,Z1155⟩,⟨(R u109 Z2121 109),(R Z5773 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2893,Z6590,Z2893,Z2893⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4180 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1409,(R Z5304 u112 112),Z1409,Z1409⟩,⟨(R u45 Z2396 45),(R Z6022 u68 68),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u128 Z3084 128),(R Z7363 u44 44),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4596 u106 106),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1565 29),(R Z5438 u112 112),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2602 113),(R Z6208 u44 44),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3325,(R Z7824 u44 44),Z3325,Z3325⟩⟩,⟨⟨Z985,(R (R Z5096 u14 14) u78 78),Z985,Z985⟩,⟨(R Z1817 u103 103),Z5604,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2779,(R (R Z6468 u44 44) u88 88),Z2779,Z2779⟩,Z3632⟩,⟨⟨Z1202,(R (R (R Z5168 u14 14) u78 78) u103 103),Z1202,Z1202⟩,⟨Z2204,(R Z5809 u112 112),Z2204,Z2204⟩,⟨Z2962,Z6660,Z2962,Z2962⟩,Z3861⟩⟩,⟨⟨⟨Z316,Z4265,Z316,Z316⟩,⟨(R Z1464 u76 76),Z5330,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u49 Z2503 49),(R Z6066 u70 70),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3105,(R (R Z7567 u28 28) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u80 Z756 80),Z4688,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5480,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨Z2647,Z6274,Z2647,Z2647⟩,Z3385⟩,⟨⟨Z1024,(R (R Z5112 u14 14) u78 78),Z1024,Z1024⟩,⟨(R Z1868 u68 68),(R Z5644 u112 112),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2810,(R (R Z6508 u28 28) u44 44),Z2810,Z2810⟩,Z3688⟩,⟨⟨(R u93 Z1281 93),(R (R (R Z5184 u14 14) u78 78) u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2239,(R Z5852 u106 106),Z2239,Z2239⟩,⟨(R Z2998 u106 106),(R (R Z6794 u68 68) u88 88),(R Z2998 u106 106),(R Z2998 u106 106)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4140 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1350,(R Z5227 u103 103),Z1350,Z1350⟩,⟨(R u109 Z2316 109),(R Z5966 u68 68),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3031,(R (R Z6867 u44 44) u68 68),Z3031,Z3031⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4356,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1491 93),Z5362,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2525 49),(R (R Z6126 u28 28) u71 71),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3232 u64 64),(R Z7654 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z923,(R (R Z5067 u14 14) u78 78),Z923,Z923⟩,⟨Z1712,Z5532,Z1712,Z1712⟩,⟨Z2677,Z6394,Z2677,Z2677⟩,Z3536⟩,⟨⟨Z1116,(R (R Z5134 u14 14) u78 78),Z1116,Z1116⟩,⟨Z1995,Z5716,Z1995,Z1995⟩,⟨(R (R Z2865 u40 40) u64 64),Z6558,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4166 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1385 u28 28),Z5276,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2335 45),(R (R Z6001 u44 44) u68 68),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3051,(R (R Z7227 u28 28) u88 88),Z3051,Z3051⟩⟩,⟨⟨Z551,Z4426,Z551,Z551⟩,⟨(R u93 Z1528 93),(R Z5409 u112 112),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2558 113),Z6178,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u128 Z3305 128),(R (R Z7715 u28 28) u44 44),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨Z960,(R (R (R Z5083 u14 14) u78 78) u112 112),Z960,Z960⟩,⟨Z1771,(R Z5570 u106 106),Z1771,Z1771⟩,⟨Z2753,Z6436,Z2753,Z2753⟩,Z3578⟩,⟨⟨Z1165,(R (R (R Z5152 u14 14) u78 78) u112 112),Z1165,Z1165⟩,⟨Z2144,(R Z5779 u112 112),Z2144,Z2144⟩,⟨(R u113 Z2927 113),(R Z6630 u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4186 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1440,Z5313,Z1440,Z1440⟩,⟨(R u109 Z2421 109),(R Z6034 u70 70),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3088,(R Z7490 u28 28),Z3088,Z3088⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R Z4628 u103 103),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1569 29),(R Z5446 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2612 113),Z6218,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3335,Z7846,Z3335,Z3335⟩⟩,⟨⟨Z990,(R (R Z5100 u14 14) u78 78),Z990,Z990⟩,⟨Z1828,(R Z5617 u103 103),Z1828,Z1828⟩,⟨Z2783,(R Z6476 u88 88),Z2783,Z2783⟩,Z3641⟩,⟨⟨Z1208,(R (R (R Z5172 u14 14) u78 78) u106 106),Z1208,Z1208⟩,⟨(R Z2212 u44 44),(R (R Z5823 u103 103) u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2970,Z6668,Z2970,Z2970⟩,Z3873⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4298,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1470 29),Z5336,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2508 113),(R Z6078 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7582 u28 28),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4708 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5499 u112 112),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2651,(R Z6354 u88 88),Z2651,Z2651⟩,Z3463⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R (R Z5116 u14 14) u78 78),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1894,Z5653,Z1894,Z1894⟩,⟨Z2828,(R Z6516 u28 28),Z2828,Z2828⟩,Z3716⟩,⟨⟨(R u93 Z1293 93),(R (R Z5188 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z5859,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3006,(R (R Z6811 u44 44) u68 68),Z3006,Z3006⟩,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4145 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1356,Z5234,Z1356,Z1356⟩,⟨(R u109 Z2321 109),(R Z5978 u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3035,(R (R Z6989 u28 28) u70 70),Z3035,Z3035⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4366,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1495 93),(R Z5374 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2530 49),(R Z6134 u71 71),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u128 Z3242 128),(R (R Z7671 u44 44) u88 88),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z928,(R (R Z5071 u14 14) u78 78),Z928,Z928⟩,⟨Z1733,Z5550,Z1733,Z1733⟩,⟨(R u49 Z2682 49),(R Z6408 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3543⟩,⟨⟨(R (R Z1144 u70 70) u88 88),(R (R Z5138 u14 14) u78 78),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R Z2001 u40 40),Z5723,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 Z2869 104),(R Z6574 u44 44),(R u104 Z2869 104),(R u104 Z2869 104)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4170 u14 14) u78 78) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1396,(R Z5286 u103 103),Z1396,Z1396⟩,⟨Z2382,(R Z6006 u68 68),Z2382,Z2382⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),Z7285,(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z557,Z4462,Z557,Z557⟩,⟨(R u93 Z1535 93),Z5421,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2577 49),(R Z6188 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R u128 (R Z3313 u112 112) 128),(R Z7725 u28 28),(R u128 (R Z3313 u112 112) 128),(R u128 (R Z3313 u112 112) 128)⟩⟩,⟨⟨Z969,(R (R Z5087 u14 14) u78 78),Z969,Z969⟩,⟨Z1788,(R Z5580 u112 112),Z1788,Z1788⟩,⟨Z2768,Z6444,Z2768,Z2768⟩,Z3613⟩,⟨⟨Z1187,(R (R (R Z5160 u14 14) u78 78) u112 112),Z1187,Z1187⟩,⟨Z2156,(R Z5790 u103 103),Z2156,Z2156⟩,⟨(R u113 Z2939 113),(R Z6638 u44 44),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3848⟩⟩,⟨⟨⟨Z194,Z4196,Z194,Z194⟩,⟨Z1446,(R Z5319 u103 103),Z1446,Z1446⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z6048 u70 70),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3092,(R Z7506 u88 88),Z3092,Z3092⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4648 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1583 93),(R Z5459 u112 112),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2616 113),(R Z6246 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3352⟩,⟨⟨Z996,(R (R Z5104 u14 14) u78 78),Z996,Z996⟩,⟨Z1847,(R (R Z5627 u103 103) u112 112),Z1847,Z1847⟩,⟨Z2787,(R Z6484 u88 88),Z2787,Z2787⟩,Z3647⟩,⟨⟨Z1216,(R (R (R Z5176 u14 14) u78 78) u106 106),Z1216,Z1216⟩,⟨Z2223,(R (R Z5828 u103 103) u112 112),Z2223,Z2223⟩,⟨Z2985,Z6680,Z2985,Z2985⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4314,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1474 29),Z5341,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2512 113),(R Z6086 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3158,(R (R Z7633 u28 28) u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4720,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u80 Z1644 80),Z5510,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2659,Z6362,Z2659,Z2659⟩,Z3488⟩,⟨⟨(R u29 Z1044 29),(R (R Z5121 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1924,Z5660,Z1924,Z1924⟩,⟨(R Z2836 u103 103),(R Z6526 u28 28),(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3733⟩,⟨⟨Z1316,(R (R Z5192 u14 14) u78 78),Z1316,Z1316⟩,⟨(R u45 Z2297 45),(R Z5866 u112 112),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3012,(R (R (R Z6822 u44 44) u68 68) u88 88),Z3012,Z3012⟩,(R (R Z4124 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4152 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1360,Z5243,Z1360,Z1360⟩,⟨(R u109 Z2325 109),(R (R Z5986 u28 28) u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3043,(R Z7029 u70 70),Z3043,Z3043⟩⟩,⟨⟨(R u12 Z517 12),Z4381,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1499 93),Z5378,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2550 113),(R Z6148 u71 71),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u128 Z3291 128),(R Z7691 u28 28),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨Z932,(R (R Z5075 u14 14) u78 78),Z932,Z932⟩,⟨Z1757,Z5555,Z1757,Z1757⟩,⟨(R u113 Z2714 113),Z6416,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3550⟩,⟨⟨Z1148,(R (R Z5142 u14 14) u78 78),Z1148,Z1148⟩,⟨(R (R u104 (R Z2077 u103 103) 104) u112 112),Z5742,(R (R u104 (R Z2077 u103 103) 104) u112 112),(R (R u104 (R Z2077 u103 103) 104) u112 112)⟩,⟨(R u128 Z2877 128),Z6582,(R u128 Z2877 128),(R u128 Z2877 128)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4174 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1404,(R Z5294 u106 106),Z1404,Z1404⟩,⟨(R u45 Z2386 45),(R Z6014 u68 68),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3080,(R (R Z7346 u28 28) u44 44),Z3080,Z3080⟩⟩,⟨⟨(R Z561 u76 76),(R Z4524 u103 103),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1555 29),Z5431,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2587 49),Z6194,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3317,(R Z7776 u44 44),Z3317,Z3317⟩⟩,⟨⟨Z979,(R (R Z5091 u14 14) u78 78),Z979,Z979⟩,⟨(R Z1812 u103 103),(R Z5593 u112 112),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2775,(R Z6456 u88 88),Z2775,Z2775⟩,Z3617⟩,⟨⟨(R (R Z1197 u71 71) u88 88),(R (R Z5164 u14 14) u78 78),(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨(R Z2160 u44 44),(R Z5795 u103 103),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2952,(R Z6648 u44 44),Z2952,Z2952⟩,Z3855⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),(R Z4224 u103 103),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1454,Z5326,Z1454,Z1454⟩,⟨(R u49 Z2490 49),(R (R Z6056 u70 70) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 Z3096 128),(R Z7532 u44 44),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4666 u106 106),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1593 93),(R Z5476 u112 112),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2633,Z6258,Z2633,Z2633⟩,Z3372⟩,⟨⟨Z1005,(R (R (R Z5108 u14 14) u78 78) u106 106),Z1005,Z1005⟩,⟨(R u104 Z1855 104),(R Z5631 u103 103),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2796,(R Z6496 u28 28),Z2796,Z2796⟩,Z3672⟩,⟨⟨(R Z1224 u8 8),(R (R Z5180 u14 14) u78 78),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2235,(R Z5842 u106 106),Z2235,Z2235⟩,⟨Z2994,Z6692,Z2994,Z2994⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z447 65),Z4326,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1483 29),Z5350,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2516 113),(R Z6094 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3182 u64 64),(R (R Z7638 u28 28) u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z894,(R (R Z5058 u14 14) u78 78),Z894,Z894⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5522,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2664,Z6378,Z2664,Z2664⟩,Z3498⟩,⟨⟨(R u93 Z1082 93),(R (R Z5125 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1946 u40 40),(R Z5672 u103 103),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2840,(R Z6542 u44 44),Z2840,Z2840⟩,Z3756⟩,⟨⟨(R Z1330 u28 28),(R Z5200 u103 103),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2302 45),(R Z5926 u44 44),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3022,(R (R (R Z6832 u28 28) u44 44) u68 68),Z3022,Z3022⟩,(R (R Z4130 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29545 ok29545)
