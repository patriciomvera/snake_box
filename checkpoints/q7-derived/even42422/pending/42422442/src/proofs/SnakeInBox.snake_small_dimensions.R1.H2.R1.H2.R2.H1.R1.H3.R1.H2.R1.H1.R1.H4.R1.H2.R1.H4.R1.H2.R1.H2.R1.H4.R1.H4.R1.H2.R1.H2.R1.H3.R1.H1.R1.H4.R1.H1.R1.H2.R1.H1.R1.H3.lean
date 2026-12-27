import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s37038 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326211) (lf 9395634188) (lf 57349)) (node (lf 11745468587) (lf 1135006073083625524) (lf 11745468587) (lf 11745468587)) (node (lf 114912455598217) (lf 9298239971626505338924) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807456308923179341512744) (lf 9372081008709192351820) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 2751537159) (lf 3350935) (lf 12349243412) (lf 2751537159)) (node (lf 11216124835161333678120) (lf 13087014990) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 44535523156041) (lf 1080959575597514798) (lf 44535523156041) (lf 44535523156041)) (node (lf 8855504637150434525356) (lf 1130485979237498892) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 945853788350218387) (lf 3309933) (lf 1044953871812460580) (lf 945853788350218387)) (node (lf 101717107974313) (lf 810740297540993064) (lf 101717107974313) (lf 101717107974313)) (node (lf 136354006221000) (lf 100060793143350) (lf 136354006221000) (lf 136354006221000)) (node (lf 16577880243) (lf 16845684774) (lf 16577880243) (lf 16577880243))) (node (node (lf 125906229469349) (lf 783720904101576748) (lf 1062963873617641552) (lf 125906229469349)) (node (lf 565315) (lf 9150368781461153497132) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 1080981565829988416) (lf 1876163) (lf 1876163)) (node (lf 9372063017957968363702) (lf 1130538762373087342) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 1335435) (lf 3326221) (lf 828752500919402510) (lf 1335435)) (node (lf 90673421238059478307651596) (lf 112155286831139) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5302214667) (lf 7527091332868290822190) (lf 5302214667) (lf 5302214667)) (node (lf 132506789159081) (lf 1117024657037197390) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 909820592747806859) (lf 3227975) (lf 972867689532129302) (lf 909820592747806859)) (node (lf 29140480991253) (lf 138551552344148) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948553) (lf 819754094670823476) (lf 16174948553) (lf 16174948553)) (node (lf 110621361578709332567834670) (lf 137998239137806) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 5838659603) (lf 3408249) (lf 1044936279760633894) (lf 5838659603)) (node (lf 417835) (lf 92365419708456) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 9298077847537477845046) (lf 2056413) (lf 2056413)) (node (lf 112434676543674628493180980) (lf 138004280049768) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 88859811120682653817520134) (lf 94568939520044) (lf 972891881875308612) (lf 88859811120682653817520134)) (node (lf 125907840344261) (lf 819749695416352812) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 918844281589432392) (lf 7047258149) (lf 7047258149)) (node (lf 136905775325369) (lf 882780298319101960) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 9463472261) (lf 3195173) (lf 8707745986390446866446) (lf 9463472261)) (node (lf 61026184060943) (lf 136350381572160) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306155323595) (lf 1116988373153087534) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930667) (lf 1144050653250650196) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 43433863536651) (lf 3490133) (lf 7305658340891777351716) (lf 43433863536651)) (node (lf 134702591025301) (lf 139651063988320) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262509879316) (lf 9298059832039456702516) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 62129856946281) (lf 1130511268542185492) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 4093812749) (lf 3441023) (lf 135252279214128) (lf 4093812749)) (node (lf 532541) (lf 9150503887250951602216) (lf 532541) (lf 532541)) (node (lf 8389369933) (lf 1080963973644025910) (lf 8389369933) (lf 8389369933)) (node (lf 66528440377431) (lf 138003206422598) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 22542605918217) (lf 918829992434565166) (lf 130855172161606) (lf 22542605918217)) (node (lf 98531217821732469624815622) (lf 1135001672419377196) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 1080973869248675912) (lf 15369543845) (lf 15369543845)) (node (lf 2089211) (lf 8781532959386884407304) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4764852231) (lf 3359023) (lf 747678905225494548) (lf 4764852231)) (node (lf 1071952929991475342) (lf 1080973869248479267) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8707854109071898083468) (lf 95663954706478) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057873069) (lf 1130485978969063432) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1171593) (lf 3539297) (lf 1044936279626416164) (lf 1171593)) (node (lf 11437512780695877238806) (lf 774711501327269928) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135804250415303) (lf 1080962874132299828) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507192107217) (lf 1130538756467507222) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 352291) (lf 918826693899681832) (lf 129756868476976) (lf 352291)) (node (lf 4228309039) (lf 1080956277062631464) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348688) (lf 1135019264605519936) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775538391) (lf 138004280311912) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 128104447402121) (lf 98960341893155) (lf 135255768875116) (lf 128104447402121)) (node (lf 57729259986953) (lf 1116987273641574444) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 112156629172300) (lf 15638257831) (lf 15638257831)) (node (lf 14093884496544902398014) (lf 666609713886167052) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 548875) (lf 3482023) (lf 8560181039900245147660) (lf 548875)) (node (lf 15772016811) (lf 100066497396790) (lf 15772016811) (lf 15772016811)) (node (lf 128107668971721) (lf 6715425586424339398702) (lf 128107668971721) (lf 128107668971721)) (node (lf 136905372803303) (lf 136347495596110) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9740205152082650513412) (lf 3473729) (lf 972891878654083092) (lf 9740205152082650513412)) (node (lf 3557187603) (lf 138551552344142) (lf 3557187603) (lf 3557187603)) (node (lf 62127843434569) (lf 9150666020136072118318) (lf 62127843434569) (lf 62127843434569)) (node (lf 1957999) (lf 1130511268005314572) (lf 1957999) (lf 1957999))) (node (node (lf 172037) (lf 3285391) (lf 14496858148) (lf 172037)) (node (lf 101717040857256) (lf 9371756729744811786280) (lf 101717040857256) (lf 101717040857256)) (node (lf 761939) (lf 1080963973643763766) (lf 761939) (lf 761939)) (node (lf 66528306159701) (lf 138002668585008) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 125906229436549) (lf 878301994438541356) (lf 1769656) (lf 125906229436549)) (node (lf 1614019) (lf 810742495222071340) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 131948912312384) (lf 1892547) (lf 1892547)) (node (lf 9372058511608756486326) (lf 16846340214) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 7158066364012550996100) (lf 3375385) (lf 8560027918612425900046) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 5235040320) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053954476615417994) (lf 819750796135940142) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8855486620552901755048) (lf 1144052852273938510) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3020005381) (lf 3391821) (lf 101165136478230) (lf 3020005381)) (node (lf 11363716799950764785684) (lf 117660831187030) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 7718215763) (lf 900818886352961588) (lf 7718215763) (lf 7718215763)) (node (lf 140203907735783) (lf 1130517865209397262) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14429642899) (lf 3187075) (lf 114360350015526) (lf 14429642899)) (node (lf 1548459) (lf 7527172394363048755240) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 100062001217590) (lf 1728715) (lf 1728715)) (node (lf 139104933028069) (lf 138005219573878) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 127005338443943) (lf 1080971124496269356) (lf 1044953873959944260) (lf 127005338443943)) (node (lf 1026932878649893058) (lf 8855256905078282829868) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7852564549) (lf 109956800561224) (lf 7852564549) (lf 7852564549)) (node (lf 136904835801273) (lf 1044909887320358920) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 11074117765) (lf 3326245) (lf 114358739402766) (lf 11074117765)) (node (lf 91276186993368266130636814) (lf 139646432968739) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306155323589) (lf 900815588220796974) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930661) (lf 1144031961552781398) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9961593105863866925062) (lf 3359067) (lf 9076545771971115532324) (lf 9961593105863866925062)) (node (lf 6936804533563976614036) (lf 1135039055815114787) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426781003847) (lf 918833286473154612) (lf 65426781003847) (lf 65426781003847)) (node (lf 62129856913457) (lf 1062930884175167508) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 156136825651220) (lf 107213926793251) (lf 118760409694256) (lf 156136825651220)) (node (lf 8389107765) (lf 963862685006020648) (lf 8389107765) (lf 8389107765)) (node (lf 16913244364) (lf 9298239977124063477814) (lf 16913244364) (lf 16913244364)) (node (lf 66528440279127) (lf 1130537660177088582) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 57727112241161) (lf 963865988708352046) (lf 129756331606096) (lf 57727112241161)) (node (lf 127008023044231) (lf 918828887218683948) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986815079) (lf 9298239987019668127816) (lf 7986815079) (lf 7986815079)) (node (lf 14020088513050675216444) (lf 8560181037701221892104) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 9597689991) (lf 3309875) (lf 891794094777827348) (lf 9597689991)) (node (lf 26941189365801) (lf 112163272900684) (lf 26941189365801) (lf 26941189365801)) (node (lf 44535523106831) (lf 1144009971320078382) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104396091621) (lf 1130511267736879112) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14026907785) (lf 3309923) (lf 7305793448880598712356) (lf 14026907785)) (node (lf 101717107859607) (lf 783718698434543656) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164759) (lf 8855401024664405458996) (lf 135804116164759) (lf 135804116164759)) (node (lf 132507124990184) (lf 16845668388) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1400995) (lf 107213658685480) (lf 15838576688) (lf 1400995)) (node (lf 1564855) (lf 9150666016837537234984) (lf 1564855) (lf 1564855)) (node (lf 193520556802128) (lf 6443089984) (lf 193520556802128) (lf 193520556802128)) (node (lf 140204444672183) (lf 138005219836022) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 128105521160329) (lf 918833290969448500) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874249) (lf 1080958476085788716) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781959) (lf 1144026463994544204) (lf 16577781959) (lf 16577781959)) (node (lf 1148555360443678942) (lf 6125057699778824273932) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 14496661516) (lf 1204357)) (node (lf 26941055131685) (lf 100066497658934) (lf 26941055131685) (lf 26941055131685)) (node (lf 7969930299079227113608) (lf 810743596075876398) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835915945) (lf 1080981565829988430) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13490004101) (lf 3178821) (lf 1071975468502990868) (lf 13490004101)) (node (lf 12282405043) (lf 117660831105108) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192781) (lf 9372062977818008420398) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856897071) (lf 1130531059214909452) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5704687637) (lf 3482023) (lf 130852890460196) (lf 5704687637)) (node (lf 136351858458792) (lf 819747497601056808) (lf 136351858458792) (lf 136351858458792)) (node (lf 778315) (lf 900819987475267638) (lf 778315) (lf 778315)) (node (lf 68727597867093) (lf 138004682096688) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8412526037914533249156) (lf 900814494413422636) (lf 16376070260) (lf 8412526037914533249156)) (node (lf 1613893) (lf 7896017206044386557996) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 1117024657037197376) (lf 1925283) (lf 1925283)) (node (lf 206716307161204) (lf 828743704423596040) (lf 206716307161204) (lf 206716307161204)))) (node (node (node (lf 2483101701) (lf 3522841) (lf 9076536752677232869390) (lf 2483101701)) (node (lf 1062944631225090188) (lf 117653516058659) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928551710733) (lf 9371765740242601426990) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449976939) (lf 131948912312404) (lf 7449976939) (lf 7449976939))) (node (node (lf 11610988683) (lf 3178833) (lf 118759605059606) (lf 11610988683)) (node (lf 134702591025331) (lf 131948912312355) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309215443) (lf 963869282075672628) (lf 16309215443) (lf 16309215443)) (node (lf 140203773452463) (lf 1130534357884059662) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429905047) (lf 3416479) (lf 127554489745446) (lf 14429905047)) (node (lf 2056383) (lf 900812290893873192) (lf 2056383) (lf 2056383)) (node (lf 1810525) (lf 100062001266742) (lf 1810525) (lf 1810525)) (node (lf 1135043461982863588) (lf 138003206406212) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 127005875364007) (lf 810743593928343587) (lf 130855037943876) (lf 127005875364007)) (node (lf 1026932878448541828) (lf 900814488306450476) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443580645) (lf 1144024264971239496) (lf 16443580645) (lf 16443580645)) (node (lf 9187586568371679461560) (lf 118759604944904) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 13221798021) (lf 3309863) (lf 675621311187435540) (lf 13221798021)) (node (lf 91277957943850287122137102) (lf 918844288233209928) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306960629957) (lf 7896125293534955274286) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722466349) (lf 1144046255204073568) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1171591) (lf 3539291) (lf 891802890870849572) (lf 1171591)) (node (lf 9002857884217955877012) (lf 1135043456478969976) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 98961684283444) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129722499121) (lf 16845537300) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1564823) (lf 774711505823563816) (lf 118760543928368) (lf 1564823)) (node (lf 12685058221) (lf 92365419872296) (lf 12685058221) (lf 12685058221)) (node (lf 8523620447) (lf 109957605818432) (lf 8523620447) (lf 8523620447)) (node (lf 65428660084791) (lf 138003206504528) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 57727649128457) (lf 1080959575597277230) (lf 15571026024) (lf 57727649128457)) (node (lf 8486466154191170060422) (lf 8855355984270085161004) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 112155823816780) (lf 7449927751) (lf 7449927751)) (node (lf 1139548161054703804) (lf 114358336749576) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 10134610055) (lf 3506485) (lf 1071938082557001748) (lf 10134610055)) (node (lf 62125695688745) (lf 1080976071694614604) (lf 62125695688745) (lf 62125695688745)) (node (lf 52232104501263) (lf 1116988373153251374) (lf 52232104501263) (lf 52232104501263)) (node (lf 139104396091565) (lf 1130531058946473992) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1204243) (lf 3228009) (lf 9002893903664964468772) (lf 1204243)) (node (lf 135801968418967) (lf 7895990182247599030312) (lf 135801968418967) (lf 135801968418967)) (node (lf 8191327264458147414166) (lf 1116991671688233012) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132506990739664) (lf 1130512369261789222) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 88255274414894044227608610) (lf 1080956277062172707) (lf 891820490707484740) (lf 88255274414894044227608610)) (node (lf 2089151) (lf 6715398563727063498796) (lf 2089151) (lf 2089151)) (node (lf 876647) (lf 139646433083456) (lf 876647) (lf 876647)) (node (lf 140204310421719) (lf 1130534363923857512) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8560118005452542083208) (lf 107214463991860) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595147973) (lf 8855401020266358947884) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 9298122895628379537484) (lf 1908841) (lf 1908841)) (node (lf 9408965512754617893054) (lf 7305649320498383061004) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 7674512145478718750734) (lf 1204359)) (node (lf 59926672416781) (lf 1144014371850010678) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262142083443753096) (lf 9150395804158429397038) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789388457) (lf 131948912312398) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5033271307) (lf 3293509) (lf 738672805482364950) (lf 5033271307)) (node (lf 16308953267) (lf 131954482479188) (lf 16308953267) (lf 16308953267)) (node (lf 12396716473473078755400) (lf 7527091336166825705524) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 69826438324303) (lf 1130538755796418572) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 98966046916740) (lf 3277173) (lf 1044926379994775590) (lf 98966046916740)) (node (lf 1007677) (lf 918826688061112360) (lf 1007677) (lf 1007677)) (node (lf 12765696389844770111562) (lf 918834385179476022) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 68727329169461) (lf 138001864130628) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 30239724199943) (lf 107213927071788) (lf 8560181070686570725444) (lf 30239724199943)) (node (lf 97926090784102505085681668) (lf 9297969755648862617644) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 1144050653250650176) (lf 1876069) (lf 1876069)) (node (lf 136905775554793) (lf 828753600028393480) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 4630618117) (lf 3473693) (lf 1107963581577953294) (lf 4630618117)) (node (lf 1433647) (lf 6442999872) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 95663149285422) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 1117024657037197396) (lf 16040943819) (lf 16040943819))) (node (node (lf 13758734477) (lf 3293523) (lf 135249997512726) (lf 13758734477)) (node (lf 103916265447573) (lf 136352529055840) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135158341) (lf 1135006070465888308) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144046262788374702) (lf 1130494775867523092) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 153933104447496) (lf 3539325) (lf 14497022000) (lf 153933104447496)) (node (lf 1126004373065187498) (lf 918826688598081576) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 794717) (lf 963870382258569270) (lf 794717) (lf 794717)) (node (lf 1135041812513980596) (lf 1130537660042870852) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 8486322021408760414342) (lf 95661806960675) (lf 1044953874094161990) (lf 8486322021408760414342)) (node (lf 47834057990151) (lf 963864884029161516) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906676933) (lf 1135017065582329928) (lf 15906676933) (lf 15906676933)) (node (lf 1024123) (lf 7674728314962298044424) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2617319431) (lf 3309867) (lf 828752501322055700) (lf 2617319431)) (node (lf 131404458746023) (lf 109964249694280) (lf 131404458746023) (lf 131404458746023)) (node (lf 8117504253868195217548) (lf 9298077843139431333934) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110016824881924623630630988) (lf 9298276037806919712880) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11745222791) (lf 3440993) (lf 11006246948) (lf 11745222791)) (node (lf 65424633159703) (lf 7527046293573482151976) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748167) (lf 1135006070466002996) (lf 119311441748167) (lf 119311441748167)) (node (lf 13577312605488510795824) (lf 138003206029334) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 122058542596238) (lf 107213658521640) (lf 1044949469739221040) (lf 122058542596238)) (node (lf 1564735) (lf 963862685677174824) (lf 1564735) (lf 1564735)) (node (lf 17114587351) (lf 963882476215304256) (lf 17114587351) (lf 17114587351)) (node (lf 65427854778423) (lf 1130534362313244752) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 92919941079177) (lf 1144009971319816227) (lf 16510550134) (lf 92919941079177)) (node (lf 57729259987013) (lf 94563637772332) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 1117004865827618892) (lf 6912794663) (lf 6912794663)) (node (lf 2089087) (lf 129751499767816) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355901063) (lf 3359035) (lf 891813891221798932) (lf 13355901063)) (node (lf 62126769446957) (lf 1144026468625399884) (lf 62126769446957) (lf 62126769446957)) (node (lf 100949364644900102929465358) (lf 8855401021365870575662) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307497500845) (lf 1130538755527983112) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10134659219) (lf 3457387) (lf 8560181053094384680996) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 6715425583125804515368) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 9298239976024551850036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986896979) (lf 1130533259983028262) (lf 7986896979) (lf 7986896979))) (node (node (lf 99517413531813) (lf 1134999476013858856) (lf 13154844740) (lf 99517413531813)) (node (lf 1441187619047702576) (lf 783720898799976492) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 106994141370981130044981282) (lf 136347495596096) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204310323383) (lf 1130534364192292972) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 3154485291) (lf 107214464090164) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906183) (lf 1116987273641721900) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129453998121) (lf 1135019264605683788) (lf 62129453998121) (lf 62129453998121)) (node (lf 3219847) (lf 101164465389580) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 1062950676525318156) (lf 90117)) (node (lf 11611234443) (lf 1144013269854748707) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906181) (lf 9298276000423524368428) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807751456828358694338600) (lf 117653516222542) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 4899020807) (lf 3375425) (lf 972885281584218132) (lf 4899020807)) (node (lf 11216124835161333661736) (lf 131954482479182) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 53331750412365) (lf 1116988373153349678) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007368015970476) (lf 1130494775330652172) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1220629) (lf 3342701) (lf 1071975469576732708) (lf 1220629)) (node (lf 136901614297269) (lf 7896017203845363302440) (lf 136901614297269) (lf 136901614297269)) (node (lf 136354006221000) (lf 100061195796534) (lf 136354006221000) (lf 136354006221000)) (node (lf 9224480056519836713138) (lf 16845832240) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99517413499013) (lf 810742501865848876) (lf 13960151120) (lf 99517413499013)) (node (lf 581699) (lf 9297942734051098345516) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 1117010363385823296) (lf 1876131) (lf 1876131)) (node (lf 9372063017957968232630) (lf 16846274670) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 1597579) (lf 3162383) (lf 7231862345302922264590) (lf 1597579)) (node (lf 90673421238057828838834188) (lf 112161125400640) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15772262603) (lf 819750794927980590) (lf 15772262603) (lf 15772262603)) (node (lf 136904835670185) (lf 1135039055815114830) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1155085) (lf 3293511) (lf 8560027923010472411158) (lf 1155085)) (node (lf 64324987412517) (lf 139648916504660) (lf 64324987412517) (lf 64324987412517)) (node (lf 131955422757064) (lf 8855256909476329340980) (lf 131955422757064) (lf 131955422757064)) (node (lf 110620845065368920025317422) (lf 138001058480142) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5838659591) (lf 3424633) (lf 12349390886) (lf 5838659591)) (node (lf 11585104751533025017898) (lf 1080956277062369320) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1827027) (lf 9371864823832450269238) (lf 1827027) (lf 1827027)) (node (lf 139104933028083) (lf 138004548485228) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 88859811120685952352403462) (lf 107213927219244) (lf 8560226106682844512324) (lf 88859811120685952352403462)) (node (lf 112713432342661) (lf 819749695819005996) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852630117) (lf 8855355999663247949896) (lf 7852630117) (lf 7852630117)) (node (lf 136905641238745) (lf 891787497708060680) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 10000343173) (lf 3227941) (lf 107761669537806) (lf 10000343173)) (node (lf 25841409253391) (lf 136352529055808) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886871749) (lf 1135002771931004974) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722712109) (lf 1144052852273938516) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 43433863536647) (lf 3539285) (lf 972868789983297572) (lf 43433863536647)) (node (lf 103915996881045) (lf 1117024657037197347) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308434414017740820) (lf 918833285265195060) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 62129856946257) (lf 1130512368053829652) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 6241296397) (lf 3473791) (lf 1507376) (lf 6241296397)) (node (lf 8389140541) (lf 9298077839840896450600) (lf 8389140541) (lf 8389140541)) (node (lf 761933) (lf 1116992771199860790) (lf 761933) (lf 761933)) (node (lf 66528440377399) (lf 1130531063107223622) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 57727112241189) (lf 918841538044854318) (lf 1044953874765250640) (lf 57727112241189)) (node (lf 98531217821735768159698950) (lf 1144008871808335916) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9003074085041038983332) (lf 1117002666804510792) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 2056435) (lf 107761266884616) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2617434119) (lf 3457327) (lf 828753600833699860) (lf 2617434119)) (node (lf 1071961176664260750) (lf 1080973874818842696) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535523139655) (lf 1080959575597367342) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104127639757) (lf 1130494775062216712) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14026924169) (lf 3162467) (lf 1062950678135930916) (lf 14026924169)) (node (lf 11437512784544503480342) (lf 8855211866882985787432) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 119311441649815) (lf 1116991671688134708) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507192074449) (lf 16845553686) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 417827) (lf 918841537642201128) (lf 130856380121136) (lf 417827)) (node (lf 8523341879) (lf 1116985074618466344) (lf 8523341879) (lf 8523341879)) (node (lf 193520556818524) (lf 1144026463994478656) (lf 193520556818524) (lf 193520556818524)) (node (lf 136905775538359) (lf 138004548747372) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 101716168319113) (lf 98966985769012) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874309) (lf 1135001672419491884) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 1080976068271833164) (lf 16577847527) (lf 16577847527)) (node (lf 14093884496544365527102) (lf 828743704692031500) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 972891878117212172) (lf 77978150488493595035746308)) (node (lf 15771984011) (lf 107214598045750) (lf 15771984011) (lf 15771984011)) (node (lf 119311039013001) (lf 810743594733699118) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789404873) (lf 138546787287118) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11342520455) (lf 3506497) (lf 8781587009179482718228) (lf 11342520455)) (node (lf 3691405331) (lf 139648916504654) (lf 3691405331) (lf 3691405331)) (node (lf 62128917192783) (lf 9298239972726016966702) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856929871) (lf 1130512367516958732) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 434197) (lf 3375473) (lf 8781695104366632828964) (lf 434197)) (node (lf 136351858475188) (lf 7379517376979811090472) (lf 136351858475188) (lf 136351858475188)) (node (lf 761931) (lf 1135007169977516086) (lf 761931) (lf 761931)) (node (lf 66528306159669) (lf 16846094384) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 6641602578041397330052) (lf 94562295316515) (lf 15570763880) (lf 6641602578041397330052)) (node (lf 1630403) (lf 7527082324569524437036) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 136347495694400) (lf 1892515) (lf 1892515)) (node (lf 2039929) (lf 7231763262812585050120) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1089541) (lf 3408153) (lf 8707601871202370748430) (lf 1089541)) (node (lf 130304812884109) (lf 13086867520) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679437) (lf 8855256906177794457646) (lf 1679437) (lf 1679437)) (node (lf 9150634525732254580904) (lf 117654187327572) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5167489029) (lf 3457357) (lf 936831191234248726) (lf 5167489029)) (node (lf 11363716799950764670996) (lf 1080981565829988387) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 5704933395) (lf 918833285130879028) (lf 5704933395) (lf 5704933395)) (node (lf 132507192058031) (lf 138003205963790) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782145171) (lf 3219847) (lf 1044953871946678310) (lf 118209782145171)) (node (lf 2056381) (lf 900812289685913640) (lf 2056381) (lf 2056381)) (node (lf 2056403) (lf 1080963973643878454) (lf 2056403) (lf 2056403)) (node (lf 139104933028021) (lf 2056376) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 100616656707719) (lf 1116987276527599660) (lf 14497120324) (lf 100616656707719)) (node (lf 918844288368394372) (lf 9150404810258172526636) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7852564517) (lf 109957605867592) (lf 7852564517) (lf 7852564517)) (node (lf 1121531563521933528) (lf 9127198728) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 13221601413) (lf 3162407) (lf 14496677902) (lf 13221601413)) (node (lf 91277957943850287122169894) (lf 139648916504640) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724033677) (lf 900815589428756526) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722662957) (lf 9298239994716249522262) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1216014783430647814) (lf 3391835) (lf 91270471270436) (lf 1216014783430647814)) (node (lf 9002857885867424759972) (lf 1135039058432458864) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 47834326425623) (lf 8855355988668131672116) (lf 47834326425623) (lf 47834326425623)) (node (lf 62129856716849) (lf 1130533258775068692) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 156136825651212) (lf 10939293760) (lf 1044942872669356080) (lf 156136825651212)) (node (lf 499757) (lf 92365419823144) (lf 499757) (lf 499757)) (node (lf 1826911) (lf 918844280247222336) (lf 1826911) (lf 1826911)) (node (lf 66528440148023) (lf 1130538759688732742) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 26940786647049) (lf 95668451147822) (lf 9003083079038570184784) (lf 26940786647049)) (node (lf 1035945575462789314) (lf 918828887621337132) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274567) (lf 9372026963314640552008) (lf 7047274567) (lf 7047274567)) (node (lf 14020088513050138345532) (lf 108860778528776) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 10134560903) (lf 3375413) (lf 118757188304916) (lf 10134560903)) (node (lf 35737416622125) (lf 112163272949836) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232238784527) (lf 963865983540953134) (lf 52232238784527) (lf 52232238784527)) (node (lf 132507057823949) (lf 1130512367248523272) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1712269) (lf 3342691) (lf 972885282657959972) (lf 1712269)) (node (lf 135802102669479) (lf 7379481348182792060968) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976533143) (lf 9298122882434240004148) (lf 122609976533143) (lf 122609976533143)) (node (lf 1085498367919587536) (lf 137999849750566) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1466531) (lf 92365419511843) (lf 15972810800) (lf 1466531)) (node (lf 17114325175) (lf 9298239969427482083368) (lf 17114325175) (lf 17114325175)) (node (lf 843877) (lf 131948912164928) (lf 843877) (lf 843877)) (node (lf 136905775440087) (lf 1769595) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 828755251310133384) (lf 918841538447507508) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12101532530700077006856) (lf 1135001672419541036) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16577781927) (lf 963882476886474828) (lf 16577781927) (lf 16577781927)) (node (lf 1148555360443678910) (lf 738667307924226060) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 127552744914956) (lf 1335429)) (node (lf 24741897609229) (lf 107214598307894) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560226109437932765320) (lf 7896017207143898185774) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108608430249) (lf 1117010363385823310) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13490266249) (lf 3195205) (lf 14496727060) (lf 13490266249)) (node (lf 12148170899) (lf 10939531348) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192777) (lf 9372080992216517935150) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574799) (lf 1130533258238197772) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 98966046916740) (lf 3178869) (lf 101166210220070) (lf 98966046916740)) (node (lf 516157) (lf 8855256902879259574312) (lf 516157) (lf 516157)) (node (lf 1007711) (lf 9298059833138968330294) (lf 1007711) (lf 1007711)) (node (lf 68727597867061) (lf 138005084799024) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 8412526040113556504708) (lf 900827139401121836) (lf 16510287990) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 810742497369554988) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 1135039055815114816) (lf 1990851) (lf 1990851)) (node (lf 1693419988264583272) (lf 738665108900970504) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 4630585349) (lf 3375389) (lf 90169483231246) (lf 4630585349)) (node (lf 1062952877763674252) (lf 117660831105088) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928820162629) (lf 900815587818078254) (lf 59928820162629) (lf 59928820162629)) (node (lf 109412288176133265261412394) (lf 136347495694420) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13758472331) (lf 3211601) (lf 12349259798) (lf 13758472331)) (node (lf 99517816152213) (lf 131952334995552) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 98962489475124) (lf 14430134419) (lf 14430134419)) (node (lf 1144046262788374758) (lf 1130537656418992142) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 963870385950048390) (lf 3441021) (lf 129753513033766) (lf 963870385950048390)) (node (lf 1466539) (lf 8855337967672552390696) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 1080963973643927606) (lf 6510321749) (lf 6510321749)) (node (lf 9298276040563618513076) (lf 1130531062973005892) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 6715398561535624495238) (lf 810743601377476654) (lf 972891882009526342) (lf 6715398561535624495238)) (node (lf 1630279) (lf 918828887084367916) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 963880277192114248) (lf 15638241477) (lf 15638241477)) (node (lf 1121531562716496056) (lf 1044936277747367944) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1105927) (lf 3326247) (lf 828744804740546580) (lf 1105927)) (node (lf 91277957943849737030778894) (lf 109956397858851) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121509793800333) (lf 918829987938271278) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792429645) (lf 1135043453861691488) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 11745222791) (lf 3318163) (lf 118758262046756) (lf 11745222791)) (node (lf 9002857885867424645268) (lf 1144052854756982908) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12617996332616565440534) (lf 963869282075787316) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 62129454063665) (lf 1130494776001740822) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1826967) (lf 783718705078321192) (lf 1044943972181000240) (lf 1826967)) (node (lf 16980091061) (lf 1080956277062533160) (lf 16980091061) (lf 16980091061)) (node (lf 6376054863) (lf 1080973869248479296) (lf 6376054863) (lf 6376054863)) (node (lf 69826975162455) (lf 1130531063778312272) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10920940888539839889416) (lf 1116988376039227438) (lf 15839461484) (lf 10920940888539839889416)) (node (lf 1035945575395639430) (lf 9150503889449974857772) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927719) (lf 963882476215320652) (lf 7449927719) (lf 7449927719)) (node (lf 1139548161054572732) (lf 1044953869933412360) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 11208351879) (lf 3522869) (lf 1107966880112836628) (lf 11208351879)) (node (lf 62126769446959) (lf 1080976073842098252) (lf 62126769446959) (lf 62126769446959)) (node (lf 61028197523471) (lf 1135002771931168814) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057627309) (lf 1130533257969762312) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1543675923) (lf 3309929) (lf 9076680879959936892964) (lf 1543675923)) (node (lf 135801968320663) (lf 783718700582027304) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 1135006070466150452) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986913395) (lf 1130517866820010022) (lf 7986913395) (lf 7986913395))) (node (node (lf 88255274378863047984037892) (lf 1080956280485314600) (lf 936856486981271620) (lf 88255274378863047984037892)) (node (lf 1441187619047702576) (lf 783720897457799212) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 843843) (lf 117653516222528) (lf 843843) (lf 843843)) (node (lf 140204310421687) (lf 1130537662458789992) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1044936279962468488) (lf 963869287243235380) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 110514274869385) (lf 9298122878036193493036) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500754985) (lf 9371909871923351961676) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162371) (lf 972867688861040652) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335431) (lf 3178765) (lf 6051207674188580175886) (lf 1335431)) (node (lf 59926403915789) (lf 1144021519950659638) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302231115) (lf 9297969756748374245422) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899561) (lf 136347495694414) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9597722763) (lf 3342661) (lf 828752501456273430) (lf 9597722763)) (node (lf 16308920467) (lf 136350381572180) (lf 16308920467) (lf 16308920467)) (node (lf 132505178579145) (lf 819754093462863924) (lf 132505178579145) (lf 132505178579145)) (node (lf 61030076637231) (lf 16845471756) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 12080816260) (lf 3309941) (lf 1062940778772693030) (lf 12080816260)) (node (lf 516147) (lf 92364211748904) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 7896125297933001785398) (lf 1827037) (lf 1827037)) (node (lf 112434676557187077582389332) (lf 138001998348358) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 56628540203047) (lf 94568939421740) (lf 8707755023276515573828) (lf 56628540203047)) (node (lf 97926681079912863791333380) (lf 9371756731943835041836) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 1144052852273938496) (lf 7315726437) (lf 7315726437)) (node (lf 136905775554745) (lf 7231871349203642138632) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 2483200005) (lf 3490077) (lf 9529851918) (lf 2483200005)) (node (lf 26941189349415) (lf 13087014976) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827939109294114947140) (lf 963865983540789294) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 1135039055815114836) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552835717) (lf 3375445) (lf 747687701318516772) (lf 112711552835717)) (node (lf 134702859493557) (lf 138549404860512) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327135158293) (lf 1144013269854847028) (lf 64327135158293) (lf 64327135158293)) (node (lf 1144046262788341934) (lf 81372115238932) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 18790662164) (lf 3359103) (lf 127555697705008) (lf 18790662164)) (node (lf 1548349) (lf 7896125290236420390952) (lf 1548349) (lf 1548349)) (node (lf 6241820749) (lf 8855401025763917086774) (lf 6241820749) (lf 6241820749)) (node (lf 1135043461982748852) (lf 1130538759554515012) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 8486322024707295297670) (lf 95668450885678) (lf 14497136710) (lf 8486322024707295297670)) (node (lf 98531217821735768226848834) (lf 94564442964012) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906676901) (lf 963880277863219272) (lf 15906676901) (lf 15906676901)) (node (lf 1040507) (lf 972885280778911752) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4764803079) (lf 3375405) (lf 7231862348601457147924) (lf 4764803079)) (node (lf 131403384938639) (lf 963880284506996808) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707800064226900869260) (lf 9371864819434403758126) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110016382146554406048989228) (lf 1130480481410842632) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9597722761) (lf 3473761) (lf 882806693040783396) (lf 9597722761)) (node (lf 11437260579116744491030) (lf 774711500119310376) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 119311441748119) (lf 1144013269854961716) (lf 119311441748119) (lf 119311441748119)) (node (lf 13577312605488242360368) (lf 1130531059885998102) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1335331) (lf 900812289282998307) (lf 1062963868517138480) (lf 1335331)) (node (lf 4362592311) (lf 8855401018067335692328) (lf 4362592311) (lf 4362592311)) (node (lf 1827031) (lf 112156629106752) (lf 1827031) (lf 1827031)) (node (lf 113039213253971786519593014) (lf 1130537660848177232) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 128104447402149) (lf 1144009973803499566) (lf 129757942218856) (lf 128104447402149)) (node (lf 40136939708425) (lf 963864884029276204) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 1135019264605536332) (lf 16040927463) (lf 16040927463)) (node (lf 69826975227999) (lf 130851011411976) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 13356032135) (lf 3391803) (lf 936849887495585812) (lf 13356032135)) (node (lf 62126769446953) (lf 5637783619) (lf 62126769446953) (lf 62126769446953)) (node (lf 100949364644900102929432590) (lf 9150548926545760272430) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127393965) (lf 16845438984) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161191059) (lf 3506539) (lf 9002902910864219226148) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 810740296198815784) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136903762043081) (lf 9372026952319524274228) (lf 136903762043081) (lf 136903762043081)) (node (lf 16577896691) (lf 1130534359494672422) (lf 16577896691) (lf 16577896691))) (node (node (lf 95119098552453) (lf 1144006675268616232) (lf 1044943977549987910) (lf 95119098552453)) (node (lf 175926223028272) (lf 7895990184446622285868) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892581) (lf 138546787287104) (lf 1892581) (lf 1892581)) (node (lf 140204310192311) (lf 1130537662727225452) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3154468875) (lf 1080962874132037667) (lf 3154468875) (lf 3154468875)) (node (lf 119310502125705) (lf 1135001672419639340) (lf 119310502125705) (lf 119310502125705)) (node (lf 66527500509225) (lf 1144026463994642508) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227907) (lf 936825693676109836) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 12349177868) (lf 286725)) (node (lf 15772000427) (lf 1144013272338382900) (lf 15772000427) (lf 15772000427)) (node (lf 119310502109321) (lf 9372062976718496792620) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807751488355205487591464) (lf 6443139150) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 4899020805) (lf 3408193) (lf 107762072190996) (lf 4899020805)) (node (lf 1466419) (lf 136352529055822) (lf 1466419) (lf 1466419)) (node (lf 62127843434573) (lf 1135002771931267118) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298226494919463764140) (lf 137998104920076) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 172051) (lf 3162479) (lf 1098997067341004836) (lf 172051)) (node (lf 136901614297257) (lf 810740298346299432) (lf 136901614297257) (lf 136901614297257)) (node (lf 16644776136) (lf 963870381587300406) (lf 16644776136) (lf 16644776136)) (node (lf 2007157) (lf 138001863180336) (lf 2007157) (lf 2007157))) (node (node (lf 125906229502117) (lf 819749693805658147) (lf 134154915610740) (lf 125906229502117)) (node (lf 614467) (lf 9371729710346070769708) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 1135024762163740736) (lf 1925351) (lf 1925351)) (node (lf 9150697582724241866934) (lf 1130538762775740532) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 1335443) (lf 3211535) (lf 7305649321597894688782) (lf 1335443)) (node (lf 130303739125925) (lf 112163272884288) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 819750795330633774) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579048063176) (lf 1144046255204073550) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3020005387) (lf 3342663) (lf 90170020102166) (lf 3020005387)) (node (lf 64324987297813) (lf 139646433132611) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 9297978767246163886132) (lf 1728595) (lf 1728595)) (node (lf 140203907735787) (lf 1130511268139532302) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5838921751) (lf 3449251) (lf 972885282792177702) (lf 5838921751)) (node (lf 1564861) (lf 1134999473396121640) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 100061195911222) (lf 1827019) (lf 1827019)) (node (lf 136905641320629) (lf 138004682702958) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 100617059377319) (lf 1080958476085461027) (lf 9002947964452679057476) (lf 100617059377319)) (node (lf 125907571875973) (lf 7896026213243641315372) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693637) (lf 9298077857433082495048) (lf 7315693637) (lf 7315693637)) (node (lf 136905641238713) (lf 936823494652854280) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 11074084997) (lf 3260709) (lf 8560181040999756775438) (lf 11074084997)) (node (lf 34637770711055) (lf 138549404860480) (lf 34637770711055) (lf 34637770711055)) (node (lf 112713566560397) (lf 1144009971319963694) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792478797) (lf 1080981565830070358) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1215997189164187654) (lf 3359063) (lf 8560036937906308562980) (lf 1215997189164187654)) (node (lf 134702859460773) (lf 1117024657037197379) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544308438262509764628) (lf 918833285667848244) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 62129856946225) (lf 138003206012948) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 156134677839884) (lf 3506559) (lf 891820483057057840) (lf 156134677839884)) (node (lf 4094074925) (lf 9371864816135868874792) (lf 4094074925) (lf 4094074925)) (node (lf 1024093) (lf 1135007169977778230) (lf 1024093) (lf 1024093)) (node (lf 69827109511255) (lf 1130533262130511942) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 26940786663433) (lf 107214061289518) (lf 14497218640) (lf 26940786663433)) (node (lf 127008023060679) (lf 7527172396562072010796) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 1135017065582428232) (lf 1892455) (lf 1892455)) (node (lf 2056427) (lf 7674737322161552801800) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4764917767) (lf 3178801) (lf 101165002260500) (lf 4764917767)) (node (lf 1071961176664227982) (lf 1135017070347386952) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535523139599) (lf 1116988373153202222) (lf 44535523139599) (lf 44535523139599)) (node (lf 139104127639725) (lf 137997836484616) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1712271) (lf 3195235) (lf 1098979475154960420) (lf 1712271)) (node (lf 101717107957927) (lf 9297933724652820332584) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415255) (lf 1144013269855010868) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507057856721) (lf 1130511269615927332) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1351843) (lf 92369916117032) (lf 1769520) (lf 1351843)) (node (lf 8523341871) (lf 1134999473396383784) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348688) (lf 5637783616) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140204444672231) (lf 138004682965102) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 128105521160357) (lf 107214463828020) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120437257) (lf 1144008871808450604) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 1117004865827668044) (lf 16040911047) (lf 16040911047)) (node (lf 115457101795695841518534718) (lf 972858892767887372) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 8707800028486463782924) (lf 1106053)) (node (lf 8633859947400709554314) (lf 107214598160438) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906121) (lf 7527082325669036064814) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789404841) (lf 139646433132622) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13490004103) (lf 3522881) (lf 114359142055956) (lf 13490004103)) (node (lf 7717969971) (lf 139651063988302) (lf 7717969971) (lf 7717969971)) (node (lf 53331750395977) (lf 9372026949020989390894) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856929839) (lf 1130517865075179532) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 696341) (lf 3408241) (lf 9076843009546522525732) (lf 696341)) (node (lf 1116994424628740264) (lf 7527091329569755938856) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1007709) (lf 1144014369366474806) (lf 1007709) (lf 1007709)) (node (lf 68727329415253) (lf 138004279394352) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 8412526040113757855906) (lf 94568939257900) (lf 15839199340) (lf 8412526040113757855906)) (node (lf 1663171) (lf 810742496161595436) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 138546787385408) (lf 1990891) (lf 1990891)) (node (lf 66528440393833) (lf 78074452492296) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 872488965) (lf 3424537) (lf 8781388847497343172622) (lf 872488965)) (node (lf 846771849111306380) (lf 10939433024) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535388921925) (lf 9150404811357684154414) (lf 44535388921925) (lf 44535388921925)) (node (lf 9150666052579047833768) (lf 1080981565829988436) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5167751181) (lf 3490125) (lf 118757322522646) (lf 5167751181)) (node (lf 101716973740197) (lf 1080981571400237142) (lf 101716973740197) (lf 101716973740197)) (node (lf 7718232147) (lf 98961281515572) (lf 7718232147) (lf 7718232147)) (node (lf 140203907735727) (lf 1130531059349127182) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12282159239) (lf 3375485) (lf 1071975469710950438) (lf 12282159239)) (node (lf 1564851) (lf 900812290088566824) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 1135007169977630774) (lf 2056395) (lf 2056395)) (node (lf 136905641205941) (lf 1130512371275055172) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 127005875314855) (lf 1144008874291871788) (lf 127556503011396) (lf 127005875314855)) (node (lf 8412634141899923931268) (lf 9297978762848117375020) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 1080973869248528456) (lf 6778560549) (lf 6778560549)) (node (lf 1121531563521933496) (lf 882806691161735176) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 11074183301) (lf 3211559) (lf 127552879132686) (lf 11074183301)) (node (lf 91277957880799342247591950) (lf 139646432993344) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130306960662733) (lf 918829986730311726) (lf 130306960662733) (lf 130306960662733)) (node (lf 68727060930637) (lf 1117024657037197408) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1171595) (lf 3473755) (lf 101166076002340) (lf 1171595)) (node (lf 9002857885867424759956) (lf 1135039060579942512) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426781003799) (lf 9298077846437966217268) (lf 65426781003799) (lf 65426781003799)) (node (lf 62129722695761) (lf 1130534358286712852) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1279072875734794252) (lf 131954482479139) (lf 13153894448) (lf 1279072875734794252)) (node (lf 8389107757) (lf 1080956277062484008) (lf 8389107757) (lf 8389107757)) (node (lf 6510338135) (lf 109956397858880) (lf 6510338135) (lf 6510338135)) (node (lf 69826975260759) (lf 13288562758) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 57727649128485) (lf 107214061436974) (lf 9076870055333542608976) (lf 57727649128485)) (node (lf 963880284776317062) (lf 7896125292435443646508) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274535) (lf 9372062992111659581512) (lf 7047274535) (lf 7047274535)) (node (lf 114852565098911132447113276) (lf 972891877848776712) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11208302727) (lf 3391797) (lf 1044916484390125588) (lf 11208302727)) (node (lf 62125695688749) (lf 112161125564492) (lf 62125695688749) (lf 62125695688749)) (node (lf 61028331806735) (lf 95663954755630) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057823917) (lf 1130517864806744072) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1712265) (lf 3178857) (lf 8560172045895129923620) (lf 1712265)) (node (lf 135802102669463) (lf 7527055300772736909352) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 9371909858729212428340) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507124990160) (lf 138001058676774) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1351717) (lf 92369916264488) (lf 16375513136) (lf 1351717)) (node (lf 1564847) (lf 9372026945722454507560) (lf 1564847) (lf 1564847)) (node (lf 876645) (lf 136347495546944) (lf 876645) (lf 876645)) (node (lf 136905775440055) (lf 2056408) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1044936279962468516) (lf 107214463942708) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 114912455614661) (lf 1144008871808499756) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 8855401037858544992332) (lf 15503777959) (lf 15503777959)) (node (lf 1148555360443547838) (lf 828752500785184780) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1597573) (lf 3260681) (lf 6051198666989325418510) (lf 1597573)) (node (lf 26941055082509) (lf 1116992774085738550) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262138234951729288) (lf 810743596881182766) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803301) (lf 1135024762163740750) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 900812293645844612) (lf 3227973) (lf 129752305074196) (lf 900812293645844612)) (node (lf 16308936883) (lf 6443139139) (lf 16308936883) (lf 16308936883)) (node (lf 12396716465226540220488) (lf 819754092523339828) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 69826572574767) (lf 1130534357749841932) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10000416900) (lf 3195253) (lf 936839987327270950) (lf 10000416900)) (node (lf 499763) (lf 9297978760649094119464) (lf 499763) (lf 499763)) (node (lf 680011) (lf 9371846809433940754486) (lf 680011) (lf 680011)) (node (lf 66528306044981) (lf 138005219033136) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1368103) (lf 918841537910636588) (lf 7674737355146901635140) (lf 1368103)) (node (lf 55531042086981) (lf 8855247897879028072492) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990819) (lf 1144046255204073536) (lf 1990819) (lf 1990819)) (node (lf 206716307161192) (lf 90169080578056) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 1409392645) (lf 3391773) (lf 101164599607310) (lf 1409392645)) (node (lf 8707709974640019669132) (lf 6442975267) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 918829986595995694) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 138546787385428) (lf 16040960235) (lf 16040960235))) (node (node (lf 11610988677) (lf 3244369) (lf 14496743446) (lf 11610988677)) (node (lf 134702322573477) (lf 131954482479200) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309182611) (lf 1080962874132135988) (lf 16309182611) (lf 16309182611)) (node (lf 9372026984762366017710) (lf 1130538755930636302) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1543675913) (lf 3473789) (lf 108863999754288) (lf 1543675913)) (node (lf 2056371) (lf 9298059825442386935848) (lf 2056371) (lf 2056371)) (node (lf 6510321741) (lf 1116992771199762486) (lf 6510321741) (lf 6510321741)) (node (lf 1135043461982863540) (lf 1130533261996294212) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 8486322024707362447522) (lf 878300895061114926) (lf 8560226107782356140102) (lf 8486322024707362447522)) (node (lf 47834058006599) (lf 94563235004460) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241445) (lf 109957605916744) (lf 15638241445) (lf 15638241445)) (node (lf 1121530463204868280) (lf 12349145096) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1006706695) (lf 3457321) (lf 6125057704176870785044) (lf 1006706695)) (node (lf 131403384971431) (lf 109956397858883) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886822541) (lf 8855355985369596788782) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792429613) (lf 1144050653250650208) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1433743) (lf 3375457) (lf 1044925280483147812) (lf 1433743)) (node (lf 1499191) (lf 1144052856904466556) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672278) (lf 98962489589812) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13577312605488510992464) (lf 1130511268676403222) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1564815) (lf 810740302842593320) (lf 13288128560) (lf 1564815)) (node (lf 16980091053) (lf 1116985074618368040) (lf 16980091053) (lf 16980091053)) (node (lf 8523604055) (lf 112155421147200) (lf 8523604055) (lf 8523604055)) (node (lf 69826975162423) (lf 1130533262801600592) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10920940892388331913224) (lf 1135002774548742190) (lf 15973679214) (lf 10920940892388331913224)) (node (lf 1646665) (lf 9298077842039919706156) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 112156629123148) (lf 7986798663) (lf 7986798663)) (node (lf 1139548160517701820) (lf 14496628744) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 13355835527) (lf 3359031) (lf 9932505108) (lf 13355835527)) (node (lf 35737416605737) (lf 1117004870861127756) (lf 35737416605737) (lf 35737416605737)) (node (lf 100949364644900102929465414) (lf 1144009971320127534) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127590605) (lf 1130534357481406472) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3422724115) (lf 3342697) (lf 107763145932836) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 8855220874082240544808) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076770979996205891734) (lf 1144013269855109172) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852679251) (lf 138003206160422) (lf 7852679251) (lf 7852679251))) (node (node (lf 88255274414891845003001860) (lf 1080971124227833896) (lf 118760410644548) (lf 88255274414891845003001860)) (node (lf 1441187619047702576) (lf 7527055302971760164908) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 843811) (lf 6443139136) (lf 843811) (lf 843811)) (node (lf 135805995245751) (lf 1130538761970434152) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1044936279962452104) (lf 98962489376803) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 119311039013063) (lf 9371909854331165917228) (lf 119311039013063) (lf 119311039013063)) (node (lf 66528037642313) (lf 1080976068271931468) (lf 66528037642313) (lf 66528037642313)) (node (lf 3187075) (lf 8560027917512914272268) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597575) (lf 3195149) (lf 6125057700878335901710) (lf 1597575)) (node (lf 90671650296583557193433100) (lf 109962102112320) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7181279307) (lf 9371756733043346669614) (lf 7181279307) (lf 7181279307)) (node (lf 136905372803273) (lf 138546787385422) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624254603) (lf 3162439) (lf 7231862349700968775702) (lf 13624254603)) (node (lf 8929043885775664726162) (lf 136352529055828) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027432137) (lf 819754093865517108) (lf 14027432137) (lf 14027432137)) (node (lf 69826438291535) (lf 1130485979371716622) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1237015) (lf 3162487) (lf 11140464678) (lf 1237015)) (node (lf 516139) (lf 92364614402088) (lf 516139) (lf 516139)) (node (lf 1810643) (lf 918834385984782390) (lf 1810643) (lf 1810643)) (node (lf 112434676557187077582389300) (lf 138002669437008) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 88858040197222780681601030) (lf 107213927120940) (lf 8781541999571487998020) (lf 88858040197222780681601030)) (node (lf 97926681115941660810297348) (lf 819749694476828716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 918844280381472840) (lf 7852597349) (lf 7852597349)) (node (lf 136905775456473) (lf 91268592222216) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 4630683653) (lf 3522845) (lf 118759604994062) (lf 4630683653)) (node (lf 26941189316623) (lf 131952334995520) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344237589254090412032012) (lf 95663954591790) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 1144046255204073556) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828891447050372) (lf 3391829) (lf 828753601907441700) (lf 918828891447050372)) (node (lf 101716973625493) (lf 138551552344160) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 900818886755680308) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144045712696983726) (lf 137998641790996) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 18790662152) (lf 3383707) (lf 129754720993328) (lf 18790662152)) (node (lf 4362575925) (lf 918826689403387944) (lf 4362575925) (lf 4362575925)) (node (lf 8389369941) (lf 9298122883533751631926) (lf 8389369941) (lf 8389369941)) (node (lf 2023543) (lf 16845930564) (lf 2023543) (lf 2023543))) (node (node (lf 1384489) (lf 107214061174830) (lf 127556637229126) (lf 1384489)) (node (lf 98530627489893313900199942) (lf 1080958476085624876) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443547845) (lf 8855401035659521736776) (lf 16443547845) (lf 16443547845)) (node (lf 1007723) (lf 8560172030501967134728) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1543626759) (lf 3391789) (lf 7305649324896429572116) (lf 1543626759)) (node (lf 855780147877691534) (lf 109957605818403) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707854109071898132620) (lf 95663149400110) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091627) (lf 1130481580922486792) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1171597) (lf 3490145) (lf 891813892295540772) (lf 1171597)) (node (lf 11437512784544503578662) (lf 774711500521963560) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610110881991) (lf 963869282075836468) (lf 122610110881991) (lf 122610110881991)) (node (lf 13577312604388730732592) (lf 1130534358420930582) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 303139) (lf 900827139132686376) (lf 13959299120) (lf 303139)) (node (lf 4362592303) (lf 9298122875837170237480) (lf 4362592303) (lf 4362592303)) (node (lf 2089183) (lf 1080976068271767616) (lf 2089183) (lf 2089183)) (node (lf 113038991888536552793096246) (lf 1130538760359821392) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 101716168335497) (lf 1144021519413788718) (lf 130857453863016) (lf 101716168335497)) (node (lf 57729796874311) (lf 94564443078700) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 1144026463994495052) (lf 16577798375) (lf 16577798375)) (node (lf 14093884496544902529118) (lf 135249057988616) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 7305658333200028598407) (lf 3506491) (lf 118759605043220) (lf 7305658333200028598407)) (node (lf 91882494649641645491191848) (lf 13086916686) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 100949364644899552838074382) (lf 9298122879135705120814) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298240007368016167116) (lf 1130481581190922252) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12013723795) (lf 3195245) (lf 108862657576996) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 7379508369780556333096) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564376776) (lf 9372080995515052818484) (lf 14564376776) (lf 14564376776)) (node (lf 16443662547) (lf 1130537658029604902) (lf 16443662547) (lf 16443662547))) (node (node (lf 125905692598437) (lf 1144021519011135528) (lf 13289062470) (lf 125905692598437)) (node (lf 175926223011888) (lf 783720899605282860) (lf 175926223011888) (lf 175926223011888)) (node (lf 1925349) (lf 139646433132608) (lf 1925349) (lf 1925349)) (node (lf 135805189939383) (lf 16846258284) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7181033515) (lf 1080962877555081268) (lf 7181033515) (lf 7181033515)) (node (lf 128106595147913) (lf 1144008871808598060) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205487820872) (lf 9150666036628746534988) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3293443) (lf 118756651433996) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 90119) (lf 3449251) (lf 107761535320076) (lf 90119)) (node (lf 11745452171) (lf 1144021519816441908) (lf 11745452171) (lf 11745452171)) (node (lf 128106595131529) (lf 9372080991117006307372) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751488355205353373736) (lf 131948912214094) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 4899282953) (lf 3440961) (lf 7674737328758622568468) (lf 4899282953)) (node (lf 3691421747) (lf 138549404860494) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412361) (lf 1144009971320225838) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007367613317292) (lf 138001058463756) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5704425491) (lf 3244399) (lf 1108004266595762212) (lf 5704425491)) (node (lf 136901614280873) (lf 9297969753449839362088) (lf 136901614280873) (lf 136901614280873)) (node (lf 778333) (lf 100062001102902) (lf 778333) (lf 778333)) (node (lf 68727597867123) (lf 138001997414448) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 125905692565637) (lf 819749701120606252) (lf 135254427238518) (lf 125905692565637)) (node (lf 680003) (lf 6715425585324827770924) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 1144031961552699456) (lf 1990887) (lf 1990887)) (node (lf 9372063017957162926262) (lf 16846323828) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 1597587) (lf 3244303) (lf 972867688995258382) (lf 1597587)) (node (lf 130304812884133) (lf 10939383872) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772246155) (lf 7896026214343152943150) (lf 15772246155) (lf 15772246155)) (node (lf 9150666052579048063144) (lf 1135043453861691470) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5167489035) (lf 3457353) (lf 7674593214670058078230) (lf 5167489035)) (node (lf 11363464594523139899412) (lf 139651063988308) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 5839167571) (lf 9371765743541136310324) (lf 5839167571) (lf 5839167571)) (node (lf 132507192090799) (lf 1130512367651176462) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12282159251) (lf 3539321) (lf 107763280150566) (lf 12282159251)) (node (lf 1548467) (lf 1144006672785080360) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 963870381587415094) (lf 2056415) (lf 2056415)) (node (lf 139104664576181) (lf 138005085356148) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 96218610196615) (lf 1080958479508570156) (lf 114362363281476) (lf 96218610196615)) (node (lf 125907840311429) (lf 819749696624312364) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315693605) (lf 9371864833728054919240) (lf 7315693605) (lf 7315693605)) (node (lf 136905641107641) (lf 118756382998536) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 13221568645) (lf 3309861) (lf 108861181181966) (lf 13221568645)) (node (lf 61026049777679) (lf 138551552344128) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871693) (lf 7527172397661583638574) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792478765) (lf 1117010363385905238) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1216014781350232070) (lf 3490135) (lf 8781397866791225835556) (lf 1216014781350232070)) (node (lf 134702322458773) (lf 1117024662070427760) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 7896125296833490157620) (lf 1761367) (lf 1761367)) (node (lf 62129856913489) (lf 1130531059751780372) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 156136825323532) (lf 3539327) (lf 936856480001851440) (lf 156136825323532)) (node (lf 499765) (lf 92364614516776) (lf 499765) (lf 499765)) (node (lf 16980353229) (lf 1144014369366736950) (lf 16980353229) (lf 16980353229)) (node (lf 69827109511223) (lf 1130534361642156102) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 57727649128487) (lf 107214061338670) (lf 127557308317776) (lf 57727649128487)) (node (lf 118210990497927) (lf 900814489917128748) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449944167) (lf 1144024264971386952) (lf 7449944167) (lf 7449944167)) (node (lf 2072701) (lf 972886380290555912) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4765048839) (lf 3244337) (lf 882786895388868628) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 1144024269602144328) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028331806791) (lf 1135002771931119662) (lf 61028331806791) (lf 61028331806791)) (node (lf 130307900154029) (lf 138001058430984) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1155209) (lf 3260771) (lf 12349374500) (lf 1155209)) (node (lf 135802102669491) (lf 6715398561528040243240) (lf 135802102669491) (lf 135802102669491)) (node (lf 118211661586583) (lf 963869282746941492) (lf 118211661586583) (lf 118211661586583)) (node (lf 1085498367919587536) (lf 891802894427799588) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1368227) (lf 107213658636328) (lf 15570108464) (lf 1368227)) (node (lf 12819292335) (lf 1144006672785342504) (lf 12819292335) (lf 12819292335)) (node (lf 193520556818512) (lf 117653516173376) (lf 193520556818512) (lf 193520556818512)) (node (lf 140204444672215) (lf 138005085618292) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 128104447385737) (lf 900827139937992756) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259970569) (lf 94564443127852) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 1135019264605585484) (lf 16040911015) (lf 16040911015)) (node (lf 140204310388959) (lf 6051207673089068548108) (lf 140204310388959) (lf 140204310388959))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 114358605185036) (lf 1138821)) (node (lf 1417261) (lf 100066497560630) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 810743595673223214) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835915977) (lf 117654187327566) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11342520453) (lf 3547567) (lf 1044953870738718740) (lf 11342520453)) (node (lf 92487031301390908245950482) (lf 117658683621460) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843418185) (lf 9298276001523035996206) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856897103) (lf 138003205947404) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 5704687637) (lf 3457393) (lf 127554355527716) (lf 5704687637)) (node (lf 136351858475176) (lf 7896026211044618059816) (lf 136351858475176) (lf 136351858475176)) (node (lf 778323) (lf 900819986267308086) (lf 778323) (lf 778323)) (node (lf 68727597867109) (lf 138004547862576) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 8412490009117514285188) (lf 107213926957100) (lf 15973417070) (lf 8412490009117514285188)) (node (lf 1728707) (lf 810742496564248620) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 139646433230912) (lf 1925315) (lf 1925315)) (node (lf 1693419988264583272) (lf 666607514862911496) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 1409359877) (lf 3490073) (lf 9002749776382260445198) (lf 1409359877)) (node (lf 1062952877763674276) (lf 13086916672) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 42336231399437) (lf 9297978763947629002798) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052578913616040) (lf 1144031961552699476) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9887797121270128132100) (lf 3359055) (lf 10066722838) (lf 9887797121270128132100)) (node (lf 101716973740181) (lf 1135024764781297750) (lf 101716973740181) (lf 101716973740181)) (node (lf 102158438002440724053245970) (lf 98961684168756) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140203773485231) (lf 1130533258372415502) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14429642887) (lf 3391869) (lf 14496874534) (lf 14429642887)) (node (lf 1564843) (lf 7896107275837910876200) (lf 1564843) (lf 1564843)) (node (lf 1126021967398977738) (lf 1144014369366589494) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 139104664461493) (lf 1130517868833275972) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 100617059360903) (lf 1144021519279570988) (lf 129755526299716) (lf 100617059360903)) (node (lf 1026930679425286276) (lf 9371765739143089799212) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906709733) (lf 1135017065582280776) (lf 15906709733) (lf 15906709733)) (node (lf 1121531563521802424) (lf 891813890416492552) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 13221666949) (lf 3227943) (lf 129751902421006) (lf 13221666949)) (node (lf 91277957943850287122169870) (lf 139651063988288) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323533) (lf 918829987132964910) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930605) (lf 1135039055815114848) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745222795) (lf 3490139) (lf 882795691481890852) (lf 11745222795)) (node (lf 9002839869819446395028) (lf 1144046259834699888) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65427317907527) (lf 9371864822732938641460) (lf 65427317907527) (lf 65427317907527)) (node (lf 62129722695729) (lf 1130538756333289492) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1237135) (lf 136350381572163) (lf 936857579513495600) (lf 1237135)) (node (lf 1024061) (lf 1134999473396236328) (lf 1024061) (lf 1024061)) (node (lf 6510338127) (lf 963880277192015936) (lf 6510338127) (lf 6510338127)) (node (lf 69826975260727) (lf 16845946950) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 57727112224777) (lf 1080959579020197934) (lf 130855843250256) (lf 57727112224777)) (node (lf 1035937878814244998) (lf 918828888426643500) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986864231) (lf 9372081006510169096264) (lf 7986864231) (lf 7986864231)) (node (lf 1139548161054703836) (lf 8560226073697495678984) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13355786375) (lf 3424565) (lf 1062930883168043028) (lf 13355786375)) (node (lf 35737416622121) (lf 112163273048140) (lf 35737416622121) (lf 35737416622121)) (node (lf 43435743043599) (lf 1080959575597416494) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104396091597) (lf 138003205914632) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 114358739894408) (lf 3211625) (lf 8781532974780047196196) (lf 114358739894408)) (node (lf 100617327796375) (lf 783718699776720936) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 1080962874132398132) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507124957392) (lf 1130511269750145062) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 29140078370853) (lf 107213658783784) (lf 16509747248) (lf 29140078370853)) (node (lf 17114325167) (lf 9372080988917983051816) (lf 17114325167) (lf 17114325167)) (node (lf 827427) (lf 138546787237952) (lf 827427) (lf 827427)) (node (lf 136905775308983) (lf 1130533264412213352) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1044928033423917192) (lf 98966985932852) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 119310502125765) (lf 963864884700430380) (lf 119310502125765) (lf 119310502125765)) (node (lf 9076870068535266164902) (lf 9150548943038434689100) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 1148555359906676926) (lf 7231862344203410636812) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1138823) (lf 3293449) (lf 828743704826249230) (lf 1138823)) (node (lf 59926672416805) (lf 1135007172595253302) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443769480) (lf 8855247898978539700270) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789388489) (lf 1144031961552699470) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1006739467) (lf 3260741) (lf 6125057705276382412822) (lf 1006739467)) (node (lf 12282388627) (lf 13087014996) (lf 12282388627) (lf 12282388627)) (node (lf 12396716473473078771784) (lf 7379517383576880857140) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129856700463) (lf 1130537656284774412) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12080816274) (lf 3228021) (lf 118758396264486) (lf 12080816274)) (node (lf 499755) (lf 900812289283194920) (lf 499755) (lf 499755)) (node (lf 1007699) (lf 918834384776822838) (lf 1007699) (lf 1007699)) (node (lf 66528305913909) (lf 2056240) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 30239724216359) (lf 94568939372588) (lf 972886384317087812) (lf 30239724216359)) (node (lf 97926681115943860034904130) (lf 9150395803058917769260) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8929278100447367282850) (lf 1135043453861691456) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 206716307144808) (lf 747672308155727880) (lf 206716307144808) (lf 206716307144808)))) (node (node (node (lf 2483134469) (lf 3440925) (lf 118756785651726) (lf 2483134469)) (node (lf 1062952877763625100) (lf 10939531328) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928820162573) (lf 95662746632238) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 139646433230932) (lf 15906726059) (lf 15906726059))) (node (node (lf 13758472325) (lf 3162451) (lf 129752439291926) (lf 13758472325)) (node (lf 103916265447589) (lf 136350381572192) (lf 103916265447589) (lf 103916265447589)) (node (lf 1089988771729391762) (lf 1116991671687970868) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1080995317913796782) (lf 16845488142) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 153933104447496) (lf 3506557) (lf 114361557975088) (lf 153933104447496)) (node (lf 2056363) (lf 9371846801737359360040) (lf 2056363) (lf 2056363)) (node (lf 8389402717) (lf 1144014369366638646) (lf 8389402717) (lf 8389402717)) (node (lf 1117027414004498612) (lf 1130534361507938372) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 8486285992611741450374) (lf 819750800632234030) (lf 114362497499206) (lf 8486285992611741450374)) (node (lf 56630687948871) (lf 94563637657644) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443613413) (lf 1080973869248577608) (lf 16443613413) (lf 16443613413)) (node (lf 2056315) (lf 7305793433487435923464) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1543577607) (lf 3506473) (lf 738671705970737172) (lf 1543577607)) (node (lf 131403384971407) (lf 109964249645128) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898132676) (lf 9150503890549486485550) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792233005) (lf 1144052852273938528) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745222795) (lf 3408225) (lf 1071946878650023972) (lf 11745222795)) (node (lf 65424633258023) (lf 774711499179786280) (lf 65424633258023) (lf 65424633258023)) (node (lf 12618104422856248573974) (lf 1080962874132250676) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13577312605488510992432) (lf 1130512368188047382) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1826959) (lf 92369916002344) (lf 118761215098928) (lf 1826959)) (node (lf 138551150149804) (lf 1134999473396285480) (lf 138551150149804) (lf 138551150149804)) (node (lf 8523604047) (lf 112155823800384) (lf 8523604047) (lf 8523604047)) (node (lf 69826975031351) (lf 1071971068778758224) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 101716168335525) (lf 1135014320159031342) (lf 16376332404) (lf 101716168335525)) (node (lf 44535120453701) (lf 9371864818334892130348) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798631) (lf 1080976068271784012) (lf 7986798631) (lf 7986798631)) (node (lf 9335178535360133824700) (lf 127552476479496) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11208417415) (lf 3424567) (lf 882806691967041556) (lf 11208417415)) (node (lf 62125695672361) (lf 1135019267223158860) (lf 62125695672361) (lf 62125695672361)) (node (lf 100948774286038799349235726) (lf 963865984212058158) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127590573) (lf 1130537656016338952) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5570207763) (lf 3391851) (lf 972886382169604132) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 9371729708147047514152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 9150666023434607001652) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852679219) (lf 1130531060959739942) (lf 7852679219) (lf 7852679219))) (node (node (lf 88255274414894044026257412) (lf 1116999921246863400) (lf 1044942878038360132) (lf 88255274414894044026257412)) (node (lf 175926223028284) (lf 783720898397323308) (lf 175926223028284) (lf 175926223028284)) (node (lf 942187) (lf 131948912214080) (lf 942187) (lf 942187)) (node (lf 140204310323415) (lf 16846225512) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1400875) (lf 98966986031156) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 1080958476085887020) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642281) (lf 1117004865827766348) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195139) (lf 9076536751577721241612) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204363) (lf 3244301) (lf 738668407435853838) (lf 1204363)) (node (lf 90673421238059478307651620) (lf 109964249595968) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7181295691) (lf 819750793988456494) (lf 7181295691) (lf 7181295691)) (node (lf 136905372803241) (lf 139646433230926) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11476787339) (lf 3211591) (lf 7305649325995941199894) (lf 11476787339)) (node (lf 1482805) (lf 138549404860500) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 7896026217641687826484) (lf 16174948557) (lf 16174948557)) (node (lf 69826438094895) (lf 1130494775464869902) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3691175955) (lf 3252619) (lf 118759605190694) (lf 3691175955)) (node (lf 1007679) (lf 963862685005905960) (lf 1007679) (lf 1007679)) (node (lf 1810635) (lf 8855355989767643299894) (lf 1810635) (lf 1810635)) (node (lf 112434528969722038816768052) (lf 16846094520) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 88859811084653856798556166) (lf 963864889196724268) (lf 108864805060676) (lf 88859811084653856798556166)) (node (lf 97926681115943859833552900) (lf 7527091331768779194412) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 918844280784126024) (lf 7047258181) (lf 7047258181)) (node (lf 136905775456441) (lf 101164196954120) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 4630814725) (lf 3178789) (lf 12349194254) (lf 4630814725)) (node (lf 61026184060967) (lf 131954482479168) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114947084) (lf 1080959575597252654) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 1135043453861691476) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 3424597) (lf 7231871364596804927524) (lf 1171471)) (node (lf 134702591025317) (lf 139648916504672) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544200348022960848916) (lf 900818887963639860) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1974385) (lf 101165002874900) (lf 1974385) (lf 1974385))) (node (node (lf 18790645768) (lf 3408255) (lf 130854232637488) (lf 18790645768)) (node (lf 4362575917) (lf 8855355982071061905448) (lf 4362575917) (lf 4362575917)) (node (lf 761941) (lf 9371909859828724056118) (lf 761941) (lf 761941)) (node (lf 69827109511283) (lf 1130517868967493702) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 26940786663461) (lf 900815593925050414) (lf 129755660517446) (lf 26940786663461)) (node (lf 98531217785703672605851654) (lf 1116987273641459756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547813) (lf 9371909869724328706120) (lf 16443547813) (lf 16443547813)) (node (lf 2072827) (lf 8707745983091911983112) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2617368583) (lf 3457325) (lf 972867689397911572) (lf 2617368583)) (node (lf 1071961176664260774) (lf 109964249792584) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854107422429315212) (lf 963865983540903982) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057873101) (lf 1130484879457419272) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14026924173) (lf 3514795) (lf 118759605174308) (lf 14026924173)) (node (lf 11437512784544503578646) (lf 7895981175048344272936) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610110881943) (lf 98962489638964) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507192107241) (lf 1130537656955863062) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 319523) (lf 918826688060915747) (lf 127557845188656) (lf 319523)) (node (lf 8523358271) (lf 9371909852132142661672) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348688) (lf 1117004865827602496) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140204444672243) (lf 16846028880) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 128105521160359) (lf 819754099167117364) (lf 130857722298476) (lf 128105521160359)) (node (lf 44535120453641) (lf 1080958476085739564) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 963882476215369804) (lf 15638257863) (lf 15638257863)) (node (lf 14093884496544902529086) (lf 6051171644292049518604) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1122313) (lf 3522875) (lf 1044936278552674324) (lf 1122313)) (node (lf 11216124826914795126824) (lf 117660831105102) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1712209) (lf 9371909855430677545006) (lf 1712209) (lf 1712209)) (node (lf 9298240007368016167084) (lf 1130484879725854732) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14161207443) (lf 3244397) (lf 114360215797796) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 7527082322370501181480) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16644776150) (lf 918834384642506806) (lf 16644776150) (lf 16644776150)) (node (lf 16577880275) (lf 1130538757541249062) (lf 16577880275) (lf 16577880275))) (node (node (lf 99517145063557) (lf 783720896249823267) (lf 1044949475108126800) (lf 99517145063557)) (node (lf 1597507) (lf 8855220876281263800364) (lf 1597507) (lf 1597507)) (node (lf 1990885) (lf 117654187327552) (lf 1990885) (lf 1990885)) (node (lf 9372063017957968363734) (lf 1130537662861443182) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 90068884478223274941366282) (lf 1116991674574110772) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311039013061) (lf 9150666019036560490540) (lf 119311039013061) (lf 119311039013061)) (node (lf 108807751488355205487820840) (lf 9298239989218691383372) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3318163) (lf 1062926485121531916) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p37038 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x784993c407264d114e1c4804b08a54cc6176830e855f0ae41578338a65f18c432d52f18bbe0e2c1fc92f0a65b0e0c16c930326324c3e98788a288a711541d6444588a6111429743f18b660fc2995c75f0b2d239649588e50af122660b381b88fff1ffc44c532992262476494891ca64f16cc31553178b664c5a992c6350d010fc61f88624a6470bac0dc5321870200cc1ce531f8c6a1ada98ec6df0bb61ada98dc4c705aa04ca98bc389262d4b3e104833891274b3c4495317809e4c5a98cc15f0bb2068293dc5e124f54c5e20183aea62b03c409948f591ea214a989c00d00320452988d23f113d4c3e4698850a61b228c98685fc89bf149422b44db89be136c297530d91a623ca985d2a911d94c2611f819ea5771e04357859689ef0e2c1f992ba89eb13d429184f6a4b701ec92d53078b7a4af2471c38911c54c1616c806291eb220447a85fea607175426883c0a603234c40b52ff80d6025217ec5e900de0f4217dc2fb065a0bf297ec5b10f4618aa97dc5b10f4a18aa031c15f00c54be611c86b8a5ef057c11e819f018a4bd642792f3923e209a978c4e307a1018e2e6806303410f3e37d879b0f090f2e1c583ca85a701d41e742cf85a60c9c167523d80f648f2977d2ef19720d345c452ef86860cf419f8b98a5db148428d836b0fd91cee3b492748e6b0594024818a8d0f1cec2bf87348d071a1c2be868290bf244442f52eb8b96180a974c1f9049d4b9e2e08192a5cb16f439952e386ce0bd28fac24f0f7647d23c3c88111e905ce0ae8037043605ca3c1c7830b0e1e1a0ddc5eb037521fe4a38323111e21fa970c2df128221de4928876a5bf1d146a349159256245296ec169040600a2961c05b25854b6e11c86b6a5b3006c2cb49198bb20efe1c183be908b0e0c03383c082ef16ac0bb8721108a24264848918a5af0a4419c52d582ce179c2cb52d38d76204295bc3df256d4b460ee85e700da06da420c08910824b3e4958812a59b23c4433c91f10cd4b2e30092c9833e4b1e35d88eca58324a443252b7a56e4b0404452c5a55222c2961c383077e022444e92c19252204249dc93b127a22ea95fc20104b922fe49288bea3e71ee48f952bd8712101495dc047075d4ae62cb87c30dfe14ba95bc38302be212c44e81a10e960f0295ac4030c494ace1918883127a21e2497c35d06e9201649788052563235c2b152af86ba0dda956c34106ed248e4998791100f201c491439b87020e6a1ddc38307754aae41f92a992522272953c15d02e51bf63e186fca54b0e042cf83e307354a8e40f88428dfb1bf429752a181f2045294fc55d06e21fba949d2930ac54a763e085590ef61fb294dc61d09361bc2937c35d24dd4a663dd87450fb94a5e1a686570f954a562b2929386f24a4646e88df11154a3e2a0864d23e51f562a387d4a51b1efc3e987d50df616dc2cb4117822e004408d528b82ca01142df82bf03c606423fcc04f07551fde00587f90fed0f4e03c83d2a5131f043af87ed0a461c0a943c5650fc64a168f788d4a50704fc46c882d924a20b21e9c38b09da17a41e9528186de1fc293fc5b3075149f62da81db0c5149ee0b382e903be06e293cc6c90b8e181293bc5a102e549d61b587eaa4e70a6419c527185220bda937c34306f149b649488eca4d703e409947f18f821fc21e6c38b0799246e1c4816500a200a2482c92912091ffe3ff891aa4d33ac42975267909223ba932c5c100a20eb2931c8d3113121264958840879b138c1fa83cc9007200c424526187160f3292fc38b079d496e1c5925aa4bb1f040dd85e70bd61fc292dc5ed079d49662f581b8a4af059c0dd52558b1a1cca929c20104c522be2a7853908ee203e40788aea4a30e2c1e9524fa46e1592926c38b0bda0f4a925c1670bda06ea924c2010ce208ca923c895103f247c40f5245927a22ba47fc91f11fd21ce37d8730901b2034439524386a649063df87d4a47f24ac449523d8bda06e291dc8d5118b24f44625239906a235a42ec93110b9203e40788d50ac948de8f888d6918f237c46348479132234c423523590de249441b47eb8f821faa919c893125623ba619c35f06ca30ca918c71306921f22917c6350cfd243e48786d8a45b21bc4928932a457178c359462f8402097a316c62d0af618ba914c5870b1a1aca913c57b0afa1aca912c80b126d488e051863f243148862f18780921f24ec49e890a9013202448752058696481290fd1ef125948763dd85570d261f72909c3472425486e0b4816b067148661008232a3cf1eec34991e6a42f1efc1aa867b0fad48562fb86daa3ef1ee48fb52138f72151438987c8a42347f41bb520f910a20d64988834a41b47f41ba444f86a208040bc920b089e08ba905c17906a208b2436c93110d948261c6838f0a5d481e25384d4a40b151432787caa4070a44900c20106a20ce28ffc545029147f68f88884a3f7203c46284d4a3f30a1c16f51f78a8a1f22471c5bd075d1aee494884a8d731ae42c286ba911b203444647f58fea238c2bc51f58fc6250c431c91110c5218649e8860a3e71b643e5890d23e324c449751ef927a24ea8f6c0a3046547ae1a8822ea3d315e4476892911c5479e1af85570fc647961bc883b927624f4441480b901620ea1bec48b0a9e15921bdc37d06260dea8f1c539068205222b4c42308ad159e2b485070acd) (ReplayFast.packedGroup 6 0x254035926121fe06f40ce80e701e2077481090e121ba433436984690ae61e2c28190de81e306f4078931508d240ca98ad0f9204a430498a90d0a7134e1c2cf803d11de48fc1ce419d837a01ac93090ff27024e0c9bd81dd01ce067423490f921824c567f889258b9a025c49252b5833e213c97980c9012e039c7f640f1837a03c495a93890f16140c96552b5a1764c5499692b505aa49aa9c4d38920524e3e3698572a7134df49c492b70ae6431298ad37d0706407c85d8feb02be24649968097006a229416a9315100106769c0937b01e20f749be90c5033a3fd29c6c5cb077d4e2e02f823d0b9a067a9c4d2050da643142ec92f4a70f167c30053858bca0f429c1d0e107ba43729c0d02907ba40929bdd0d107ba4352997d02907c6408a24bc5cb0da60efc9628496a5eb017c11e819f25ea032a815cfdf203e354c36f8231205608645d8532d92324c3e9879318833b08f404b85d9251d03c68128ff1012e4304868823d00be03c406480f925e604cc42782d503394c0e21a92a4a5ef1ed437d87b2a1db0f741eb90eca5974df481390d3256e430a95dc061256f176411e9277a4ee24622b9c5cb0c0a23b447892a9116a0efc24a806108563f7c21a8437204640ac2dc83ac81e3434481290c120ba3fc40af823d00be00d404b80c9104a4bcc427819d033e0b542b9813301e21fda95ad37d20ae405482a937f0bb208f493b5299a4521dfa94bc46908ce40b2947c0c925ea067a93cd0f707ba440293bc8a505ca067a92ec5e7036d48c687b83d721d5481686886d321f124f62f683d09263177c1e845d78bae4ada495c5390ac51bf690486fc9253178c95d492580be4bda0bbc15d02ed247e3dc928e9223173496548fb8b9a49e247cc16724b923de1c4937a91d71b1499748e980ce4cb2473c3832605237e0ae927691bb1ee494b48d38aaa4a62468c5b325691f363dc87cc82e305740b8417582ba05d21cbc381072d0e661c08398873f0e041cf41a382be068a0cec15f03390f061c183c0833f057c0cf47df8f761f7a3f2c7bb0fc91f863dd87e08fbb1eec3ee48cd8f724812447c7b924611f263dc87c8877b0e0c1de43c387060f0a3e5c7b90f951f8e3dd87e2907b223c41e4831911e20c2460c8df11b922b646f88c09103237c456482f91be20ba400c8811001208644088209033220440c485991a621623fec8d30ff9228e46988a29197244446548ab922222aa453c911114d2156488885490df249443748c992622322434c93110d11fee49887fa915324c4454487b927a21ea43ac93d10e922d648f88b4903b24ac40e44af925212ba3f9c9290fe518ce47d8632919723e431948c991ee18ca2bcc8eb0af122e64748578916f239c2bc451991a2146243ec8cd0a3121ee464851890d3232c28c44af916e12ba42cc8b9095d0c8e43e83228ff721ec191428f90d20a3a0ffc85903fd002e3fd800a8fe71fcc00547fd8ffa002a400c80100154dfe2ec806708d20efa9a4c06126914c66033931885fb0e2c17e42d387160b4a973c16525cd4b460b392d082e7169c0b9491980ce24623eac7bf0fa91fe61c487f8879b01e41e6527f871249fa93ec5e124f91c0e3e18702841b05a410647e98f821fa23f6c7c10fd91fbe3e087ee836f059c0db41b582ce06d2214c38d0851064e0b28192832305940c8418d82ca06320c7c165031d06ce0b381b287570e241d543b187120ec231ec7c50c791f4e3df87d28fa31efc3e847cf8f7e1f3a1e8c38b07a10a760b5829c896f0e3c25b418b82ca062a3ebc7bf0fad47de1a791f6875b0e241d643a987120ea292cc07724b14d662f49358a4f701dc93d529d86d64a7294fc7c1253d492e03d924aa4cb0e2493252178a8e485a9bec06100ce40729bdc44b07594de6199832f05ed4dde0148589036d4dd64118890919f077491e43cf8df61e2211bc2ed079d08c61188329046d214e28c832310a6233a9b9c06f24bd4b2e0e392caa63701bc964c5e524bd49b631a867ca4074c441df41a18b96068493692ea88a716e4229489d86ce480a429c8df10f906e60ee806d02ce4b442f3825504b206e2425c06d03ba4c8a172c88110a506860af8383109622740d0931b078106e60dc82e5067149e60e3815f24f208fc96452cb82be08fc36492caa58f4b1c30053718ab24a0292cc16705e64962985d30b0c014dbe11c80caa6db0bac3d0830e82370ae408d532382ce4c8a45ec93111794dae90783728dfb1bf429780ff096d0e761c0839ca6d31e9c280536782be06820ddc07702ce0bcc0dd523d82ce48f2984c15f261148f6174923ca6cb167c2e386c90c014c8e2f59322a6c700bc044481791e6234c40b8088a6c301ec926535fa4664baa3c3c8190f0e18029aec78710314d6e4298579110223aa978c07925e14d661c5807909da0f42943c551250d23f649588fca6af011c0f08094a6ab16a425e871e904724a44114907923e241a997c2190b4a10e49975353a58209fa99bc15f266d4d46021809490f324f443c832287e3177c1f8534f86a20b429a6c6fb0efd4d2e23993412693174423983bea68f163435b534582ce48f227ac76f09e9209e450891f104e03121d7c389075d4d0e1df934181924cfe97988a0a67b15f435b533b8bba189a99cc5290a4a13ba99bc19f05024b06960884aa66b0ca412e53338bc2)) (q (ReplayFast.packedGroup 6 0x11b492885e52205048635d860481e30ccc97140c788da49442f290c680c743fc0788063018e01b449e8121203640940328143012a00ac02380410086408c7ef9015086a0bf481485e108d64bf4810902f109616a425e9031073e4c4447342fd80ca43cc2689031264640820a1c1dd20410486063806d127a43fc0a190ff01e2018c063806d127a04840f080950056011c02085e1036e08e417e8043078611ac97e927900ba08e487f90db1fda43b482c90e5012e12f40649375073111ae2f081e121d6437c42592fb20be441c88284d1097a36ca1e1c05d21d23fc482e90dd012e0f0c97d80c921f6209425e85a9247e0e7a17ed09f213a3f9c2348061012e10d40e9c46b01910486063806d127a018c07890ff024201740e980950056011c020804305fa11a41de857510ae23d48874931a58a125247ac5cb0da60efc95488ed0a061e2c3d385fd0b3a167c8784857a1d644042e583bf113e48fc0a08ff28aeb43847f6902b21b50ef686a90cf20563faa17ec05d21f243a47f8905d0702050421a809701e6224444a88230fe6207c4ad80af018a09a486841d3a1fe018c063806d127a06f40ee90dd08d2433404780e721be43849c7878b0a05050601c9302824301b449e8121012a011c020901e8243077484d40c78282031c8109279204d031e0a085f100c603c403f90ff05fa23d41c1846900c224c484b8b2b01ce3fa404b81d310ae20bc063882525e622841df83bd0aea04843fb8035027d24c647a90ff08d2018c0739396924b16a41ce48f58282294c87e42fd837a07a417e8469217a018495b90cc85fb07a452990dc828340cc03180f121fe295417e80e7028211a487c90c121a23fc49ca89248283050402e8b2b272a4e5c8628fe90b96025c1df88a125e6031a17eca5500c603c487f81bd05fa11a487c90c1240a43442e6938b0d7623b49c3860121d2167487d930721ed0bf60a0805d03da06f404780e705fa23d41de88a1255222d44769397218a3fa485d85cb21e61b4c85f84950c0210ac85148f589a24b2c9cb939321910bf687c90c121a23fc42e6819d812e42820a0d09f08d2426207bc23d033d018e87f814100c64074036893d01ee4d5c9c0406381e2050480d893121fe018c93c81412041018e9c09029265e01bc17e93850b9a011c9839031205a025481782d90f1a1b1c0de859d11ea018a0a0c93121fe0504036893d033a078404a804724f24c520cec14100da24f487f819d008e02540ee938321fd05064988141214a49e63d48502a14b42f487f893114aa050407880e7214a43f498a90ff08d20e0c98b90d902be017411e8fed20b2025c07980350017002c06443c3885610d487480470b660eb20a0ca55126203c487f814100ba4cfc9a6938326fa039c93c937b272a025c11e81c708d2032497988a10786134488693938f4214029bed34d21fe03c40a0805d01ce49e49bd8097028642829a6c5cd0bb243e299fd0c107ba431293ccff507ba3fc2850c23d251d24c687f89312142409a498c931008e01b449e809503c249e2850d0ff126203c486f8a5524f242842d981e900ba039c8698ff3012e4cb487b84692186441c2ec823d09a2032499f83c2a65b17743cf862aa14716641d65099a12e017c84f90a32132071c95b5315a1ba0f5c86d52978bba1e649a6523182ce179c44c802924070a5c08050f5a1c242f40e390cc9b3f12f46cf400ba5e6002a879c0390b964c0c82ad311078140ae01c93030b96480a80fcfe72146427c84e85cb08d2018401c920326053fde45a8894926348c4037893121d60f8c880460784f2479a302c8ed0ad7181c2b586049dcf23b42fe4a5580de4982529c06f126115ce2ae8158848710940504141a1460f7484f40f58ffa2142078d0ff00d603c4008802b008e010402180f5028204cc16a9393048615cc7ef9023202a407c21a8a5526fa407452985d9252e176c773902125f640bc2d4839b11221aec0d1826f04e240aa773d367021a213491f839894ab49ec8104a53a6fa407499689190bb2228445288b505ca125413881a28ae711a403093970ae649642f081b70472032c41292f3247e22841df856b0baa43cc7fb8853886a0e6a2b9c06108d23fa485f9391012e031c235c82525e648fc4508245873615ac1df424380d603d449884fd21ed050603580f5126203c40238140828711a487e4141a1fe43f41eb90f481ef40941eb902281eb03c4008806b21fe4c5409982d50ae603d4174902108d2437207ac0430082011c01590ff01ea40a48128fdf2046407498188910d764c640e3901e81eb11a4232846b21f23b9c7f890e920ba430404b83812606057c02f88910fe6208c07b80f5018a050c0a08243048a214a2b9d0ff01e2011c02085730056294c8148fdf204610d49818895116a1254369901e94a74e4c03580f1002204cc98a90ff008e01042b980430056294c52a8b2b20aa0ba486e8fed21b641648708061273141569ca8061272e3fa485f9055218a4e6604b9303020a1fcc448539780c24dfc45092f3018e032c04b823d1fd54e5687c90c1038e43422b9c06b0ae54e4e04780f0a7233fa421a90bea62b01ac93052b5a4664e1a876d0db086a3fb22b9d261033b43b487c83e321d103c603590ff24c203c404a81bd03c207a486690bd204243742ec805f047a11a495a40f180d6) (q (ReplayFast.packedGroup 6 0x9aca0054078b7e064a216c515085a12faa02c36f28071d9c132c5590fd90986132832f04c1237629a924f11b950060fc8220a7ff19bc22b53fd894e21ea9fdc1a505f54fe635693f4a7ef0d9c0d2937904bd4fd61b787eea7e717ac0da53f18a6e223a9f7c4b302014fb628e84f2a7d701cc0d953e9832e092a9acd359127a0bda9e4d3c912654f9e13b9166a7cb17dc3cb53e3868a05bc15553e18b76063a9c8c10327214f7e2a087ca842308441534923924647da9eec07703654f6e2dd818ca7b31da43f653d78d2a1f7a9eac5330abd4cfe2a8933ea7a707e41368220a7a3150446e522d8e3248b29e7c31b055110fe20d843ea79b1cac3e953cb8e7a0bfa9e4c8bf09814f1e0d792e2a78b1ff445c53c38cda19842cb539b8aaa4e6a9e0c35f0fc14e762ab939ca77f24e49a6434986921c643e453bd918e135249dc4a70e8a130449d87e0a76f02d49db53bb82f20b229dcc6950fc54ede0588028a76b0a4416653b38a4a11729d8c5b9075d1e4e39e85f10f25483690687c8835706ac17a53af86ea4eb68fe87ca8a5314a422e48818c9a106c3e5843b910210ea9d5c41b087548b61a4922d0f914ea62f381b4a74f1ab41b7825f00e6098a9d2d1ef0fc544660e09118a74706bc069825ca74320f4461539f911a249a9cec6930fc54e6e3a287e0a73306ec0f95397869e151431f87caa72b05e4165539390121b6a9c8c70505994e3e0cb82dca70b106c23c538380e600a29c0c67124814dfe460855ea6fb19cc05c8232921f243c3f145758bc615d29bdc69f0fc54dd60858148a45b48b4154536f866608ba9afc53d0e221f229abc511087d4d3638891f6a68f1d5c3f042df824a0b7a9a0c363267f1d1c3f05337868a14ec056811102994cbe06a8262a62b489c2ed8628826f4c3409b5311915620e2463c8c7128922064408936a61b20d4415530ba46a0aaa984c04d03154c0e0d2825ca5e716d40c652d380f24982968c5ad212d4b362da8a53808a063a1fec3fd14a54b2e07c891aa58b17640cf52c39082425a95bc03301114ad63c5856a84b701cc12d52998062210487b527980ae022293bc075259149363718628a48f0af408b4925897a249291ec5c107fe23da1dec0730779481614f8174a21b161c9a350e18b824382864c04d2191442e02480eea20f01dc1748898a20b4c0487442c7809a16fc1638190a207012c1d550fb87de0eba87cc5bd076143de2d09096a1e7170402883b0a1e322141bb50ef90ce09fa876c63b041943ae2c6857d0e6d407e2d085c70d92407c84b50e9805a015404450e583ae48f2870c051075d13763c3808889b3137426c852ea1bf03e415e8112a1bb0ffc47150998b8e1b1c2339098a1b7013c47148f7809623da80ac1db202943462e99308a19f1ea428250c983ca16d4863c2bd0321214e2d68852a147174401690a2a18b108c31e50c185220be285fc39d1136206404450bda5a6067a852c5d12147119c96143f98bbe1ea41fc862aa14317b40db509f8da60f74300509d8fe6206c057509b898e140a84cd30b077d067602f819ca12f00dc10a92a6a0bf16fc0c8505d807e0f640ba926725d5416e148836705f140ce13f92cd0ad540c62bd925ea05f011404a502d86a24862815c0b908b540a60368094a04f16d40c7501f909223bc300449788d2125a80ec05f047a173499b50158bc216d47fac899036e064444e818e9fd717040c84fe7865e08ca772c5c1031d36ce022818a88c317340e4819e88b7116c28f84608c0b1764033823f08ce49da2b7c6730dd50fce2cf935f0281096e12d85e724ad0ef612d925c83a74ad40a041b986d20be208dc4b50e020402063c7230b2d018e81980c70236078403680e70bc206dc11c8063080e10341ea90ff037211a403090eb1fe6025c21a803903a506e608d806307fa43f208dc0c700c60f5487f83f308d2018480e884b01ce046c8868ff50baa025c1df88a125e6032411c92d12216090486a411ba1fe0fcc234806100c60f542e583bf255223b4450890725e6227c80e80c700da077407383b31fce4054202901f1fd60ef408d85fd0f1613fa08dc5cb01ce11a42b6856f0b3e36cc772860521de06e4021811a9fd7039c7f55015a1fe11a403083d50b960efc45092f301ce434c7f9809720360324881823925a13fae36990151fd64b4404b82390191409601c84350489408e2b1886911ad091624a88b3116248fc9548244a03b43fc03183d507e6437c202910f00c211a42e583bf114222d480e849501ce43b280ec6d32199406e030934904824d0280ac6d30d8e435a7f8c5eb036d0fce03183f307f643f21f9c3f321ed3fbe10485969fd323bc2fe4fe785d24dbc0d94fdfa61a0efa6d9c2410d450fce063806d2499050e91985fc818f031c81940cb8bc64a62063d0cb00c60f5406390ff26fe2284979806108d2436411e80ca818f018c1ea90ff028642ec86083fd00de0fcc06390c501ce42fc36993911fd212547fb81409657169404b8039043202bc923839a828743fc03190fd00be0fec1fe80e71fe644048698143012e17340e390a092b7208c0624605a47e01841c1905b1fde03cc04b86050fed050e87b806f028523d621992a490af0dac19c4605828200d482d4575a4521e22235c59b0d9a4c321e1c5b90cf90e662cd86cd0bf90bf62f292508287) (ReplayFast.packedGroup 6 0x2fc2b95549893615baaa3c6f30f1a1ffa1d0c3a108b5551603b81b6aa87152429755418e620b320ddc1bb11f201cc2b9533d8af64cf2a9fc25b11f201dc0ac553d824a04eaa9dc33306523fbaa9cc33306520b2aa9bc0d7005154d614a87028fff1ffc492553385960b34a98c04d031d54be4d089a30b2d20be417888a95672acc55a8596aa5b193c5e7552b852a1c9494453718ece4dc2a94c29300514e4e9c98888aa4f1cb43d6552586a2480490d82950b2d548e19c84230a5d548638282d0a9d71de4a75551faa0200340239251082d546612f951904c5108e21184250419547602584189fdf486c7f78338aa370124813550f86ba543aa8cc0731131545e907837aaa2b3b9416855139062249aa88c17903dd543e1ad8c28aa1b0a5419c550b8afe15ec3c25509a9ba0b42a83c339243608142cb5505830a08c200fc01f0265540e0cb911caa031064207806f24a153fe03681b2a9fb0c8412554fb813e0832a7cd4ad28be4a7aa7bc183046153d61568338a9e7244c38f54f18d1253be2ae87e8a9db1ac42cb54eb8ee6165aa74c35b2421539e4468376a9cb1ab437454e386d20ce29efc64d27bd53860c081f4a9bf165ca6c81b105ed53761998234a9b71c3447254d98ec61db42cb41b9852206e2a6bc16d03e953560bc81f4a9a70d440c294d1840208baa67c6a70d56165a961c1cb258540961eb9024a50f1eec94345d380be174aa3bc5cd28ed10b6285842ca8630d0ca185433869650caa66c53309814a660e69298a69701849a5509987ba426282ec5ad20b90fce1ee83f2a03b071c80e509f8b96427a0e9c3e303a54ee61b293b8a9231534903548f8b3a5242a24c5ab291d50862419420a72b16cca245375868e4dd280fc351272921660e6901e90a700dc42940f780be03da3dec38710b112be1c384ae851f058c14746338f7a18ca465c7bd119523263de88c883ff05840ff54cb869650e29a3c363268d52ae1a994aaa9470d3ca5152c580ce4b12a1ec5bf28790d2629e8348924b00f449250dd809e437287dc04f21f54e2e0e3938a91cf019447354998b765262772c0511dc94b360f392cc927b01ec49e52e780a24b9aa64c36f0d6206a431754c78a6a12442b254398a8650e2a62c54326d650e2a61c54306ee483ca1c54c18a7252fe1a385632472509a9c8c34f0a8a20d48f88149272247daa5ec53d021a0d3c0a452e3834a4b8a9a3c555268d52ee3b1876d286d52e62a885629257153449554b78d5a4a7aa5ace8f0a5d0b5e8f787df05ae21e2a59c32f064a08baa58c273125d52be2b19285a50a1f82981c367260552b62ae83710fd9146620d853b0a3152ae39587d0a9530ccc1938179045d4e0e12f826301364e0a9b7c35126de0b2aa53c351060e05e49b79394a94b0d0c9af54a38a8a052aa50c67b0fa9527e1b786ad0fd552762648868a6571d94995549b86e2157494f87ed0d524caa2b9c3710ae5526602482290325525e22184510a5d0b8e2db945685c30b8c18d82e08d4318c4350446180b21182a4ac6352927179435954918b921e34301548f854a05d2963c4bd054a2c020cfd2c7033d5236224867c87f316b41fc52db817219f21fcc03f07f14b662ec80670d764b6c0cf4847803a4b621fcc39b108e4a9a0efc1df07f152262dc804b2911522e02c8910a91311541d8548788aa104aa42c42b2907167c1cd548187da51fa927d24f0f9551fe2249264a8f70124a3d547d8ef60bfa3ffc7ff26a951ee2dd8229031d51e62399342a6771e7c99d545f8bc61ada947c5bd28bd21062d6803f10824a9a2e9c2470ba611b49474ff79fee0e6aa3bc59b03921802a3ac5fd24660502a39c545069e1f2a850c07b214151c62a287caa8df4c8c279546d821a317224bc3dd092d43a601690e8a1470f7c8515353847e4d4c868546b889208caa34c42f10f5513e3b384eea1ef00fc2d690f725a110062dc80470802513aa33c58f0b02128424e8680a1ef211c1cd50efa1ee43bc4214007886a001a98ec6352639001e1eb8039092a40944598007103a02baa32c6cb08ce1252a31c7230e05518639187d2a8bf0ffc1d45255a4aa19fa951d2a3015d51762ed86b2a8b316e4a2c545b80ce244280dc09708e6406a9a1c061268543de0e690f6a8b3112499243c180b60f02a2bc63525a951561c4838b0829514e0c1822ca8a316e41ff944f88920eb2a26c5850d09512e2d786e508121892a24c4030f5218aa931c097015d43a602d86cf0b3607441f085cb09b91e1e367859b03a20f842e5878721d12cae21c8b2a92032404931839aa88f090413f54458bc206daa21c0930c42104aa20c09303dd50fe3f282d7049550f615f818ca877069c0d49250a87302b40a554378cbe19ac2cb5435871e0e2c2785433890614d4056814b26225082a18c53724221f2aa17c55b0ede04c4279542d86b60b6c1bb942b90ee221aa14c16902ce0972a13c53926e95096094812f0051508e2a887bb0a7221a2a10c535087d507e334865d0b2d5076393872f0b2d506e2a8933f250a158aa0cc7430e121e42a0bc54d0aa2361aa0ac5870af61cdaa09c4190822177c928533f86c64cfa8dad2390ac5468e91c85649f9f468c7e783db23694c963709324a8230f5c1f28faea81f0f941f18fd6a81b469c7e183e92359502e0d28260a813129c2605401867e)))) (q (q (ReplayFast.packedGroup 6 0x595ab4bc7171c695a5631f823090d70d1c435887110f2202c2869374ad270d1c085964f26e95a461938232ad1f0a6417b562586be589225ac4b50e054b861b196170eae0494970542d850e50b21e7c7b3079e1ed2b46c36d0b1616443599622ad171f0c14d8338ad1315542ab8e0ead0f0cf4b3c56178aaa585ab42d657244a0d22b41d5cf26e95a060b2816703d9599e19082852ccd569638287d0aa9b5694aa68c86acff0444b25567d82f602ec11855a5ab4a3204b3dc69318c1569634a95a4accb0494b32567986be0ddab3bc66f0f9d59d644191ef273559ce1c180f4ace30d6c1af8d46acdf151cb37566983da59a40f9566f8cea560639487ce8e2b0dacac040c78a8e1f543e986630cea031a385c70b0e2a15e2af2c5df0b2d5536ad18e50a8730da4af242a1a7a65534a1c421d8542087207ac06701ea4b12b36c62303e55816981833325c5095eb028836813f095c04f566b906620dc43c886f042159a60229406accf0bdc0ca824aacbb5974b2d566586c61d5c9709346a4ab16dc92a56638be201fc16e819503dd0bbe177825cacc30a5c19c431d809216d40c842518be21bc209bc10b026d0936128831d0499597e2da8230acbb20f449c9212acb715149ba5659a8560dcab2bc3470a7e04440a4522d8a8a04449165655906a594e4429586a4470d3c2a2883523e2528c91187caaca30d8c9ce4feb80a23faab27c83710de0a9ab26c1f710f1592e91a82a8ac9324dc40593748f9b15141a787cd2945591e119822f20bf012482f55bdac8a56f46a35645ac8a39543a58e48ac8b1d1c3ab8e46ac870d7c9ce54ed8d5e53b2b20c12d0ae5575641991ef2baa1f82b1fc3532bf21f5ab1ed2a12c3d58ee1a98015283a58e6166804d059558de02181eaac6b1e0c8c95633808e116ab18d61f008a0b22417c82f027958be32b8df4ac5b0f1420b562b8b6a16c4167562988d245522c6c58d0b0a1e129e3c12d278d589e2db867eac4b55ac3f1562382d2059c12f5621a27a433410d8ff8ac3f0b24b00818eac3b489c0c7561b8b7619fab0cc1a904c1585e3ab87e4ac2b0a44396872529bd4b3e3e292ceac2716bc31385850cfd584609681270051583eb05960d80ee0972a86c7c32a19582e131825d279b179c44c50ed86a64f3204fc09f21d94a362a387d50cc64a32aa5c11d2a95582638387f485bf1d2c16f5607867e0de2b02c82d027556361b4958c94db29b45378028ac07108c22e53d986d64f62b00c2c90b7e0b32affc1530df957f603c813283570da40d554e38522538aafdc2cb067205b40fb821eabf30b2c2dd9532abef07b40fa806d24ad57d62118338abe7151c33787d68443553411055e7abce1f2a16bc36510c20b5aaf8c1312b714f161af83788333066c0cc93c4abc70d94af155efa73a2f72af6c55b02b157ae3b482f8abd347f48fb558b8522562a09cc82d02711b762fa86dca77f04349df55e78a0e1f8aaf2c55b02620562af1d37b17b957861b083651a8d577e8f78f96abbb202c4a255db8c3e1bc2aecd54d04391f3641e87ccabaf1aa43f5465f8d4a197aaeac5571ad1574e2ae9208ab5f176cad755cfa41e0dda986d30d027d446629f95cea1ab1bcc3ff4f939f26435488c8fa89f273e4c0e481cf2175574629f83412b9f04340a455cd80d201b412e53d786660ad4117528d8f7e52b494f855d0bc64a327cbc36127ad07067d5911d038243627c9cf9303863e5aae5c10d281157262c4858f0d65571e00a8027022957162f386b4ab870d4439786770fa157060e881c5224147fe1a791fe896312c43b087252a6956fe7eb81cd1f2956f66a187451a713f161ec8fc4ab773e747d581c71fad558e1a79562ab730a4417a5521869e5482adbc1351da156d67d595b3a0ea04d48575565869e1514ab247cd92721f32ad8c60d0b2d56be2ee87f0ab5b0ccc11655ab89fe47629dfc34f23fe20f49df553f8d1254faad4c4b70a5d569e1b2939aab4b1a7c70c55a38d2e387a09bc34f026e47fa159c2b30671568649b880b2979567e148876905ed5616ac2959d80d604caacdc87705c156660368ff0ab2f098c12e85e72b2b01b444c41ab825a06aaa92c36f2a49564e3b494acab233eaca7f911cab1f0db490054d38cda534aac6c76f2b1704c417c55898a8210dc3e54ee78fea3b9aabdc2912abe22743e1957aab0f0d6c1bb5521a3fe47dc0819520837715741b881baab0b0a4c07c82c8ab070d0c3e455818ef61fc2abfc671295555f69b58144a7af1d1c9eb54a98ce252a2abdc291113a0d9c3e294de8cbf197c86254dd86a25374164557982f208c2abbc6b12501549635886af2a4955d63b492ed0fa555ce3968181059d55c63398230a9374a7c352949aaa7f1cf43f8528da4124a32346c36f0d62097c2f594ee837706eca9f94ee83fb07f4346824eaadf19bc3ea537b8aae4deaab6c1a505ed55aea738946aad3187c374556782d654a2a8cc20106de1ab4a4f95190bd618ba8b9c43922e555963e592252945558e8f888350a8a528c3e580a30c7e40b29d9c51b276555863e282050671557e1a881850e5a0b2a16bc2d70495557634486eaa6df18fc382936eaab7187c0bc81ecaab30a1443c5557a3e21f2aaaac293240155462a2834f2aa20522a9bc0d92a6d554e27284feaaa348948fb554fa802553642f8838aa97) (ReplayFast.packedGroup 6 0x17fabc7cf4f1e7a0f6c73d578d8b8243eabc4d78917fe32241358d90af1709fc43288670d7623c496285ff0b3a3bf2bc4c6c91f055e163e287c12f095e1e0708ea6af0b179435e57838d8e3c1c2f28f10af03078c795577f8bc61af2bbec7c50f8605941c485c10b2d5dee11c86bca9271f143e08eed1e3217349b293871e4a1afca4957799ef24d9479a57778b9617347784ff78b3e167479c4499886616947fb8498aeeb071c033819e80bf017c0e3823d033d3fce10b8ff2aee71244bb8c64d249d5dbe2cf83d925d55db62ed85e703dd5dae2e68602aed30f5c21985a5077e00041cd419f8b9a067a177c33305dd5d9ea5c92912b0d5d96086825722315cde1af85372e6d5d8e34a9286aec3127c33986ecaebf0d34327924eaa4b1f04a92575d821a47fcbadd2391255417e15f905eaeb30d4490095610d6d4b060359350909f4b048dd40f781ee498c40f884eaeaf3f548dd83df23895d56baa91baa5833f541ed91aa84fb019c11f90d1258209f2baad1ab07ae4712ba9c2d50d764c62ba7c02d2e9d5d4602c974f838a0222422c5d91089240621c8039120223aaba6c6d122c9475e8d591d7097a424aba5d36b23c555aeab593c0ae9315449bf93c0ae8f15449425745817208c2ba1c79d0f3e4622ba0d1a3028d5cfe2fd808707d55cf62a2855f246e47dab32c2872cc95cee13c9606ae735ccc2b2573786865cd6a5c9733a9ce23829d6c34304f2193c9d696068db31b6440488daae630ddcb97c01f11155cb61b787eaa18b198c862572b867a0dda43fc7bb03f221fc9dc57298a9a158a9e4c3490e324f22b84c3470291452e1b294aea28b452c1f383e12289567e181959eaab70c1caad449780c2125ab44c3412e111ca61aa8728a8931544b44537b86ca4deaa13c03b289112d61a3942685370a6c25a41a180ce06829c1d623270524ee2aa893a848b0f5c12245d780ce175a927c537249d4d6603c9358ae4f0d8c60f51478682451ab92c76f09dd4e962a893a50ac50f4627183d0ae470d7c1ae835b18613eee7dd83e31fa5458e16590db059144b68969163222d5c4e1a5814aae130d2cb89537782ce4ddab83d4cb1739451eae7814a9f4b451c7d283db229d542641a94bca3db48949e8517b906a528c051835104660ccc9c85177a722528c19991ec87a301e41e851538bda165a7d7d25909dd3eb67d683d91f5d452e8a583db22a53ea68bb83db22f5170e39685c2875754241d545c3830a170a7d1d7071f765c247e94fa19f523e841ec8fa2ae430d2c0a4571f86a61f5a9bfd37f12894a169428564ae3b1544a5c835f274b4e9446a571b8aa24f02b8cc55106be4a52b8bc5672e2b4a441bd40fb81f60452b86c1652e193e4e7c994f51e1a39940e48eeaadfb0d7c9434f9f9f3e3c0a039c0732df95bfe0b396feae270d3c5e05711a9f6538a8d0c3e72341530e1a594c29f3f399c0e88f209f333e647cf404b80960ebab87c34102955c1eb8391a907b646e2b86c169045d5c2eb838fbb2e130f647e3570787c20f9c8cb57058a6e14cc55053c586864f12b81c5bb0d095c06870845aadff0e2c2f6893d0962165ab7ed3eb1fe24302806c217042a4032b7dd26507521fe42de82ceadf33d047478e6f1ec643a47b056f78b6216d416556f582fe013c16756f3821a04eaa84c0512a114f5e1a893d6ab8314d42998a6aa98b0d2c13a94c4a95f1544a574f99ab825bcc0e38f98ade757047d956eb82ca5baab78c0b70051294e2dd8a52a89b15eca2656ef86660ca4b18550786a20b328c0c3512a0d45ce8b99180addb357ca658bbeadd7059c0f556e9906a532a8d9d1b323860f847e656e78b720ea2b72c04305a15a3e1b587732d1d2f1621c8bc4adc70d0c1bb54f5856e53d242bc7c10522215aa84c3510096013ca8456e18b8e1802b6fc33306520b427cfd1131f3e072489d56dd8a6e14d46b05529a43654a419c56dba3fa0dea896c241047a44b28b1c24722c548361a1920cadb352941a19210adaf3ff410d90d2adab071c962538f86c24e3ab69c5370a6a14cc6f35541859a1becb009540a15b42b47d3813520d5007e4608566802f005c00f56d18b2616243c256cfa996483cb03528d86e24a32150c0ad0ca20a82b35c1112cd6595ab66c2692d990bc61788158ad9b07e412556cb82de09dc82b56959dca4f6c39a845aa6174c2cb2b564f8222593cb2b5471869e20d48f894a328e2028cb4a56c98e2e59fa90fd3b9243e4f7ab63c5452c922332b62c5af245d5ace2df8732ad2f5accb4b8cf2ad671c4cb5956c3860a06949bc9302ad8316fc39c41938b76064a178c2f1067155ce1839572ad7f1b348ae56bd86e2564ca018132ad770bb418542f185e25aea14ec191003215fc14e47298cee1ca43e8528d8f82486c94656bb81fa1c0414e56b982de2c82b5bc7050f9d5ad60e4911cac2f0d8cb0b56b38e22337ab58c2872cfd5abe123911cad5b0cf415456ab852e4b8ab54d49903e95a9e1a187caa57317a495c5409821e5022b52c1f9068a1feab51c07f027958be2bd85bb2bed4b8e18292e2854721743fd82a3043d54b6a968df917f61944727552dac5e1934a96562fac5e2fdaa50c35529415a86a8b9374a857561ca1582e0a8c30d54a30569f86aa0ce2b4ec30505ed56c630c95b0ad37595c63656998b7619f2b3fc3472cfe)) (q (ReplayFast.packedGroup 6 0x478474c8ac58452586a464c7c50f821accbcd8f80883b3c5c795979f0136214498086bb11da0fb41f08e811146211426380592e9e5ea4bcf81bd0a5a149c290852b083a2b144648f63293252d2562c78b2efa0eccbcf8f2b03ca06f43e0830102f23b843c1859d0f1a17bc84f91e128b23d72464d2b51192427c2ce8e9729323dea464cf5529323a3220ed79f1e5606f4975856b0b3a1b4c7b38ee1256a3d6a1f6c09b0d7623b4bcf85cd1e5606f43e187bf083a0fb446485c11b9a248ebbe85c107120594784859d1ecd0fb61f688c99e1617343e08f3107ce4e1c9b297a90d7e3d947a094951ec5114e2cf83e726410fb646490e108a60fb478348c9a9023d02229d0e107aa0fb4bd48f44883b026c35d88ed10a24c04426979f0b9a3cac0f281bd02ca1c2420e838900a21704bbe84531e124ad41ff8ecf28a20c041838ac511921b3c2ff89232f46178c4e8cf490f1a3d2a491c6cf0b9a057c19b83310f7e1f0412f86e923d208fc31889d1191a322c61588e50e8e1c1c49148c98f8a0cdc2968527066214847bd8f452f464ae412f8f790dd24784364823f0f1a3222229c0590b3616744648f131e923dec1f4974f07de114c74b4f099e120fa430086d32f053c263e2852d0a4e14847848f3f1eb64ae42f28f5d1eb21e3436485fe883b3cac384809b0d7623b442893012f3e06f47fb841d21a20fa41f38f2ea1a3173430090d11e0a1b4c79750d180b24ada20ecf2b0e12026c35d88ed10a24c04426923f00b25e7c2e687c50f7e10741ea83f51e0e3cb4ba797a90066520c7458f45085616ec1148684883b3fdc0de8f3d07ce180c3c5850481370164bcf8f2b03ca06f404d83d507d20f9c1f0841d0e124d740bf8181060e05e493b8f051e5a4344965527780b249dc4649362a4ef3c249c590d124ed4d8e932838900b2118411c87c102ca514456290d123d2127c35c51e98f8a14b429385211efe3d1c37492b92f121e347c04ac58b9a057c3e2852d0a4e14847838f131e1e4ae4bd18f151e221ba4379878d0d825e443188ac523d14d769ae8f05256a3c229aed38b21a249dc95a8f2d25975e8c79b52b59d9e4b9a93bcf591e7e49dc7544ecf80a20cdc19597a09193166c2ce8f7b1eb652047a447098f861efc15f87a72d65107678590d12f29026e7958ecd2f3e026c78b841d11e64c04bd28059037a5e7c04d8f1711e64c0447692a921a24e2c2e6936705aa118411c8f371d4a1c249828ed500e25e147968845098e49ac044802f1d811c2679b87c50f825dfc79d441d9fee06f402c90d10b9a4d9c16a846104725ea430086030d7e1e2c384948f119200cc1c0846104e608ec0de805921a217349b3815f2ea2204c980923f2906107499048c98f861f0479d92211e6d1c263e086b91efd10763df87c10e221c2445c841d119224fc7cb8d9a9d9b1f0c3df82bf2d81026e04d8f169d0317043e187bf1b9b0afc39c409b80b25e7c2e68f2b03ca06f48688dcd1d023d64369809b057e0af47bf8ecd0b3a00bc48dc60126ba5d4204dc05921a24e2c75885c1071217349b382d50f8a14b429385210f82059448d8f8125723d1c755974f1d2a52647bc947711da4aa442281251dba01c404d4eab90224c0495488f3108a15ac263878b0f05246e02c90d127163ac4bbe87c30f7e1cf498285ef1dba01d404d8e952e9e4c04479948f0ad63dfc3c596b281370164a4c809b1ef2246ca3b80f911e63b3498093629d033734bcf938b2efa118411c81bd0b9a01649b38f2b0f861efc2f18eab1f0a5d3c7678e812f52523c77092cb29323a3495a8e96a5971f0c3df8f551ef64ad636992b52d653b862e087c50f7e0afc0bc8f7b1d2e11543424e81af3e06f479585cd00b24d9c9c58dcd2efa178c755846104723e1476793052e9e1f0447692a9108a1d2c3ab86b91d020c1c0bc8c0504d63662740cf2b03ca3a040a78ee11cf93a067408ee1a9321bc2767c0592e9e3ad47ae8e990da602240178ecf057a52648f0947711da4aa44228125029e3b827c2c5cd0f861efc3e0881126024aa447988450d721afc2b586010f161d2c2ce923d1f093aaebbe85e30bca4e2c3e187bf1d4e3d2c79f93050da63b5c755930111e6523c2b58f490f1648f615f96b29d5701c402c974f01123a2c017809b25963b0a6e6c1bd00b24344bcf938b2efa5e9c47993012e9e5eac2f28dcd1d4e037c7454dcdaefa06f4bcf85cd2716016486897a711da23cc980974f2f56178c2f292a926ce118411c8f2b03ca5e0419b832b0f82211435c86e11d560ffc91e8e9904661d2c3ab92e7060e3732755d38b2df2037c75557ab9d62037c74a57a7837a0164868977d00a25e7c79581e52f525e9c2f18f7928a23d92bd3d7a900b24344bbe97ab0bca5e9abd5d77d0bde52047bc57a98d9e51dabd3d77d08c208e43e085ef0d721afc37094771ef9206645288192ea15e960199750af471f1419b83310f82179493b825d0d795e8691e945104655e7e79581e51eed5e76107977d00b23c342f28f712f3a3a441148f6f0d8a4d4abced77d0bca3dc410780591e1a0cdc19580a304664d4ca4086cb1ea55e6e3e187c10efe1e0426382d5261f4c3c42255e58f8a1f0c1c595e4af331f1429685270a423cec796838b25715e5e016802f1cfd5e567a08f311eca1794bbe579389c21e22bc8c59b0d82) (q (ReplayFast.packedGroup 6 0x3c5c215820f00720e6c44888950d76207c9318eb7077a1ae478082392da901c609c870d00e215ec09c8f6d0fb6175407b806901362aac7fb85fd11de3cac91f87ff129b3e1c79e88c91da11ffe02690c68fb71c24795413981ee3dda038c0f70f8a1f0c0b2894d00e2165c09c8f770e12026c07b80690fb6102c531870d8d923c5a09cc09b02ca1f0c3e28597002a064442380f702721ffc530870d0fb52986034829f057a2984531840b1cf5298607b8aab00d22ab23ffc06901ee2aac14f809b0ffe0af45308aad8d923af478290d51e2529864ba8ac703920c0c44c8f008fff026c07b807f0fb73e7c4ba86c91e0504e6555809b002a064414f80690f8a1efc7998f730de61ffc76382bd0e1a39c409c8f6f0cfa3e7c24e895c8e1b102c04a4139813601fc3868f9f12e901c607b85bb00e204e4360870d8d8a3c3209cc0f71ede1b24787407181ee16fc55585bb0b32175403480711ede17f447692a926920394757407181ee25342df8aab0b3217541c18069013618c40388f331e7217f437988ef11da2394954815f14c225c44738eef08163b548838f9e80e318c407b894d0b7e2aac2cc85d50e7a11fc1d9838300d2026c293852b00e213e408e873d0f7e1f0438684fb0f5a372c6e48b331b6e370488387db0a7a157c7808f771f0e23640e484bd02711c363df8ac31cb238e47bb8f870e1a3b9a555cf770f1a3e1a038c5bf0b32253407b806901363ddc31885d507061efc3e085fd11da4aa448288e726922aac3fa86f31dbe3acc0388aad0e9a372c3508b6d081608e473b81b703923bf2556cdbd0782102c73b4aab8baa17f4477923f000a2aac564839d2eba2ac24a6c5d50e7a03dc1d9838300d2026c293852b1ec23cc4277859f129a16ec2df8f631ece1b0431886f30f1a17f447788ed11ca4aa40af8ac311ce3bd43d891071db125362cf806901361f1429687c30a4e14843df87c10a5605942cb894d1ec651ec33e94b51e1610ac01c86c907362b3c556923f0e8a3fa24a6c6c10c6225345678aad0e8a1d3477340f781ee10247b64db18f861efc39843c99e02071478b40f781ca03da123c2470d2e1a7c6e542479b621a546d640f781d6026c2da83c906620cdc131806901ee3a1474a8e7d048211cc62440f7813616d41e48331066e098c92680690f8a14b43e1832b0a4e1484295816501ee08cc8138015001a165ca2285c5048e3c449348f3716563de207bc02d013616d41e48331066e098c03487c50a5a149c29087bf0a561b948f491532c3649f421585c5041e091c7888efb24d2071407b4247a0363bac7508097048e51e280dd01b1d3e071411f8aeaa49b03b473d502f866e0cac817523d8c1e165a8f4c7c50f7e1b9433e43c98bb64932034c06907920f54870978e88af026c296852108b251ec22b502f81d208ca034d02f00d201ac293833102b13b3e04d8ecf1dc9454e3728628a05f0f5481750e982be59ca7aacf5d02ca17047468ef701363b9478681c52f39245e38f80099226245c3fa881f001202ba736ce8d1dd521463c5878d1e32214479c4c31a1c23cda573c6310d82196a1e4c3c907aa438479e43c987161f1419b852d0f86149c19885210f820cd40b283811eaa167c1f390e91d1a4ae42cb85c50bca2b9c029807900ea01bc1e48e6105fe099c72e8e631cf239d416c824702be309c6118c3103461a643a6935a95cf3d541f3816521d23a341ea83e3205e398c3e187c50716165c2f285270a4214b495c8e791cda39bc04d8331066a0f3473082ff05b239d473183370662097c73281c715cd40be04d902ea1d33d541f383d5206316fc2dd857b0b3e0e04198833505a640c4029807900f601bc7308e631cde39cc73b8e5d0b9a5e8c73a8631048e43a473c83ed05ea3cba874c15f0de60b642bc90d185ca068a84fc09b01293d5604d8f5d1eaa39c41ea806f205d3d760b285b52bc93d561f283d501360cdc1988f531ec23c841f68f75079a3b6c7aa93451dee0b64bd18f711e1a097c0e28ae7847e2b9a7aac3ed06620cd47a5d25b05fd3cbe3e187c10bd25e4a77fc4a1143d3bce91989249d831b3430088ef247e3b8476081351da93b8601988f49d1b1f143e1838b22a5196647e94db0cb108a63e287bf2c3619f4114842b1cb600e4a414e818c8a00144724dcd8da61b1c788409b8136075c7954ac58f861f042f5877e8137026c78048f7809a437a08cc3e71dea1c2477e83ed1dfe523c47788f3247e4c0408c43ed8f861f043d083ec823300cc4928eb9009a0af408c80f924f23b4a1ffc527071205942e085210f8a14b495c8eff07d23bd438483ef2f1a3bf475c948f005e23cc980813501123b4c0298ac480a317040288ef307fe23dca3f8e8321d23be2028c7091dfa16741f0805b2efa014484c909f1df623b447985e325524c0477f88e701123b4c01790df1d712b16271926091930f6449248518f861efc91e441d8f8a1efc35f86d30d9e39b4a468e7281375e0404d8e7a87db17a4270877e81373cac766979f01361aec47683ed07c206f420e8f172f52214498080592e9e17343e287bf1fee180435f88c9291e3a5c5628f7a91935e7c04d86bb11da06f41f683e10b9a180435f92eb0f160164795841d1e2e2444bd4885126025d3c4518845098e1f044648c8d0f06178c180977929323a52646c7c50f7e) (ReplayFast.packedGroup 6 0xfce0328457070601a404d87c50f861efc3e08165081600f41f985a50e3616d44ae843316522d0c4b1895f168a0e6c2cb88910b8a183c2ed85dd0c162d0459f86c30c823e0439f87f48e370fcc205803d00ca115c034809b0f7e1c6c2df874f0b9622947ad84bd16ae2ce43269388914b23d491988a48e9f3d4c7b98433097a2ce238dc3f30b4a102c01e806508ae0e0c034809b0f8a1f0c3df87c102ca1c6c4b48f5308662d0c4b1895f168a0e6c59f86410b2e224436185c50d763dc43fa92d50bc63bdc7ba874f263125a638d83f300ca115c04d895d08661b3459f495d80ca3d7a38dc3f30c7e140603286f087e701947af806508ae01a404d81650a021c6c2df81430f160fcc3e287c30f7e3d8c7b0867d0c1218744ae859687e7026c29685270a4214ac1f9894d9ec651eca5a471b8816140403283b300d2026c38d85f1081e2cb425e8f668e37102c280806508ae0ecc034809b155a1c2425e8b2d12d210442078ab10e351406205806508ae01a404d894d12e22ab438485a9097a2cb44b48ab11ede1c6c2804ab181361f143e187bf02ca51ec2dd8e910b2e182c33e4aad813610d40868b3892e3019422b894d0816026c2e58971086a074c59c86d3097a3c4a4b8c40b00ca115c4a689710f16172c081806901360cac3df83350e12249425e878d11222d5c59c938925521c4c35f86d3090a2c046468919059a091c775497180d20fccbb78ef30e1125363e187bf0b7e1cc43c587a31eee0fcc7be893b81362326a3d8e9a914b172c36693868e13026c7bd947b1d2d1406034809b0e1251ec739805b006642fa205c40b1da2491c0328f1c88173b44280840a8e3716d4034809b0f8a1f0c0b28f0f0e36165c2f085db1df21f6e3028f788e3725742068f628e1316d403487c50f7e396c74980330cfa1b7c8528e948a0310d421992471d0e026ca3d8f2288173b44032845701362ce49238ed10816019422b809b0f7e2d0c0348b290a021c445a084fb16765d7459e45019da2026c1638f268817026c03284570f7e2d0c29e87c1168a258c0348b2907661f143e1852706620cd42958165081e16d486485970bc2183c2ee82f7168213bc586871116760d8c49d430d813610cc21a8ecb28f639fa0a1c5bf1b6103de73981d11e1d01c634c869312e2536c5a940659e563db43848f8700e23e247b680f700d2026c3d08065048e050c77b81a31d8e1ffc15e93090af616ec817979b11ee39c20d1cf330b52091c77b80670bb2057c1c187bf0f8212f449288910d764aa43ed88451232178c2638f710f060b540d1869f0d363904b048e4282871e8412381431e01091e3e187c10bd60bac3c041438d7e06543848ff70b961e8403487c1061a253442284c70f060b545569319038e3af478288c9247e23bc38d840b0a0101967b687a101ee01a43e287c30f820c340a185cb15621dfc3c084c709ca0b54175806500ce091c42286b5114a08e486840659dde3ae4769892500ca4152558c5eb1e02178c2f58f6d0e1201a407b87a1061a050c3e0824705aa1e0c263894d1089091e7b68709155a019c0348247271a25364a6889e955b2534426424780ce3db43848ff70b9601a40d18aad048e23bc4a6d23f12992ab634b8f82848f1f0438d840b048e3e0a0a1c7c11e663b1c49284bd11221aec95487db0b8a17ac2f18ef71ee2019c4228919098e050c3c147db8f861f043bf8781098e0bac4228ef6861b1e8407b806901361ffc15e93090af616ec18682eb205e1f6c7388ef72f3623de0e28f0c8fb739ec78081c92f351c6e3ed860082870b540d1869f0d2e38f209ccb35165a1c6457e407181ee0ecc03886bf1e5604e40a18f61155a10520a1c1391e5601c435f85d501ee01a4384840b1e7a050c7388e770b3e1e342fe88ef11da48fc95488c911ce397c47b8e6082873cac92380711e563cf407b8f770066016c38485d500d2167c56188ef11e648fc980808900d207440a189251e25050e0e88ebc82733cac03886bf0baa03dc034809b15621c240a18f3310a23fdc2fe88ed2552239c76a81391b6e39a20a1c7090baa01a404d8ac702722b242cf814311ee1c6c73b8ac311da4aa46de4ac38d7e01a42fe860103a22b0a6dec5d51b6d1c6e2cf86bf0baa1e3425e85fd11da4aa46db8e5e82872b242cf86bf158e026c09c87090baa0e0c034871b0ffe36f473b8e5f0f1a050c4924dbd9b7a4c8238dc59f00d2026c2bd85bb220e114c73b8f7b1dfa4c84919947688a7167c379878d0bfa23bc91f891508a60e741cb871b1d0239ca564c0f7158e026c09c87090baa01a47b98e71159236f644892a91b6f0f0426384fc959301a449288f71d8d2b1e293873d0a560ecc27c84fc95871e347894ab19e5601c435f873d01ee0ecc034809b0a4e14ac7b084ef155a39bc5618ed909a22ac45974ac39e6201c435f80f71ec23cac5568e6f00d2026c558852707661cf429584ef0baa1f049c38b37165e23b43ab86bb26322c2c1748ef4956307447854aad808a3cc42cf85d500d24a2c7b3878d0bfa23bc476923f255223244738ec521be3b62530ceaf1e6a01842cf8fde8273011420592fe80e301c407b80690f8a1f047bb8f831e7a167c09c8f7d1e2e1b3c35c86b30472179cbba8f008fb739ec386c1c91e0104e62cf806901361f143df87c128f616ec33e961b1d36))))) (q (q (q (ReplayFast.packedGroup 6 0x1aec1148eef01be3c62114c23f08c1037e04d85270a5617b49a2807b21ca0bac92f925107ea13ca032cf5f036e171c02686c10b3601a404d89010452037c72d905f1cee0f2491f88ef26ca17f4032878b0f1a091c73c43c980d2026c4928e5f0ffe39bc1fa903081bf01a42cd89010d1218fc04d803303a24d9447788f3247e4c0406f806901360cdc1958233287a3a5c4928e7f048b0af498442299ebe0134034859b12023a1c03485f11f3e4d9447689051ebe06dc2e3804d0d8218c404d8337066209141ce86a10d4608a41fa8e6e873b08e411f90a11cc50916034936511e64c047af81b70d12026c01980de84531a2434f925b04be2baa06fc3370662037cba8808904c601548508e9e836f01342cd800300d23cb44808e8b036e4d94477923f1e3601a404d905f1e9224949238ec2836f000c02680690b363cb44808e8b03a203a4735404d800601347a7413991265d42026c06901361f143e1816507163d740268f331ede51ec2dd8e911d1a165c78680391dee17142f28f71047e03dc0768e7081ef071402c90bd2ea101361c587c50f86059402685e50b2e16ec7be40c9a4b65e8a026c165009a032474685bb24b60fdc07b40c980ca3bac0e480ed1cc901960e381d101da398a026c0c900ca3c5c3e287bf009a3de4b0d849f000d0136034936511de48fc09c804d006600e473980e91d25013609c859f00d2026c1ce804d031e062c2df8f7b124a3b2c15e8f22809b01340868eca827301a404d93e1000e00aca4240c9800601a404d83370662059479a8f371e0a16ec74697991dde097c428823f11f62bac02c83f71cd101961c580690f8a14b4293852102ca019478b977926ca16ec74692b929263e04766948f1efd019678b88ed0d760e2c3e2852d0a4e14840b280651ef216ec74692b91df63e049828edd079a3d92032c8ef247e167c034809b0d92019459983f507ee3d8c2dd856d045210ac019839a80cb0e2c034809b0f8a14b43e185270a421efc0b280650bd24ae49e185bf030a3dec7b183f50271019647686bb00ca0e2c04d83370f860cac29383310a56059485085ed268a01ec74693c3030e496c928823327060fd409584f280cb0cdc198825f00d2026c780823f08c22bac1fb8e7a800f1f143df97028007257479e83f300ca115c034809b0f8a1f0c3e08165000e03242da85db0b2e005481381a30d660cdc19586bf04663df42198f1700063adc1de83c901b639ea0d1c7c50f7e1b7c33e40c99e7a026c0648433086a068c7b7947b1d21068e79e80c9086a026c46480071e7a032421a85010b9610cc0d186bf07e601a478780f708d6071c2348f231df22984425928b23c21e347bd41a380ca115c2b68f6f0a02068a064cf7700ca115c064856d000e0fcc1d9806901360cdc19587c1034614040518233036e0114b0e41b781ee104c3668da283471f1419b83310f821acc35c85e704b90326003806901361afc0d180c928f63a440db85011cf903260d186bf000e3cf41f98069013617447b78f0d1d22000c75683bd1dee071406d8e70800716940308469092a091445988b1000623f491f92a910465da4064857104d2196a2e8c00703461afc1f980690a0206dc235c5cb00d2026c757830d1d42179c0e88e5d1d46212c94591071d6a3acc74e878d08d6239a280c3f301360ef428085d11dd6074406d8e628ba30fcc0e481c701b63992280ce85038e3a0a0dbc46912621c6a0d1c5011e7a1afc03481a31eee172c2cf94748347019422b85bb000e0fcc04d81b71e02068c0e488f683473c041f98f17038e39c43c583f300d2026c0e38f2125161ffc7b98aab1d8e068c7ba43bb80c211a4812430d9d5a3a840e38e9e836f1f0c1de945714d211a475b40079f06019479e845708ce0eec00387f50ada3dbc3638dd700ca115c79e83b30776119c00380690fea15b47b786c71b5a104c21a8e93061a15ec04d833706621d3c03681b701b6098a186cf3d086a019422b856d1d26026c79187ff20be0c347bd84bd1c0d15b63e287bf2d31001e03284571e7a0ecc1dd846700d2026c3e287c30f7e059435f856d28f616ec34280072786295c5348413086a3a1c3ff928b061a3a5c25e8a7c800f3cf4233809b28f6019422b87c50f7e16ec342820f000e0fcc03485d1086a3a140e881c71d0e396c74187ff251601142f5830d1d2e064474c829f2a8d174679e8467013651ec03284570f8a1efc2dd8685041e001c2cf8069108e0e6c91f85d0800f001c74848478b76026ca3d803d007239fc39fc7ff1d0d17462338069116612522b6c06508ae3cf437583bb88ce1744034809b0f8a0cdc3e183310f8205942da873f0b2e211c52b8a8d14d210cc21a88a50d7e187449d8a8512be06dc11c82630ada0eec2638745158a47822b6ca8508661f0c3df889f114248fc48386a30ada25a43988f7a92d310cc21a8e930f7e2a2403487112642036c739495f9e1e0cdc1988ef904be08fc4e248a58f8a1efc33e8a830d963c3a39fc5b508ce1f143df85e10e7e19f43fa874f866e0cc412f874e8feb10cc3618dd68e9f3be478786cb047e318a39fc5e10b6a01a43e283370f860cc40b286bf0c161cfc219843512763be4787825f047e312239fcdd71b3a29a430585968e370184234938c87e70fcc79e440b881625d491e8b688817187430589770b2d) (ReplayFast.packedGroup 6 0x403f804d08fe115c03487bf0f821b3406d84331dc248fc47780331e2604647cf82eb1e2a17243c685fc82332ca4a4784191e2a0fb478140339dc22254433843300661b340e88281168a2d0cb9b849881b73c6402680011e0a074400186cd02ca00140038e8d0b32026c8508239268a01a487282eb1e7621442e490331d82083c1224007800600147ae8001009a01a400386cd0b36036c7828eef00b20f2448882392f0a3cda06dc04d000601a400080051eba001c3668ee1247e23bca3b8eeb03a20464a4940079e663c3477b80330b4a10cc09c839a800700147ae8001009a01a40018f351ede00cc2cf80071df23c3c038c1c90b9a1b4c48d4007800605943e187c5000a0e2c0038f790bca165c2df8f7b00023cd40198f5d1ede01a404d83bd01b63abc02a8089260223cca478f6323c24db4791400780063cd40028f5d1ede167c1c0804d08fe01a404d87bf0f82059434486c70b8e001c77c8e8d0b7e3dec06d86eb270e2db45b588ef00e22d32003c0031e6a00147ae8f6f0b3e0004034805912223c3a001c141000a3d741c58001009a11fc22b806901361f0c0b2947b0b7615b400393c31d1a179400184351d223a547428e830b3e522a001c165000a16ec7468f5d0002000c0348f3302865e647828eef10a2016447d4141800a013423f845701360cdc198816502823cd40a185bb0d123a3478280db04be3bbc11f8aec828300147ae838b0002013423f845700d21f0c0b2803302823dbc2dd856d000e4f0c7468f0d0b8a179477b8f71033f08fc07b4141800200cc03f80051eba013423f81410832115c034809b0f82167c9528891247e1aec47780db168a067c2b681b70d7e5b820cfc59f01b600140008069033e3be42e680592ed64d9c16a87471e5e47820cfc0db000a01a40b28e8d0b7e3deca4791e107da3c8a0a0c04d08fe115c034809b1652036e06d80051eba00040b28f0d1e1e07242dd8e6c81b700147ae838b0002013423f84570f8605940e881c51ede3bdc2b680070bda4f0a002c00100fe013423f8457000601a404d8f2d01b63d0c20980051e8a51ec7458f07086a0744594400580063cb406d8f43009a11fc000807f0826115c034809b08662ca40e88f068003000c002800081b7000c002cf5d1e9d00060018001000a39aa032c46d1d4d0016001809b00d201347968f4300ca3d14783800501ce3a2a002c6cd0b3e240459580051e8e0ef4753406580063cb42cf804d08fe115c034809b28f615b40038e8b1e0e1afc1078039086a050444a923f103e23bc9318ea7000a0ef47a385c70bfa3c6c766884b13a100167789777033d0006026847f08ae026c0b28001000a01947398e6928f616ec2b681b71cb63a3473286bf0b8e067c731406581b6050c0328f63036f0e2c026847f08ae026c3e287c302ca51ec2dd856d1d1a165c35f85c50bca3a547888efb033f071c0e9414387161f143e181651e6a3cdc2dd85e50b2d036e026847f08ae000c03481650d8e036c79a85bb000e3a34bcc8f05041e3bbc42881c7047e40ca06dc5c7009a1b1c034859f00ca036c2fe88ef247e050404d852d0a4e1484295894c81b71e2c0a1838b0f8a14b4293852102ca3d8c7b385bb0f1a4ae47b4406580de011404d81b6800b00041c5804d08fe115c034809b0f8a0cdc3e1833102ca3dbc7998e7128f616ec7488e8d0b2e3c3421a8ef70bca3dc412f823f00ca311a000c06901b600140008f3301c23ab40738f0d16563a42000c06f008a026c00081b71e610006022809b0452000403785ed24a23c7c04d85270a564394a374001809a10cc36680450c7e0e2c23f845700d2026c3e287c302ca0c342f285970b7e000477a8efd00de0fec9a88d9f1d7100060378001038e06dc78540018b9a1794366859b0f8a1f0430088ef247e23d4000977b033d0c3677d8f110dd6071c59f422980de06de1fd8094800b036c31f838b009a11fc22b806901361f143e181651ce239d4734859b0d9a17941c084330b2e16fc73b80df036e0e6447788ed247e247447a8397000a000473786590aee08a47318e65038e067c11c9784845317949a2807b05aa494426384e10eba39e20dbce710b9a17247318e7900f64c8c7cf86f1167d037e3c68e791cde0fb473340db81b6399402680db1cd210cc1c08e710b8e166c36186890c7e0e2c23f845700d2026c19b83310f7e0cd4295839d12021bac62a8e5b167e37fc186825f00923e7c03a90e526464e0c76681011cf239dc15e84530e32332a06dc04d0d861a2431f847f08ae01a404d80df0b3606dc3758229086624046d183fb061a036c747430d967e1a2419b833104c6428462a8241061908a62cd86c30d120cdc198822901b6098c75290a100be3bba114c63f066e0cac1198e89086e08645e841b780d2013423f84570d861a2431f847f1e0a1bac2198da307f63c2a06fc04d0d8618fc79984330d12013423f845700d21bac6d1806587f63d82026c0031e9e01347ae8f76809b3cf47af804d00ca08a473d4065800603b4735404d80063d3c0328f5f009a166c0db80df1f050f260e483c881bf1f143e085e50d7a1acc11c86bf01be1c340348119079301640cf41b780ca3d7c7b683f501923c92032cf171ebe06dc0328229808a01bc1fb909e80cb3d7c0db85c7009a1b042cd806900ca39a40e8860111da)) (q (ReplayFast.packedGroup 6 0xfd61fa856287ff0e248d543f788fe0e241c5840f07fe18741fb841d95724efc54b440b8126189a1ffc3f708fe1f1c2c785890b02009c00e80150b260e240118ab307fe19f453683970c9a46ba1ffc58f0b1216042c98389152e52f441e893928e6233431f902b2a5d0fde23f838907ee0f2446b883523e20fcca51947301460fee31f845b297a29aa1fbc47f07120e2c20785f108220e3c2a583f5286a13bc08e873d07ee187403f834f027a5d9441889270f2a2a721fbc54b071e0e2c1fa84ef08fe0e2420784110b12160404997430c4d0fd62a7854d14fd0fce1a7883523e25624a5143c98a8a158a1dfc3bf14d2124454143bf8906122c539439994ea120c542423b94be08ec52f85450732235c52b839d8a9e158a1ccc47f069e0e2441a91f1294651cc05195890c7e116c5284397886a10ccab2430da44a51ca140c83523e247fc25e91f6848b1c14081955084770d3c2b3822991ae20d488c8a5883a7028cab241b7897a0e7a0cfc0412a39050e07680e7201643fc10a9156828318d431b8262827315ec2c286808233042c58240f780da4d4206fc5a10c01036e04b934a813745147d04069869a193c29b87ca80b310d487b4007839a44da001c00316c639342fc8dc28007000c5b085f51661000e2fb85fb1b810006003800300023d42028c76b09dd000604d80011dca43cc2258337065651aa003c0031ebe3b3c0004005869e4844a394003800e17c4002809b00023b942e083890f8a1f0c27b90e121e64af400192d51b9a552402880591699014600085c1000a4af400187c507121f0c96a8f650002170400284f700a2119c236978680b33d942338f4080a3001c00085c1000a13dc95e90f32efa000c2f587c507121f0c96a85270a5613bc6e6809b1dca43842f895491c223c2c3e08e2500a206c469587571ed10146631826f1ad5000e00090f30b82001495e90e1000e17c404d8ee5066e0cc40018dcd04be552402c80511e1501663e08b6d169a2bd434f8f6480a3000400385c1000a4af40e38ef48007000487985c1000a4af427b800700065df404d8feb1dca149c3e0852b0bc613bc7b18f0b1dea3da433986d3038e2d6c5b687450eae3c7c5b483031625001e0028001000e101c2028f60800b00042e0809b00a2036c3ff80df000a3d54000977d0b8a01a47a18ec30bb617840178f071e8e067c778400581be026c00085c101b61ffc7f582bf00a211fcbbe85c51dca083c1c480690f8a1f0c0b280051e923b0c2ce802f1e0e074436980711e123bc447892d510ce3d1c13f9447026a08e47538ed705d24faa002c1650002170474685f101be036c04d8feb000a0ffc000977d0bca373404d8feb01be05942e08e8d0be2001406d82bf00a2000c23f85c51dca083c1c8806900b20504044930111e6248c30083ef0b3a30c49a98f1281bf026c0008feb01b60afc0288ee5041e5df42e0806902ca39ac73b8f5d1d1a17947328e711cc6373473a80df038e0e7481940db9cce0144000977d01b617b478d40db80a2000c04d8f2328f63c6c000977d0b8a01a42f281191e063c940cf8eec80a339ec000977d00a21f141c487c30b824b542f080f71f3e3c9409c8dcd08fe0004034809b08ce036c8528b4d058e5e5ca4486ea8273000c04d8f6f1ee251ec8518e9081ef39ec3e2800107121f0c2e0805125aa5df42f0809b1fd60afc78b8f7703a23e0c06dc05b0006428c84c859d0e110146000977d0b82014406d8e65083a1b2c73885db1ce9036e02886bf0006000478b86d30d96036c7b88f650806438206dc0012efa1714034809b0f82176c7b78ef728f63a4401692f901ed0146000977d00d2014406d8f0d1dd6176c78884671232228445a84951e1610ac0a140db80d20004bbe805101b6000c2e2809b1dca1f0409c85db1ede3bdca3d811901ee08e435c867321e504e602d80012efa171403481391dee3bec23383bf114222d4a32842b1dea050e20192648273000c000977d0b82026c77280690f8a1f0c0b281c50c0a3de47b8947b0bba04e47c0802d0bae102c93286731665036e19b83311cca398c73885db04be39d4233823f1892182c631405180d2014406d8e651cc639d40e3860481b717c41d980012efa17bc001809b1fd601a43e0805b000a036c0a18089005a04e4a3d87db1e1d050e40897531d5504e674286051d29036e001809b1df23beca3d90a31d0501462f8800101363fac06d800502723bac77a80511dd904e604d80011fd617c4002800302823c5c03481392ea1050600085c1013600bc08c947b1d961ffc791413980025df42f1806910224c0435d92a911e64c6496288450ad608e43a58f851e51046600085c1013600b439f979681b70004bbe85e30d120e0c00185c501363fac14f8ee5041e170403487b71cca398c73c815f038e399c15f87ff1cee397c379878d291e1674bc588ef11da08ec48a88e525521c7438f8845123214f425d84cf08c6232c43e404d809a3b9203dc46908ce3ac2026c0b924c900ceaee937a800f4384000400580fe0cdc1988f9f03a23e4a001c0010c7e026c7728337065608cc04d80011dca02e48794001800a001c04d934500f617b47ae800100fe013423f8331066a000c92d92510832138c2708edb05f204d49238ec68007059400280071d1a16fc2cc809b214208e49a280031eba) (q (ReplayFast.packedGroup 6 0x10d47f2444f907a1462219c38d07124ffa20ec34123cd0fae01e8a64872f07340df912a861b00f455e41e783ce0e2c1c4975483cf03b40f3401f803e24da140d14907b645420f3c3890716213a0dbc559083906761c5838f2e4900f6140823b0716067401e83e5072e0f5c7e583e307ae0e2c0db81e7237906de1eb830d036e0e2c8aa430d871643f20dbc0e101ce0f8c1eb81bd071600fc2d681b703d241148048097042a4a8c84b41b7871645f201ec19d050200f40db803d04760c3407383eb07b63f421f5c03d071646da1cfc3e71f890c3601e823b004e007400a838900462a5c1c98a6d08b618fc21941b7837a08ec1c583890ace235c41a91f108ae47fca5191f728e600d405185a90c7e116c0db889b100605cc87f965b13d605e44ca8219229e3e941ec81e722b1067601e8389033a469a141d119152d06761c58389233e0a040de823b07120f7c1ee8fc3235a039c0f080e1200e449c8a690430bb211a40ce428184760f5400e8015012a00f411d82811fa20e2c14183d71f950a0e1c48fc2850300f411d838b07120a0c14088d70ace0f941ef919e850308ec1c4883523e20a04a519473014618fc22d808712c50a0e11d808712dd0a061c483f308ae469a01ec281007a2a5a13fc30d23fd026e1488351277502668f694ca807b08ec1ea827f094609fc01e828311ae47c4a39863f050203ac41a809901da08ec1c6838908be146c53e899d15320e7c25a89f123e251cc31f823b07aa0e2c1c4917b205a433c4e3809b04e628ba1cfc3d50b1216041c58389071e465cb8591a9076a1894ba184ef15210a0e23f8566807b09fc140847f0a8a00f414188d708a61592141d1f1013301a454c403d84fe03b4072828108fe08ec1ea85450b1216041c583890132026c312878b2e86159c46b883523e2115c8ff94a326ea47dc01e85a9073e225444b881f121202bc9aa80970de640e204cc28108fe159c46a88d7248a20d48f8845723fe528c8fb9473007a16a41cf889511fe207c47580af24c6026453e854f08f109fe07580ed08fe08ec24f827f0ace235c41a91f107d6528ca39821905050fae1c5915507b63eaa141c5450ace235c41a91f108ae4dd4a3989eb132a18fcabc902d12c6270c1378a2484ff127c35f80ed01ca03ac140847f04760d3c2a2856711ae236c41a91f1114e47fca51937523ee51cc08285a30c7e0a0c10c83eb14d6113c13f43eb8d7e009c00e80150712008c4cc89ed2af240b49bb8967138a021c13783eb1f1640747cd427f8a9e159c470888d11b6229c46a87b90836237443d86f5095e2194489871f2e7e09fa141c389229909fe14192af04fd11ae25794f2889f0e2c1c483b5233d0a0623f8281087712642b3439984e649ba140c2812d0a11fc3e3858f0b121604013801d002a164c01189f901d60e6453685491502106c21d863f0cae54bc118902d00022734904844f106652f2227d1ef26f61574560443b8a8a10eca39439981da0394075847f04761f1c2c785890b020e2c2c98389093e2acc5408399089e54bc33f864f119a3efc8cd9041126a0f8423988090da9113e54085930b0216242c7849f156611fc11d838b0712113c0bc9579139a1adca38863f0d2e467448686d507c23f021ccc5930b0216242c78ab307aa0e24314896f0bf246b2140d68508fe08ec1ea834f0b1e16242c0838b0b260e241c9828111ae159c4fc8a6f01d603b424f8ab3223220f449c9473119a18fca979579205a18a44b789cd04e2026a11dc3f7152e08ec1a7858f0b121604013801d002a164c0118399093a12845368ab32b424f7a1ccc3f7152e04341cc8027002a04548464433ab4251ca20ec38b071e513a1fbc3990ace0fdc20e823b0712235c41a91f1294651cc051863f093a116a1fbc3f70866235c22bc83523e2528c21c947288670e642b3441d8732159c1fb88d7050229aa1fbc41d07ee10cc1cc823b08ae2a5a20ec433093a08ea1fbc49507ee0e6411d8545083a11ac2b28499aa12235a24ac3990a8a152c20e856511ae20d4a5e838d0712152c1cc85450a3610742b288d723e251cc31f88352946028c22f823b0866115e535845709422a6220ec4330732107411d4433873210ca235c38b071e15342a7855114fe2a3427d944e87ef0e641c483f7234d119e1c583892885118e138921488af0d3c2a2977327be1934288843a886f1c44b9e43f787320fdc11d854507123cf421b92090a96159446b883523e2528ca3983890716467c07680e51f86410c8a68787235a10248d5443784761f1c24e854888670e248d343f7873208ec1fb841d95020d3c2a2858f0b121604013801d002a164c01184a1093a2acc4408a6c87ef2ae43e385810b260e2454b87310e2246921ccc23b086e15141a783f70732107427d8aa908662a5a20ec399083910ce2539119021a0fee41b88bf097d0e661fb854507f610ac24183f311ae0fd427d8399277e29f21fdc3f70a8a0fec46b845707ea13ec21943fb88fe0e2441a94a3014647c41fd9472886f0e5c23f8437152e151422b88d723e251cc1c488352946028c31f845b14d5115e2b184538a9e29f221bc39704760fdc23f834f0a8a163c2c485810716164c1c4828111ae10cc27d83f514de446441e893928e618fc22d902b2a5e193c559861d01ce104a219c545277e2ae42b1854f1509) (ReplayFast.packedGroup 6 0x8a4344840b0aa214e494385650626235c41a84af029110ce7e1858f1f950fe610b83f887ff073487f41e781ea11fc219803d01ea08a434481e715a90efe06a960a83cf14e49d2835f148d03d6ae483bf03ce008c07a803d07fd0efe01183bf01eb03d4ae480230ace235c41a85011102151c267c03d099e291a440c56711ae20d44238881299613dc8f14881933a04348f14847931e532c512458f87b23f5a07ad5c901ea163c2c48023108e0dc435b820101aa15cc12e94ad09ca0bccb6846d98db2159a3aec001045d0dfe1c58389234e46dc1ec91c6833b503ca0640f58b1e16243598501004603d4298875d033903d607a81e78a8e140207ac02303ce14e407580ed01ca163c2c486b706de211c3e0847f094651541bf80f5150629cc4d4854f092b468ca6540f58b02079c99284a301d6163c2c486b701ea29a4515899904f219440568ffe86ff007400a8355040208b480a825c81eb16242c081e701da515431385f1004614e423f868906fa235446b88db11c2491441a8809111a1b5436d863f020e125407a4107869608640a540f58046153c0de853904720dfc1c4898f132a25241a091e30836561c0a5803508ea26240538439034a267408380f5224912561aa849485430d2c150449583ce163c2c480eb092921f60869092881700f456a41e7804616242c0838b07125724423840b0046079c5318a5709164712205c4110816103a433c651286521962489286908f08a42c78589108e214635b929e908f009c00e80d52d7a15ca422c8e1111a20c61a0958690470d0c9494811867a561a401c5390e7d1ffe41a84b48a230d1cbb24453807a275a1f5c3e11f7108ee3ce94ac845308a411d838b071213d43ff81e707d61a8c22983410a211ffe11484f50716009c00e838909fa187425084130aba0dc4b5e80e102b11fd688c810d26190fae1c5838903ce114c1f545118a72296c52b8a5914a21534241856111ae20d40a596570a2255fc4f3459387aa164a3edc5630f6f0d0cb99468186de1a023c7d6e911ad1e362418564845308ec280853104521d7621b854f0b53158c46b8835099f12bc8f143f5a4724462114c23b0a021a8c11484a10a6208ec1a084cf106a221446b95870ac60fd42a7929d1419133e11d83410a62478c0a584f7014602b411d83410712133c2b391c50b52238427f91c9111a4a743389587131108a6298859314ae153c1a082290ac510de01e8a88847710dc11d8a42886f10dc2508eff03ce13d427e4007800e45fa3a7c4b5136910de11d8a430a020674a56879d06e2500c2ae838b071210dc0ac80e1082613f221bc23b1486009c00e96bc847708ec515874f145e1e2c280819d0a9e10dc52386a3253e52b4512868908361d7405f880f08f11d76aa985728e9f14dc29a8a470d46289239fc5610e3b48e425a423b88ae28ac24386a30476291a38dc1252ec91c3614396928e13042c09d445788ae2892280c7c12ba50c361aa86710fa106461aa93808047140451d8341002a009c011801d03220c343518a6d0a86052441a888506ee06441ae835f139a52dc56046dd82de09d486646a3893e10ce2a384328d43595c9d084c08bdf021c09f45938a0a079a27ac371280510fe2f78fa91f650e3639e90c08507121421f419183222ae455a8a3b007a2af41a08501071a0e241418885111220d44048149028a14c42a180a314de117c22c863f0cf611fc4d1946704f21b7452f42838b1e16242c085932962561c1bb837b139a284c1ac827b04f225bca9780d5034a4afa0c8ca3b0682571c0c88ac106be0ddc141888513f220d4b2b8a968323571c27a8027002a04540c844f58a02009c00e83712b265af4a018a1320a6049455442838322164c2c085890b1e2acc51d850120ca09ec139827912de27344d1817906a20804167822f24161cac96d41918b2616042c4858f156628ec1a08191060e0c0c4b78a1304f60d6c1b98885106a0a0a0c8c9f903220c145098a3b06b60d04b41853f152d06462c985810b12163c5598a3b002a25bc0c8827b12de14042c4838b003a415c83486a120da17e40e181cf14be41847c7884b1132441c839905109a22aa427d84f48d4314043d4906a8d031ab413146598ce2534231bc027002a044a2e6c35f0b9918160c782ce8c031cac1a982cc8bfb0a441b595ea8bdf3eb41f083e722e1119e25084668ba31c4490645cd867a59d4b3c45c7a41e05222d4d1a70872403a2cdc3432b0d15de1a092ae8ae31874378456d860e05e4167456b952e2964535899d091a532c2afd2390acd144652880ad132514060868a96899f120c26744f7821a29aa267c10d14f912be01e810d1541125690c86b687ff2b342458a8887ef0d7ca57438f86d6567a0dbc10d2e81067651d83f7147e00f45238547144a124451781e7143e146c1c58389071e06745218a2b083606dc2a78a3327aa13bc46a88d90e7a201c1ff849527ca1e3c4ac85f10126105224ac53109723dac43d419d833a28cc0dbc53114760fdc51f803d148e151c51284910a9a157c46a8a2f094e3dac43d841b1455067651d83f7147e00f45238547144a1244298851b07160e3c0db84ef033a293c39e8a0b0aa20d8c9424457890628aa229c61d0942103a1fbca3b03ce0fdc5238547144a28bc0f38a1f07160e2425084112b8e0434844908301ce)))) (q (q (ReplayFast.packedGroup 6 0x498a038c03f0ff2015c2258f5f07d2039c73d405780023ba42d0803f1eda0fb47c48f2b0a5a148402b80711dc6068c01d8ed121f616e43fc845d01ce39ec08b80312409068e41f88490d7623bc982948f1e023e1c0b385bd1d1900ee0008ee900761f0c3df8175284e0a7c7c387a725c901c67b6803f07da3e2479580011dd20f44271857b26d243ec7c38ed1291e499ca1340578d4639ec02b8ee32b6e00fc7b683ed1f12436c87d8f870af61fe4a4782d3089623cc75b91051d35015e1e68f6c807f3db41f68f891e563cf42d484f71cf601c402b8f77007e0f34771403f83460004774803f24f1068e2e480011dd216b401f87bf10264c0442488f302ea523c301829f1f0e1e2c343405780023ba42ef92f10f523b8ca258f1700ae3df410b884080e313dc73d85a900023ba479e85ad007e3db478b80711eee4bc47718057011221044098217247e3df41cd842b1eda3cac3d485df0f8a1efc2d7862503be068c34286bf1e023e0c107935280e313dc73d8f5f1e2e16a40008ee91e7a16b401f8f6d07da3e242e480710da64e1c78088f3127a4c04271808900ae3b8a27bc5a91e7a15ac7bb86a31ebe3c5c02cc0011dd2016427b46a380023ba498d80e91f063a6c42c8f168b533cf40008ee90b523ddc1f383e31cf63d7c98d8f8301d23a6c9b985ed1e023c5c364823f081516a67b68593a19e3caa2b5c5df1e7a3db479580011dd20cac19a806f03d24d4497e8ed105a24b1c7c343ed9e560fb47b64501a4b63c0227bc0e71d3503de78b81bd00023ba40e581bf1cf603dc780445f9e7a3df40008ee9066e14b419585211d3608d422f821b1789133e086814688af1f9c3bf443786660ca4164440b839a0854877438b802a02ccb784229802a16eca2b41578e8a4f0207ac35f0aa2019629b882280bf14e401ed4b9004f4a4447540238a6e1f6a00ed7330ac5005600e8015086d0076011805f0d46570400a82290eba28ac53e84530ac5005602f80230a9e005423f84a1093e57042b08027007a00742298a58803b017c00a84a1093e008c2a795c108fe1584013803d0b260074abf84530ad50076013801500be1284072849f0046153cae0847f0ac2235c01e883511aa47bc114801d0a024dec3a7836d08a6494c2b5403d8046570423f854f1dfe289407a8592804f008c02f854f002a127cae0847f004e158200ac0230a9e0054b828563004f235c41a84ce802b008c02f82290d46005452784570ace235446b91ef106a4dec4de88fd108d005602f86a3007a008c00a8157004e120c27b4027a09200741c591b708e6473a00ac05f00461a8c2a795c10ac600542298a6a802b008c01e801d0716009c00a8483022a422c843815708e6406201ec40b00be019401e86a30a62008c114801d0b52235446b91ef106a478c22984f711ea532c1b680d504c608044ce45a9873a008a229c34107e9102e02f8065007a1a8c0138015022a008c5178457021a423201ec40b007a291a205c0230a9e14c42d4406580be008c114853924121efc03280d508a6102c480c3650d3e4e92032c01d00c9017e02f801d253d017e011805f145e293c51f85330aa2158c46a88d723de20d49dc89bd11fa263c086972091fb007447dc20111ef0db499748f1867e0dda02fc0230a72017c5678a99068223da02fc0230a72017c2a8835f0ac6235446b91ef106a4e74478405f8a72017c8f188350eba4ac247bc3f5297123d6553937b138d23c6ae88a7c91d70d04b3c48e78aa24ee2464c3652ec522d681d96af22d5229625088a491674dfc99f48b1815a06da1c4d0f5071207340df912090ff0d9443f48a7aab20ce2452c61d0ddd226e8da814a900b0d2c88c475d8aa222c22d2c21b042a456a2cfc5a51201163e40287ca8b130cdc3ae407b87ba0fa47db406580ca01ec7ac84731d51019600e838b1e8e019479f45818a7a129c08793c888cf0004116401d803a008a1ffc1cd23150e2688981c32275079e253810d085a21ea07ac73f145e27940db957f015a263a00ec0f5003a1a2429c96fd03ce14e407a801d0aa21a24943856506ca229c45289bd06ff0354a1c40f583ce007434484570a725c7200ec0f504520074527405f821a2a9a00ec0f50452079c53c801d09062a3200ec89b01ea08a40f38a790a6a163c35f86890b12160400e80150712469c7af856511aa49148ae8a8d083611e445991c706fe167c533805f2252119c4be8ff507fd22ce07a822903ce29e444d85350aca163c46b88350712469c36f91c908725c3a44dc0f5045222c22c7c0f50452226c2c788b18a9e2a322c7c0f50452079c44d8a4f0b1e1b8429c88b111ae238441a888d11660d4445a835d06b6277450d82010eba227245ad2ad149d22ce53c94cb135d22c623f8564914f0d7c1b18a0a914b1eec34488d511ae47bc92287e30fba0d7c5128a331456106c450d49d08e9226e2a887bb03ce14e423f86892dfa4a1c2b28a2506c6235446b8a0b23de49143ee8a2b083611e423a8869017e1324a1c8a32912f436444ad10f038e432a449c5510fb918de1b192868b1f079c07a86e10a7218dc23f82290712163c50389eb13e2154408681b7210a10e484a48918abe12d22c7c0f50a7211fc114858e9103042c849458f895e14065468a070a9e1cfa24ac551092912be2a8873e83cf03d435181e701ea) (q (ReplayFast.packedGroup 6 0x26044dd8279139d26764ce898d04e6269a4cec26b04da28f24ccd14121520b6488949958026009408a49938ffe24fa4c7c6890dd926262c185950f7e1ccc4b38f8692fb160c2ca873692ef1f8c361856492cf259c5688a010e2e2a7a4b3c96713de1c444ff497581aa09724b8c10b2d9525be86181c72201225e0b38165112d25a6871913d042a400a4b3c7130e322a6a4b1c5452c9251ca4afc67b06aa5c324aed4712ca525661ad835d136d25363ab91f8929351c449f493d86b624a249dc28724591dbe0b3816b06d204c43b782fe9263042c4f7492f84f6479a494c3472d05249e500864f13f9228e451837a8c7b197449387ef0a36149492083290c79249e192832f2482147c31e49258a4249d2420c7771081248e2429384923b1ab43f8491b834a49c248cc2630896097248ac2632c46165a489c291113a1f0c000858905c60b2a488c76f2d85241e12b91fe920b0764aca48ff86ba23f613596ce91eb082486248f3872614ec26248ef84d624ba279c4b3025213ca476c7770ee20682474c8e91a8214e441a88d71a820e7469548e99a12574469948df84320dea451d2910ac5227e1af939b107720ec47548598a7252e2424c343275d210e1008842908f0804929884384ba4864114822c8b8f0d042e388ea908315643f4482386be207e19e88198a8a5a0a40bc3412b9e4462350c53f02221a823fcd27b119e103a3f3c2e929fd089e1128227067117762ee870103411f6e2ec881907811dfe3e9851b0fda486c27b475d843202ba3a7c58506060a442c3857b07d91d067728a5308b51cc61aa94610e52490433281a08d9301d493046bb8c6a17940d046a388b64b9c87f46038a66158a2ffc78510ae1dfa00ac0152301177e00a95668b970054a9445c9802a5842063c015018d16b600a96148b530054a764597802a54da2c9c0152a49163e00a8fee8af30054a9d456b802a526a295c0152af5148600a94ea8a0300549c144f7802a4caa22fc0152975112e00a945685c700541714401802a4f0a1f6c01529bd0f4600a94ce879b0054a6c43c3802a50921dfc015283d0cc600a943685cb0054a0e4247802a4eda11fc0152461078600a892883bf005496e41a3802a4b520d0c0150b2d00a600a802882eb0c0c93841738a6e15442c741718a7a4f2207ccff105f206ca07bd1ef26f503a6a7491f681bf24dc40584b48193251c038c88d2b0d01ae0358071171619345ca40718cae193c665406b999a2e643288cf880b30054b7595b080af17840f09594807f5a94442403b8a8a451a018cf6d0062164c7bb40319eda00fc7a785cb00023ba42d085f11e560cdc3e1832b0f7e1f0402b803b0f42091c78080311cf601641ec83dd1e7a3d7c98384011f0e3c5c7be822f0d9e085c035922105aa4c6442686bb109223b40b885ff0e261c5c5f5406b80023ba478b8f7d042e0cdc195822f1e020cc47c1825f0dd208fc5bf40599e5600ec3d082471e02015c0008ee90b4200fc7a7979b0bc63e0ca2d8f1680633cac01d87a1048e3c0402b803f1e9e172c0008ee900620f84bcd857b0bc63e0c02c909b078101660008ee90f8a1efc44f88a3109223cc46f80df041e1afc360867f1ef900ee01f8f4f007639ec1f080011dd200c47c480570b9616842f8838302ba1efc3e0806b1e020164975878b1556032416a807126324c3c7be884d05ca1d143a088490af2373c32388de819300fc7a783e100023ba401885cb0b421f0406480f70e9603a41e092ab254d03de98787451a2903a610785f115561e2c1f080011dd200c42e585a1070605743df874b0e860f0444f88a31092239447981750c8e037c14f8f7d0d7e4952064c7bf0f82373c3a38d1280e31f0c3df85b70e6101ae01f8f4f1e2e00541f085cb00023ba42d085f10f86016497580df15561b243678f8305c63df202cc3e100023ba402d8031102d00ee7c480571e560cdc198807100d600ec0ee82e9077e53fa01dc03f1e9e3c040338f2b00ae000477485a10f8a0cdc1958f17019224447c1803b1e7a01647af80e91d3608b422f90f725a21b84215883f02724b6201dc06b00023ba42d085f1260e3e1c555948f034223bc07c884900763b42064cf0100ae00fc7a785cb0be2000477483d907ba3cf47af9307080203a45558f7d1d36038c10d86cf1d6e08f4bc540719f1200fc7a780011dd20cdc195852706620cd42958ee309f213440388f0105fe23a416c83d907ba3cf47af84011e2e08bc7be8217174901c601f8f4f1e5607740368b2f012a0f640238f3c80af000477481cd1e2d00fe0008ee9007e015c7bb81c30a01015e01f80f71da206f41f68f891e560004774832b06621f0419a85df25f63e1c16882a500ae3cf425e8ce51eda4bc43d48ce30e8e3d2c64e4057a72a3db201fcf2b1eda00fc02b8f770bbe4bc498b93951dc63b440f481351cf5015e01f8f6d07da3e2479580011dd217c42d085c900ae01c4768803b109223bc0648f5f07d239ec9838aab0bfe1b4c78b40c99e563db401f80011dd216840388ed100762124477884311fe0fb47c480c91f06068c22581731d35068e2e480011dd216842f887c50f7e4a3c55585ff2f221afc1e18f7c82e7000477485a1085611247be821b15cd01c60008ee9007e3db487d857b0b721fe47be842b00e23a6c01b821b02e60b4c4218eb7103e) (ReplayFast.packedGroup 6 0x259e51e89bb0d2a292a4acc5371091253e1a085430291249e3b789e2920f042c483425f86de097a3b7c3410ede259c49389f7140214e40ad893712725cdc460888d140a5ca4ac389f3129e277a493c76f124e260c55d492792ce0d0429c892712b25b2418d968292b314e41a08a9f24261e4c49b835f06b623045518a0f2e52253c547476f8682262429c876f153e2804b2b883511ae24ac55789592d051dbe4c889ef05ee478cbae883513e622142cd876f13bd2646b42853905ee478c494883506b6235c507892b0ede2a3a4c4cabb13ee260eb428a9292fb0da4af8495986be0d6c569894f142d249e56889ff2d0a2a6a48dc2792db6233239cc16b02ca4d3a32ac2d10f4e0b22191c3011235066e10d90e682b714dcac140e982b6066c19180e9148225f41808a1515360b5e1ad881681d3056c382819b060e0c1407489e314125ac451640e982b6066c182879b295a059c0b287a503de03844d4881701d20b5c4cd40e982b6066c07485830b2a0c04182873281d3066c0ad8705064619541a08739060e2b440748a148f2757a41bb473982b6160c2ca87388cab29044c68a45060e0c141a5854513c628249ba810b050e592a1abc74b0f210c8e3c5815b0e0a066c0b3816b02ca261c1ab898d146e26ec191830106d2278c25a810b106e20b4403813b027e047403f82ff0f2607ba1abc9870f16056c0cd85910b16059c009802502ca0d5c17d83710aba0aec3f6830b02261fbc176894f02b203840f786b70c424da47ea90b5026a424a1abc19b02b60d5c4c38013004a270c18081130caa26844e589f704d6042c83a4655930614e44ac85632972153c54543578f160b5418582bb05f620c4442888b106a2304ae88a9310b22a8a0adc15b1322261c4d089cb04d60dec44288352ba22a4a0adc35702b60d4c0b58165132a0b420adc92703360c2c4c8898302b6059c0b5816506d2261c4ac89890a721954098943905fe038439e81ef0be226f41ae89ae9313260c4ac894f0a721956b94865492b3235c4708835111a0ddc1ae84b51365253e1b4816702d604c4a3e465593e6267c4e4826b2d410d5e493819b0caa0c2c1ab83691312486a32ac9871322066c180895906820ddc44588c10a7219542b1854f132d19561bb888b118214e48a38885106a195400285630a9e2a1a32ac53902ca041c10d90d882b72644493819b02ce056c0b581651356253c19f8987156e274c29c826b03f20d741b98883110a20d48f891e3029612d40818109020a02944ff830105a228541a98ad10f7250c4ac188790caa191c10d86f7133926b62a39676934f41d48b682a521b1097e356825e9323249c0cd898d1482059c0b58165130e28dc4dd832306020da44f184b5021620dc4168807027e04ec03f811d03de0bfc2f8894b8e7a1e52191c53914822824185941b14960bec1a98a45064623044c843238f7214e41b081f90696252c0b3815b02ca24dc1919473051a0a2c32a86471322235c41a81492e26041c01a80a5043626760cc90ba9323158c2a78a26924f066c1838305124e26344f18a09146e0d1414384b51016261c4dd81f906c20c8c3dd89911495261e0b3816906da25d24c1c33d067e260a493c19b060e0c144938987130626841ad85391251249e49382d783362644183830502ce059416b861f03de03b407086f10cde26744d389a982ce05a41ac825d2e45269e19f83772986221441a8998933b004c00d8025004259c4a618a6c85af0cfc16b968d13ee284455f967113965cac14387bb03f24aca4c8c167003600940b296bd295a15cc3cf80e103dd0b5e19f968d2e4626741bb8883110a20d425a89df140a27f416b89b2924f00940cd8013060e044c2c8858302ca0d5c17d89910cfe5a344ce916d20ea43648b482a5124d26460cd830706ae0bec4d3816702d205ac0b2861f03de024c076803106720d641b68990934f27dc55d8823157d264619f8377110a20d44c884b5140126462c8858b286218fc35e8990933312d44f442d78f7607e434a82d69323187c37549318f224e7c1bd45d38a6e483217dc7c106e2486a17bc10d1261066eb75819b05ee024c50e42f79352066c17b96eb2d0206f42c5858302ce05a404980e701da038431282fb04d6269c4df42fb82ce059488991371ff2588481a80970dbe174c89f42f7add6024c4c8419b93525bacb4085f102ce05a4070819b131a26ac17b873d068226bc1ac835d04ba260217bc9a100be52b44d6419badd60384073807f2d02059c0b4816b05f604740cd833f02a209744cc82f7027a20b4443837b04d6561c4db4999823a162c2c183d50c4a17c40b381650e7a266413589b521a63ff481b821b225a1b7c8b049b589ca140a4ccc9d30f2a544c09e419b85f65bac0de8a4107aa03840b3816902ca054451b825d0a7226ec4cc819b0262140c0a18487144d066e070858b02ce16540b287851412139489c8143223e40f4243819b25e926660b3816b05ee2824a0d94ad14950beeb7580e102ce26d417d8999148228242b98a37149614e4a0d499982ce0bec0b485731386266413589a71379270e50c805f142126f64e5805f13b526d6b7580e102ce05ac4da836905e926be4d78376936b162c2ca85730f0126be9cf879493535a0430f96eb02ce05a40709143133a269e1b6825c934709e48b4499d933a))) (q (ReplayFast.packedGroup 6 0xf848cf45a59c6e395cb428cf48b2f08040d095692c8d165619e810b2b9e05121a4c34f249d05c61a48171126e143c46086028b2340342d2458bad2e33c471987191ca5160e4e492fe8ad7081c05045418522541a295c88b1182220c8f7835f0aa214dc4bb89588a43035413044f7921624348f791f12bcd133e326854081af07644e340138026035a22fc013108d10d6009895e8803004c49243ed80261aea1e8c01311d90f3600987308787004c3a7438b80260e2a1dfc0130b91031e00980c6875b004c2674331802616a217dc0130b2d0bde009856a85cb004c29542a580261482123c01309ed08ae009845e844f004c20041e180260fb20d0c01307a105ae00983cc82d3004c1e1416780260efa0b2c0130661055600982e482a3004c123411380260782074c013034100a6009802880cb089c0c740258c7e5572010c1cb1f39006e0e28f948027261c00d8013004209d411540218036004c4dd82690455006e00988972286006c3d491648037004c0b381650382225c0de858b0b0618ac206916480270bdc4a9806501d216442c581690b2a05ac4c3801310320d544b182fb06d205440aa86b50f0222d2009c2f712a601940748013004a006c4d083510226008483a401b92a60bdc78b806501d205943b7899520ea006c010c16521b2160c2ca8733054a249a00dc06501d2004c0b4801b02ca00848f583512416172c39c863f01460d6438287cd131a291217bc953228601940b480e905ee482c0b2822d06aa249c0098025022608c44a9858302ce25540f780ed012603844b28673075a40048ae8957086a45324b2c16500ca059c009802502d203a417b920b022608b41aa892712aa07bc07082310b22160c33e842b12af254c03280e9041e05948b3900121b240ec2d089e492ab254c0b287a5134d0a96152916c85ef254c0328167002600940b280e703d60c1c08982f720e9254e03280e9041e08aa4a8c76729dd240e1b291f484bf1884a20406592ae25544bc896d120625ec12f898712a60d74032854f12c9240e4aa895712da25e41af855112a2240c032495592ae261c1a0895312da0d7429c892912aa0d4c17d973512f525ce085906484bf08ac13589eb12a6097c4b949eb84f208aa4a8c34302ca083c115837928e22212481c95112ae09ac4c389529043208448149e98c9e122c29b91f293cf02b4aa794ca8b4f025c2d3899e93cb025c4cf419da81a06748e383e71fa1278e1ad93ac8a83150442449df86a2215a4eec36d12c5276e0be94d093af4d147d749d58a8e1f5a31ac6ef0c6a1bc206cc1830bbd035e06c80d700521724b5549d38c3e214e0f9804503d901761eb88528017017404b800a93a30a5c9f749cf8ec60a6417c49cd8f5e5d0c3da49cb8b6216bc3e749c98022003409949c7808a40a2489c34d04f25b6c3e549078aa25892432c3672852080412e925312261a2442393032872241c4e388650a8a272457d971d160927262a2882326ea2c84bad8b1e938f2c245b38b5f138b5d6c25a4865964a2c1c5b28b6f06be2192483d43906ce50a4100825d24a6244c42393030ae61a044838b0716ca2d3c5b5848b1121241e4838b0516065d7458049c38a9e15345a44907823a241a432c8651251270611889bf9fd6116a003c00721fd26f61b387c30f82494c3e2820104ba068c2c4866d244d211e1b3820104ba06bc3df8355108e5984123484786aa1efc1b3820124e6211a489c351122526de1a09292936b41f409a8fb08b4b16947fd45ad8cf6485c1638230899f0c0c2d642278002089a1f1c53f099d055e2a88156873f0f8c1cf42ef865a0bba4d9c001202917760b585dc933b1b7cb6244f38ab613ca48ec36f123917f618185fc8af30cbc2bc45898656162215cc2b9022d0a8e1a5966a83330d14151415f82be06624cdc31b2ccd0fb61b383ec8b5b0d9c2d643abadce0eaa4ccc33d285926462d7962e9303004cb1d452b860614aa4b3c0372585258600094f48af30cdc2bc495f8ab223b43f648658a6e14cc5ab481986aa26423b7c0b92ae108ae4c0816902ca08acb8691eb06aa1dbc0b2970d06aa29140b491eb124e5a14516422b930e26040b481650c7e08ac4b0832506b208b405188651032257c4ce899b138121960b48165045a028c31f86710ce6266c43249618c7e05a40b5896312c220624b1c7bf2d3d20664d0833b06a2249c4b1835d04e62064565496393aa272c06f947292c318fc0b481650ce219cc432896113aa272cab29473014624dc116880b06a2258a4b0c67102d20d041ae826f12c22aec4bc899b06ee028c442920b106a258e25a892692c30d7431f800490cb05a4009801b004a008453b89c114da5594a39826f014624dc4b0880b24162662115c63f130e26044b180a304565594522422b845605a40b587bf12be19c419c8a23147a0d642a182fb146e259c4328a4a92c718fc4c0816902ca08b41aa8351148a258c4f149aba8e243c24d4c36f06712636009801b004a00848a3899b0a7229b24aec34112b926064c680e912a209bc4c38980934316442c1816902ca08b496d970c933f00dc95192a6933b09cc538899b8a86451a44bc167112e265c88e81c322cd265e0df81cd22612646338970c84bf059c0b4825e8cb30d5432c498986825d2a45ac167223a42bc8b788b505b226da4c1d3cb0fc1) (q (ReplayFast.packedGroup 6 0x30dc6b886951ad52aee6b68d712836340255cc34725dd0a661008298853b0a74b054ab78d2618da50ed1f1143901ce4be813100e650e255ac34f13e12ace8b2912f037e4422558c34f2ee52abe8a19123038a3ed20e7c1cf21b128769cb8a1c955b07440e29130948707440e5910e836b06d49d485e10dd11df652190b285cf1dd43be82e6952f153c9c241c7838e412a132c6b928be09922e4d4150fa10a660d78339053206c42e442e785ce2a5a555c5af2cbd137e28d84de95530ccc08081de94d34c7c5344aa78ab21c52534ca690d6d0f1e1e3807c8cfb08cc54d867c825704ac4e84a7383e629cc0f5439783de5db492b41c3872e434c88b81c322bd2a9688e916703864362551c51d0a360142550c1792a72482a54fc6ef0c6a1af254ed1651faa07148974a9b846616ec1164a998a6e14d462c4a97aac203a254ac28702160aa2549cd77297a364a546cd7d297a366a24cc4990c0518063958a8d0c012a462078047082d2a3e37786ed0c12089a546d63925412a2e2ac86650cee164c1e89280951328b4a55465f840a197a1d5c3a90b7a0eaa543c50f0c052a164758c5a95073834704933f1a492a061af835d18d129fe1ad835d184529f60868de894f7156c1b887ed253e570c35283d088ef153c20d848308ed29e638b850f0d41007e00f934c94ef35f4b2b8cba94eb43841184a738b6a18924eec20113b929c6bab80472ea92706655897719fd02ee05d967d13811b068e386c1239129be8dd8fd507c24742536c34113dd29ae11380e9030a5372534c205046526a63e0820113511fc63f889630bce080435b45018b261402533c3bd05fd19861b886610cda10d2532c1df0465298e137837a8e730c0c39c4a618d124e9217fc29105fd199e33c866701d1071e8dd9165225e47440e392ba94bf0a443be801494b7153c71444c18e22130252cd55f00290ace00082b294af1f8c526869f18824cfc60f43eb9f9e0e7c1f5919494a30d94b934a4f825e05a40ef80a08d770db435d4171821e05c22d4d1791f6a0f6c8be44338b5210ca526cd6d267e3402525c19705b5291e35693708f370c340c8879b27d9008601090ca948b0a94a4f4a43826a4202520c1a10dd928fe085957c947b545cae847978e2e1e5a51dc543108d27b64f6825c947314fc423459786aa19c418687290e46165a51bc729048d2176123972c843b217419e835d03f20874b5243cd8e520f34a3083310eca5cb2519c717021e5332517c69725d128b633b866501d128ae27f916494531a5c49147eba9921ab41b7861f29ca1fac3af8226944f17ac3c44a25ab36250221ec3930879288e1d1845a941b0d7450645ff8bfe0cccbac42dd82be0b7250fc7fd1171287641a917694370d442ff4a198c3e1eb250bc5572c4928561af835b1a7d284e2d188b78e3e242445b483f8f8649ca3f9c7f3107d2846717937b1c050e0615294ac80170e04005470b87021c2a0afc38102bd20061c088008fe70e043f948b9870222e2472c38111c922de1c088b68ffb0e043fe47f787021fda507c203077d24561b6867306a20804a69902d2a1a162405d81a12aaa2452506c35b184d1a7634e87dd0baa11d2505d4d52a220c040dd4133aaaa22740994a0992be334a4f4c34d13d117fea8685fe940f12d46744a0585224e42500d375193d223e63d888f1825233646691fd2e75172611385c893ff065c13791128caf195c4f349fd86be09cc8f293b893f305e4a3849ed81fa27b24fbc69f2c4927ce1af833f26f609ac8f240258a6e05cc01293a48a5709cc295839893e34d7c91b860293df09cc1ae929493db01dc09949c78bc61efc98f945f2eb252ac148858c930f120c34f96fc86930d3c1a497190d8a5bf24afc48b0d265bf2493c48b2ebd206641a91f107020d3c2a291ff02964f7c079803521391e3e1a180c9268117a62a28833125a041ca3944e18a564f121c3c78f298d0e0e1d1941280eb17a403a4381930e0e041c143858146451a1c1c98712be20644c38539070e0e0c1c29023253e52b47a685e309c201d21c0c539124e261c2a78a290702261c2a78a7a9033271c40c8a4c93d720cc46a892d294656242b249e586aa52841d496e70b7a1f424e3c9870aa214e41c383850f76408a4ddc6170de101d692883d300ea15ca4d3c76927b2148c4d092ed0e761aa435281672b0203a24d0c29928c526563df90ed29560d4c395851d0a3619a432e877f048e0cb438187e90d52059a3b0c76b0ec203a24c6c207077d261e51c8381152904e609c931e92f753c423e497986d61dcc3f84977850e5b2231ec6a50c7925be2ad816902b1244e327891292db4a442cd496581d61bba420c6a91081257e2a78a2892af0dc43bd958a89c33d342708f6a92ab52b427284ed2375254e06880cd0051249e1c383850ac6249c46a831910f5249e1c38385003a0c7c8114925832e0b8248fc6ed0e460682486c543125123b6994871e916b09e4a8b94ca912f09e4b50484786824dac9ba481987022a92406c2730686121434b891e8f9b1c5c350438187020e1c1fdc53f021a0fecae84781862a0b7a3a7c88d101a4f3c1b9473985225632399c64d28e5130e261850909891cc61a9872b2ae90e5e1cb896e8d770bec0ac46b584f60dea2e4c201064e0a5c1179219009200a22d4c5a9235a0f6c8de45a987ce) (ReplayFast.packedGroup 6 0xdda39fc35d0e2b159c277c8e10682539a132c4ef0a9e0dc427a801f04ca1c5431e929d253e10d40dd866912960c2c891918301ca03b43719143207e2abc0f9823d15d91c5615a8b750d36315215ac539095d09963df803904ca14e41a08891003a30341ad8177184109961ae971704ca09cc0bb85391252332a132d71704e6159c4228d1e846b52b43b88777253e0dc427a835505ba00e451687d104ca18ec8759561056a08d234dc2792e2d13be00f84ef0a6a153c3c688d5248a0b64470888d11ae20d428f4633aba231c228fc8312ba23092277c01f098b153c25cc535095f0d74173c341003900e616e83710c7a198418685bf0869007e01c801f05ce35ba255d1f128e618fca38815106a2060c53242e78876359200fc01f00720b9c2a796dd098e30d44dc8c4308361ee427a8c450f1a10ec46a88d723de491443d883523e21a748ff91f728e6041437a85a30c8a1ef445c42e7803e00e4173446b8f72106c2a7878d11aa235c41a91f128e647dc8ff937510f6194c37a810508d50b9eb6e84f50a9e0b9c2b0401f8072007c254cd6d1ade0e569df8d64803f00e400f80519ac2357c9df8d56803f00e40288c431882007c61c40518a9e00e4b6e80510f1a0b9e46a88d723de20d49bd8a8c80a300e4b6e805085bb0dc405a80b101ba25ba16cc55b0e2a50e43448abe80a3153c94e929f0f1a06ec34488d5248a1a6c54b4039807230d46aa80510a9e14e42b0873f11aa235c65591ef106a0b649bd8d6285b329ec0db40518072159c46b883500a206de5d988051aad014601c8d5d0a7230d44648d6309ea22446558d550f7e131c0bb8d57186a33fc1b0856711ae20d429c88c91ac6153c08681b722320c5c028417786e2156c09887150ef60a44bac85e705fd01466af856711b2201c41688d5248a218461a86970a9e33fc09d811d027e15cc01680bf08f6094c12782d90fb617d43ca40398a6a0b7427a8039186e153c0288c39036e1cfc0568c0b2afe2dca028cc45186e14d461f86930c6e0b9c60f403985ba00e427a853500a205dc6b88bb51aca1544458417789ea156c20d854f0a6a158439f88d511ae47bc92288351152532c5e18b8906ca1a7ca1187e5295611d4252873d0c7e2edc1d993ab09de0e4c27d8bb080a313d429a957f061a1c140288d71095e32b2028c5350a9e158439f805111aa32eca1c92450d3e2afa028c41b0a9e14d42b0873f11aa235c4608caf1976278464a91ef248a20d445e810d07c644641b2869f28461f9454b84c50156029c18b84a909561d540618439072a18cc50f403985ba13d429a805102ee0b9c01c84b90542365431b8d0889732ef44648bc285cf153c29a9439017e203c54b40519ad623246b8403985ba13d435c84f502ee153c29a85610e7e235446b8835115200e453b88c9196900e629a87c709621cac87694ab1512147428f863f2756508401c80a300a105de34b869f1b2901463b592450836153c10785350ab62a5c23a80bf0766014427c84fb0252128c5278f57239647340c1887b0de643fc25c817685bb14d43df855b05ba30dc2a7841b0ac21cfc46a88d7181647bc922883529962dcc1738c45284629442528369026250e405f80e5115e2a5c1d986890d2613e42788c3f0eea141433886eb0c2e297a173cc41186e153c29a856111ae20d4a658b730e7e302c53d835311b2201ca56929f0e7a1ddc3c8931f2b490b763f882dd0a6a2af41b48131287202fc06880e501ba0b9c6b8855106ca5d1c2b0873f250e1cf446b8cad0d12430417f883506025114a6586eb0ce22ed2173c5350a9e158439f88d511ae491441a8a9729961a2434f8cbb17860d4c3388d7d04621bac1f190f3030606144d9917305ce0bfa55ec5351576153c2b0873f11aa235c8f78835117a532c9bd8cbb178619c41868d7d0e0a04341f184c5014610e4abc830f23191fc616e86b90ace23548f78abd239e0394a1c87f0957b2af49bd86971b291fc62b388d7106a532c44888d9105a235492291ef0d7214d455d8a510a9e32ec6ca8bc30d2e248c8c78d7d239e4754061830f021a0f8c251840902f204fc8b583d523ba4a6488842dd86e20b7431e929d086a19a44a587f11ada34046b28ac592ee32b24a5c3530e5e1f423f8d29f0d1214d42a7856111aa235c46c9245106a20b454b80bf0ae604749ba94cb158e29ec09d810d195d1a6ea5680bf0ae61394897823d22c90b7616e8d6d1ad6159c44882a111ae236c46c8cad176a20d440488070d361fc4344894b29dd1fc636d86d504e218fc58d95791aca028c1f1469b8be217dc2fa8b1b1a9a024c50542dd86e214d43df855b0a9e1e3446b8835158a5304a658cb5177a0d4c16e81310ef6538c14882ff040a1fc216ec5350a9e1e3446b88351b222364403882d11aa21d4684836115961a2434d94ef0e7a1e443ca859d1aee04340db9119283204ec05580a7062a047c16e4acb8a9e14d43c688d9105a23549228a97017e15cc08e813b021a35da562c5350a9e1e3434b88d5248a248c05f8573158a047429a854f0f1a236441688d7106a2b26a658ac7827604345db4ac586aa02fc56285728ae312842b84ac5825204bc0a894ad253e1ddc53448ef867e23ba330c66104612b0e32988b895834dfc9bd4abf817e2a5a52bc4a10a0929462a88a5114ad22ce2a888b2957b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cbe1b081972d992cae2a78be48443532c0568220965312342418dae9637180c586d239100927c61a689f096131a549d24b03a6ea3032580c15f04952bf66ec941b1a2d2a8e1e28aa295eb22ac9ab4aed991e4f445c04aeb896a305a573c66d2a092b5611880eb0de12b4e4488cd895a3224460d4acfa3e2324c64893d127e22e1450e8c1c959b07d4565d265086509068e2916523aa0394120904a958f179caa24ac5811e03ba561d4cb16e1077e4488c1b0e66305a0c3c151145a08cc118820503be061c0744abfa9962eba55ec60b0ddd2a664488cd6952f043463a4a958a9e1e32330c2dd0cc101962dd80648f1b14d43c64a8589062a5a161c34715290ace16182b2924f153c4934a81867e181a4a6c3631299115e2f1845694ef0d549244597aafe165a4d0c7631341287e10093028fcf07743f3432386ce0c8a1e1c36707851e4e1a08792929b04944a649f780be369a21ac35d06b63082028d72b1982166c64b402586b623a200fc01f086a2a0427a8ddd0aa201444548dd0803f014421a8025003e121c623835d0a9e008c50f8da48a5718f4295479b8d125892295c3530f36055428e87d10cd2059c1e89534804b29dc21a8051003e2a0423f84f5150a27dc6268ddb1bba14ac6eb861d004927de27a854f06822a642a78499189e153c24c854f13ee37a254cc34118b227dc7004a8194ee10d40288a811bb231346ed835d2db23742540ca77086a01442a78a8106260d7462b8c5913e2313a546c54f05cd2a2691c860294ef10d40288a1f189a0d7440b8dd0943f014400f847f0916153c53b8a1f15022a161ae835f18b52a062a78a6494f714e400e4a77856a3152532c53905cd10d621a801f00a229dc53240258686009253bc48309ea2a041a08a7707e643c253bc4f5150229b640b8e0a94cb10d400f8051090629941ae8c6518ce4efc62e4a658682120c40b83771c160fcc44249f986820fcc1ae90f0901f24a466d4435803e014421a848300be2a044074435803e014423f8a1f0922120c631835d102e381a028c01f00a210b62168d55090e352a216c48d09063532028c01f13a210b402884f513f2187427a847f090635bc61b8d71069e0d940124051803e10b421a805094af057c527c24b08da092221ac48309510e561ca8d6c885b10d421689f99ac630d41b28d550d3e14e49d2479b86a605543e9442d803e11fc21a89f9091a120c29a855b1ae230dc6a687bb0aa20d9452784fb0c3a35940868a51195a045c25a8347106620dc45f842d10f61294a178d01050e5d9483e8879023a1e6c0fc8bb494a31cac25894ab0f561dac0b34a4f986e35c41b2855115760da409894392982452c9d280d1195a1cf434486ef05fe1884a2249c1890612446b54435803e13d41b889f90c7a10d494e8669129627046ab84831ac9270652784831382357a527cd6d158a340250fc4f5253a0dc431e84350cd2252c1859189137614124fcc01f13a327446ae84831ad5274624584911aa926e6a658bc2930f1934b534959a3ee1bcc055d4a328e602ac05386450ca6287a45cc179060e4dba458c54f14d922be470888d255d1ef6139864d12b11dd61a89471143a05e4187473f978602646b144c59ac2366c6bd8bc10aa2131237cc293016a045237ac10d13111a661ad94c2898b14d445844ab8a72159c46a88d723de20d4b7681ff1ac60b66a0d8cfe83ff532cb83933f178505deb798d7c8073532c9ba8b88803f00e400f817703fe0b6462d8c5906be12aa16cc35d05b212ac6ed42d98a9e0b6426285650a6e2f544f98e00898b235447091ef111a4dec4778bd685b3153c1ae85390aca235446b88e123de22349bd8a632e5638045a289f9199d07fe0bb8039003e07fc62c8a99189a153c2b288d711c247c4446859b1842313ca52817118ae1ce460641ff82ee00e400f81ff05b22f24135971685b30d7416c84ab86865cc216cc54f06ba2f5419f826b2da64a520ffc1770072007c0ff854f1bb610ec6e841ff8a720d742b288e1111a298cb9596e30a720b746668b43068205e44f786611bfd05de00f8039098e0b640ff8177098a14d42a7878d11ae47c441a88d5248a47bc20d94cb23c657445c28b8312fe0414b7e974928461a74b5386990df21ef4561417782ee23fc5f1843b17b105de1ae83410a6a153c4c3929504d605da0ffc2d90a6a1cfc3ba85350a9e1e34470888d11ae47c441a88d50836083c263834123c65c3cae893750206041405388af0f725a9cac1859b10f6191437a87bd03fe0a3c43c88eb2e463074098943913a2034425548af91d6324a3f8c351143913165bb809918cd0b6616c873f18ce10ec62e4453ae5e4aba16cc5350a9e1e3446a924505b2238444688d7106a131428f417797da114c2b040398072007c0bb87f1189a153c29c856511c2223454247f186ba14e43f885390a9e159446a88d723de20d49bd8a7d23c505de29a8039003e05dc54087f09153114c30147f18fe21544407c8171c191fc61a097388eeb31a42a880270ac905de29a8039003e153c3c688d711c220d444684c502ed1a6eae8937518210996ae88c752c8631ba0bbc8eb2ba231d201cc26506e213d400f803902ee18f494e84350cd2252c185918914ae460a0bbc73f16ee1a6c631403984ca1efc00f80390e7e0d044488567181e23840bb888d14fe) (ReplayFast.packedGroup 6 0x180c6f1895f1ba12a2e91c837c882b044c00f8051280a358c1b680d5287257b4094812f082a2702523d3751955264e089801f00a214e452389930b2e0354a1c89c1007a267a4e0cd631766355c2a88b1a9327007c0898a4700a20354a1c89931ac6267e691835b102e37a24c9c539007a1544243cd610932355a20accff06c61544100925302a2582c344920b0fc6264c65541138a72007c02889c101aa50e408984150682121c44588c1133e0df468b835b102e007c06a943900a2267c1be8dd0933f375c01288f18a9e0072243d587098a2e7a20ac36d2bda04745d9834b2eca355a089c01f00a2270420a811306da0354af6812f025250e43ec88f1090d105600f80d5287227040288539082a044c4cf83411516131444588c10ac6153c6eb891b1bb513161bb84c506f52a2e5e48bd5173e27de2a7802386b6008a4cfcd61176635744938d5482270db406a95ed025e04a408e9439041e0804929815104ba582c0ca81bd24160c2c802903f012e27dca568771022616640be899f21cd27de6b18d231332333a16cc2d91abd270600f8051082a0db406a94b7287257b46b18d23023a14e41a0835b10625cc48a3888708fe028c416896dad4603ba20ac01f00a2105406a9439090f14e42a8856311c22234243941b11d633fa243c8e1111a235c41a88eb2dd910564b6847f0fb2007c028853906da0354a1c95ed15fa04a40978487082a27dc6a5496d8a72007c100805101aa23dca1c86892dfa18dc67f496786462b62478d25302a20d54914884291bb13b427187aa90cf2e2c0b34415840205445a1960a80a31054028801f01aa52dca1c849109061f0429a8d2b13820d041ad95871252530c4428cd717be0fcc5458e22901f5c541be455f8d32157c2a788dd10ce352234ccbad17422ea42a7977081bf14d406f854f0f1a235c41a91f1096a32944c38ca281bf14d46958d2d1936037c4c344c584f20092255c831174112565f08bab0a9e21143c64415882a13d4028441580a2007c24a80d50ae650e4a56929f0ee2044c27284ed0b3225548e2904b00c203ac07684a320223f548b283d512ce44242da85c10829125602894b7003d12360bf81f485b7153c2a88d7080a3007c1b680d5287257b408e82db091a014424a8491004a12ac4788e3d067e5d92255c53529862ea41a09766892b007c16d848d00a20354a1c849480a30db406a95ed025e04a4a1c85350402494c0a8825d2c161a24905818700a212aa0c3c5e72bda04a4097818689570354a1c820106da57b4094812f02a2582c905825d032a0474407448d85b6270400f82db091a14d42558d95178626e43288387015a2bd441c44ab803e0b6c24685350aa2159446b8835299614d406a94390aa2159446b88352e0e23548f78bbd2ca22ed2246c36d01aa57b409781292872080492981512c161a2490584ab08fe123424880ef0126354a255d4390a6a13144488cba830f0d54914818685b7007c1b680d52bda04bc094811d287212ac4b68ac905b6120c34c8bc517c91a661af94c3102e2f622afc0991a590b6e564801f01aa50e41b695ed023a04a409784ab12da0b6c47886990abe2afa478cbaf05ae2fb216dc11d0a6a15441af96fd0aca1a2446a88d711c2148443a8835111a065416d88f117ad0b6e1af82db062a59e25ebd5d117452b2600f80d5287212ac564848d090635c429a8d4d1a0222941b18a609593007c06a943906da57b408e8129025e12ac4b68ac90abe26e2564c36d01aa57b429a85510aca235c46c8835105a0474564496d81aa0db429a82010b2e494c0a8825d2c161a240ca920b17ae203c028c55106be5bf43f1847f091a251c077888d01260142407c53517d60d6c4cc880f19fa153c4b6878c97d734bc653854f0e3a1e325ebc201241614d459484c508fe10b45a1c09301dd2ca629a8b431ae222ce46b8a94898b154431b85650e3a3252255c01f06da0354af6812f025250e429a84c5116612ac24a848316522d045e2c6991a5d2d061af94c296530d045e24abb86b6451a255c01f06da0354af68129025e131445994390a6a2aec25548b382a229da262c01f06da0354af6812f025250e429a84c51166120c5948341178a2d0404c8e28978b2f945a0c55106be0072594c483091a11fc06a836d0402054412e960b01de024c06b8b2912ba343a459c8b3092b0d045a084952e62159c1ad88d7106a2afa24ac53509292d065a08baf06b65cc25a0c35f2e6122ce06a836d0402494c0a8960b0d56482c1859143230640fc80284a101da1b8c370925f1f6a462c8c6878722f9131600f80d5287214d44598abb041e026426248b386da0354af6812f025250e429a88b31577120c55d48b38a6a2d045e18bbf11662e725a0c0d506da14d4100925302a2582c55d86892416153c3c68b4111ae18dc5a14b8b8d5658625c0c35f2e752dbe5f1864d17bd2db61b392d696d7128455ec6ab15792da6191963e962b1ad49058b1496bf0c140d280932cd90a660008298931f589431f898e969b11cc8be4b498606416a5a2cd6b0e6635ba5a1c8351b364dd4911835119752a2e1b7955506de0804545902d23d602d4280c1850a012d064488c94967f532c5e195d117d92ce69ba94cb17312cd622f80dd14ed27ae1a7853513d52cce04c834f2ee62ffa2e7c5cf12b127a634b826d13d1)) (q (ReplayFast.packedGroup 6 0x22cc6c08491132636143988d830ace1574ab089b900a62c7c3bcd01f02aa1de40d6927093730dac1808053163d264e248843b1ae522ce148835106d655844598d85131b19c44a583809167359c2a784991ae522be63c873318f917ce41a88b31acd077e575849103bd12be00f81ff0a6a15342b188d511ae22f441a84af195e0906253911907c6043412044af8a6a1534a5f41ff996207fc4484467a6ea334a18fd37519d5014e46c880711b620242fb84632a7e1e5201ec33f067a2e6a01cc03d0072007c029831f0a6a15342b188d7106a2cfa1acc54d06b10c7e5fa8993299620d446b86031c5d014e29a8053063e15342b188d7106a0d0488c82e706b634da1acc8af0ac50c7e50a89b880a714d44c689bd0a9a158c46b8835095e014c3df829106824464ac78c7480a714d42a68563095e235c41a829106a20d040a580a300a60c7c1488c9313a62bda029c3410a6a15342b188d7106a052c05184af05220d4418f8c9300a60c0c9c8431f86a20804233958e80a70d4429a854d0ac6235c25788e1111a0d0441a814b06ee0c7c1ac91e3020a040c46c880723e2324c4ec8acf1922056c3e594710e0e10c40c189612046080c25283bf1552014c05587490be61e524e9c301272126f614889d318fe563c06a89bc93a70d744dcc8171c5d18de148836912c6080c1a895610c6d263629a898d137215342b188d7106a274c06a845f0a6a26e42a6856311ae280c24183f31c51280e4c685350a9a158c46b883513a623ec34485350a9a158c470888d11ae47c441a88d5248a0d049ba91e306ee280c67e8cdb020a0c7c20d8a0f88ea408c4f5c3b9076e12b405549d3896a30724dcc53519da4dd441a88d7152a385a4c6c53506ba26344d0c54d05cd26364948cec93172dfc4c38b8291930ccc19482cc916f20c45d248a196f6026463e48819062309a39fca630d6a31e22a0ca0f037100f601e8038870f257c5c6403d8a6a00f218cc95f19b1004e18281a513a6004c981898d2c09090625f831928d105de3ab93bc807300e400f8541282e361c6ca892b09220e1c46b88d910062f0c8f8882d19761ccc6cd82411a1a04940bb42418f7e0d441b4889d0522538cab08203048218de181872b2abe58e40b583bf21810906622801f09fe1ae41204541807214d400f85510c6e158c46a88d723de49149a385411a12124439f8d008a830da429a85510ac6235c8f8883511aa49148f794cb26ea150406a888109221cfc3998bb524a6117c3448cb911a60b946cb4881996a2ef41a8845f2446364a2a0c5350aa2158c46b88d5248a47bc2a0849111921cfc61b45418aa230fc2a08d6a8c6f154429a8d810922531c464838711ae30ec5dc91f106da035439992531b0a1a2422f86371a091f26b0681328e7f1eec20d86931142487234ecd3d156234ea329c80318251916725809917e1150629a8483158107fe2418d66810302340774039803e020401c81fe885f132443d40398a6a505c21785411256235446b91ef106a00e44dc93472e0e0c0c14883c30c8a43b4a55851d1342059a322c7bb106a532c92291ef0a6a5a245e0814b02e60fcc9c88431065221ec47b8689176a224c2648474885f03541b694170a6a08042cb925316521a24217892b11aa235c9d291ef248a20d4189889326ea05243a981050c8a47c441a89e1197232b44ac83f308360ee423a442f946236146b389eb0836120c3c691ef248a1a7423a847911ae224c030883523e2256408291fe83ff020429a801f06da0354a0b856311ae20d49ba81ff137232ec100864524a507fe29a94170ac6235c41a94cb26ea236440388d523de03541b6842f0ca65bb401c81ff0e8a4e6c469829106261a240a4814b11ee502c08180a306522b5c3ca87910be217ec3828bb105a212843758a5301dd194e10092530d12234c65b8645a9a60d44235d50d034110be6c18cb11772506ca6983510402494c682883f034102062178535003e02042358d871256235c41a93750c8a26e2235c53508d624ac46a88d723de20d49a39375299619145ce8b730072452c181835305221cf430081b88c8b55fc3388571195e045c27e887c88d7505c23585418c8a180c6b9446baafe19c46588571022e13f44404081803e10bc29a854108d6361c2a6892b11aa235c46c8875106a47c44169375188a29246868d9b137232ec09287b9069e528c8ff87cb28e205e40828431164e21ec0cb84ad027a0b840408759015511ae00f842f0a8211ac49588d523de4d1c60f937b1a0111ae2a8801f08d610ba322c8d7106a532c5dc45418a6a19146c38d9b12560d3c39f88d7106a47c49ba91ff0f9232ec081870506061502322c78b0a6a2b2449588d511ae47bc41a91f126ea532c50e8bc12d12262c5b9975d02e61f248a586450ca61d343a988b6943b28746218abf181528769bd8cad06060d4450e8d6e95931544235c78b0a6a361424c846b1acd2afe18187f0885f14d400f94170ac6235446b91ef106a22f455f8ac91b0e35f4253810d22320f8c25f8319085e408a564cac92b4e4e6c189911918712b2661d937b1acd2afe29a801f282e158c46a91ef188236649bd8d6c933f15344c9c54f1c2d105644185e92c0d044e1af835b1a4501462498566803f007c06a9439082a044c0288993280a267a4c9c4150a72264c0288551004e) (q (ReplayFast.packedGroup 6 0x20d446a83ab0482163463743ab8a6a15342b188d7106a2bac470888d11ae20d41a093752b0e0b9c651402583be0eac3e0853508a612441b880250b1a159cb8b88e104f622342e4458d86e21f042c645c986aa22045788467852255843bc402598f2119c44e802489230d7423382732e2d119e5468e1088a71c541ae835b0ace235c41a84671402153c32982e781aa117a0efc63d03220c3428d81330e5228dc39187e90d5203a2099c30d0ce218f41aa8a03295a172437d80e90b7e16c456a40df830a00e43e08535003e04cc2a6856311ae238441a888d08a6077c06f82e706a2124410094e304020d04b8780a32b0e2c546a444918a6a15342b188e1111a235c45e883511aa0d0412085dd092227bc63945dd8aee322a173c5350a9a158c470888d11ae20d439885f309221ad41739375160e132e06a8a1e85cf0d044f78ad081bf14d42a6856311ae0b9cab1854d0a6a158c470888d0b36037c3b494ef0d1214d42a6856311ae47c4b5383432ee61ee441a88d5248a0fcc8f1970f26ea2a64082843113f6283a18fc9eb08e90b9e29a854d0ac6235c8f8815b0e0a0d0cbb988e1111a166c173831f0aee30aa18fc9df0606060ca9c42e78a6a15342b188d706865dcc41a835915d5077e229801f0072061409985350a9a158c0ef8371253e52b42f1831f0402286c94f8689295a238444688d7106a235492285350e6217cc24886b515a62a1405f857305da21920efc1330a6a15342b188e1111a235c8f888350f820d0c2cd977306e24a7ca5686890bc60b9c0ef8201143614d42a6856311ae47c4b53815b06865dcc41a88d5248a0fcc8f1970f26ea2a64082843119ee27ec2ee847483bf517c0ef8c2b040a0d44a7144538a6a007c01c8185026615342b184530996564c2f9873f85ee19b430a873f0de117ce470888d11ae20d41a093752b0e3292265c5350a9a06142b1803905ee1854ac988d723e25a9c31f84cb0de217cc39fc0eb15cd1a761ae972a8be72384446859b11ae20d4a38937502fa30245318af888a70c7c22980388bbb1c1c055431f8a6a007c01c8185026615342b188d7117a20d446a831f0b9e090463945cf86ba14d44d0431f803e00e40c2813305ce14d42a6856311ae51c418f81830ee90c7e3dc854d0a6a158c46b91f12d4e20d4b878431204612b48f1810526ea0fcc46c882d11aa23149228c0f136212bc055813d09ae11d423b80550b9d0b9e29a854d0ac60d743db41338f8214d417385dd06e217cc10080d50ae6097403b8133063e235c54a8e151c22119c9128986863f14d441a91f1140e261c18f45f38d3a153c2f9878c8d3b385462f8e1106ba1ef22f9c3ab0a6a235c470883523e22234457873f0be638544588e4a8be714d44c3815b2d4e281c45c8b5a8bbb14d426582f72b26185433681bb0de211fc2b38a0d11ae238441a91f1111a2204b958a630bba33acaad8b5c8bbb056c2cd87051402529c58744cb8d5a1fac39d951885cf0dc426594ad0e7a0b9c10080d50ae6097408e819505e61a741a0942a85cf132c1d5853505cd132e29a845305ce120c70a89f918bd114e35688fa85cf0b9c2a78e1518be0d0c22942e78aca235c17391f106ba283463e888f0773060ca3843b7802e15ca1d5c483137106160c2801f075614d42a6856311ae20d4a6585350a9a158c46b88bd106a23541208bb681570ee41db80aa895f04742658573017e11da1d5cbb90be6532a13ec1cb221108de59c937500d651ca0ffcbdb013238520e2c3611495061625781ff007214d400f8371030a09f411d82370a9a158c46a88d7248a47c42ee83710f82071410080d50f9107161b8823b06a206ec0e28179060e292211dc3510f821caca5587290cca1dfa0e2c1bb0a6a08dc2a6856311aa235c46c924523e220b41d58a0b027a01fc4c98f99047644e40e2911e94172c943998b22932701fca5687a1153917762b980bf168a2a142e1c689253d09f601c83710f82007c13e858d840203543e485728757047409285731a12307c05f8a291a0109f601c801f030a52b494f858d28bd08de6c089931b09061601c801f030a0bdc30a866d0b8615c41d541858a6a06142a6856311b220b446a924511ae280c1a894b703761afc1078a15024a28c450e81bd02f209f4524813d027601fc08194ad253e282c2c6950b0bc6177411b82d0949356140f5427d890615cc05f80e5150a11dc853827d215528761878a1d027a01fc5574a318eea35ba50ec775164928563ba8d0a830b280c6b3854f0f1a235c6c2877528e2061417b4a03861a18f4a56929f0bc605524ecc7c106de555410083510d024e9c067815128a6172a4e9ca950ace26e62488e108d3b349c2a7869c83ff12bc01c801f0a6a07fc2a6856311aa235c462883511660494a56873d240e12d4657498d824a153417b94ad0cda1cf42b884d7096a32b41da8ca8916712d464a4731896a33e2257c0390f8212bc148958f095e00e400f88b30a6a15342b188d7117a20d446a829106a200e41b5898d13721cc42ae95610ef209046bb8c391af22c7424880528ef30a441b583010ef126f68f888352a4126364dc863d131926e629a854d0ac6235c46a89b9030705e40c149b9917a20d412094711af5060e3e0835129c6080c1b582912ac206140c182a5077e53bc533857291670a441a8836b1876) (ReplayFast.packedGroup 6 0x11dc6ff8d610682228ca58827918b222745ea447791b2201c46b91f1106a51cc1dc842d08ee228c08394ad17a21cf4367879488ef235c8f89473106a528c470888d11be2f445e983990d6a1da44b38b74885b35740348bb287e7007c012802705b215341f98d6114ca0d740ef8c5887e701ac0138539003e009416c972911ae47c441a854d069e51cc1dc83f3003a228c1ae810703be2dd21f9d75d004a355a035c539003e009401382d92e52235c41a937511c222348f88cab199a5a9c1f98ccb00d60e6435a8b0309962bfa1f9c539003e009401382d92e52235c41a937519560d042a6801d06ba077c58142d98a7237c46ac834305b2331c1c68ded07e637bc1fb8bcd124e374a1fbc76929de0e3c2f3829106d61f04bac43f39be24efc6ef438d9ba6153c00e835d03be314216ccd59125212d41ae883518a2235ca5b8ded06fa374a013c025004e007c6f98d630a7224ac1a088d7106a29f40a441af8ea21d6448b4027804e06bc012801f05b205dc68f8cff004a14e44af8d1682ef15441b1875702ee1424a5741af87e610b40d78027004a0da423b835305220c0c31b89c10a7218041c683f688ef009429c972911aa235c47091ef106a2234523968706be332c9ce8cc2885b009c012842d0a725ca446a88d723de20d423b874502ae48746aa44779abe57446f2442d9aba227c6fe43f3804e009400f82d99bda356429c895f1ba506be29c801f004a009c16c972911aa47bc9a388d723e220d421683f319fe06bc68f442d9ac257446f343f3a3e220d41f988e700d206bc5238c3517660a4444e8351000226f21f9c05f1ab90b666f68df10aa235641af834909c21b4400241af86be1384b5386c5274905de9a3812502ed009e29c801f004a06bc013972911ae20d48f1805f14f9009e6f985511bbe009c30141af8a7206ba165c2cb106506be0d783f3004a5ca446b883505b2291cabf89c085b30fcc2a68025090d06be01283f3085a06bc3df972911aa47bc6b18d5f05b2569c1488c352b1e27020d7c42d2e52235446b91ef106a47c46b18d5f1ac20b643a295a711a647fca519473186a1a2408180a30c7e40b45d9810701aa0984a0581af03621ba4376916f264658ac250862a8863081c014442dae52235c41a8a4687e7009400f8d58876f0c0c5024359867a0dca18fc0e50de10b8e41988c529210b2e4629206830b20cc0c2883684af1cec1c78ac70bf909060858256846f52b43af9593253e1aa4113873f0ae210b411b854d0ac2235446b88c5106a263445942379ace32c42a78802841b4a7c35294b7295a0dc43e086fb0e020c3419c820d29f60eda0ffc63d0d5a4fe4522851b0cd2272c37441e7824a1d5c9034185917e079a0adc61f060a1bbc37886350cd205ac3d6872305c659a2055c3530e5652ac18182910cd21974afc816b1431029e38c940880730d441b4830305224ed4b1c82cb2ac2557c159816b0a81009601281850072007c05383412b2602ac49588d711c220d444694cb2ba2561c5d140ab868202aca658835110a235cac38a951a4d02ae5ed88b70a9e4a443c640a7830a0094053801f007202ac49588d7106a238444685770682561cae8853526ea532c0ad81ff0d6a2f5c012801f171e2b7427f8301231107fe41a95d129962fa20add4b716f102ae055815b299620d446b8a9518be52dc4e9415b81560dc41a0853517b62dec2a784830f1a52dc06a801d29825c5c46b8bf10ae60d6c5c8827b106a2e941a982ef15be253c96783010646040cb0082a481570d0429a835d11fe23c45ed40a7814e00940c28039003e02ac29a892b11ae20d44a78105068223844469587299647c446a92450a9a056c1ac81ff046e1a644c5838f0ed20694a7786890482300435a8ae4848320d4b8794cb23e21ee4b53898708622dbc4d2831f10d107fea5b9593158502ae2ae80ab152a07fa055c8d711c220d444694cb27b222da053c185004a007c01c82410b9e0d0429a854d0ac62384446958711ae47c441a855d06e2532c4a7970f0212041405384770922056c05586bf130e1ad411b855f15ca1fb418081a500ea45f4874912282b720d4a65848307e62f8a055c5350a9a158c470888d11ae20d4a6588d9100e47c446a88c5248a15741b8815b123a077c39e84ab130a2eb43c880d50e0e15cc055811d09ad056ea65854d180226945ef87ef02b61c1c20d8689015611d20efc55d03bd12462ae849518062ccc0efc0d50d5a24740ef857288ef14d42a6856311ae20d44a781052996236441691f111aa23149228aed16ee25fc5c1841b0f72056c4348707095e02ac09e847709ae01543a4895886b314d41ac42418aba07fc2a7878d11ae238441a888d0972228406a857329960d045f988b72ee61914356891d03bf0984a05925881bf574467040258a6a007c01c818501be00942a6856311c222342e781df0d6a0904248446786aa119a120c5350a9a158c46b88bd106a2354120858d0a6a158c46b883511c2223428f85dd86e20d5414895610ef22bba2e4c37113da15ca248c0390a6a007c0c280df004a15342b188e1111a173c46b88bd106a23541a0824126ea5c3cac380a309223274100837106aa20fc90c868d1459124629a856308a7235c41a869a87570d6c3c0958683bf007c01c818501be077c01285cf0a6a15342b188d7117a)))) (q (q (ReplayFast.packedGroup 6 0x1eec8f78861287e21e20ccc12319022fdc4778885106a20147184123824617cc0cc8123068203545ee943917de18d45fe91e7113e15dc1478bf88333048c5be85dd147a2f9a091c34102460664b388212833306640918279068212e40fe838d018e0a2418d835b1942350cb648d30851309e41b98885106a5744698853519bd07f61a08d1d06b607f41b9419982460d040cc950f04250666144838d0331118e24e8b42871b0d4c946419982460d04a87827906e6221441a95d119be543c1b98885106a57440858199050e34c2144c4b918a623bc0fec885106a57446f04123868212e43458123051209e40fe837a851f03540d293032d861484104922a851303542b98369251a52b419482f304b9048e09183410ca20d74109d73b03fb221441a95d11c6e181c70241238aba12e4345834102460a9c1a987bf0a8e157442b84230a5e058c0988127096d058e21185470ae653ec06e80e50cc61172091c27902460d7451e8c6c824709e41b98123287202fc1094123ab2609e41b98887105a22244048883118a218444282d5024627d460a8cf119ce33540fc85530d2e28bc060824b017e030c2b9811d0276042408287f70ffa21340b184d30a2e12b414787fa82c71a5c23484632631048eac9827906e6221441a8887105a21b4441924510c20b54085859503320294054832102c60a242608279108e1434283850b02161c2413c811d024615cc3fb8801017e21340fe8c6119060e3439e84d112f507f69748a2f03fa09243488e1b0e164f8c9b3468b84f219b651e8de08a6b042c1438198843b0c0c10e438d84f20dec443880711064914442838d126214d423c465386be321a153d10d12f1084e4428835110621841098a2f2d36305210ec72b052205ac5b44145906a5c4c0a2850d0439084e66a96571c09066643688350292051415382a90a1a086c1098198818f0dbcb378653018e0c9c336833111ea03a2336c7232511194e2c286b110b9194619f8c870c0e3182313c51b02b117ce5d3835b0be512e625c8627116a2d04728462789722ff41af85f28973189c5fb833f0972191606a8573023a5d947184627916a0d043138b7d0c6b03542b9811d2eca2f9a313c35d0be7205c5f345dd84e609ac5fb45d9917e130a196c32d0b9f0ccc14a89188a3334c469c84a70a3234a22d8d4b71a8d16762508dc7087a387a240c41b0901164e1378a388a572104295457784f609e45704561acae35d22afc2831ad1150634a827322d514061aa8201045e48641b787c12aaa140229dc7052a690f361b783cd0a364fd43f686af146d14d6347868b0e15147e13d827315e514262658d7489bb02b45dd4435ab5e10d431344cb894e1f320b0c16102c621e2260ce2b2cae339a25cc4b9187a22d464044b9854223fc6c444af894e1302240c55327f910f629d841b090210f2227d337094e113a255c621153d125630a866d0de112464c7800487971c940d1424582f2482c5508245086d0eae1d583ca890f0d4c3e992410e5e1c9c0d081670dde17841304483815a5764a65403f86ba0a1c01f88ee8507150c32880ad29964c44141423586e24a7ca5695c30b2608d44e34467a7ae591a12cc201034e0964b458150886b0d5433b85b10fad10b62a185c688030d5433b89da87571b241abc5e524b6098218fc7130f25090618f8572841b09bcb2c8924811352b4106878480d709049ba4067890600bc013802500ce15340358125011243b4a5685310e7a5ca446a88e1118a223490388311aad02260358067005e1f1c241829f004a022211bc50923f50226092854d1256235446c88e110ea23144168807111a20c46af874b06ae481ca9e84d70f2a1354170813d0212016c0e4859d07c212b4044872112122052035c06700d6009467f83411256235c41a91191a3106bea5b81bb2ab500be0338539005e0094b9488e1111a10d40d788311ac106be092972911c2223446b91f1106a235443a88610f16120c14f8027004a007c2cd8a212eba528c8ff947323ee028c08181090c7e168c11b8d5d085a193c320858d2af230d458c81af124908de94f94b705ee08dc3448c352ae62ecc5978b1880cf01ac012801f1a3635641ad88171bbd00be0358025003e100421a81250a725ca4470888d11b2201c41688d723e2235446288750a9a04ec09e802f08ce0d5c1d5874b1ac2288426b879505c251cc383870f00cd119e2338d5e886b00940358539003e009c24184012e52235c8f888350a9a348467f96a714ca228c21a81070b1a2e7a200cd1b1ab20d6c2008a6480cf176403383e10392022426e88130c822392241c06b004a007c243854d138a120a243cd1b0a72331c49e8d5889073264655846786b629921f9c5372d4d0b662bd82d8871b0cf44d787910d9a06620dbc73d133501ae0138025003e01ac1f984770a720e342a6892b11ae238441a888d036e0d04ae888a3003a0d746f186b504f22f2c14887c12b1e17720dbc8d7106a06dc23b8d5d2b26357c148855d06d61f04ac78467186a2c644e8805288ef18f494f94ad0d521dcc152816712950e3629c8d5906820e346f68477147a377a23bc36b04f609e459d846717990fce013959307e510062a78dd287e7009400f84ff022e424c085810d19890b66354840080d714e400f8025004e0b64b9488e1111a15343e0806b07e6) (ReplayFast.packedGroup 6 0x532cbb28839106a047445588850b3a23bc64380d50c4e121a088c5470cde1f3c391956f064a59bc31e82472bae03a2071c35724bd00fe0928236807b00fc5dd803d0be500fe01e803f1966328416b8cde807f032c071803f021600f46838287068a045c6ba964f2cfe1c1408881231b1e0d8c1519074824713d429a8d691afe356c2a9844e82231eec75d8d8f042e0bdc3348ec881c700fc01e8d070a12362a01fc0cb007a00fc1a281170216038c1ad8287042609ac08881fd2caa0a22088c34518da593c15182170f763b24643866905ed038e0858d312cae20dc41a882d110a23bc61481fd01aa0db42d88d1d01c657b408e813a81c71eec69c9449089e34a201fc30b022e042c75f811106b60a1c01f8123296e4194071888505465a1c71b4123990625dc63641118216045c1a28d431a621c5cb2b96c902221fd483e8837033201fc282886f0c42535c15540e3868a21b410887fa807b04ac5dd8cb301c62c840b78345019600f4085812303fa356ca6584dd0a8620e441b969310be20b419082230c7e15c42f78d508247048c095c0cb007a07fc0ad8bfd0f762e4c095810b03fa2f3c2a1894f10660354a1c8bef17ce12045ee41fd8a8e19bc24f966f123e1f3a095c37f0255056e19f80cb007a07fc071815b160a33d413a835f03fa0dca0adc0cb01c600f40ff815b01aa50e408b810b043a09d40b7821f20ae4b9c9ed873525e636cc833857120de3f848368f8f08720f9c6d0421d96ce2d2c3dd944916b22d4422784a7167a1a842a3866f2d6d056e065803d03fe056c67a8cf1113e0354a1c8ce682b7038c18880cb007a07fc06a943902b609d436e930912e5056e5b18b67113e2d6201ec03d1966042c5dd80e3164205bc61e826903f20d1406584831ab6151c33787cf1aea1c149854123977632cc0718b211b1604446ba403d81c6048c01e80e30232032c4d3821d043e05140ad421f8a8e19bc24f87cf0de2045c08587a520c9087660a88ef03fb221441a880519bd056e1ac88ef0ca5051625b8884823309d41358af2807b07f40718311007a048c08c8c8319e238cc1ae826b14710466065863d05b2048ca56877302ce4a7408c412397262df45708be706ba164a08cc4ff02322c1413a9138823313fc08c82410de255140768f990981046608b92f30dba046483e40e38196048c071821d1b160354a1c814481c70694182861f16be056c0f9966901c61ed448884fc843b0d0409181a5043a035429094390d125124b12421d8246032c0ff8cf51caa0354a1c8e49099638da095cb9317f217345f741238246032c09583050c3e056c24f84a101da07d40f992e724b610fc6a88bc7189630cc47e8da08257048c0de81fd177632cc61e8d8b068a07e40a28d690d3e155ca1c80bf06ca32cc08b8d7502561c5c3fa965712a61a84419802b0a2a47bc430924508f21f9412985d708f907f61af81fd190633c45fc826b108e14fc71941fd86be0d041bb888323de07f4af18b7c83fb0d7c0fe881718d907f61af8377110647bc9cd886106d21eec4f981f904d6383c0989439017e33541248847032a21e42838285130505162698cb28247032c0a281231b1e321c5fe8e5506ba09ac0ad849f036f5b3c6fd4123934e06dc091414581961e2c0a281b71b1e321c5fe88ef110a20d4ae88e36836f18f416c94ad0ee65aec15281670c3209020a2c0cb024600f66438bfd1b1e09ac1ae803d19ea032c47788852d9e05146fd80a30cde127cb1092e708b5048e31e82d9295a1dcc15281670c321bc412080ed2731032e06581231b11066658282871621032e09180cb177506360cc95a3190d032e091828f1b1e0d2c0658d071ad235d488c95dd2ca1032e0db80d5024606341478d8f06a61efca719439041235fc2af8d5b0a8e490c33a8d69043a1a4c6c584b90e8a032cad541b782460634147834b1b1e30f413681f906ca1a541508d5b0a8e490c31f86631ad21ae42ab81b71a0e07f442d890b27a6087c05480a510fe240c9dc890f0dae0a34145894308ca168443188cb160106de921863f1b1e30f41b281f906a61efca71829106d253eca1c84b90e560c0cafd81b710b512e627f91d4851f048c1a5828f01aa15cc08e850a851f048c0c68353187a0a849468d5a831b048c65984b90a2e03541b6855f1ab6031c6c7818d1a0e0a1c6b4869325c235fcaf6811d0a2235d20c6c123196612e428b855f1ab6042c0638d8f051e35a4590869304ee045c4b89071244e063228bc4b9024632cc1a28c3d03f20a846ad85171a0e0a1c1b0886b05861c1429a8d8f0f7621e441985608a6b151ca56966f0f9e198c1234517824632cc25c8c3d021609b4ac98d8f0d72066428b8305164205bc838930921ad145e09184b92b26363c61e81990d7209b489f44b9824632cc6c58517061612e406a943909a512e628b8123187a09b429a8d8f0d2a12e229ac12319660c2c94e84d31b15145e0918cb30a1b042c08b90808a175d946ba4237821654f43a5855300d608dc414450992ee35d2269c5091afd044638b81112cae48d49f144c196a2132c5ac41b78f7647bc4308879036e1f7a25cc6b922d512de41a8289900a532c6f041998d2a59ea091c123033239441af8288895b48a447b4289902e38c2109c35b067e0dcc29a88848333048c0cc8bf7067e19120fec5570d3e)) (q (ReplayFast.packedGroup 6 0x59c0ff8d5b1aea150c08681fa83ff20c440b88831c6e577c71841fb8106363c6c48d750e8e3e5c49f8941106a20b443b8807223204fc3ca83152cc5079e0bc83550f7e0a441b494e30602558480f8155035a25f49bc929703d906de30680e72eda25920c3c0dd02b1059e6c588171c65053661e8c6d2a1e205a07bcd072a1e03da095d20b060e15b437c901e823f394413d8b6681ef205c698408580323fc2024c0490a3e32041378b608107205c2e38e36809330f46c48271164100fe01e8083040201246598d5b0a8600fc2cb83cd1b1e035422f8d07050e23dc1b6868904ba4b840c38d7e807f32cc01e803f0cb22cd40b6870d1a0d00fe6c58cb3007a08040428d07007e363cb3288f701aa0db46bf818704b900fe143803d04020d546b49693007e05b407b8d7e809300f4041811f14ee19640248b3504020d5447b80d506da2774353825d053a096420081a2823f020c01e811f079a0214b388167007a020c08f83cd010a0534b38820111ee03541b6825d032a061c1b6833d03ce0ddc4cc8883024a04ac8f796511c1d0536b38814c823f020c042830b023e59c40a6803d040223dc06a836d2452488412e9193030e59120a6cca1121a347208fc083010a047c1ad814d02cf205c66f414d81060dbc01e820101aa15cc12e811d032a266208fc03d04020d546508d1d0a86243418d969301aa27740b685c901ef0b74116408585ce00f2041c03d01ee053461e8cb31ab6341c14380830ce20d1c0858543010a35d418685710e0a3544154839310e222b426140859966341c01e8671050e0d841aa821d1b1e1eec08583472d2605240b688332c9a08ba041c14d01ee341c6ad8167187a06dc6c78cb3050e362434a92e11afe1eec2a1810b068e0d8401e9693029220cc41b887910de07ec16185ab010613ec08b86b92121020e51a820f1aa235d41a387f50a2202140438083023e1fcc95341b7843e00f20b3c0f7029a341c6c58509196505360b380f7007a0d540a681b70ce249043e88571021614c43829375106e21bc45f82c31a3a34c44798d10836f053407b950f007a087c0db81ff0426079a10fc3550f7e0dc42ae94ad146e199410282f101ba08ca0a6c0f70616143207bc03d029a19c407b8571022e279410f8cb31ab635d46a8810b0726421210fc14d007a03dc18687050ce215c41108cc919be32fcae8810d043d08860a6803d02160cf4338830d032214c428d870506d24dd441b886f055605b411880b1016a03741df8158843f0e4c2ec883681ef00f40a680f7187a32cc6ad81331b1e35a42a1803326e903de10f835f03fe0884475888301ee3352110c35f03fe0d7cb95888323de4dec4868dd4843f053401e822106ba087c0998cf4844300f40998c86843f053410e890d1bf50876099803c829b053410e8d89187a32cc6ad854302161a541b287bb2e1220cc8f792451ad2155c20d8485124611d43f2887b017e1324a1c8d7e843b05341af81e706be07fc1398213083a3352109c27306be0cf44fe8507108d084635c854083ff07fc62941e79bea2434677414d829a079cac98d8e83cf564c0dbcdfb19ea321c0db8e50829b05346c78d8b1b1230f46598d5b1ad21a5c2a19375106649140f38d7f287202fc6ba8a791245079e2a19375106649142a9806b2a96248a0a6c1e7029a37d462982730cd905361088c15121a0c6c0a6421182ce0d7448641ff921a30520f3ce4d1bee33c464181b786ba09cc51d416799be30540adc35d102d0536b648c6c819709cc12540ab86be227c40b8e2a807b032c055803d028b0d4cab74113a9c650e406e80d52c0502ae089803d01962eec0a2872b295602ac4ca865d0cd22e9c1a08bfd17ce574441988c503322fbc258876102ce182452887ad09f60c1c3fa8bc7010e2b820a2c11317ce044c065803d177602245fe812386be205a089c1450196048c01e8995015652ac0a68d5b1a3a3784089833f2ba220cc41a88c5110a066447783731bd6314c13a84b101aa219c59e414d828a032c091803d21da146ca55863f06a6056c1b1814d1aea279ca628c6d036e2d420a6c0ad0696056c1b1803d21da14c4086814d106623140cc834b015a032c01e90ed0a6204340a68837105a146c28e94ab0cd2197439581e709621d840b386090f5a1eac18384fb2eca047427c96ff07da07fc6a885ef164107feb6785210231079e065803d21da146ca55863f06a635fc4f394c518ee2d640dbc0d506da0c1c5c581590c020a540b341998aaa079a0adc7bb019600f4a55863f0156341c69895d113ce02b441c883d185222ac6948557087a146468884b116d6059a0a2c0cb024600f48768531295618fc4ca80ab1bf638dc6a380ad069604340a6883910be363ca00815a8247048c065803d0112363c6ad8d8b028a341c1b187472baa532a0a2c123019600f40448d8f1ab60514a1c80d51ad2532c0198c3c828b048c065803d0f7e0d4ca7181f71ab613740448d8f1afe362c3a2834b299620cc41c883723de217c40388d32b4e1a2461e80d528162c843ca85f10bf6354425086eb0c7e08840e68222811311dc044412382460d7c19f814506ed048e01e833f0196048c04496711c6e351c0db826b02b7321c06a836d2eca04ae08e81252bda3922044c353253e14ac3548088824700f419f80cb06d211dc6fd8e37015a) (q (ReplayFast.packedGroup 6 0x14e444288d7073a0a5214ec2890a721ce46488c8912be319214ac83118450a2e017828b046a022427a8c8f185a27dc632428b805e0a2c39c828f80be3242145c02f05130664b9184ee833314e442c85630a9e31a2017c199005d094642b82a702c6108c109c1272b510666033821306a64a340cc421384a20664109823b81720d44a56929f0bc629a2109c2510a720d74109823b2db20a22143c54f14f5094612883410a720d7447883410a720d7400e835d0a9a205c701425183320d7400f929f0d5252b43b881650e7a127c1a08251135d08ee1a0853906ba23c20ccc3410a720d7402f8817003a153c706402f805e066209cc35306e21cac11d8138805f019c1c6802e848f02e42d6415b81120d4c39581398fa24a7c94681388113265404440518a921bf2017c02f02b60d4412383710f82014494f94ad0bc60a1c2ff94ad0e7a4a7c2f180b906a208d43b886672af20c3c1ae828b04e60e644c48883110a043443a93911a6a2d54142938e8517205c71c428786ba39641398989021a38fa028c21307ee02e414380510a6e0d74145827307322624445810d118224ac1be8e02851b53f40e2428b851609bc5ad802316250a2e1ae898924de043444588c1125638b2143c3070489014629b835d051609cc1cc89891092222c086863f11820df414380511b510a2e4a8868907ee0d74145826f102e34cc5a9817912b90a2e1fb835d1312174c9378103021a1c144418d330ada218443a8b53032e093412580bf064215cc08e81c482b7091c0ad42718a9e38520adc53906ba084c138854f02b60a2670393ad17b10a1e4a88767093a13ec27982870ae604bc1c5845b074605a421282430416117455186b6850f127406889530716288a138c3410a720d7424c929304d609cc5f4421386ba084c2a78a6c842722a41a085391c76084c705426986a24df41018673036e127c81580b915ce197c3b7855d06e20f444b790e1046e254c1f784f2848f00bc0f38246849315342a78e12848f0d7415a854f102e382211ac37128722a9c4ab877b02620bfc18083bc83cf127c17b86150cd61bc20ccc1e7033108962a3867b2485079e0f394a100cd07fe33881b706a602e490b876f093e4df48158ae72af216b439382bf040a0ebc535860b0449079e0f3806706ba06cc602826b0dea39020f3c551068208d40ff835d17c209ac0f342358366019a0ccc06700be06641ae8235048e0d7412482731c4a38f412cc54f093109261a0853906f22624445810d118238f41be8e0c848f0d44339849f26fa0814bb086bd0bb61bc211bc96f02d213e42598952846b0d0429c8a5b003908b61a085510f365d82112ca610add07fe34f8906836b0c1c0c095f683330d04033819903fe06d4603849917d906d6483869f17c612645ec419986ba09ac4c4810506ba09ac4c4810d03323904477888b118224ac1ae826b1312043429c8885106a5c3c0528035110621848f781f914221ce47218d371c1a1ee490688490a9e21e42d186f70c8e295c94a419991de222c460888323de4dec0cc81b51c4d088e08383f2844324ac46a88d723de20d40ab8a9723c508765c197371709084e24589ee83ff154459541fb8a6e4eb45c641e78a7226da0dac1b31c5215443018e0a8367151c876419991de222c46085372971008e2a680228323127c05c8673137e1dba07ec1a506ce0c143b4968f2d864fec9fb969d0662033c06980fd0c36214c014414d8a8a211a099c6ad0ddd04ae24f969481ef3eec7e640abaa3e43e2042c091011a00a201fc58b232100f601e94a1007d020ea0a873714d21beca77403f807a0d543df803f0106080447b80d506da2774a86884304ba555405a81510bce069c03b8a2d0d76119c28d971e810702ac01e803f010655fc31b812b026603dc024814d2bc202140cb9591223a4f74ad941678332231cb0b40ab825600f401f80830c6e4c4c0d981032afe04cc07b8049029a540c0554133aafe08d2055cb21167a10b45b3408582ce2c82041c12b007a00fc1aa87bf2b86020c3388133061a06449eb851d0a3606dc042830f036a02ac0f381fb065e08cc0588169020205444a980eb01ce1bb437883c70bb618aa0fdc963030e080c0b441e78f0613fc0fd8d39230e4b7c6a141878202254c0ac40ab858e4a841178231065e061a042c1b729c6080c04280aa836f02d4a7b40ab84060da428d851d077e2aa40688158810b0da41638231016a0efc042408382560124041830f015603dc0f381fb2246156c92593f3036653fc03b84f9001a3ed407d877c815700fc11a803c810704ac024803f007a570c1aa87bf05220da4ab0838101061c9c0558a5f287204c407082f9058256d2055c4ff0156462408682c1212502ae6ba8e37015638ca041c03d007e570c148835506d255841c087bf29c6080c09580490fa21f4c112851d0a3614c48a182d10206020c0db82e905d64284ae290af22de455427c916b031a134472241b786d22a940e0933b008606da041cb2116ce0d7c04141fb8f06591427f9186810b0a4416081152182021417a40f981f20bd20f3c14d01ee065c5908a3d16a106de1df82fe82cf205c5a8412b807a00fc0bc81670e560c1ca9c812a82cf00f401f817906aa570c0b38671061a52a4abc94b30e4e55840db80e882cf00fc01e8179046a079c07b814d2bc2) (ReplayFast.packedGroup 6 0x25bc26d8505088202440774213840e090a0dbc57f0af61e220bed0270de1058e31181f48273301c6028ab517d9044e1118e4281eb38344028be4817f3e641c495312c6102a637686ef0c120592052cd6d1ade35944f88bb481131a9407486150de1014e49f937a805f2f0458d8d7a804f14dc09c83c8804b00bc02980271816009404481b301490226620808918864efc61c40898a72022462282250aa22dcc61c8b0d0ac502262a38c41187e0dc42ae808916e602fc05c867b2af230e427f8ae9086a091c08685f7211d022661f8539186e0a2461c4025804a30d2013c02700a600bc6058089014b30dc621854f0149009e029802f1816009c0548c3b0a7231142a8972911ae22f40528c4306a619bc4ea87052b9630e2054c0f50152310a07ac55b0a72127c62287bf06a606cc337854713aa310439787272836307c1b482912872044c52f8015019a03d40db83c5046d02a66228551014b126461c4083835a05d2029c1630aba0dc4052802f045a084c65a80a90a72086c65b8cad09160df40298afb0172087c1aa92170cf608c40be8082843f32dc65c93bf195d086e054821f03ff32e4656854f033102a665a822d171209b411d8cb7195a122c34b85390ace02a446b88db0c7e20d440497130db6028c10d85f503fe1a8a11dcb89045a32b44f48cb909ea564c9468cb1192a52b419d8caf024a1cf41719118842700bc0528213045b00946554213814a00bc0b18cad0a9e04440cc8cb883ff12746544199893232ba0b1c0a5005e32ec656855126f625144608603195d057e10d8b8682b746ac8e8910920ba46ea09fc07505fa53ba082d4fb12c102960cc802f014902fe00f82690475029605280bf0476019a05fc06701121dbc13481830e7e14e4254854f0ac6235446b88c5106a07fc3ba8d0b1af60a2c6c240a580ce056c05280bf0aba0a9c11a829106e21f0412c83530a8e215c116821302c502fe0338089046a13fcb448539093e12a42a7856311ae20d48f8911902962edc6bd80a328e618fc083821b08b644e486983011dc902a6245869704da1b62052c06702b60a8429c855d06e21f0412c83530a8e0a942a7856311aa235c43a88c5106a02fc05280a904a22efa05fcb9d100a340a054c54f0ac6236441688d7117a20d446a924510c20d840528bbd176e122c34b810d22320f8c09f813b062e00b408e8573017e11e423d824f04a614543ed83db097d02961b0854f0ac6236440388d7106a235443081f906965c4c4028149015202946bb8d79020a122c34b826d0db2092c31f864b0c8627540af87050e861e42152c53906e21f046808d65176a0d8440281f9069620cc41a976511ae04742b181630a26229a12cc5392d1209646c98d6f1af60fd41be4259872a09642a789e909322eda150c1bb02b602241508d6f1af65a242a782a387ea180a150c53900ce127c1ca854f0ac6126446a88d71a0635e45db8861106a47c41b081f923fe528c8fb9473020a042405287070e1e191c083815f149e4452147c2cb2231056e0ad828f09ea0a842a685392e52235c41a91f115260a8c6bd880517810a8e24c8069176d0a866b38d811b0a27a45dc429581da58ca12ccd6b04b235da147c1e700cd0a2e25381250e961352144ca8b10090a1e24d89ba84cb14148b2425186c21d2c09282df09aa0a14252952283ff35e4a5e8d96833300bc0cc81ff00ce153c29c856311aa235c8f7883526f635f44028225178507fe0cc802f03fd08b629695f48447201460341ff8a7224042a78d9b093235f20ccc02f0446019c2a390ed1ae20d942a880670a8e0d4c3df85390ac6235446b91ef106a35b40cc8d65149a569c0ff849f0cde20140898bda844700bc6b885511ade12646b2422197c2506c5d0419986ca2c246b5402f805e06641108c170a72303c229837c8443066401780670442306402f8c1d0222306c9df8c108443019c0f38341033200bc033849f183a154448386890446088460d42238cde151c3738c11022e1f3c3d1887c84431264608419986ba14e41a088f106ba00bc40b8cd0822352b42a3849f022226b433786fb0e6e272c37840f5817219ccb80876e805f00bc07a819900cd08760689640833314e41a08199043a088413288d711c220d4446814b1062028c111867b051e060c11842238a8e02241a9855d0f8209442628b70844308740cc853904ca235c470883523e222348f1883128da153c11083f3294a228c0838c2507722de2110c10d18e508760cc822100be31fa0ccc199071a066411a8223043a52948f88294843b066411a8341184a087462e4223833208d41a08c2f18ce08761ad828683330664112805f19264efc63a419983321efc1a987d50cc60a24b8894388333087402f8c930a7231a40cc854f0273235c451883523e2088a07ac067005e0a2c07a822d027231ec49588d7106a18ca09cc13904ca235c41a91e328da0a3c1fb810d18de31cc4938b78851f0a3c150892a851f283440b8c6a84cb14e42b1892b0a9e317a116c0f50112079c1248c8f093231c207ac0f50332235446b91ef106a478c132946c81eb0a3c0d9819911ae20d48f1810d068214e463a8c7301ea05cc116810716f10a8614a88e1106a223415091e2853b08ac1d0816a851700bc145829d046a14e427a8c8918ca30b4422837c854304344188c24852b))))) (q (q (q (ReplayFast.packedGroup 6 0xaa419482628553007c0d9829f004a089403b88990b0a589c094838b06da0354109896f052a49643d984fb268a0aa2155d6890556235c2b1850f0aa2153c16d83fb1c190aae41a91f1223247dc6bd805f1c850aa614f802501aa007c1b6960f01de0ccc23f856711ae0aac21982a885573b9486e8654855320d4b449391223236e2143c83500de5a2488c4225853e009406a836d05520a1c11242a9853e4cd40124287853e00941b680d5025204bc1c5821312de007c39681b3053e0094b0780c506660a5405f80ef00de11fcb4483f50acd099e13382871132003498982a7a04e0b3a152d6f72a650a862ed899d262a15d435987af0812100c2b4428ba5421812037c06f168d0a26b1c963c850f183c98a85e104cd013e02782d08447353c02f8dbe8437063c1684155893a188c049948708c504e6110926b0599044e26f8158803f007c03340f586da0804a69835108d623ea052d15d2c5240ea02ec1550281007e00f854d098e02940a285390ac6236441688d723e220d446a91ef09fe0a7c01280d51456017448a94b701ea1cf48c482eb04c21a2444981390226041c10d40f5803e029424f829f004a03541b680f5023a049c096838b12d90176052849f053e009448a80d5296e007c26387830a9a13fc29c904b1ed647148ec856311aa0174127822308ca494443d8079099a42d207ac4c705fe4d8407a427d84fa3f52123c49b157a05941438a40845b011488541e38862582a057c20904c5029614f802501aa0a7c01280a5003e131c057857304ca05043c180f5898e13fc07a414186025812057c29f004a0db400f84c7014a055411089c9023a13fc515814125424a7ca56813f12561ac439e950b11aa1e1446286fb2922019c82591bb00c24a7c3578f6d2b1e08e421581e306a648bc05791d3238a093cba68e0683c710ac82591bb00c24a7c3578f6d2b1e06f41b6823906720b34168928d04aa078c057912f049e5d5c95d4155834a4c0c0968301024e081c12380288283007c26384ff1eda0a7c012836d0442563c033801f098e13fc14f80250a9a055429c81410ac613fc132824f00b9029614f802501aa02942b994ad26620a7c012929f0d5e007c26382690d621f04ac7836d24b20974194963d130208b403340a5853e009406a8067053e0094145801f098e099414482530282029207ad0b5237613448ec40a58a9a131c27f892b216a46ec12788d511ae134405291ef106a5c6c07a428b80ce0a2400f84c7053e00941b6825302820a2c194825d04c601dc2f3960b220e049c1c5821301de0efc14a874100860314167428b853e009400f84c7051208b20a0c49d0a060502116c25306da13fc1168f6d02820a44096812716da0e2c10380ef077e0a543a08043018a0b42144c01f098e0a7c01284ff02aa019a116c30f044905561a987bf098e0db411c85470faa1f4c33182650e4e05548dd85c5051257fc0ac90b509a2476422b822c851346ec8258443088e1104baa9011049e025c9a1426986660a442e44259962e5744596424782fe58dc21b423b8352184c0f94225939258f4110c33313d9086e29c87cb06260d343f0813880df2d5c5a9892715b9017646b883511aa47bc54180f50a662014110401f80ce0a7c012801f01aa245424f805d043614e4a5b823b0a9e5a242b188d7106a052c05180ef09fe412c8e2824f00de091a10dc49f06a619bcaf9872f0e4e068447a82610dd617840aa405d81aa0db4af69439025e04a41c5821301de25bc047804500860c3c21b960a803f019c10d805d003e0a7c0128253044a0964132c0d506da4d84290825d2452489c2f2857884b3050406a824f0475091e11d822324a1050606a836d047203ac076849d075646ec123904b202245947ea857d0b0a050431291d30f0e4742129c0d506da08041a888fb0172543442142258436007c27f421f80f2050e9b082fd0a4103160a096268057127429284df08b2039c0a084130b5e19fa00fc29f004a03541b6801f2bda50e409781290716084c4b7802b04a2050c112842b01aa0db411c80ed093a099482590111faa025c02a80c5015e20940a0881d0eba474a0a1c29f004a007c1c582510426138c0a18ac5043d0946100835128a5087e1c585050746021422d96130825050e00f849d0a090176033821b053e009402e85390b1a050c06a8573295a0f4c94f86af0472087c123824fa09646ec23491c4848f10ac82591bb00c202be07580ed202245947ea8097005a0314412881d015e1d7410a91d32c36442210fc29f004a017427f41439c2a359c708891317b5017606a8573295a0f4c94f86af06da08e400f83d1025e04a421585990716084c4b7802b074e0624a56857309ca25548259011235644240308097018a209491f881d073601740578143109d086e033821b06a60a7c01280d50a8e0e34921823b0fa613fc331904b02aa088c10f91c48477359c02f8e16843f03ac10f423781de011c22c422d8bd6148209fc079027d086e1a987bf053e009400f854724861f4c331821b02a9087e24e85052096404404b821e84370db406a801f2bda04a4097838b042625bca1c821b2096404404b821f044b2b141879188844711b423491d50bca46ea10fd04b0b8a08e4076849d08920d5c7ea884f2376015441383c084370db406a801f2bda04a4097838b0426) (ReplayFast.packedGroup 6 0x2dc0228043052a0b3c21b866b0e4a2462037c05d003e00ac29c849f053e009406a891506da1874048808d04ce01bc18181132b2e078c1998329066e02a406282610dd64d84529840f05a21144221810301f614bc2a5807f2506158a062c29f004a044c054861d07aa0bf412a824f038d02a63d0829b048d01be14f802500ba007c015861d093e035448a836d01b604e447b95970d4e039c14e87ac80bb00ac24f829f004a035448a801f296e03bc05b826700de13f41d580a90606031481397570446074402e40c5853e009400f802b093e02a406a80ef016e099c03783ab122a52dc27e878b053e1bc406293b127c2056a0bbc3df2371044e39687250f4a068437740a9853e009400f802b00de127c06a80ef016e24541b680a9027223dc0bb86150dbe0ebc145811282ef0a7c012802b01aa127c05480ef016e099c00f806f09fa1ed2054c29f004a00ac24f801f0e5a1c940d080a880df127c06a80ef016e099c48a836d0c3a036c0bb830300de106420b8ee508aa4d14375825d05fa0ccc194818880df0c0c30e87a1048e4a6c14d953508aa148c037841282ef035406d861d093e03bc05b8267122a0db409c825d26c2104c22a857082730ccc1949539051257e4772811281b71c9412340c5860606a415f818f036e1eaa037d5fd0d7501765858177166d00be28e8528805700aca56829f004a03542b9836d003e54ac94f83312b2613d44e492a12ae649640d982532e861cb403a82692c1e0ca4b1e82d10f423b9406d85830236475c037402b853e009400f802b052200bc971814f00b900be00f829f004a00ac1e183030e720b940d9802f018a04e427e86290e5a273209cc0d506060b9424e8139037a10348c441bd81aa03bc0e880b701661e741df8b488273546c96680ee818b007c0d9829f004a00ac172873906da00bc1e1829106064f1c92880d51e56450c1ff813909fa273497b872d018a163c16281a901ce0a5404a4139893a036c03181a881b712747728413009f039c3a0402f938601bc301968907e900ae015801f009e1ea4017829f004a094c18381b3027206f40e680d504ca036c0e7805703a309f48b241cf81aa0db4290825d0bb6082435940db81b64594884824f042a2b6a0e6c36d055a0adc77285b52a364b3c0e641bd81aa127498a88f704c20ccc19485e124fa22640c4d31305a104e606a836d2bda583c93d820928ba1482027c02f053e009400f802b04a60c1c02787ab027206dc2ba80d511ee0984199832926460034989821a82731eac06a83070f160db414f84b12bda099c46e876b2c1e496419983290af2051c0c483a70236056a027c02f053e009400f802b04a6035418381b306da013c27e849d02724d140de80e72b2e565420282090af6073633f845a837b03bc20980a31dca036c0d4c1a9148656fa0d4d167039e3eaa06dc53901b504e624e825301aa0db4290825d041204e4073840508b6489c33f413981aa094c29c80ef0236028c06dc06f13865a24544814a809f0a7c012825301aa007c18381b306da08e4af6812f0252099c46e84fb023a583c1c58333065208240a380ef027211fc88385e70ace15ec46b88d90cfe20d441680db1dca013a06dc43304b204f406d81d123b646b48ee859f2025036e8aa903b2002036c8b54147808a5b9209cc53901de11fc2b388d7106a046c12c9689029210cc0819514823756ec55696b522cd00be14f8025003e00ac129830703660db43d382bb057e0ac43d292cf2c4e47448e991652212085c36781cd15c500ae14f802504a60a7c012802b003e046c3118611005e13f409c87af0f12051c0ed95390959051e91485208273007c31184fd0c360a7c01280d5037a06cc215836d0e4a031405f826500ae076c09c88e3109e459488491d307f246aa09cc1bd085602dc09c402f803e186c308829f004a03540d981bd08560db425895ed025e04a41338579071605fc562891908fe159c09c88d70f4620d4167810323c60b6c8ff802e82734594884904b23a6404410c85a6823700ac14f802501aa007c29c836d044a099c0d487b50f5a13f439e809308c608ec0fa81f3014602cc3c48001032a069c01486ff0272056408d854b0206158c46b8835028d04e6051849d053e009406a836d023a054c09c84450676104c1d981ed0a9a135c91d972883db226c2a89417285634fa0d4c22503661cb439280c503da06a42bc878901d21ecc27e8093034e1f1423181f501660b142e541ed83e607b407680e701265c02133c0d506da57b4097812912de0e2c1094225811e123205fc26104ba176c2bc402b853e0094129801f03660a7c012836d01aa089414381592bda146c01582a104ce0ccc19482a480570a7c01280d506da007c112828702b2152c28d95ed036614e43da87ad09fa06dc2b188d7017e4d142f5802b11323b9498982ce850f0a1c15489c925420a9a154c0d506da04bc094838b042625bcb058333065258e2143c7b50f5a13940db89c90515089600f82250f464622112c29f004a03541b6822502b2152c28d95ed003e1cb43928705036614e42b188d7050e0e4405f9345005613f451387b2850f14e415540bf853e009412e8333065202fc1434225853e009400f872d01aa0db411280771132179c15489c924d6063c21b826285530a7c012822500ee22642f380d506da)) (q (ReplayFast.packedGroup 6 0x15440128067004e031c1a582a30a7201142b188e1111a2e0465740c78a7201141c38b88816700940338045003a33f40138b9b1976011400e8cfb0312336a038c1c70296241a022c071008a007429c84b5106a221446b85630a9e34bc408801d05b501c62a894c0808b14e401284b5106a235c2b1837f003a0112019c20106ce20fc0d0820106ce20fc31781b10532089c1174025804a01c401996870ffe2212019c0710aa200cc01284b5106a235c3018c3880e300cc012801d18d212d42a7883511ae01c2019c0b3004a154438e860306ca14e449480331ac902ce00e8025096a20d444288d70d3a35f416d8602806700cc25a40718c0631d2034c76902bd0076034801d296e0092034c01f00d2007466b854f021e059467c4069821e03f400e853902224bbc09c806901660df449388e100e22e1a059c147016501a606380fd021e007429c811102720354a1c818f2e52235c8f88069034e10ec5c74139803a2e640ad8cd88223019c063808d003a043c29c80fd06de02e410080d50ae6044409c847f0916124c0778cbd08c60214093960e827300741b7806701aa15cc100825d00ee04e4b0581550a9a153c64d8cd304ce05ec4ae415581aa15cc100836f04ba00741a1813908761594470888d2b0e327209cc0d505d22194b9786b4822314e466c837d0682238444686b52b0e2c1c50f8ca4821f03f400e810f19ae153c06fc5390ac6235c41a80de821f031c033802701fa007408781a7091609e451e8cd0821f019c013801d2e2e09e42b388d7106a57445c740fd803a07fc00e8cb5018e019c0138cad1712122c2b388d7106a201465740c7803a0092059c1fb19b1007600e806703ce019c29c84b5107a24e405989292d420c6cb49816d018e05c4a39863f042e03f4ba28be881fb14e4b5084b5107a24e4a3986d11121031e059853912520d7425a8835110a20444e28067003a03f408780c71c960dfc6a4410f89ea31e207ec4b5106a2214059881111ae14e4033801d0d6a0df408780c7169e03f4696410f8a7202cc494801d2b2629fa059c4b5106a235c4e28539003a02cc27a8d80816700741be84f51acd0076033801d033214e408781111c4202cc25a410f803a14e4087806703320a7c10a84b52d4220d413c88d706fa2f82087c01d096a20d446b85390ac6153c6b6401d83320a7c0338111042a00740aa94c10a9e381a00ec067022207f4448801d027214e444b401d867a043c38b801d0a1e28cc46188bd0e9e2484369879683fb019c08881fd1122122c0aa8d64842b04441aa80b90cf6485c90c90eb282a1adca7786fb0e6e16fc11841fd82aa35da00ec533067a180c00e88d7063621b4b564199833214dc0b881fd042a091c94e893d1a69091e0fe8249298108560b88d7883fb59740ccc539048e06644e281fd253a0852123c0d50ae6088e08e806a842b14e449494c10a9e29fa0fec27129810666a60854f1add063e00f8b91124e334a0b2c49919c1057e1b5873b04ae0e3ca9586a50c3e549c0d1406381c2018a044c16501121bb203ac0752959055e3b295d682971b2c2704027817219ec1aa9218804727142a68067004a00ac06a801f0046088c2ae86ad03be15cc48e8ab90a42047439e8195029614dc2b188d510ea0b8464a8027170d052e65c942b1949008e03389c5004a007c2a6814b03fa055c0cc8067138a00940a581fd0056007c55c81570a6e15342b188d723e21f2c31f883501aa0db4046849f098e008ca5180a301de116c9d981f525ce056403183bf02bd055e65c805f19f9052e03389c5004a00ac24f814b0a9a14dc2b188d723e223548f787c7003e2ae40ab87cb0c7e1bb434480271976234c65b414b842a019c4e280250056007c06a849f197632e45c48cb70cde24ac29c834b11aa235c8f7883511a6052c34480a3031e148210ac067138a0094015801f01aa127c2a684c7125614e41a0805f11ae228c5cd8cfd106a19bc0a580a3042a03bc22d92e700c5088e0888066805703541b6849f11f6080405c876f0446287c355802b04b908ee24a82f6846f2b2c11842238ce61dbc09580b92059086e2f886d484131f041b781cf2aaa140417d8677065a4802067c757019d032e1ae80ca836714f425741afab2606ba069c3050365013e069804e83eb010414a41458a7e572a088c145022104ae0c8812a83db0cf4a5840a78a7a029a0e7c0b504a107360128c14838f14e41a441bdadae08647f941b7a2ea461425e907c83670dbc3b4956c827304e45f441a7972a122c5c6418f8dd6116c99980ee82af2e6c5c48157172d062629c815b84f2203a0aad657106a235c54387cc828f0d6c64d413989162f62089c46f085d03ee2149542819f28949a340c58652550203ec7c106de55541a889a906a2080405c808d04a208cc54d807d005102ce41a854f256102a63b4832281031274040408d840e033c21280b3014101f606985ce80bb2a9402e889480df149428d80b7046d01764cb8aa4809f022c0d3807c808b15444cf402b920a03ba00fc067003e0a7c012802b01aa011430f830717160894133804f09fa1ed439687250af2068447b404f860e187c24f809303e650ec0aa95da808b00ac24f829f004a035448a801f06da017403780450606044cacb83330652051c04a9313009e0b42022c045012a4c4cb7795cc808b) (q (ReplayFast.packedGroup 6 0xdec441886110ea205c18b82710626065c146405985120a5413c8264807f003ca56803f061e0164272918880b30dc4af680d50092450a01fc03d001e52b494f85e306e21f042ad8059015a57b406880cd01aa0374072809f04b6517c98f857d0c72041422d845d10e6147408481eb007e5bd415985df030d04262f1830b12c20e5c1e288d109e104161d990b7231a3f6418582af026a4252056c03d001e52b427280ad020a06ec00794ad0252053c0978059253e0dc41c585e308c629cc185945f0afa18ec3128961072d041601e800f295a13942768129029e04bc02c8771253e0cc4082838b08c6099c1d3884f02b60b6c0c8891b021d041601e80ad87661a0c8e94059807a003ca5683710ab601fc07080e7011e05640b4805904ce081c1d9868304ba212c8c6405986e2056408e94ad253e06ec02c82430416517a02cc3b30d0601648b4904f226608f41c9400f801e52b202cc82f015a0162007c00f253d02b62a18099015a03f455d832e80b30e1c1a4859b05bd003e1b8855b00b2056427283d309ea1ab435281bb07a2003c185830f0c3206040f780ed0126066c0769755049e052a007c6a507a21ab40dd83710ab601640ac84e909ca0f4c09787c1007a041407680e70336003c20786f10b7616dc4c88389258206dc138400fa63a186430b845b012a003c07d41058d4a0f4435681bb06e2156c02c815909ca0f4c0bf80eb033610440828619078e04248e2419b8b6616e4378417f8d4a0f4435681bb06e2156c02c815909ca0f4c01e817f0b6617042dc8f9903e219841448287052a0e742a28071228e066c424417f8d5a06ec07784a10dc604167d181f31f32096202cc4f506e2156c06880d501c2041447c95af295a1dc40bf929f0d4a0f4402c86170b660f1c16985a8820b0dc42ad80d501a223e407084f5048253bc35282ad03e6041418542ad861e3e641448271073a205a120c3710ab6035406888f9029e038427a803d02fe07cc7cc8289050e0e74002863f048105fe06a81bb029e038406680d106160c3c1e681ef055a0af40bf93ef00510f36187861907a21a9494f43c9856a0aac2cd82b6820b544408281ee864f1e0c01190b881b30d4419c85cb01b202d419343c1a3fe0f021e3c2db022209644ff8344842f08543268216878b1e7c1f843c395525a42193c3272b590f064a78386803b0074aa6418d803a0632024c01d0091047e00e811e8233007408c403d803a00f21dec01d09b90ee600e85a48007007400143b3803a54b21d0c01d2ce10e7600e950e8737007424b4395803a34e21c9c01d16f90e4600e8c84871f0074727438d803a394a1c3c01d1bf10df600e8dd486d700746fb4355803a38aa1a9c01d18510d2e00e8ca08693007468e4345803a344219fc01d1a0d0cf600e8d42865f00746a2432d803a351a192c01d1b690c6600e8de0862f00746984315803a35d2189c01d18d90c3600e8e32860b007471a42ff803a38da17ac01d17dd0bc600e8dba85d700746bf42e7803a391a171c01d1c890b8600e8e4885bf00746ad42db803a354216cc01d1b110b5e00e8d8a859b00745c942cb803a3322163c01d19bd0b1600e8cb28587007467742c1803a33c215fc01d19e50aee00e8cf4856f00745d342b5803a2fea158c01d17b90aae00e8bba855300745fb42a3803a2f9a150c01d17f10a7600e896a853700745824299803a2bca14ac01d15c10a2e00e8b10851300745904287803a2d9213ec01d16cd09c600e8b5084d3007459e4265803a2d8212cc01d1661095e00e8b6284a7007470e4251803a3862124c01d1c09091e00e8d68844f00745a54217803a314a10ac01d190107fe00e8c6083fb007461e41fb803a320a0f3c01d1c61071e00e8e4c834f007466a4199803a386a0c8c01d1b89063e00e8d8e83130074728417b803a37ea0b9c01d1cad05c600e8e5482cb0074643415f803a2ff20adc01d1b81055600e8dc6829700746d54149803a29720a3c01d1b4104e600e8dc28257007465f4111803a312a087c01d178d0426a08917480770d7c01d40fd803a363207bc7772aed03a60d0857904c5037e3e187c501d1031e1a0936b2ba102de0cb911a81670c947f3407192d2085c10c8fec80cf0074af78bfc80bf007401e8cf316ca064409586dd17f5011607b804523860f948d4404587d2468201fc01d0d0e00fa013c01d17765ae465940258aaa4f02011c01d2b79007e70f801d803e019c013849f004a035402f834f003a008c13380b701de07d431f8172804700742a8805f0932009c011804519b9007602f802501aa019c013849f0046011400e8ced1976099c1bf80b7194e03bc1ad94310c7e07d202fc027004a019c01580d5093e008c29c8045003a01c402f826706fe02dc07781f50cde32e497797671949017e011805f196101c606a849f19fa33b43378267016e07d4077402781661544013834f008a0a8c67080b30aa2009c1a78025018e037c1bf80710a7201146568c9509162ada06fc539008a03f2063c0b30aa2009c1a782a30a72019c2158045004a24ac0b988d511ae193c324864123de20d48f880c70292528c8fb88fb02121a2448387dd11a627843a9874d122d02ce022801d004e0d3c66d854f05463392013c0b30aa2011401380df1969009e0598539008a009c18c8cb881fb282465840278166) (ReplayFast.packedGroup 6 0x8044ba85e700b21afc025922701be227406541ef80b2246c10d8058809703540f7822f047a093402582b706b6205c151424d80b2151411e822f03de093415b834b021624a413f831b0c7e1934b49834902da5d12126c0590a8a07bc1ad893d0483205c163422f81aa15cc02c81ef045e0d0c08e823d2eca0a8a11ec059123607ba117c0d50ae60db41008a1f12ea4964a5641f3ad420b2a0f7c05903de0b7c0f982278556086e327820b84fe080e086831483e701f416281f1ad0a0c520f7c059048e0354326828304fe0aac0858201058a277c0254059807a03f402c81ef068203542b9811d2eca0c120f7c03d01fa05cc129883b2c85016601e80fd07220d7402c81ed818e0c120f5c14f01c242b20f2c03d01fa0e4402ac35d00a906660cc81ff04e60d742e8824883ab021c2fc81d483470f747e9417787d205da0adc00302b501ee0d183eb073e01ea0e2c2c90caa0c3a0b3c33f031e059c18a41b784fa0a2414385450b8d069699e926c83470fac0d183e507ae3f220d1cfbd07be46620ced1df23ba1b348e7418d803a1ae48e74181840602c405084270cf905fe1a08a3e828b4d7c3888933117e05120a6c03d071d05261af956a828f220c2f4837a817f02fc15582730725046e06080ed22ad042617580cb858a160418a4097ab2600b2041c6f311da1d6a030c32f01fa0d6c02ac8170609012e2b983710f820804900960f24160b741104031859a057c17a9665056d00b601e80030d7e00b40c686b900aa45ac0418109023612248e7804b0c7e1124226844100b20674a3991c1126a202410d91b1006247748ea83e709b229547ed405981fa09cc1c8404ba2d6477cba286cf23ba07948c7402d8d7e00f4025800304720db406a80590d12489c91480970402097448c925b028e00b425180cb236e412403080fd04a605cc1a084712c49018635f84a3019647240a4864d05bd00b610780030d7e10ac05c974501ae49f40a6904d237a404c7eb80610059052635f84a30196472432682cb104605ea0a3d25b00061afc0a397450946032c8ae414781ae49f40a54097809600f435f8059244e48bc0bf80970256193c4d1412b8346057a04bc2c52d8e0aaa02cc03d0096000c47d85210256496c29088fb0d7e00f40bf814922d6470404b837f034a051c02c83b504f60baa04bc17f0a8a06040d182790c9e025c369819c83470b3441182aa833b473ca3991df126a112440491b107b21b52025c03d00961a240c688fb029104ae35f812a829305240bf418182be063c4f1832c82ff03f412982b5150205ca0a4c545028e1a4c0af8913031d051e2a2824712260ac2025c04b00a501568b580bf00a9046e35f86b9048e007c2a081fe81071afc25180cb239d01561c9815f0a820aaa029c6bf007a1ae408480530602463a01cc30105220da41a880392ac2557c392816b01060052029c6bf0d7245ac05f810900aa05e40298273073a07fc0b2839112924e72029c0fd031e091c0fe947100a502fe136827903f9012e01e80d5009623ec8b5826100aa09e413b80fd031e091c0a485e9034a47bcb28833e809700f435f800306da03549139229028e0154917804b04aa15e405f83570bc605fc076811b029605240a682790646025a0bfc17f04f203f4123864f091247220bfd1692d7e459a025c6bf00060db406a92272452051c02a804b0d7e489c91480d506da09740d1863901ce028406b803d245e000c0bf9315029217e49f3417f81da039c06a836d007a023c4b780630b221224123891b04a5012e06a836d04ba496c35f9227007a000c9148147245e012c2f893152606015404b827906820e847d5915506f20f7c9c9409781fa063c123833f069e193c244836309ee1b5202ac15f05560ac41a08a168097496c06a823900061afc02580ef094610ac0a5814d1fae476c809904d00aa0864016c02d24c6025c4ad881a829b1b3c8df86cf07c23f620a5cfab22aa0f848b341498d7e0a24113827d00b21072025c04b0865051e10083511232210c12e822f01d6039c05c926524fa0672095c3b30d06128c06591c8821301248b540cb8912123c1be40c385023e9a060cfa722a20f848af4003807a0644018800302220db406a80c1021e080412e819505b6151406181550ae604740658345113a287c095825904f65a82065c83113322214ab1812a81870804018803d0322030c1a2883110462214a38812b12c21fc2061c03d03222274411812a81830b6c01e891b0321000e01e81910a8a000c1a2836105b603049d6810e81830b6c01e8003068a052c01e8191069e0d841398375110621d44308545275e18fc442880d028e02e434b820f029224a4095957904b2065c12680cb0182030c19088190389000e0c8800302120b6c2a2835d07324eb44428abf021d042609582db04e60d740a64003832204e4001812b242624e444681ed05b5000e001835d05b5000e14881910d7e000c16d834f29622334442939106a2043a001c23906020124001862d22cd0416b738a74819356bc555862480b7016c17a889f0541016e02d8067807a0ad202dc05b06860bd415b80c9268d016e154835f0fb2019c181834306be24fc4a383b7111a0ca41cc837904f60e4c06a93030209015602a805b208d000619a8001059104163f8829481bb0b7c04c82aa815b18840f9409f873a)))) (q (q (ReplayFast.packedGroup 6 0x4cc1cb413f80ee4f3492c972d27b9033e93d8137082e047c1748195023a0bc41a280cf02a904de93d82e900ee0774ace95950fce4f342c180ff11f6103c004803d003a23dc3758337289a054ca4b411fa4f60ba41ea802103ba160a087c49f09420dfc281918922ca0c4407a803d0132034407682751faa021c087411ba2fa45e41eb9182822f046c08b801d2286460c369918a822f15ec2c38117207d046e2f085db04c207fc81f918308da463a08bd18322861bc4377918b07da0e6c8be4113801200743bd800e81c312845a140dd8de618c43aa8a1281b315140b79693050a088c17c407d839e1f041b7955505f6080412e820900fa0d444ec818101b201dc2b940d3877a0b7a068c0dd01f903361a1834d055502a61a383410589020e24a81a1151d012601e806080734dec12340259716187c258830701d21cb43d684e50f69007600e88e905b20d6c08d401d804a085400e82c305b20d7440f814c804b009400e82c305b200f40a680d5022e0344177811d038e207c2a280d3026e0c6cb50969303960992012c189003a0b64070814c803b05342a282d90f720a44066815f038e5634171801d042a035417282a9004a0d7c0c485fd0ed202a41328251027e09d42a99135028e40d40899140804b0b640a6815f038e0a44066958d05c6007410a82e50552151414f82d5007200943ec85fd0ed202a4132813f04ea44d49068849102e45042ea85a30105009606a8291019a5634171836905b206242aa87e327821cf4938825126c22d3481f401d85b20a44066835d0072007439e8769004a062200ec2d906ba08e41b4814d0a8a03340dc9271025a00740249445241a1c143d6401d819a0da49388195037204b409382d906ba053408f82a9082a09ac0fc886104961a2494f801c823f05441224039829a24fc8f7811e803b062411c82d904a2007435c89f31f0600e4154415f807a034208fd391082a0d44154411785860b640a6965b104620d40c488850ae61a7406a8214819b0b6408b8189029a03340e3830301c3208c16140cd822e053416c81891046227c2a282c305c6171c180813128720dfc08180e10199045e16c81170ae6035410a835d0237205c0f3411785da52b2068c38f277e079a066c0492b69032eb32833e8193091c2a9855705d613d40c740bf849214fc8a340bb86ae4dca010d1b302ee068c7e3401b804207040df801a80e301c4b1040b988d202debb2824881670d9c9d14099850e0a5404c8268813f502c34486ad02e6285c129409b833a1b0436186c723b5025e16280fd062a24ec19f405b80b607f41b2818e80b70d7c1ae816480b30434163404b8f761ee40b9402180424472017c2c5062a5a1407e4009805e00241138058805f016448d80590012012c1c980bf24de221441a94bd0545002601780090096016402d81fd05be063c1a7921f0aae091a02dc0090096016402d80590096002404b835d0012016435f802f0096133c108817a80b71afc02d40978d7e09cc02dc217013500be02c802f0096016c31f809a80b701640258009005e016c2a28097073a0e141a8804b012e00bc1ce80590686002435f9579046601240fb93af06ea085c3268883069209a443081970b86092a04bc02f06e2002402580590d7e016c1a882912ac253e202dc6bf0a8a026c10b864d04e607ca017c00900961afc017929f007a0692017c02f00b2002416f864d03a500be118805900120b7c326804b0d7e025a004c00900b65d140178179058a07c402c402f8012016435f804b017200bc0fe82470d2e016cba2820323fe20e442a883310c205b41448049013e3fac81581d5093a0b6a04fc351030608cc19f81f706c24fa204bc1fd04fe042c162957903060a24024833f037602da02dc059001218fc105402f80b200241a78545031e012c0fe8059048e00b49bd849d127e016caab4009809601642a2802f0136002404f80b90c7e02cc35f815b00b2012c01680970aba087494f80c903324b2494e84890a06046c36791d0813f15141ce89290481002602c804b0172026c31f97450c92190435f802f0a8a0d0c215820f0f720a7c1a89579046601240fb8205013e0e741bc920d102e451c441888510f2058441a87f10dee47fc18780350f161c7c004802d0b8a214204fc1830059026e2a283430f9609fc04f8939020622341cc88310d6a0d4c14c80538602026a017c05900961afc24e802f017618fc04f801d00a502ee35f804b003a1ae48ef805b8d7e063400e86b90da245aa017c04b0172016424e83710aba016c04f863f2e8a02ec8158feb08c6045c0a7802f01a20f0c0c3409f8a8a0d0c3e5827f1272042c44683990399016e02d929f13be060c31d97450cf20e0202dc05b00960e74040c8170491016e025839d0d7e02e402d857308c60474024881706261a5c04f405b80960dc43e086bf019a034406c820529f1012e02c808103de00f435f804b0196057c1589643128e22341e4815f06fe016c09540cb8096020435f836d01aa016447d82010d12489c9148975089616240658a1f113a151435f81a70576047cb5041a78686208c0d3892f0535032e1a1854507420e141d0902d12520aec50b81a6810307bc025836d01aa01640c782ab0402032c19f802d048e594449f91f10e660b7c05c808108c6582a065c1ef05560dfc17588fb06da) (q (ReplayFast.packedGroup 6 0xf401380ef006603d403786ab000e012c021801100320a4c0808103009a013c04a861d0ae2017c1818049013a565402e405f80fe54e43d695970456016698683c0809f050430f830701c213f41e7404d81de4b3415e86f10f6a294c07084fc808703541b6801702b21494013856b001200742b9803301ea001c291806f0d561a9c077854b010a0eac021800d009e01b4ae68333009a01940be404d8666007403786ab009654e41818049013a01340748703265a0172026c61500b9012e396872501d1010e01e8029009a08b4021808f0132012cacb959506660ca421b96df0caa1e940e1404b86060eb416740078a4601bc344854b0a4a146c17582ab000e05040b34007807a03f42a282eb0d12012c0b382890d4e0c0cadc8291139e078430a819b0de2116411482df000e532c0c28314806700f4019810901f900ce1b680d5002e15cc0ac80a9004e03bc03f803300b21fd417f405986be02a42a5800909220072019c07f007a1fd4182402786da035400b81590a96148c2b98009003a00f405180e700b2009c02f8079057e01840b9801306be0a1c0bf827500ce494c1008495016a02c4019825d01660ae411f407980be035400b857300b2023202fc059007a028c07e82eb058a528c41b88bf014e0c52013c03d0146007403c805f01fa0bac0c7824705120b142a294a3106647bc43a894d067e273c04187350256009c06c90ff20425a4c39e846d06361f9202fc01d00f200f4046806102e60a1c02f8387139e0d7ca62808300cd023605194a3007620dc17082bb117e029c17f40798c3e5aa4aed405981ce0db406a801702b2148c004801d01ea01bc3538059060656e482d936102d618540cd807a80b300740378059009101be13186ef114a0ccc194861f0c12185407487252a6a4cb4152405981461aacab294a30c7e20f437889390c2a5d0c8fb853b01d1008620b8020809b0234037802880430084020402d812e0c3c026401b80461e0c28191d8802f002400e803d06da08e400d84ff09fa1e2ca5b861d07aa02ac4e480792542039c0168975040202bc00b803f06123e44831805920fd02beb36825f060e064c2b8402d89fa13fc30e9361005a01ea055c12d028602ac004801d003613fc009812709fa1874a5b878b023a00f406a836d00f6021404882072542097400b82e9015200fc83c9017017241ea055c009003a006c27f80d509fa1014077802da91215c200dc009003a006c02092d32eaa29c40cd83ae8037002400e801b0f1652dc30e802d00f2039c10f841680f327249508009003a00f406a836d04720384b078017040200fc184818b20ca416483f840b1fc500b6004801d0036187403c81b12a3e002400e801b0c3a01e417482f30f6206c41df808d005901e6004801d06da14844ba86ab040e547c1df401b8012007401e80d506da01e409681272312000c4ba8201040e0efc042822d0706006c12f809880f300f4004801d01aa0db411089c9254201e4026907d295a1a04062803e80f3002400e8003061e14840498621082e01e417e4051858a0bac065818e809b008cb1a401786da0354004801d0156013407a801706760ca447b960f04ba1a243538303075a0b3c1168ee526c204b408e83bf1366023403d807f01a204f405b882b142e20d4ae882fe809b0a441104017815603541b692cf009a583c19b8016809b0c0c1d693b4802f0db419c820702a64b3c004801d01ea03544e4961f017a002400e80d506da583c19b83291392088400b80f525a6160c026849f015e002400e849f0082054c02882d124ca409c219404d808203bc026865505a21e94010404d809a546c03d40bd894202fc05e80ef2b3a03fc07d40bf894202fc077874101b60b4205fc61d09422dac2b8845528f61954a80409d84fa0a7404e828a81570e3416b817106be0d0c12b8009003a02ac07a82a104ea0dd444288352ba20c32055c2d710460b0204bc009003a035435694ad0ae64964130407b882601ec020407d9f46010616d804100fa05540ad81df02220d74ac98139007a025c0c84041868a0d6c020409d86be0d0c40f8817000a1e4c3c7814901ba589204bd6d9064901f61af804080ef1204419405983920484230403f82160162016c0ab2a01000e016927b00fa106407b809d01be16e42c485bd074a0cdc296832b0f7e0cd400182e900ee22640eb9257007e04a40b488f701aa0454050868900920b4405180cd012e0ee41d08a17017d0276174927b005a01f420b800309ce13ac20c807701ee495c04e83a3088a04a40b482fb042502be2148639015d027601680f705d201dc92b809d01aa03ba04ec03d000649ec016807d082e139c275819f02d20274aa1407d805a49ec03e80f705d201dc92b802d007e055416d80d501de0124051803a81ef00b4001927b2c5a17b42f380210dde056a020c817064900b600182e903ba00b42ad89d6805b0ba403b81dd279a233c001884b2672441c3f3803f24f61474020802d0611010600181dd220e15ec3f388cf24f62a443fc8169011a0ec2016c0950082011c0e78459005a00f4a2686eb003900fe17481bb0006047c2ac82e900ee03dc44c8307007d01f692d8020807f01f401f411f80060ba427a830a819f002400e4003a6c2033c93d8137082e047c00140cf826e033c00e927b05d201dc09f81d70dde) (ReplayFast.packedGroup 6 0x14016801b002e034c0074017803652b40018113004a00f40248545000a0bdcba1929f0d520e7400b95d1106a221401f802b036a0044063402b873a00ec015403faba220dc45f80a712760e5200dd4ad0006044c01280490a8a0014ba1802d00ea08ec25080ed09fa006c03e403b839a09ac1664017804a000ca56811300921514002802d069e1cf41aa8313062e0c6409280170cae01ac13882a3035e0b1a002c34f09fe00fc1ce803b063e5b6416391652312451c0028219061e028c31f9579054500fe18a833f0e360baa01dc2e7067a1c6c186401389fa004a01cc6eb0136007201bc0e5287100ce2829188803f009400f835f0101009e30c94e0804b000c0f29593004a009c162965d05ad009eac980272cb6597441a81fb110a1a72013d593004a0734160835d2db20b1a012c0cf0066009401b803b004e0e4c150835d2db20a8a013c03b006600e41ae8657007e009c1b5403f91de221441a94a3014647fc081826b06ba08d424f84ff22720c040f5800501de1d040de403b807a0ad41c8826b06ba07b201bc025006600f407e9689046a0b5c175814506290096019803d006e03f416b87b90a8a08d40c182eb0ede0c5416f8025117612041234037806600f401b8391007307ec9df8312806f00dc01e8054806f0d741a08183135500ce18180688063128454f402d86e2002400e82f702ae127c2bf808880570d641b98343057d009eb6c8318804b04340d940238072063a010c31326f6092200dd1030209006604980ac80030cac000401786c2083200ac0df0029004e02080c324fe0302008c119072609bc14a400f81fa0b7c12382eb062a1ee42a280772945002e4da90b0800f011420c804080070db406a8009003a001ca1c95ed025e04a4001849f00560e2c13380ef00462b1411680bb2582011c0fa80410cd6002c187811a80170074b078329066603bc00584b12c62071407481a101ee0982005c309007e41ec7f1907920ee0eec80b4003800e03541b695ed025204bca1c8009003a002c0078041094213ec30e802301ce05440cf80212c5a25bc0f183d3040e097400187b102c6012ca03400f81aa002400e800706da57b4097800b287201242a28129001e00f400b80130021005e30486ab24a65134374401181aa002400e800706da57b409783d501c650e401e801101de005cb0788990402148404c86e30031005e004801d01aa001c1b695ed025e0f54071800b28720124007803d0c3e005c06680d107420ddc443882d023a009401f813a802f03bc1ea92530dc208da008c0d500120074003836d001608e40768017158a187c4b7820704ba07740ec8010802f0354004801d000e0db4af6811d28720124007803d2c1e080400d400b800e03541b695ed025204bc004943900920074007801700460104071800a8047128407080ef0122078a005c0d5000e50e4004801d001e01241b695ed025e04a401e8017023a08e4005801b24a6080407a86ab04ba0c2c482805700230044873401b80fe033406883a1105e0dda005c0d5000e50e4004801d001e01241b695ed025e04a400b800b01dd005e2a2803d0027028c0a880d10742451a005c3d50012007400380d52872003c1b695ed025e0124075800b0dc61b94929826104c6178444c927b06660ca40ed80710b52458c095400b87aa1414537400780120074a5b8009003a001c24f84a1075603ac076800b0026012400d861f0a8a01040a58acd08660c1c93280a900a20e841bb8885106a47c43e5863f0462041c01840138016002400e800709420eac02080ed01aa004ca0585030dc629ba005c009003a001c24f84a1075603b401e80d506da002c00b802300320a1c144827d0132208c172829a8047010430a84fd0752213a00bc01d093e12841d58041007a012400b808700461b8c9298fdb1f1a3eac7e580d108e609d41584023802e127c25083ab0033010421992650351005e144827d28920272005c00700120074087802c800f002406a836d0472005c2b98007001600640168311022e460c8a1903f0046462c1cd917d26c203c44ba4023807a40fc8a19183004603bc7da80a3063a009c0e590e68047039c99383fd200a45e41dd917c8033035400b8573000e002400e80190c4201041d5801b0a0658140f497568033002c054803d01aa005c2b9800706da0564292852300120074378863f0046028c077856b158a0384045802900360a5c080810304fe0062011c01d007a55940308019813e03f2005c0d5002e15cc0038009003a002c0a080490036008c3c18327012618847ee86f1026a18fc13f400b807a035400b85730012007400580a301ce009c00c86f128f606a200cc03d01aa005c2b980070016028c0138009003a03d400c4027850e0a2401d827c8033546c07384ff03a1002e00380d5002e15cc01e802d0012007407a836d02b2149428d8523047203bc2b5807f00320ff496680630016040c0db8027080e116402c80d0804f4d44281806d1565002e0ae9203010a140c85a90112096093c84980f3006e002a00cc0d506da005c0ac85250ad6002400e80ef000e15cc01680f50a4e148c11c86ef0de2294c03180110032480c04280410756140c8dd91d107ba471200cc03d06da040c15781b704aa0172008d0052286102c8c5400786da035400b81590a96148c2b98009003a))) (q (ReplayFast.packedGroup 4 0x4b40a7800b02ea1db43b1800f07a61cf408e834f001a007c00880a5094203b424f8012801f557c00a400d862a032414782ea80170014850944524ba002c07680390c7e51cc496893723de202ca5e800e8017002c250849f09fa00a2005c0ef00f6522401c4001800e000c013802505220da4adc90c101f2273c2f59599001a4c4c0008a5900161e64153400b8032002a013c36900e5001e180800506d2000c00395b9035a009c39c8037095600ca014d6fb00f9009e0018369000e0c04adc81ad004a187c00c822526c200a425080ed093e009c1d8807c805300140018369000e0c04adc81ad004a187c54f4019800a00c427e400786020a440d580210f8e0da40988127004a187c1128953022a55cc0a9800709fa1284049801901c206b41c583b124a201ea003c3010c3e089408a9573005200ac07580e707160ec4003402baae6014c180861f044a0a440709359075e01f4076802b0486116c21b822b01ae49c2015c5490056109c0b586850f6249c41e580388057000437e88c90141009627f9188804300f407e8305000a048c0b9401b8a7e4dec49f91f12b065a9c2d18947111a20d42ab834113e647fca518379006a12ec434841f0842106c32d88210eb9005e1bb888323de205c007c02105fd0016a568003007a044c01280490a8a) (q (ReplayFast.packedGroup 2 0x260008049069e0014001805b127e251c41a888d23fe0ddc1014007800a000c00b40058012001400e4001819e000401087c7005e0014001805b000200842a287c70f721afc49483b9058e073400d801e80030014001805b00420d3c0008303002e0c549df82d680030da41488021000e000c01380250002) (ReplayFast.packedGroup 0 0xa000c02d800900160004024834f000d002e001802303f9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37038 : (runProg 6 (evenMask 217) (s37038,get4 s37038 0) p37038).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3914 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6215 := (m.poolC false [9, 53] [60] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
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
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h44 h64 h72 h76 h79 h80 h88 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u79 (R u72 Z811 72) 79) 80)
  have u112 := (R u80 (R u79 (R u72 Z812 72) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s37038 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3327,(R (R (R Z6981 u64 64) u88 88) u128 128),(R u1 Z3 1)⟩,⟨(R u93 Z1070 93),Z4462,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1857,Z5504,Z1857,Z1857⟩,⟨Z2651,Z5816,Z2651,Z2651⟩⟩,⟨⟨(R u12 Z149 12),Z3613,(R (R (R Z7247 u28 28) u64 64) u128 128),(R u12 Z149 12)⟩,⟨(R Z1226 u8 8),(R (R Z4632 u103 103) u112 112),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2031,(R Z5577 u112 112),Z2031,Z2031⟩,⟨Z2783,Z6040,Z2783,Z2783⟩⟩,⟨⟨(R Z455 u77 77),Z3816,(R Z7546 u44 44),(R Z455 u77 77)⟩,⟨Z1441,(R Z5345 u106 106),Z1441,Z1441⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z5655 u96 96) u103 103),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u113 Z2934 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z924,Z4314,(R Z7707 u28 28),Z924⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5428,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2509 113),(R Z5739 u96 96),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3047,Z6696,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3380,(R Z7084 u28 28),(R u65 Z29 65)⟩,⟨Z1119,(R Z4517 u96 96),Z1119,Z1119⟩,⟨(R u45 Z1886 45),Z5523,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2673,(R Z5832 u103 103),Z2673,Z2673⟩⟩,⟨⟨(R Z244 u77 77),Z3645,(R Z7313 u44 44),(R Z244 u77 77)⟩,⟨Z1315,(R Z4668 u106 106),Z1315,Z1315⟩,⟨(R u72 Z2075 72),(R Z5593 u112 112),(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z2809,(R Z6124 u88 88),Z2809,Z2809⟩⟩,⟨⟨(R u12 Z516 12),Z3859,(R Z7582 u28 28),(R u12 Z516 12)⟩,⟨(R u29 Z1477 29),(R (R Z5368 u96 96) u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),Z5678,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2971,(R Z6512 u28 28),Z2971,Z2971⟩⟩,⟨⟨Z960,(R Z4350 u112 112),(R Z7741 u44 44),Z960⟩,⟨Z1750,(R Z5446 u103 103),Z1750,Z1750⟩,⟨(R u49 Z2526 49),(R Z5756 u112 112),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3088,(R Z6819 u88 88),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3489,Z7132,(R u65 Z62 65)⟩,⟨Z1158,(R Z4542 u96 96),Z1158,Z1158⟩,⟨Z1953,(R Z5539 u96 96),Z1953,Z1953⟩,⟨Z2736,(R Z5851 u106 106),Z2736,Z2736⟩⟩,⟨⟨Z316,Z3713,Z7492,Z316⟩,⟨Z1349,(R Z4708 u112 112),Z1349,Z1349⟩,⟨(R Z2159 u44 44),Z5615,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2841,Z6196,Z2841,Z2841⟩⟩,⟨⟨(R u14 Z688 14),Z3883,(R (R Z7641 u28 28) u88 88),(R u14 Z688 14)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5387,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2337 45),(R Z5698 u112 112),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3002,(R Z6576 u44 44),Z3002,Z3002⟩⟩,⟨⟨Z992,Z4386,(R (R Z7793 u64 64) u128 128),Z992⟩,⟨Z1789,(R Z5462 u96 96),Z1789,Z1789⟩,⟨(R u113 Z2558 113),(R Z5779 u112 112),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6844,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3536,(R Z7215 u88 88),(R u1 Z101 1)⟩,⟨(R Z1197 u88 88),Z4573,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1976,(R (R Z5561 u103 103) u112 112),Z1976,Z1976⟩,⟨Z2764,Z5968,Z2764,Z2764⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3764,(R Z7516 u28 28),(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1384 u28 28),(R Z5322 u112 112),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2223,(R Z5634 u106 106),Z2223,Z2223⟩,⟨Z2869,Z6288,Z2869,Z2869⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4278,(R (R Z7668 u44 44) u88 88),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1564 29),(R Z5408 u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5723 u96 96),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3028,(R Z6632 u44 44),Z3028,Z3028⟩⟩,⟨⟨Z1025,(R Z4425 u96 96),(R (R Z7848 u64 64) u128 128),Z1025⟩,⟨Z1828,(R Z5485 u103 103),Z1828,Z1828⟩,⟨(R u113 Z2605 113),(R (R Z5797 u106 106) u112 112),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨(R Z3234 u64 64),(R Z6905 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3335,Z7003,(R u1 Z14 1)⟩,⟨(R u93 Z1083 93),(R Z4470 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1861,Z5509,Z1861,Z1861⟩,⟨Z2659,(R (R Z5820 u103 103) u106 106),Z2659,Z2659⟩⟩,⟨⟨(R Z164 u8 8),Z3617,(R Z7265 u44 44),(R Z164 u8 8)⟩,⟨(R u29 Z1260 29),(R Z4644 u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2036,Z5581,Z2036,Z2036⟩,⟨Z2787,Z6064,Z2787,Z2787⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z3823,(R (R (R Z7551 u44 44) u64 64) u128 128),(R u14 (R u12 Z470 12) 14)⟩,⟨(R (R Z1460 u76 76) u96 96),Z5351,(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u45 Z2298 45),(R Z5659 u96 96),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2949,(R Z6464 u88 88),Z2949,Z2949⟩⟩,⟨⟨Z929,Z4324,(R (R (R (R Z7717 u28 28) u44 44) u64 64) u128 128),Z929⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5432 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z5743 u96 96) u112 112),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3051,(R (R Z6712 u64 64) u128 128),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3432,Z7089,(R u65 Z34 65)⟩,⟨Z1140,(R (R Z4523 u96 96) u103 103),Z1140,Z1140⟩,⟨(R Z1920 u103 103),(R Z5527 u112 112),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2677,(R Z5837 u103 103),Z2677,Z2677⟩⟩,⟨⟨(R u14 Z264 14),Z3672,(R (R Z7332 u28 28) u88 88),(R u14 Z264 14)⟩,⟨(R Z1330 u28 28),(R Z4676 u112 112),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2089 45),(R Z5598 u96 96),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2818,Z6140,Z2818,Z2818⟩⟩,⟨⟨(R u79 Z551 79),Z3866,(R (R Z7611 u64 64) u128 128),(R u79 Z551 79)⟩,⟨(R u93 Z1486 93),Z5373,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),(R (R Z5682 u103 103) u112 112),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2983,(R Z6528 u28 28),Z2983,Z2983⟩⟩,⟨⟨Z969,Z4356,(R Z7748 u44 44),Z969⟩,⟨(R Z1759 u106 106),Z5450,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2530 49),(R (R Z5761 u103 103) u106 106),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3098,(R Z6823 u88 88),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3496,(R (R Z7151 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1169,(R Z4549 u96 96),Z1169,Z1169⟩,⟨Z1962,(R Z5543 u103 103),Z1962,Z1962⟩,⟨Z2745,(R Z5856 u112 112),Z2745,Z2745⟩⟩,⟨⟨(R Z323 u8 8),Z3733,Z7499,(R Z323 u8 8)⟩,⟨Z1354,Z4713,Z1354,Z1354⟩,⟨Z2203,(R Z5620 u112 112),Z2203,Z2203⟩,⟨Z2847,Z6215,Z2847,Z2847⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z3914,(R (R Z7645 u44 44) u88 88),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1507 29),(R Z5391 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R Z2381 u78 78) u106 106) u112 112),Z5703,(R (R (R Z2381 u78 78) u106 106) u112 112),(R (R (R Z2381 u78 78) u106 106) u112 112)⟩,⟨Z3007,Z6592,Z3007,Z3007⟩⟩,⟨⟨Z999,Z4398,(R (R Z7811 u64 64) u128 128),Z999⟩,⟨Z1811,(R Z5473 u103 103),Z1811,Z1811⟩,⟨(R u49 Z2577 49),Z5784,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R Z3181 u64 64),Z6850,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3560,(R Z7229 u88 88),(R u65 Z115 65)⟩,⟨Z1202,(R Z4592 u103 103),Z1202,Z1202⟩,⟨Z1984,(R Z5565 u103 103),Z1984,Z1984⟩,⟨Z2771,Z5992,Z2771,Z2771⟩⟩,⟨⟨(R u72 Z392 72),Z3773,Z7522,(R u72 Z392 72)⟩,⟨Z1394,(R Z5329 u96 96),Z1394,Z1394⟩,⟨Z2231,Z5639,Z2231,Z2231⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z6400 u64 64) u128 128),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4288 u106 106),(R (R (R Z7681 u64 64) u88 88) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5412,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z5727 u96 96) u103 103) u112 112),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3032,(R Z6648 u44 44),Z3032,Z3032⟩⟩,⟨⟨Z1035,Z4434,Z1035,Z1035⟩,⟨Z1837,(R Z5490 u106 106),Z1837,Z1837⟩,⟨(R u113 Z2615 113),(R Z5801 u106 106),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨(R Z3258 u128 128),Z6946,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,(R (R (R Z7021 u44 44) u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1096,(R Z4494 u112 112),Z1096,Z1096⟩,⟨Z1866,(R Z5514 u106 106),Z1866,Z1866⟩,⟨Z2663,(R Z5824 u103 103),Z2663,Z2663⟩⟩,⟨⟨(R u72 Z180 72),Z3632,(R Z7274 u44 44),(R u72 Z180 72)⟩,⟨(R u93 Z1281 93),(R Z4652 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2044,Z5585,Z2044,Z2044⟩,⟨Z2794,Z6080,Z2794,Z2794⟩⟩,⟨⟨(R u14 Z478 14),Z3830,(R (R Z7563 u64 64) u128 128),(R u14 Z478 14)⟩,⟨(R (R Z1465 u76 76) u96 96),(R Z5358 u112 112),(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨(R u45 Z2303 45),(R Z5667 u112 112),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2958,(R Z6480 u88 88),Z2958,Z2958⟩⟩,⟨⟨Z933,Z4330,(R (R (R Z7731 u28 28) u64 64) u128 128),Z933⟩,⟨Z1712,Z5437,Z1712,Z1712⟩,⟨(R u113 Z2517 113),(R Z5747 u96 96),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R Z6753 u28 28),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3439,Z7093,(R u1 Z38 1)⟩,⟨(R Z1144 u88 88),(R Z4529 u96 96),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1934,Z5531,Z1934,Z1934⟩,⟨(R u49 Z2682 49),(R (R Z5843 u106 106) u112 112),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3689,(R (R Z7346 u28 28) u44 44),(R u72 Z276 72)⟩,⟨Z1337,(R Z4693 u112 112),Z1337,Z1337⟩,⟨(R u109 Z2121 109),(R Z5602 u96 96),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2831,Z6156,Z2831,Z2831⟩⟩,⟨⟨(R u79 Z557 79),Z3875,(R (R Z7622 u64 64) u128 128),(R u79 Z557 79)⟩,⟨(R u93 Z1492 93),(R Z5377 u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2329,(R (R Z5688 u106 106) u112 112),Z2329,Z2329⟩,⟨(R Z2993 u106 106),(R Z6544 u44 44),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z980,Z4369,(R (R Z7765 u64 64) u128 128),Z980⟩,⟨(R Z1763 u106 106),(R Z5454 u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2550 113),(R Z5767 u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3102,(R (R Z6832 u28 28) u44 44),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3505,(R Z7176 u88 88),(R u65 Z71 65)⟩,⟨Z1173,Z4556,Z1173,Z1173⟩,⟨Z1967,Z5553,Z1967,Z1967⟩,⟨Z2750,(R Z5865 u112 112),Z2750,Z2750⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z3741,(R Z7503 u88 88),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1358,Z4722,Z1358,Z1358⟩,⟨Z2209,(R (R Z5625 u103 103) u106 106),Z2209,Z2209⟩,⟨Z2856,(R (R Z6232 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z4254,(R (R Z7653 u44 44) u88 88),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u93 Z1531 93),(R (R Z5398 u106 106) u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2385 45),(R (R Z5712 u96 96) u112 112),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3015,(R Z6604 u44 44),Z3015,Z3015⟩⟩,⟨⟨Z1008,Z4407,(R (R (R Z7822 u44 44) u64 64) u128 128),Z1008⟩,⟨Z1815,Z5477,Z1815,Z1815⟩,⟨(R u49 Z2587 49),(R (R Z5789 u103 103) u106 106),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R Z3206 u128 128),(R (R Z6862 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3569,(R Z7234 u88 88),(R u65 Z125 65)⟩,⟨Z1208,Z4606,Z1208,Z1208⟩,⟨Z1995,(R Z5569 u106 106),Z1995,Z1995⟩,⟨Z2775,Z6008,Z2775,Z2775⟩⟩,⟨⟨Z406,Z3795,Z7528,Z406⟩,⟨Z1402,Z5334,Z1402,Z1402⟩,⟨Z2237,(R Z5644 u112 112),Z2237,Z2237⟩,⟨(R (R Z2892 u88 88) u128 128),Z6416,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z905,Z4297,(R Z7688 u28 28),Z905⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5419,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2495 49),(R (R Z5731 u96 96) u103 103),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3037,Z6660,Z3037,Z3037⟩⟩,⟨⟨Z1039,(R Z4444 u106 106),Z1039,Z1039⟩,⟨Z1847,Z5495,Z1847,Z1847⟩,⟨Z2628,Z5805,Z2628,Z2628⟩,⟨Z3263,Z6950,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,Z7045,(R u65 Z25 65)⟩,⟨Z1111,Z4510,Z1111,Z1111⟩,⟨Z1870,Z5518,Z1870,Z1870⟩,⟨Z2667,(R (R Z5828 u103 103) u112 112),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z201 1),Z3639,(R Z7308 u88 88),(R u1 Z201 1)⟩,⟨(R u93 Z1293 93),(R Z4660 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2056 u8 8),Z5589,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2801,Z6096,Z2801,Z2801⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3847,(R Z7572 u88 88),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1472 29),(R Z5364 u96 96),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z5673 u106 106),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2965,(R Z6496 u28 28),Z2965,Z2965⟩⟩,⟨⟨Z953,(R Z4340 u103 103),Z7735,Z953⟩,⟨Z1734,Z5441,Z1734,Z1734⟩,⟨Z2522,(R Z5751 u96 96),Z2522,Z2522⟩,⟨Z3080,(R Z6807 u28 28),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3455,(R Z7116 u88 88),(R u1 Z42 1)⟩,⟨Z1148,(R (R Z4535 u96 96) u112 112),Z1148,Z1148⟩,⟨Z1943,(R (R Z5535 u96 96) u106 106),Z1943,Z1943⟩,⟨(R u113 Z2719 113),(R Z5847 u106 106),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3704,(R (R Z7397 u64 64) u128 128),(R u72 Z289 72)⟩,⟨Z1345,(R Z4700 u112 112),Z1345,Z1345⟩,⟨Z2144,(R Z5606 u96 96),Z2144,Z2144⟩,⟨(R Z2837 u103 103),Z6184,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z3879,(R (R (R Z7636 u28 28) u44 44) u88 88),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5383 u106 106),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5693 u112 112),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z2997 u106 106),Z6560,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z986,(R Z4377 u96 96),(R Z7776 u44 44),Z986⟩,⟨Z1783,(R Z5458 u96 96),Z1783,Z1783⟩,⟨(R u113 Z2554 113),(R Z5772 u106 106),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6840,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3524,(R Z7204 u28 28),(R u1 Z91 1)⟩,⟨Z1192,(R Z4564 u106 106),Z1192,Z1192⟩,⟨Z1972,Z5557,Z1972,Z1972⟩,⟨Z2755,Z5869,Z2755,Z2755⟩⟩,⟨⟨(R u79 Z343 79),Z3760,(R (R (R Z7511 u64 64) u88 88) u128 128),(R u79 Z343 79)⟩,⟨Z1380,Z5318,Z1380,Z1380⟩,⟨Z2217,(R Z5630 u103 103),Z2217,Z2217⟩,⟨(R Z2864 u64 64),(R Z6268 u44 44),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R Z4272 u96 96),(R Z7661 u88 88),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1553,(R Z5403 u112 112),Z1553,Z1553⟩,⟨(R u109 Z2420 109),(R Z5719 u96 96),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3019,Z6616,Z3019,Z3019⟩⟩,⟨⟨Z1018,Z4417,(R (R (R Z7832 u44 44) u64 64) u128 128),Z1018⟩,⟨Z1821,(R (R Z5481 u103 103) u106 106),Z1821,Z1821⟩,⟨(R u49 Z2591 49),(R Z5793 u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3211,(R (R Z6877 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3589,(R Z7239 u28 28),(R u65 Z129 65)⟩,⟨Z1216,Z4620,Z1216,Z1216⟩,⟨Z2001,Z5573,Z2001,Z2001⟩,⟨Z2779,Z6024,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z434 65),Z3806,Z7533,(R u65 Z434 65)⟩,⟨Z1409,Z5340,Z1409,Z1409⟩,⟨Z2241,Z5648,Z2241,Z2241⟩,⟨(R u49 Z2907 49),Z6432,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z920,Z4306,(R (R (R Z7696 u28 28) u64 64) u128 128),Z920⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5424 u106 106),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z5735 u96 96) u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3043,Z6676,Z3043,Z3043⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4452 u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1852,(R Z5500 u112 112),Z1852,Z1852⟩,⟨Z2647,(R Z5809 u112 112),Z2647,Z2647⟩,⟨Z3320,(R (R Z6971 u28 28) u88 88),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3328,(R Z6987 u28 28),(R u1 Z4 1)⟩,⟨(R u93 Z1076 93),Z4465,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1858,Z5506,Z1858,Z1858⟩,⟨Z2652,(R (R Z5817 u103 103) u106 106),Z2652,Z2652⟩⟩,⟨⟨(R u12 Z150 12),Z3614,(R Z7250 u44 44),(R u12 Z150 12)⟩,⟨(R Z1227 u8 8),(R Z4636 u103 103),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2032,(R Z5578 u112 112),Z2032,Z2032⟩,⟨Z2784,Z6052,Z2784,Z2784⟩⟩,⟨⟨Z459,Z3817,(R Z7548 u44 44),Z459⟩,⟨Z1443,Z5346,Z1443,Z1443⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R Z5656 u96 96) u106 106),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z2942,(R (R Z6452 u28 28) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z926,Z4318,(R (R (R Z7711 u28 28) u64 64) u128 128),Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5429,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2510 113),(R Z5740 u96 96),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3048,(R (R Z6700 u64 64) u128 128),Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3382,Z7085,(R u65 Z30 65)⟩,⟨Z1120,(R Z4518 u96 96),Z1120,Z1120⟩,⟨(R u109 Z1905 109),(R Z5524 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2674,(R Z5833 u103 103),Z2674,Z2674⟩⟩,⟨⟨Z247,Z3649,Z7314,Z247⟩,⟨Z1316,(R Z4670 u106 106),Z1316,Z1316⟩,⟨(R (R Z2077 u103 103) u112 112),Z5594,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨Z2810,(R Z6128 u28 28),Z2810,Z2810⟩⟩,⟨⟨(R u12 Z521 12),Z3860,(R (R (R Z7587 u28 28) u64 64) u128 128),(R u12 Z521 12)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5369 u96 96),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2318 109),Z5679,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2973,(R Z6516 u28 28),Z2973,Z2973⟩⟩,⟨⟨Z962,(R Z4352 u112 112),Z7742,Z962⟩,⟨Z1751,(R Z5447 u106 106),Z1751,Z1751⟩,⟨(R u49 Z2527 49),Z5757,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3092,(R Z6820 u88 88),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3491,(R (R Z7136 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1160,(R Z4544 u96 96),Z1160,Z1160⟩,⟨Z1956,(R Z5540 u96 96),Z1956,Z1956⟩,⟨Z2738,(R Z5852 u106 106),Z2738,Z2738⟩⟩,⟨⟨Z319,Z3715,(R Z7494 u44 44),Z319⟩,⟨Z1350,Z4709,Z1350,Z1350⟩,⟨(R Z2160 u44 44),(R Z5617 u103 103),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2843,Z6200,Z2843,Z2843⟩⟩,⟨⟨(R u14 Z689 14),Z3884,(R (R (R (R Z7642 u28 28) u64 64) u88 88) u128 128),(R u14 Z689 14)⟩,⟨(R u29 Z1504 29),Z5388,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5699 u112 112),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3003,Z6580,Z3003,Z3003⟩⟩,⟨⟨Z993,Z4388,(R Z7797 u44 44),Z993⟩,⟨Z1791,(R Z5463 u96 96),Z1791,Z1791⟩,⟨Z2574,(R Z5780 u112 112),Z2574,Z2574⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6847 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3540,(R Z7216 u28 28),(R u1 Z102 1)⟩,⟨(R Z1198 u88 88),Z4576,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1978,(R Z5562 u103 103),Z1978,Z1978⟩,⟨Z2768,Z5980,Z2768,Z2768⟩⟩,⟨⟨(R u72 Z386 72),Z3765,(R Z7517 u28 28),(R u72 Z386 72)⟩,⟨(R Z1385 u28 28),Z5323,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2224,(R Z5635 u106 106),Z2224,Z2224⟩,⟨Z2872,(R (R Z6292 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4280,(R (R Z7669 u44 44) u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1566 29),(R Z5409 u112 112),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z5724 u96 96),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3029,(R Z6636 u44 44),Z3029,Z3029⟩⟩,⟨⟨Z1029,(R Z4426 u96 96),Z1029,Z1029⟩,⟨Z1830,(R Z5486 u103 103),Z1830,Z1830⟩,⟨(R u113 Z2612 113),(R Z5798 u106 106),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨(R Z3235 u64 64),(R Z6906 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3337,(R Z7009 u44 44),(R u1 Z18 1)⟩,⟨(R u93 Z1088 93),(R Z4472 u96 96),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1862,(R Z5510 u96 96),Z1862,Z1862⟩,⟨Z2660,(R (R Z5821 u103 103) u106 106),Z2660,Z2660⟩⟩,⟨⟨(R u72 Z173 72),Z3618,Z7268,(R u72 Z173 72)⟩,⟨(R u29 Z1266 29),(R Z4646 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2038,Z5582,Z2038,Z2038⟩,⟨Z2790,Z6068,Z2790,Z2790⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z3826,Z7553,(R u14 (R u12 Z471 12) 14)⟩,⟨(R (R Z1462 u76 76) u96 96),Z5353,(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u45 Z2299 45),(R Z5661 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2950,(R (R Z6468 u44 44) u88 88),Z2950,Z2950⟩⟩,⟨⟨Z930,(R Z4325 u96 96),(R (R (R Z7722 u28 28) u64 64) u128 128),Z930⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5434,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),(R (R Z5744 u96 96) u112 112),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3052,Z6738,Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z35,Z3433,Z7090,Z35⟩,⟨Z1141,(R (R Z4524 u96 96) u103 103),Z1141,Z1141⟩,⟨Z1924,Z5528,Z1924,Z1924⟩,⟨Z2678,(R (R Z5838 u106 106) u112 112),Z2678,Z2678⟩⟩,⟨⟨(R u14 Z265 14),Z3675,(R Z7335 u88 88),(R u14 Z265 14)⟩,⟨(R Z1333 u28 28),Z4677,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u45 Z2090 45),(R Z5599 u96 96),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2820,(R Z6144 u44 44),Z2820,Z2820⟩⟩,⟨⟨Z554,Z3868,(R Z7612 u44 44),Z554⟩,⟨(R u93 Z1488 93),(R Z5374 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2323 109),(R Z5683 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2985,(R (R (R Z6532 u28 28) u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨Z970,Z4358,(R (R (R Z7753 u44 44) u64 64) u128 128),Z970⟩,⟨(R Z1760 u106 106),Z5451,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2531 49),(R (R Z5763 u103 103) u112 112),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3099 u128 128),(R (R (R Z6828 u64 64) u88 88) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3498,(R (R (R Z7157 u44 44) u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1170,(R Z4550 u96 96),Z1170,Z1170⟩,⟨Z1963,(R Z5546 u112 112),Z1963,Z1963⟩,⟨Z2747,Z5858,Z2747,Z2747⟩⟩,⟨⟨(R (R Z325 u8 8) u15 15),Z3735,(R (R Z7500 u64 64) u128 128),(R (R Z325 u8 8) u15 15)⟩,⟨Z1355,Z4714,Z1355,Z1355⟩,⟨Z2204,Z5621,Z2204,Z2204⟩,⟨Z2850,Z6216,Z2850,Z2850⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z3931 u96 96),(R Z7646 u88 88),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5392 u103 103) u112 112),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2382,(R Z5708 u96 96),Z2382,Z2382⟩,⟨Z3009,Z6596,Z3009,Z3009⟩⟩,⟨⟨Z1001,(R Z4402 u112 112),Z7812,Z1001⟩,⟨(R Z1812 u103 103),(R Z5474 u106 106),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2578 49),Z5785,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R Z3182 u64 64),(R (R Z6855 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3563,(R (R Z7231 u44 44) u88 88),(R u65 Z116 65)⟩,⟨Z1203,(R Z4596 u106 106),Z1203,Z1203⟩,⟨Z1986,(R Z5566 u106 106),Z1986,Z1986⟩,⟨Z2772,Z5996,Z2772,Z2772⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3774,(R Z7524 u44 44),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1395,Z5330,Z1395,Z1395⟩,⟨Z2233,Z5641,Z2233,Z2233⟩,⟨(R Z2889 u88 88),(R Z6404 u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4293 u112 112),(R (R (R Z7684 u64 64) u88 88) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1592 93),Z5413,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2490 49),(R (R Z5728 u96 96) u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3033,(R (R (R Z6651 u44 44) u64 64) u128 128),Z3033,Z3033⟩⟩,⟨⟨(R Z1036 u88 88),Z4436,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1844 u44 44),(R Z5492 u106 106),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2616 113),(R Z5802 u112 112),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨(R Z3259 u128 128),(R Z6947 u88 88),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,(R (R Z7026 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1101,(R Z4496 u112 112),Z1101,Z1101⟩,⟨Z1867,Z5515,Z1867,Z1867⟩,⟨Z2664,(R Z5825 u103 103),Z2664,Z2664⟩⟩,⟨⟨(R u72 Z186 72),Z3633,(R (R (R Z7277 u44 44) u64 64) u128 128),(R u72 Z186 72)⟩,⟨(R u93 Z1286 93),(R (R Z4654 u106 106) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2047,Z5586,Z2047,Z2047⟩,⟨Z2795,Z6084,Z2795,Z2795⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3842,(R (R Z7567 u28 28) u88 88),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1468 29),Z5359,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2304 45),Z5670,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2959,(R Z6484 u88 88),Z2959,Z2959⟩⟩,⟨⟨Z934,Z4332,(R (R (R Z7732 u28 28) u64 64) u128 128),Z934⟩,⟨Z1723,(R Z5438 u112 112),Z1723,Z1723⟩,⟨(R u113 Z2518 113),(R Z5748 u96 96),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R (R Z3076 u28 28) u44 44),(R Z6794 u88 88),(R (R Z3076 u28 28) u44 44),(R (R Z3076 u28 28) u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3451,(R (R Z7094 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R Z1145 u88 88),(R Z4532 u96 96),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1936,(R Z5532 u96 96),Z1936,Z1936⟩,⟨Z2705,(R (R Z5844 u106 106) u112 112),Z2705,Z2705⟩⟩,⟨⟨(R u72 Z277 72),Z3690,(R (R (R Z7352 u28 28) u64 64) u128 128),(R u72 Z277 72)⟩,⟨Z1341,(R Z4694 u112 112),Z1341,Z1341⟩,⟨(R u109 Z2122 109),(R (R Z5603 u96 96) u112 112),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2834 u103 103),Z6160,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z562 u76 76),Z3876,(R (R Z7626 u64 64) u128 128),(R Z562 u76 76)⟩,⟨(R u93 Z1493 93),Z5378,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),(R Z5689 u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2994,Z6548,Z2994,Z2994⟩⟩,⟨⟨Z983,Z4370,(R Z7769 u44 44),Z983⟩,⟨Z1765,(R Z5455 u96 96),Z1765,Z1765⟩,⟨(R u113 Z2551 113),(R Z5768 u106 106),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3103 u128 128),(R Z6833 u28 28),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3506,(R Z7177 u28 28),Z88⟩,⟨Z1174,(R Z4557 u103 103),Z1174,Z1174⟩,⟨Z1968,(R Z5554 u112 112),Z1968,Z1968⟩,⟨Z2751,(R Z5866 u112 112),Z2751,Z2751⟩⟩,⟨⟨(R u72 Z332 72),Z3756,(R (R Z7505 u44 44) u88 88),(R u72 Z332 72)⟩,⟨Z1359,Z4730,Z1359,Z1359⟩,⟨(R Z2211 u44 44),(R Z5626 u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2859,Z6244,Z2859,Z2859⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),Z4258,(R Z7654 u88 88),(R u80 (R u79 Z757 79) 80)⟩,⟨(R u93 Z1533 93),(R Z5399 u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2393 45),(R Z5713 u96 96),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3016,Z6608,Z3016,Z3016⟩⟩,⟨⟨(R Z1013 u28 28),Z4410,(R (R (R Z7826 u44 44) u64 64) u128 128),(R Z1013 u28 28)⟩,⟨(R Z1817 u103 103),Z5478,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2588 49),(R Z5790 u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R Z3207 u128 128),(R Z6863 u44 44),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3570,(R Z7236 u88 88),(R u65 Z126 65)⟩,⟨Z1210,Z4608,Z1210,Z1210⟩,⟨Z1996,(R Z5570 u106 106),Z1996,Z1996⟩,⟨Z2776,Z6012,Z2776,Z2776⟩⟩,⟨⟨(R u1 Z408 1),Z3799,Z7529,(R u1 Z408 1)⟩,⟨Z1406,(R Z5335 u112 112),Z1406,Z1406⟩,⟨Z2238,(R Z5645 u112 112),Z2238,Z2238⟩,⟨(R u49 Z2895 49),Z6420,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z906,Z4298,(R Z7689 u28 28),Z906⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5420 u96 96),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2497 49),(R (R Z5732 u96 96) u106 106),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3038,Z6664,Z3038,Z3038⟩⟩,⟨⟨(R Z1040 u88 88),Z4446,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1848,Z5497,Z1848,Z1848⟩,⟨Z2637,Z5806,Z2637,Z2637⟩,⟨Z3317,(R Z6952 u44 44),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3372,Z7054,(R u65 Z26 65)⟩,⟨Z1114,Z4512,Z1114,Z1114⟩,⟨(R u45 Z1873 45),Z5519,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2669,(R (R Z5829 u103 103) u112 112),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z221 65),Z3641,(R Z7309 u28 28),(R u65 Z221 65)⟩,⟨(R u93 Z1299 93),(R Z4662 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2068,(R Z5590 u103 103),Z2068,Z2068⟩,⟨Z2803,(R (R Z6100 u64 64) u128 128),Z2803,Z2803⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z3848,(R Z7573 u88 88),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1473 29),(R (R Z5365 u96 96) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),Z5674,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2967,(R Z6500 u28 28),Z2967,Z2967⟩⟩,⟨⟨Z954,(R Z4342 u106 106),Z7736,Z954⟩,⟨Z1735,Z5442,Z1735,Z1735⟩,⟨(R u49 Z2523 49),(R Z5752 u96 96),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3082,Z6808,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3456,(R (R (R Z7117 u64 64) u88 88) u128 128),(R u1 Z43 1)⟩,⟨Z1149,(R (R Z4536 u96 96) u112 112),Z1149,Z1149⟩,⟨Z1945,(R Z5536 u96 96),Z1945,Z1945⟩,⟨(R u113 Z2720 113),(R Z5848 u106 106),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z292,Z3707,(R Z7489 u88 88),Z292⟩,⟨Z1346,(R Z4702 u112 112),Z1346,Z1346⟩,⟨Z2146,(R Z5607 u96 96),Z2146,Z2146⟩,⟨(R Z2838 u103 103),(R Z6187 u88 88),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z3880,(R (R Z7637 u28 28) u88 88),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨Z1500,Z5384,Z1500,Z1500⟩,⟨(R u45 Z2334 45),Z5694,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z2998 u106 106),Z6564,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z988,(R Z4378 u96 96),(R (R (R Z7781 u44 44) u64 64) u128 128),Z988⟩,⟨Z1786,(R (R Z5459 u96 96) u112 112),Z1786,Z1786⟩,⟨(R u113 Z2555 113),(R Z5774 u112 112),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6841 u44 44),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3527,Z7205,(R u1 Z92 1)⟩,⟨Z1193,Z4568,Z1193,Z1193⟩,⟨Z1973,Z5558,Z1973,Z1973⟩,⟨Z2757,Z5956,Z2757,Z2757⟩⟩,⟨⟨(R u72 Z380 72),Z3761,(R Z7512 u28 28),(R u72 Z380 72)⟩,⟨(R Z1381 u28 28),(R Z5319 u103 103),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2219,(R Z5631 u103 103),Z2219,Z2219⟩,⟨(R Z2865 u64 64),Z6272,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z830,Z4273,(R Z7662 u88 88),Z830⟩,⟨(R u29 Z1554 29),Z5404,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R (R Z5720 u96 96) u112 112),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3021,Z6620,Z3021,Z3021⟩⟩,⟨⟨Z1019,Z4418,(R (R Z7836 u64 64) u128 128),Z1019⟩,⟨Z1822,(R Z5482 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2602 113),(R Z5794 u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3228,(R (R Z6880 u64 64) u128 128),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3591,(R Z7240 u28 28),(R u65 Z130 65)⟩,⟨Z1219,(R (R Z4623 u103 103) u106 106),Z1219,Z1219⟩,⟨Z2002,Z5574,Z2002,Z2002⟩,⟨Z2780,(R (R Z6028 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z441 65),Z3808,Z7536,(R u65 Z441 65)⟩,⟨Z1410,(R Z5341 u96 96),Z1410,Z1410⟩,⟨Z2276,Z5649,Z2276,Z2276⟩,⟨(R u113 Z2921 113),Z6436,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z921,Z4310,(R Z7699 u28 28),Z921⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5425,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z5736 u96 96) u106 106),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3044,Z6680,Z3044,Z3044⟩⟩,⟨⟨(R u29 Z1056 29),Z4453,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1853,(R Z5501 u112 112),Z1853,Z1853⟩,⟨Z2648,(R Z5810 u112 112),Z2648,Z2648⟩,⟨Z3321,(R Z6974 u88 88),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3331,(R (R (R Z6991 u28 28) u64 64) u128 128),(R u1 Z6 1)⟩,⟨(R u93 Z1077 93),Z4466,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1859,Z5507,Z1859,Z1859⟩,⟨Z2653,(R (R (R Z5818 u103 103) u106 106) u112 112),Z2653,Z2653⟩⟩,⟨⟨(R u12 Z156 12),Z3615,(R (R Z7256 u64 64) u128 128),(R u12 Z156 12)⟩,⟨Z1254,(R Z4640 u103 103),Z1254,Z1254⟩,⟨Z2033,(R Z5579 u112 112),Z2033,Z2033⟩,⟨Z2785,(R Z6056 u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z3818,(R Z7549 u44 44),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1448,(R Z5347 u112 112),Z1448,Z1448⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z5657 u96 96),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z2946,(R Z6456 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z927,Z4321,(R (R Z7715 u28 28) u44 44),Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5430,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),(R Z5741 u96 96),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3049,Z6704,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3384,Z7086,(R u65 Z31 65)⟩,⟨Z1128,(R Z4520 u96 96),Z1128,Z1128⟩,⟨(R u109 Z1906 109),(R Z5525 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2675,(R Z5834 u103 103),Z2675,Z2675⟩⟩,⟨⟨(R u14 Z255 14),Z3651,(R (R Z7319 u64 64) u128 128),(R u14 Z255 14)⟩,⟨Z1327,(R Z4671 u106 106),Z1327,Z1327⟩,⟨Z2083,Z5596,Z2083,Z2083⟩,⟨Z2815,Z6132,Z2815,Z2815⟩⟩,⟨⟨(R u12 Z522 12),Z3861,(R Z7590 u44 44),(R u12 Z522 12)⟩,⟨(R u93 Z1484 93),(R Z5371 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),(R (R Z5680 u103 103) u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2976,(R Z6520 u28 28),Z2976,Z2976⟩⟩,⟨⟨Z967,Z4353,Z7745,Z967⟩,⟨Z1754,Z5448,Z1754,Z1754⟩,⟨(R u49 Z2528 49),Z5759,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3093,(R Z6821 u88 88),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3493,Z7139,(R u65 Z64 65)⟩,⟨Z1165,(R Z4546 u96 96),Z1165,Z1165⟩,⟨Z1957,(R Z5541 u96 96),Z1957,Z1957⟩,⟨Z2742,(R Z5853 u112 112),Z2742,Z2742⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z3716,Z7495,(R (R Z321 u8 8) u15 15)⟩,⟨Z1351,Z4711,Z1351,Z1351⟩,⟨(R Z2162 u44 44),(R Z5618 u106 106),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2844,(R Z6208 u44 44),Z2844,Z2844⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z3885,(R Z7643 u88 88),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1505 29),Z5389,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5700 u112 112),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3005,Z6584,Z3005,Z3005⟩⟩,⟨⟨Z995,(R Z4392 u103 103),(R (R (R Z7802 u44 44) u64 64) u128 128),Z995⟩,⟨Z1799,Z5464,Z1799,Z1799⟩,⟨Z2575,(R Z5781 u112 112),Z2575,Z2575⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6848,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3545,(R (R Z7227 u28 28) u88 88),(R u1 Z103 1)⟩,⟨(R Z1199 u88 88),Z4584,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1981,(R Z5563 u103 103),Z1981,Z1981⟩,⟨Z2769,(R Z5984 u88 88),Z2769,Z2769⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3767,(R Z7519 u28 28),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1388,Z5325,Z1388,Z1388⟩,⟨Z2225,(R Z5637 u106 106),Z2225,Z2225⟩,⟨Z2878,Z6364,Z2878,Z2878⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4282 u103 103),(R (R (R (R Z7672 u44 44) u64 64) u88 88) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1568 29),(R Z5410 u112 112),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z5725 u96 96) u103 103) u106 106),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3030,(R Z6640 u44 44),Z3030,Z3030⟩⟩,⟨⟨Z1030,(R Z4428 u96 96),Z1030,Z1030⟩,⟨Z1831,(R Z5487 u103 103),Z1831,Z1831⟩,⟨(R u113 Z2613 113),(R Z5799 u106 106),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3237,(R Z6910 u44 44),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3339,Z7011,(R u65 Z19 65)⟩,⟨Z1091,(R Z4484 u103 103),Z1091,Z1091⟩,⟨Z1864,Z5512,Z1864,Z1864⟩,⟨Z2661,(R (R Z5822 u103 103) u106 106),Z2661,Z2661⟩⟩,⟨⟨(R u72 Z174 72),Z3619,(R (R Z7271 u64 64) u128 128),(R u72 Z174 72)⟩,⟨(R u29 Z1267 29),(R Z4648 u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2041,Z5583,Z2041,Z2041⟩,⟨Z2791,Z6072,Z2791,Z2791⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z3827,Z7555,(R u14 (R u12 Z472 12) 14)⟩,⟨(R Z1463 u76 76),Z5354,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2300 45),(R Z5662 u96 96),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2952,(R Z6472 u88 88),Z2952,Z2952⟩⟩,⟨⟨Z931,(R Z4326 u96 96),(R (R (R Z7726 u28 28) u64 64) u128 128),Z931⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5435 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z5745 u96 96) u112 112),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3054,(R (R Z6747 u64 64) u128 128),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3434,Z7091,(R u1 Z36 1)⟩,⟨(R Z1142 u88 88),(R (R Z4526 u96 96) u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1925,Z5529,Z1925,Z1925⟩,⟨Z2679,(R Z5839 u106 106),Z2679,Z2679⟩⟩,⟨⟨(R u14 Z267 14),Z3677,(R (R Z7336 u44 44) u88 88),(R u14 Z267 14)⟩,⟨Z1335,Z4680,Z1335,Z1335⟩,⟨(R u45 Z2095 45),(R (R Z5600 u96 96) u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2822,Z6148,Z2822,Z2822⟩⟩,⟨⟨(R u79 Z555 79),Z3873,(R Z7614 u44 44),(R u79 Z555 79)⟩,⟨(R u93 Z1489 93),(R Z5375 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),(R Z5685 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2987,Z6536,Z2987,Z2987⟩⟩,⟨⟨Z971,Z4366,(R (R Z7758 u64 64) u128 128),Z971⟩,⟨Z1761,Z5452,Z1761,Z1761⟩,⟨(R u49 Z2532 49),(R Z5764 u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3100 u128 128),(R Z6829 u28 28),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3500,(R (R Z7162 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1171,(R Z4551 u96 96),Z1171,Z1171⟩,⟨Z1964,(R Z5551 u103 103),Z1964,Z1964⟩,⟨Z2748,(R Z5863 u112 112),Z2748,Z2748⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z3738,(R (R Z7501 u28 28) u88 88),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1356,Z4716,Z1356,Z1356⟩,⟨Z2205,Z5623,Z2205,Z2205⟩,⟨Z2852,Z6220,Z2852,Z2852⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z3958,(R (R (R Z7651 u64 64) u88 88) u128 128),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1509 29),(R Z5393 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2383 45),(R (R Z5709 u96 96) u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3011,(R (R Z6599 u64 64) u128 128),Z3011,Z3011⟩⟩,⟨⟨Z1002,(R Z4404 u112 112),Z7813,Z1002⟩,⟨(R Z1813 u103 103),Z5475,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2579 49),Z5787,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3183,(R Z6856 u44 44),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3564,(R Z7232 u88 88),(R u65 Z117 65)⟩,⟨Z1205,(R Z4602 u112 112),Z1205,Z1205⟩,⟨Z1987,(R (R Z5567 u106 106) u112 112),Z1987,Z1987⟩,⟨Z2773,Z6000,Z2773,Z2773⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3793,Z7525,(R u80 (R u72 Z397 72) 80)⟩,⟨Z1396,Z5331,Z1396,Z1396⟩,⟨Z2235,Z5642,Z2235,Z2235⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z6408 u28 28),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z883,(R Z4294 u112 112),(R (R (R Z7686 u64 64) u88 88) u128 128),Z883⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5414,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2491 49),(R (R Z5729 u96 96) u103 103),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3034,(R (R (R Z6652 u44 44) u64 64) u128 128),Z3034,Z3034⟩⟩,⟨⟨(R Z1037 u88 88),(R Z4440 u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1845,(R Z5493 u106 106),Z1845,Z1845⟩,⟨(R u113 Z2617 113),Z5803,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨(R Z3260 u128 128),(R Z6948 u28 28),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3355,Z7039,(R u65 Z23 65)⟩,⟨Z1107,Z4502,Z1107,Z1107⟩,⟨Z1868,(R Z5516 u112 112),Z1868,Z1868⟩,⟨Z2665,(R Z5826 u103 103),Z2665,Z2665⟩⟩,⟨⟨(R Z191 u76 76),Z3635,(R (R Z7286 u64 64) u128 128),(R Z191 u76 76)⟩,⟨(R u93 Z1287 93),(R (R Z4655 u106 106) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2053 u8 8),(R Z5587 u96 96),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2796,Z6088,Z2796,Z2796⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z3843,(R Z7570 u88 88),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1469 29),Z5361,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2306 45),Z5671,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2961,(R Z6488 u88 88),Z2961,Z2961⟩⟩,⟨⟨Z936,Z4336,Z7733,Z936⟩,⟨Z1729,Z5439,Z1729,Z1729⟩,⟨(R u113 Z2519 113),(R Z5749 u96 96),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R Z6805 u64 64) u128 128),(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3452,(R (R Z7107 u28 28) u88 88),(R u1 Z40 1)⟩,⟨Z1146,(R (R Z4533 u96 96) u112 112),Z1146,Z1146⟩,⟨Z1937,(R Z5533 u96 96),Z1937,Z1937⟩,⟨(R u113 Z2708 113),(R (R Z5845 u106 106) u112 112),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3691,(R (R (R Z7382 u44 44) u64 64) u128 128),(R u72 Z285 72)⟩,⟨Z1342,(R Z4696 u112 112),Z1342,Z1342⟩,⟨(R u109 Z2128 109),(R Z5604 u96 96),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2835,Z6164,Z2835,Z2835⟩⟩,⟨⟨(R u12 Z567 12),Z3877,(R (R Z7634 u28 28) u88 88),(R u12 Z567 12)⟩,⟨(R u93 Z1495 93),Z5380,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),(R Z5690 u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z2995 u106 106),Z6552,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨Z984,Z4372,Z7770,Z984⟩,⟨Z1770,(R (R Z5456 u96 96) u103 103),Z1770,Z1770⟩,⟨(R u113 Z2552 113),(R (R Z5769 u106 106) u112 112),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3104 u128 128),(R (R (R Z6838 u28 28) u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3512,Z7202,(R u1 Z89 1)⟩,⟨Z1187,(R Z4559 u103 103),Z1187,Z1187⟩,⟨Z1969,Z5555,Z1969,Z1969⟩,⟨Z2752,(R Z5867 u112 112),Z2752,Z2752⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z3758,(R Z7506 u88 88),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1360,Z4732,Z1360,Z1360⟩,⟨(R Z2212 u44 44),(R (R Z5627 u103 103) u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2861 u64 64),Z6256,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z4262,(R (R (R Z7659 u64 64) u88 88) u128 128),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u93 Z1535 93),(R Z5400 u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2394 45),(R (R Z5717 u96 96) u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3017,Z6612,Z3017,Z3017⟩⟩,⟨⟨(R Z1015 u28 28),Z4414,(R (R (R Z7829 u44 44) u64 64) u128 128),(R Z1015 u28 28)⟩,⟨Z1818,Z5479,Z1818,Z1818⟩,⟨(R u49 Z2589 49),(R (R Z5791 u103 103) u112 112),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R Z3208 u128 128),(R (R (R Z6868 u44 44) u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,(R (R (R Z7237 u64 64) u88 88) u128 128),(R u65 Z127 65)⟩,⟨Z1212,Z4612,Z1212,Z1212⟩,⟨Z1998,(R Z5571 u106 106),Z1998,Z1998⟩,⟨Z2777,Z6016,Z2777,Z2777⟩⟩,⟨⟨(R u1 Z414 1),Z3800,(R (R Z7530 u64 64) u128 128),(R u1 Z414 1)⟩,⟨Z1407,Z5336,Z1407,Z1407⟩,⟨Z2239,(R Z5646 u112 112),Z2239,Z2239⟩,⟨(R u49 Z2901 49),(R Z6424 u44 44),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z907,Z4300,(R (R Z7690 u28 28) u44 44),Z907⟩,⟨(R (R Z1628 u28 28) u64 64),Z5422,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u49 Z2498 49),(R (R (R Z5733 u96 96) u106 106) u112 112),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3041,Z6668,Z3041,Z3041⟩⟩,⟨⟨(R Z1041 u88 88),(R Z4449 u112 112),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1849,Z5498,Z1849,Z1849⟩,⟨Z2645,(R Z5807 u112 112),Z2645,Z2645⟩,⟨Z3318,Z6953,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3373,Z7082,(R u65 Z27 65)⟩,⟨Z1116,(R Z4514 u96 96),Z1116,Z1116⟩,⟨(R u45 Z1879 45),Z5520,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2671,(R (R Z5830 u103 103) u112 112),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z227 65),Z3642,Z7310,(R u65 Z227 65)⟩,⟨Z1304,(R Z4664 u106 106),Z1304,Z1304⟩,⟨(R u72 Z2069 72),(R Z5591 u106 106),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2804,Z6108,Z2804,Z2804⟩⟩,⟨⟨Z512,Z3850,(R (R (R Z7577 u64 64) u88 88) u128 128),Z512⟩,⟨(R u29 Z1474 29),(R (R Z5366 u96 96) u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2314 109),(R Z5675 u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2968,(R Z6504 u28 28),Z2968,Z2968⟩⟩,⟨⟨Z957,(R Z4344 u106 106),Z7737,Z957⟩,⟨Z1736,(R Z5443 u96 96),Z1736,Z1736⟩,⟨(R u49 Z2524 49),(R Z5753 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3086,(R (R Z6817 u64 64) u128 128),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3458,(R (R Z7121 u28 28) u44 44),(R u1 Z44 1)⟩,⟨Z1154,(R Z4538 u96 96),Z1154,Z1154⟩,⟨Z1946,(R (R Z5537 u96 96) u112 112),Z1946,Z1946⟩,⟨Z2731,(R Z5849 u106 106),Z2731,Z2731⟩⟩,⟨⟨(R Z298 u78 78),Z3708,(R Z7490 u28 28),(R Z298 u78 78)⟩,⟨Z1347,(R Z4704 u112 112),Z1347,Z1347⟩,⟨Z2156,(R Z5609 u103 103),Z2156,Z2156⟩,⟨(R Z2839 u103 103),(R Z6188 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z3881,(R (R Z7638 u28 28) u88 88),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1501 29),(R Z5385 u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2335 45),Z5696,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2999,(R (R Z6568 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z989,(R Z4380 u96 96),(R (R Z7786 u64 64) u128 128),Z989⟩,⟨Z1787,(R Z5460 u96 96),Z1787,Z1787⟩,⟨(R u113 Z2556 113),Z5775,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6842,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3528,Z7206,(R u1 Z99 1)⟩,⟨(R Z1195 u88 88),(R Z4569 u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1974,(R (R Z5559 u103 103) u106 106),Z1974,Z1974⟩,⟨Z2762,Z5960,Z2762,Z2762⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3762,(R Z7513 u28 28),(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z1382 u28 28),(R Z5320 u106 106),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2220,(R Z5632 u106 106),Z2220,Z2220⟩,⟨(R Z2866 u64 64),Z6280,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4276,(R (R (R Z7666 u64 64) u88 88) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1555 29),Z5406,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z5721 u96 96),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3023,Z6624,Z3023,Z3023⟩⟩,⟨⟨Z1023,Z4420,(R (R Z7839 u64 64) u128 128),Z1023⟩,⟨Z1824,(R (R Z5483 u103 103) u112 112),Z1824,Z1824⟩,⟨(R u113 Z2603 113),(R Z5795 u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R Z3232 u64 64),(R (R Z6883 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3595,(R (R Z7241 u28 28) u44 44),Z139⟩,⟨Z1223,(R (R Z4624 u103 103) u106 106),Z1223,Z1223⟩,⟨Z2003,Z5575,Z2003,Z2003⟩,⟨Z2781,Z6032,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z446 65),Z3811,(R (R Z7538 u64 64) u128 128),(R u65 Z446 65)⟩,⟨Z1411,Z5342,Z1411,Z1411⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z5652,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u113 Z2927 113),Z6440,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z922,Z4312,(R (R (R Z7704 u28 28) u64 64) u128 128),Z922⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5426 u112 112),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2507 113),(R (R Z5737 u96 96) u106 106),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3045,(R (R Z6688 u64 64) u128 128),Z3045,Z3045⟩⟩,⟨⟨(R u29 Z1057 29),Z4454,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1854,(R Z5502 u112 112),Z1854,Z1854⟩,⟨Z2649,Z5811,Z2649,Z2649⟩,⟨Z3325,(R (R Z6975 u44 44) u88 88),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3333,(R (R Z7000 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u93 Z1082 93),Z4468,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1860,Z5508,Z1860,Z1860⟩,⟨Z2654,(R (R Z5819 u103 103) u106 106),Z2654,Z2654⟩⟩,⟨⟨(R u12 Z161 12),Z3616,Z7257,(R u12 Z161 12)⟩,⟨(R u29 Z1255 29),(R Z4642 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2035,(R Z5580 u112 112),Z2035,Z2035⟩,⟨Z2786,(R Z6060 u28 28),Z2786,Z2786⟩⟩,⟨⟨(R u14 Z466 14),Z3821,(R Z7550 u44 44),(R u14 Z466 14)⟩,⟨Z1454,Z5350,Z1454,Z1454⟩,⟨(R u45 Z2297 45),(R (R Z5658 u96 96) u112 112),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2947,(R Z6460 u88 88),Z2947,Z2947⟩⟩,⟨⟨Z928,Z4322,(R (R Z7716 u28 28) u44 44),Z928⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5431,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),(R Z5742 u96 96),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3050,(R (R Z6708 u64 64) u128 128),Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3385,(R Z7088 u44 44),(R u65 Z32 65)⟩,⟨Z1139,(R (R Z4522 u96 96) u103 103),Z1139,Z1139⟩,⟨(R u109 Z1917 109),Z5526,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2676,(R Z5835 u103 103),Z2676,Z2676⟩⟩,⟨⟨(R u14 Z256 14),Z3656,Z7324,(R u14 Z256 14)⟩,⟨(R Z1328 u28 28),(R Z4672 u106 106),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u45 Z2084 45),Z5597,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2817,Z6136,Z2817,Z2817⟩⟩,⟨⟨(R u79 Z550 79),Z3864,(R (R Z7596 u64 64) u128 128),(R u79 Z550 79)⟩,⟨(R u93 Z1485 93),(R Z5372 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),(R Z5681 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2979,(R Z6524 u28 28),Z2979,Z2979⟩⟩,⟨⟨Z968,Z4354,(R (R Z7747 u64 64) u128 128),Z968⟩,⟨Z1757,(R Z5449 u112 112),Z1757,Z1757⟩,⟨(R u49 Z2529 49),Z5760,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3094,(R (R Z6822 u44 44) u88 88),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3495,(R (R Z7144 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1167,(R Z4548 u96 96),Z1167,Z1167⟩,⟨Z1960,Z5542,Z1960,Z1960⟩,⟨Z2743,(R Z5854 u112 112),Z2743,Z2743⟩⟩,⟨⟨(R (R Z322 u8 8) u15 15),Z3722,Z7497,(R (R Z322 u8 8) u15 15)⟩,⟨Z1353,Z4712,Z1353,Z1353⟩,⟨Z2189,Z5619,Z2189,Z2189⟩,⟨Z2846,Z6212,Z2846,Z2846⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z3886,(R Z7644 u88 88),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5390 u103 103) u106 106),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2363 109),(R Z5701 u112 112),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3006,Z6588,Z3006,Z3006⟩⟩,⟨⟨Z996,(R Z4396 u106 106),(R (R Z7807 u64 64) u128 128),Z996⟩,⟨Z1800,(R Z5468 u112 112),Z1800,Z1800⟩,⟨(R u49 Z2576 49),(R Z5782 u112 112),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3158,(R Z6849 u44 44),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3547,(R Z7228 u88 88),(R u1 Z104 1)⟩,⟨Z1200,Z4588,Z1200,Z1200⟩,⟨Z1983,(R Z5564 u103 103),Z1983,Z1983⟩,⟨Z2770,(R Z5988 u28 28),Z2770,Z2770⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3771,(R (R (R Z7521 u28 28) u64 64) u128 128),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1390,Z5328,Z1390,Z1390⟩,⟨Z2230,(R Z5638 u112 112),Z2230,Z2230⟩,⟨(R Z2887 u128 128),Z6367,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4284 u103 103),(R (R (R Z7677 u64 64) u88 88) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5411 u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z5726 u96 96) u103 103),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3031,(R Z6644 u44 44),Z3031,Z3031⟩⟩,⟨⟨Z1031,Z4432,Z1031,Z1031⟩,⟨Z1834,(R (R Z5489 u106 106) u112 112),Z1834,Z1834⟩,⟨(R u113 Z2614 113),(R Z5800 u106 106),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3254,Z6918,Z3254,Z3254⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3341,(R (R Z7015 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1095,(R Z4486 u106 106),Z1095,Z1095⟩,⟨Z1865,(R Z5513 u103 103),Z1865,Z1865⟩,⟨Z2662,(R (R Z5823 u103 103) u112 112),Z2662,Z2662⟩⟩,⟨⟨(R u72 Z179 72),Z3620,(R Z7272 u44 44),(R u72 Z179 72)⟩,⟨Z1278,(R Z4650 u106 106),Z1278,Z1278⟩,⟨Z2042,Z5584,Z2042,Z2042⟩,⟨Z2793,(R Z6076 u44 44),Z2793,Z2793⟩⟩,⟨⟨(R u12 Z475 12),Z3829,(R (R Z7556 u64 64) u128 128),(R u12 Z475 12)⟩,⟨(R (R Z1464 u76 76) u96 96),Z5357,(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u45 Z2302 45),(R Z5664 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2957,(R Z6476 u88 88),Z2957,Z2957⟩⟩,⟨⟨Z932,(R Z4328 u96 96),(R (R (R Z7729 u28 28) u64 64) u128 128),Z932⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5436 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z5746 u96 96) u112 112),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z6752 u88 88),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3437,Z7092,(R u1 Z37 1)⟩,⟨(R Z1143 u88 88),(R (R Z4528 u96 96) u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1931,Z5530,Z1931,Z1931⟩,⟨Z2680,(R Z5842 u106 106),Z2680,Z2680⟩⟩,⟨⟨(R Z270 u8 8),Z3680,(R (R (R Z7342 u64 64) u88 88) u128 128),(R Z270 u8 8)⟩,⟨Z1336,Z4686,Z1336,Z1336⟩,⟨Z2107,(R (R Z5601 u96 96) u106 106),Z2107,Z2107⟩,⟨Z2828,Z6152,Z2828,Z2828⟩⟩,⟨⟨(R u79 Z556 79),Z3874,(R (R (R Z7617 u44 44) u64 64) u128 128),(R u79 Z556 79)⟩,⟨(R u93 Z1490 93),Z5376,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5686 u103 103),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z2990,Z6540,Z2990,Z2990⟩⟩,⟨⟨Z979,Z4368,(R (R Z7762 u64 64) u128 128),Z979⟩,⟨(R Z1762 u106 106),Z5453,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2549 113),(R Z5766 u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3101 u128 128),(R Z6830 u28 28),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3501,(R (R Z7166 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1172,(R Z4552 u96 96),Z1172,Z1172⟩,⟨Z1966,(R Z5552 u106 106),Z1966,Z1966⟩,⟨Z2749,(R Z5864 u112 112),Z2749,Z2749⟩⟩,⟨⟨(R u72 Z329 72),Z3739,(R Z7502 u88 88),(R u72 Z329 72)⟩,⟨Z1357,Z4720,Z1357,Z1357⟩,⟨Z2206,Z5624,Z2206,Z2206⟩,⟨Z2853,Z6228,Z2853,Z2853⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z3963,(R Z7652 u88 88),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5395 u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2384 45),(R Z5711 u96 96),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3012,(R (R Z6600 u64 64) u128 128),Z3012,Z3012⟩⟩,⟨⟨Z1005,Z4406,(R (R Z7814 u64 64) u128 128),Z1005⟩,⟨(R Z1814 u103 103),(R Z5476 u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2586 49),Z5788,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R Z3205 u128 128),Z6857,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3566,(R Z7233 u88 88),(R u65 Z118 65)⟩,⟨Z1206,(R Z4604 u112 112),Z1206,Z1206⟩,⟨Z1990,(R Z5568 u106 106),Z1990,Z1990⟩,⟨Z2774,(R Z6004 u44 44),Z2774,Z2774⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3794,Z7527,(R (R u72 Z402 72) u88 88)⟩,⟨Z1400,(R Z5333 u106 106),Z1400,Z1400⟩,⟨Z2236,(R Z5643 u112 112),Z2236,Z2236⟩,⟨(R (R Z2891 u88 88) u128 128),Z6412,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z894,(R Z4296 u112 112),(R (R (R Z7687 u64 64) u88 88) u128 128),Z894⟩,⟨(R u93 Z1594 93),Z5417,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2494 49),(R (R Z5730 u96 96) u103 103),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3035,Z6656,Z3035,Z3035⟩⟩,⟨⟨(R Z1038 u88 88),(R Z4442 u106 106),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1846,(R Z5494 u112 112),Z1846,Z1846⟩,⟨Z2626,Z5804,Z2626,Z2626⟩,⟨(R Z3261 u128 128),Z6949,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3357,(R Z7042 u28 28),(R u65 Z24 65)⟩,⟨Z1108,Z4506,Z1108,Z1108⟩,⟨Z1869,Z5517,Z1869,Z1869⟩,⟨Z2666,(R Z5827 u103 103),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z195 1),Z3637,Z7307,(R u1 Z195 1)⟩,⟨(R u93 Z1292 93),(R (R Z4656 u106 106) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2055 u8 8),Z5588,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2797,Z6092,Z2797,Z2797⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z3845,(R (R Z7571 u44 44) u88 88),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1470 29),(R Z5363 u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2307 45),(R Z5672 u103 103),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2962,(R (R (R Z6492 u64 64) u88 88) u128 128),Z2962,Z2962⟩⟩,⟨⟨Z941,(R Z4338 u103 103),(R Z7734 u44 44),Z941⟩,⟨Z1733,Z5440,Z1733,Z1733⟩,⟨(R u113 Z2521 113),(R Z5750 u96 96),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),(R Z6806 u88 88),(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3454,(R (R Z7111 u44 44) u88 88),(R u1 Z41 1)⟩,⟨(R Z1147 u88 88),(R (R Z4534 u96 96) u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1940,(R (R Z5534 u96 96) u103 103),Z1940,Z1940⟩,⟨(R u113 Z2714 113),(R (R Z5846 u106 106) u112 112),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3697,(R (R Z7391 u64 64) u128 128),(R u72 Z286 72)⟩,⟨Z1344,(R Z4698 u112 112),Z1344,Z1344⟩,⟨(R Z2133 u106 106),(R Z5605 u96 96),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2836 u103 103),(R (R Z6168 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z3878,(R (R Z7635 u28 28) u88 88),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1497 93),Z5381,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2332 45),(R Z5692 u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z2996 u106 106),Z6556,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨Z985,Z4374,(R (R Z7775 u64 64) u128 128),Z985⟩,⟨Z1782,(R (R Z5457 u96 96) u106 106),Z1782,Z1782⟩,⟨(R u113 Z2553 113),(R Z5770 u106 106),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3105,Z6839,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3514,(R Z7203 u88 88),(R u1 Z90 1)⟩,⟨Z1190,(R Z4560 u103 103),Z1190,Z1190⟩,⟨Z1971,Z5556,Z1971,Z1971⟩,⟨Z2754,(R Z5868 u112 112),Z2754,Z2754⟩⟩,⟨⟨(R u79 Z340 79),Z3759,(R Z7508 u88 88),(R u79 Z340 79)⟩,⟨Z1375,(R Z5316 u96 96),Z1375,Z1375⟩,⟨(R Z2214 u44 44),(R Z5628 u103 103),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z2862 u64 64),Z6260,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),(R Z4270 u96 96),(R (R Z7660 u44 44) u88 88),(R u80 (R u79 Z759 79) 80)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5401 u106 106),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u45 Z2396 45),(R (R Z5718 u96 96) u106 106),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3018,Z6615,Z3018,Z3018⟩⟩,⟨⟨Z1017,Z4416,(R (R (R Z7831 u44 44) u64 64) u128 128),Z1017⟩,⟨Z1819,Z5480,Z1819,Z1819⟩,⟨(R u49 Z2590 49),(R Z5792 u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3209,(R (R Z6873 u64 64) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3575,(R Z7238 u28 28),(R u65 Z128 65)⟩,⟨Z1214,Z4614,Z1214,Z1214⟩,⟨Z1999,(R Z5572 u112 112),Z1999,Z1999⟩,⟨Z2778,Z6020,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z415 1),Z3803,(R Z7532 u44 44),(R u1 Z415 1)⟩,⟨Z1408,Z5339,Z1408,Z1408⟩,⟨Z2240,Z5647,Z2240,Z2240⟩,⟨(R u49 Z2902 49),Z6428,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z908,Z4304,(R Z7691 u28 28),Z908⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5423 u103 103),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2499 49),(R (R Z5734 u96 96) u106 106),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3042,(R (R Z6672 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨Z1042,(R Z4450 u112 112),Z1042,Z1042⟩,⟨Z1851,(R Z5499 u112 112),Z1851,Z1851⟩,⟨Z2646,(R Z5808 u112 112),Z2646,Z2646⟩,⟨Z3319,Z6957,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3375,(R Z7083 u88 88),(R u65 Z28 65)⟩,⟨Z1117,(R Z4516 u96 96),Z1117,Z1117⟩,⟨(R u45 Z1885 45),(R Z5521 u96 96),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2672,(R (R Z5831 u103 103) u112 112),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z232 65),Z3644,Z7311,(R u65 Z232 65)⟩,⟨Z1307,(R Z4666 u106 106),Z1307,Z1307⟩,⟨(R u72 Z2072 72),Z5592,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2807,Z6120,Z2807,Z2807⟩⟩,⟨⟨(R u12 Z515 12),Z3854,(R (R Z7581 u28 28) u44 44),(R u12 Z515 12)⟩,⟨(R u29 Z1476 29),(R Z5367 u96 96),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2315 109),Z5676,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2970,(R (R Z6508 u28 28) u44 44),Z2970,Z2970⟩⟩,⟨⟨Z959,Z4346,(R (R Z7740 u64 64) u128 128),Z959⟩,⟨Z1737,Z5445,Z1737,Z1737⟩,⟨(R u49 Z2525 49),(R Z5754 u106 106),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3087,(R (R Z6818 u28 28) u88 88),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,(R (R (R Z7127 u28 28) u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z1155,(R Z4540 u96 96),Z1155,Z1155⟩,⟨Z1948,(R Z5538 u96 96),Z1948,Z1948⟩,⟨Z2734,(R Z5850 u106 106),Z2734,Z2734⟩⟩,⟨⟨Z300,Z3710,Z7491,Z300⟩,⟨Z1348,(R Z4706 u112 112),Z1348,Z1348⟩,⟨(R Z2158 u44 44),(R Z5612 u112 112),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2840,(R Z6191 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z3882,(R (R Z7639 u28 28) u88 88),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1502 29),Z5386,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5697,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3000,Z6572,Z3000,Z3000⟩⟩,⟨⟨Z990,Z4382,(R (R Z7790 u64 64) u128 128),Z990⟩,⟨Z1788,(R Z5461 u96 96),Z1788,Z1788⟩,⟨(R u113 Z2557 113),Z5778,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6843,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3531,(R Z7208 u44 44),(R u1 Z100 1)⟩,⟨(R Z1196 u88 88),(R Z4572 u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1975,(R Z5560 u103 103),Z1975,Z1975⟩,⟨Z2763,Z5964,Z2763,Z2763⟩⟩,⟨⟨(R u72 Z383 72),Z3763,(R (R Z7515 u28 28) u44 44),(R u72 Z383 72)⟩,⟨(R Z1383 u28 28),Z5321,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2222,(R (R Z5633 u106 106) u112 112),Z2222,Z2222⟩,⟨Z2867,Z6284,Z2867,Z2867⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4277,(R (R Z7667 u44 44) u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1557 29),Z5407,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z5722 u96 96),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3026,(R (R Z6628 u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨Z1024,Z4422,(R (R Z7845 u64 64) u128 128),Z1024⟩,⟨Z1825,(R Z5484 u103 103),Z1825,Z1825⟩,⟨(R u113 Z2604 113),(R Z5796 u106 106),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨(R Z3233 u64 64),Z6887,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3596,(R Z7242 u28 28),Z141⟩,⟨(R Z1224 u8 8),(R Z4628 u103 103),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2030,Z5576,Z2030,Z2030⟩,⟨Z2782,Z6036,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z447 65),Z3813,(R (R Z7545 u64 64) u128 128),(R u65 Z447 65)⟩,⟨Z1412,Z5343,Z1412,Z1412⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z5654 u96 96),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u113 Z2933 113),Z6444,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z923,Z4313,(R Z7706 u28 28),Z923⟩,⟨Z1659,Z5427,Z1659,Z1659⟩,⟨(R u113 Z2508 113),(R (R Z5738 u96 96) u112 112),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3046,Z6692,Z3046,Z3046⟩⟩,⟨⟨Z1065,Z4458,Z1065,Z1065⟩,⟨Z1855,Z5503,Z1855,Z1855⟩,⟨Z2650,Z5812,Z2650,Z2650⟩,⟨Z3326,(R Z6977 u88 88),Z3326,Z3326⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37038 ok37038)
