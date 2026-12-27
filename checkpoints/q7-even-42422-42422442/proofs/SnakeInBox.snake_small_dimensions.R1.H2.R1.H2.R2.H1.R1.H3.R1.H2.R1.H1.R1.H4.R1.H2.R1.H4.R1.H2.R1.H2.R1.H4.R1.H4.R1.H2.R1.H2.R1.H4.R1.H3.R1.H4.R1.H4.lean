import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1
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
private def s28941 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878297595452440606) (lf 9002983986652628320312) (lf 57349)) (node (lf 130304812884133) (lf 85768350040092) (lf 130304812884133) (lf 130304812884133)) (node (lf 64327135158341) (lf 963870381587398710) (lf 64327135158341) (lf 64327135158341)) (node (lf 113039213249465437307715638) (lf 138005084799024) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1215997189164187654) (lf 1144008871808360492) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 134702859460757) (lf 954849989938020382) (lf 134702859460757) (lf 134702859460757)) (node (lf 1810587) (lf 1135024762163740748) (lf 1810587) (lf 1810587)) (node (lf 3187075) (lf 1108015261108060268) (lf 3187075) (lf 3187075))) (node (node (lf 1302683) (lf 105564055797824) (lf 1302683) (lf 1302683)) (node (lf 417819) (lf 783720898263105580) (lf 417819) (lf 417819)) (node (lf 7047258149) (lf 91269867290636) (lf 7047258149) (lf 7047258149)) (node (lf 3408183) (lf 1108015258624950280) (lf 3408183) (lf 3408183))) (node (node (lf 100616656707719) (lf 139646433230915) (lf 100616656707719) (lf 100616656707719)) (node (lf 11806208975238779568176) (lf 864786793483468846) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 110016824881924623630434348) (lf 1130504671606538262) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3195245) (lf 8781695096670051434518) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1597587) (lf 89620801650718) (lf 9076861061328427384936) (lf 1597587)) (node (lf 91277957943850287122169894) (lf 1144000075715706908) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8117540287063797563540) (lf 1144014369366868022) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577896633) (lf 1107986673805738040) (lf 16577896633) (lf 16577896633))) (node (node (lf 46732801187861) (lf 95663954616366) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 774711499985092648) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369941) (lf 1135024762163822678) (lf 8389369941) (lf 8389369941)) (node (lf 3178765) (lf 972859988789870600) (lf 3178765) (lf 3178765))) (node (node (lf 10551960982613777399830) (lf 117660831105096) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2056363) (lf 819749697698054188) (lf 2056363) (lf 2056363)) (node (lf 1892455) (lf 138005219033100) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 828743699054886926) (lf 3178821) (lf 3178821))) (node (node (lf 31339370061863) (lf 711654509474201628) (lf 31339370061863) (lf 31339370061863)) (node (lf 97926681115941660810297348) (lf 1135002771931398190) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040943791) (lf 1130538756467507222) (lf 16040943791) (lf 16040943791)) (node (lf 3187075) (lf 7305739405685070168100) (lf 3187075) (lf 3187075)))) (node (node (node (lf 107763146588293) (lf 819747494782369827) (lf 107763146588293) (lf 107763146588293)) (node (lf 62126769446953) (lf 7895990176750040891422) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804116066455) (lf 954868681635692608) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089211) (lf 1130522267014070342) (lf 2089211) (lf 2089211))) (node (node (lf 5838921751) (lf 98963563241524) (lf 5838921751) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 7084369471799921393704) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967038111) (lf 85222217662472) (lf 14967038111) (lf 14967038111)) (node (lf 3408159) (lf 101158828245000) (lf 3408159) (lf 3408159))) (node (node (lf 1351717) (lf 7516815395) (lf 1351717) (lf 1351717)) (node (lf 12953559197) (lf 1135001672419442732) (lf 12953559197) (lf 12953559197)) (node (lf 16040911047) (lf 130852286480398) (lf 16040911047) (lf 16040911047)) (node (lf 3375445) (lf 7231871355800711905300) (lf 3375445) (lf 3375445))) (node (node (lf 101716168335525) (lf 7895990175650529263644) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933166964805) (lf 9371810779537410097204) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990771) (lf 1130504672680280102) (lf 1990771) (lf 1990771)) (node (lf 878288799225069596) (lf 8560172046994641551398) (lf 878288799225069596) (lf 878288799225069596)))) (node (node (node (lf 4899020807) (lf 819749701120606252) (lf 4899020807) (lf 4899020807)) (node (lf 31339638579221) (lf 864777994974527518) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973385289) (lf 1135023662652096584) (lf 5973385289) (lf 5973385289)) (node (lf 1148555360443678942) (lf 1130534362850115672) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 5972877333) (lf 100063074869302) (lf 5972877333) (lf 5972877333)) (node (lf 12953526455) (lf 1144006672785145896) (lf 12953526455) (lf 12953526455)) (node (lf 1876131) (lf 138004279394312) (lf 1876131) (lf 1876131)) (node (lf 3326247) (lf 1044942872669356040) (lf 3326247) (lf 3326247))) (node (node (lf 125906229436549) (lf 1144030862041055299) (lf 125906229436549) (lf 125906229436549)) (node (lf 4228243487) (lf 1144008871808729132) (lf 4228243487) (lf 4228243487)) (node (lf 128108541542568) (lf 1130512368053829652) (lf 128108541542568) (lf 128108541542568)) (node (lf 3408225) (lf 6789149499130388987926) (lf 3408225) (lf 3408225))) (node (node (lf 15772016811) (lf 9371765730346996776988) (lf 15772016811) (lf 15772016811)) (node (lf 12249052438445024641036) (lf 98963563479092) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16980549845) (lf 101165472088112) (lf 16980549845) (lf 16980549845)) (node (lf 954848888547205148) (lf 1062958370958917680) (lf 954848888547205148) (lf 954848888547205148))))) (node (node (node (node (lf 286731) (lf 878301993499017246) (lf 8560262135479863541828) (lf 286731)) (node (lf 129754989961386) (lf 7896161312436369653788) (lf 129754989961386) (lf 129754989961386)) (node (lf 64327135043605) (lf 7896161326730020814902) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783975) (lf 1130511270958104632) (lf 17114783975) (lf 17114783975))) (node (node (lf 10134659219) (lf 878301994572759086) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 9298122870339612098590) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728715) (lf 139646433230924) (lf 1728715) (lf 1728715)) (node (lf 3293443) (lf 1108016360619688046) (lf 3293443) (lf 3293443))) (node (node (lf 51129237020685) (lf 105560633008192) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548467) (lf 783720900679024684) (lf 1548467) (lf 1548467)) (node (lf 7852564517) (lf 107762541953036) (lf 7852564517) (lf 7852564517)) (node (lf 3522871) (lf 82466593488908) (lf 3522871) (lf 3522871))) (node (node (lf 127005875364007) (lf 138551552344176) (lf 127005875364007) (lf 127005875364007)) (node (lf 565315) (lf 95665028399150) (lf 565315) (lf 565315)) (node (lf 138554371817700) (lf 1130512368188047382) (lf 138554371817700) (lf 138554371817700)) (node (lf 3285391) (lf 747687701318516772) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 86868935335966) (lf 1409359877) (lf 1409359877)) (node (lf 130854635823274) (lf 756691605259616286) (lf 130854635823274) (lf 130854635823274)) (node (lf 9003002018649834291348) (lf 105559559307328) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443580633) (lf 1130522266879852612) (lf 16443580633) (lf 16443580633))) (node (node (lf 810733704834072708) (lf 1144009973803499566) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93696104730988573316399126) (lf 9297933724652820332584) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389369885) (lf 9372081014206750490710) (lf 8389369885) (lf 8389369885)) (node (lf 3211535) (lf 828752495148040200) (lf 3211535) (lf 3211535))) (node (node (lf 999903581552459926) (lf 138549404860488) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575925) (lf 864785691555921964) (lf 4362575925) (lf 4362575925)) (node (lf 7047274535) (lf 91269867290638) (lf 7047274535) (lf 7047274535)) (node (lf 3342661) (lf 6124994653782087483412) (lf 3342661) (lf 3342661))) (node (node (lf 57728185999399) (lf 6346436651858344083484) (lf 57728185999399) (lf 57728185999399)) (node (lf 125357547602052) (lf 7896026217641687826484) (lf 125357547602052) (lf 125357547602052)) (node (lf 17114718383) (lf 882795697320525860) (lf 17114718383) (lf 17114718383)) (node (lf 3441021) (lf 7969876235535350530084) (lf 3441021) (lf 3441021)))) (node (node (node (lf 2617319431) (lf 107213658587176) (lf 2617319431) (lf 2617319431)) (node (lf 11216124835161333661736) (lf 7084360459103108497438) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 9076770979996205891734) (lf 963875880890449984) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566573) (lf 1130533262130511942) (lf 8389566573) (lf 8389566573))) (node (node (lf 100615985488019) (lf 1144013269854871604) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655861) (lf 819747498674798632) (lf 3825655861) (lf 3825655861)) (node (lf 6510338137) (lf 137999849668616) (lf 6510338137) (lf 6510338137)) (node (lf 3522847) (lf 127550328537096) (lf 3522847) (lf 3522847))) (node (node (lf 88253503491431971867082756) (lf 139646433067075) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16980091061) (lf 1135001672419475500) (lf 16980091061) (lf 16980091061)) (node (lf 15503777959) (lf 698140415546802196) (lf 15503777959) (lf 15503777959)) (node (lf 3539285) (lf 1071938082557001748) (lf 3539285) (lf 3539285))) (node (node (lf 101166412513444) (lf 9371729701549977747484) (lf 101166412513444) (lf 101166412513444)) (node (lf 48933166964745) (lf 954862082686812212) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577880275) (lf 1130512369261789222) (lf 16577880275) (lf 16577880275)) (node (lf 878297595318222876) (lf 891813885987192880) (lf 878297595318222876) (lf 878297595318222876)))) (node (node (node (lf 1006739467) (lf 94563100622883) (lf 1006739467) (lf 1006739467)) (node (lf 64325255864341) (lf 864777997390446622) (lf 64325255864341) (lf 64325255864341)) (node (lf 761939) (lf 1135024762163740744) (lf 761939) (lf 761939)) (node (lf 9408965512754617893054) (lf 1062977065811017832) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3825377289) (lf 1135014320695902262) (lf 3825377289) (lf 3825377289)) (node (lf 12416622761) (lf 954855486422417448) (lf 12416622761) (lf 12416622761)) (node (lf 1892515) (lf 138004682096648) (lf 1892515) (lf 1892515)) (node (lf 3359023) (lf 972886377069330440) (lf 3359023) (lf 3359023))) (node (node (lf 8412526037914533249156) (lf 117655261069379) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575599) (lf 810743597954924590) (lf 12953575599) (lf 12953575599)) (node (lf 16040960235) (lf 1130531059751780372) (lf 16040960235) (lf 16040960235)) (node (lf 3539297) (lf 1062931982679670806) (lf 3539297) (lf 3539297))) (node (node (lf 24741897609229) (lf 7896071240443822080028) (lf 24741897609229) (lf 24741897609229)) (node (lf 1958087) (lf 1144013269855240244) (lf 1958087) (lf 1958087)) (node (lf 16443416757) (lf 108862053597232) (lf 16443416757) (lf 16443416757)) (node (lf 85768349966364) (lf 1099008059235991600) (lf 85768349966364) (lf 85768349966364))))) (node (node (node (node (lf 1204357) (lf 86866250719262) (lf 9076861041537218084932) (lf 1204357)) (node (lf 26941189349391) (lf 963856088607408156) (lf 26941189349391) (lf 26941189349391)) (node (lf 102762974708232082422267924) (lf 963870382258569270) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577781943) (lf 1130522266074546232) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 95668450951214) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 1144001175227203614) (lf 1499191) (lf 1499191)) (node (lf 1663131) (lf 963886876006727764) (lf 1663131) (lf 1663131)) (node (lf 3449251) (lf 107756703023112) (lf 3449251) (lf 3449251))) (node (node (lf 10478164998020038606860) (lf 1135014321366990912) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564851) (lf 7822230229749414133804) (lf 1564851) (lf 1564851)) (node (lf 15638241477) (lf 127553751547916) (lf 15638241477) (lf 15638241477)) (node (lf 3473723) (lf 1062939679260966924) (lf 3473723) (lf 3473723))) (node (node (lf 8486285992611741450374) (lf 1144052854756982908) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 1144009971320061998) (lf 1614019) (lf 1614019)) (node (lf 1135037413930598572) (lf 1044917585177280534) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3309941) (lf 828752495148138532) (lf 3309941) (lf 3309941)))) (node (node (node (lf 2483134469) (lf 1135014319085289502) (lf 2483134469) (lf 2483134469)) (node (lf 35737416622125) (lf 7822194193255813709854) (lf 35737416622125) (lf 35737416622125)) (node (lf 65426915254295) (lf 954868679756578880) (lf 65426915254295) (lf 65426915254295)) (node (lf 135256306680024) (lf 1130533261996294212) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 7822230220957683957892) (lf 98966985867316) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 100617327796375) (lf 7822203205952626606120) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510338135) (lf 1144052852273938544) (lf 6510338135) (lf 6510338135)) (node (lf 3424537) (lf 1062939679260966920) (lf 3424537) (lf 3424537))) (node (node (lf 1581213) (lf 116553870311459) (lf 1581213) (lf 1581213)) (node (lf 4094074925) (lf 864785693971841068) (lf 4094074925) (lf 4094074925)) (node (lf 7986798663) (lf 107762541953038) (lf 7986798663) (lf 7986798663)) (node (lf 3293511) (lf 7305586274501646270484) (lf 3293511) (lf 3293511))) (node (node (lf 57727649128485) (lf 9297915703657241051164) (lf 57727649128485) (lf 57727649128485)) (node (lf 12027736550504451858498) (lf 9371765743541136310324) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 62129856946225) (lf 1044925283906158628) (lf 62129856946225) (lf 62129856946225)) (node (lf 3383707) (lf 8707836070477622345764) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764852231) (lf 1134999476013858856) (lf 4764852231) (lf 4764852231)) (node (lf 7717953587) (lf 9297969747952281223198) (lf 7717953587) (lf 7717953587)) (node (lf 53332287348821) (lf 1135012667535917120) (lf 53332287348821) (lf 53332287348821)) (node (lf 1139548161054703836) (lf 1130537660177088582) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 118209782210711) (lf 100066497495094) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953542185) (lf 864783494948585512) (lf 35737953542185) (lf 35737953542185)) (node (lf 942181) (lf 138001057775624) (lf 942181) (lf 942181)) (node (lf 3260709) (lf 891813885987192840) (lf 3260709) (lf 3260709))) (node (node (lf 99517413531813) (lf 116559172075604) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564735) (lf 963864884700430380) (lf 1564735) (lf 1564735)) (node (lf 13282160193960349040712) (lf 1130494775867523092) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3490135) (lf 7969876226739257507860) (lf 3490135) (lf 3490135))) (node (node (lf 127555698237604) (lf 810733702350274588) (lf 127555698237604) (lf 127555698237604)) (node (lf 57729259970569) (lf 1144013269854945332) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727329169461) (lf 1130531060959739942) (lf 68727329169461) (lf 68727329169461)) (node (lf 819740898585133084) (lf 1098979471933243440) (lf 819740898585133084) (lf 819740898585133084)))) (node (node (node (lf 24740957888517) (lf 963864884029186092) (lf 24740957888517) (lf 24740957888517)) (node (lf 93091568025198314593337380) (lf 86867861635102) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 778315) (lf 138546787516488) (lf 778315) (lf 778315)) (node (lf 8523751521) (lf 1099005862830047336) (lf 8523751521) (lf 8523751521))) (node (node (lf 1261056275651919880) (lf 107215269199936) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 499763) (lf 92366493712424) (lf 499763) (lf 499763)) (node (lf 1990851) (lf 138005219033096) (lf 1990851) (lf 1990851)) (node (lf 3178801) (lf 1044953867785797640) (lf 3178801) (lf 3178801))) (node (node (lf 56628003282983) (lf 1144031961552699459) (lf 56628003282983) (lf 56628003282983)) (node (lf 12819292319) (lf 819750796135940142) (lf 12819292319) (lf 12819292319)) (node (lf 1941613) (lf 1098963531162615828) (lf 1941613) (lf 1941613)) (node (lf 3309923) (lf 8781478923887937257494) (lf 3309923) (lf 3309923))) (node (node (lf 59926403915789) (lf 9371810766343270563868) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839167571) (lf 864791190456238134) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 127553751547952) (lf 2023543) (lf 2023543)) (node (lf 107212853608476) (lf 8560172056890246201400) (lf 107212853608476) (lf 107212853608476))))) (node (node (node (node (lf 1335431) (lf 954870333990141982) (lf 9002983994349209714758) (lf 1335431)) (node (lf 61026184060943) (lf 85769423945756) (lf 61026184060943) (lf 61026184060943)) (node (lf 119311307415701) (lf 100063075106870) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204310192311) (lf 1071957876786708536) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3557007381) (lf 107214061273134) (lf 3557007381) (lf 3557007381)) (node (lf 65424767508503) (lf 6420241649148895789096) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510321741) (lf 1144030862041153620) (lf 6510321741) (lf 6510321741)) (node (lf 3211529) (lf 882786895388639240) (lf 3211529) (lf 3211529))) (node (node (lf 990895282651873428) (lf 5100863523) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1466539) (lf 9371756731943835041836) (lf 1466539) (lf 1466539)) (node (lf 15906676901) (lf 138004682096652) (lf 15906676901) (lf 15906676901)) (node (lf 3408193) (lf 1062957271447273484) (lf 3408193) (lf 3408193))) (node (node (lf 26940786663461) (lf 6715326497336932417564) (lf 26940786663461) (lf 26940786663461)) (node (lf 1613893) (lf 963865984212058158) (lf 1613893) (lf 1613893)) (node (lf 69826438291503) (lf 1071941933532561430) (lf 69826438291503) (lf 69826438291503)) (node (lf 3277175) (lf 1044925280483147812) (lf 3277175) (lf 3277175)))) (node (node (node (lf 4630814725) (lf 774711505823563816) (lf 4630814725) (lf 4630814725)) (node (lf 62126769446959) (lf 9297933719155262193694) (lf 62126769446959) (lf 62126769446959)) (node (lf 103367511432038939215151126) (lf 1135012667535753280) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134155989614776) (lf 1130537660042870852) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 3691175955) (lf 98966986031156) (lf 3691175955) (lf 3691175955)) (node (lf 9076653869361651925158) (lf 9297942731852075089960) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376054815) (lf 10401988616) (lf 6376054815) (lf 6376054815)) (node (lf 3473693) (lf 828753594659684360) (lf 3473693) (lf 3473693))) (node (node (lf 1351843) (lf 117660831105100) (lf 1351843) (lf 1351843)) (node (lf 8389107757) (lf 954857684640268332) (lf 8389107757) (lf 8389107757)) (node (lf 16577798375) (lf 127553751547918) (lf 16577798375) (lf 16577798375)) (node (lf 3391821) (lf 6789140490831622602772) (lf 3391821) (lf 3391821))) (node (node (lf 31339370061833) (lf 774704904257503260) (lf 31339370061833) (lf 31339370061833)) (node (lf 12027736550504384708614) (lf 7896071253637961613364) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584194665) (lf 1107975678689460260) (lf 7584194665) (lf 7584194665)) (node (lf 3506559) (lf 1044926379994775590) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13355901063) (lf 783720897659125804) (lf 13355901063) (lf 13355901063)) (node (lf 16308953267) (lf 819741998700740638) (lf 16308953267) (lf 16308953267)) (node (lf 6510288983) (lf 9372081002112122585152) (lf 6510288983) (lf 6510288983)) (node (lf 9335178535360133824700) (lf 1130531064315183192) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 963870385950048390) (lf 100066497658934) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115288719541) (lf 954855485617012776) (lf 106115288719541) (lf 106115288719541)) (node (lf 106994141370981130044981282) (lf 138001997414408) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211559) (lf 1071957873766367240) (lf 3211559) (lf 3211559))) (node (node (lf 125906229469349) (lf 116561319690324) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523358271) (lf 94565516967980) (lf 8523358271) (lf 8523358271)) (node (lf 13282160193960348811304) (lf 1130504671472320532) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3440987) (lf 9076861015148939018260) (lf 3440987) (lf 3440987))) (node (node (lf 11745468587) (lf 7896026204447548293148) (lf 11745468587) (lf 11745468587)) (node (lf 1663115) (lf 9371900851529957670964) (lf 1663115) (lf 1663115)) (node (lf 16443662549) (lf 1130534359494672422) (lf 16443662549) (lf 16443662549)) (node (lf 85766739353628) (lf 1044942872669356080) (lf 85766739353628) (lf 85766739353628)))) (node (node (node (lf 25840603750411) (lf 94568939651116) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702322573461) (lf 86867861667870) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827037) (lf 116554675683404) (lf 1827037) (lf 1827037)) (node (lf 8389533761) (lf 1071986464089030764) (lf 8389533761) (lf 8389533761))) (node (node (lf 1269787) (lf 954870336271843392) (lf 1269787) (lf 1269787)) (node (lf 516139) (lf 1144006672785473576) (lf 516139) (lf 516139)) (node (lf 1876069) (lf 137998641561612) (lf 1876069) (lf 1876069)) (node (lf 3391797) (lf 1108004263508508680) (lf 3391797) (lf 3391797))) (node (node (lf 88859811120685952352403462) (lf 138549404860512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17114325151) (lf 864786791067549742) (lf 17114325151) (lf 17114325151)) (node (lf 62129722466349) (lf 1130494776001740822) (lf 62129722466349) (lf 62129722466349)) (node (lf 3228009) (lf 7969885235038023893014) (lf 3228009) (lf 3228009))) (node (node (lf 90673421238059478307651596) (lf 85769423749148) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16309215443) (lf 963870381587365942) (lf 16309215443) (lf 16309215443)) (node (lf 69826975031351) (lf 138004547862576) (lf 69826975031351) (lf 69826975031351)) (node (lf 1144000075715338268) (lf 7969885253729721565240) (lf 1144000075715338268) (lf 1144000075715338268)))))) (node (node (node (node (node (lf 90117) (lf 810737553727979550) (lf 9076861034940148318264) (lf 90117)) (node (lf 103365704237220) (lf 85769423781916) (lf 103365704237220) (lf 103365704237220)) (node (lf 64327403610181) (lf 100062001201206) (lf 64327403610181) (lf 64327403610181)) (node (lf 17114783987) (lf 135250333057072) (lf 17114783987) (lf 17114783987))) (node (node (lf 1204243) (lf 810743601377476654) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 9371900839435329765406) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827027) (lf 1144031961552699468) (lf 1827027) (lf 1827027)) (node (lf 3195139) (lf 1130538762238869612) (lf 3195139) (lf 3195139))) (node (node (lf 1269907) (lf 105559559266368) (lf 1269907) (lf 1269907)) (node (lf 1007667) (lf 7822203208151649861676) (lf 1007667) (lf 1007667)) (node (lf 7315693637) (lf 137999849668620) (lf 7315693637) (lf 7315693637)) (node (lf 3424567) (lf 1099009158747635720) (lf 3424567) (lf 3424567))) (node (node (lf 127005875314855) (lf 139651063988320) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953575609) (lf 9298023799943902789678) (lf 12953575609) (lf 12953575609)) (node (lf 110016824881924623227781164) (lf 882790749182656534) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3244397) (lf 9003056025554968707094) (lf 3244397) (lf 3244397)))) (node (node (node (lf 7158066364012550996100) (lf 86867861594142) (lf 9076870070726705397868) (lf 7158066364012550996100)) (node (lf 104465350082726) (lf 9372080982320913285148) (lf 104465350082726) (lf 104465350082726)) (node (lf 9003002018649834406036) (lf 9372080996614564446262) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577798361) (lf 891820488761327684) (lf 16577798361) (lf 16577798361))) (node (node (lf 99516339626131) (lf 107214061436974) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 7895981175048344272936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241820701) (lf 1144031961552781398) (lf 6241820701) (lf 6241820701)) (node (lf 3195149) (lf 1062931982679457800) (lf 3195149) (lf 3195149))) (node (node (lf 10551960982613777399822) (lf 13087014984) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2056347) (lf 9297978762848117375020) (lf 2056347) (lf 2056347)) (node (lf 7449944167) (lf 85222083428366) (lf 7449944167) (lf 7449944167)) (node (lf 3195205) (lf 1071938082556772366) (lf 3195205) (lf 3195205))) (node (node (lf 26940786663433) (lf 711654510547943452) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681115943859833552900) (lf 1144009971320356910) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 17114718439) (lf 747687708499165220) (lf 17114718439) (lf 17114718439)) (node (lf 3219847) (lf 7969822192339821985828) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 819747502097350696) (lf 1105927) (lf 1105927)) (node (lf 11215908654132681343016) (lf 783713203023888414) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 9076798002144061571270) (lf 9298113881832055013440) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056435) (lf 1044943975603830854) (lf 2056435) (lf 2056435))) (node (node (lf 30238650327059) (lf 107214464221236) (lf 30238650327059) (lf 30238650327059)) (node (lf 1515577) (lf 819747495990444072) (lf 1515577) (lf 1515577)) (node (lf 2089183) (lf 137998775795720) (lf 2089183) (lf 2089183)) (node (lf 3440927) (lf 107756703318024) (lf 3440927) (lf 3440927))) (node (node (lf 29140078370853) (lf 13087146060) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980123837) (lf 954857684640301100) (lf 16980123837) (lf 16980123837)) (node (lf 16040911015) (lf 138004682096654) (lf 16040911015) (lf 16040911015)) (node (lf 3391829) (lf 828743699055116308) (lf 3391829) (lf 3391829))) (node (node (lf 128104447402149) (lf 783712103512260636) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259987013) (lf 98962489540660) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986913395) (lf 882796796832153638) (lf 7986913395) (lf 7986913395)) (node (lf 756694358065217564) (lf 8781695105466144456742) (lf 756694358065217564) (lf 756694358065217564)))) (node (node (node (lf 4899020805) (lf 864785697394393132) (lf 4899020805) (lf 4899020805)) (node (lf 64324987412517) (lf 7822284265248361283614) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510288969) (lf 1144030862041055304) (lf 6510288969) (lf 6510288969)) (node (lf 1148555360443678910) (lf 1098997066737025112) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 3825393673) (lf 107214598438966) (lf 3825393673) (lf 3825393673)) (node (lf 12416639145) (lf 92365419806760) (lf 12416639145) (lf 12416639145)) (node (lf 1925351) (lf 129752774836232) (lf 1925351) (lf 1925351)) (node (lf 3391789) (lf 1062957271447273480) (lf 3391789) (lf 3391789))) (node (node (lf 6641602578041397330052) (lf 1144030866671910996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523341871) (lf 9372080991117006307372) (lf 8523341871) (lf 8523341871)) (node (lf 1925227) (lf 972862741596012564) (lf 1925227) (lf 1925227)) (node (lf 3440993) (lf 828744798566744086) (lf 3440993) (lf 3440993))) (node (node (lf 8633859947400709554314) (lf 864776895194464284) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249124496039062568972) (lf 1135006070466150452) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16980549813) (lf 138001057775664) (lf 16980549813) (lf 16980549813)) (node (lf 954870333855924252) (lf 1098997064119550000) (lf 954870333855924252) (lf 954870333855924252))))) (node (node (node (node (lf 77978150488493595035746308) (lf 864780749256523806) (lf 8707836088069808390212) (lf 77978150488493595035746308)) (node (lf 129754989961380) (lf 954848889352650780) (lf 129754989961380) (lf 129754989961380)) (node (lf 102762974726248130400632900) (lf 954863183003811894) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783959) (lf 891813891691561016) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013707411) (lf 864786796906020910) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 9371909846634584522782) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056403) (lf 138546787516492) (lf 2056403) (lf 2056403)) (node (lf 3318163) (lf 1130538762373087342) (lf 3318163) (lf 3318163))) (node (node (lf 10478020865789331144716) (lf 107215269527616) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548459) (lf 6715425585324827770924) (lf 1548459) (lf 1548459)) (node (lf 6778560549) (lf 108862053597196) (lf 6778560549) (lf 6778560549)) (node (lf 3359035) (lf 747687700647411724) (lf 3359035) (lf 3359035))) (node (node (lf 127005338427527) (lf 139648916504688) (lf 127005338427527) (lf 127005338427527)) (node (lf 581699) (lf 954858784151928878) (lf 581699) (lf 581699)) (node (lf 1135037413930598572) (lf 972862741730230294) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3342703) (lf 6789149506826970382372) (lf 3342703) (lf 3342703)))) (node (node (node (lf 2483101701) (lf 107212987826206) (lf 2483101701) (lf 2483101701)) (node (lf 130854635823270) (lf 756691606333358110) (lf 130854635823270) (lf 130854635823270)) (node (lf 1761367) (lf 105560633049152) (lf 1761367) (lf 1761367)) (node (lf 16443580601) (lf 1044942876092203076) (lf 16443580601) (lf 16443580601))) (node (node (lf 954848892909928580) (lf 819754099167117364) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107859607) (lf 6715398561528040243240) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353237) (lf 138546787516512) (lf 16980353237) (lf 16980353237)) (node (lf 3244303) (lf 882795691481792520) (lf 3244303) (lf 3244303))) (node (node (lf 1302685) (lf 138546787188803) (lf 1302685) (lf 1302685)) (node (lf 4362575917) (lf 7822284272944942678060) (lf 4362575917) (lf 4362575917)) (node (lf 7986864231) (lf 10402267150) (lf 7986864231) (lf 7986864231)) (node (lf 3162439) (lf 675621311187435540) (lf 3162439) (lf 3162439))) (node (node (lf 57727112241161) (lf 6420223628153316507676) (lf 57727112241161) (lf 57727112241161)) (node (lf 1026937276495052932) (lf 819754094670823476) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1144045712696983726) (lf 891802896575283236) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3506557) (lf 8707745998485074772004) (lf 3506557) (lf 3506557)))) (node (node (node (lf 4764803079) (lf 92369916264488) (lf 4764803079) (lf 4764803079)) (node (lf 1466419) (lf 810734799445983262) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 9298122889031309770816) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566525) (lf 1071965573368102982) (lf 8389566525) (lf 8389566525))) (node (node (lf 118208171532435) (lf 864791194952532022) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953558569) (lf 864783492264230952) (lf 35737953558569) (lf 35737953558569)) (node (lf 1585320401457348696) (lf 10402267144) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178789) (lf 129749620228104) (lf 3178789) (lf 3178789))) (node (node (lf 88255274378863047984037892) (lf 139651063988300) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12684992669) (lf 954857685445673004) (lf 12684992669) (lf 12684992669)) (node (lf 1908841) (lf 1130485979774369812) (lf 1908841) (lf 1908841)) (node (lf 3359063) (lf 7231952420594004721684) (lf 3359063) (lf 3359063))) (node (node (lf 1044936279962468516) (lf 7084360458003596869660) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729259986953) (lf 98962489573428) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577880243) (lf 972868789379727398) (lf 16577880243) (lf 16577880243)) (node (lf 810737553593761820) (lf 972878680487821360) (lf 810737553593761820) (lf 810737553593761820)))) (node (node (node (lf 111062084173963) (lf 94568939356204) (lf 111062084173963) (lf 111062084173963)) (node (lf 33538661720085) (lf 9298023791147809767454) (lf 33538661720085) (lf 33538661720085)) (node (lf 761931) (lf 7516979272) (lf 761931) (lf 761931)) (node (lf 8523849841) (lf 1130533264412213352) (lf 8523849841) (lf 8523849841))) (node (node (lf 5972860937) (lf 1144014371850010678) (lf 5972860937) (lf 5972860937)) (node (lf 12953526441) (lf 954855487496159272) (lf 12953526441) (lf 12953526441)) (node (lf 1990891) (lf 134150821412872) (lf 1990891) (lf 1990891)) (node (lf 3408175) (lf 1044943972181000200) (lf 3408175) (lf 3408175))) (node (node (lf 8412526040113556504708) (lf 117660831318102) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575583) (lf 9371756733043346669614) (lf 12953575583) (lf 12953575583)) (node (lf 15906726091) (lf 1062934734143586324) (lf 15906726091) (lf 15906726091)) (node (lf 3162467) (lf 1071939182068629526) (lf 3162467) (lf 3162467))) (node (node (lf 26941055082509) (lf 864776896805077020) (lf 26941055082509) (lf 26941055082509)) (node (lf 1958111) (lf 9372080995515052818484) (lf 1958111) (lf 1958111)) (node (lf 139104664461493) (lf 138001997414448) (lf 139104664461493) (lf 139104664461493)) (node (lf 107212853477404) (lf 1108015258624950320) (lf 107212853477404) (lf 107212853477404))))) (node (node (node (node (lf 1335429) (lf 89620801486878) (lf 8560262136579375169606) (lf 1335429)) (node (lf 61026184060971) (lf 963856089681149980) (lf 61026184060971) (lf 61026184060971)) (node (lf 102762974726246480931749908) (lf 963870383332311094) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577650871) (lf 1044936279022436408) (lf 16577650871) (lf 16577650871))) (node (node (lf 1946329107) (lf 95662344003630) (lf 1946329107) (lf 1946329107)) (node (lf 65424767508531) (lf 1134993975838375966) (lf 65424767508531) (lf 65424767508531)) (node (lf 9224371956932425629850) (lf 9371909876321398472788) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3514795) (lf 118753161478152) (lf 3514795) (lf 3514795))) (node (node (lf 85837127663780156267462668) (lf 1144019869408149568) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564843) (lf 810742497369554988) (lf 1564843) (lf 1564843)) (node (lf 15638241445) (lf 138004279394316) (lf 15638241445) (lf 15638241445)) (node (lf 3506491) (lf 91262686642188) (lf 3506491) (lf 3506491))) (node (node (lf 8486322021408760414342) (lf 1144052852273938499) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630403) (lf 954858784957300782) (lf 1630403) (lf 1630403)) (node (lf 138554371768492) (lf 1130531059885998102) (lf 138554371768492) (lf 138554371768492)) (node (lf 3162487) (lf 882795691481890852) (lf 3162487) (lf 3162487)))) (node (node (node (lf 4630618117) (lf 1144003926154002462) (lf 4630618117) (lf 4630618117)) (node (lf 62125695688749) (lf 7895981169550786134046) (lf 62125695688749) (lf 62125695688749)) (node (lf 65426780905495) (lf 963875879145537600) (lf 65426780905495) (lf 65426780905495)) (node (lf 135256306679992) (lf 1071964473856475204) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 954862087519248516) (lf 954862087988478004) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015642742935) (lf 7895990182247599030312) (lf 105015642742935) (lf 105015642742935)) (node (lf 8523620447) (lf 10402881544) (lf 8523620447) (lf 8523620447)) (node (lf 3375389) (lf 1071946878649925640) (lf 3375389) (lf 3375389))) (node (node (lf 12886196380) (lf 116559171977292) (lf 12886196380) (lf 12886196380)) (node (lf 4094074909) (lf 9298023798844391161900) (lf 4094074909) (lf 4094074909)) (node (lf 7986798631) (lf 138001863180302) (lf 7986798631) (lf 7986798631)) (node (lf 3342663) (lf 7969669061156398088212) (lf 3342663) (lf 3342663))) (node (node (lf 31338833158153) (lf 6641602571436743295004) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027664485213765386246) (lf 864790089333997620) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7584211049) (lf 1062939682415673380) (lf 7584211049) (lf 7584211049)) (node (lf 3408255) (lf 9002983975657512042532) (lf 3408255) (lf 3408255)))) (node (node (node (lf 4764917767) (lf 1144006675268616232) (lf 4764917767) (lf 4764917767)) (node (lf 12282405043) (lf 9371756724247253647390) (lf 12282405043) (lf 12282405043)) (node (lf 48934106603593) (lf 1144019866924875840) (lf 48934106603593) (lf 48934106603593)) (node (lf 1139548161054703804) (lf 1107994370387132486) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 819742003734659206) (lf 954863187500105782) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362543157) (lf 9298023796645367906344) (lf 4362543157) (lf 4362543157)) (node (lf 827459) (lf 107762541953032) (lf 827459) (lf 827459)) (node (lf 3309861) (lf 972878680487821320) (lf 3309861) (lf 3309861))) (node (node (lf 95119098552453) (lf 116554675683395) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592311) (lf 963864885774172204) (lf 4362592311) (lf 4362592311)) (node (lf 13282160193960349040680) (lf 85222083657748) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3539287) (lf 8781532965983954173972) (lf 3539287) (lf 3539287))) (node (node (lf 1400875) (lf 9371756723147742019612) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 7896161325630509187124) (lf 57730333745161) (lf 57730333745161)) (node (lf 13724936101522781667380) (lf 1062940781927301158) (lf 13724936101522781667380) (lf 13724936101522781667380)) (node (lf 864780749122306076) (lf 1107986671322202160) (lf 864780749122306076) (lf 864780749122306076)))) (node (node (node (lf 42334217805837) (lf 94568939520044) (lf 42334217805837) (lf 42334217805837)) (node (lf 93091568025198314593337364) (lf 86868935376926) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1007711) (lf 139646433361992) (lf 1007711) (lf 1007711)) (node (lf 8523751489) (lf 1130537662458789992) (lf 8523751489) (lf 8523751489))) (node (node (lf 1261056277933637652) (lf 105558217089088) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 499755) (lf 1134999473396383784) (lf 499755) (lf 499755)) (node (lf 1990819) (lf 10401988620) (lf 1990819) (lf 1990819)) (node (lf 3211569) (lf 1062968266563715080) (lf 3211569) (lf 3211569))) (node (node (lf 88858040197222780681601030) (lf 10939662432) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 17114325175) (lf 819750797209681966) (lf 17114325175) (lf 17114325175)) (node (lf 68726792478797) (lf 1130538756333289492) (lf 68726792478797) (lf 68726792478797)) (node (lf 3342691) (lf 9002839852772854530070) (lf 3342691) (lf 3342691))) (node (node (lf 90671650296583557193433100) (lf 85767007830044) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5704933395) (lf 864791191529979958) (lf 5704933395) (lf 5704933395)) (node (lf 69826975260727) (lf 127551604064304) (lf 69826975260727) (lf 69826975260727)) (node (lf 1134996726765027356) (lf 8707746009480191049784) (lf 1134996726765027356) (lf 1134996726765027356))))) (node (node (node (node (lf 1597575) (lf 963859941058854942) (lf 9076861042636729712710) (lf 1597575)) (node (lf 25841409253391) (lf 1134992876326617116) (lf 25841409253391) (lf 25841409253391)) (node (lf 134704738771093) (lf 1135007169977778230) (lf 134704738771093) (lf 134704738771093)) (node (lf 9372058511608756486326) (lf 1130534360702631992) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 5704491029) (lf 954858789453594670) (lf 5704491029) (lf 5704491029)) (node (lf 30239992635415) (lf 6641602578033813061672) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389402717) (lf 1135023662652325972) (lf 8389402717) (lf 8389402717)) (node (lf 3227913) (lf 972858889278226440) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 13086851144) (lf 1302559) (lf 1302559)) (node (lf 1466523) (lf 7084369473998944649260) (lf 1466523) (lf 1466523)) (node (lf 16443547845) (lf 134150821412876) (lf 16443547845) (lf 16443547845)) (node (lf 3440961) (lf 1098997064119549964) (lf 3440961) (lf 3440961))) (node (node (lf 31338833174565) (lf 711654508132024348) (lf 31338833174565) (lf 31338833174565)) (node (lf 46734412161093) (lf 95665028595758) (lf 46734412161093) (lf 46734412161093)) (node (lf 13503521126143666995246) (lf 1130534358420930582) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3309943) (lf 1062939679261065252) (lf 3309943) (lf 3309943)))) (node (node (node (lf 11074183301) (lf 774711499381112872) (lf 11074183301) (lf 11074183301)) (node (lf 35737416605737) (lf 9371720695450234617886) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511432038389123694614) (lf 1144019866924712000) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1024123) (lf 1107993270875504708) (lf 1024123) (lf 1024123))) (node (node (lf 2080563207) (lf 98962489499700) (lf 2080563207) (lf 2080563207)) (node (lf 9076653869361651925142) (lf 9371729708147047514152) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523603999) (lf 16844439560) (lf 8523603999) (lf 8523603999)) (node (lf 3490077) (lf 882796790993436680) (lf 3490077) (lf 3490077))) (node (node (lf 1368227) (lf 10939531340) (lf 1368227) (lf 1368227)) (node (lf 8389107741) (lf 963864884029227052) (lf 8389107741) (lf 8389107741)) (node (lf 15638257863) (lf 138004279394318) (lf 15638257863) (lf 15638257863)) (node (lf 3440973) (lf 8707601874500905631764) (lf 3440973) (lf 3440973))) (node (node (lf 57728186064937) (lf 774704905331245084) (lf 57728186064937) (lf 57728186064937)) (node (lf 15503909063) (lf 864790090944610356) (lf 15503909063) (lf 15503909063)) (node (lf 62129722695729) (lf 91269867372582) (lf 62129722695729) (lf 62129722695729)) (node (lf 107214463729699) (lf 1062940778772693030) (lf 107214463729699) (lf 107214463729699)))) (node (node (node (lf 13356032135) (lf 878297596391964716) (lf 13356032135) (lf 13356032135)) (node (lf 8929043885775664726162) (lf 819742000042917918) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5973401673) (lf 7516815432) (lf 5973401673) (lf 5973401673)) (node (lf 2089087) (lf 1062968269717995608) (lf 2089087) (lf 2089087))) (node (node (lf 963870386419851398) (lf 100062001127478) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 101717107974313) (lf 92365419773992) (lf 101717107974313) (lf 101717107974313)) (node (lf 1892581) (lf 118757658394632) (lf 1892581) (lf 1892581)) (node (lf 3227943) (lf 1098979471933243400) (lf 3227943) (lf 3227943))) (node (node (lf 125905424130181) (lf 1135023662652096579) (lf 125905424130181) (lf 125905424130181)) (node (lf 4228309039) (lf 1135001672419639340) (lf 4228309039) (lf 4228309039)) (node (lf 13282160193960214593576) (lf 882790749048438804) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3539291) (lf 738672805482364950) (lf 3539291) (lf 3539291))) (node (node (lf 11611234443) (lf 819740900531290140) (lf 11611234443) (lf 11611234443)) (node (lf 42336231399437) (lf 963869282746941492) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443662517) (lf 1098969578946330662) (lf 16443662517) (lf 16443662517)) (node (lf 85767007789084) (lf 1098986069003108400) (lf 85767007789084) (lf 85767007789084)))) (node (node (node (lf 25840603750407) (lf 107213927350316) (lf 25840603750407) (lf 25840603750407)) (node (lf 101716973625493) (lf 86868935409694) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810643) (lf 116555749425228) (lf 1810643) (lf 1810643)) (node (lf 8389402689) (lf 1130534364192292972) (lf 8389402689) (lf 8389402689))) (node (node (lf 237595) (lf 963875879145463872) (lf 237595) (lf 237595)) (node (lf 516123) (lf 9372080988917983051816) (lf 516123) (lf 516123)) (node (lf 7315726437) (lf 85222217662476) (lf 7315726437) (lf 7315726437)) (node (lf 3424565) (lf 1062977062656868360) (lf 3424565) (lf 3424565))) (node (node (lf 100617059377319) (lf 138546787385411) (lf 100617059377319) (lf 100617059377319)) (node (lf 9371810785588483047582) (lf 7822284274044454305838) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 68726792233005) (lf 85222217875478) (lf 68726792233005) (lf 68726792233005)) (node (lf 3260777) (lf 8707836062781040951318) (lf 3260777) (lf 3260777))) (node (node (lf 90673421238057828838834188) (lf 1144000075715379228) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430134419) (lf 100062001168438) (lf 14430134419) (lf 14430134419)) (node (lf 13798732086116386390102) (lf 130852286480432) (lf 13798732086116386390102) (lf 13798732086116386390102)) (node (lf 756694358199435294) (lf 8560181064089500958776) (lf 756694358199435294) (lf 756694358199435294)))))) (node (node (node (node (node (lf 286727) (lf 819744752982736926) (lf 7969885260326791331908) (lf 286727)) (node (lf 1062952877763674276) (lf 1134992876326453276) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 48933972254741) (lf 100063074943030) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880279) (lf 138005219033136) (lf 16577880279) (lf 16577880279))) (node (node (lf 1543675923) (lf 819750800632234030) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 963857188119035934) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056415) (lf 7516979276) (lf 2056415) (lf 2056415)) (node (lf 3219847) (lf 1099009161364930670) (lf 3219847) (lf 3219847))) (node (node (lf 1269899) (lf 107215269396544) (lf 1269899) (lf 1269899)) (node (lf 94905178124558540946620442) (lf 7895990184446622285868) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7315693605) (lf 10402267148) (lf 7315693605) (lf 7315693605)) (node (lf 3473719) (lf 738671705165299724) (lf 3473719) (lf 3473719))) (node (node (lf 127004935774343) (lf 138549404860528) (lf 127004935774343) (lf 127004935774343)) (node (lf 12953559225) (lf 9371810776238875213870) (lf 12953559225) (lf 12953559225)) (node (lf 139104127639725) (lf 1130511268676403222) (lf 139104127639725) (lf 139104127639725)) (node (lf 3309933) (lf 9076861016248450646038) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1089541) (lf 107212987695134) (lf 9076897092324469669996) (lf 1089541)) (node (lf 1071961176664260774) (lf 6346436652957855711262) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9002984002601856041108) (lf 105558217130048) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577798329) (lf 1130512371275055172) (lf 16577798329) (lf 16577798329))) (node (node (lf 99516339626117) (lf 107214061568046) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104703966975552176150) (lf 774711501327269928) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8389369933) (lf 1135024762163953750) (lf 8389369933) (lf 8389369933)) (node (lf 3244301) (lf 747687700647411720) (lf 3244301) (lf 3244301))) (node (node (lf 12819095703) (lf 7516782659) (lf 12819095703) (lf 12819095703)) (node (lf 9224227824150015983770) (lf 9371765739143089799212) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7986815079) (lf 85222217662478) (lf 7986815079) (lf 7986815079)) (node (lf 3227973) (lf 828744798566531086) (lf 3227973) (lf 3227973))) (node (node (lf 57727649128487) (lf 9297870667660967264284) (lf 57727649128487) (lf 57727649128487)) (node (lf 125358554259650) (lf 9372080992216517935150) (lf 125358554259650) (lf 125358554259650)) (node (lf 140203773452463) (lf 90170355744804) (lf 140203773452463) (lf 140203773452463)) (node (lf 3391869) (lf 8707691955289546227748) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1006706695) (lf 864783498371137576) (lf 1006706695) (lf 1006706695)) (node (lf 11216124826914795126824) (lf 783713204097630238) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8191327264458147414166) (lf 9371900858127027437632) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056427) (lf 1130531063107223622) (lf 2056427) (lf 2056427))) (node (node (lf 47830836371475) (lf 1135006073083625524) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953558581) (lf 819747496258879528) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826975) (lf 90170355646472) (lf 1826975) (lf 1826975)) (node (lf 3473695) (lf 108856349163528) (lf 3473695) (lf 3473695))) (node (node (lf 24741763391493) (lf 138551552344140) (lf 24741763391493) (lf 24741763391493)) (node (lf 12685058221) (lf 94564443062316) (lf 12685058221) (lf 12685058221)) (node (lf 16577781959) (lf 134150821412878) (lf 16577781959) (lf 16577781959)) (node (lf 3424597) (lf 972858889278455828) (lf 3424597) (lf 3424597))) (node (node (lf 128105521160359) (lf 783712104586002460) (lf 128105521160359) (lf 128105521160359)) (node (lf 40136939708425) (lf 98963563282484) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577896691) (lf 1130511269750145062) (lf 16577896691) (lf 16577896691)) (node (lf 774708756574732316) (lf 9076861025044543668262) (lf 774708756574732316) (lf 774708756574732316)))) (node (node (node (lf 4899282953) (lf 864785690951942188) (lf 4899282953) (lf 4899282953)) (node (lf 31339638464533) (lf 7896071241543333707806) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564384981) (lf 117654187327560) (lf 14564384981) (lf 14564384981)) (node (lf 1148555360443547838) (lf 1130537661385048152) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 5972877321) (lf 1135007172595253302) (lf 5972877321) (lf 5972877321)) (node (lf 106115288703145) (lf 92366493548584) (lf 106115288703145) (lf 106115288703145)) (node (lf 1990887) (lf 138004547862536) (lf 1990887) (lf 1990887)) (node (lf 3457325) (lf 1098986069003108360) (lf 3457325) (lf 3457325))) (node (node (lf 8412526040113757855906) (lf 117654187327555) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8523341855) (lf 810743595539005486) (lf 8523341855) (lf 8523341855)) (node (lf 7449976939) (lf 1130522263658627092) (lf 7449976939) (lf 7449976939)) (node (lf 3490145) (lf 972859988790083606) (lf 3490145) (lf 3490145))) (node (node (lf 1417261) (lf 864776895462899740) (lf 1417261) (lf 1417261)) (node (lf 12249124504285601153036) (lf 1144013269855109172) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16443547861) (lf 107762541953072) (lf 16443547861) (lf 16443547861)) (node (lf 963856087936163868) (lf 1062977062656868400) (lf 963856087936163868) (lf 963856087936163868))))) (node (node (node (node (lf 1106053) (lf 864777994370547742) (lf 8781623064364780814404) (lf 1106053)) (node (lf 1433647) (lf 954848890426392604) (lf 1433647) (lf 1433647)) (node (lf 102762089264516544363790356) (lf 954863184077553718) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783927) (lf 1130512370469748792) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161191059) (lf 864786790463569966) (lf 14161191059) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 86868935573534) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728667) (lf 139646433361996) (lf 1728667) (lf 1728667)) (node (lf 3326211) (lf 1130538762775740532) (lf 3326211) (lf 3326211))) (node (node (lf 10478164980977407000588) (lf 1135012670153392192) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548443) (lf 7084360466799689891884) (lf 1548443) (lf 1548443)) (node (lf 15906709733) (lf 138001997414412) (lf 15906709733) (lf 15906709733)) (node (lf 3391803) (lf 90163174998028) (lf 3391803) (lf 3391803))) (node (node (lf 6715398561535624495238) (lf 139646433361987) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 614467) (lf 963865983540887598) (lf 614467) (lf 614467)) (node (lf 130307833233580) (lf 1130522263792844822) (lf 130307833233580) (lf 130307833233580)) (node (lf 3482023) (lf 8707610890496253411364) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 1134996726899245086) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176664260774) (lf 6641602572536254922782) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426915254343) (lf 1135012667535720512) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443449529) (lf 1130531062973005892) (lf 16443449529) (lf 16443449529))) (node (node (lf 954862087519248530) (lf 864790095440904244) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135802102669479) (lf 783718698971414568) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832803997) (lf 139646433362016) (lf 14832803997) (lf 14832803997)) (node (lf 3260687) (lf 891802890870751240) (lf 3260687) (lf 3260687))) (node (node (lf 12953313437) (lf 138551552344136) (lf 12953313437) (lf 12953313437)) (node (lf 4362575901) (lf 7896071249239915102252) (lf 4362575901) (lf 4362575901)) (node (lf 7449927751) (lf 16844718094) (lf 7449927751) (lf 7449927751)) (node (lf 3211591) (lf 6789077440436839301140) (lf 3211591) (lf 3211591))) (node (node (lf 31339370061861) (lf 756690505747988508) (lf 31339370061861) (lf 31339370061861)) (node (lf 1026937276495052932) (lf 819754095744565300) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129856946281) (lf 1130512369127571492) (lf 62129856946281) (lf 62129856946281)) (node (lf 3539325) (lf 9002893903664964468772) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1543626759) (lf 107213658783784) (lf 1543626759) (lf 1543626759)) (node (lf 3691421747) (lf 810734800788160542) (lf 3691421747) (lf 3691421747)) (node (lf 9076798001593970114710) (lf 9371909865326282195008) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852565098911132447113276) (lf 1130534361642156102) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 100615985488007) (lf 878307492667850806) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543159) (lf 864783492532666408) (lf 4362543159) (lf 4362543159)) (node (lf 843877) (lf 16844718088) (lf 843877) (lf 843877)) (node (lf 3195173) (lf 134148203610120) (lf 3195173) (lf 3195173))) (node (node (lf 88255274414891845003001860) (lf 963886874261880899) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16980091053) (lf 954857686519414828) (lf 16980091053) (lf 16980091053)) (node (lf 57731139051561) (lf 738675560972320788) (lf 57731139051561) (lf 57731139051561)) (node (lf 3408215) (lf 8707691946493453205524) (lf 3408215) (lf 3408215))) (node (node (lf 127554691580068) (lf 810733699934355484) (lf 127554691580068) (lf 127554691580068)) (node (lf 57730333745221) (lf 98963563315252) (lf 57730333745221) (lf 57730333745221)) (node (lf 9224480056519836713138) (lf 1130522264866586662) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 810733699330375708) (lf 1062950674377408560) (lf 810733699330375708) (lf 810733699330375708)))) (node (node (node (lf 24740957888523) (lf 107213927055404) (lf 24740957888523) (lf 24740957888523)) (node (lf 64324987297813) (lf 9371810767442782191646) (lf 64324987297813) (lf 64324987297813)) (node (lf 1007709) (lf 138546787385416) (lf 1007709) (lf 1007709)) (node (lf 8523849825) (lf 1071984265065775208) (lf 8523849825) (lf 8523849825))) (node (node (lf 5973155849) (lf 1144014369366499382) (lf 5973155849) (lf 5973155849)) (node (lf 864792845495992488) (lf 963862685677174824) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1925315) (lf 138005084798984) (lf 1925315) (lf 1925315)) (node (lf 3457327) (lf 1062958370958917640) (lf 3457327) (lf 3457327))) (node (node (lf 1368103) (lf 1135024762163740739) (lf 1368103) (lf 1368103)) (node (lf 17114341567) (lf 7084369475098456277038) (lf 17114341567) (lf 17114341567)) (node (lf 15906726059) (lf 1071941933398343700) (lf 15906726059) (lf 15906726059)) (node (lf 3195235) (lf 8560117995003019984918) (lf 3195235) (lf 3195235))) (node (node (lf 59926672416805) (lf 864776897878818844) (lf 59926672416805) (lf 59926672416805)) (node (lf 130856783528134) (lf 864791189114060854) (lf 130856783528134) (lf 130856783528134)) (node (lf 139104664330421) (lf 118757658394672) (lf 139104664330421) (lf 139104664330421)) (node (lf 89620667564060) (lf 7305793459875714990136) (lf 89620667564060) (lf 89620667564060))))) (node (node (node (node (lf 1597573) (lf 954852741804097566) (lf 8707836089169320017990) (lf 1597573)) (node (lf 26941189316623) (lf 9298122869240100470812) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974726248130400518164) (lf 9298122883533751631926) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204310421687) (lf 1130531062167699512) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 29139004465171) (lf 107214061240366) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339772698647) (lf 1144001175227334686) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810525) (lf 116555749523540) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 747678904554258440) (lf 3547567) (lf 3547567))) (node (node (lf 12684861589) (lf 1144019866924638272) (lf 12684861589) (lf 12684861589)) (node (lf 1564827) (lf 810742498443296812) (lf 1564827) (lf 1564827)) (node (lf 16443613413) (lf 129752774836236) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 1062950674377408524) (lf 3350935) (lf 3350935))) (node (node (lf 8486322024707295297670) (lf 1144052856904466556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 954858786031042606) (lf 1663171) (lf 1663171)) (node (lf 1957999) (lf 1062934734277804054) (lf 1957999) (lf 1957999)) (node (lf 3211639) (lf 891802890870849572) (lf 3211639) (lf 3211639)))) (node (node (node (lf 2483200005) (lf 1144001175226966046) (lf 2483200005) (lf 2483200005)) (node (lf 35737416622121) (lf 774706003769131038) (lf 35737416622121) (lf 35737416622121)) (node (lf 103367511432038939215151174) (lf 105559559340096) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135256306548920) (lf 1130534361507938372) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1237015) (lf 954870335466537012) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 783718700582027304) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338079) (lf 10401972232) (lf 6510338079) (lf 6510338079)) (node (lf 3391773) (lf 1098968476816801800) (lf 3391773) (lf 3391773))) (node (node (lf 303139) (lf 116553870311491) (lf 303139) (lf 303139)) (node (lf 8389107765) (lf 9371810775139363586092) (lf 8389107765) (lf 8389107765)) (node (lf 6912794663) (lf 108862053597198) (lf 6912794663) (lf 6912794663)) (node (lf 3162443) (lf 8559964871516177481748) (lf 3162443) (lf 3162443))) (node (node (lf 57728185999397) (lf 7084324429206577840156) (lf 57728185999397) (lf 57728185999397)) (node (lf 12027736542807803314182) (lf 864790089602433076) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 62129856913457) (lf 1071946881670430756) (lf 62129856913457) (lf 62129856913457)) (node (lf 3441023) (lf 9076861023945032040484) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4765048839) (lf 783720896249823267) (lf 4765048839) (lf 4765048839)) (node (lf 12148170899) (lf 7084369466302363254814) (lf 12148170899) (lf 12148170899)) (node (lf 5973401685) (lf 1135012667536048192) (lf 5973401685) (lf 5973401685)) (node (lf 1139548161054572732) (lf 1130538759688732742) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 963857191810515078) (lf 963877534855512118) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3825639465) (lf 9371810772940340330536) (lf 3825639465) (lf 3825639465)) (node (lf 843843) (lf 138001863180296) (lf 843843) (lf 843843)) (node (lf 3326245) (lf 1044936275599491080) (lf 3326245) (lf 3326245))) (node (node (lf 125905692598437) (lf 116561319559252) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592303) (lf 9298122878036193493036) (lf 4362592303) (lf 4362592303)) (node (lf 108807456308923179341512744) (lf 828747553519894548) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359067) (lf 7969885233938512265236) (lf 3359067) (lf 3359067))) (node (node (lf 3154485291) (lf 7084369465202851627036) (lf 3154485291) (lf 3154485291)) (node (lf 12175328511995280900106) (lf 954862083492184116) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 13724936101521842143284) (lf 1130533259983028262) (lf 13724936101521842143284) (lf 13724936101521842143284)) (node (lf 864776894858919964) (lf 891820483057057840) (lf 864776894858919964) (lf 864776894858919964)))) (node (node (node (lf 9887652997285959254020) (lf 94564442988588) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 93091568025198314593222676) (lf 1144001175227007006) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 680011) (lf 1144052852273938504) (lf 680011) (lf 680011)) (node (lf 8523620417) (lf 1108013062084804712) (lf 8523620417) (lf 8523620417))) (node (node (lf 1261056277933637640) (lf 954868685058244672) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1007677) (lf 1144006672785342504) (lf 1007677) (lf 1007677)) (node (lf 1597603) (lf 85222083428364) (lf 1597603) (lf 1597603)) (node (lf 3244337) (lf 1071975465952673800) (lf 3244337) (lf 3244337))) (node (node (lf 88859811084653856798556166) (lf 7516979267) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819226783) (lf 9297978763947629002798) (lf 12819226783) (lf 12819226783)) (node (lf 68727060930637) (lf 738675561106538518) (lf 68727060930637) (lf 68727060930637)) (node (lf 3178857) (lf 7969876227838769135638) (lf 3178857) (lf 3178857))) (node (node (lf 90673421238059478307651620) (lf 954848888547246108) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430150867) (lf 9298023804341949300790) (lf 14430150867) (lf 14430150867)) (node (lf 69826975162455) (lf 138004279394352) (lf 69826975162455) (lf 69826975162455)) (node (lf 1134992876326379548) (lf 8781532985775163473976) (lf 1134992876326379548) (lf 1134992876326379548))))) (node (node (node (node (lf 1597579) (lf 963857187447791646) (lf 9003074076237361938520) (lf 1597579)) (node (lf 61026049810471) (lf 1144000075715575836) (lf 61026049810471) (lf 61026049810471)) (node (lf 134704470204565) (lf 1144014369366736950) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896681) (lf 1098979474550980664) (lf 16577896681) (lf 16577896681))) (node (node (lf 5704687637) (lf 963865983540813870) (lf 5704687637) (lf 5704687637)) (node (lf 65424633159703) (lf 7084324435803647606824) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321693) (lf 1144030862041284692) (lf 6510321693) (lf 6510321693)) (node (lf 3293449) (lf 82466593488904) (lf 3293449) (lf 3293449))) (node (node (lf 10551816850382935736334) (lf 116553870278723) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2056371) (lf 7896026213243641315372) (lf 2056371) (lf 2056371)) (node (lf 16443547813) (lf 138005084798988) (lf 16443547813) (lf 16443547813)) (node (lf 3522881) (lf 1108015258624950284) (lf 3522881) (lf 3522881))) (node (node (lf 22542605918217) (lf 7822131141761518780444) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926090784102505085681668) (lf 1135002771931267118) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114718443) (lf 1098963531296833558) (lf 17114718443) (lf 17114718443)) (node (lf 3342711) (lf 1071946878650023972) (lf 3342711) (lf 3342711)))) (node (node (node (lf 13221666949) (lf 783718697226534947) (lf 13221666949) (lf 13221666949)) (node (lf 62125695672361) (lf 6715398556030482104350) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804250415303) (lf 7896161332227578953792) (lf 135804250415303) (lf 135804250415303)) (node (lf 1040507) (lf 1130538759554515012) (lf 1040507) (lf 1040507))) (node (node (lf 3691241495) (lf 107214464090164) (lf 3691241495) (lf 3691241495)) (node (lf 9076626847213796245654) (lf 810740298346299432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827031) (lf 85222083428360) (lf 1827031) (lf 1827031)) (node (lf 3522845) (lf 1062940778772611080) (lf 3522845) (lf 3522845))) (node (node (lf 1400995) (lf 6443073603) (lf 1400995) (lf 1400995)) (node (lf 12953559221) (lf 94564443029548) (lf 12953559221) (lf 12953559221)) (node (lf 15638257831) (lf 129752774836238) (lf 15638257831) (lf 15638257831)) (node (lf 3457357) (lf 747678905225494548) (lf 3457357) (lf 3457357))) (node (node (lf 57727649128457) (lf 6715398554930970476572) (lf 57727649128457) (lf 57727649128457)) (node (lf 14430036103) (lf 864790092018352180) (lf 14430036103) (lf 14430036103)) (node (lf 7584194609) (lf 137999849750566) (lf 7584194609) (lf 7584194609)) (node (lf 734173611149213724) (lf 1098969576328527910) (lf 734173611149213724) (lf 734173611149213724)))) (node (node (node (lf 108862792450183) (lf 810742501865848876) (lf 108862792450183) (lf 108862792450183)) (node (lf 1482805) (lf 819742001116659742) (lf 1482805) (lf 1482805)) (node (lf 53332287332425) (lf 116554675683400) (lf 53332287332425) (lf 53332287332425)) (node (lf 8523800687) (lf 1130533263338471512) (lf 8523800687) (lf 8523800687))) (node (node (lf 7896026205551422750854) (lf 107214598307894) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639157) (lf 92366493515816) (lf 12416639157) (lf 12416639157)) (node (lf 1925349) (lf 138003205521416) (lf 1925349) (lf 1925349)) (node (lf 3260711) (lf 891820483057057800) (lf 3260711) (lf 3260711))) (node (node (lf 99517413499013) (lf 1135023667417153620) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309023) (lf 1144008871808598060) (lf 4228309023) (lf 4228309023)) (node (lf 15638257833) (lf 1130511268542185492) (lf 15638257833) (lf 15638257833)) (node (lf 3318163) (lf 6789140491931134230550) (lf 3318163) (lf 3318163))) (node (node (lf 15772000427) (lf 819740901605031964) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 963869283820683316) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104664576181) (lf 1130537658029604902) (lf 139104664576181) (lf 139104664576181)) (node (lf 107212853313564) (lf 972886377069330480) (lf 107212853313564) (lf 107212853313564)))) (node (node (node (lf 9961448981879698046982) (lf 1135001675037114412) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702591025317) (lf 1144001175227039774) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810635) (lf 1144030862041055308) (lf 1810635) (lf 1810635)) (node (lf 7584096321) (lf 1099008061853302892) (lf 7584096321) (lf 7584096321))) (node (node (lf 253979) (lf 963877535526600768) (lf 253979) (lf 253979)) (node (lf 1007679) (lf 6641611587432091074604) (lf 1007679) (lf 1007679)) (node (lf 7852597349) (lf 137998775795724) (lf 7852597349) (lf 7852597349)) (node (lf 3506485) (lf 1099005860212703240) (lf 3506485) (lf 3506485))) (node (node (lf 96218610196615) (lf 138551552344160) (lf 96218610196615) (lf 96218610196615)) (node (lf 1581121) (lf 7896071250339426730030) (lf 1581121) (lf 1581121)) (node (lf 110016824881924623630630956) (lf 828747553654112278) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3309929) (lf 8781623039076013375510) (lf 3309929) (lf 3309929))) (node (node (lf 90673421238059478307602444) (lf 954848888547278876) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8929188018558074372242) (lf 100063074910262) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13798732086116386390070) (lf 138004682096688) (lf 13798732086116386390070) (lf 13798732086116386390070)) (node (lf 774708756708950046) (lf 8707836081472738623544) (lf 774708756708950046) (lf 774708756708950046)))))) (node (node (node (node (node (lf 548871) (lf 819741998096760862) (lf 8560181070686570725444) (lf 548871)) (node (lf 129753983303844) (lf 1144000075715411996) (lf 129753983303844) (lf 129753983303844)) (node (lf 64327403610133) (lf 1144014369366573110) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880247) (lf 882806692436803640) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570224147) (lf 819750794189783086) (lf 5570224147) (lf 5570224147)) (node (lf 9002857885867424759972) (lf 963857189192777758) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1826971) (lf 138546787385420) (lf 1826971) (lf 1826971)) (node (lf 3227907) (lf 1130537662861443182) (lf 3227907) (lf 3227907))) (node (node (lf 1286173) (lf 105564055928896) (lf 1286173) (lf 1286173)) (node (lf 1564861) (lf 783720899605282860) (lf 1564861) (lf 1564861)) (node (lf 7852564549) (lf 101165472088076) (lf 7852564549) (lf 7852564549)) (node (lf 3506487) (lf 81367081844748) (lf 3506487) (lf 3506487))) (node (node (lf 100617059360903) (lf 138546787516483) (lf 100617059360903) (lf 100617059360903)) (node (lf 106115624304824) (lf 963865983540854830) (lf 106115624304824) (lf 106115624304824)) (node (lf 139104127590573) (lf 891797948437413910) (lf 139104127590573) (lf 139104127590573)) (node (lf 3162479) (lf 9003083047152732979222) (lf 3162479) (lf 3162479)))) (node (node (node (lf 872488965) (lf 89620801781790) (lf 872488965) (lf 872488965)) (node (lf 130853629149350) (lf 6420223629252828135454) (lf 130853629149350) (lf 130853629149350)) (node (lf 9003002017000365523092) (lf 954868679756546112) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577667257) (lf 972885282054144068) (lf 16577667257) (lf 16577667257))) (node (node (lf 117110136348821) (lf 1135002774548742190) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407757334) (lf 774711502401011752) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241755165) (lf 1144031961552912470) (lf 6241755165) (lf 6241755165)) (node (lf 3162383) (lf 90163174998024) (lf 3162383) (lf 3162383))) (node (node (lf 14966579351) (lf 13087146056) (lf 14966579351) (lf 14966579351)) (node (lf 1548349) (lf 864785691287486508) (lf 1548349) (lf 1548349)) (node (lf 7047274567) (lf 90170355646478) (lf 7047274567) (lf 7047274567)) (node (lf 3293509) (lf 1108015258624950286) (lf 3293509) (lf 3293509))) (node (node (lf 31338833174537) (lf 9371657643955939688476) (lf 31338833174537) (lf 31338833174537)) (node (lf 116561454579844) (lf 819754093328646196) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040911023) (lf 828752501791981604) (lf 16040911023) (lf 16040911023)) (node (lf 3416479) (lf 9002839860469435924516) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1543577607) (lf 92369916067880) (lf 1543577607) (lf 1543577607)) (node (lf 11216124835161333678120) (lf 9371729702649489375262) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 9076798002144061571222) (lf 963875879816708160) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 1062958374113345606) (lf 2072701) (lf 2072701))) (node (node (lf 47832447049751) (lf 1144013272338382900) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772813353) (lf 819747497601056808) (lf 31339772813353) (lf 31339772813353)) (node (lf 17114587295) (lf 91269867290632) (lf 17114587295) (lf 17114587295)) (node (lf 3490079) (lf 118753161773064) (lf 3490079) (lf 3490079))) (node (node (lf 29139809902597) (lf 139648916504652) (lf 29139809902597) (lf 29139809902597)) (node (lf 12685058205) (lf 94565516804140) (lf 12685058205) (lf 12685058205)) (node (lf 16577781927) (lf 138005084798990) (lf 16577781927) (lf 16577781927)) (node (lf 3473749) (lf 1044916484390125588) (lf 3473749) (lf 3473749))) (node (node (lf 128105521160357) (lf 9297942725255005323292) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333745223) (lf 1135006070465953844) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443662515) (lf 891803996086911014) (lf 16443662515) (lf 16443662515)) (node (lf 783715955829489692) (lf 882806686598234160) (lf 783715955829489692) (lf 783715955829489692)))) (node (node (node (lf 9740205152082650513412) (lf 107213927022636) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 64325255864357) (lf 864777996316704798) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564376788) (lf 117655261069384) (lf 14564376788) (lf 14564376788)) (node (lf 1148555359906676926) (lf 1130538760896692312) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 5973155863) (lf 1135007169977540662) (lf 5973155863) (lf 5973155863)) (node (lf 12953526453) (lf 1134999473396219944) (lf 12953526453) (lf 12953526453)) (node (lf 1892547) (lf 130852286480392) (lf 1892547) (lf 1892547)) (node (lf 3506477) (lf 1107993268392067080) (lf 3506477) (lf 3506477))) (node (node (lf 8412490009117514285188) (lf 117660831187030) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575607) (lf 810743596881182766) (lf 12953575607) (lf 12953575607)) (node (lf 7315742795) (lf 1044920335634071572) (lf 7315742795) (lf 7315742795)) (node (lf 3514795) (lf 1044917583901753366) (lf 3514795) (lf 3514795))) (node (node (lf 26941055131685) (lf 7822284264148849655836) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124504285601103884) (lf 1135006070466281524) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16443547829) (lf 138001863180336) (lf 16443547829) (lf 16443547829)) (node (lf 89620667432988) (lf 1108013059601662000) (lf 89620667432988) (lf 89620667432988))))) (node (node (node (node (lf 1138821) (lf 878307491057238046) (lf 9002983993249698086980) (lf 1138821)) (node (lf 26941189349415) (lf 9371900838335818137628) (lf 26941189349415) (lf 26941189349415)) (node (lf 102762974726248130400632852) (lf 9371900852629469298742) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781975) (lf 972878684984377400) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 95662343831587) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 1134993975838244894) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056395) (lf 1144052852273938508) (lf 2056395) (lf 2056395)) (node (lf 3350935) (lf 3221323784) (lf 3350935) (lf 3350935))) (node (node (lf 10478164998020038606868) (lf 1135012667535679552) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056381) (lf 810742496027377708) (lf 2056381) (lf 2056381)) (node (lf 16443580645) (lf 118757658394636) (lf 16443580645) (lf 16443580645)) (node (lf 3440955) (lf 828752495148040204) (lf 3440955) (lf 3440955))) (node (node (lf 8486322024707362447522) (lf 139651063988336) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 680003) (lf 95665028431918) (lf 680003) (lf 680003)) (node (lf 138554371817644) (lf 1044920335768289302) (lf 138554371817644) (lf 138554371817644)) (node (lf 3277173) (lf 8781397866791225835556) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1409392645) (lf 1134993975838007326) (lf 1409392645) (lf 1409392645)) (node (lf 26941189365801) (lf 774706002426953758) (lf 26941189365801) (lf 26941189365801)) (node (lf 48934106488855) (lf 1144019866924679232) (lf 48934106488855) (lf 48934106488855)) (node (lf 15638143161) (lf 1062957274601717828) (lf 15638143161) (lf 15638143161))) (node (node (lf 954862087049461892) (lf 878307492533633076) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802102669463) (lf 783718699239850024) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980353181) (lf 1144052852273938528) (lf 16980353181) (lf 16980353181)) (node (lf 3408153) (lf 972867685371379720) (lf 3408153) (lf 3408153))) (node (node (lf 1581215) (lf 139651063988296) (lf 1581215) (lf 1581215)) (node (lf 8389140541) (lf 864785692898099244) (lf 8389140541) (lf 8389140541)) (node (lf 7449927719) (lf 101165472088078) (lf 7449927719) (lf 7449927719)) (node (lf 3227975) (lf 7231799298206673846292) (lf 3227975) (lf 3227975))) (node (node (lf 26940786647049) (lf 756690506821730332) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630279) (lf 9297978767246163886132) (lf 1630279) (lf 1630279)) (node (lf 7584211053) (lf 972867689868099620) (lf 7584211053) (lf 7584211053)) (node (lf 3359103) (lf 7969885242734605287460) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2617368583) (lf 92369916395560) (lf 2617368583) (lf 2617368583)) (node (lf 3557187603) (lf 810734801861902366) (lf 3557187603) (lf 3557187603)) (node (lf 1777753) (lf 105560633245760) (lf 1777753) (lf 1777753)) (node (lf 139104664527069) (lf 1098987171132375110) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 118208171532423) (lf 107214598111286) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825655849) (lf 864783493874843688) (lf 3825655849) (lf 3825655849)) (node (lf 876645) (lf 101165472088072) (lf 876645) (lf 876645)) (node (lf 3227941) (lf 882806686598234120) (lf 3227941) (lf 3227941))) (node (node (lf 88255274414894044026257412) (lf 963886881576763476) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16980091037) (lf 9371900847131911159852) (lf 16980091037) (lf 16980091037)) (node (lf 62129453998121) (lf 747682760227078164) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424599) (lf 9076626827968315326484) (lf 3424599) (lf 3424599))) (node (node (lf 127555698237606) (lf 810733701276532764) (lf 127555698237606) (lf 127555698237606)) (node (lf 48933166948361) (lf 1135006070465986612) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007157) (lf 1044926383417786406) (lf 2007157) (lf 2007157)) (node (lf 819744752848519196) (lf 1071957873766367280) (lf 819744752848519196) (lf 819744752848519196)))) (node (node (node (lf 42333143932939) (lf 954857689941966892) (lf 42333143932939) (lf 42333143932939)) (node (lf 93089501971846011145191444) (lf 963857187447832606) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 778323) (lf 139646433230920) (lf 778323) (lf 778323)) (node (lf 8523849793) (lf 1130534363923857512) (lf 8523849793) (lf 8523849793))) (node (node (lf 1261038683465875464) (lf 1144021519950659638) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 516157) (lf 963862686750916648) (lf 516157) (lf 516157)) (node (lf 1925283) (lf 135250333057032) (lf 1925283) (lf 1925283)) (node (lf 3506479) (lf 1098987168514752520) (lf 3506479) (lf 3506479))) (node (node (lf 30239724216359) (lf 1135024766928781398) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292335) (lf 819750794793762862) (lf 12819292335) (lf 12819292335)) (node (lf 9224444023324234301610) (lf 1130534358286712852) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3228003) (lf 8707691947592964833302) (lf 3228003) (lf 3228003))) (node (node (lf 59926672416781) (lf 9298023790048298139676) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728595) (lf 7896071254737473241142) (lf 1728595) (lf 1728595)) (node (lf 9298262528114529304756) (lf 138003205521456) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 85769423708188) (lf 7969876246530466807864) (lf 85769423708188) (lf 85769423708188))))) (node (node (node (node (lf 1204359) (lf 954849988058832926) (lf 8781623065464292442182) (lf 1204359)) (node (lf 61026184060967) (lf 9371909845535072895004) (lf 61026184060967) (lf 61026184060967)) (node (lf 134704738771141) (lf 9371909859828724056118) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204310323383) (lf 1062950677531951160) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 46731190509587) (lf 95668450983982) (lf 46731190509587) (lf 46731190509587)) (node (lf 65424767508519) (lf 9372080983420424912926) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510321749) (lf 1135023662652194900) (lf 6510321749) (lf 6510321749)) (node (lf 3178761) (lf 81367081844744) (lf 3178761) (lf 3178761))) (node (node (lf 14832345237) (lf 1144021520621748288) (lf 14832345237) (lf 14832345237)) (node (lf 2056383) (lf 9297969755648862617644) (lf 2056383) (lf 2056383)) (node (lf 15906676933) (lf 130852286480396) (lf 15906676933) (lf 15906676933)) (node (lf 3375425) (lf 972885277557686284) (lf 3375425) (lf 3375425))) (node (node (lf 1384489) (lf 6641539521041959993372) (lf 1384489) (lf 1384489)) (node (lf 1728707) (lf 9371900848231422787630) (lf 1728707) (lf 1728707)) (node (lf 69826572574767) (lf 1130533258909286422) (lf 69826572574767) (lf 69826572574767)) (node (lf 3252619) (lf 972867685371478052) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630683653) (lf 1144021518340046878) (lf 4630683653) (lf 4630683653)) (node (lf 62125695688745) (lf 774706004842872862) (lf 62125695688745) (lf 62125695688745)) (node (lf 103366625961301253300994070) (lf 105560633081920) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135255501242552) (lf 1098986071620747332) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 2080563219) (lf 963869282075697204) (lf 2080563219) (lf 2080563219)) (node (lf 7010591510958326464662) (lf 783718701655769128) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8523604055) (lf 16844423176) (lf 8523604055) (lf 8523604055)) (node (lf 3440925) (lf 91262686642184) (lf 3440925) (lf 3440925))) (node (node (lf 319523) (lf 117653516156995) (lf 319523) (lf 319523)) (node (lf 4094009373) (lf 94563100852268) (lf 4094009373) (lf 4094009373)) (node (lf 16040927463) (lf 118757658394638) (lf 16040927463) (lf 16040927463)) (node (lf 3375437) (lf 738671705970737172) (lf 3375437) (lf 3375437))) (node (node (lf 57727112224777) (lf 774704902915325980) (lf 57727112224777) (lf 57727112224777)) (node (lf 98531217821732469624815622) (lf 7822284277342989189172) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584210993) (lf 1098968479434702884) (lf 7584210993) (lf 7584210993)) (node (lf 3473791) (lf 828753594659766310) (lf 3473791) (lf 3473791)))) (node (node (node (lf 11208417415) (lf 783720904101576748) (lf 11208417415) (lf 11208417415)) (node (lf 16308936883) (lf 819741998432305182) (lf 16308936883) (lf 16308936883)) (node (lf 53332287348809) (lf 1144019866925006912) (lf 53332287348809) (lf 53332287348809)) (node (lf 1139548160517701820) (lf 1044953871208480856) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 963870386419851410) (lf 100062001020963) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362543145) (lf 92364077596712) (lf 4362543145) (lf 4362543145)) (node (lf 843811) (lf 108862053597192) (lf 843811) (lf 843811)) (node (lf 3162407) (lf 1062950674377408520) (lf 3162407) (lf 3162407))) (node (node (lf 99517145063557) (lf 116555749425219) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592287) (lf 9371909854331165917228) (lf 4362592287) (lf 4362592287)) (node (lf 13282128667113555558440) (lf 828743703551475732) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391835) (lf 9003074038853966594068) (lf 3391835) (lf 3391835))) (node (node (lf 3154468875) (lf 819740899189112860) (lf 3154468875) (lf 3154468875)) (node (lf 1925323) (lf 954862084565925940) (lf 1925323) (lf 1925323)) (node (lf 16980549875) (lf 1071947981182058534) (lf 16980549875) (lf 16980549875)) (node (lf 878307490923020316) (lf 972885277557686320) (lf 878307490923020316) (lf 878307490923020316)))) (node (node (node (lf 9887797121270128132100) (lf 107213927219244) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 101716973740197) (lf 963857187447865374) (lf 101716973740197) (lf 101716973740197)) (node (lf 104576584825608356753915930) (lf 963886874261880908) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8389533793) (lf 1130538761970434152) (lf 8389533793) (lf 8389533793))) (node (node (lf 1261056277933621256) (lf 954868679756505152) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 516147) (lf 1134999473396514856) (lf 516147) (lf 516147)) (node (lf 8929278100447367282850) (lf 81372115009548) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375413) (lf 1098997064119549960) (lf 3375413) (lf 3375413))) (node (node (lf 88859811120682653817520134) (lf 13087146080) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17114325167) (lf 9371765740242601426990) (lf 17114325167) (lf 17114325167)) (node (lf 68727060930605) (lf 747682760361295894) (lf 68727060930605) (lf 68727060930605)) (node (lf 3211625) (lf 8781532967083465801750) (lf 3211625) (lf 3211625))) (node (node (lf 90673421184014633310388236) (lf 85768350007324) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16309199059) (lf 9371810780636921724982) (lf 16309199059) (lf 16309199059)) (node (lf 69826975162423) (lf 129752774836272) (lf 69826975162423) (lf 69826975162423)) (node (lf 1144003926019784732) (lf 9002893914660080746552) (lf 1144003926019784732) (lf 1144003926019784732))))) (node (node (node (node (lf 1335443) (lf 963877533244899358) (lf 9076861052532334362712) (lf 1335443)) (node (lf 61026049777679) (lf 1134992876326748188) (lf 61026049777679) (lf 61026049777679)) (node (lf 9003002018649834406084) (lf 1135007169977909302) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577896665) (lf 1130537659237564472) (lf 16577896665) (lf 16577896665))) (node (node (lf 29139004465157) (lf 95668451147822) (lf 29139004465157) (lf 29139004465157)) (node (lf 93694038668630720082395158) (lf 774711499716657192) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6241820749) (lf 117655261151318) (lf 6241820749) (lf 6241820749)) (node (lf 3326217) (lf 828744798566531080) (lf 3326217) (lf 3326217))) (node (node (lf 10551960965571011592206) (lf 116561319460936) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1400987) (lf 819749696624312364) (lf 1400987) (lf 1400987)) (node (lf 15369543845) (lf 135250333057036) (lf 15369543845) (lf 15369543845)) (node (lf 3547567) (lf 747678904554258446) (lf 3547567) (lf 3547567))) (node (node (lf 57727112241189) (lf 7895918118056491204636) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681079912863791333380) (lf 1144009971320225838) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140203773485231) (lf 1130537656955863062) (lf 140203773485231) (lf 140203773485231)) (node (lf 3449251) (lf 7231952429390097743908) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 810740302842593320) (lf 13221798021) (lf 13221798021)) (node (lf 62126769446957) (lf 7084333437505344225310) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441649815) (lf 954868680561950784) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072827) (lf 972886381565771846) (lf 2072827) (lf 2072827))) (node (node (lf 5838725143) (lf 98966986162228) (lf 5838725143) (lf 5838725143)) (node (lf 9076653869361651826838) (lf 810740299420041256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114587351) (lf 137998641561608) (lf 17114587351) (lf 17114587351)) (node (lf 3359007) (lf 1071947978161569800) (lf 3359007) (lf 3359007))) (node (node (lf 1466531) (lf 13087014988) (lf 1466531) (lf 1466531)) (node (lf 12953559213) (lf 94565516771372) (lf 12953559213) (lf 12953559213)) (node (lf 16577847527) (lf 138004547862542) (lf 16577847527) (lf 16577847527)) (node (lf 3539277) (lf 6789149498030877360148) (lf 3539277) (lf 3539277))) (node (node (lf 57728185999369) (lf 7822203199355556839452) (lf 57728185999369) (lf 57728185999369)) (node (lf 1035945575395639430) (lf 9298023803242437673012) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584161841) (lf 828753601303609382) (lf 7584161841) (lf 7584161841)) (node (lf 711654507528044572) (lf 8707691956389057855526) (lf 711654507528044572) (lf 711654507528044572)))) (node (node (node (lf 2751537159) (lf 810742495423397932) (lf 2751537159) (lf 2751537159)) (node (lf 31339638579237) (lf 864777994706092062) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510288981) (lf 116555749425224) (lf 6510288981) (lf 6510288981)) (node (lf 115457101795695841518534718) (lf 1071975468972752984) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1543675913) (lf 100066497790006) (lf 1543675913) (lf 1543675913)) (node (lf 106115288719529) (lf 1134999473396187176) (lf 106115288719529) (lf 106115288719529)) (node (lf 1876163) (lf 127553751547912) (lf 1876163) (lf 1876163)) (node (lf 3309863) (lf 972885277557686280) (lf 3309863) (lf 3309863))) (node (node (lf 125906229502117) (lf 1144030864524427348) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341879) (lf 1135001672419770412) (lf 8523341879) (lf 8523341879)) (node (lf 15638241449) (lf 891797948303196180) (lf 15638241449) (lf 15638241449)) (node (lf 3375457) (lf 747680004737122326) (lf 3375457) (lf 3375457))) (node (node (lf 11745452171) (lf 9297978754052024352796) (lf 11745452171) (lf 11745452171)) (node (lf 12249124504285601153092) (lf 9298122882434240004148) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16980549861) (lf 1130538757541249062) (lf 16980549861) (lf 16980549861)) (node (lf 954852741669879836) (lf 1044943972181000240) (lf 954852741669879836) (lf 954852741669879836)))) (node (node (node (lf 1215988393071165446) (lf 1144008874291871788) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 134702591025301) (lf 954849988864278558) (lf 134702591025301) (lf 134702591025301)) (node (lf 2056413) (lf 117655261069388) (lf 2056413) (lf 2056413)) (node (lf 3162371) (lf 1130537662727225452) (lf 3162371) (lf 3162371))) (node (node (lf 1286299) (lf 105559559241763) (lf 1286299) (lf 1286299)) (node (lf 417835) (lf 6715398563727063498796) (lf 417835) (lf 417835)) (node (lf 7047258181) (lf 90170355646476) (lf 7047258181) (lf 7047258181)) (node (lf 3359031) (lf 1099008059235991560) (lf 3359031) (lf 3359031))) (node (node (lf 127005338443943) (lf 139648916504672) (lf 127005338443943) (lf 127005338443943)) (node (lf 4362543153) (lf 864786792409727022) (lf 4362543153) (lf 4362543153)) (node (lf 110016382146554406048989228) (lf 828744803063103510) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3342697) (lf 8707908120375079010326) (lf 3342697) (lf 3342697))) (node (node (lf 130303739125925) (lf 963856087936237596) (lf 130303739125925) (lf 130303739125925)) (node (lf 1744981) (lf 1135007169977581622) (lf 1744981) (lf 1744981)) (node (lf 13798700558169410289718) (lf 134150821412912) (lf 13798700558169410289718) (lf 13798700558169410289718)) (node (lf 783715955963707422) (lf 8781623057767711047736) (lf 783715955963707422) (lf 783715955963707422)))))))
set_option maxRecDepth 524288 in
private def p28941 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x450601b90a9209e43520d4c1a9218242de85b8556a0df04ec15a906ea27f437c2aa44898912113289ec13b055a151c0c75105827644123a1c7a70e8543561c484ff21a944ee8228380a2670e2c89943a187120e8289cc5b30aa944de09b8176832b015c09d82b5032944d629383b48007000c033476d82761db2899c42f076d437609b90dc8e9f11dc3a7879f0eb11db6155876ca26314a4878512f89fe148c2da8554a25b16fc2ac50f7a1ee1d0a895c4fd21a544a629390dea20b151c882469d8efa1d7434e50c98d3e43242aa5127a1921a7a84ac5a9212944962dd8554a227016488944418726016422083be8f031e8c3c046a78f421a9a2bfc1ef0a060f742bf51238dae0912123c137048d1e2e2cd86e10e2a1e2a1d5c51108320eaa385c7b10e160c123cec79d0bfd44863248b48a1e304dc0d190f0a23f1434883511d82761db288dc797010110a630982bc884b109423d8428a2330cfc10151178c261122393c3b50de30204355872e848f05d412386d78de21b5a269c4d309a21334219905905321cc439385fea18304dc8604abb842e2aea2bfc5650afd445613f80aca22714ec83c511189ce13a401150e587160a7482c90f921ca1cc2003c3930a72001a887c52d0769112e22586e0a21b012c1da510b8c0613da3cdc04b21dd1806298838b20b210cc39886010e4f1d743cd41938276064a345c68b0e4d1e4e3d08792a21304dc02490c18a664302883c5690b1944161568192a2070e2401683a087570e441d551018a6a42d287fc6b50d8143f60f08324a1f700b486d43ab807a0eaa87cc1370a6a05da847c53d211d43de3d390f58ec2132a879c37f048d43c610a8174a1df0e2c298842d076d43b686f85508eff1dfc37050eb801a006c28d8417075543a6006801721cf106405550e58eba1b7a395c72b0e4113ae27585aaa1c713ec2ab50e18aae437e1da90af0ee9437610b8174a1b70e2428384030741120e34f844b8e2a1ccc1da4115822a163a1d9c38b076511262248483089543661fa8446a1af171428d84f6a1ab10141d05031872240c234ec69d00cd1dfe38a877f0aa541662988433076d0afe3ae869c857b0af418882be806b04d401a47978db61aae3cb86aa8f2b004400680d2851f182c30680d685170a3c184828a8edb016c82c45fb89b217ec3b687a30f2941961bb906481b711fc23c83730cc9035e06d801701ad164e30690688b1f022405444dd8b2613742c746e58f1a1b92869c5270aad434628f816aa19f15a42d550cd86de0ada865c4db09ba16aa864c7150efd1cae3d0872b0769052e09a803103e2052a863c089015d172e82483250b96096a0cac5470329431615187b58f6a1c0e3cf870287ef0fdc2e650c3827a076c01150b5809642d2860c29702ed1e3e29a83b587160ed2368c6d10f121e3a85fc30d063e080a85ec13b0a8613da85dc71d0d2d1b3603386cd0f461a623bcc7790deb1e5c37a50b98aaa05d485bc71d0ee91bc63d086f0a16b0e2c1da90b380ce1cac3d08696a163076411147458f3e1d122e4c4f70c861724249439f87120e7a1d8c38b076142be3d0872aa15b0a5c56150ab826a052a01ac2650a0200d40a650a989fe0f342ab50a78bda1952852c0890155199e26383790ccd186632084bf0c321992851c0fd06ba02f409050a186da11ae32086030cc90f9e0ec822887c70f8c23583e6a13f18fc25585e10cb14276320836d0ccd426e21c90998d221b0a342ca910cd62a3232bc65718a6313c3358c508caf195c656866f1955195e3398679195d15be1eb86450986167433383130add02ce31f86550cae171428a84f6815b02b400880b2874f00f41d3468380161a1434150978c82180c33284830b991ac63cf86b0a12b0ddc33450938a220e92848c51303861582847c13b055607140c9508d8b6a148c2ac508b8a02052a83cc39320f141a61b98662800f10f41df4001800e0004834508984b20c92843c253057142161a4834d02d5420e04480d88cd3190433443ad87220eb23c8c391027200fc01147878f421e1a345c68b0f2142066a18d41092541fe28f803f075141f63ae8726a0f71e8c3665079887e0efa36ac08900760a0c057468f8d1e1b52035c10500d541a627f8557209e0e8235fd0690d7d41de28c858ca0eb1904333507387d208a2838c641032a150c2a38668a0df151c0c9506d82760652835c08901a541a63d8875ea0cf054c10150658c82130c2d48666a0c704ec2a48194a0c315c40fa505f8e4a1a963cb86a48f071e5c3c1505d8692416e31f86568e471e8c39150598a92064a82bc75f0e971ec43a550558d6a1d82371c7a70dc51d463b387508d231a443a750538e4e1d7436950518df61e7c35b46638c82198a827c7230f461dda826c5690b151ea637d879f0f51412e34987aaa09304f409f8324a08f0764104503386a640ca822c7190d6b1e9c35a504382a20d14101504184e61c6437cc7a70df10e561ca8397092540fe1f88438a07b09dc81c503b84a640e60ec8345064940de07d84a9021d40d604880f2a067093415150318a360eaa3b5c6cb0e3b1e8436b46958d2a1c72340c6810ed61362376c78d0dd91ba63d886e8a05f0fd421147a58f4e1e92816c71720571ec435f46c78ece1b1a3d7c7b10f5d1a4e34986baa05303f425a83570241409e2b7831f0925) (q (ReplayFast.packedGroup 6 0x46e68dc91baa37f07043b651bb9e0246ec0228f26a37b10fc3d851bba2363c0478e80272316019a8dcd1b920fe40428dcc2bf0efa408c80190210a46462c85451b7a236408c80190210a46462c2aa90f109f213f48089025082e46d601f83aca3634324033511ba23646c47c2511b9e3a400c8108f010796406c1e9901f204641e42a48fc51e4e012410f80692236466a8d8d00320423c041e9901f07a2404406f8f59074f10641d3519b843e45b28c9c27b015145de01690b4a1e7070c8bb50dd8a5e4372801cfeb20463c0479380450432400c353808100d23c72801d0f3200646c47808feb008a462c811869700ce3c7403491931eb2466c06f901b1f0a14b484787971f89464e78091930a2246ce01e83a8a3633c04012802b00523ed47ac91af838e144c8cbc27b02d143ce78090f3005a00a48088f590756465a8d6c52f0ee5469e13391a6a1e73fac811918b04323c0402291ab0d361bd42db90f2a3573c0403380ed01c603a480f8f851eb2444c1d5901b078a40428cfc52f004e467a8d4c0e92005469e284814ca34b009c85a51a384a60aea8d0c0e91eb1467e10f8067233b42ec0ba518ba31646528c9d0110c5e0f3c80f518ba32640847808feb034606e40d78fc520063ed4847803b23163e128c6d18d1e01466e78080df01d63e14889901ea32f03b480f51959e02464c81091951f6a06740d98fc5231f400c847918f1f0946560cb8f011d063a042898169232a3e148cc8fc5034e465c801519980ae45da8cbcf0104f63d648c6c0eb2319465678080e301be400c13d8f58a3273c040de8feaa32315240c8518f81ca4636317901ea317037c7ac5189806207ac855518788560ee28c2c7450e69460e28e8168a303094c1b782ba8ef309143bc8558a2ff11e4223517d8a26059a8bdd07b0eee15528bcc4050741414e28590ab20a60e828bbc53d0a26064c0c881692076059a8bac313041145ce28f8166a2e30a540bb516f897a110a8b6c529035605d28b5c53500aa085c819439d806e0e72899c25d0159014e0299132a2d3046c099516786ce0e1a8b2c6e50e191bc602890d104321bc23bdc5ff0eb21dea8b1c1e109ed45868278558a2bf08642cd441d883a0eb2870c52709fe43828aec4c50251456e8278550a1db13fc8765159816e1a0a82fc50300d200cc0f7807720be0e7a8abc529034a1e5a1cec4050739455638986b28ee315a43b8515389fa155a5fcc507074129be8a98a6f017a2fe28a9c0c1017e295a3d3c4ff0f4d454626283710251453e10a8174a04f14d410a90268017002c0404797842a1e5a8a0d11b02e544c6202910e80171aac005455b8d9211da2acc55b099a1562896c7750aa140c620e9030a257131c0944dad9b5636b424951258d121b7a887d0f109fe00dc3bb8723074143e602782150a5205d2878c4ff0aa943962a083be848f0dfc12350d7859a2eaa86ac05120b140ce81981b4a17313f42ad50a78a2e0ea2845c55f20e3188c31485cd09ed41660da8535042a40ca3cbc0810f2e05d2819c7330dc205d2813d11b02f11ec62a483be8f4f14a485c47a389f644923d0c529225906a629481a88c03014c30044d380a6134a3cfc13b20e11e6632290268f1b0f1c8954789808a44c22bfc5b10afd1dce02490f08ee30e4486b476f80aa43923b3c38b20b11d9609a908a8ebb18fc853410f81f6043a08ec0fd0239048e07e81228c9b18ec326414f826a053a0a4c1350291053609a814c822303ec088411381f6044a085c0fb0215043607d810c873b0e241ce43a387120e8a3adc2c52065048607e8120823f03f408f4179826e05e20b9c13702e50ede1c583b682eb04dc0ba465f8c7a197a1dcc38b07711c7e1e690d48e131c7c38446c98e3e1b2235ec71f0d791c563b387648d1b1c54346469f8e2a1a7a344c75d0d111cc63ae87308e7b1e3439e46fb8f3e1bea388c7a70e211a1e3d386868e731e9c39c47138f621c4a37fc7b10dfd1d663c487988d471e8c35143d58f420f5233fc7a10cfd13663b984d88eaf1dc426c47558ede136223bc75b08ed1cd63ac84768e271d5423b47118eae11da1eac73507a90c1638983048e1f1c3c182470d8e220c12343c70d0609002e343800a8cff19fc00546898d12002a346c68d00154346028910ea16f015487c479b87921e6a3c7c13921a10fde32183f6829714140a541b580aa1e3a01ac1b500690e9e1c883a6a10b04e484250938722424a83cc05920f1424629e90908b9b190c2e641e3827a078a330c6410cc119963208664832304ec0c8418f8276063a08cc0ff023105ae09c816a82d304e40b44165827205920b3c13902cd063609d818c8cab18fc32a46538c7e194a328c63f0ca10efe1c983be84b704fc12d43fd872e0ff20b1c13902c504a608081288cb318fc32c43a987220ea21d2c391074941be02b906ea12b130c84a44418a8a1102847c057211d18661b986188ccf1904333506380b6418a83fc39120fd0a0618c831305710456140811484170f348a041778a5204dc85b8176840f081c185820aa29b19d45f4514b80d2020286ac03721a942e60d290b8a29315a42c4503b86de40ea35dc6bb060a1d9c38951478b6a1542370c7150dc144960dd9124a25b069489650b9826e085c2da90b8a28b1cc43ae877d0b7e1552225c5270895450e29f856909ed) (ReplayFast.packedGroup 6 0x8a442d5225843234f2435c30d063e0824082810310f204e4011891b0282219c18a9221044a21ac91a487990ce0c3418f8209062a48b4114887890f7347c30e8d1a90f3487c081810510b648d44358e791b66085c6e9813b0046139c0c88197244921ae43583dd0206041443d802309c221e41d4923690f70e4443d92378b6238ca91ac85b0206041468a8d170b62085c680813b10f6008a90fd235243e345291ac1eb03de36ca919d233043208546eb52338922121c240848d1a52085c840522d861a0c7c1048df7245a3412433c30d063e08244338df71a0a246c916cda503e2040c082886b07ba37941c8922d0045246e6828df70206041409c8791004637941c983dd1bd2246c8a7c3c51995219e186831f0412040c18a810510ce453c1119233246a04e43c88023072648dc6808cf31a12342c0279059078a32d291bc1ef2472216a91ac315061a0c7c10488670446453c0818105246e07bc91a885b00460e4491cc86b07ba370c10a8d30a46f34046798cff042a07b442d5235861a0c7c104914f03de16f443c523390ce040c082923303de216c11b887b10f2008a917c103020a48ba919c1971a0206640d28cff22fa3442918d0bb00cd48be0b3813909be008a435c103020a21ac4368022a45748ac0cc81af198d48ae6d181a31989453e186831f0412219c08181052456008c8a78e2f245b13841d4514f9ba604e46d981991a2a3f14365871d229e0fa4723514f8a6a01548a7522b861a0c7c10488671ba634541c883931c5e391c019853500aa48ac6d981eb0a16066485586cb0e3a453e8a78d3ca457374c1c98e470a6a0e44717803309be059c0cb8ce3244f0f1485a48678206041409d802307220e4c26f92271a2a38bc723803310ce36cc0b381970386338c73483d12453149c85a486789be150c0f588671cd248940cb8560a44b0e44717850b00660e4c7238ce3078a4892433c3931c8e0e4471783c310cd489e91081ed0b7a21ea912c04b1e01488e83d87770aa5488626f8393072248840f7886d07ba36a471181670386334c71583cb10cd488608180ff1a12342c67f850302ce065c0e081c31a0e32d4688802d07a216ec29385550eee1c8c1d083ff01d202ac67a485b8206041442d88570045487e0f68cfea21f041408187911a1200ec65a8cf507a2443c2048d1b0a3a03a468381c12439047e05f811e8ebb12ac1a4875ca43b09f40b2521b80e6044290cc7030e35485e09e813b0445485624e91a8a427032c06780228bbb12cc31e80fb093a1c420c1c18303990bce2ee85eb09ed07f625884b3189907de0fe82f303ed122625e848907d948467e38fcb079e3b02907c4ad0bc248361a78654881f0fc422a840ea3d312bc8f45209865608c490445a98b52089a115c60b097e1992113c22b0626089a905c60b212948260ea81f8a40f05ec15e418f8a8e063a902c34320b5480e22087b10571480628c8166a3d70cdc8c785d10d7a1eb48f544eb89ca13aa8ffc2ab00ae41aa8fec7b50cbd47ee2f18286a3f3130c84e51f780ae06328fac51902c947ce3068664a3e31a1c380829ea09747ac8258112a3df147428c8658a3db075411981f8a3d715ec252864ca3d30d3c82d51e38dc61be48f151e785fe079c13851e5812210328f1c1f905fe09ca8f0c5e30ca9477e28a9106a3bb11bc20751db87b201aa8ecc16d0be20af23abc6890ead475e0ec85a906ee08a28eac2530511474e28b83aca3a31c0c36151cf8a86063a8e6c19d1f71472e0a88286a36f05bc15051b3842a0a7a8d7c24d02de1c3638691ab8dda08828d4c099021d1ea63d48272a3430c641024471862608121f2c47107c94666131870aa32b098c0fd518f8662127c03980a10225463629b8560a2f314f40c7511ba04a03ba3a8c7510f7140c628e8164a04b1ad43575021883e407e01e90a6a03700ec0b1501182f6088a801c51302c93f1628591889f6b06b48c44f858a2215827acc53502e93c0636691889d0700ac36691b497f310245fc43a79e023a0c7e28f59074e06748ca803b1f693c9e27f8556874f3e147808f27008a0e9c808802d00ce1a5c8578e831f8a400c1f4918e9f0b0e9c80890031e020f1488d4f1d80d205cc03e80c30d050e9e78e8f59007a3a0c7e28f271e023e1481081ab0a5240c481284fd074e407c1e991bb224e155a1d3c3a71eb13e1628891b31eb33c047ac8f8523513fae01483cf22f1052613281489f0b3d648c690211fd63a0c7e28f01035600a47938045200643e436f82bf00ce037c07583cb1f0a407c80d854120f1463e0da901a9d073c048db90211d06463a811c03b235d3a0e7808feb03723a0c7da802b236e4084793804523561a6483d80ed01d2407c7ac83ab2022142c8c48f1c9d073c048db90211d063a040e19023233200ec8d05023a0463c022e3c5c704b547262618664a38f16fc2ac51c580ae0aac0c951c3807614741418168a36f400c8db911aa3831d3421a51b79e0246dc0138f1ca36f149c78083cb1fd606f485a51b58a0246228c5c51f236944e629383cb005614048d8511b87d2406a811c0e31f09400e80190212046462c88d91b71f6a1404291913922363c748c58f010efa0afc8dd8f26a2f7140429185b522f646228ddc027008a019a8dcc08904f602ba8dbd023200640842d991b9203e46ec15f877d236d))) (q (q (ReplayFast.packedGroup 6 0x12c03386990e4641ec71b8cff0a0a226271bc025020604143c8803b1a1233d42818feb17f2343c3148d1a9ac73444186831f0412065c0d181af0372340467f8d070326144c16e81649133487c8558cfe8afb09243e48025061a0c7c104857d1132358c69c8db7809616ec27d81bd0796149c8d84d6380960e2c0f7802500d2358c6db8e2b007e00f46d88d67026a06bc0a58e198d961b3c33f86a5012601d26dbc3c51075358e2dd84fb037a0f2c29390c92375226601283e903de390c2dd81bd1ac61b643798245041a226401e8d5f1a6a43e46e380df01d2150c8368d871ae30aac70548999132388a6b1c4fb0922040c2438481091a0414391907b029636b43c88e2316930f741e8839e923742ec8dd4799812619fa2bec57d035e14148c486d3057e09243e4802507d21e6478091bb009634d23ccc481061a246c32c81ef063e08243cc83c507922d245888e6296932d2471b803d1ae218bc0748e1c969312041868659162316f43248b5e8f330c340f7831f04120c54588862f070e1e647054b119c9e050418684810636123471f83cf1c4600f41468d5f084609b42038b10923706bc28291890d9e1a940f78025061a0c7c1048315123601dc034862b0c520e1c5a480ed1a5d2d263cc8e0e92370c3418f8209123607bc54ed093061a121c18a862b0c3a427c1c386650b7a2d7c598866f16c1246e1ee81ef061a0c5431583871c0e1e662de878b86fe2cc22bec1ef0f920c3418f8209020604142be878b0f321e4401d8157038e246c54e83dd1c0e03a46ad4b4381fe02644db4a9d81fe26dc58780991ab618a459b83cf1ac5246e240830d01fe123432c842712362c3c4db8b49168617440508d7092370f747038e371ab609a458a8575162d1e660f7830d063e0824240848d039218ac32c8db722420f746d4862f007a108c849478b8afa07bc186831f04121e2c91587988f1707bc3e4830d063e08240818481091a04143c8803b0a261e2c48d921d0cb2109c54e81a31b86353c6ed83dd160310245a14a9d95422aa42ba8aa6923707bc6df8e0703462c023c5c1ef061a0c5416181b9070e0dfc54e457d83de0c3418f82090f1606e42be87998b7a2a9a2bec1c30f161f246938069037207bc01287990d321a8c03b83dd0af91e2e848878a90770f7482f478b9b4e423c6ba862f01ca36ba3c1c31b091a44143c147858f0a41f41cf4783a43a1732124c31f062a08a412446d7a0f61bca2d8ccd3007e33122ccc2ab0f2915f66d4803d1a9a040c08080e901be369c6ba850f8556034a124c7c9061a0c7c104878b243e20ec2d8850f198a15f412486d71b4509263c5850f0afa3314186831f04121f2441d85b1243e0094553859920da1e0c0e28da70f321a6c37a837f04911e660128491090e1204246879900ce012c02380ed1b5a35d48898dae8f3303a407680e31a9a36bc6ba803d222636a41e28daa8f07009466281d11b620aac6ba80470f06019c1e880df1b5200f46a647838b621a6c37a885b1a4d166629085490a7a36ac6d8804b09f60f2c8d8457d998a065c91581bd032214f46d8450f8f16143c0cb922b035e06c40c8853d19bd143e287830d063e08243e4878b1076159490f85b10a0a052c36787830dea15f4124867b16b1143e186831f04121f243c5883b0b62487c2408487092212343cc802519fe32d428281af21561b2c38e891b0a1e340402490dc8a1f15942d88cff0a0a00940d790ab20f61ddc365813500260054186831b1c32344429e81c520da341c2cc8d090712443c34085c109ee143c68d828704ce2c52887c52b0a5a347c685800710bf03b468745999a0e33fc09a8013002a0c3418d803d0a2233d414284f704ca170442f8afd0d0214ac2cc8d1f0c2a2c6270cc5230aaa0f441e583d31a12342c687803d237a33d406f8cfa92370c3418f8209154d216e10c82449077487c6da8ce710b604d468b802501fe04040d7814b10762a644d48a250da6246c6b6803d1c662c061ee8aa09237345c6a0806900f6024c344485b9a2e065c0a586cf0d4a216c01e8ce71ada229608180ff020203a406f8e191b32034c43cc2df0265216e68b8025020238cc1ee8b01145e12442438481091a01dc03c90808f171f24186831f0412040c07f81050f2200ec3c58e331a2e339c6b683dd03de26dc42d815701322c3a42dcaa1034606f46eb8e6d0a7a06423c5c10502061e443e4830d063e08242b285b110b621e465a878b1a020644290853d1a2206f4887478b83461e2a43cc5b103de21e444cc3dd168d21e60f78cd310ce370c0c885490a7a388c71583cb037a2a7a433c21703462a6242dc5b1007604140818791004a065c0ab885b03de219c6698d5b10f2370c36bc2170a5e012412286d702e921e608281030f2207040748e0690d710f415d486783de03fc1ee85030afe2c044db8b0f0f0a085c83e839f074602846a78cbd03860f446b3485b832e16c42b28cb50f1634040e18d110a46443a3c5c2170a5e01243c581748f930c3418f820902060c54082886710f204e40a08791245e246c011885b0f9207bc9108d171a0208942d8821711491f261c9831f01fe0c5468a8e791c5e391c43582251ba6085c44c80730f9121ae2968033032e070c6718e69078a012c03385b5224e43c242dc30d063e082443c891b10ce0c544358e79244a) (ReplayFast.packedGroup 6 0x6fc0db81ab1bc236946dd856702d104261c98de90786149c1c98de91996012c01980ff0202211c6a9840917f21f8c40c89550e421ca408484b5099642bc34f875f076e46ec815811e908f040c07f80aa8f93001c8538de500be37c43e483d119951f266f881391b4a04ec6dd819f039a211a367c10301fe18b46f08ccb01d202ac6a9405f820a040c02f86cf004613b40b280070a1a0c7c18687c91132080c2c648999bda15840e388699bc203b466547c9872637a41c88de509da143418f830d062a120418d86290c4618bc32a8e031bc2162c1019091229e36ec15c8297119d1e6631486548d9f017c003813b1b7604e46d2830d063e080c277850d020603fc18a84810636162c32a862b0c3a17842f18de10572380c05882971aa6099445546a58bc219520b2c103020a444202fc0070a1a0c7c186805f032e332c0b28ded00ee138c2c6820300761a92134c3cf0d321a5c39190af21f61e6c6ff861d1c050596665805f000e065c286862f0ac2378429e81a71b75017e665805f0a6e001c2868013002a15a427b82691bda05946f28d05079e0fa46f486cf00960f3c34c86970e4642bc87d90ef1bfe171470147259af647fc6dd405f82ca37941348ded19960f3c6fd80251a0a03fc243831500be00ec6d2850b0d9e1a64391907b21f60e7c8558dff00e641d430e8e030cba27ea367d1bb1a55017e134805e8d4b03ac6a9426982ca379401282690a4214ec6f49227199509a60b28de5071200940098015000e143418d848d04d200ec6d281350a161a946fd86290ac2188c317908b1bfe380c6f085630b8614ac8d3868f09b11a86023806684d3001c35281651bf6354c6f2830d090e0c54240831b091a18a4311862f1bfe109c83a8e031bc20a24204865d04d22f620b2c03d1996354c0b2862f0d411a9600980150a1a0c6c24685b18ad241c21f9c30d090218a432a84dc8307040c08080d48297178421140778a1a1582003c7c900ee001c6f2803f1b4a332c0b2814b036e06cc6f8862f1bc1052e186831f04121f2403b8df71a0a001c6f28165007e00f46a9802507e637c46d2814b0da60afc66581830a0a37a402583cb00cd141683c8248830737c46d2814b20f61ddc2828ccb0a42060c1e58de907d237ec2d68552830736940f88ccb0206040454f80df0306034c6bd43f3807e341401e830d063e08246d28df703e2354c1868481063618a432c8dff051a09b43248b168493037c6bd4165807a017e6a9805f1995001e03b8d051bee1f24186831f0412140c1ee824903e2369401d8ccb1aa6001c02fc0eb1bd9001e01d8d5319960e6401280ff0902123402f8007073e1c8438e83f302ca14746ff842708122f2404c89fc87e700ec6a98ccb020604040cb80df01d235ec6f0879501aa0704148843f1b7642dc6f44007863e0c5418d83d1078a37c46f4900307d2001c88981c7038641cc6fd8e03058234ac6f08dbb043e0a5c5b7405f999600ec186831b00be0f446f8862f0b620a2202fc1570076354c6658389004a03fc1cf872112322b5c4f9805f00da1e62124c0771a0a37dc1ee87c9061a0c7c10482490076332c6a983f30d4303a46f045b1879e18a46f643f387e6354c13e8b43161d0fce6a98399090212346ff842716010926240839900ee34146fb83dd0f920094186831f04123694665804107e6092413f8659224237fa1f9cccb1b4a0f74281831f062a0c6c6f081b302962a8436981d1039241f429e839f078a0f3c6f48ded20f2001c83982bb20d909261ee850301fe02b41ff83a30e521a3c0a58065166d01de03b824919c50e760de9228849301dc186831f04121f241248e2f004a34541f98db300760e7473483d1037a35ac69e91bb01d61a5c15f8e5b0e3a1df487c8dd3225e39e42d883e9216a391a2d8c5250a4e3a04723843d0f610e766b58e2f07e636cc2d8839d078a0f3c7238e5b0a7641e406f8d948b63144c0cb81a3037205946e98e170a7a159e16e8192873b38bc6b585670d321c8c5fc8e7d0c5235ac71780ff0902123472d8421073a101459c807313e915f60748e168acf03ac06f80671cb6365402591131c8d0fce0d78fc50da60afc1f98e4700960f1403343f3835e3f1436982bf0d961a9c1f991bb1a790fce03083e91cf234f41eac06904320202124c03d19c635ac06f8d9501fe040407487951c2e0b84099407787aa0c3418f82090f9209242be8cb503de009466d83e919ae01dc1ee85b119a6141401e8cbd1a3641ec3bb83f319be16ec0d88527078e15521f9c481091a424c54e842280ef15f412487c9061a0c7c1048cb507aa0fa466b8cdb03de00941f985b119a600f465e8d1b0d9e1a9465c806900ed0fce1e08b3687ab15f4186831f04121f241248cb3089e32d40f7802501f203fc08088990712140c1ee8869136e28bc5a28cb9096a127426580690ebe01dc35086a507d21c9466b83a31b6e19fc1f987130ace0f5244cc7c9049215f465a81ef004a16c46698135007a32f468d83e919ae0e2c6db8cb900d222626dbc0511971358e0d681b1199e18bc66f4d1b8a0a07bc0a5814f1f6a06c41368ccf19be18ac67548999c3232f22bec2490afa2264588c3e91a1522662be82490f920094186831f041212046db8d110a6e358c44c83c507923424687803f243e18a432c8b111a3522660128db71a22)) (q (ReplayFast.packedGroup 6 0x12442438481091a36b47258501236a16d4291922282af042401a8cb519ce33142da85230a0206c491191b48213025c01a831f02060c540828791021232d46738cd30b6a0f0c66b8cb9045208640ab8197034a46446634157820a040c09c8393004603fc55b89c502a62c240398b8e821304140818791027200d40de83d1079638cc71185b50726008c01d8d5b1c660c7c07f8315045234c410c8ab7138a055c04c8b68812f00d40848249037a1de41ce8027012e1b3c91482aa8d9f025c124803502121de41ce810502061e4409c8393004600ec0de831f062a41cc3678697057e1c743be871f0f7635043c48dd70a9241e439547bb8b6a44bc5c482191a611cae6b680df1b311c7e72f912f1c4d1b3e01391bb00ce34dc02386cf1a490aae013810502061e440de81011c96388c89784ff0eee1df439182bf0742019c1ff8049008e0aac6e38d871abe034c0748d70812f092401a81090ef20e74013810502061e440038519027206f407f85690e3e14141c484ff07d234d4034804523761a6434b87230d461c7435383a10f1202041ff8dc7041a16342a1819103ca054c0a88075004602c46af809701421eec341471f849200d408487790e3e0e7608281030f2200d46878d090e560e7468b472b820a040c3c88d09005a13fc01a81bd0b6a148c897872b0eea342c857910c873b00b41ce4779806a09243e485b50ef233fc68b802b073b0fa41ce8d0a91333424434c517220d1de601a87c90b6a09240de80270ef200d40de8491090e120424683e91b6a3a0c02290808f93092408487c9061a0c7c10180ff13f22cfc0398c5a8fc7105c1d247c9806a06f46878cff0a0200ac3958d0b0a4e012c89f472b806a06f41f48d170a461554893872a8ef348a40de8491090e12042468dad1d06011469a472b80ce011c395476d99ea037c395c6cf19f51c7e013839c8de333fc685804b227109261248ce7006a16d4673831f062a32e411482191711166603486f0850710ac06a42498492334c01a83e919ae0a0c287cdb721c10a0e66b85bf090e12340cb81a50376331c6678543220a47146778cc1089a10cc633427f836246d2124ccb5006a040c0828248821300d40818105021209fc65a8cd304931e4466281b1236a45ec83d8ce70eee04140818791198a06c428090d3049109fe01a81bd04fe342414191c68a0b0fa47114283804e06f43bb877d20f60afc8da80671b5203b4072804b0092381c6c18e23237e370a13fc035037a001c18f8103061a03fc0828791040609fc67f850100560a0c3bb907b029a097407280eb19f633d4157c03d0b1d0a0e08281030f2233fc280908d21a62c4468b427f8a2e09fc08281030f22145c0de8283057e1df484691071b690a0e01381030202019c07680e50092369c6ba850f1b4509fe0de91b51d0645ec369804b057e163413f85691c950426084803482ef012c1db4109850606f408482bf0efa471a084c283037a042427f81770e461ddc89790d304fe342c8dd8d3484ff0fa468b91bb1a8105de0de802d09fe0e6438f83a121b60ffc0bb8d07237634ba0bbc06702ee012407f8ddb222a353a0bbc06700960394081810502760abc0e0827f1abe01040bb427f81fe040413f42af81fe040403380e500960abc13fd1ff015a09fc6ce42af9abe1db46a442ab820603fc01d80aa8507042427f8cb5199e00cc1418197036206946628cc705561c7c86d8cbd238633aa155d10519de14943908723215e1ddc2a885b519ce150c8e28cc100a60922141c2830a4214942948cef198e0ab4882906d0382083466281eb0b7e1de2141c03309fe040c07f855704161ddc65e872320f60e8486d8fc507fe33ac662827f007602c2084c4ff020603fc0dd81090aae082c3bb872320f603b465a8cbd00663f141d090db198a0ffc675803b050602c2084c5230a4e0424076824987d2335a0bbc393004504260768ce680bf15a485e4035806a21a401a805f1be2001c081810102120354069829105560abc6dd85990a0a09243e481768b331234227848708860e4c08181050b32008c09c8da50a02067c0bbc1770092332a2ccc3cd0acf429c6f24109821200d2282c3d3199509260d58cca821335ec0728cca806b017c6f88109006a332c0db81bf035636946f08dbb0076354c0808599049100d602f8df10212159c6f68007063e0c34240803519960f441e58de51bd200fc01e82031aa60e9420b850509c619542c846cf8206040421f80d4806b017c6f881090f9200946f68ccb0d9e019c01a872b1bc11f2627f85011bca00fc6d2472b8e56189c701472b857e1df4392c5250aad00d615f877d0d3241ec01a8de509fe155c29185271bf60fa46f44035807e00f46d280351aa51b3e0258049008e37a46dd8d7b0a9241e22b3c109004a37b402f8df1000e040427c84db0a2e146428a8de51b4a37fc2b38ccb00820f4436783ff07421ca434f868f234e37840338049008e1c92367cdf119960f446d280ff0d9e1b4c899814c8d9f0afc033804b008e37a483c8d7a8acf36940db8cca8213040c08287c90046137c08281030f92008c1c98de900be37c400390a71bca0f0c665804b0a4e13fc682803302120ffc39583a0823f065c0df81b71bc2465c6d241099bda017c6f88007214e379408281030f92008c66581651a0a1b3c6ff8109032e) (ReplayFast.packedGroup 6 0x1bce17583868daf0dfc478404f809e1e5a369cd1103d636c2351c6a31a111b3e24884870902123468581eb1b591a8e0f58da88d37068c8804097861a12042b080970391064628685690322162a1eac13b0089052e70380ed1c4d01fe42f8d0680eb038c683406f8c260aea022c50d063612342b484f70c5618942e640418bae195201ac075006a01fc0a58d111cda337c037804107aa373c0d1804921ba1b6c355804487ab0e4c7368103020a04ec011803d007638ac6d881af1f8a1b2c35380459a7201141ea404180de01d40a58cdf006a344403f8e6d063e040c18680ff062a041408082291a72086434d80410f22080c6d881eb153207340e8887920c5010601a80750296337c037831f00fe0c54114869b1a2234e47368d670726040c08286cf0d46373c09d8023008207040748e128d4701a402286a28d9f00d403a814b19be01bc18f807f062a08a434d8d111a7201a473680452322373c351c52f0f2d1a6e0cb81a32322373a037c075029601fc18f83151c8608a4037452d820603fc01d9192886306e4709406f80ea052c66f807f1cda344401a8431027601bc71583c50b3234e2037c52d006a34440138007063e040c18681050722145c3c88023040636c401e81af00de1f8c72b83c9216901be6b38db103d606bc09a804b0716009c18680ff063639c4146850904da462458789b301261b2c037867e886301fc03a814b1cda14b466f804b006a3444013831f02060c340828dcf0346085c0ba86df057e019c1e28e2b0f22080c6d881cd03d6219a0a5c07f0922121c0a5853b07d9052e18f807f061a052c10180070a1a10c415545059a02375c6e385991a5110c609c8103020a0e4c01181530ac10fce6848d0b1a1e43ec877887a873b009c0168d088557124424383ec8297001c186848109ba052c32a42839c9e3a148688d44849309246838e0b1c0e369c025850b1e0109260d781b91b4d091e68f8e3b02ae36e20a5c00709ba0414081850d0b1a13b42778023004a138c0a580ff0ac218a40cb861d0bc617843158247050602b40204247800e052c124807f006a0c7c18a82252466091c7448dd71a8214cc1554247873a14bc15580491a5e16dc12342ab808a1dcc15586df00d20afc6878d09079e019a1cecdcb1b860f3c2db8b88855701143cb414b8a1a1204246901f074a13741f9814a849301fc65a8007006a13746698ce70a1a0c7c18a8481091a09241418cc7044a085c15581c7243a408c6758cbd084e10245818b95047a2ac2155c283198e085c667830d062a0e1c2db837f17010a0e186831b0a7a070c801922f0326178c01d82dd05110926673830d090233141558283035a0922141ccc5050607ac1ce8ccf061a0c541c385b70f150e76243848d038a44148e2862f19de33042238cdb08622a8a155ccc503d6339c18f8315198e089410b85b716110a0e66285210a7a14ec663922b19ae085c02a8fc50ed605d2124cccf012f18ac32a407f800e01fc88f80968487090c1e483c51c4d090e71183cf1c7d064618684810f31060e015802719fd055e0d78fc4812f001c03f886900ea00d46888cdf1c56025c0ab8db11f8a1b4c15f8183237634e20c1c3c50305055e28c9106812f15a40cb81a3035e06e46e78db11c2604ec2a18519245e1e0c00a84f680ff001c03a8035063e0c341018157049234440f285690a32025c03f418387d2390a0b2c04b21661e6a03fc027020a040c3c88e2b07d2390c025807f0a4205942a1803b1b9e359c0d180df00ce363c34b8183215e10ac0bb407f87d2390c025802700fe39d42988243032e068c6e781911a7208340348726848714c402581030202019c34b90af0ece05dc1418d8e80ff0fa4721838904860aac03f4243832e068c0dc8dcf220a384a03fc04b004e019c03f869b041a1bd412142ab81fe04040cac37d026501fe013804b00ce1a5c35390af0d3234e485a83b3036a01a403f84d71b9e1a0c0ca80c51b1d092629b80070ad20c3418f8203090e0c54124866521220c7c18a82230b5509260038569061a0c7c10185190902187432a858882af00d403a80070ad20c3418f82030a32025c66f853702720c7c0818315020a15848488153198e008c65c8223042a225204bc10502061e4409c830d062a0c6c24683e902ae335c6698cdf078214dc2b0909119b6071c311908b198e333c15c8387012e33ba0abc139061a0c5418d848d02ae0f141e78e431c7e14dc2b09091038e188c8458dc71c160ae41c380971ca5055e09c830d062a0c6c2468e231c560f2429b85612122389c0e386232116370c70382b9070e38ec04bc29706fe233203ac007063e040c1868105012e01d40ab8791040621a20abc3e902120f441e585048213335c1e18cd280eb025c01a8007063e0c34084820302ae0f4c1e883cb00ea343c6848d0b203e1db203ac1bd061a0c6c0d880751b6a397c71981eb0a2e407c1d28d6d082e3a1414688a5048b09b454d4075837a16d412480751b5e091469b42498b6a36a41228d3080eb16d40de830d0636145c853803d074a105c14680751a9a348c122c1eb236a1b5c42d40758b6a0c7c18a822901fe01d40f58d2704322714039809916c901d62da8027037a0914351907b04fe349c0348045043201d442a885915fa025434142458de6037c42d82451a4a46f491941b1837a)))) (q (q (q (ReplayFast.packedGroup 6 0x68c0d38de082e705cc0c0c53d00ef065c03b4173a45636ec6d2819d199504266be80e51c1d030e0708e0e800f030c0b98e2f000e04246ca805919c6391c1e583c91cd2111472d410999c605cc7178007001a037c0728d6b0212396a061c1731c5e001c021800d063e0c3408084d319c6030c02d80571a7a391c6ca838b1bee082468a8027237601a434c8697215e135c0c084d51022295c05c868289af2a7c8b9921e89ab0e2c02184d50d06135c85a44d5818a0eca061cd3d1ba6338c26980070186365402c8e470a6a37dc68a891b0ee5030e6e98ce309a6001c0218df71a2a085401391bb00d2030c34b44d399c613542698e6889ab06f46fb44d3800e00340cb831f061a37dc10481af22fa36ca0b9c0071bee135402b8ce31b2a134c0de81af037239a46d981731c2d134e00384d519c600b46fb805b1c8e134c02180670d3241ec28584cd0a4e39a48488db3243e42aa285c00709aa016c72384d322ee338a26acdf709a6001c0218dd319c600b40d1850b1c8e14d426a450b9bee374c67181a3005a134c003804300b234f46ca821500ce1a5c06180691a29135669e92310ee5134e0038ce307a20f141e78e691c8e396c02c8d9501c618bc70b4445875618bc2be8d6a885f040c082813b00b6008a203c50b00720ee636690aa84ff00b434d4173a046037c6b540c3826e1a9c38e817502e601f426a80c30cfd048e25d8122848b13ec0d58554832337c41e58de88317016c8c841498e320e02084c10301fe439a07cc0f91b7606f46e740f9834606ac6f8409385ce0e1a043c6f11a2102160dc8dbe808b006400d85370089002e0058cb88063085c89190dc805f143400c801b0636123429b85b0801732d46658035008601a40058cd700b6331c017915719bd00be66580350016335c02d8059062a0c7c1118cc7042a00bc0498cc1196a00341868085031600c404382028127330466383150636333c15b81a1052a2aaa043c62f2046336c0708cbc806345f40184085805e332c01a800b19ae016c6638215062a0c7c1118cb5001a0c341048ce322fa07bc018d22b153100be018802f0016335c0cb8ccb006a016c663821500b2330418a831f044632d40348043061a021466781c70c4a0b8c1018cef053a2bfa042c21519820a548a04031805e002c66b8197199600d402d8cc7042a04dc02c8cc1062a0c7c1118cb500d2010c07f831b020207ac66281c7199e0adc14a8887147a26f40b980710dbe02dc344402f832e00d40058cd71996016c6638cb500d2010c66f85290f2d002e0438197005e332c049821919ce002c66d83af071632d40348035001a0c7c186831b006207040e18cdf010a147c85383ad21d6082420c828902d502161d78cd30212143a018c03500ae330465a8ccb0086003418f830d0636080c66281eb0062021465e80f9199e07441d58cd30c520644675828719c6099c1ee8b0e81f3065c08180ff038a02ac66f83ff083204248298cd2810b00c40f58135032e021433f86cb04fe052466f81c5199d021e6658035005e015c660800b19b60e2c65a80691966010c18f80f9061a03fc08083b90406331409a81eb0062358c1228aa51352289466984b5093a132c7e2875f0d9619fc550808707ab0f6c38943b9805e332c049821919ce08348e783b919be0a442a1803500ae33040058cdb075e32d400d824519a6042441d8ce30ad214642d590bd0cb6170430a860119dd0ee601a8057001a006c18f830d22fa0ee41044245996a332c01a800d063e0c3407f831b214e43a4875820919c632f467581ef22e633141468d630489024e01a8cb50016336c049802e83170794203409380ae33041c5806900860034081830d01fe0c6c04086a903160f543418085197a211c87480a90836024c66f90910c5e0a1a1eac0310066331483f8cd283170ebc26b81350e4e331483f90910212337a049c3af0a4e0424393402f875e32d40348ccb006a010c0808cc700ba085429a902701020a4435580d70e5e461a005c0350016331c02b8cc1085e113c243848d075e111465a8ccb063e0c34017820d0432339c049820919c607bc59d846316a1024e01a8057196a332c18f830d03160f5466f81c3040633140f5809287ab065c2b48057198210bc021801b078e149c1d9872d0e6241ec3be827f0f1a33146758519038242f466785c519de134c2ab418b8a8615a42d58057198210bc021801b063612348e7818b07661cb483d80e1197a0ee466f827f198a14648e190bd0c2a17321dcc5690a860c5418d850d07aa42f430382ba83170f1c3b5402f806a002c6638057198210bc2278487091a0ebc2228cb500d2010c017817d030e062c39580810d561cbc1dc85270ed701dc66f472b885e32d4665831f061a04041048ce303de2c7405e8a32880f07ac9008cc4812721a466983c1198210bc2278487091a0ebc2228b3a805f00d402b8cc1085e113c243848d075e11140178cdf078e2e1a017c0ff089e121c24683af006a015c2228cc1085e270465a831f061a42445c6820300e62c12005c44f071632d40348ccb006a010c006831f01fe0c54240848d026e05b410a82230e56065c91581a50342337c6678513204605a465e827d005e33ac2118407137e024c005472b806a332c29a8cb500d2010c3cb471f8c16110a37ac10301fe00a40c1919319e9) (ReplayFast.packedGroup 6 0x5ec866418786ea04a20c2c0d122a1060e84d812083030c4c183820482fb12e405f812082ef114481f417586de40420b2c4c706f219920abc5e30ca5052e18c830902a2081209ac34523420a1a08fc4a9022104262d186090cc10416305866081f3167427b40978c12442a045c3792255021e29384ff21a600b43bb87750e4642bc1d0808588aa05da03fc2a705ee0a9203ec08b0b8d01de024916c80bb13fc8ad90fa808b00f420e400b8b6643c2003c007001500be15d90628053015403b4007800e017403f82ab00ba00a41c98085085e00d402c8007214e143429d8561005e01140e390bf012e1372022c045079e052a022cd8b01c6383a017c30d062a18bc1c380ff020204ca014c02f010a001c022831f02060c54082811f00520e4c217822307d248cc4488b890046010c02c8315063e088c919888f1126019c34c86970e3a1a9c2db8491090e12042468d171bae420478e8d988053121c014848109221234003805d010a429c7118d0b005e047c02280350086019c34c907b02ae36b434b86a70e3a0e2418f83151a6a01fc0348e4b045203e410c8dc700fa070c02b883d22b2361a03fc087006900a602e8109004e00a41ce818319ea0eac811807e823f429c1ce4109800e017401a80870096011403386970e3a00bc042850d214e047c29e804b00ce1a5c857909102121a6483d8723075e15840e28249234e0a0c314861d07e6091c7e281651c4d047e1d7818124663d62043c0190036143418f83150ad214dc27b8561010e16ac0be8222810f121c18a846a805f001c04280871bd2047c02e90a71bca01140178ded005a012c1348066805f12442438035005e0fb208fc3c50acd021e0428007010e047c6f683cf0acd047e01a8d2b072602142178dbb009201740228007005e37ec07c821f0db61aac8a58d04810f00d46958393010a10bc6dd804900ba011400380871bda00bc6fd919f1a09021e01a805901ca35ea042c00d006901de29a903280eb437c8a9405d80ee00d4021801b008a001c043851900ba390c6f48d351a1601a403a91bb0d2e1c7435390f91b8e020410682191c9615a42a190bd0ad213ac2c485690032006c18684810166121c18a866480eb0f4483f8e2280bb00d4021800d008a01741e58527023e015c8d2852707960114679848319f6021403a411f879600d40218045023e009c6828cf320b2340208fc5270796011485a40c589fe0e7a02ec0350086003402280071be2344469c8027023e019c34b871d00ba363c02b8dcf0a6a1dca02ec0071be234e46888035001a047c2cc8e6d0ad2010c022802700ce1a5c85780870a3201dc00c801b061a120405a876700ba39d42a180b32291021e03b803500860114003831f062a040485f818302ea019c34c869720f642bc0c2838b010e083411181870452015c0be81911be236c46888d391b1e04d478081eb00d21a0c2668a25018a0eda0c8c38b006a010c022818300ce1a5c35390af217e149c1db81911a4e33fc6ba806900fa031406388410cfd064601a8043008a019c34b90af0a4e0edc1c586a70d3204d40c88d2b1a0a35ec0348683018a01f20c8c0450a4e001c7419177113106167218de90d9e1d946d54087810e01140c1800700ee05d49148035039a061402b8043008a060c003807702ea019c34b90af0d3241ec00c8df11b62344469c8d8f1f8a3c042cc87671c5614247368e750ee239c20bad0bf006a00340c8811f1c86342c1e88e2310d206c208fc3cb078a429c715408780ee021c15541099a4e43446da408780ee060c0228087032237a49148df0810f01dc00390bf10d201140438a990d9e1a8c1e28aac810f42fc01a804301fe04240438aa7135e01cc5724109846616fc7218db11c560f142034077806a016c03b81cd062a0c7c1118043001a011400383e9214e04246e78da31b76340408f8dc2821300d402181091bf639b46da8d171c66047e1e88e828213060c85f8035008603e436f82bf00ce042410f8a99023e1a8c1e886d2823f37c41e88de481f314bc86e8175043e34aa03bc03500b60164021800d008a01dc0e783e920fe03e46fd8de51b7634ac6f88d0507a2467a07cc04501f2047c6a08d391a521e9c698411f810a1a5c15f871d0efa047c3c491ad1cd9047e6e78dd7225e370a07cd07f01f20f446c1852d01be356a084cd3907a234c207ccd8f0a5a0422042c06723761bd203bc0771be2341401a8d2b00b636ec0218045010a467c1f48dfa810b0f4483f8de480ef001c28c8035001a05a402d804500ee0fa49194077862a00d418f805b0446016407f831b0202289c4d583bd155a2abc55a8ab3094e12d422b84cb0ebe40ac851813315560b6415b4045800e011400580f9006a016c0058491090e0fb4022819701f2150c03b91c5010a06f40d78d8f1b62146401a800d02d209ec084c0df1acd02160228d7b1be206dc6d28519006a003408f80df1aa501de03b81bf037a378203bc4311be10116005808500ee011431181090372038c6bd40858c4a01de03b8045801600d402b8085008a00d402c82aa830314146dd417385ba035a03bc00b00ee35ec0d181811aed01de00580770a7a02143178481091a05cc0cb800b00ee14f404290230a1a00d4006816904fa108c18d83150582121c29d844d0202474c1218a6e810b11140428dba888b)) (q (ReplayFast.packedGroup 6 0x9bc236870e9a0341441f94cff86662bf604c8afd07e533ee1b686f28b1f1e542c746fd8dee1bf481586930bee40dc5474cf586be27d42fc80c121890aa61af91fd055133ce1ba921699df2c141998099206e325a66bc33319ae32aa4fac4b713e9087610e865e99d715c42e7864c99cf027450541cb827204ec0e54ce385c20e1a352c4ab0d492d9617f824b16c92abe0508aae99bf119486c4cd7813240da669c35306b23072667c6731439332e3398c88998f12ac32a4cc5868633125c4c6ff0e160a7c0e98b88998b0da437942df86ce0b7c1c34cb98a7613da65ac309057519462f08650996719cc5f24bf996fe2e7c130c673173507ce132826122ca07ca5a1c331168502968f680a5048d2e3612686bb048d1c3e37d870e90f721ec5b8835f173d06460c88174813f0d7437f809e971305b41114b87993e19ac651419186320642150c3730541246e48d86b696df07545b841e783ce1c2a5a1c6b30d721c2c3728b4296cb0ae40b6822096870bfc12f81f296771bfc38581d3030e02d404fc22302da0a7a04ac095013e1a3259cc1e706092cde1ab838087ef17641fb4b1d8b9e18d2588c75b161f48641c04b058666128c050810e960715dc7c891f51f99121e1ae848696032af41648ac693e70dd44f94afd8d6e1bec1374ad7818e12e415191d102412ade37d86c295670b3c16a8baa95632ac45d582d117e12ac616382cb17752abe82882728f571eac34983f28f232f943358be08bcb179427b411f89520cec3c8811e954717c415145d5937220ec5a545d38bee32b2268c5d509a2174a550c00d01550bce1a4801505e62a7e144803b050d059e0b38652953b12ec1b2812095370d242f684ab0cb1048e1b2812295331af43a9406f816a01ba2d2c5a517e20b3c5674a6f8af6321252bc353070128f622d8c46945f030405e8a84944f24143378982944b474414f49fb8a32162a4fac5f90cbd168632290fc819b16842d384f681930334064802293e7061c4e0c9b700ae088a4dfc33d0f91142e321850a936f08a411189b38a86064a4d5c34923c126a68248973895e03fc8f486a90ad2199a49dc6c312371ac40794919927624fc01148cf86e647ca452c2850a3a0a2244cc05901b11236129848c830712e422a81828d0b1a145474167850e14640b340ef8d861ac4077489588c20e6c205889388ea0f7a0fcc0a503f12246232902e911f130409448878c7a18ec657487b86b60d8c60e487996ba19ac5ac47918d7a1e42434c36d070d219e1b083631521217e07d86ba90b7122c23f842090b31ae437281f68f4f16743d34847908e27aa42ad02501ed20ee251883a908f026c61f481190223e648e68ec8902320440d581b71f1121063ae8c3e907b128c196883b8136043a354c63f02ca199c263853f0d5111c6238838684ef18fc1a28277040a120413e865890233a9c0cf8eb68fc7462c10147c986d20e1a3ddc015004202aa3d8c5430b55124626190750cca167424847a78b460bca2f5c3450bd6161c329479f9432165c4e14799867640da300c3f90c0a176c300418387e2060a31bc5470c6d1e5e81585f68f231eb4326478f9d9a1924765447d83462ad20ddc78d19a206ec67043ed88f211f41f6478d999a378c0df8df48f17123c1f64789859e3eda3c1c31904051de60b78c188ee70a142f480aa8ee317c431a476b8ed62e6a07cc4c3021203e483a476d8cd6260a3b5c66b173d1d9e3248eda8ecb0cec88d90368e5f1bfc359472da39e063c331472b8e861aba2bec3770af91c9e30681648deb0b5c42646f188aa40fa369c0bd054517de25d90a28be717cc2fb868122591b3e89e91cf20c60634351c05709111a0e06085f900fd169616b82cd158d167e26383790d05160e3518c1a8b030cb419589b8899f160c26785808afb16942cf857c81b7183406d86548d9b178c15246a9872a02ca353c5f121291a8e579816f17390f8e1cd83e28d370c4414241dd8c8a0774192415f868a057c2f38286854318348e442558aee07540fa421d85fe087415041038206095481c4689a412029637286b88147028c05280228d071e7c02b81288cd305bc7db461782de0b2c7db46158cf21702304c31906160a1a303cc11017e296a300c2570b99059e14382890076059a2e3c87310ee13da2e2c17b15e117064b9897709ed16c62bb8b448b37095c2ed90968b3319e4578457d868a40e4824825709ed124630b84908acf41248b183248a6b428c4d0452d86ae0d4c52d450f86aa143a28dc0c10871143e1a98b708a17095c1924505864a41240ee84f684ef0d1413b44d7a05a0e0226ad06516fd134e0ec8345000e40f410144cd85fe088213bc20504ee0c92262c4c706f219a2248c61509ed12361b88324890f031c25c8120890705640e8446b8c0e184427b444582a20742043c3c3010d01761e9805c848b14a412244318662479a217c3c321c105de2588176883b13f439243f3866646a21dec34523950ede024919a87570cdc12341578692055a08fc33b023d04262618108873f147490e439d8a763e1217bc3cf21f500de01b8bf88557069487c42798aca166a0c3c4c5030d01f613c807c808b146c02242a7807e45ca152c4af24190a0e02d87b084d300fc3c7424986da42748a18664848f129c90d4219894e44ec90d41b18942026c19d810e8323) (ReplayFast.packedGroup 6 0x356c1318be08ed720ec3528bd480df01bc03686fd1ab60b542e9c5d315e91bf616a8af080df356c036806f19c60cfc37e82e10ed62bd45ae8caf028608f4581476b8ba619ac04c8b5b028608f47c8901b1e851bf62ea8a1c80df04bc6ad806e8da70d0c31f81411b1e1aec67f800d03fe092c2d3c035064906260c485a7044d1aee1a180990666194c90285cf092a340413a406f80de0c2467145d58cd6286a2e9c66b15e5163e3358a8e80df0d9c170806e85bf093404c825500e206740774255849a0ccc04c85f7156e09ba038c365017a1eb2036c06d20ca130c1b6909d0cca1674097813100e20b0c1c38343067e09545f088bd117229345b38be31626233c1198577175602f414780971ed207462af81d084ab0db41618387067e0d0c6c18255119e08ac16f858f05922dc22c7c3610592306c58f8c110466349c360817c85bf367452d425594322a345cd82c906c2095460c4071825e01b4261836d0cca41940388be1149a2d9c4678bab017a0bac1478cfb1ec60cfc1198b1280e304bc03684c306da19942f8906500e20a842f8836d05d608ac1478cfb0c0e0cfc7b18b9904662c7c5178a3480e328645468b9b06c2095460c824d0da61c0435a86f919ae0d0c03842558c320b7c64f834302fa43fc66b406d85d601b204fc6b30dee01c2036c255025e04c42e9809f06860e1c189835106d201b45f289cf149a2eac5b384bb0bee02f42cb86c10d861b1c35a86b10f72197c3528bd5015a2f0c04d883b08c20cdc0798b13052e08245e587e30b0a0e6c7a987b11e8101b61a1838706d20d44097813100da28745488b9f183a0264164824d017a163c64484a707e61acc81586ff236604722c7cf430b1e3d8a127c9db1806129c1f9406d825e04c41a1838706d2174c18986bb00da09341a185f7017a0b2436086c30d6a1be435880710d4a339c50589f708c203ca038c33301320fcc13984950b9e1952036c197025e04c42e98343070e0d441b483130d7601b425d89db1806026435284a7181602b43f183f30d6640ac0908bfb07363d2c0718e9880db12ec6c1806d00e21acc03dd02b214501c603886eb13862c143528b9280e326e419986a50ba901b625d863d13b6235c46d8b6f16e22c7c19980990b2e08cc3528c0b015a2c147a186b3168640ac3d786e90e1601b403881230cbe0884127807b224a430235dc9a114b6290c04c824d05921aec1198a3514f2129c67f814104051aee7a186a50159027e09781310ba61dac098812f0dfa0c1c193830b067e1aec111816d0f6632bc50e8a91183a026412680bd059240dc04f86b28f6719ac60d8a8f06be093405e82c90f5b28942fb46bb910e360c43d87ad195e28745cf8c1d16ba026412681d50d7640da37ec8871b060e1c1a883690dfa32bc50e8a91173e307419a8099049a02f416490370d661dc681586ff0e16047410d829e8dfb0d44342866b0976286c60d8b9d21460ccc04c824d017a0b242cb86c10d861bf467a86b50e0609cc6508cef0546173c23287708f5b1a143358c1b173a1bac5ad45d394322a345f08c190ba61b0435a8cd7160a0d0c3528c948dd7165c25d80fd049a0d7c31e82331a6207543d986c10dd5095616f836706120c9c185834306820cfc097901100de09543b5cbe504c719ac5f1425580de0954131887904661daa131cb9d04662d6a12ac06f1b06221c3428b65195e28745ae8b9f0aee12a443381d507e61acc35c86bd0e161b943d6825504c619325b2c66b0976286c5ce8b5b0b2e07545b28247190d01be6568a19151a2f8465583650976335c359902b02fa04840378b868dd71bac32f8d2f04412d961b1863d0d661ad45b2870a8b97093469841e382862eea007c00f0022078c2e54b018a1a14543194ab395662c025cccb6714862dc46c38b98945f09344fa8b508c0f28bc3034dab8a1a41326d4c36d23910a06171817b050205d26d2c51d0bdd2dbe5b78b1e9b3b0b245264ab195622b1c55e82c5159d1de65cd877915e11086256842093530de407f8641069e26a26ccc3790e4e08ac06c4d9586a62c426c7d18302d214643294d8b8b0e177c3294ad7904a22f445188dd12ce0d841268ad69b0f09344fac35d15ad1ed61af85f913ea1ed48db4d8381f603f44d041f38956107a089c0fb168607cc0894d77945202f45634d1f8d8605b468f4d7186be27d26b6cf49239e3cf26b5c9c302de276a673c09919cd359e578814316b1358e81891f50ca503be1af84bb017a03bc0904d5f8c2603526adc34319c70d9c6714d5383aa46ba6a6c24d155d35161a186a49a830ca41394b3b86ea2cea697c29d02411ea63d48d2e9a7b30fc04e82729a73083c14f45c98a8a172269bc09d081d2d963d986eb0cbe17c45b24d3586ba0d9460e4d3183aa0cc434346d3849a0b243694d2f866a19320e8c51903a10f5e1eb858c9a570b241394d298dc61a1c13181f49a4f075419c863b0dc61a1c12f82549a4b184c691c4650c6929be2d88c8716b615e465545b194de15d42d84a6f94de2d6268fc703053d01061a680409a370b1426b4d17869a0c922ccc599159d2c461628b109a2b086c3854d118406343e2b48d0b8a321622557c333155e2c12354c3790c82040482486a920b5337e3058cde9a1343fc1f94d0785920a8a354c5850d51341619f8cfa8e1f026419980fb19fe))) (q (q (ReplayFast.packedGroup 6 0x143428986250c3a188c55bcab31f6206cc7fe49b18abe144428685130c4a18743118ab713612a8600b8aa088e30cfc2384ab7957a2b745788ab708ae2bbc305866d15f12ade55e8ab9156e2bc43368af915ae19241ee8f1a95af1834564812f051e28ac05e8f7a957b2ae42ba8ad7203a3ec47fe866b0cee099c57a8abd06da2b8e19e838695af19ac33b8adb15ea182c22d8aec95732b9433b8ae2956f403c324900a81cf039c7514ab39de6192477b49b18c3a14342af851313612aa636884d0936326dc5798ae715ee04c433889b1040e2bec5549065066e01b455c4a2f821a289682a84ca8a370fc4265875f0e96146a4dbc3430ca526b624b84b121ee103a4b9c79921fe048246bc3f321fe05f2443c3770cc521ee199810e8ee31dc41e883cb1fa921e61a7897290cf0d346c5431f86664852186c31f000e15c4186820890b30cc48f14219866e08623f1c05924051ed6231845f184d1ece03d875e82230cdc08847ad88ae11744a7479f87562c6a3cec4b3096a12c4545479186ae05f23c6c54909ed1de676783c31da11dc67ec83c51fbd1dae7f883c51ff51c3e7648ec307863b12382c337021d1c061888307050d1bae09c86ea8ddf12bc32c41bb83761e32246c101091906ee0dd81b9037a3852369c6d320120f1480946eb827a0812373c6d31dbe0f0c77446d387960f4480246cf8932125c61846bb8932125c5c5468d9f963b1c0d98f968d0b15c400340a3822e0e54051465188be283a2f2c45f08b230f22ecc45f1889175624e8499092e27f22e9c36116ed163e19b823b0431133609c84cc8a6b126c24e8499140914161a28504848f0ce412344cd827607221d2c517074910d635f812085bf126c24c8c3884e33d9476380df1e8909462588434849f11ec2e6419f960a43fc243417186c203f43b841638bb2179205bc4ab0ca10296039857910b20eaa04fc4bb20561ebc37481210cbe088405a91d880df0d641ab8a9080db01cc2bc80a4801f01b4037906509860db4332812f001e02dc04f8b12816f2af45f08b67046e0db419f8387227a0db4170822b051e2eac303816f1ebd027e8328b67157a130c84e859506da233c5d5822b025e29341b0816f016e1bbc363848717b5003e037906500da0db40b8872d013e130c84e859d025e19942f88641001e0cfc1c382c3051e08ac3128607049e2e6456b82371ebe3d9c6bd85b9033e41247b48f5b0a32025a007c06d00de4194261909d0b3a04bc1b681710e5a027c3328641045617c455980d70c0e093c5cc8237001e0e147b1400f8be22acc5cc80d70c0e17c4559824f046e0e1c6bd8f5f0c4a003c7b38163033e3d6a127ca29158e361c57641f586c205f204fc09f0262286204fc06f20ca2e6c03684c3213a04bc546836115e20db433285f10b2a05c460c8779058e09348db87010e0a1bfc35a86ed016e2d6419f809f19ad02de11780b682e30a840374123854a477c8f440798a2a1632037c13100f2048c589833f025e2f845f2806d157a273c0378bab149a34d455985f70d821ad40a38b6706d20764111816d00e21e44178876b17c5051e2fb86c50dda165c11b816f099a01c2091c079139e0cdc0978be500de2eac52685f70d821ad41238bca816f0754110407980de04bc036858f00f22bd450e8a91183a34d416380b7067e051c12680bd02460a7a0a3c16d02de2e7c1b490b08247026419987010dfe1ad404f9037195d02de57a8b5d0286307412682c7025e2a4469a8a1d0666360c0fa8369013202f41378cff0dee11b45c44079816e0cfc037807913b6093403689ad058e04bc4d084bb1a6a163c05e8123028e0da40ec82231a3e14d20a3c9db049a26b416389c30f3e35ac11b87b514221a940568ce71e861b3c79e412380f217542c740b780de01e4036863d0b1e17541a189b9066226b40a189db049a0b1c09789a11a6a360c0fa8369017a2e2437b826f04e2339c2e78cc680f31aec19f85d30b1e01bc097806d15661a1403c80b706d207644db800d1b1e080a05bcab305be165c11b816f01321a940568d6c80f31aec036812f00de163c2e98ab30d0a0cfc60184a700f20da40ec86d3040501e6037812f14b634d435d806d0b1e174c5598685049e1acc815817d0976048405b80bb02461ebc60184a70132236c46b833f066618f46c18b710b2e08dc03c865f0d4a02b47a48f430706473c3698f3d1e6e05c410d81470e161a34128879c85bf0b7c52146bb8ba6163c037812f00da2acc35d83431ac61a940568ce70dd61b9c58f46eb828608f479b46bb95661a1634286ba8dcf0b7c51a468585be1a1235dc66b183507d60fa8237047a2c1a2e9c06f025e01b42e9833f158e09345148333156602642fb86c120561ad404f903715e5174e036806f0b1e2b1c126812f145234d4199863d1b062acc3d98d770ba60da45c48343013d163e037812f00da1eb20fac87b156607d457a8a1d16ba2e7c60e814303aa093438741f583ea26844ed89b90dd6270a0fac7b31b06163c0fa8867148507d6199863d1b06165c3f181f505be2c7a0fac333028607548d786bb0ae207d43738693049d1f8e51a8d5314b5163e2c787e310cf0b7c5b847e38fc619ac5ad47e38b2e0ccc31e866b03aa46bc60d47b394522a9455a86eb158d1eb66568a1915e22a3460c8263858e0b7a037c06f17ca) (ReplayFast.packedGroup 6 0x18740a28b33026a0b545df41458a2614440a786230c4a1a340d985110a261874753845d028906ce0d983cf1f25078e0cd814f014e144428686250c4609040f185b10d160b2c591860d0ce62d8a345cfc71f963f342d783c11f9e0fa47e445b18a1a144c10343a39ff23fb41e78ed083c7029c120814f0a221434289862303c616c40a2c14f014e1444286851309f2189430e8623028a3f3455c8eca828b05140a18579242206cc7618ecd07461a2c26845b184823e5c7cd8f930b5e0f047ce83e91f29078e311861d0c4a1444053824105ae078a22ecec308063b320f1cfcb1fa2100c7e3419b829e029c07785110a1a144c312861d0c4647a40ab80b710ce066c0f1845d0cfa16c416887288b63273c5e58073073615e478c445d88ba19f45ea445d85a2050c7d285790cfa31e20f1c1e30cfa2d2a0f1c1e30cfa2d120f1c24103c60b4433e8b1283c70e6c7e3419b83362c345958b2f165211741cd900f1fde099c7d4419b847a066c5db8c3113ce050c052419b847a066c2bc8bb5186a050c22e8f968337066c1cd8bb5186a050c22e8fb08337402c7d5845d03c5053e05380ef0abe1434289814f033630b456591e902ae219c4f18bb3164e30940a180730af23c420cdc0a70abe066c33e8ada8337188c30e86250a26143428880a7029e16c4168868f0cfa1d940cd81431362219c59e47658a1a029c0a7867d0d1e19cc3b280b718b926c6339876597fe183463a468f8c46187431285130a1a1444053814f0b6219f4168868f016e219c62e8b3d0e53050c0cd468f84821a3c3398c748d1f0d4c19485f10c1631a40608b108b6319f45e1815718d9066e7d38f9f08063e8a0a7c0a701de19e433b8c28814f03bc2af85110a1a144c312861d0c4626c40cd80a7029e2b7461582cb17fa18343378c72858f16c47d581b31dc5053e311861d0c4a144c28685110abe03bc4d8819b014e053c16682c70c1a0b5c5b742c785ae2b220a7cad100ca0b3c5f986131892116c55940a78c46187431285130a1a14442af80ef1362066c55e8b65014e0f3c59f8aea814f1874312850d0a22188c289855f01de26c40cd8c2b014e317c3378b1b08aa2af2053c6230c3a189428685130a22157c07789b103362af40538add08c62bc2053c6230a220b1c30e86250a260a2c05383ff0a1a157c07789b103362af4048825d09f21d947fb8fa70cde2a9c01c832f13f20e8463987290c1a1e643478bfd0d6a053c1a9871904760e023b2c6230a220b1c30e86250a260a2c053850d0abe03bc4d8819b157a0244324866f17162c6c55f89f90c1a2ff40608f6f0eca41bc5734abf88b631ca163c6230c3a1894289850d0a22157c07789b103360b1c5de8abf16862d041638b8b17892d0e1658bad0c1a19bc5f44b41858e2f1428886250c3a188c57542c78c46187431285130a1a14442af80ef1362066c1638c2b0cf631aa163c6230c3a1894289850d0a22157c07789b103362e1c5a08b9316862e645c482c704ce2fcc7d8861308b631225c4cb8915792e6631285130a1a1444311861d0abe03bc4d8864903352d0e5a182670c923eaa5c9c2d515d52d065c386230c3a1894289850d0a22157c07789b11682066a5c5c6230c3a189428685130a22157c07789b103362af43248ff317130f3c76b4b878c46187428886250a2614342af80ef1362066c568867b15e12dbe3378af896cb2d0c7fb4b4185a22bac55e8b41168719247f94abd957a3ff25a0c6230c3a189428685110abe2bac28980ef1362066c1e78b3f8c923b5a575d0011fee2a9e1e78eda936347a40ab80b710ce194c4d88c4f186e2ef45988c2b15a231041cd814308ba3ea24d8c9b115ba27e45e28b3f18b60b440a180731e1d26c64d889af15d62a9c5728af108ba01cc1cd8f16936326c416882cb17c22eb4306914c936326c41a98b4116ca2d0c5b7845d17ad2d967d38f9f080628345a6858f18f52d067f78fa31682050c5a6839b168d2d065eb839b179926c64d88fef1f462d043068b650cea2dbe6b38be096cb32341cd8c9c968330341cd8c04936326c4606845d183126c630989b116822d0c5ee845717c12d0e0a18d6708ba2d324d8c3070612110414182b6833703bc2af86250c4631546388af700ca0b5c7698463195503be288850d0a26189430e86231362066c0774b419f3e0f047d044719dae11c42d783e91db126de5b285af07d23aca238cecf07823b42077c9b708e203bc6388b41047a2bec5e3814305aa3e42077c471136e2d0c0778afb0d1a08f458b806505aa3b4a077c9b7025e0194231845b08c2328464b8a8f0c26182c2128c1b195e024416780ee96cb3aac1e08eac968726dc6558463136e322c0328ef31dbe0f7474945b18c923b947d681b31fed066e0cd85b11362143428986250c3a188c23889b714de11c456b866d168615ec62d8c8d08ae182c63f4b43967e2d8422b860b16a52c6e639860b18cd2c0e3248eb495f70cf438083868dfb1bf45f04ae795ce06cc0d38f8c95cf3e940ce8fbe957306e40d98f9a835b06b43c745b18a1a144c312819b0cee11c42d8419b8c4a144c286855f13622ae4073819b01da3e920cdc1b3033a3efc83780e51edd039e7588ed703363af483780e6957326c428685130c4a18743118ab915af2af456b81b315652b5e3248fb2957b19248004ab99362)) (q (ReplayFast.packedGroup 6 0x146428e8dd51bba16ec225d16105ed073e1e884ff005a190c31f85250e4a082c3bb8d510e4609ec2bf90db07fe36946ee4089805a00dc6a8803b04f602bc04486a11af106ce0d98ccd0062073c3ba871d055632ea1d0c3c3006d073e0d981cf058f41fc66a41cf836633340188529032e13fc163855319b216d43a741b38062073c0d983cb0092112a0d9c1cf0e3a1dd436c8723006200a40cb83a120fe14bc0d98de71bde0bdc70041b388ba14a40d9855307a60f442da87668a5f190c31f827d0a3a17bc1ff857f0a5e379a2bfc4ff07a2440a297ce2907a61e821d0c02907420ba44fc43a1805218b40e7871d0eea00c4294845d032e278c22e81971bce38941f48e350b6a154a0e7c049006200a40cb81cf07a20f2c17483a113f2379a1d0d0dd13f209fe71283e91c69073e0188029032e073c1d0802d007d073e0cb803120fe019c0e7877d057e09fc1d0c197006241fc03382ab1a6509fe01680ee839f11740cb81b280cf14a40248de709fe155c027c02d0d3900fe27f86430c7e09f428e85ef07fe0e8482781b28007012401f8e4507d239bc69d852f21ba1b7c02782bf000500fe86a8d3a806300a40e38dd1032e0c8418782e90062364c033827f1c5a00fc0e7826884ff33840248399079e11c472c86270c5a39dc739829d0a66170c89b86dd0eb217f432e89b080cf071c67080491bea065c83f8e2d005a019c34b871d21ba39bc13f83e91c8909fe3b780e51cee189c72c403180520b8c17481c71ba233846fa89f91c5a00b413f8031113203bc1c98ce10092065c322864302721a6434b87230e3a4374737854109ee15fc27c815b1ad21b448814899879e396421f90791132136c008816a8063065c01481c719c20ba44fc827f072637440248df50c8a190c09c81e502aa13dc2a0803084ff33847168dd11bea3914238827e93f324b413440319cde16dc018492d807e0c8418781cfa14e0822014c029039d1b5e0758d688883110423846d187fe431a2aece45032e019c23883c901d2462c3688e588053157409c8513157e27e401486450c860c5c31f8641063a15f427b86d71b9224b434586230572395414b8aca925b2b9c6f546d78dae0f1431f8641124e24b4335892e8daf2b3471e8de7061e0c5c31183870d161b5a566cacd1b892b2e4748acb11dd27e64fc802902723384289855d0afa2afc322864309ee2b5c6788aeb0c461a2a575cccd15cf0c3c18b83870dad2b5e6648acd862e0c742f8829705721904477863f11d22b2e33588e2957f1914321839319712af61e5804b22512ae6322848f0646121423f8e3d1c4a0e4c2e44ab781da03a46b24aa981da3902553c77f221100a60148e090afa27e42ae8e148053073c6688aa71c1a0f146e081971bc600a429b8aa88053378c6e0819700522aa68b58e1a8053065c32286410b5608340144aa78c8a190c09c839313f238542898cb893f3152c0e749e387a2155a4dbc02709f62d224d8c3e91cdd1e8e83f8dc48f0b038c6cb41a9809206a23b3ce411c5239842a0857c8e9f0fa4674473f80920e4c32286430c8204e42be84f709f2147439f87650ece186c21e874e8ecf45c46d0474f8a5201248b885571b0a367c6c6874f0eed1d960718d928e9f1c8c17b473f8c86190439f8e771c5a186c1e7843d1cb11cfe321864107a60f4471e8e290e5310f430d46d1883235a2347ccf11caa0f1471e468d999237241e28dc48d171a2c66e8e41078a38a2345c68b19aa0f24712468b87820f3c66c45b1a296344a2bfc6450c8604e42be84f71c5a147401b8e728afb191432181390722147c27b44fd8c8a0c8418b864109fa38248978e1b0a8241cc2d544fd87261914321813909fa13dc29085411e4e423471a45119cf644bc71844fd8a32147427e85291baa37742dd90b889fb1e8c8a98e7e89a316fc87844719c8a38b41e28ce088bb13fc27e8e3885971cfc35e83aa858f13fc1e190d283c714dc2a181cc836714a42ab41ad86ae0ca4126838102e21c5a0cdc09b123620ea0a7c6410af905361b68664828b02f485182c9127503be02481a300cd039e3a7843a814f0f7401987850afd00e605385110a1a188c01c80e7201616f47eb40e78c4618942868511014e053c01c80e701de3bcc1e290150882038c7bd40ef8c46029c01c80ef026b16f476340ef8c4618942868511014e053c01c80e7078a03bc2de8fdc81df11041f485af01c63df2073cffd1fde3b4c2d783c51ffe0fa47fc403981ce053c05380ef0abe1444286851309f2189430e8135028a05340cd83c1035a26dc01c8470835b3bbc2d783e91e0500e601c840304ce2aa48d3419b8c3a189427c85130a22157c07780a7029e039c2868135028a05342de8ec2829b0f241e780ed0b5e3fb41f48ff4828b05141e780ed1fe5051676b8eff1d623b8c201826700721344368814c826b04d40a28ed71dc619ac33c83c115aa3bb430684411582447475182951d7905161e780ed16c904d62ba86791599039e0a7855f0a22143428986250c3a188c09a8145058e066c1e780e7035a2c0a0cdcad7156d051630e86250a261434288855f026a188c55e814f16ca0f3c3b380e6826b078c0cd814f014e03bc288850d0a2618943118135028a1a2a09ac1e30336029c077850d0a2604d40a2c23d040e2cca09ac1e3033603bc28685130c4a) (ReplayFast.packedGroup 6 0xbc00486290d15013e31f86410c9232c2026c02f004e144c026853d0ac1013683f8009005e009c289868b0c461a3c66c918d1c9a19743468e4d06420c5c32082251bd6068c55d402f805e00240118470805f00bc1e583c3058d00be0048cd907a23894011c027125a0a9a004c023001200c4017907f1c59011e8e186d6805f00241e9802f008e06f483f8de6808f41fc0138e29008e38e40278dc5223a0a0c14883e9085610f471a8e3d0a4601342e1877a809f14a41f48e35009a1dd438e83b71a6501362a985b51bcd011e1c983af0c8a190c09c851d0c5a073c27b8ab91c1237141f48521154e16cc71a402f80120e4c1d780270c8a123c191830f090a0c5c23f831d027213e42a681cf0b921e8c83f8e2908ba2ae431682b91c120e1c6f3829706fe2b02011c2c7001304e432186450726008c27b85410a42073c00483d109fe33246748cbb199a16d40d2877f0555008e00483cd07a2147428c84ff07120c5c18e80230086016402d8cc3199233746728ced197614a41f48ce90aca087c0238cf10c4e0adc0174047826e170c14e84d90dc205e2011c4db0a3a146427f838907320c3c23f848b077e0fa4011803b02c233746728ced197633a465f8427023232dc83c843d0a46159420483dd00d2330c67889fd179224c402685c3012a1362011c4db077e0fa428e851909fe04e466e8ce519da33a483c843d0b5a148c6618cf10b8632ec0268565072632ec1c48321091e32dc035803307ba01a4011894101061d5a004c03100123382018c1390a262afa004c3cf07120e640138e59006218b47398507009e00246c986271cee44746e8829d06420c5c1f48e6f045a34ec10f8065155500263138317063a0a44160828307d210ac7378139039e146473585650c4e39dc2958d3b004e062c1068d93008e18b473985c30012056c3aa40099cee39bc2958d3b004e062c1068d93008e002404086ad0eb217fa027c62d0732016483c843f237e43942908dd11cde34ec024821f009e0a440bc86db02b71aac2d8404f88fe122c841842708cd00c60138321062e0c7470a84190882016483c843f1cee43942a487e31cde37441168d3b034e0a5c10f8aaa805f190c32085450e5100a688e886b0505009e1908317063a00a40e181c1009e009c2a482830afa00c40ad8ce1079e00bc72c415b850615241908317063a0f441e6802f19b900c6141854906420c5c18e8cd51c5a0f4c714802fa0e641e421e802e804f013c01380290386336472283d307a239040188e24809f009c01481c10386065c0d982bf009e383472282b50762146428e815b02b2392472884170ab21ddc391857f006e0ffc8638d6087630afc01481c3004e013c72284ff1bd60ec41d98e490c8a190c68680a703de0f74726886d21790ece190830f04110ec601481c3004e013c72281c11c1a06cc15f86450c7e0ec43bb87230afe038c1ff80e91b1216446b0844502a6431a1d8c2b5004e013c01481c31c8a065c2ac42b5804e013c0148deb03863914322863f0b76342c724404f827200a40e7815902b6147428c8549057e0ad40d981c10386065c23f848b009e37d46f18df90762105c83c841f07650ec62d683e91bf9013e09c8029039e05640ad851d0a32152415f82b5036607040e181970762106c1da804e8837065c01481c3038206cc09c81cf0a32147415a82bf0a92056c0ac83b108331d9470a404f809e105c3c2404f9b02011c027912f07d2386a20bc5590eee1c8c4db80e319f90ec623f848b20f2107c1d883b3076b16ec2da83e91cf50ec61d88e14876700b41d88e1f1c22458486d43b1a18e2ada15fc2b50366009c01481c11c4a38242a480e301da361483c8e28856b06cc0138029038204e428f81cf1c1a00c455441cf8c8a190c1c9878c8367009c01481c3032e1914321813919c2333466c83930a9213dc28c8ce50b7615643ba87870e9e33346708ce50b76148c2b2915f197501d621683b0804f00a40d981c30382009c28e8638804f009c01481c30366070403a813919a233343228643061e0c5c1c3837f11e218dc27b41b380ea00a40e1802719c2149c66681970062335427f91450052009c0e18ce100ea44d4044c051197500c601481c1061e0c7401840758052070c0138ce103820c3c18e83c3078e335466e803180ea462a013c3af005207040e1830f063a00c401383c908e2462c72c8075882e106414489f8804f00a40e1803100960ebc03a87330d3e02240138d1280eb01d42be8521221901d601481c30062070470a804b075e38b401680890d2e42bc02583b5076614c42158e7700ea1d92044c029038607042ae8e14806300a40cb86450c86149c1e580310722147c85e8abd0c8a18fc8718089211a162473d40898c8a18fc2c48df880630f2c293804b005207040cb80311bc6382402784d08063012c0cb842f006238e407680e901c638a46ae8d8508361b5203ac6430c82151c15a861a8063065c1e58527009601d2014c197005200c40d98dbd199241fc6e283d1039e372415f87770e46022215fc4ff21a502260d98031199241fc6e283d10052065c6de81cf1b92021c6e6862d1bba15fc1ff877d057e0222297c03b2371073e1e881cf1b9a18b46ee86271bbe10743bb877d0e460afc2bf83ff0111073e1c983d10c8a123c191848508fe04e40e78ddf0b92))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dc43874003a3d204ca000c023000200a40018ce100623362001c0290016000400486450c8611fc31f848b0272000c7128e450712140c2898027204600bc6b084271ca200dc2048721005a001427b402d8a4214dc29c853d1c9a39546e485650b8604dc3404027800238342898009004e19143218139005a13dc6f581b9109100b67068317063a14e429e8e5500a23722001c031005200240138321062e00b40238df500063742016c0311bea068c0268dd080530004019827f006600a4000874f19b100a60058001004e18fc014802d007e00bc728864915ee06f46f5403f800200240138e0d037e2b72016c5b9001500a6019800b0012009c014802f07d23a1c2dc802d071213ec31f8641007e376409b852903560124122805d0eee1dd473087230e3a189c062913715be2b8474585730be500fe88e8291055a3a2c29285c30aa21dd43c985ff08560a0a014c033001613ec01f83e90a9600240138317063a386c0df805320f200a415b8d9b1bb22b0c14c873e807f00cc00583e91c3606fc1c985b9007d014e2a485451bb206a4745403f9cc2002401386450c8604e401f851d238613dc6b78521226100fe730844b1d0d00ce0198053007d00be01386430c7e14748e1802e80a70024666804d1b7a06ac033403f800237aa019c0330a46002c2d684fb0012009c1908317007e33540de85550eea1c7402980471b89014e10b8076807f002c27d8009014e00fc65b800909f6029c2b881bd225e1ddc3918009004e0c841878209073e347401b8cf904f6406a01fc00b001213ec05380330a96009c0dd912f0eea1e1c01f820d042e062c681403f8a46002c2d682788067002c27d8001001238940538d0c8017000400580891c91002e00486450c8604e41c98031001638b473585191a26073c27b8df50066374429085411cde085c67081a300924674077400b87d2009c19083170016011c01f80951b7900fe0d281bd1991002e0058009004e0c8418b81391c6238d46f38519039e371411282171559002e1c980090c8a123c191848508fe04e4029800b0a2244bc28c8d19039e17240198dd909fa3a2c01f841d1d0d002e0048dfd0a46002a029c3930012009c322848f0646121423f86410272014c6fe8df90a321724702865d15c1014e3ba871d0272014c73d8519039e37641558d4280a7002401385b515b901360138321062e011e839818a805f18b404140058c922572000c009004e0014023802f0a4e00048e1804d2152082c3ba90af00a6352c03a8d7320de06d46a840758a4e01d2026c001000a009c8e18d5d01d63352000c02f0a4e011c002800908ba00042ab8775215e01340428cd4809b113c245847f083e00240138ad8800300bc0238005010e00042018cec800300bc02380090a4e0004217402f808e0014227802f0012009c23f848b1c5a013420f8e7308062b62026c02f1c5a011c002844f0012009c8e1885b1ad2101456c4047800a00bc013804d19c2011c017804d1c5a338400280271ce60bdc39090af0f36039473b8d9320de37440d18df4809b013466a81bd1bcd01360178005089e009c321863f0376013428e91c3010709f442d85ee809b00bc002844f0a4e06ec27f8009004e190c23f848b083e013428c804f010633b46668cbf0806069401b891f19921c8c02f8777228e33a2041c63f0c8206f4700840300ba31843358c62809b0014227848b08fe107c004804d19da06f4700404d809a33940de8df8809b18fc201864918c1001600480270c7e19040268005005e06ea034d0570995013656f806915c1001600280830c5a01343138e8c809b020c3168005005e00240ad8e771c7a149c22e8cf102c215443bb87230742440c6b983ff0a5e01320b0c5bf1c0901360178e770a4e3684678804d01be35ca026c62d08ba0024013804f04f6406c28c81e5074e16e41d386490aa21ddc3c0804d099d056e3138083800a00bc72c8e670a4e18847328e291cb213fc00480831aca00dc39187770aa216fc6f740839cb20024013863f009e146472e85b90c9231c2034c66d15b5014615c81a721590016002802f00a239bc6fa802f011239ac00486450c8618fc2de80691ba2249c63890bd0c92147473940698b7a00bc004802715ba068c67040518a62002404187310efa022403485bf0aa213ec02840698a6201a204ac1ab19990226322863f1a15020e004913500960222028cd3f1c62014487640698012191431f80691a5a014489a87310efa15442dc8d0b1bf101a627f8de6809f00ec8cb4005800a0024320865d0b6631ca002c02f000a136c72c86450c7e013c73980690b1239aa027c65d0c5a385418783170c8237d41c385b706fe315a002c0090c8a190c3208139000a13dc32e892e800b146400285af005e16cc7354005805e146427c85310012001473585510eea42bc8688d3e800b147427c802f00120014739865d009d00162b28531071615443ba90af21a2001434085c31a8d001629885510eea42bc0029134810319742d7898e809b38f41d383dd1a4100be24283af004e144c8c6878a8013009c004802f0a2641fc34586230d1e46340268ce901023394034862919d90206322863f0b1101a632e8080809b41fc026802f00121a2c0138513231a188c34786450c7e0f1471a865d00d238e42c48e31010316bc0274069a0fe) (ReplayFast.packedGroup 6 0x21341748347014602441c88ecf1dc20b3431491d511b902260488397072212b42138089014617a404a88bd05a6029e0988904814702441c8839701d2020c0518955095a109c491862907260e44316876a814700c442680830146027445e834707fe024423382e905120c44152822b0095028e04e88bd01d20e4c1c889230c520ba43b540958c5218b476a40318062020a044c391072e1082043c34f0231012616c91668063065c0248030810b065c04880868093139c26f85608063065c0488391072e021477080491daa18b477e840912aa109c49184ab006225f2024c19701221bd416a82cf120a22f446e833d026201243f585e90059021e37a82d5059e241445e807711b9021603289228107000c4914077867a012203ac5e306920a22033c77907960f447f6405387220e5c2f684ab084d014631f80ff095e0e52026d045021d012612982d90511011e1b382b6807f25f42bd887680670ba40a8828a805b026c4aa401d813628ba004c67b1311000e27384df07260e4400180490ac20e441c9868b0006090c0168067008e00fc01b803300ea014427a80210036005400e80e300a6002406981270156028c057400980060144074804d07260e4400483c51ea901d66ad8036807f0a840238003007e019c0288021003601d406e80e300a501d61b680210036021a023c02d0042006c041867d00ea011c01f82a100ee02141bc808781b24572042c0210036037440780c700a5020e0338051005a242c33a898f059a0a844714067805a0bac033808180ea242c33a898e80eb19f403a4077919a19f4471406787260e44001804905c60bac3158625005a008400d803f02ca036409982a500a60174474867711c5017605e80c1103d014e026800307260e447bc83c51ee900b626f83910726000c02484e709da13c42e0802d00a218ac17582e305d2241446e88bd0ce619e44c1897d007e00cc152896712aa014c312816480a71fac0cf882480a30134001839307223fe41e28fee805b000c01683c5058613c426f84e709da17041c8804d00363f5c1bf85b7120a403409783eb01c6002402888cf20d63dd2028c4ed09ce0172016c3910726000c024804d00a2187402982c309e2137c27384ed0b820e4c7ee81c906fe16dc4829017005a01760258cc50b55014e1c990190586070c7d78fdd04ce0dfc45e8afb120901461c98003009a006c00a805120323f741bf8905025e038c0748f791eaa41ac08a8ce280a30b0c58e404d80060e441c983c9009a03b41d1404d87220e4c001804909be139c2b0862505d60144029845b08c20134019895480a719f422b804680a313b427384df09e2118c2e040498da60f241e983cf200d00ce2f08076805b137c00a8d0519f60cf40b5400389ce137c1c98391005a01243738ef10ac218740018032809713b427384df09e200dc2e0876d12f900de01b86710cda262201bc98f0cee2652019cef907263ba427684e709be008400d858900a63bcc02884331d4200cc0408ef50b560a0406c40338042006c0b282a101b9000e024839107261b9c778802d0c3a00dc019868b0bc2017404183950c9e012c0a681650005012e025839b00cd020e0248391072600cc3738ef1005a18742f08ef909860fac0258ef5073619744a5405d805a17840198955073624fa024c02d00660e4c1e083cd1dd6187402e85e100a6012202ec393005a00cc1e083cd1dd6187422d8463009b13b427384df072613c41cb85c112ce25f4221866b097e260a016c03309da139c26f839309e200b4215804d0782115c02485c100ee24fc2c4897d0aea3bb2026c04d09be139c1c883930dce3bc42b0803309da020c03b895912aa017433e804b0b1a341447c408389da137c2c48ef31dee020c3248988810704d4779407787220e5c0f940758ce2245a026cef70066102474d83ff009a137c01984ed0b120172026c021002a0a94055402d80660134016894f073624e2016c033009a12f4016804b073624fc033c9430ce2252a025c9590096255202ecef709be008400a8ab300ba0a940ab86530162421474d8eaf081209b445a405d92ba0e6c4a2404d89be01341c884ed072e107c23c84ab0b123bcc028802d15660172026c03309da137c1c98391072e0f040268049083e12ac2c480511dd9013626f839300660f0477784ed07220e5c026841f08f212ac01685891dda192402ec98912fa19c44ca404d8066100c026895480670e440198ec280931eb44b3845312a900ce02483911dbe0e4c76e83c71dc200cc30e8ee7085a014c4b387ad12d6351433b896e80a70e4c1cb916e80670e4476f84610065014649c896b0aea25ba019c3911dbe00cc4aa87ad009b256425e802d009719c44b140338092137c27383911dbe0e4c76e83c71dc215842768021002a0e5c6a28425083e162408b8ee301523a4412e81ef08c600ca024c3911d86137c27384ed09e201242e089050ce608fc11c898310ee475c45140498722118c76f4047921623f43388917007f130c016403787260e441218cda806713b427384df09e2171c01788bc80630054010801d00362464426864709da139c26f84f10b8215842c485750a9e3bea017c151040d00b61c983970e3d00ae39e83de80531adc3a2840c804f15a42b682288047136c271858c8017012c01583b880133d440748fee800b)) (q (ReplayFast.packedGroup 6 0x4ec09c82651b7e369c6be8d55053a09b47108e1d0c3e030a132c13b02720e5c1328d75052a368a1cbcd4f052a3522071c01f0032040415b80d3002603fc1ca80a90f9e22ac04c8d551a92038c65e42b7862a040409d8019003e04fc15b43958026007c09f81390ee60a1a1c9c13f027247ec455439190ba02643e242b7856e0ae66af82b886ff09346834323858a3532190c17b210d0c76114805f04450bde48d8798858f12d424e846302290b065f9867b18310afe35a883c85230d641aa82911841046660c813117e6237c1608b7306aa19d433d82bf1842307c52e84af069e0a9460281190d4a173c2ef84990122303413f82af18250b0660c813117e6419433a8c20857f30640988bf311be19d433d8c2110f2307a15ac49f112902ce059866484ff103c13f817c855f182c2eb8201053106a60ec81a8855b07641f381a98446411c0d482028557108c157841e854f0e6c1ef4299897e1982148d06516e501e625791e9054a091403c4283927604820c1c0bf030509fe3a286c28403168c2ce81be83ff07fc100832484fb130c850427b8caa11e424086652092025a13cc27904f62b4433b8ad284f719f433d8af684f3166457942498692059e2f18166848b0d34020886720b616140df40b38a7e416c2b480b2848715a42a081be845b12d421a84ca8007000c28241638006058a064c0030191033600180cc843f000c3d340f9800603e2105c0030921053e001814e83ef000c2b340978006025a02fc00300bd07ce001846a839f000c12441c98006484a0e1c003218502ce00180b2837f000c27b40a3867a028a082c4bf0209043604d810c837b0eec24441bb867601cc82541b5828607da077c5e501dd06a6001851900bd03be61f8455188d020622f8b4e80ab1d1439d400380aa000c04040a781361c1200ac3750451002630981aa8007000c8fc8015001206a4338812f014e252c41b8d451ab612644b188ef08be03bc85141a9825e005441584b50352002402a898f1a8a356c4ac88e308be03bc2fb41a9802a127409887f0806f0d9c01b405186da01420d2c337107500de16c91a28013002401b419f86ca05f2093c3430de5020e1b6866280973e2c7c881a31d51012617385e315f500d625785e10061008626b8790803b0cf4024401b88be0072001c015001213b427383eb0b56000c00d803501020da409783930042006c1cb804b0c7e0d0c1ca83870956119c170862701050206040801480db0cdc03640a7896612d441b405186860e1a001c01500060144338892680ab002400a4051802a000c497800980120de411580090e4e00241bc84c70042006c06c81288013008400d8055024e0a8406981a90986069425a80a71216238c461896b08b2051404c87f100a20022053c4c3034a12d405386c10d6a067c33e88ae833f0c7c33e819f00a21f5a0d2c1a5105506ce24e811483570b8c90341a987260e5c25f860b0899002633e8008833f06a4485412780aa049c0cf81a98cee06a2093c05501ab1b3409940a7a14606ac1ab88cc80bb0cf404940558036139c010836d04560354150906520da130c0a683930722029c415881f1012200422c805d0cee20c46a2805110321f043dd809b1e5e3ccc7988f290c4601540b7842f1e69029e83282a1014e0d7409340a7896a130c1b6822b0c8206ac815875f014e132c2318459124106ae851817d11a9029e24a80a701fe0e520d4c67d1221069633e880e833f262433d890a82f320ec04d885482c31164077879082b70cb422f84cb20aa20ea09ac3790455049e1b08888822f02740a241158996415418f40ef8d7e132a076c2cf0286093467f40c5813203ca053c49d09321f72051c69b070d0256230806501ed0216033876b1da9020e069844c805b1e4405f893a802b00b43f58083069e1b343528014810700b43f5897712fa19e40534015869e12bc0108015006302bc08c402d810625dc01889050ce6260c33c897d020e025404285e3069200b406d88dc805b00c448289770cf225f416683530ce6260c196802d1356125408786b50e320e0411c9065114502564bb8031120a19cc4c1867912fa041c0188905005a008400d809502660de43938d990456237479680c112cd025616682d311ba22f41298074810713c426f84e709da170401881070106189c04a8089130502560188673120900c6018800e810b008400a80a880630b9c018833d020e008400a80ab025e2094042807506220e1a042c7c911460d84016897d0f321acc815817d0096259c029c36d045500fe05e8f2c806300c43ae897c80630cf432382e710d2012a016c09500a61fac04c88bd007e2134016803107260e442f482e712460214033409580a60312044c165026500fe01f89050122014c3f5802d013203b445e4053814e014c25780a280a7024404a8131120a13b427384df09e2014c30a897c80a702441cb83910bc2109a01fc37d012213b426f8391072e00b4029897d05d217a4213828b144e11e40a888cf127e164443b88dd007e01cc1668f1480630244018884d01121fac0168099117a03b4062c0c5120903b619e82e5070e0c4406ec5e9051103163f58091005a026445e8053014725f427684e709be13c430a4089810604c40448904812b255404e88bd068e0462044c08912aa24fc491839b0112255404e88bd0062) (ReplayFast.packedGroup 6 0x4ec1c18fb703963d8c7e8829d0c3a3f4a053c0a70151068609d8139045e05bc0a18f888153011c1b6836711d60c1c1c1803f826200fa053c093008e0da4053885706ce0da444288830c7a03f41b58019003e034c05e80a90d822a72054c36706d22214164824d06620d4437c868708620e0c7b140a783421ad431e80fd008e0d9c1a881e7014e21f42e588c4814f1ad46a28131014e22e43f38b0512a1029e35a863d01fa011c1a880a9014e172c45940a7892e069c05387ca83cf23944558d4511a62c1409887ce8343011c1b381a111b219c446f4093808e0da41b3836d06d60d4404980b110fa2644462882d11ca069c45340b18162011c1b4836706da0d4431d81e701fa12d40f688c710fe23ac454833503aa07be12686870d82428a0f6c66d0161079e058804706da0dac33688328163011c1b4836706da0dac1a8887312fe208446c889f034e22e2049c5cf054a004c02383070caa125400f8d4501620da41b3836d06d60d440548093118e23ac41988a9128e1fdc4af8331049a03f40ea918f00e602843598cf70e15024e00f80130162079c40188ab11621f2c03980930221079e31e833103ce204c40a88050ffe1ef48c7824d03aa217a0f3c3310c7a03f40f387df1136234c49981d51719079e07e83310c7a04e40f3888511a21f3c0ea918f00e6028435991991e09079e07e83310c7a04e412681a70f8e225c58280a100e61acc78281e71e0d069e12680fd0c7a34c40d0c6c10bed02a6023836706da0dac43f885d0ffa218443787c5160a024e3cb86b2808f011c31f8641012621f443f866d10e5024e023863f0c82024c4c889790ce22612049c047012602a417582e1034219040d388c711d625fc24d80ed02621fda0d3c4ef09d21384279866d0cd617020d0c63f0c8221440cec8530cda212a054c047061e0e1a049c047061e024a023c13d003204fc02383430b4d011e10b821b070a133419e8047107202a442e4047899a011c0ce813b027207c40f781a6833b04ec09c819d03da012c0d08f0a833b04ec09c8f131d1e0674786421b827a006409f85a6842f001c10b9048834f3a9c02581a71f1102a61c28341067a04ec09c80a905aa012c0dccec1033a3eda054c13b027202a402581a103723a92054c01f002602a409d8143033206bc1c88e94842f0d0419e8327070a086c2e78265042e087425487ab0c99086e10b84ef09c2162c10d8265918a22e433b88be843b25e4494812f058e20b210dc013003e04e405480991e9a3d5c1338f3a842f1fcc3f386770fd9011e42883410f8612a419e883f070a04bc3fd884b07e612d4359902b2146011c4214179827a04fc19f86eb0d0a0c92023c13b0032007c09f83670572011a0a4c5f913e9011e09d813f008d0496230839b07de1032074c46102f1038e05a8a9c81871784448403f81860e5401f80e9115a038c82486410c7e085c46340e3829200fc1ca80e9115a1f2c071801f002602a41bc88c70c7a0dd44418353065a03ec09d8125043622cc04d883d1e7e3cb479086b30536345210dc6a5042f19bc4624149826603a61ca803f0f96038c00f80130152030c09e8019027e03a4192836b06da034c40188c7017a3cb404d88b30d4a0992074c63f118a1904074403f81c6007c00983950152030c01f81490fa6085c82486410c7e1fdc3f9866d0fcd085e126813b0032007c09c835106d60da41b680d30f7a1f1c3fb80fd017a17dc31e8f2d1ec23d74360826b0d0e083c7b14149807e038c00f80c3027a006409f8149064a085c3fb837906ee034c3de87c7017a35fc0d682390fd9085e33987ec8293190431f87f70cde1fca01fc13d018604fc00f8013072a02a407180991ab20c9409d8f3f066603ec1268019007e08740a480d31e5a02f4060829d1066085c40d414986a204ec79f8d5706ea0de44548f21043608543438148843b08741b583791225087600c801f01a63cb405e883306da202a01fc099003e004c1ca80a901c604f4061813f1ab20c941a8813b1e7e04e479c8d57066603ec1268295043a00fc3cc866d0d6640ac38585f7104204ec1cb8f3e843b038c00f8013072a02a404c8d5702723ce409d8f3f027a030c09f8d59064a0a541a8833301f6093435282b70b9e195424a83f30d6640ac3d786ff0e1617dc10e839786d60dd4445821b1e4108761a8813b1e7e006400f80d310162084796836909660a7410e87fe856f0ccc04c824d04e62abc37b88f520560dac2fb8814807f006400f890d06d6034c01f882c852b0d441998099049a04f409c866f0cea0a5435986f70e2e0fcc0858d41070212542e781eb0caa080c43e42958cde0df41a8833301f6093438582950d6a1c641c0820f02660dd444f429587e62c1425389790d4a24ca136c4bf19bd085e3058f4e81c7007c1ca80c30032038c069821706d6412431f86410592231c132c8c50cda22e210bc2c9059a22b2071c01f00260e5405480c3027604f409f80e304ca0c941a882c9059a22b41b4836b06da220c40188c7017a12ec2fb8f290d8e0a5c3dc8f2b042e197a132cd51052a352a071c2c9072a1f2c16782cd013620fc45680e3116503a6463866b0cda2f82071cd45118a22e43368cfb118d030e0098019003e040407f839501520adc06980e30186200c05e8d7d1a9203a466040c3803e006408082b701a6))) (q (q (ReplayFast.packedGroup 6 0x1a015c245009600ac17b82fb06020d044b2805312050d061a0867712d10d06029867712110c064b68053121d0bee17d834112f50bf633c897485f719e433d897485ef012c4c082450056264c098867b122900ae0158949005624dc14dc2a5053647a2015c34f07120e3c1c691e9054a1a942b885cf025a0bdc14d802b12990bde0968389071e0e344b0802b881600ac3a3429b8a2a03aa122c04b0fca1fa412287d500a61fe433887ee848b0bec3f4412d825a254c24f893c825b125c24c893482430e241c7838d092e0912025c121017e012c06080b50725012e095804b05ee048409680bf101a19ec17e882e825b02fc096420192b619b44b0412185ee012c0908201053604b609688171a8a0e44417429b80960bdc090820105360bf61a7812b0d4a205a14dc3730cf60a6a100c1210fc208043ea82fb8cfa1fba100c7bf04020bf43fc84c706d60e2c1c784b1086e1d4c3848d450e4e05343fa87d10be218ec0ce82fb06020dfc15187cd05862b8a17ecd450cda1fd2100c49b1a8a1fd2090c38b071e12c421b87530d9203f410f812105fa080424c87db026223ca003c4c3000d0bde3f482f70256208a17bc21f06390116043803d008a0eb428b82f6839318b432a404b80960724411838382561fa214dc12b1019012e02584b703920e3c1c583830e96094421b85f9016a0a6c1c9812b0cea20321c9c7bf22a21f4214dc37d02620a6a1c1c49707120e3c3a0840b0b9e19d4336829b054a20bc097890e8097072402587f90fd2125c25881c90f7e0e3c1c581650be201a603482508097012c1b9838310460e4633b8828870b1d2c2f8825087070e0c33b867b025a24221c1c9750cf204b44814373905e25ec096890f068319f44c3432782de01fa025c327009604ac41a404b892e12c41c4838f07160a948f489a90b9e145420587410e9610dc060804b100d0c9e4c089a9104507261c7838d01fa087c25c80bf03921d4c34886c902420bf439a849706431fa418ec131120501561c4838f071a0152187c0b519690c360e487530d9205f41b09065111906761c7838b0339015624f83e100aa1032157c13510190ab63cc84a922a90a6e3ea812f0f7d08061c7838b040106760ce91c084cb25b410f882e849312ec3894245a30a1032121c5cf05ed087e25c81c921321e4210dc5f113e9082e19682d322760fca102c0c1053500a61c4838f0946026c014883c840306743a6843683e703f41c7838d08ee1b2409041cf871e0e2c06384370ea61b2424341c9871e0e2c05f8436837f10442348414836f0d242f180da835f0fcc397837e833b0e341c78710827f41a409f416382c631bc33b8c7482f300f475d41638ce219ac636413f898a0a6406b40b38a2a15ac00c4007800e02ca09ec007055904ee00382428273001c10040f9800e091203cc00700f103ae00382ae819b001c0b140c9800e032204bc0070199024e003821e8113001c07c404b800e082a023c007012d00fe00381f2806b001c0e7401f800e072200cc1bf000f03ac003834f006a0a92003c007003e0df400c40358bc600d2003c03f036e241c0758007027604e40238863047a2044049862b0c4a0a94044403f808e00fc0758007032e04fc124804b05aa22b2075c1b7035d038607080eb1d39011e09e8178800f001c09e804702f306dc09c8203069a06ba003c0070c7e0674422817906da213c429867110950676425867d109d001e003884510a219ec425400790a204f409c803f067e08142b8800704ca06720dbc13d0272446401f40a79d7e06dc7e1401f86fa024a00cc019003e029c09940b18652086a049c4ef09d21384279809301622402168c2d10b1d06e60398689075506661ba822e809704ec09c804b033206e2159d1cf031e1982158c2b305620c92179c05b05e50c16167809485ef0d3c37740e381c60aea156c0c9030d09661a6863f06de07641869089055907fe1b7831904b20c72000c00103fd0436251810c8377129c0dd42f3800243ca061c4ab01850bae19f87c8857304644ee409f86c6027a15bc3311a51044e19b8112828f0d6c0a342558592095214dc3291b29004e00982f2852b0d34354420b86e6082a059c34306da02cc84e426b83160af2133c5f11b51099609e813f0c820db4192422f8c7e345a10ec34b040506be0d7821d121a19dc480421d8cf219f44bc41af89de13a427084f3130a241c33d85c0833304ec09c804b033206bc75c417982f200fa10dc3571a36121a10bc2c5049a35020f6c2c50431024e04989130ce2241a0f3c32d094e043a0e5c09905ed069e16d8320834312d485140d384620e02023c047099a04ec09c862b039902a61188218808f133401f82e905c6034c43188ad11962404198824d008e202c09587d301f60c7c3498cf3111607541ad83050c7a02a448940479202046c09982a5008e2432069c03f01a604cc27784e909c213cc15281a10c2a25e20d0c67b0cfa2612069c4ef09d2138427980a9012602c64bf86730b8102a600c801f014f366404540938cfa19d44c54087895e021a01ac013003e00d2023c677120d00fe023836701260c1c173803f008e024c1b3836d11d6097418382e70726239433688d8812702c4023836b014e0da43ff87fd0126200c1b3880503421fec00f801901a602a4119882681530dac1b388050592) (ReplayFast.packedGroup 6 0x408484f419983b20662146c45f1501096e33d8c8a838712bc30780f88327096c2728192819f11ec8bf406b851a1884142400382be000a00fc0cf003e070c035403188f60fec01843018776183c22442fd87f2173217dc497093231f214fc16f053d0bde15782cb952a19dc54b42af8cda19c454942ad992219c46494295a0560ca414a4217813a085a14ac71705a60e02145c4a7041509f6433804684cf41945be4265895e00aa128c09d01e5093e2c38585003107ee0fd867d0cea329a124ca130ce2285a014c6cb005219fa122c0290bf5087e1ae80bd013625ca100c6770cf631220fdcc4d0ce231220f9cbdd063e284a0f6cb570ce22d4a0ceca870ce22a2a075c0eb1951048687f831e81d719dc65340e7817a08b206cc6710cda3292050c6c10d861a1c3818d388127219c044c4c30111023e2b88287028207ea044c6650c06022203bc08f00d3015c06c403585ce26fa015c10901f100a6014803500d2024c050820101ce264c075863b0056024c24e8835096a09241b98091013223242f4807681d704bc01440e780d2024c3368671130d02860158093093a03ec1c7838d01ce18f425987130e82117c05040e780d200d4015899301ce1d2435e81b081cf00d403489930c7600ac073809b0491039e049802b09920282034c029006a01a435b86bd0e8a03ac6a2896101260e4407340eb8056024c24e80fb071e0e3431e84b308ed01a60148d45006a024c03489610ce2255a034c029006a00ac049849d07120e3458280691192055c17385e30ae225241d5888110ce16141ef873b0e8a039c22784510c6a04b44b840e78056024c050c09b05f501a6049845f0056024c25980fb0c7a01a2014c0350052024c1b5891480d3026c09040358052024c01580e70cee00d4215805304560414305830106220ddc446810911e601b4432886701f20156075824f027100d604980e70cee00a401581ed06da01a41808d45129a067405089ab02ae0b9c2f1859b08f200d428c893710ce0a2c438809100e601520cec02901ce024c33b81ed00d2067418040698052039c049867708b201a20cecd45072d01a60f6819d04ce01a20f6c1f3033a23ec406830d03da23ea0f9c19d0056024c24e8389071a05942f8812f11f6243c0348245095602dc14a857111e6219416583de83db116404940698056024c24e838f071601a20cec093005612c425a8301033a207447d837904fa41940448937113a219c0368870833b014c15740e7833a00a40158093093a03ec1c7838b071a24240298969096207b42f880c101ce10ec4c3874d1a8a1ad4388895705ea20ea0f6c0291b5224220cec2a111c100a604986750cfa00a41a98357131a238439388288053024c33e86750cf600a2050c94d116e024c0158b0501421adc3a282fa8053024c01481ed03e6263410f819d12da0b3422c88e70e4e09920cec02b0126127407d838f0716087c4b68459096209940b287270be2239c128819d01821d4c18187090545087e049802b071e0e2c3ae89691182116410f831f10521acc1c2816483e700a44ab41ed931a08ac18389870d4a255a096c60f0c0a0062014c0930056117c0144093825a240c04982f71301073e1a686a4825b073c4a98093130218f4015812f104612ec1b2812d12ca02fc0f681f2825b00ac09684a7127904b6015812f1046024c4c08365097618f409681f30d6602d405e83f311b622ec14cc613006d092601580fb071e0e3415641ed895235144bd41cf8056128c04989810c7a04b4359812f104612ec1b281b103e625ec05e8d5b11b504b60498981049204b2049c39f0126259414c8823097207b44a98455039d0a6617e897b02ca180c1bc802b0112419449e886712ea2284036887483db0bf44bd89751a8a240c352834d10ea08fc25589ab1176024c4b281ed104602c41cf41ed85fa25ec4ba8d4512061a941a68875047e12ac4d588bb00561c9c49e88db06a607b2049c60b097e199414c8311060e0db41bb89031142024c17e897b0caa11ec2e6893d0ca600ac17e897b0ae206e443a85870271024e18e89530056182c25f866506da240c30c88db05320bf44bd85cf0646024c45d431d8c1612fc332830705fa1a944bd42fd85fa00ac254863b01f60e3c1c6805312ca04bc41184b90e221b04029896505420e0a073c02b095218ec07d838f07160e34073412d825e208a015c34100560c744a9812d08aa2592096c341025a25ec1d189810cde0c821d1c341025a25ec02982fc8707121c46d412d863a04b41a083831046254c3f483a3049202344c0424981fa0e3c1c6863d04910e8e15285cf07120e3c3a084130122021a1c1c34107050bf617e8902873f0a8446d431d86821fa41cf831c8743130400f8128873f0d041cf82fd12f50e7e1a0920f0fd10d061a0802b08c61f621a0c02b0682118c22f891c872f117c22c894c86d719d41b54395820a47a42a08393820a15a403c408d898612bc31f80ff054a47a408485d70bbe02cc075849307fa02340434341868200ac907846312550e4622f845912c2014c4a64373871e0e3441a88ed01fa156c85143418056118c33b8924848b23ec22888f680570914098802a85f70e241c78497081900ae01582fb06820dae338890886830bec33a802a85f700ac122813112060bde339897480971cac0794007895e)) (q (ReplayFast.packedGroup 6 0x2f3435a86cd034a280a071c63d06ce04bc30982e114f604c407e8a03066e038c0d241539a8a31ec09781531ab629ec3618c050d6202f408b8bcd0d9a0124501815101360f445724153825e356c53d85f7180904564e6811713ad00de338866d00aa00dc098812f057a351408a8d5b0966132c3af876120561ad439c874302a617dc4d182b50366293c182c15100910af6097813106c6287c5498c7106d60b1c05e8be7003a307a0c5c117057100de02a80370ce204bc098818a84d70d04181418b9a8a04546ad8d450966132c3af87610ec640ac35a87390e861ac40a985f7134628ac539818b1501054e6a282b9181a2ff41f9809b07362eb4206815302ad038e359870b2056092c071418b81360c1201bc0550ce219b401b812f055d00de63884b308c6132c3af902b06c6196c11685f7016a307c30982e104d600dc15e846503160e221e8c2cf01e50f3622f81b2864f0b3c19343c7878e14d21e4c12f14f50c3e1708ce30c260c3a1e3cd450ba90f060978a7c877f04c450343b9826228821dbc73d07c909ae30982e104d6445a1dac13113910e261c4848887670eac4d243a38262269a005c5010796002a1cec9bd07562bfa1c6c5e305ce18d21b9c5d700310d061dd860f08990bce15c83ab16410b7e4f083ab16490b0622f8c9c857f28ec1d589a6856b28dc1d589a2852328ec0368a9484b719f412d4275859a066a008c00d002106b627583a2834f0ccc1b941618682195a0a3c36f034d03de16281ac819b11644d640bb859e051a054c4b902c1019e118820a80b30d4c148405580aa016433d867d1742016433e867500aa2e8c02c867d00aa02a430c822b060e0d4435286bb148a2e5422f806680b301540548b79147e01645c186771701016624c83b30c322db41ae80bd045a117c5bd86a5060e08aa02ac0a900b201541a0805506aa19f433d8a930c32322c60f8499017a08b42318c7080ab19f433a8055152a323405d85e1039e02dc1528b610ae206e451040bb893212d41aa8c9d02b6117c25782a523d208b426589ab0b9e15c405d87610ec61da45f486f90e721d0c358869505a60ca404e82b5070206fc13a80f7046a08c42034055819a015215dcd092145033611583070d4a18641aa80cd00ce0456231838c819b126424b8c7a80cf12d411684cb017a1d8415c82bf1819015611583070d4a18641aa8a5d15020b34066871900aa019c51b40cd8d6a1be441e89a3054a1b342e78217149d019e19580d280b3019c1a0806705be02a4073822b06a20c44082860b0c3212fc08a80bd045a113c22f81090b3a0aec1fa826d00b20fdc066844320d604e431884250abe0e7215dcc430cee0c8208acbf50cee0b02073ca6b0cee29a2033c0e70762019c07381150ce20edc1a782a523d21a942e78571076a126425a84cb0ec21ce43a18c41056a30aa08ac361096a30ec24c8115241e0a948f48c450b9e15c422f84cb0ec21ce43a182b5185d045625e89f1022a118c6174115896a08b408a80b5017a2f045fb83490bc626ac12982dd0c2611ec24082bb0c661c0454f842905e611321cac5d909950a6e1d58b3481cf019c1b0861904560c1c35286cf05362fb40738c3085370d8414d822b060e1a9430c87b5096a08b426580bd0ec21ad402a83c080cf02a4033819394da19c453440678152298424c84bf0c322954305810504560c1c3528a6308be04cc15291e9072a1b3402285cf0726292429b809d0592064c01880f70c5a019c52f43b7815204ca0a9c571112502a60548135068102a60a98135015219d433e8ba2815304d40a9867d0cea04ac0c283b706aa28846108b61191a0b3405443b78256073c5108c9d191a0bec22f883d01360efc35b846f0e8a10341cd8c7282a7054c09a83b3970a19c45c0401b8932006a0a9c1530256061409a83b109320ee41e383b701f60d6c0ea83ab00da0cdc35986b518ae1d8431e84b30e16132c12683b50eba2ef20a9c34d0256061409a86a507621b3c1dc83c7076a054c1d98115063e026423784b30d6e31143a2840d073630ba0a9c867069a1a940ab85e30c0226ac2c2824f025a0eec1f683a500be054c31982e9079212cc33884cb188230ac568876301361ac418243c998ae31146178ad5073605bc2a78fc087670ecc5e043c797e60f163388bf687870eac1f98b0c87831e7c4ea43bf8932073c0adca2102b6327200dc07300350ee64f6867113e10ede598867116690ed622f83210ce231121d9c67117790ec661b867118750eb638086010bce00620b5c16b0076021a1d1d0cb02750e8625f86190565064e35786b10e861d8c8ee84ca82a715a429b85aa8197428c5bb40318892110c3ca83f50061004600881530325007e8ae80cb07420f6400f439f839a078c8364397979e19dc5e6439188be28320b1c16318e219b4639438f8cda322a1c6c45f18bd0e2e0a886092085063e83191cf031a063c351406780ce1daa1c4d0cb09d617bc8c68632870b082428c820287071a541c04373849a0264695436b88c608b2073c45f01cd01561158311020a182c02a4341868219f433a867b19610d061a0866d0ce231521a0cc570cee316202ac86700aa00aa0d8c9ed188206c462a432188be310218ec5e300ea2a7c852430d8f2a4292181c24f02ad01661fa844300b24362061c46507ea12ac1a685e10186) (ReplayFast.packedGroup 6 0x58419f80eb05ed0c865108677144503ae116835119c6017402ac22d06ca015206cc0d901d50c3e06085f90de10bd62fc818285bf0ecc51c42c7818206ba0e5c2c903950156265822d00aa0d744f042c1a146174c0be42bb8eba28c2081c9a3036a2a02034c379020219040ec81032076022c0348222855f2ccc33b8b3082f705ec2d440e389321d7c071902b133e06844ec41f786b607da155c3450c82178c0ab88670b0a09ea14fc0b501150a6e3208345091a076c0ae80c901150a464e38677138906d607d83f11076043404d81b484eb268c1f98a4e84d70cfc67141dd942a0fcc5ef403f84a60dc4080822f03b60d140ee803e84a30ba41c5420387b609aa0ffc48d05ba15b483b860883ef0b3c14f41b5881a0bd41ea40cd813a03320c9c7430d6a116424c83f1013604342ee83db0819057e11e81b4807f0b742f1815f153e00fc06491a280ab1d8435a83f300aa294a08ccc150cee304a071c76106760b7a01bc2d30231007e00f80372416038c33a867d1919038e01b920b003e038c1d84119859a2e9a071c12f006e0da400f805301c629f40a9805d1a8a356c5e88c7d0682301a071c01f006e0da4259866d0ce201746458a7b179a35146ad8c7b01c6301208ac9fd08be045204ac13502c1007e0fb8095006e0dd424c8185111e04ac05a906502c2007c08c816303fe064c33e8579022e27c462286b900e60edc00d41938326315a00fc375030a076400f834d20ce27ca0ffc675096619c44f6801b188107de097809481a30b24128400981a200220c9cc9d05822884610832b04e9058e31f84c102020fd423284ab0bc2124c155841f20ba145c1eb4011830a04041a6822f0406004400f411982322cd433e8b60823319d43388b30812b00dc9058193012a126408c818b02c212d41a786a502c619d433e82c10995058e24c81628233064c04a80370ebe1da481586950316058425a90a3095e26ac0fb83570cea19f48148be9023202d4169832904b2184c0d5838116c208ec57c41f7896a428c0fb83c5023107de0b091e9054a175c2ef834f0c7e03fc01b836f04b2008c0ff81f6851b0d2c0ec838484d747940434193812a04ca0c5c1930cea19f454a416382c619c41ca416389320c84265411f85ba460208bc29b13e10256098803706d2047c029805d012a045c6a28163134619c44d341638932058c1358a8282c712cc338828d0366293a08bc2af152d02561b4805d00a612d404a81631a8a356c0c586710ca227844e98117141d062e25a89d10722062c5064163944619c450f4095896a0da402e80530932058c1a18d451ab6049c1c382c3012a0aec1ae8bb1079a303a04ac4b506ca19c404a8bd7175a117c04d8290812b12d404c831f0d661adc81586b121463034564809517f9058e1b4805d00a60c3c5f582c702c50c3e25a805d0ce22f9c18f86b32056428c54e830f183d0d0625a80e286771d7c3b0902b0d6a428c1f983ab16150c0e3af876120561ad485183f3175d0b861f983ab162d09ae22f826a85bf1ad40dd42cb8ebe1d8481586b521460bca104c0bd06ba082215ec4b50366132c3d98bac85131d7c3b0902b0d6a428c16f427784ee15c426941bb87e60eac516411f806e0da432380530cda19dc165805d17d2288425a8099063e1acc81590a318420b841758b6123d606ec64e85cf1a49032e1f983ab163101563af876120561ad485183f3176100de02a8053006d020624c84b509961d7c3b0902b0d6a428c1ce4037806e02045c88671171d020601b80550196047c6a28b97076a117c24c812f0102291a08fc6710262047c0978a44823f27146a28b9508be12cc08f801b1611047e6a28b950532356c5b4811716e5032e01b80cb174a19dc5d140cb8cda19c45d04081896a132c0d9875f16d640ac00e80ca806f00dc02a8131078d00de02a80530102047c01b80550782351463e8361077e117c1444291817a0a0a144c4b5045a06cc05e8bd1003a301a040c05500a6047c01b805501020a2409783a28513041c1448299025e0a4214cc9ab08f211ec17386010bc635141a1830300ba183c1888633063a14ec22642899a8a0a2422f812f15050a266a2812f04d72a0c529809b07e606cc35b846f0e8a10341cd8a748103015408f8d45006e0d8419d86cd0102194411680b5017a0a6415e408184d618046a2844f05820e34036860f06060202135c3611a8a08b405a80bd053226ac23c847b0c0209ac144433b823e00dc02a833b06c235141a0822d026219421a0c0bd1ab60af219dcd4506c2356c15dc4b50676117c60782bb17b10cee25a822d036602f45d842bd82622782144c4b5164a006c607420981360a0a08fc03700aa047c0298153991a19dc647411f806e0154029811f025e0b2a08fc05500a600dc0a9811e83f30eac03981f8823f047c6588b6300da04c4511411f86c212d407e867716c207540988a210756047c3598be9205600748518c20823f0ce42bd863b075601cc35986b9023e1c2c372919482a70d84029833f19c6054c61180bd06d6058a0a9c33f19c612d433b8c21214602f436086b50f4a0824173805d06220c4c0988153144108265f483f30771054e19d897301220a24675820881c7117c08b4037806e0d8c25986710cda01546458d4518f6117c0a98b4703aa038c60283c91a8a31ec2fb81170d82)))) (q (q (q (ReplayFast.packedGroup 6 0xaac0ab911f0ad2011c28c80e305e602dc1668353018228344dd86f106561d4c34a8709070201fc11d816d039a26ba071c4590962126451240b7907a0eac5a640338e4e116425881650be219f433d8499143e307c06084cb065a0b340cd8c9b0bd20d4c1be875f0ec21d8c3b486ff0d6a1ac434a807f03ce0eac07a8381034602445af803304f1019e22c84b102ca17c424c872701c6019c4e882b901821d6c38387150995019e393845902ca17c41bc8499065a02dc8328093053e016403382cd035e039a033cbad16e6019c59040b78e4e05942f881cf016e15c4832829f01d60d4c0d78b1503722da2075cb7303722c82073c19b17ad038e50f8be7183e0d4c16340d3803e001c01680d102ca17c433383790cfa19ec6528a130e4e304c02c82cd01a60aac0ab8b53223e15a42c7858d15de0366174848281a7284c24c8bdd053e06ba068c195000d00b633e867506fa07ec0b0845901a212bc1a789ab0d4a2fa464e82d3013a00b4095818a81a312c41be81610cfa19d424c8a2101a22fa43ae815a81a30df424c86750cfa0584068818b08b20c7c35b86b1003602d4060915d06e23082068c3570f22235c3608be90d6a1d7441e8c9c81970b4c1948380818b0b4c194838280d30b3402ac32b06aa034a00dc2d30189001e00d812b000d006e00d8007003e015403480cb0ce2126406c81650be203444da89e90e4e15e4258845913aa132c060875f0ec21d8c3a587390d621bc421c89e708ea0fbc3ae84ab0bc20f7c4e58399059240d421340d189320344258845909961d7c3b086b50e860f0c1d581b50eba2caa06cc49901b207f45128116819701a400d8499003e27b46248b3109621164071406980aa006c003801f00d219c41a68499019627c44f487270d4a0594258845913aa279c2f8851a81970d34065849901b207f40fd84cb0d4a1d7c3b08289188901a602a834d0036001c00f89ed189201a4065c379012501a622c84b10932315c35281931881015600d8499003e032c258845900d2015415780e3944a0eaa034c9ed0cee27ba02ac007003605840b285f1003e032c22c84b10e4e126402a8677099627bc5fa875f0366030437f874b177e1bc40348c43170617a4193825104f10156003801b02c205942f8801f019611643938c5513da2fcc06081cb177a01a45c0805503623104359874b02ed01560b0872717e6032c22c8c550182072c5de81650be212c424c85e909961d7c3b086ff0d6a1e640488033064e09e200dc12f000f006c02a80e3000e0a942e7834f0932007c0738a650962116426586cd0d4a1d8452480eb14c5039e00d805501c6001c8f482a50a2a0d3c07f86410932007c073858d0ada15a40818459017e08b41a88325010e164c03e4103869e1b343528593177230f41a08bee81cf006c02a826501c7015400d8499003e04c406580e708b202fc0718677045a0d848328b8281c7006c02a813101ce007c06580bf08b212641508bf301030d74116405580360154040813281a32cb403682668103126400f81190102038c081899f096211646a281a1099626744cc875f0ec60fc4060874b0d6210e406885f1132e053423c89aa8207126408184b108b2132c3af87610d6a1d0c0dd83ab036a0aea081ca3300da419452040e382062a1a040c1190932038c22c80bf045a0d840d090650101038e00f811906da35140d0805d096a126407181210996117c50441a18686233c06d859308f2177c8839204833b0a846094103934611642588499099606cc3af8761149e1ad43a1875d020504860ce845f18122f4c09081a0833b12d426581b30ebe2ea481581a082330db404940558036015409940cb8402312a02ac0cb003e015422c84b10932046451282b50cee0b7a08cc055017e1164258836d0932132c116876106c21ad408c8677033a0174170419da0ca0a4208cc459093212c426582a10595032e00f805508b212c424c826b019a032c51282750cee294418f89a4819711642588499017e032a066c36d00b9032e11684cb06c20d74065867713be0c0c01a8b7481972dcc15c8035057901561b680cd00aa032c24c81190cee28545aa8073022104666528a13048e2d4a065c6b320560a840654055819a1264135805d019643fc02a40cd950e19dc54440cb896a428c08c405583e619dc0ee401b803e032c00d84af069e0a942e78055033a04c435289ab0199067600f80cb0036015415285cf069e12bc24c86710262062c0cf86a513561b046208bbd01d71d0c69b40cd988a03345e04055826207ea00dc01f019603643ce8055003612640ce84cb0ec21ad408b82bf068602fc075419d893207b40c58d45033907b605f83650459006e3ce81fb03da0d0c35282ad0036092202ac01f0196036402a42c18132246a06cc45908be07ec6a282ac80ab1e7424c80d900aa062c6a2819d134e2a0c265875f0ec20a2635a87430369067624c867113462a040c9c19321e9015624c80bf099608b43af876105de0d941ae902b0d6a06745fb8055006a0b020cec34d0d4a09ac622883b13e103663ce81fb04d6132c3af902b01b206840ce40d9982619c460b40cb82c204c417b801f01b202fc22c879d0676032c24c84cb045a0d9414440cb85ee058400e80bf08b21264265822d0ec20d9435a80cb06410cee17b801f01b202fc22c879d0932) (ReplayFast.packedGroup 6 0x2dc1d5806d0d722dfc372817b02be2b3a004c00100fe003c4f5400180020024642401b8eba3252004c01b00ce08fc0048001006d00ce07d8032806f16045008c0301f60d4c1668069006d019e03580010e4e332a019c099049a00ca01bca01179600dc601809901960934033406b80120652034c3810e321ad441e875d18f1019e019871880b319cc60e40338df21ad4087810b04de09cc23681f103d20ada00dc0011689002603f8ccb000300045ac832b00d628641d580730d661ae435a86ff0dca1c640338059195a18f41ac800918320b342c7805515e22e6c1ba801b17c2178c4d5815705d211e4013808f0252163405a8aa31601006e07d832b01320442004c00116b201ac50c806700b232b41ac863f00122f841a4803280130eac35a87190d6e1ac416982d100aa2bc45cd82e3001231ac64f819108b602d400d405987561ad438c86b90dca1acc37f807306561c9c03481651832016464f85f1059a0304151837f0b1e2f8457885e305d2023a033cb5914320eac35a87190d6640ac546835702fa327c0348cad00ce17dc54e8c19016a184c08f81ab17c20b4457840698c32482c60c8069173501ae000806b02562a32035c34f095e00041ab806b195a01e460c85f70d820a944d586a50df2173c5f08217192901e60008357069e12bc07f8b59065647a4152812313561a9401185cf17c2325403c809d0ada02945cd836f0b42092c092823b0b8a0892052c001095e26ac5f0834f0d4a325404e82a50b9e0d5c24f827f193e0b4c8f485d7004602cc2b8806b195a12ec31e80fd01fe2d6431f811900aa1c643a18859097a124c63583ef08c2080c388406b869e1b3435291e9054a2f8464a80230726173c24f809d04fe327a000c00100d626e425380a5137216040ca8727026a059458f8b510be20d4c16680c1035e2c4c3ae8b4b01a711540cd406b800201ac052c67316b901ae1a786cd02561a941528123162628d45a585cf020a02741ab849f04fe2d42000c06b0002034c3398cd3143a054c60e407b893e0f8c23082a708ea080a037c71708e601ea000c06f06e20404069806b0c7e02941a48253091a178c16e81ff0002196418e84790251029611f8579065619cc50e8be5094e07e417c820a80df034c035823f00de0d2412985e305ba0a1c0a080a5199d01be037823f0ce628741458be481a704ac069806b00de0d3c25780ff047e18fc8f482a513561a9401185d70166038a092c2d32082032a071ccb301961c643a18125013a038a092c6731931038e24f84bd092604940a140d380d601bc257823f0ce626ac5488be50276328a035c2a100fe053409a837902ca199c2f8823f0af20cac31f815b02ae0d243ae85e30ad209ec28c806b03f20be407182cd20ca034a035c5f11422276c50580c106a60b3422a83810e2e1c6c37f86b1054603cc125809100d5056e11f85790656056c25381f905f2038c10590d682b7273c508820513b5054e16680e2829b0df403f81328293034c4ed41438ce631ba09dc29502f904861a784af23de05aa08cc23904622d62047c24b05fe0d240478652822f12ec1b180c70bf235c415487b705fe46aa08ac4a701f61d0c38883db081a104c2278b1c8227050c7ce4111894e01cc08886b70df61a4c162824d04de2ce410c406786b218f43398b5914322e6c0ea82310372019c2b88112819f1124067813b20b5044e0ab8be082070acc33440f593d62cbc03684d481d7090411c8ab481cf076c8ed40e3847e0862069cb1f00da2dc2049c867069a0424049802b0622034c2b783730ca5034e23d8585049e193c13e85cc816f2cbc03989ea810309340a44067894e01cc089821880a3127c1cd857104861052003c01f000e04c4071401f805a001c00f8051016e1164069849d0542038c033837902ca17c4073867d065a301406082cd0102066c5e6875d18f5039e24e845917da03040408bb50eba0aac6188b2902ee2a640d240e384b630e433b8c3681a7279433e8a02816f30cc33e8c7e81530b3411a8b0f064d02061f986b70d62038c00d8bec80cf04cc028c0b7005a0db4003801f025e35141e380eb01ce12c422c8127019a02a404080d300ce038c525835d00a20a0a073c9ff14ee31dc25a845f01ce0146161805081d709ac0d040e794ee30041048c7681a72e9c56289d705aa034205bc02d06da017400f8007016e116429a80d30182039c50286771405039e1cb80e385920342069c01f000e02dc22c84b101a62e9c0d989d681a70a8401640d185820fca05bcc810cee31fa054c1151335020606080bf14b1019e04c809b179100b6003802d191a019c33e8c3a80cf00b4003801f1906019c603815301020f02046c3330592066a040cd4505f6030422c808080cf001c0168d5b02a500b6003802d0cea0ec2016c12f005900ce2f181ff02ad000654d85ed0ada0a1c0009076805b00b4003801f00ce00cc3388d4514f6301463d836505e9019e098802d0686001c03386710d4a09ac53d8a0318f62d1c0cf90ff0349019e003801f006719c463f402d800e19c41c74007806604ac019801f000e00b4033807f869e1a940464067800e007c01680330cf619f4033849901522a4a033cca5150e0d3c36686a517ba32441a0819c8067007c003802d0cfa19ec06883790cce05942f880d30962019c39380330eba)) (q (ReplayFast.packedGroup 6 0xb9c066805d02ba035c303831106a201d404880ab002e06340188033059e28a457a8ae905ea2bb2019c60701ae276c5b88c031832296c6058c1d158e304411b84bb153a18f40c183f11e121b042f8811480633d8c7b08f251d3e085423e402b999e286200dc01b17e100a600880010bc60942013c011003a004a012c02501d62e6c11a8af08027004c099402596fe313c11b8ace80271b34008c00f004a0004009802703b204cc080801506ea06641118543002201dc094847901f1009e12c8000804b004c000808703b2087401d828d02d2000414684af008203e40bf8097044d006e02c8c188027004c0128bf1186a006c5bf802718a62eec164824d189e165c67a8c470c7a27ac2538099066603ec1ad800119fe043c35986b70e161bec0eb81a70a1223fc0f28c290052030c61f402986660b24074803300c6019403080b9005242aa013c0930001006e5f88bbb059200041a6812b095e021c533809104ca314c04084bb188e05140e184bd089e03e41dd8030802700940098bab059a2d9c287800117c208e400d89cf065a0e0438c86b51076073c5ea401b800219cc1328be480270004049801306520094287834d004e006c31e8673039e219c6428b9b1832325450c80ad19ce129c126883b01f60c8c10586b30b9e1c2c32982110426083c7918f1f09d6017a013d169002700040438025054a01f4257812b01fe00ac1bd822f03a60004257802b004e03f4194850f002618f433984bb03de3062009c001095e00ac0098027808a006a009c001095e00ac0098cac804b009c01b8051189e2dfc5dd8c3514ce000409589eb0132129c43d86b70e8a1ac4359874b0f5e0dc42cb836322ba061405a8c47096e039c32f80c90bea073c0128c3f01de0fc4068840d01e210dc16a839b2169014601b8027000201143398be1151a0ca416981cf192a0dc450c915d030a02d40698c9e808b04ac3398a8c806f009c08d8037026630d41b2865b000212bc0438091039e47a415280f9187e16142e78611093e09fc6238c2908c20e6c0df874120562a7405a81bd06021ec43168428806f009c08d81330002021c04884af06ca12ec3398c8517c20b4c0e782a501f2011464a85cf093e09fc64f8037016a0a0c2308c6a806f0eec1808c6b0c5a18a40424027804e00dc629872714cd00de000834d00361a94393861901b629fc5468a79149a290c54285cf093e08e41aa8d37018a1d2200dcc8917ca2e7c6568a9106aa08e4095801a804f009c1508c52804f0d5c1508c8917ca2e7c65682390026006e1458a1c80270d5c5f2832905a62e7c11c83810e321d0c39c8c89010e483c0488c99028601ec2308050801312dc1874001804e00240098cad16b20004627801b0012009c0008037189d006e60c8131025e286454685f70d821ad40d2801a802700245ac8001189e04c450c833700262bc46a28053192a327c097806708aa2a340db80bf18320b3c0cd4067801200046278053193e351464a801316b204c450c8337025e1bf422a8a8d017e066a013c0090002003c627401380120004627836d024d00260008009002604bc5974013801204bc0094023973e30740b78af4802700040338c5300262fc40048023004e04ac4f58c350af20eac03986b30d721d2c39e8187016a01a46238163187e0f8c6144069896e17e43788840802700240118001004e04ac4f58c350c7e0d2424681df03c2074c12983370af207e411e8189027a2b3c16d801280cf41940114027801204bc00480010046009c61a403388c20232013cbbb0662009c5f882c9049a4194629863d06be04ac4f580fb07562cec35940278af22eec09589eb016e0eac35c86e50e7a057c567817518520c2c1f186a5187d008e000800916fe30d4036812b13d500260008009004e2cbc51a8b5d068600cc6a282e70d9a2d2c4dc8037163e17dc36086c70d6a1ee408687c900022cbc01b8b1f017a055c0118b450d9a26e46a28b4b0136178c1738b5d09760d9431e8343160e433c2cb80bb154a049c32f8049062217c48c5831d022a3ddc2008f86806f0b9c1b3825300d100ce0008036804f009c033836900ba00ca033c067148600cc36689a100da29e2033c027006600d4019800900d634d40138d4505ce1b340ab8023219e023c25d80790bee1b0436286c70d6a1bb43dc8067138608cc0ea85970cbe088414b8fce811f2e7c50e806d191101e60a48c0280d7009c1b3803304a60b64034c343024e059a033c1a5075631e2019c00f004f0354000800918a6299c1b28bbb0662009c5f882c90bee1b0435a806713d60264019825503d6042a033c5f70d821be412682c9069e0a9435285cf1a79009e000800918a6299c033813300022eec629812123d20a9428a806906de009c2c6406980020a942eb91e90a2a483c61f8613069e12bc5bf823303aa165c034902b013e2a7417181c9016a2b3c067811280d347a42b880010e6e1d0461a807b1851019e533813317760d3c3528c47033e1b0437180bf066218f425d836501fa30fc077809d03060a0c2f882d5159e0a045bf823303aa34c412f906123d1002603380cd0011019e0048001186a000436680f4801300040048037801e2cba004c0010012019c01b800f14ce30d45f884a700da0d7405e81af0d4e2dfa01bc001006e019e0078bba806f003c0838c350af2) (ReplayFast.packedGroup 6 0x14c03084bb00e225cc10f824b0083024406e8072807f023c03580bd011500ce05080330002044c053803f018a0584047806b01820b34020824b062201dc02680890bce015405980d713ea3dcc2f8864900223dba02ac093011e01ac06280c1059a0d4c0b285f105464194381807b0e360152026c08f00d6029c166803f018a00040b0804104960c4403b831906120e140264077811e01ac3338663043602ca026c31100020584047804d00ee45240a5407780f6029c047806b00fa00943968616809b0c6c0a7828d023204ca020c0410097000406c40418002029c01f80c502c2190403d80410e2e40ac3c880b302020de433381650b3614fc001812b00ee01d2020c07b011e01ac01f80c50182044c053832f059a0d4c1c08055004a024c1de834502a2173c2f4828500e6024422a84a10096103a01fc113014e0cbc047806b059a0d4c00b803f0702482c012822b00f60c4c02a9043012500fe00b84bf0226029c197808f00d60b3431d87170e321c6c35a86b1008202cc05e906500f605c412586010c1600fc039883d00ea0d1c02680f30122229409c8660809b1184026403f8c1617a469140338142000401f80c502c200cc02080b2806745a4053812b01660ba403e8033013a1c5a019c1130066482c03d409d80fa023c03580a706a6044c166860b016602f4197863b0dd2482c0c7807b004a05bc0b88f5f05fe08842ca813e807f028408980a7065e023c03582cd0002058404e82e900fa04ac0598009004a08ec01f8092813b023c03580c10142044c053832f000205841a982e900fa04cc0b285f101520266832807a80ef024c03b80f50371023e000801d023d022e09780b2810f16dc7c0401d803a003a027c099012619ac02740658076019406180e504820b5c045806900120cac04c8103010d022e01880e4810f03940738087006201a2043c03b06aa019406180e504820b5c004817d017e0bc4361870303ee047c0694065810e019403340878076039406c867300b209040cb84bd023e0acc0758eb68083000409780948073128404e810e8063048c09780b500f200c404b812b010e01b405640318116048c05a812f00621c9c00080390a32452433340398cce00e42cf8001008100e62cf8001011e00943338037102100c601c812f015a15d405a8079040e00c401c812f014a0cd41038141015a129439380d5059209340958afd010d00c6017829b011e009406a859f0061048e33c803881b341940b04039807202d6832808b825e005a01cc12f000200ec0738355022a048c02c83790256022c07080b5065a047c04a81650112034c06185f100720814054809f01b20432091c12f000219cc01d4121868a095c2ed828682230444026411f85420582077c0ef00f20d8405b411d856247da089c00101c902be1fa83fb015d03a60898097047203a208dc00100760454120817b01190466045837903b2410c4e04115807608e40734113846608fc03c41118002019c33c812f015501be0008098803f02f400f806f01ed043e164824d0ba21ea201fc37703b20d2c01f8228821b000413c410b818a19e4061410780f205bc06a4103a3ae058207dc3090f05005e0008160800f001c00b4025800e0092011c00700450006003800081f3001c303400f800e003a07ac00714dd03c600385a481df001c29640eb800e160a074c007160d039e0038b9c81cb001c65540e3800e321a070c0071435036e0038bfa81ab001c5f840d3800e306a068c0071839033e0038c3e8197001c63240c9800e311a062c007193d030e0038ca08173001c53840b7800e299a059c007151902b60038c348157001c61440a7800e313a052c007177502860038be0813f001c5f1409b800e2f9204cc00716b5025e0038b2e8127001c5ac408f800e2b3a046c00715e5021e00389ea810b001c50e4081800e27da03fc00715e901f60038af080f7001c5cd4079800e2dfa03bc007190901d60038a1880e7001c64a406b800e3062034c007151d019e0038c6c80c7001c5484061800e32b202fc007191101660038cae80a3001c5cf404f800e2d72026c00718d501260038c6e808b001c5e14041840e452428681cc807f076468890468077001c62840378a1a4522019c32f046a0b5c59b403182de3eea016c30722e900ae0038bf116fe2b3c5588025020500a67f18fdb079e3b3200fc2c50652295a003c01f005a01fc00340218c1a051a00dc0570399005607e80bd0142047410a821123e1004e7b891cf1ec10046580904c80130d5c010400180020d340088013020200240ec801506ea142c0d44009802604bc000801302560044014803f004a16943ae89ab092a024c00d800900662fe40158f3d006e473c6298c4f0b2e3d22015c8470056026c64c86731929002600080130256004401f80290b4a1d74049801b135612542f5802501222a840c6803100663edc0278009006f334c01b4009986a314c62780090b2e2dfa004c75d187e314c0ab8585135611e423d85eb0012311c0968c2900ca0e6c01d8179214900ee223844d0c5e06b40538f8e801300243a88d70806f00ac196804d070100ce018802302de09845bf4031959e2bc43398af4804f09c40708f2b01ca3a5a00bca3d1851004e00880010c7e004c00b81d9137e0da413b40178002004c098802700221d7418280490532))) (q (q (ReplayFast.packedGroup 6 0x18641d0802500ca19e40838fbd0c9200dc7dd40098002003c0b082a1001a003c002810d000600040b0803105ba05cc07c80650cf200248eb8025239e041c7af4009801e001408680010006019433c82dd001600c46d580970aee08f4004400b8062000400780050016008408680650cf200540088018802b003c086800102c2482c1d08107001e04347dc80118a9e00d2006c00f000a0bb4001400b800a00040078161004a0434120823d23ae025a002c00305860004007816100620ba417180050036002c2de800d002e004490580ef022a18ec33c80b7014a01e412683350029004600080110a2a452200bc00d0016000c000800f05c6006c00282e902c200c400b80d701f23e0c6c890650036000c161800f0062000407781150cf2192c05b80a500f2093400a40178b7a000400781612416182c08a86310cf2119405280cf066a00e2008c0d701f23dfa006c00b0006000400781610abe071c01b80890002003c0b08377030203a2005c003000a00740058ec90c5600343c7400b8006000400782e3003600c400e8679016e02f400281610016003400c8f672416343c008400d800200da005c01d000a0004007800302c200c40068017038a18ac3178035005219240058fba803b000c000800f05c6006c1748161006200ec034809f0162007c061920b01cd005e00680030002003c171801b000a0ba40b080311be63f9400c920b0c163f9c00b8fb9053a007401d8069013e03dc073401d801e19e42ba80ac8037003c00080d50cf2034a00bc2e320c61dc401a400d800a0004007800305d20b8c0b080310036005c00c8fb92416182c25f81c10a86418c8368011089a00347b380af01be3d1a00dc0050002003c00182e905c60584018816d002e07341348019005a08aa00cc0d701f23d9a00bc2e30c5e157c1d4803d0f2a009a005c13705c6196c7f280090c5618942af8537038e10ac1158fe9074e3e6c18885090b8614cc17e82450ac60062002c0030a9616fc2dc801d000a002c1f48fe080170b8c00084dd229207940aa851700160fa4762400b832e0e7c0e6804300b63e547ea8771080d0016000800b000a079426e85bf0b723b2a005c3cb0069002606b80f91ed1001600280010b7216fc7658ea70ad227ec0aa9148800b0ebc2dc85bf0a960004007800305c6065c0b080310282002c004801704da00d476583a50009005e00182e3003a152c008c01b073d002606b80f91d39000e000800f02c241940078031001219e405b802101aa000c04b8577000205840748011020a032406384c300461982008c00f001219e4001809700f207540748031016e008406a835d0aee005c07e863b00020584008860b0192031c011c4dd051e3da2008c595000200441d38fcd052e0a4c38640038002003c0b080090cf2000c83280788007003c01880090cf202dc0008161041a008c00180a500560a8406a80bd059200bc0198207005a0554044403383a24522017c10501ae3d8c2db8f7080570834001800102c20a8410684c30055000e00081610542035405e800301e204340128f63020e00cc7db400381fe19040a89043071600bc09080fb062615b42f38003008e078c3314023801e00c409940218002003c08f401d801e012a004c00900620004034800f02c200ec032810d003a042c05f803f23ae008403780d301ae08fc011403f801e000408a803100d200ec00e810b017e047c06980d700470b347b1401d801e0004032810d02c20024115831320860024000800f0c020584305822b020a019408680110ade042409c815907590026018800100d2003c0b0803b013e0024905861901ce045400f80d28013003c0188001013e058401d82d3065201a408580bf001216fc2db85bd0236035c7b68f71006e3dba007c01d019a003a00ec00f0046007402e8313007e410c03f403f80ba0c4c0118001003a19ac821808c80470004027800f00ba0da409880230cd6039c070806d01c5008e028808500da017a00ec01d00460b9c0074023832e04c401f8041067e0bac1c3802300a101060008131007e0104027403f80620004335803f01a601a407080e704c60da402e809e808308f409881970062000402c80d100c602142bb80bd059e12a47b18fcd01da1e54900809b01462bec2f4830c807f00c4000866b01a602ec0344023846e003c19e820d00620c4c18a831706ce0db4173803f0cd6034401180630f12047405e82cf1ec500fe007836d05ce0d9c11b820d0062000406980eb00b201a42cb81170186063c3c44035806a02ac0008067002600fc3358048807f044405c801d01b60d7401f80810002019c254836d0456032c46b805d008900fe01a8131015500d600080670cf2004a019c057136641bc44391f6802f0cbc19c80968027005c009825d001d005e00b8099014e00d40598033002d00d60098329011e01ac1a982c9049a007c00a863b022500ce047806b014e0d4c0098001022602540b280c5025617c40608075095206ba009c0a1011e01ac019803500fa0b3c0094035811e01ac09780b306ba04c403a803f067a044c172838706220db403084bb12e6087c0204013806a01f409780b3007e023c035807b02de013406280d703ea1b0c38183270d0617c403080830b2a0b9c009404d811e01ac03d816f025e02cc1ae813100ea00fc19e811305ce) (ReplayFast.packedGroup 2 0x142c981050062035c07c8009001b00342df8086801b3dac2d98f668017003c000811500ca007408640098002003c0b08005000600c43128663062600240e3821d02650026000800f02c200142c98105006203e406b810d004a45e40328f5f0cf2041a002c0030002003c0b08005021a002c31580092416)) (q (ReplayFast.packedGroup 1 0x32003c0090002003c0b080050b260414001803101d2035c07c800b001a19e431780071ec900260048001001e0584002837707cd0026000800f02c2) (ReplayFast.packedGroup 0 0x1300060004007800502c2001c44386250b26041401880d701f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28941 : (runProg 6 (evenMask 217) (s28941,get4 s28941 0) p28941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6271 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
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
  have Z6471 := (m.poolC false [23, 51] [60] 0 0 (by decide))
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
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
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
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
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
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h64 h72 h76 h80 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u88 := (R u104 (R u80 (R u72 Z399 72) 80) 104)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u104 (R u103 (R u72 Z2060 72) 103) 104)
  have u100 := (R u104 (R u103 (R u72 Z2063 72) 103) 104)
  have u112 := (R u104 (R u103 (R u72 Z2065 72) 103) 104)
  have u120 := (R u104 (R u103 (R u72 Z2066 72) 103) 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28941 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4200,Z7715,(R u1 Z3 1)⟩,⟨Z1139,(R (R Z5160 u102 102) u112 112),Z1139,Z1139⟩,⟨Z2144,(R Z5674 u102 102),Z2144,Z2144⟩,⟨Z3025,(R Z6484 u88 88),Z3025,Z3025⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4367,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1352,(R Z5294 u120 120),Z1352,Z1352⟩,⟨(R u109 Z2317 109),(R Z5805 u102 102),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3318,Z6682,Z3318,Z3318⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4534 u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1478 29),(R Z5422 u102 102),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u49 Z2526 49),(R Z6050 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3574,(R Z6876 u68 68),Z3574,Z3574⟩⟩,⟨⟨Z970,(R Z4707 u112 112),Z970,Z970⟩,⟨(R Z1627 u16 16),(R Z5538 u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2758,Z6252,Z2758,Z2758⟩,⟨Z3811,Z7384,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4234 u112 112),Z7835,(R u65 Z32 65)⟩,⟨Z1170,(R Z5189 u120 120),Z1170,Z1170⟩,⟨Z2184,(R Z5704 u120 120),Z2184,Z2184⟩,⟨(R u124 Z3082 124),Z6526,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z478,(R Z4403 u112 112),Z478,Z478⟩,⟨Z1382,(R Z5318 u102 102),Z1382,Z1382⟩,⟨(R u45 Z2335 45),(R Z5855 u112 112),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3372,(R Z6772 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R Z747 u16 16),(R Z4568 u100 100),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1497 93),(R Z5450 u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2575,(R Z6096 u70 70),Z2575,Z2575⟩,⟨Z3632,(R Z7042 u71 71),Z3632,Z3632⟩⟩,⟨⟨Z994,(R Z5068 u112 112),Z994,Z994⟩,⟨Z1736,(R Z5582 u120 120),Z1736,Z1736⟩,⟨(R u103 Z2829 103),Z6288,(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3866,Z7513,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z4265,(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨Z1219,Z5229,Z1219,Z1219⟩,⟨Z2235,(R Z5734 u120 120),Z2235,Z2235⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6576,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4455 u120 120),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1412,Z5352,Z1412,Z1412⟩,⟨(R u109 Z2421 109),(R Z5966 u68 68),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3462,(R (R Z6818 u68 68) u88 88),Z3462,Z3462⟩⟩,⟨⟨Z883,(R (R Z4605 u102 102) u120 120),Z883,Z883⟩,⟨(R u93 Z1529 93),(R Z5471 u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2613 113),(R Z6154 u71 71),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3707,Z7217,Z3707,Z3707⟩⟩,⟨⟨Z1017,Z5109,Z1017,Z1017⟩,⟨Z1820,Z5607,Z1820,Z1820⟩,⟨Z2893,Z6408,Z2893,Z2893⟩,⟨Z4124,Z7591,Z4124,Z4124⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4322,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1310,(R Z5259 u102 102),Z1310,Z1310⟩,⟨(R u12 Z2257 12),(R Z5772 u100 100),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z3258 u128 128),Z6640,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4499 u120 120),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u124 Z1446 124),(R Z5381 u100 100),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u113 Z2510 113),(R Z6008 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3506,(R Z6842 u68 68),Z3506,Z3506⟩⟩,⟨⟨Z929,Z4671,Z929,Z929⟩,⟨(R u29 Z1567 29),(R Z5505 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2677 u100 100) u120 120),Z6200,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,⟨Z3759,Z7321,Z3759,Z3759⟩⟩,⟨⟨(R u93 Z1083 93),Z5137,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1946 u40 40),(R (R Z5643 u112 112) u120 120),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u124 Z2984 124),(R Z6450 u88 88),(R u124 Z2984 124),(R u124 Z2984 124)⟩,⟨Z4163,(R Z7655 u88 88),Z4163,Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4208,Z7748,(R u1 Z13 1)⟩,⟨(R (R Z1145 u70 70) u88 88),Z5172,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2156,Z5687,Z2156,Z2156⟩,⟨(R u124 Z3030 124),Z6496,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4376,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,Z5301,Z1356,Z1356⟩,⟨(R u109 Z2322 109),(R (R Z5810 u102 102) u112 112),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3325,Z6694,Z3325,Z3325⟩⟩,⟨⟨Z689,(R Z4539 u120 120),Z689,Z689⟩,⟨(R u93 Z1485 93),(R Z5427 u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2531 49),(R Z6062 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3579,(R (R Z6920 u70 70) u88 88),Z3579,Z3579⟩⟩,⟨⟨Z980,(R Z4716 u120 120),Z980,Z980⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5547 u100 100) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2781 u102 102) u120 120),Z6260,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,⟨Z3823,(R Z7489 u88 88),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4239 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1198 u71 71) u88 88),(R Z5203 u112 112),(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨Z2188,(R (R Z5712 u100 100) u112 112),Z2188,Z2188⟩,⟨(R u124 Z3092 124),Z6544,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z506 u76 76),Z4418,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1386,Z5325,Z1386,Z1386⟩,⟨(R u45 Z2339 45),Z5862,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3384,(R Z6795 u68 68),Z3384,Z3384⟩⟩,⟨⟨(R Z776 u71 71),(R Z4582 u100 100),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u29 Z1501 29),(R Z5455 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2579 49),(R Z6118 u71 71),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3641,Z7175,Z3641,Z3641⟩⟩,⟨⟨Z998,Z5073,Z998,Z998⟩,⟨(R (R Z1761 u100 100) u102 102),Z5592,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u103 Z2833 103),Z6362,(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3876,Z7524,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4276 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1227 u8 8),Z5236,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2239,(R Z5739 u120 120),Z2239,Z2239⟩,⟨(R u64 Z3169 64),Z6584,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z550,Z4467,Z550,Z550⟩,⟨(R u12 Z1416 12),(R Z5359 u120 120),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u64 Z2441 64),(R Z5980 u68 68),(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3467,(R (R Z6823 u68 68) u88 88),Z3467,Z3467⟩⟩,⟨⟨Z904,(R Z4619 u102 102),Z904,Z904⟩,⟨(R u93 Z1533 93),(R Z5479 u102 102),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2617 113),Z6170,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3715,(R Z7234 u88 88),Z3715,Z3715⟩⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z5114,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z1827,(R Z5618 u102 102),Z1827,Z1827⟩,⟨(R u113 Z2933 113),Z6416,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z4136,(R Z7634 u88 88),Z4136,Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4333 u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1323,(R Z5264 u120 120),Z1323,Z1323⟩,⟨(R u45 Z2298 45),(R Z5777 u100 100),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3263,Z6654,Z3263,Z3263⟩⟩,⟨⟨(R u12 Z579 12),Z4508,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u124 Z1454 124),(R Z5398 u112 112),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u113 Z2514 113),(R Z6016 u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3536,(R Z6849 u68 68),Z3536,Z3536⟩⟩,⟨⟨Z933,(R Z4679 u120 120),Z933,Z933⟩,⟨(R u93 Z1581 93),(R Z5517 u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2708 113),Z6212,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3764,(R Z7338 u88 88),Z3764,Z3764⟩⟩,⟨⟨Z1101,Z5142,Z1101,Z1101⟩,⟨(R u104 (R u103 Z2009 103) 104),(R Z5649 u120 120),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u124 Z2988 124),(R Z6458 u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩,⟨(R Z4171 u112 112),(R Z7679 u88 88),(R Z4171 u112 112),(R Z4171 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4213 u100 100),Z7761,(R u65 Z21 65)⟩,⟨Z1151,(R Z5178 u112 112),Z1151,Z1151⟩,⟨Z2160,(R Z5693 u112 112),Z2160,Z2160⟩,⟨(R u124 Z3034 124),Z6508,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z459,(R Z4382 u100 100),Z459,Z459⟩,⟨Z1360,(R Z5306 u112 112),Z1360,Z1360⟩,⟨(R u109 Z2326 109),(R Z5839 u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3333,(R (R Z6721 u68 68) u70 70),Z3333,Z3333⟩⟩,⟨⟨(R Z695 u16 16),Z4548,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1489 93),Z5436,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2551 113),(R Z6078 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3594,(R Z6954 u70 70),Z3594,Z3594⟩⟩,⟨⟨Z985,Z4730,Z985,Z985⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5558 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2785 u102 102),Z6271,(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3848,(R Z7501 u88 88),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4248,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1203,Z5215,Z1203,Z1203⟩,⟨Z2199,(R Z5718 u102 102),Z2199,Z2199⟩,⟨(R (R u124 Z3099 124) u128 128),Z6552,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z510,(R Z4434 u102 102),Z510,Z510⟩,⟨Z1400,Z5333,Z1400,Z1400⟩,⟨(R u45 Z2383 45),(R Z5871 u120 120),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3434,(R Z6801 u68 68),Z3434,Z3434⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4593 u102 102),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 Z1505 29),(R Z5460 u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2589 49),(R Z6130 u71 71),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3649,Z7179,Z3649,Z3649⟩⟩,⟨⟨Z1002,Z5086,Z1002,Z1002⟩,⟨(R Z1786 u39 39),Z5597,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2844,Z6378,Z2844,Z2844⟩,⟨Z3881,Z7547,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4306,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1261 29),Z5245,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2243,(R Z5745 u112 112),Z2243,Z2243⟩,⟨(R Z3205 u128 128),Z6592,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z557,(R Z4478 u102 102),Z557,Z557⟩,⟨Z1424,(R Z5369 u120 120),Z1424,Z1424⟩,⟨(R u49 Z2492 49),(R Z5988 u68 68),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3493,(R Z6830 u68 68),Z3493,Z3493⟩⟩,⟨⟨Z920,(R Z4654 u112 112),Z920,Z920⟩,⟨Z1553,(R Z5494 u112 112),Z1553,Z1553⟩,⟨(R Z2649 u60 60),Z6184,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3722,Z7250,Z3722,Z3722⟩⟩,⟨⟨(R (R Z1041 u68 68) u88 88),(R Z5123 u120 120),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z1834,(R Z5624 u102 102),Z1834,Z1834⟩,⟨Z2965,Z6428,Z2965,Z2965⟩,⟨Z4143,(R Z7640 u88 88),Z4143,Z4143⟩⟩⟩,⟨⟨⟨Z264,Z4347,Z264,Z264⟩,⟨Z1329,(R (R Z5272 u100 100) u112 112),Z1329,Z1329⟩,⟨(R u45 Z2303 45),(R (R Z5784 u100 100) u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 Z3272 64),Z6662,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4516 u100 100),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1469 29),(R (R Z5408 u112 112) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2518 113),(R Z6024 u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3545,(R Z6863 u68 68),Z3545,Z3545⟩⟩,⟨⟨Z943,Z4691,Z943,Z943⟩,⟨(R u93 Z1591 93),(R Z5527 u112 112),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2734,Z6222,Z2734,Z2734⟩,⟨Z3773,Z7349,Z3773,Z3773⟩⟩,⟨⟨Z1114,Z5147,Z1114,Z1114⟩,⟨(R u45 Z2084 45),(R Z5658 u112 112),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2999,(R Z6470 u88 88),Z2999,Z2999⟩,⟨(R Z4176 u120 120),Z7691,(R Z4176 u120 120),(R Z4176 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4228,Z7779,(R u65 Z26 65)⟩,⟨Z1158,(R (R Z5183 u112 112) u120 120),Z1158,Z1158⟩,⟨Z2177,(R (R Z5698 u112 112) u120 120),Z2177,Z2177⟩,⟨Z3044,Z6518,Z3044,Z3044⟩⟩,⟨⟨(R u12 Z471 12),(R Z4388 u102 102),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1370,Z5313,Z1370,Z1370⟩,⟨(R u45 Z2331 45),(R Z5846 u112 112),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3352,(R Z6754 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R Z722 u70 70),(R (R Z4553 u100 100) u102 102),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u93 Z1493 93),Z5442,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2555 113),(R Z6088 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3615,(R Z6996 u70 70),Z3615,Z3615⟩⟩,⟨⟨Z990,Z5061,Z990,Z990⟩,⟨Z1712,(R Z5572 u112 112),Z1712,Z1712⟩,⟨Z2805,Z6278,Z2805,Z2805⟩,⟨Z3855,(R Z7506 u88 88),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4254,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1210,Z5220,Z1210,Z1210⟩,⟨Z2212,(R Z5723 u102 102),Z2212,Z2212⟩,⟨(R (R u124 Z3104 124) u128 128),Z6560,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u12 Z515 12),(R Z4450 u112 112),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1408,Z5338,Z1408,Z1408⟩,⟨(R u45 Z2395 45),(R (R Z5958 u68 68) u71 71),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3455,(R Z6807 u68 68),Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4600 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1509 29),(R Z5466 u100 100),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2603 113),(R Z6146 u71 71),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3672,Z7204,Z3672,Z3672⟩⟩,⟨⟨Z1006,(R Z5097 u112 112),Z1006,Z1006⟩,⟨(R Z1791 u39 39),Z5602,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u64 Z2851 64),Z6394,(R u64 Z2851 64),(R u64 Z2851 64)⟩,⟨Z3885,(R Z7572 u88 88),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4315,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1293 93),(R Z5249 u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u12 Z2249 12),Z5752,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3209,Z6632,Z3209,Z3209⟩⟩,⟨⟨(R Z562 u76 76),(R Z4494 u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1440,(R Z5375 u100 100),Z1440,Z1440⟩,⟨(R u49 Z2505 49),(R Z5996 u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3500,(R Z6835 u68 68),Z3500,Z3500⟩⟩,⟨⟨Z924,(R Z4660 u120 120),Z924,Z924⟩,⟨(R u29 Z1557 29),(R (R Z5499 u112 112) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2653 u60 60),Z6192,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3737,Z7285,Z3737,Z3737⟩⟩,⟨⟨(R u93 Z1070 93),Z5132,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5637,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 Z2975 124),Z6436,(R u124 Z2975 124),(R u124 Z2975 124)⟩,⟨(R Z4151 u100 100),(R Z7646 u88 88),(R Z4151 u100 100),(R Z4151 u100 100)⟩⟩⟩,⟨⟨⟨Z314,(R Z4354 u120 120),Z314,Z314⟩,⟨Z1343,(R (R Z5280 u102 102) u112 112),Z1343,Z1343⟩,⟨(R u109 Z2313 109),(R (R Z5797 u102 102) u112 112),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3279 64),Z6674,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z618,Z4528,Z618,Z618⟩,⟨(R u29 Z1474 29),(R Z5414 u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2522,(R Z6036 u70 70),Z2522,Z2522⟩,⟨Z3564,(R Z6867 u68 68),Z3564,Z3564⟩⟩,⟨⟨Z962,(R Z4702 u112 112),Z962,Z962⟩,⟨(R u93 Z1595 93),(R Z5533 u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2750,Z6244,Z2750,Z2750⟩,⟨Z3795,Z7363,Z3795,Z3795⟩⟩,⟨⟨Z1119,(R (R Z5153 u100 100) u120 120),Z1119,Z1119⟩,⟨(R u109 Z2121 109),(R Z5666 u100 100),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3018,(R Z6476 u88 88),Z3018,Z3018⟩,⟨Z4187,Z7698,Z4187,Z4187⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4202,Z7725,(R u1 Z4 1)⟩,⟨(R (R Z1142 u70 70) u88 88),(R (R Z5161 u102 102) u120 120),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2150,(R (R Z5675 u102 102) u112 112),Z2150,Z2150⟩,⟨(R u124 Z3026 124),(R Z6486 u88 88),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z406,Z4370,Z406,Z406⟩,⟨Z1353,Z5297,Z1353,Z1353⟩,⟨(R u109 Z2318 109),(R Z5806 u102 102),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3319,Z6684,Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4535 u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1479 29),Z5424,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u49 Z2528 49),(R Z6052 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3575,(R Z6878 u68 68),Z3575,Z3575⟩⟩,⟨⟨Z971,(R Z4708 u112 112),Z971,Z971⟩,⟨(R u80 Z1638 80),Z5540,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2760,Z6254,Z2760,Z2760⟩,⟨Z3813,Z7385,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4235 u112 112),Z7844,(R u65 Z34 65)⟩,⟨(R (R Z1195 u71 71) u88 88),Z5192,(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨Z2185,Z5707,Z2185,Z2185⟩,⟨(R u124 Z3086 124),Z6534,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z491,(R Z4404 u112 112),Z491,Z491⟩,⟨Z1383,Z5321,Z1383,Z1383⟩,⟨(R u45 Z2336 45),(R Z5856 u112 112),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3373,(R Z6774 u68 68),Z3373,Z3373⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4572 u100 100) u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1498 93),Z5452,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2576 49),(R Z6102 u71 71),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3633,(R Z7049 u71 71),Z3633,Z3633⟩⟩,⟨⟨Z995,(R Z5069 u120 120),Z995,Z995⟩,⟨Z1737,(R Z5583 u120 120),Z1737,Z1737⟩,⟨(R u103 Z2830 103),Z6350,(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3868,Z7515,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z88,Z4266,Z88,Z88⟩,⟨(R Z1222 u8 8),(R Z5230 u112 112),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2236,Z5736,Z2236,Z2236⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6578,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z524,(R Z4456 u120 120),Z524,Z524⟩,⟨Z1413,(R Z5353 u100 100),Z1413,Z1413⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5968 u68 68),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3463,(R (R Z6819 u68 68) u88 88),Z3463,Z3463⟩⟩,⟨⟨Z894,(R (R Z4608 u102 102) u120 120),Z894,Z894⟩,⟨(R u93 Z1530 93),(R Z5474 u102 102),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2614 113),(R Z6156 u71 71),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3708,(R Z7227 u88 88),Z3708,Z3708⟩⟩,⟨⟨Z1019,(R Z5110 u112 112),Z1019,Z1019⟩,⟨Z1821,(R (R Z5612 u100 100) u112 112),Z1821,Z1821⟩,⟨(R u49 Z2895 49),Z6410,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z4126,Z7619,Z4126,Z4126⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4326,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1316,Z5261,Z1316,Z1316⟩,⟨(R u12 Z2260 12),(R Z5773 u100 100),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3259 u128 128),Z6642,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4500 u120 120),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u124 Z1448 124),(R (R Z5385 u102 102) u112 112),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u113 Z2511 113),(R Z6010 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3528,(R Z6843 u68 68),Z3528,Z3528⟩⟩,⟨⟨Z930,Z4672,Z930,Z930⟩,⟨(R u29 Z1568 29),Z5508,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2681,Z6206,Z2681,Z2681⟩,⟨Z3760,(R Z7332 u88 88),Z3760,Z3760⟩⟩,⟨⟨Z1091,(R Z5138 u100 100),Z1091,Z1091⟩,⟨(R Z1947 u40 40),(R Z5645 u112 112),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u124 Z2985 124),(R Z6452 u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩,⟨Z4164,(R Z7670 u88 88),Z4164,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4210,Z7749,(R u1 Z18 1)⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z5173 u112 112),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2157,(R Z5688 u112 112),Z2157,Z2157⟩,⟨(R u124 Z3031 124),Z6498,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4378,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1357,Z5302,Z1357,Z1357⟩,⟨(R u109 Z2323 109),(R (R Z5812 u102 102) u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3326,Z6696,Z3326,Z3326⟩⟩,⟨⟨(R Z692 u16 16),(R Z4540 u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1486 93),Z5431,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2532 49),(R Z6066 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3589,(R Z6946 u70 70),Z3589,Z3589⟩⟩,⟨⟨Z981,(R Z4718 u120 120),Z981,Z981⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5552 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2782 u120 120),Z6266,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3825,Z7490,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4240 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1199 u71 71) u88 88),(R Z5204 u120 120),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨Z2189,(R (R Z5713 u100 100) u120 120),Z2189,Z2189⟩,⟨(R u124 Z3093 124),Z6546,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z507 u76 76),Z4422,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1394,Z5328,Z1394,Z1394⟩,⟨(R u109 Z2361 109),(R (R Z5864 u112 112) u120 120),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3385,(R Z6796 u68 68),Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4583 u100 100),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u29 Z1502 29),Z5457,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2586 49),(R (R Z6122 u71 71) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3642,(R Z7176 u88 88),Z3642,Z3642⟩⟩,⟨⟨Z999,Z5074,Z999,Z999⟩,⟨(R Z1762 u100 100),(R Z5593 u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2835 u120 120),Z6366,(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z3878,Z7526,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4294 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1254,(R Z5238 u102 102),Z1254,Z1254⟩,⟨Z2240,Z5741,Z2240,Z2240⟩,⟨(R u64 Z3171 64),Z6586,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z551,Z4470,Z551,Z551⟩,⟨Z1418,(R Z5363 u100 100),Z1418,Z1418⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z5982 u68 68) u88 88),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3488,(R (R Z6824 u68 68) u88 88),Z3488,Z3488⟩⟩,⟨⟨Z906,(R Z4620 u102 102),Z906,Z906⟩,⟨(R u93 Z1534 93),(R Z5489 u112 112),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2628,Z6172,Z2628,Z2628⟩,⟨Z3716,Z7238,Z3716,Z3716⟩⟩,⟨⟨(R Z1037 u88 88),Z5116,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1828,(R (R Z5620 u102 102) u112 112),Z1828,Z1828⟩,⟨(R u113 Z2934 113),Z6422,(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z4138,(R Z7636 u88 88),Z4138,Z4138⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),(R Z4334 u102 102),(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨Z1324,Z5266,Z1324,Z1324⟩,⟨(R u45 Z2299 45),(R (R (R Z5779 u100 100) u112 112) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3266 64),Z6656,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u12 Z580 12),Z4510,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u124 Z1457 124),(R Z5399 u120 120),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u113 Z2515 113),(R Z6018 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3538,(R Z6850 u68 68),Z3538,Z3538⟩⟩,⟨⟨Z934,(R Z4680 u120 120),Z934,Z934⟩,⟨(R u93 Z1582 93),Z5520,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2713 113),Z6214,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3765,(R Z7339 u88 88),Z3765,Z3765⟩⟩,⟨⟨Z1107,(R Z5143 u112 112),Z1107,Z1107⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5652,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z2990,(R Z6460 u88 88),Z2990,Z2990⟩,⟨(R Z4172 u112 112),(R Z7680 u88 88),(R Z4172 u112 112),(R Z4172 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4218 u102 102),Z7776,(R u65 Z22 65)⟩,⟨Z1152,(R Z5179 u120 120),Z1152,Z1152⟩,⟨Z2161,(R Z5694 u120 120),Z2161,Z2161⟩,⟨(R u124 Z3035 124),Z6510,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4383 u100 100),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1364,(R Z5308 u120 120),Z1364,Z1364⟩,⟨(R u109 Z2328 109),Z5842,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3337,(R (R Z6724 u68 68) u70 70),Z3337,Z3337⟩⟩,⟨⟨Z696,Z4550,Z696,Z696⟩,⟨(R u93 Z1490 93),(R Z5438 u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2552 113),(R Z6080 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3595,(R (R Z6959 u70 70) u88 88),Z3595,Z3595⟩⟩,⟨⟨Z986,Z4731,Z986,Z986⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5567 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2786 u102 102) u120 120),Z6272,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩,⟨Z3850,(R Z7502 u88 88),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4250,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1205,Z5216,Z1205,Z1205⟩,⟨Z2209,(R Z5719 u102 102),Z2209,Z2209⟩,⟨(R (R u124 Z3100 124) u128 128),Z6554,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R Z511 u76 76),Z4442,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1403,Z5334,Z1403,Z1403⟩,⟨(R u45 Z2385 45),(R Z5875 u68 68),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3451,(R Z6802 u68 68),Z3451,Z3451⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),(R Z4594 u102 102),(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨(R u29 Z1506 29),Z5462,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2590 49),(R Z6132 u71 71),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3651,Z7181,Z3651,Z3651⟩⟩,⟨⟨Z1003,Z5089,Z1003,Z1003⟩,⟨(R Z1787 u39 39),(R Z5598 u100 100),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u64 Z2845 64),Z6382,(R u64 Z2845 64),(R u64 Z2845 64)⟩,⟨Z3882,Z7549,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4310,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1281 93),Z5246,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2244,(R Z5746 u112 112),Z2244,Z2244⟩,⟨(R Z3206 u128 128),Z6594,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z559 u76 76),Z4486,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u12 Z1425 12),Z5371,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u49 Z2493 49),(R Z5990 u68 68),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3495,(R Z6832 u68 68),Z3495,Z3495⟩⟩,⟨⟨Z921,(R Z4655 u112 112),Z921,Z921⟩,⟨(R u29 Z1554 29),(R Z5495 u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2650 u60 60),(R Z6186 u88 88),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3724,Z7253,Z3724,Z3724⟩⟩,⟨⟨Z1042,Z5126,Z1042,Z1042⟩,⟨Z1838,Z5632,Z1838,Z1838⟩,⟨(R Z2969 u60 60),Z6430,(R Z2969 u60 60),(R Z2969 u60 60)⟩,⟨Z4146,(R Z7641 u88 88),Z4146,Z4146⟩⟩⟩,⟨⟨⟨Z267,(R Z4350 u112 112),Z267,Z267⟩,⟨Z1330,(R (R Z5273 u100 100) u120 120),Z1330,Z1330⟩,⟨(R u45 Z2304 45),(R (R Z5785 u100 100) u120 120),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u64 Z3273 64),Z6664,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4519 u102 102),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1470 29),(R Z5410 u112 112),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2519 113),(R (R Z6030 u70 70) u71 71),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3546,(R Z6864 u68 68),Z3546,Z3546⟩⟩,⟨⟨Z957,(R (R Z4694 u112 112) u120 120),Z957,Z957⟩,⟨(R u93 Z1592 93),(R Z5528 u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2742,Z6228,Z2742,Z2742⟩,⟨Z3774,Z7350,Z3774,Z3774⟩⟩,⟨⟨Z1116,(R (R Z5148 u100 100) u102 102),Z1116,Z1116⟩,⟨(R u45 Z2090 45),(R Z5659 u120 120),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z3012,(R Z6471 u88 88),Z3012,Z3012⟩,⟨Z4182,Z7692,Z4182,Z4182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4230,Z7789,(R u65 Z27 65)⟩,⟨Z1160,(R Z5185 u112 112),Z1160,Z1160⟩,⟨Z2178,(R Z5700 u112 112),Z2178,Z2178⟩,⟨Z3051,Z6520,Z3051,Z3051⟩⟩,⟨⟨(R u12 Z472 12),Z4394,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1374,Z5314,Z1374,Z1374⟩,⟨(R u45 Z2332 45),(R Z5848 u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3353,(R Z6757 u68 68),Z3353,Z3353⟩⟩,⟨⟨Z724,(R (R Z4556 u100 100) u102 102),Z724,Z724⟩,⟨(R u93 Z1494 93),Z5443,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2556 113),(R Z6090 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3616,(R Z7019 u70 70),Z3616,Z3616⟩⟩,⟨⟨Z991,(R Z5064 u102 102),Z991,Z991⟩,⟨Z1723,(R (R Z5577 u112 112) u120 120),Z1723,Z1723⟩,⟨(R Z2810 u39 39),Z6280,(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3856,(R Z7507 u88 88),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4255,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1212,Z5221,Z1212,Z1212⟩,⟨Z2215,(R Z5724 u102 102),Z2215,Z2215⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6562,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u12 Z517 12),(R Z4451 u112 112),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1409,Z5339,Z1409,Z1409⟩,⟨(R u45 Z2398 45),(R (R Z5960 u68 68) u71 71),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3456,(R Z6808 u68 68),Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4602 u102 102) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1510 29),(R Z5467 u100 100),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2604 113),(R Z6148 u71 71),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3674,Z7210,Z3674,Z3674⟩⟩,⟨⟨Z1007,(R Z5098 u120 120),Z1007,Z1007⟩,⟨(R u103 Z1808 103),(R Z5603 u112 112),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2853,(R Z6402 u88 88),Z2853,Z2853⟩,⟨Z3922,(R Z7573 u88 88),Z3922,Z3922⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4316,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1304,(R Z5253 u112 112),Z1304,Z1304⟩,⟨(R u12 Z2251 12),(R (R (R Z5757 u100 100) u102 102) u120 120),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3211,Z6634,Z3211,Z3211⟩⟩,⟨⟨(R Z563 u76 76),(R Z4495 u112 112),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1441,(R (R Z5377 u100 100) u112 112),Z1441,Z1441⟩,⟨(R u113 Z2506 113),(R Z6002 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3501,(R Z6836 u68 68),Z3501,Z3501⟩⟩,⟨⟨Z925,Z4667,Z925,Z925⟩,⟨(R u29 Z1564 29),(R Z5501 u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2654 u60 60),Z6194,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3741,(R Z7308 u88 88),Z3741,Z3741⟩⟩,⟨⟨(R u93 Z1076 93),(R Z5133 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1931,(R Z5638 u112 112),Z1931,Z1931⟩,⟨(R u124 Z2976 124),Z6438,(R u124 Z2976 124),(R u124 Z2976 124)⟩,⟨(R Z4155 u102 102),(R Z7649 u88 88),(R Z4155 u102 102),(R Z4155 u102 102)⟩⟩⟩,⟨⟨⟨Z317,(R Z4356 u120 120),Z317,Z317⟩,⟨Z1347,(R (R Z5281 u102 102) u120 120),Z1347,Z1347⟩,⟨(R u109 Z2314 109),(R (R Z5798 u102 102) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3280 64),Z6676,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4531,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1475 29),Z5417,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2523 49),(R Z6038 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3566,(R Z6869 u68 68),Z3566,Z3566⟩⟩,⟨⟨Z967,(R Z4703 u112 112),Z967,Z967⟩,⟨Z1604,Z5535,Z1604,Z1604⟩,⟨Z2754,(R Z6246 u88 88),Z2754,Z2754⟩,⟨Z3797,Z7378,Z3797,Z3797⟩⟩,⟨⟨Z1120,(R Z5156 u100 100),Z1120,Z1120⟩,⟨(R u109 Z2122 109),(R (R Z5667 u100 100) u112 112),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3020 u60 60),(R Z6478 u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩,⟨Z4190,Z7699,Z4190,Z4190⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4206,Z7734,(R u1 Z10 1)⟩,⟨(R Z1143 u88 88),(R Z5163 u102 102),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2151,(R (R Z5676 u102 102) u120 120),Z2151,Z2151⟩,⟨(R u124 Z3028 124),(R Z6488 u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4374,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1354,(R Z5298 u112 112),Z1354,Z1354⟩,⟨(R u109 Z2320 109),(R (R (R Z5807 u102 102) u112 112) u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3320,Z6690,Z3320,Z3320⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4536 u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1483 29),Z5425,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2529 49),(R (R Z6054 u70 70) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3577,(R Z6903 u70 70),Z3577,Z3577⟩⟩,⟨⟨Z972,(R Z4714 u120 120),Z972,Z972⟩,⟨(R u80 Z1644 80),Z5541,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2769,Z6256,Z2769,Z2769⟩,⟨Z3816,Z7390,Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z35,(R Z4236 u112 112),Z7846,Z35⟩,⟨(R Z1196 u88 88),Z5193,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2186,(R (R Z5708 u100 100) u102 102),Z2186,Z2186⟩,⟨(R u124 Z3087 124),Z6536,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z502,(R Z4408 u120 120),Z502,Z502⟩,⟨Z1384,(R Z5322 u112 112),Z1384,Z1384⟩,⟨(R u45 Z2337 45),(R Z5858 u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3375,(R Z6793 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4575 u100 100) u120 120),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1499 93),Z5453,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2577 49),(R Z6106 u71 71),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3635,(R Z7057 u71 71),Z3635,Z3635⟩⟩,⟨⟨Z996,Z5071,Z996,Z996⟩,⟨(R (R Z1759 u100 100) u102 102),Z5586,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2831,(R Z6354 u88 88),Z2831,Z2831⟩,⟨Z3874,Z7517,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4270,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1224 u8 8),(R Z5231 u120 120),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2237,Z5737,Z2237,Z2237⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6580,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z525,Z4462,Z525,Z525⟩,⟨Z1414,(R Z5354 u102 102),Z1414,Z1414⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5974 u68 68),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3464,(R (R Z6820 u68 68) u88 88),Z3464,Z3464⟩⟩,⟨⟨Z895,(R Z4616 u102 102),Z895,Z895⟩,⟨(R u93 Z1531 93),(R (R Z5476 u102 102) u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2615 113),(R Z6158 u71 71),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3710,(R Z7231 u88 88),Z3710,Z3710⟩⟩,⟨⟨Z1024,(R Z5111 u120 120),Z1024,Z1024⟩,⟨Z1822,(R (R Z5613 u100 100) u120 120),Z1822,Z1822⟩,⟨(R u113 Z2921 113),Z6412,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z4130,Z7625,Z4130,Z4130⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4327,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1321,Z5262,Z1321,Z1321⟩,⟨(R u124 Z2271 124),(R (R Z5774 u100 100) u112 112),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R Z3260 u128 128),Z6644,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u12 Z574 12),Z4506,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1450,(R (R Z5386 u102 102) u120 120),Z1450,Z1450⟩,⟨(R u113 Z2512 113),(R Z6012 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3531,(R Z6845 u68 68),Z3531,Z3531⟩⟩,⟨⟨Z931,(R Z4675 u112 112),Z931,Z931⟩,⟨(R u29 Z1569 29),(R Z5512 u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2682 49),Z6208,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3762,(R Z7336 u88 88),Z3762,Z3762⟩⟩,⟨⟨Z1095,(R Z5139 u102 102),Z1095,Z1095⟩,⟨(R Z1948 u40 40),(R Z5646 u112 112),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u124 Z2986 124),(R Z6454 u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩,⟨Z4167,(R Z7673 u88 88),Z4167,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4211,Z7750,(R u65 Z19 65)⟩,⟨Z1148,(R Z5174 u120 120),Z1148,Z1148⟩,⟨Z2158,(R Z5689 u120 120),Z2158,Z2158⟩,⟨(R u124 Z3032 124),Z6500,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4379,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1358,(R (R Z5303 u112 112) u120 120),Z1358,Z1358⟩,⟨(R u109 Z2324 109),(R (R Z5813 u102 102) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3327,Z6704,Z3327,Z3327⟩⟩,⟨⟨(R Z693 u16 16),Z4546,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1487 93),Z5432,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2549 113),(R Z6068 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3591,(R (R Z6947 u70 70) u88 88),Z3591,Z3591⟩⟩,⟨⟨Z983,(R Z4719 u120 120),Z983,Z983⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5553 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2783 u102 102) u120 120),Z6268,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,⟨Z3830,Z7496,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4246,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1200 u71 71),Z5209,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z2197,(R Z5715 u100 100),Z2197,Z2197⟩,⟨(R u124 Z3094 124),Z6548,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z508 u76 76),Z4426,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1395,(R Z5330 u100 100),Z1395,Z1395⟩,⟨(R u109 Z2362 109),(R (R Z5865 u112 112) u120 120),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3386,(R Z6797 u68 68),Z3386,Z3386⟩⟩,⟨⟨(R u80 Z806 80),(R Z4584 u100 100),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1503 29),Z5458,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2587 49),(R (R Z6124 u71 71) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3644,Z7177,Z3644,Z3644⟩⟩,⟨⟨Z1000,(R Z5083 u112 112),Z1000,Z1000⟩,⟨(R Z1763 u102 102),(R Z5594 u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2841,Z6368,Z2841,Z2841⟩,⟨Z3879,Z7528,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4296 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1255 29),(R Z5242 u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2241,Z5742,Z2241,Z2241⟩,⟨Z3183,Z6588,Z3183,Z3183⟩⟩,⟨⟨Z555,Z4472,Z555,Z555⟩,⟨(R u12 Z1419 12),(R Z5364 u102 102),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u49 Z2490 49),(R (R Z5984 u68 68) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3489,(R (R Z6826 u68 68) u88 88),Z3489,Z3489⟩⟩,⟨⟨Z907,Z4651,Z907,Z907⟩,⟨(R u93 Z1535 93),(R Z5490 u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2644,Z6178,Z2644,Z2644⟩,⟨Z3718,Z7243,Z3718,Z3718⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R Z5118 u102 102),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1832,(R (R Z5621 u102 102) u120 120),Z1832,Z1832⟩,⟨Z2942,Z6424,Z2942,Z2942⟩,⟨Z4139,(R Z7638 u88 88),Z4139,Z4139⟩⟩⟩,⟨⟨⟨Z255,(R Z4336 u102 102),Z255,Z255⟩,⟨Z1327,Z5267,Z1327,Z1327⟩,⟨(R u45 Z2300 45),(R (R Z5781 u100 100) u112 112),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 Z3267 64),Z6658,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u12 Z585 12),Z4511,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R Z1460 u76 76),(R Z5403 u112 112),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u113 Z2516 113),(R Z6020 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3540,(R Z6851 u68 68),Z3540,Z3540⟩⟩,⟨⟨Z936,Z4687,Z936,Z936⟩,⟨(R u93 Z1583 93),Z5521,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2714 113),Z6218,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3767,Z7347,Z3767,Z3767⟩⟩,⟨⟨Z1108,(R Z5144 u120 120),Z1108,Z1108⟩,⟨(R u103 (R Z2029 u71 71) 103),(R Z5654 u102 102),(R u103 (R Z2029 u71 71) 103),(R u103 (R Z2029 u71 71) 103)⟩,⟨Z2991,(R Z6466 u88 88),Z2991,Z2991⟩,⟨(R Z4174 u120 120),Z7688,(R Z4174 u120 120),(R Z4174 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4226,Z7777,(R u65 Z23 65)⟩,⟨Z1154,Z5181,Z1154,Z1154⟩,⟨Z2162,Z5696,Z2162,Z2162⟩,⟨Z3038,Z6512,Z3038,Z3038⟩⟩,⟨⟨Z465,(R Z4384 u100 100),Z465,Z465⟩,⟨Z1368,(R Z5309 u120 120),Z1368,Z1368⟩,⟨Z2329,(R (R Z5843 u112 112) u120 120),Z2329,Z2329⟩,⟨Z3339,(R Z6751 u68 68),Z3339,Z3339⟩⟩,⟨⟨(R u80 Z709 80),Z4551,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1491 93),(R Z5439 u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2553 113),(R Z6082 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3613,(R Z6987 u70 70),Z3613,Z3613⟩⟩,⟨⟨Z988,Z4732,Z988,Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5568 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2787,Z6274,Z2787,Z2787⟩,⟨Z3852,(R Z7503 u88 88),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4251,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1206,(R Z5217 u112 112),Z1206,Z1206⟩,⟨Z2210,(R (R Z5720 u102 102) u112 112),Z2210,Z2210⟩,⟨(R (R u124 Z3101 124) u128 128),Z6556,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z512,Z4444,Z512,Z512⟩,⟨Z1406,(R Z5335 u112 112),Z1406,Z1406⟩,⟨(R u45 Z2386 45),(R (R Z5954 u68 68) u70 70),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3452,(R Z6803 u68 68),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4595 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1507 29),Z5463,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2591 49),(R Z6134 u71 71),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3661,Z7182,Z3661,Z3661⟩⟩,⟨⟨Z1004,Z5091,Z1004,Z1004⟩,⟨(R Z1788 u39 39),(R Z5599 u102 102),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2847,Z6386,Z2847,Z2847⟩,⟨Z3883,Z7559,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4313,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1286 93),Z5247,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u12 Z2246 12),(R Z5748 u120 120),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3207 u128 128),Z6596,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z560 u76 76),Z4492,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u12 Z1427 12),Z5372,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u49 Z2497 49),(R Z5992 u68 68),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3496,(R Z6833 u68 68),Z3496,Z3496⟩⟩,⟨⟨Z922,(R Z4656 u112 112),Z922,Z922⟩,⟨(R u29 Z1555 29),Z5497,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2651,Z6190,Z2651,Z2651⟩,⟨Z3733,Z7258,Z3733,Z3733⟩⟩,⟨⟨(R u29 Z1044 29),Z5127,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1894 u39 39),(R Z5633 u112 112),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2972 u60 60),Z6432,(R Z2972 u60 60),(R Z2972 u60 60)⟩,⟨Z4147,(R Z7643 u88 88),Z4147,Z4147⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z4351 u112 112),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1333,(R Z5276 u100 100),Z1333,Z1333⟩,⟨(R u45 Z2306 45),(R Z5788 u100 100),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3274 64),Z6666,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4526,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1472 29),(R Z5411 u112 112),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2520 113),(R Z6034 u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3547,(R Z6865 u68 68),Z3547,Z3547⟩⟩,⟨⟨Z959,(R (R Z4695 u112 112) u120 120),Z959,Z959⟩,⟨(R u93 Z1593 93),Z5530,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2748,Z6238,Z2748,Z2748⟩,⟨Z3793,Z7355,Z3793,Z3793⟩⟩,⟨⟨Z1117,(R Z5150 u100 100),Z1117,Z1117⟩,⟨(R u109 Z2110 109),Z5661,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3016,(R Z6472 u88 88),Z3016,Z3016⟩,⟨Z4183,Z7693,Z4183,Z4183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4231,Z7824,(R u65 Z30 65)⟩,⟨Z1161,(R Z5186 u112 112),Z1161,Z1161⟩,⟨Z2182,(R Z5701 u112 112),Z2182,Z2182⟩,⟨(R u124 Z3080 124),Z6522,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u12 Z475 12),Z4399,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1380,Z5316,Z1380,Z1380⟩,⟨(R u45 Z2333 45),(R Z5849 u120 120),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3357,(R (R Z6767 u68 68) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R Z745 u16 16),(R Z4563 u100 100),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1495 93),Z5448,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2557 113),(R Z6092 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3619,(R Z7029 u70 70),Z3619,Z3619⟩⟩,⟨⟨Z992,Z5066,Z992,Z992⟩,⟨Z1734,(R Z5579 u112 112),Z1734,Z1734⟩,⟨(R u103 Z2827 103),Z6282,(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3857,(R Z7508 u88 88),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4257,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1214,Z5223,Z1214,Z1214⟩,⟨Z2223,Z5732,Z2223,Z2223⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6564,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4452 u112 112),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1410,(R Z5347 u112 112),Z1410,Z1410⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5962 u68 68),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3458,(R Z6813 u68 68),Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4603 u102 102) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1527 93),(R (R Z5468 u100 100) u112 112),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2605 113),(R Z6150 u71 71),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3675,(R Z7215 u88 88),Z3675,Z3675⟩⟩,⟨⟨Z1008,Z5103,Z1008,Z1008⟩,⟨(R u103 Z1809 103),(R Z5604 u120 120),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u64 Z2855 64),(R Z6404 u88 88),(R u64 Z2855 64),(R u64 Z2855 64)⟩,⟨Z4122,(R Z7575 u88 88),Z4122,Z4122⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z4318,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨Z1307,(R Z5254 u120 120),Z1307,Z1307⟩,⟨Z2253,(R (R Z5769 u100 100) u112 112),Z2253,Z2253⟩,⟨(R u64 Z3216 64),Z6636,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z564,(R Z4496 u112 112),Z564,Z564⟩,⟨(R u124 Z1443 124),(R (R Z5378 u100 100) u120 120),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u113 Z2507 113),(R Z6004 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3503,(R Z6839 u68 68),Z3503,Z3503⟩⟩,⟨⟨Z926,Z4668,Z926,Z926⟩,⟨(R u29 Z1565 29),(R Z5502 u112 112),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u124 Z2663 124),Z6196,(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3756,Z7309,Z3756,Z3756⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5134 u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1943,(R Z5639 u120 120),Z1943,Z1943⟩,⟨Z2979,Z6440,Z2979,Z2979⟩,⟨(R Z4156 u102 102),(R Z7653 u88 88),(R Z4156 u102 102),(R Z4156 u102 102)⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z4362,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1348,(R Z5284 u102 102),Z1348,Z1348⟩,⟨(R u109 Z2315 109),(R Z5801 u102 102),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3284 64),Z6678,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4532,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1476 29),Z5418,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2524 49),(R Z6040 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3569,(R Z6871 u68 68),Z3569,Z3569⟩⟩,⟨⟨Z968,(R Z4704 u112 112),Z968,Z968⟩,⟨Z1606,Z5536,Z1606,Z1606⟩,⟨Z2756,Z6250,Z2756,Z2756⟩,⟨Z3799,Z7379,Z3799,Z3799⟩⟩,⟨⟨Z1121,(R Z5158 u102 102),Z1121,Z1121⟩,⟨Z2133,(R (R Z5668 u100 100) u120 120),Z2133,Z2133⟩,⟨(R Z3021 u60 60),(R Z6480 u88 88),(R Z3021 u60 60),(R Z3021 u60 60)⟩,⟨Z4194,Z7713,Z4194,Z4194⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4207,Z7735,(R u1 Z11 1)⟩,⟨(R (R Z1144 u70 70) u88 88),(R Z5164 u102 102),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2152,(R Z5679 u102 102),Z2152,Z2152⟩,⟨(R u124 Z3029 124),Z6494,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u1 Z421 1),Z4375,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1355,(R Z5299 u120 120),Z1355,Z1355⟩,⟨(R u109 Z2321 109),(R (R Z5809 u102 102) u112 112),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3321,Z6692,Z3321,Z3321⟩⟩,⟨⟨Z671,(R Z4538 u120 120),Z671,Z671⟩,⟨(R u93 Z1484 93),(R Z5426 u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2530 49),(R Z6058 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3578,(R (R Z6905 u70 70) u88 88),Z3578,Z3578⟩⟩,⟨⟨Z979,(R Z4715 u120 120),Z979,Z979⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5545 u100 100),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2778,Z6258,Z2778,Z2778⟩,⟨Z3818,Z7392,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4238 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1197 u71 71) u88 88),Z5194,(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨Z2187,(R Z5710 u100 100),Z2187,Z2187⟩,⟨(R u124 Z3088 124),Z6542,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z504,Z4414,Z504,Z504⟩,⟨Z1385,(R Z5323 u120 120),Z1385,Z1385⟩,⟨(R u45 Z2338 45),(R Z5859 u120 120),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3382,(R (R Z6794 u68 68) u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4576 u100 100) u120 120),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1500,(R Z5454 u100 100),Z1500,Z1500⟩,⟨(R u49 Z2578 49),(R Z6114 u71 71),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3639,(R Z7165 u71 71),Z3639,Z3639⟩⟩,⟨⟨Z997,Z5072,Z997,Z997⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5589 u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u103 Z2832 103),Z6358,(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3875,Z7519,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4274 u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1226 u8 8),Z5234,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2238,(R Z5738 u112 112),Z2238,Z2238⟩,⟨Z3158,Z6582,Z3158,Z3158⟩⟩,⟨⟨Z531,Z4466,Z531,Z531⟩,⟨Z1415,(R Z5358 u112 112),Z1415,Z1415⟩,⟨(R u109 Z2424 109),(R Z5978 u68 68),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3465,(R (R Z6822 u68 68) u88 88),Z3465,Z3465⟩⟩,⟨⟨Z897,(R Z4618 u102 102),Z897,Z897⟩,⟨(R u93 Z1532 93),(R (R Z5477 u102 102) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2616 113),(R Z6160 u71 71),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3712,(R Z7232 u88 88),Z3712,Z3712⟩⟩,⟨⟨Z1030,Z5113,Z1030,Z1030⟩,⟨Z1826,(R Z5615 u100 100),Z1826,Z1826⟩,⟨(R u113 Z2928 113),Z6414,(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z4134,(R Z7633 u88 88),Z4134,Z4134⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4332 u100 100),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1322,(R Z5263 u112 112),Z1322,Z1322⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R Z5775 u100 100) u120 120),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R Z3261 u128 128),Z6648,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u12 Z575 12),Z4507,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u124 Z1452 124),(R Z5388 u102 102),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u113 Z2513 113),(R Z6014 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3533,(R Z6846 u68 68),Z3533,Z3533⟩⟩,⟨⟨Z932,(R Z4676 u112 112),Z932,Z932⟩,⟨(R u93 Z1580 93),(R Z5516 u112 112),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2687 49),Z6210,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3763,(R Z7337 u88 88),Z3763,Z3763⟩⟩,⟨⟨Z1096,Z5141,Z1096,Z1096⟩,⟨(R Z1950 u40 40),(R Z5648 u120 120),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u124 Z2987 124),(R Z6456 u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩,⟨(R Z4170 u112 112),(R Z7676 u88 88),(R Z4170 u112 112),(R Z4170 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4212,Z7751,(R u65 Z20 65)⟩,⟨Z1149,Z5177,Z1149,Z1149⟩,⟨Z2159,Z5692,Z2159,Z2159⟩,⟨(R u124 Z3033 124),Z6506,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4381 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1359,(R Z5305 u112 112),Z1359,Z1359⟩,⟨(R u109 Z2325 109),(R Z5816 u102 102),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3328,(R (R (R Z6719 u68 68) u70 70) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R Z694 u16 16),Z4547,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1488 93),(R Z5434 u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2550 113),(R Z6074 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3593,(R Z6948 u70 70),Z3593,Z3593⟩⟩,⟨⟨Z984,(R Z4720 u120 120),Z984,Z984⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5555 u102 102) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2784 u102 102) u120 120),Z6270,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩,⟨Z3847,Z7497,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4247,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1202,(R Z5213 u102 102),Z1202,Z1202⟩,⟨Z2198,(R Z5716 u100 100),Z2198,Z2198⟩,⟨(R u124 Z3098 124),Z6550,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z509 u76 76),Z4428,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1396,(R Z5331 u102 102),Z1396,Z1396⟩,⟨(R u109 Z2365 109),(R Z5868 u112 112),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3433,(R Z6799 u68 68),Z3433,Z3433⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4588 u100 100),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1504 29),(R Z5459 u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2588 49),(R Z6126 u71 71),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3645,Z7178,Z3645,Z3645⟩⟩,⟨⟨Z1001,(R Z5084 u120 120),Z1001,Z1001⟩,⟨Z1765,Z5596,Z1765,Z1765⟩,⟨(R u64 Z2842 64),Z6374,(R u64 Z2842 64),(R u64 Z2842 64)⟩,⟨Z3880,Z7532,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4298 u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1260 29),(R Z5243 u120 120),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2242,(R (R Z5743 u112 112) u120 120),Z2242,Z2242⟩,⟨Z3201,Z6590,Z3201,Z3201⟩⟩,⟨⟨Z556,(R Z4476 u100 100),Z556,Z556⟩,⟨(R u12 Z1421 12),(R Z5368 u112 112),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u49 Z2491 49),(R Z5986 u68 68),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3491,(R Z6829 u68 68),Z3491,Z3491⟩⟩,⟨⟨Z908,Z4652,Z908,Z908⟩,⟨(R u93 Z1536 93),Z5493,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2647,Z6182,Z2647,Z2647⟩,⟨Z3719,Z7246,Z3719,Z3719⟩⟩,⟨⟨(R (R Z1040 u68 68) u88 88),(R Z5122 u112 112),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z1833,(R Z5623 u102 102),Z1833,Z1833⟩,⟨Z2946,Z6426,Z2946,Z2946⟩,⟨Z4142,(R Z7639 u88 88),Z4142,Z4142⟩⟩⟩,⟨⟨⟨Z256,Z4342,Z256,Z256⟩,⟨Z1328,(R Z5271 u100 100),Z1328,Z1328⟩,⟨(R u45 Z2302 45),(R (R Z5782 u100 100) u112 112),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 Z3268 64),Z6660,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4512,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1468 29),(R Z5404 u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2517 113),(R Z6022 u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3542,(R Z6853 u68 68),Z3542,Z3542⟩⟩,⟨⟨Z941,Z4688,Z941,Z941⟩,⟨(R u93 Z1590 93),(R Z5523 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2731,Z6220,Z2731,Z2731⟩,⟨Z3769,Z7348,Z3769,Z3769⟩⟩,⟨⟨Z1111,Z5146,Z1111,Z1111⟩,⟨Z2083,Z5657,Z2083,Z2083⟩,⟨Z2997,(R Z6468 u88 88),Z2997,Z2997⟩,⟨(R Z4175 u120 120),Z7690,(R Z4175 u120 120),(R Z4175 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4227,Z7778,(R u65 Z25 65)⟩,⟨Z1155,Z5182,Z1155,Z1155⟩,⟨Z2176,Z5697,Z2176,Z2176⟩,⟨Z3043,Z6514,Z3043,Z3043⟩⟩,⟨⟨Z466,(R Z4386 u102 102),Z466,Z466⟩,⟨Z1369,Z5312,Z1369,Z1369⟩,⟨(R u45 Z2330 45),(R Z5845 u112 112),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3351,(R (R Z6752 u68 68) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u80 Z710 80),Z4552,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1492 93),Z5441,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2554 113),(R Z6086 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3614,(R Z6994 u70 70),Z3614,Z3614⟩⟩,⟨⟨Z989,Z5060,Z989,Z989⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5571,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2796,Z6276,Z2796,Z2796⟩,⟨Z3854,(R Z7505 u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4252,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1208,(R Z5218 u120 120),Z1208,Z1208⟩,⟨Z2211,(R (R Z5721 u102 102) u120 120),Z2211,Z2211⟩,⟨(R (R u124 Z3103 124) u128 128),Z6558,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u12 Z513 12),Z4447,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1407,(R Z5336 u120 120),Z1407,Z1407⟩,⟨(R u45 Z2394 45),(R (R Z5956 u68 68) u70 70),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3454,(R (R Z6806 u68 68) u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4599 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1508 29),(R (R Z5464 u100 100) u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2602 113),(R Z6142 u71 71),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3671,(R Z7203 u88 88),Z3671,Z3671⟩⟩,⟨⟨Z1005,(R Z5093 u102 102),Z1005,Z1005⟩,⟨Z1789,Z5601,Z1789,Z1789⟩,⟨(R u64 Z2849 64),Z6390,(R u64 Z2849 64),(R u64 Z2849 64)⟩,⟨Z3884,(R Z7567 u88 88),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4314,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1287 93),(R Z5248 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2247,(R Z5749 u120 120),Z2247,Z2247⟩,⟨(R Z3208 u128 128),Z6630,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4493 u112 112),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u12 Z1430 12),(R (R Z5373 u100 100) u102 102),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u49 Z2498 49),(R Z5994 u68 68),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3498,(R Z6834 u68 68),Z3498,Z3498⟩⟩,⟨⟨Z923,(R Z4659 u120 120),Z923,Z923⟩,⟨(R u29 Z1556 29),Z5498,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2652 u60 60),Z6191,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3735,Z7284,Z3735,Z3735⟩⟩,⟨⟨(R u29 Z1056 29),(R Z5129 u102 102),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5634 u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 Z2973 124),Z6434,(R u124 Z2973 124),(R u124 Z2973 124)⟩,⟨Z4148,(R Z7645 u88 88),Z4148,Z4148⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z4352 u112 112),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1335,(R Z5279 u102 102),Z1335,Z1335⟩,⟨(R u45 Z2312 45),(R Z5796 u102 102),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3278 64),Z6668,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4527,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1473 29),(R Z5413 u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2521 113),(R Z6035 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3563,(R Z6866 u68 68),Z3563,Z3563⟩⟩,⟨⟨Z960,(R (R Z4696 u112 112) u120 120),Z960,Z960⟩,⟨(R u93 Z1594 93),Z5531,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2749,Z6242,Z2749,Z2749⟩,⟨Z3794,Z7358,Z3794,Z3794⟩⟩,⟨⟨Z1118,(R (R Z5152 u100 100) u112 112),Z1118,Z1118⟩,⟨(R u109 Z2115 109),Z5662,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3017,(R Z6474 u88 88),Z3017,Z3017⟩,⟨Z4186,Z7694,Z4186,Z4186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4232,Z7825,(R u65 Z31 65)⟩,⟨Z1167,(R Z5188 u120 120),Z1167,Z1167⟩,⟨Z2183,(R Z5703 u120 120),Z2183,Z2183⟩,⟨(R u124 Z3081 124),Z6524,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z476,(R Z4402 u112 112),Z476,Z476⟩,⟨Z1381,(R Z5317 u100 100),Z1381,Z1381⟩,⟨(R u45 Z2334 45),(R (R Z5853 u112 112) u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3359,(R Z6768 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R Z746 u16 16),(R Z4564 u100 100),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1496 93),(R Z5449 u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2558 113),(R Z6094 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3620,(R Z7040 u71 71),Z3620,Z3620⟩⟩,⟨⟨Z993,Z5067,Z993,Z993⟩,⟨Z1735,(R Z5580 u112 112),Z1735,Z1735⟩,⟨Z2828,Z6284,Z2828,Z2828⟩,⟨Z3861,Z7512,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4262,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1216,Z5224,Z1216,Z1216⟩,⟨Z2224,(R Z5733 u112 112),Z2224,Z2224⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6574,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4454 u120 120),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1411,(R Z5348 u120 120),Z1411,Z1411⟩,⟨(R u109 Z2420 109),(R Z5964 u68 68),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3460,(R Z6814 u68 68),Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4604 u102 102) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1528 93),(R (R Z5469 u100 100) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2612 113),(R Z6152 u71 71),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3679,Z7216,Z3679,Z3679⟩⟩,⟨⟨Z1009,Z5108,Z1009,Z1009⟩,⟨(R Z1815 u100 100),Z5606,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u64 Z2858 64),Z6406,(R u64 Z2858 64),(R u64 Z2858 64)⟩,⟨Z4123,Z7583,Z4123,Z4123⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4319,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1309,(R Z5258 u100 100),Z1309,Z1309⟩,⟨(R u12 Z2255 12),(R (R Z5770 u100 100) u120 120),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3237,Z6638,Z3237,Z3237⟩⟩,⟨⟨(R u12 Z567 12),(R Z4498 u120 120),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1444,(R Z5380 u100 100),Z1444,Z1444⟩,⟨(R u113 Z2509 113),(R Z6006 u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3505,(R Z6841 u68 68),Z3505,Z3505⟩⟩,⟨⟨Z927,Z4670,Z927,Z927⟩,⟨(R u29 Z1566 29),(R Z5504 u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u124 Z2669 124),Z6198,(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3758,(R Z7320 u88 88),Z3758,Z3758⟩⟩,⟨⟨(R u93 Z1082 93),Z5136,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1945 u40 40),Z5641,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u124 Z2983 124),Z6444,(R u124 Z2983 124),(R u124 Z2983 124)⟩,⟨Z4162,(R Z7654 u88 88),Z4162,Z4162⟩⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),Z4366,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1349,(R Z5293 u112 112),Z1349,Z1349⟩,⟨(R u109 Z2316 109),(R (R Z5803 u102 102) u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3317,Z6680,Z3317,Z3317⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4533 u112 112),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1477 29),Z5419,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2525 49),(R Z6046 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3572,(R Z6875 u68 68),Z3572,Z3572⟩⟩,⟨⟨Z969,(R Z4706 u112 112),Z969,Z969⟩,⟨(R u64 Z1624 64),(R Z5537 u112 112),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2757,Z6251,Z2757,Z2757⟩,⟨Z3800,Z7383,Z3800,Z3800⟩⟩,⟨⟨Z1128,(R Z5159 u102 102),Z1128,Z1128⟩,⟨Z2136,(R Z5670 u100 100),Z2136,Z2136⟩,⟨(R Z3023 u60 60),(R Z6482 u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩,⟨Z4198,Z7714,Z4198,Z4198⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28941 ok28941)
