import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s11665 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 499755) (lf 3318163) (lf 117654187327552)) (node (lf 18143082831881) (lf 103366625961301253300994070) (lf 98962489499700) (lf 107756703318048)) (node (lf 10551960965571011592206) (lf 16443613413) (lf 83567179055128) (lf 10551960965571011592206)) (node (lf 130303739076749) (lf 794689) (lf 116554675683358) (lf 130303739076749))) (node (node (lf 9463472261) (lf 614467) (lf 3416479) (lf 891820483057057819)) (node (lf 86321931657363) (lf 6510288969) (lf 117654187327555) (lf 9002839861568947552294)) (node (lf 53328528744465) (lf 15906726091) (lf 1134990677303361560) (lf 53328528744465)) (node (lf 26941189365801) (lf 3359007) (lf 810742495222071340) (lf 26941189365801))) (node (node (lf 13355786375) (lf 57729259987013) (lf 83567984533528) (lf 891789696731185164)) (node (lf 30238650327059) (lf 1728715) (lf 92363272028176) (lf 30238650327059)) (node (lf 8412490009117514285188) (lf 16443662547) (lf 954848888547246108) (lf 8412490009117514285188)) (node (lf 134702591025317) (lf 3440943) (lf 116553870213166) (lf 134702591025317))) (node (node (lf 24740957921293) (lf 13557612686) (lf 10939187230) (lf 1044913185855111182)) (node (lf 972878684850651272) (lf 6510338135) (lf 6443040784) (lf 972878684850651272)) (node (lf 89464347826477860678582280) (lf 16242229462) (lf 138546786975774) (lf 89464347826477860678582280)) (node (lf 35737953558553) (lf 3162439) (lf 1135006070466150452) (lf 35737953558553)))) (node (node (node (lf 1335429) (lf 4362575917) (lf 3514795) (lf 117654187327560)) (node (lf 82208726765350394861289480) (lf 14430134471) (lf 10939531328) (lf 134148203610144)) (node (lf 18144022437905) (lf 16443547813) (lf 810731500642664472) (lf 18144022437905)) (node (lf 129753983254668) (lf 3482023) (lf 774711499179786280) (lf 129753983254668))) (node (node (lf 10000375941) (lf 1663171) (lf 94568939094032) (lf 8559919828922833928200)) (node (lf 99516339658901) (lf 14564376788) (lf 83567178874896) (lf 1098997064119550000)) (node (lf 319523) (lf 68726792233005) (lf 85768349663260) (lf 319523)) (node (lf 26941189333009) (lf 3522847) (lf 963864884029161516) (lf 26941189333009))) (node (node (lf 1122313) (lf 57729259970569) (lf 1134990677303123992) (lf 828739301008605196)) (node (lf 83573018345606) (lf 6510321741) (lf 94564442800144) (lf 83573018345606)) (node (lf 30239724216359) (lf 7852433461) (lf 85768350040092) (lf 30239724216359)) (node (lf 31339772796967) (lf 3408183) (lf 6443073582) (lf 31339772796967))) (node (node (lf 95118293049483) (lf 1744981) (lf 5100822558) (lf 747678904554356756)) (node (lf 85837127663781805736280084) (lf 106994141370981130044981282) (lf 117654187327504) (lf 85837127663781805736280084)) (node (lf 128105521160357) (lf 1024123) (lf 5100716062) (lf 128105521160357)) (node (lf 35737953542185) (lf 3391821) (lf 6443073590) (lf 35737953542185)))) (node (node (node (lf 1597575) (lf 8389107765) (lf 3211631) (lf 138546787385420)) (node (lf 10134659219) (lf 53332287348821) (lf 138546787147840) (lf 1044936275599491104)) (node (lf 53328528793617) (lf 7449927719) (lf 954846689523925016) (lf 53328528793617)) (node (lf 61026184060967) (lf 3277077) (lf 810740298346299432) (lf 61026184060967))) (node (node (lf 13221666949) (lf 125357547602052) (lf 10939367440) (lf 828737101985218568)) (node (lf 117108525670533) (lf 761939) (lf 85768349646864) (lf 9003056044246666379320)) (node (lf 88255274414891845003001860) (lf 16980484325) (lf 85766202310684) (lf 88255274414891845003001860)) (node (lf 35737416605713) (lf 3326247) (lf 7896161321232462676012) (lf 35737416605713))) (node (node (lf 83572078723204) (lf 1663115) (lf 89620667170844) (lf 9002839847275296391180)) (node (lf 84628054252200188107210760) (lf 8389369941) (lf 98962489376784) (lf 84628054252200188107210760)) (node (lf 92370185240710) (lf 139104664461493) (lf 1134992876326617116) (lf 92370185240710)) (node (lf 1396146674501828646) (lf 3359035) (lf 98962489393204) (lf 1396146674501828646))) (node (node (lf 94567463469188) (lf 134704738771141) (lf 94568939356204) (lf 747687700647411744)) (node (lf 10537304204) (lf 1990887) (lf 702645109854011416) (lf 10537304204)) (node (lf 1044928033423917192) (lf 139104597410012) (lf 116553870213150) (lf 1044928033423917192)) (node (lf 3825639449) (lf 3539285) (lf 117653516124224) (lf 3825639449)))) (node (node (node (lf 7158066364012550996100) (lf 4362477601) (lf 3539315) (lf 76974068596748)) (node (lf 46731190542357) (lf 5973401625) (lf 138546787221571) (lf 891820483057057824)) (node (lf 35736342732817) (lf 1892519) (lf 954846689523990552) (lf 35736342732817)) (node (lf 61026049777679) (lf 3440925) (lf 92365419806760) (lf 61026049777679))) (node (node (lf 4764852231) (lf 12027736542807803314182) (lf 702645109250031640) (lf 639588115048153100)) (node (lf 7822230220957885309060) (lf 1007699) (lf 4832083984) (lf 7822230220957885309060)) (node (lf 99517145063557) (lf 1941737) (lf 85766202376220) (lf 99517145063557)) (node (lf 64324987297813) (lf 3391789) (lf 98962489376814) (lf 64324987297813))) (node (node (lf 9597722763) (lf 100344827939107644646129676) (lf 85768349966364) (lf 78068547059726)) (node (lf 119309428007061) (lf 8389369885) (lf 116553870213136) (lf 119309428007061)) (node (lf 57727112241189) (lf 1103514964915290292) (lf 94562295316510) (lf 57727112241189)) (node (lf 31339772813353) (lf 3375425) (lf 954862082686779444) (lf 31339772813353))) (node (node (lf 25840603766799) (lf 8117540287063797563540) (lf 4496818222) (lf 828753594659684384)) (node (lf 120956816359564) (lf 7315693605) (lf 83569326407704) (lf 120956816359564)) (node (lf 7181033515) (lf 139104597410012) (lf 6443040798) (lf 7181033515)) (node (lf 12416614568) (lf 3490135) (lf 6443073600) (lf 12416614568))))) (node (node (node (node (lf 1106053) (lf 417835) (lf 3375457) (lf 1135024762163740736)) (node (lf 26939175854089) (lf 12617996333166656897046) (lf 6442999862) (lf 108856349163552)) (node (lf 18144022470673) (lf 15906676933) (lf 83569326538776) (lf 18144022470673)) (node (lf 11611177100) (lf 3293443) (lf 117654187327518) (lf 11611177100))) (node (node (lf 10000343173) (lf 680003) (lf 3473789) (lf 891820486613844036)) (node (lf 99516071190675) (lf 6510288921) (lf 138549404860512) (lf 882806686598234160)) (node (lf 53330676293657) (lf 15839617226) (lf 85764994220060) (lf 53330676293657)) (node (lf 35737416622125) (lf 3408159) (lf 810742497369554988) (lf 35737416622125))) (node (node (lf 10134610055) (lf 40136939708425) (lf 954846689523949592) (lf 1044912086343483404)) (node (lf 47832447049751) (lf 14765670602) (lf 92365419511824) (lf 47832447049751)) (node (lf 8412526037914533249156) (lf 2007157) (lf 85768350007324) (lf 8412526037914533249156)) (node (lf 134702591025301) (lf 3424565) (lf 117653516058670) (lf 134702591025301))) (node (node (lf 42333143965709) (lf 5839167571) (lf 10939269150) (lf 78072707809294)) (node (lf 237595) (lf 6510338079) (lf 116553870311440) (lf 237595)) (node (lf 89464347826477860678565896) (lf 958553) (lf 98960341893150) (lf 89464347826477860678565896)) (node (lf 4362543159) (lf 3342663) (lf 5100798006) (lf 4362543159)))) (node (node (node (lf 1138823) (lf 4362575901) (lf 3309923) (lf 116554675683404)) (node (lf 10035172900632860393480) (lf 14430036119) (lf 6442999872) (lf 882806686598234144)) (node (lf 35736342749209) (lf 15369543845) (lf 810731502253277208) (lf 35736342749209)) (node (lf 26941189349415) (lf 3547567) (lf 774711501327269928) (lf 26941189349415))) (node (node (lf 11074117765) (lf 1728707) (lf 10939121680) (lf 639585916024897544)) (node (lf 117108525703317) (lf 119311374647448) (lf 83569326358544) (lf 1099005860212703280)) (node (lf 1351843) (lf 13429788191944845590572) (lf 756690505747988508) (lf 1351843)) (node (lf 35737416622097) (lf 3178789) (lf 94564442964012) (lf 35737416622097))) (node (node (lf 22541666230281) (lf 12101532535098123517960) (lf 89620666892316) (lf 1044912086343614476)) (node (lf 117657945956498) (lf 8389402717) (lf 4295344144) (lf 117657945956498)) (node (lf 30239724199943) (lf 139104664576213) (lf 1134992876326453276) (lf 30239724199943)) (node (lf 31339772698647) (lf 3424567) (lf 117654187327534) (lf 31339772698647))) (node (node (lf 95118293049477) (lf 102762974726248130400632900) (lf 116553870237726) (lf 828743699054985236)) (node (lf 85837127663781805736280076) (lf 1892581) (lf 138546787385360) (lf 85837127663781805736280076)) (node (lf 128104447385737) (lf 1007731) (lf 6442893342) (lf 128104447385737)) (node (lf 35737953542169) (lf 3375445) (lf 117654187327542) (lf 35737953542169)))) (node (node (node (lf 1204363) (lf 4094009373) (lf 3285391) (lf 1135023662652194900)) (node (lf 115458788458643) (lf 5973401685) (lf 6443040835) (lf 1062950674377408544)) (node (lf 53330676293663) (lf 1908967) (lf 963853888912883736) (lf 53330676293663)) (node (lf 61026184060943) (lf 3424537) (lf 92365419626536) (lf 61026184060943))) (node (node (lf 13221798021) (lf 1026937276495052932) (lf 10939531280) (lf 1098953083653980168)) (node (lf 117110136348821) (lf 778323) (lf 94560953024528) (lf 117110136348821)) (node (lf 88255274414894044026257412) (lf 15906676909) (lf 85768349794332) (lf 88255274414894044026257412)) (node (lf 35737416572945) (lf 3375401) (lf 963864884700430380) (lf 35737416572945))) (node (node (lf 92368171745412) (lf 59928551661581) (lf 85766403784732) (lf 675618011578810382)) (node (lf 101715094462613) (lf 6241820701) (lf 4295409680) (lf 101715094462613)) (node (lf 126455112851618) (lf 139104664330421) (lf 92362600939550) (lf 126455112851618)) (node (lf 1396146674501828630) (lf 3391803) (lf 98961147297844) (lf 1396146674501828630))) (node (node (lf 94568470126730) (lf 134704738771093) (lf 94564442988588) (lf 90163174998048)) (node (lf 120956816359564) (lf 1990891) (lf 702645111196188696) (lf 120956816359564)) (node (lf 1044936279962452104) (lf 16980541676) (lf 117653516058654) (lf 1044936279962452104)) (node (lf 4362543145) (lf 3359063) (lf 6443040832) (lf 4362543145)))) (node (node (node (lf 2483101701) (lf 11806208974138999439392) (lf 3449251) (lf 8254783520)) (node (lf 46732801155093) (lf 6510288981) (lf 963886874261880899) (lf 1044942872669356064)) (node (lf 53328528777233) (lf 7047028777) (lf 83569326751768) (lf 53328528777233)) (node (lf 11142049619144025096206) (lf 3473693) (lf 1134999473396383784) (lf 11142049619144025096206))) (node (node (lf 9597689991) (lf 12027736550504384708614) (lf 83567380250648) (lf 747674506507845644)) (node (lf 30238650343447) (lf 104576584825608356753915930) (lf 6442696720) (lf 30238650343447)) (node (lf 125906229502117) (lf 1933544) (lf 85768349859868) (lf 125906229502117)) (node (lf 93091568025198314593337380) (lf 3440941) (lf 4295409710) (lf 93091568025198314593337380))) (node (node (lf 13624254603) (lf 1663175) (lf 107212853477404) (lf 828740400520101902)) (node (lf 119309428007049) (lf 16980353237) (lf 117653516058640) (lf 119309428007049)) (node (lf 57727112241161) (lf 1135041811574325428) (lf 94564442800158) (lf 57727112241161)) (node (lf 31339772813337) (lf 3408193) (lf 98962489573428) (lf 31339772813337))) (node (node (lf 9597698182) (lf 9003002018649834406036) (lf 10939367470) (lf 1062940778772611104)) (node (lf 10551681742394114621454) (lf 7852564517) (lf 756688306724732952) (lf 10551681742394114621454)) (node (lf 1417261) (lf 1024097) (lf 116553870311454) (lf 1417261)) (node (lf 12416614552) (lf 3539287) (lf 138546787221568) (lf 12416614552))))) (node (node (node (node (lf 1138821) (lf 11585104750432842235930) (lf 3408225) (lf 138546787385408)) (node (lf 18143082815497) (lf 119311441748167) (lf 116553870237760) (lf 127550328537120)) (node (lf 35736342749213) (lf 15906676901) (lf 810731499434704920) (lf 35736342749213)) (node (lf 15839109284) (lf 3350935) (lf 138546787385374) (lf 15839109284))) (node (node (lf 11074084997) (lf 1614019) (lf 3539325) (lf 630578716770140168)) (node (lf 117108525670547) (lf 5973286937) (lf 138546787385411) (lf 1062950674377408560)) (node (lf 53330676293649) (lf 1941613) (lf 85766202179612) (lf 53330676293649)) (node (lf 26941189365777) (lf 3440927) (lf 94562295398444) (lf 26941189365777))) (node (node (lf 11208351879) (lf 57729259986953) (lf 963853888912908312) (lf 738667307924226060)) (node (lf 118207768879251) (lf 1810525) (lf 94561087356944) (lf 118207768879251)) (node (lf 8412526040113556504708) (lf 8389566549) (lf 954848888547278876) (lf 8412526040113556504708)) (node (lf 101167217803412) (lf 3473717) (lf 6442975278) (lf 101167217803412))) (node (node (lf 42334217707533) (lf 14430150867) (lf 4496818206) (lf 1098956382188994574)) (node (lf 253979) (lf 6376054815) (lf 6443073552) (lf 253979)) (node (lf 101716168335497) (lf 860249) (lf 98962489376798) (lf 101716168335497)) (node (lf 3825655849) (lf 3408201) (lf 6442975286) (lf 3825655849)))) (node (node (node (lf 1204359) (lf 4094074925) (lf 3195245) (lf 1135023662652096588)) (node (lf 10035244966473436872716) (lf 972895731106496662) (lf 13087014976) (lf 891813885987192864)) (node (lf 53328528793625) (lf 1892455) (lf 83567179120664) (lf 53328528793625)) (node (lf 26941189349391) (lf 3408145) (lf 92363272077352) (lf 26941189349391))) (node (node (lf 13221601413) (lf 46734412161093) (lf 10939269136) (lf 747672307484590088)) (node (lf 117110136316053) (lf 14564376728) (lf 85763920461840) (lf 9002902921859335503928)) (node (lf 1368227) (lf 16980484331) (lf 7822194192156302082076) (lf 1368227)) (node (lf 35737416605737) (lf 3260709) (lf 1135001672419377196) (lf 35737416605737))) (node (node (lf 40133852274697) (lf 1663051) (lf 774708756574732316) (lf 1098955282677366796)) (node (lf 117657945956486) (lf 6510321693) (lf 6442827792) (lf 117657945956486)) (node (lf 56628540203047) (lf 139104664576181) (lf 954848889352650780) (lf 56628540203047)) (node (lf 30239992635415) (lf 3506487) (lf 138546787385390) (lf 30239992635415))) (node (node (lf 774704907278172292) (lf 102762089264516544363790356) (lf 6442999838) (lf 828744798566613014)) (node (lf 85837127663780156267462668) (lf 1925349) (lf 702645109048705048) (lf 85837127663780156267462668)) (node (lf 128105521160329) (lf 2072701) (lf 4832362526) (lf 128105521160329)) (node (lf 4362543157) (lf 3391829) (lf 138546787385398) (lf 4362543157)))) (node (node (node (lf 1335435) (lf 8389107757) (lf 3342703) (lf 1135024762163822678)) (node (lf 1220629) (lf 6510288983) (lf 116553870311491) (lf 101162452189216)) (node (lf 18143888220177) (lf 15638257831) (lf 83569326686232) (lf 18143888220177)) (node (lf 25841409253391) (lf 3375389) (lf 92365419708456) (lf 25841409253391))) (node (node (lf 4764803079) (lf 1026937276495052932) (lf 6442999824) (lf 1098953083654111240)) (node (lf 6641530511650192507012) (lf 1007711) (lf 3087253520) (lf 6641530511650192507012)) (node (lf 99517413531813) (lf 16980484269) (lf 810733699665920028) (lf 99517413531813)) (node (lf 3691421747) (lf 3424553) (lf 1135001672419639340) (lf 3691421747))) (node (node (lf 92369178402950) (lf 12249052438445024641036) (lf 89620667269148) (lf 738668406630514702)) (node (lf 119307280507017) (lf 8389369933) (lf 6442893328) (lf 119307280507017)) (node (lf 1035920284480454790) (lf 1135041812513980596) (lf 92363272028190) (lf 1035920284480454790)) (node (lf 1515577) (lf 3506491) (lf 98962489475124) (lf 1515577))) (node (node (lf 94568470126724) (lf 134704470204565) (lf 10939187246) (lf 828752495148040224)) (node (lf 14765236372) (lf 8929278100447367282850) (lf 83567178924056) (lf 14765236372)) (node (lf 3154485291) (lf 16980541660) (lf 6442975262) (lf 3154485291)) (node (lf 4362543129) (lf 3408215) (lf 116553870311488) (lf 4362543129)))) (node (node (node (lf 2483134469) (lf 565315) (lf 3187075) (lf 101163324604448)) (node (lf 46732801187861) (lf 5973385289) (lf 116554675683395) (lf 1044943972181000224)) (node (lf 53330676293661) (lf 15638241449) (lf 83569326784536) (lf 53330676293661)) (node (lf 11142328842871013457934) (lf 3490077) (lf 94562295332908) (lf 11142328842871013457934))) (node (node (lf 10134560903) (lf 14430036103) (lf 810731500307120152) (lf 76969035431948)) (node (lf 47830836387863) (lf 1810643) (lf 774711497837576208) (lf 47830836387863)) (node (lf 6641602578041397330052) (lf 13651140117478999998514) (lf 85768349941788) (lf 6641602578041397330052)) (node (lf 93091568025198314593337364) (lf 3457325) (lf 6442893358) (lf 93091568025198314593337364))) (node (node (lf 111060205011083) (lf 1663119) (lf 94568939094046) (lf 882783596853854222)) (node (lf 972861642219094152) (lf 14832803997) (lf 6442975248) (lf 972861642219094152)) (node (lf 57727112224777) (lf 1990871) (lf 4295344158) (lf 57727112224777)) (node (lf 3825655861) (lf 3522881) (lf 954862083492184116) (lf 3825655861))) (node (node (lf 9346855575561) (lf 1761367) (lf 10939531310) (lf 91266847391776)) (node (lf 10551960966121102983190) (lf 16443580645) (lf 774702703086764056) (lf 10551960966121102983190)) (node (lf 90671650296583557193433100) (lf 1024065) (lf 6443073566) (lf 90671650296583557193433100)) (node (lf 101716906541208) (lf 3359067) (lf 963886874261880896) (lf 101716906541208))))) (node (node (node (node (lf 1204357) (lf 4362575925) (lf 3473761) (lf 116554675683400)) (node (lf 26939175837705) (lf 14564384967) (lf 117653516083264) (lf 7382368288)) (node (lf 53328528793629) (lf 16443547845) (lf 810731500105793560) (lf 53328528793629)) (node (lf 129753983254668) (lf 3449251) (lf 774711497971826728) (lf 129753983254668))) (node (node (lf 13221568645) (lf 1630403) (lf 3383707) (lf 630578717843881992)) (node (lf 86321931657349) (lf 119311441764505) (lf 83564897173520) (lf 1098979471933243440)) (node (lf 303139) (lf 68726792429613) (lf 85767007485980) (lf 303139)) (node (lf 35737416622121) (lf 3473695) (lf 954857684640202796) (lf 35737416622121))) (node (node (lf 11208417415) (lf 57730333745221) (lf 83569326710808) (lf 747674507178983436)) (node (lf 118207768879239) (lf 6510321749) (lf 94562295316496) (lf 118207768879239)) (node (lf 1368103) (lf 8389566517) (lf 963856087936237596) (lf 1368103)) (node (lf 134152768102564) (lf 3359031) (lf 138546787123246) (lf 134152768102564))) (node (node (lf 42334217805837) (lf 14430134419) (lf 10939367454) (lf 9002839848374808018958)) (node (lf 1286173) (lf 12986944728738600517664) (lf 116554675683344) (lf 1286173)) (node (lf 128105521160359) (lf 729145) (lf 4295409694) (lf 128105521160359)) (node (lf 3825655833) (lf 3375437) (lf 138546787123254) (lf 3825655833)))) (node (node (node (lf 1335431) (lf 4094074909) (lf 3162479) (lf 117654187327564)) (node (lf 1543675923) (lf 1777753) (lf 138549404860480) (lf 972878680487821344)) (node (lf 35736342749201) (lf 7449927751) (lf 83569326604312) (lf 35736342749201)) (node (lf 26941189316623) (lf 3457297) (lf 92365419561000) (lf 26941189316623))) (node (node (lf 11074183301) (lf 116561454579844) (lf 4496818192) (lf 74770012176392)) (node (lf 99516339626117) (lf 14564360344) (lf 85766202163216) (lf 9002983986652628320312)) (node (lf 29140078370853) (lf 15906726061) (lf 774704904257503260) (lf 29140078370853)) (node (lf 26941055115281) (lf 3326245) (lf 94564443062316) (lf 26941055115281))) (node (node (lf 40134926016521) (lf 1925323) (lf 89620667023388) (lf 7969822179145682452492)) (node (lf 1253401) (lf 6241820749) (lf 98960341893136) (lf 1253401)) (node (lf 88859811084653856798556166) (lf 139104664461525) (lf 963856088607408156) (lf 88859811084653856798556166)) (node (lf 11437233557518980268054) (lf 3522871) (lf 98960341909556) (lf 11437233557518980268054))) (node (node (lf 85771370446980) (lf 102762974726248130400632852) (lf 94568939110444) (lf 972859988789952534)) (node (lf 121506572181645) (lf 1990885) (lf 702645109585575960) (lf 121506572181645)) (node (lf 828755251310133384) (lf 114852565098911132447113276) (lf 5100797982) (lf 828755251310133384)) (node (lf 3825639465) (lf 3424597) (lf 116553870278720) (lf 3825639465)))) (node (node (node (lf 1597579) (lf 8389107741) (lf 3482023) (lf 76967961649164)) (node (lf 29139004497941) (lf 53332287348761) (lf 6443073603) (lf 1098979471933243424)) (node (lf 53328528777241) (lf 1892551) (lf 1134990677303099416) (lf 53328528777241)) (node (lf 61026049810471) (lf 3391773) (lf 92365419773992) (lf 61026049810471))) (node (node (lf 2617368583) (lf 1630279) (lf 138546787147792) (lf 9002839845076273135624)) (node (lf 7822230220957885309074) (lf 680011) (lf 4295213072) (lf 7822230220957885309074)) (node (lf 125905692598437) (lf 201218077835366) (lf 810733701276532764) (lf 125905692598437)) (node (lf 1482805) (lf 3375405) (lf 98960341893166) (lf 1482805))) (node (node (lf 92369178402948) (lf 12249124504285601153036) (lf 89620667432988) (lf 747675606019473422)) (node (lf 119307280490633) (lf 6241755165) (lf 4832362512) (lf 119307280490633)) (node (lf 1384489) (lf 1135041812513849524) (lf 94561087356958) (lf 1384489)) (node (lf 35737953558581) (lf 3350935) (lf 1135006070465888308) (lf 35737953558581))) (node (node (lf 1171471) (lf 9003002018649834406084) (lf 10939269166) (lf 91262686642208)) (node (lf 14765236364) (lf 1876069) (lf 83567984230424) (lf 14765236364)) (node (lf 3154468875) (lf 16980476124) (lf 138546787123230) (lf 3154468875)) (node (lf 101716973658265) (lf 3424599) (lf 117653516156992) (lf 101716973658265)))) (node (node (node (lf 2483200005) (lf 581699) (lf 3219847) (lf 107760394469408)) (node (lf 83418980840614172431630340) (lf 5973385241) (lf 1135023662652096579) (lf 828753594659766310)) (node (lf 35736342700049) (lf 7449976939) (lf 954846690329395224) (lf 35736342700049)) (node (lf 11142328842871013425166) (lf 3522845) (lf 94564442816556) (lf 11142328842871013425166))) (node (node (lf 11208302727) (lf 1035945575395639430) (lf 83567380447256) (lf 828739301008474124)) (node (lf 47832447000599) (lf 1810635) (lf 92362064068624) (lf 47832447000599)) (node (lf 8412526040113757855906) (lf 2007283) (lf 1134992876326354972) (lf 8412526040113757855906)) (node (lf 101716973625493) (lf 3359023) (lf 5100797998) (lf 101716973625493))) (node (node (lf 1155085) (lf 1630351) (lf 10939121694) (lf 891790796242812942)) (node (lf 972878684850667656) (lf 16980353181) (lf 138546787123216) (lf 972878684850667656)) (node (lf 57728185999369) (lf 1892567) (lf 6442827806) (lf 57728185999369)) (node (lf 35737953558569) (lf 3547567) (lf 963869282746941492) (lf 35737953558569))) (node (node (lf 26939175854093) (lf 12617996333166656897094) (lf 6442999854) (lf 101158828245024)) (node (lf 10551960966121102983182) (lf 15638241445) (lf 774702705234247704) (lf 10551960966121102983182)) (node (lf 90673421238059478307651596) (lf 8389402689) (lf 963886874261880862) (lf 90673421238059478307651596)) (node (lf 499763) (lf 3391835) (lf 116554675683392) (lf 499763))))))
set_option maxRecDepth 524288 in
private def p11665 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x82c38085e907360e5c031838f07b6086c381808c8e2306ac2c786f50e221732389c1e30cfd1c4609a833503091c3e38583db072e0f6430e86950e1e01d403987090daa18fa387c3c70aa217342c2820b032e1c3603c81cc8e17086c377820b0a5d1c26105854d05321bb42d7470784160a62205c59b029217320e6c0e50d6e0efc0e683d0874f14a403c8532865301e42ad85290afa0ca4383438987120e9a101c3c7077e05240ef840a819b0a9c13280cc82c7013c18d8162832f080c0cb81d08dd301e4374470780c20b6435a870580da0e6a381c1e30b7a01e42b5440b8816080c0cd47018a760a642f443cb89f2000c1e5450f83ea078c28744ff89fe1bfe0fa863e8dfb07cc0fa84fa8df707d4281469f8292077c34f43cd87fe17fa1dbc1a502ea08541b4832900ca08e41db86b7077e15d40728079079a17940e6c19b039a03ea014c0f5005203da37ac1ab0362167a014c02900e1195607b80f500520f2a305c5c50b2a06a432c85950b8a179426b815d829206a433b41598caa19840ae81590c561bd432b418389f2060a2a6c54d0532182a207c40f066d1ae635c821a8df300b411a458f836606ac2c746f78c5e19dc37ac03f02a102ce05980f884730ca411c46f386fa1752374c2e501fd1b7e03c80bb01f515e606182e501f90b6616c86de847301940bf4035806a08e21b5c2650af10cf61b5833c85af084c16b45ef842e17ba174c21505d10ffe16e83fe85af0b5c37446f185ae107c37446e781ee1b9c03840b1816203e2377c2090362086a376c2d30dbd0a6616b82988d9f1b3c07e460985ca02f407e45ef85b203aa14cc06301d506e614d85ee83030a9415182990c11050601583050302050204fc2fb0372027a11cc24304711bae010805280eb0b6c03a4451824a1142374c06701d509de181830104ed1b9e36380290db51b96198832d05e90d661a6835105e90bc617882eb06b11b8e166811b0dbd15e615385788dc301dc13046df8426018407546dd895e041c25b445182360444292441b88a2046c216433388360cca36dc2df01e91ad610481a30d691b6616f83748daf0b7c1bb46d385be1af2365c0ab01e51ad60ba817e8af302ac13c44e18632054a26bc04502a10176128805c897302a407843c9840a0f240e741bb836a07740dd442786120c141bc4333866615b2174c32905aa04ca000c00105d10cce2bc812509710cbe199832f05e9108e09a81c4884304841d24231860e08c220dc41b09ae04442f9441b8226043c2704419873e0fc20e3c135038d105e132828c881705240e84409866a0dda200c34106b10ffe05980f487fb06d41e840ed813a03b21f4c31502a50bfe17f813e87bf019403c81a501fe1b4c1ebc38f074d0f361e883b702fd0e461e6828285e7000c0a142ed87ea09fa117c02d045d0a1617982ed06b1096e12d82850585027e04f813084eb00c413a409f8722027a1eac3090285024e0628092875b0994161430b8616050a012c02502790e461c883ac86b70f240e9427584ea0d6a1b7c2130d6903a607180e881f7039407d40ff81ca03fa099c36906dd049e09381328263049c09840eb81c603aa076c0e301d90406072810081fb039407e423b843e08ea1e7c3df079d0ea61ef83a8873f0f7c1cf4001880200021c7c417071d0f0e20d83c2876b106c1da438388420e0a102c42104090f4e21083e88577109c15d43c7884e0f1a19ec41906790ba620582e885770ff415d438387fe0aea102c3d3040900061c1800086af089c1ab4225844a1b2a0a9c12d02a505160958144828704ac0a1413f825604fa0a0c12b028105460968150845f0894117423f844e08fa09ec12b027908c61128230875f08941d7439d873a081420483d487630f5c1d843ed88420fb220fc6c50435053e0948199029d103620f840c87a3109c1e8820481e70b7407943dd844a00b4118428985120b0a0aac12d02a909c61cb83a284670c1c138823286b708941ee4357862e010411f40cd81560b7413d40cb819a003406542ef86b60bbc1ab43bd884601b620b83bc80b301640364355867e0c1c1aa46d58a5e1b36032854889f3016403d43cb80b201c2090c41b0795047e084811f024a044427a411f821213e4087851482130424090811f0ae913b636681250242046c276441d80b201ba11cc21f04710fbe20d83ee84670894013823287c310741f0434186820b0a03ac35306e901ce039800500e91b4e088808c8da3039405d80fc869f0d3c1a582f48d9f0a0c1c3c38707491b3636684f302321452366c115023e14f205cc24f064502de1ba8377067e0c0417a4057816e001c05c405580ae000c02a46cb806208ba341c05b00e10e4e20d839284e709cc1554235844a08d2207c41d081d0ebe185803304610e161c283ae87431a0c1d046b381220322341c4270805029605880a50031104e16e86b287f3196412f86828723104c1c843f3884e0fca1fbc39708090ee621083b8870f0e1c1fb43cd87f210241e646c98786106c1cc46c785be03da1c4c389071e0232362c3db072f10841cb46c383f619fa0c1c135030508ae114822b05851b06149826304dd1afe07182d901d11af605480f48d7706d40e943dd860e08ca1c5c38b07b90efe21383be8d730f6435bc42707411ad6071806101d602341c6c39708420e32359c0ab01e9) (ReplayFast.packedGroup 6 0x131a0e2c0e50389040617280c30201071e16d834f06e903ae1a480ea838b1adc1e383d101f606540e741c3821e15920cbc2df016d04d60cb81350bc1065e1a3819683830b741b54043801a010a025c04b0b2616440eb85948287115c08c848880fb18f4317807d0cb1004e1ea8143060a0dca006c013001a01ea0dfc537023217520adc6470c4e056c325419f8aa20464302419d836a0162076c20f01d9066e097859481db0b4c0764199833204640878528833314f4081857481630b7403580b0832f0d142ee418b836a03aa0b2c2070379057610382090b45056616e83ac829b062c0e7414b82ea08341024133842204ca0a0c0970cd503ae10780eb0121003e00a800f00f504e612f868c826b0d2430940d1826a03442ea413583da07742f2413180c618fa003c013000e01ba075c09d008903a61dc815881a3078c2e840af83da086a048c20f05a60274074403380660c2a02cc0c305ca074c21080fc8097012c2e881e90bc9012e0ec81df0ba9011636481bc80130054004806e806b002c0018070803b00d400e403b80760a9414f86068077147c14e851a806b143c1f4401d8a1e179200dc091008a006c02c80d101e202bc0df81c307fe03ac02381b7009618f4344867302ae0bec00e81c102620eac1f08687007618bc03e83f9061e00d41128680807705940af803b00a1016602280d1008e0162068c045008e07041e58659070a0df4068404b874e08ac02584fa8123011400d8047012201cc02cc63d00b214bc03185ae81d7006c07581f702b9016603086cc8037006c0758045008e143c33f401b826a006c36b832d0db20d441a6807505be011424684890bfe0bd42ba835f00b2179430080a90526030c06582730cdd016607c83cb00b20c5c0e2826102721a0a09ac135061a03ac02281cd02820e14290861100ca07d432d83cb0c7d05061be81358c0a01142d585c5076e17e2093c3d307da095415b826a808f1bd402385c4819306642fc40598282071200dc045003614f407584f30a5e01cc2a480650dfd011e0d581a50b55006e023801b024e01d41b9832501920162023c04500e6011a064c21300c206940ba81350e0a05fa00dc01b032d00060a6814b0001010e02180c882fb05d40be4127808a049c29e80eb0dea13cc0cd836d03ea1c3c29d419b824e065e29e837d0aa1049e00d8353008a01cc0238059042601840d28175026a0e6c1cb806d07b605fc192812701d6065a093c377058a0694068836e80b3011403985ab0b5e03ac03184fe808f01142e2859f01d6018437d863e8037067c0e08045038e07340308047003614840fa8604803701140e381b70035011e31f865b09f2000c02c401b82ea0694030821305b2011c1ca839b04560efc036819d033605fc0be831f06220c9c00d8127066d073602285ab06fa16d20e3c0790aea0ca42c241c1861a17120cfc04501d618142e285ab06d2085416c81a502ea0e540688575039a17920ccc21505d20ef411c413584261bb42a6408d84c60a4c061828281130f4c1c78257011a09343704045808a0cd404481350309065e287821a8307098c0b7c2e50d9d058627c80030839024636d81c30db10226022833501120244022415d8b8a182c068c0790ae90226056867f011203ac37e4089815a16542e285e501120572056c58f0b2a06a42e2409186e607040c24053842e0a62022c2010b8a15d42f2804503aa17cc02981f70a2a1b7c05d80d080a708042ca82010b8a17940a48199035201142f981d50aea01e418d816107660efc1e3819f032e066a022c2010b8a15d403c85e500a6138409a81c7038a0d0c05685150176011435981e70cd9014e10085c50aea01e42f28053026a071c0e28343015a145405d813502de060c0488652815b08041e080ad01520e342ff853d073e0b4410b842502660c940c24053840217142f28595029206642ba80790c5a014c32b438d812a02a429e8315842e1afa05cc32f01720bd20c1c03b0305066602785f281a30e9402682a5072603420afc6770cb206643434147857e0982048c091007a0322044c14702a61bdc18a815f0d090086010805080a700ec029800500f5011e2f7838d0111011602280470ca50fa60f385148783080430243a780aa18ba1c2c0790b0908061be80eb0a4207d42e681ab0bda0e1410d81ff040214841d281210b0a02ec0e9438587b21adc10040b385ba02ca025c04b009a165a186c37d0b9908ae025804f0a35080629085cd0b0a1b7c2f64091812207120acc32502fd049e0988385082903ae07580a906fa1b6c2f685cd03c606ac2c281590b6a08240ba86ef024e0f620acc5ed03c617340d5858500f205640fb80a9040105660ac85cc840317b40f185cd038a04d40acc40b0b361c0c10d820103fe066c1e0812103a1049e35b8079039a0ad407f40b7845602da075c70103ee07541be858f01d61c2c1ec83db072e186c093807500e61c2436a863c824f17b42a885cd0b6a161410581750e1903ae1be870103ee05ec2c781d5036e1c4419a837706e60b140e081c301d6116c22b852b0a7614cc1d3814902b2135c33d86710cd202e417c801f0cfa0d64093831f061a103c1d5415982b20fa432b40eb8416086c1ed839701d6017c0c447118b1e17b42a885cd0b36082c2c2821b00f21c0e10183d88e030df438887130a76)) (q (ReplayFast.packedGroup 6 0x1294245835301e6120207ec10500b103ce03b84a1006211b42418105031501de03b849d091602e40f384a50916120c1ae835f00620644037837300120d0c1a8800b090102e6018810508d901de1ae835f03ce129416d819106e201bc0af4031806202e403b849d053a124a03bc03108b2104c01880b9088e0a94249403181e602e41bd81cf040605cc0e582df033a044c17180fd006208441608289043a088c10f82210c42188c1c183a301fe01dc0ea421182e60b7c161824f06be02da104c23d0519080e14d849e839f02e41bd84130546112414a81cf0889072e14d846a833b0a6c2424173852a0a6c24d40b981e602e40ce81cb094a1284236848b02e6043c21a417389160874111830b039e05cc23986d9093a11fc10483430906068c13581e307e20e2c10d41cb8702067424881cb039203ca0e7c6d70db20cb41af815e839702e41c08486833b0dec0f340f381e6114a05cc0b908a602e4079c38108b102e605c819d039610d4079841302e503ce245849701e61b6c0558031039e039423641cf839e0b9423641cf843a088c11082bb046a187a079c2df043a08841f383eb039e084407941cf843a088c04a80ab04da12720e5c0b9033a073c36d81cb05c2067410e8223012a02ac0b98031092a09b41f5821d0446088423480e50222187c15d41cf8172067410e8223043e088416486c700be09541f383f3039d072e1c0842e833b080c12c81cb06fe06740728464833b0b841b4819c84b3079c1014235821e11b2108c05f01f1080e10e8223086e126425282e10592084404a80ab093e09b41f68202842303c425282c905c20874110805f04aa0f4c101c40505ce049424841cb85960b5424b417381fa072c24e40fd858e0b2424a40f3802a096205cc0b90872111c07982c9088103ce22380f306f61122079c447043e088c0e783fb079e0fd41f6821d0db210ec1a1826b088601d421e8211087d02e607980bd01fa02e2079c0b901e603f61c0846481e7087c11182e105020fec1d4810d01f902e623681730915029605280f280630b7c05c836f006209d411a830305b1079e1be848a83970b3c24b419d8446087c0ce82ec83931b6436b8301065a00220b9c2e502e60e1c1744091869202420b9c223043e02f41404137826e0c740b941c7803613aa0cec22104460e0a0aac1e303ce0774283409b86da06dc1a382ef0d2d026604c809b09de027428c409b812e026c2a040998a6a142404c85d882070c041908154801300240814011801200420ccc009038d065e0048196832b0024197419180120d620b2c009069d029600480a482bf002417a40b7801202da0aac0090555006600c800982aa00242198381085905560ce83790911050e17181428253082c0aa4001825200020a8c1a70405050e08883de825b11440cc412b834a0e2203dc07b02be198c0c88656802b0c9436b4009802a0024363839305be09ba007c1d7036a0592004c0090286049420d4009801204ac16980090256003c096863b0c72185c30c8283070a065403c847d08ee113c237847505c61c1c10981cb02a10656141846308be112c22e84610e0e082c0ca821303920e72095c12b066a06221c9c6d700110e3e0d58388871b083c14c438986d601e41c4438588f6119c03c84308307030c0c1437987020df4251436f85be03e21b5c2e3022201fa022c04506290c8e0d581c485070a0c0c7847685a70b4c226806308e10b4e032806108a906761c0837b091d062e0eb819c80df0cb41bb82bf0645002e0eb818a8007002c001806e8423030c0ee86ba83070a4c0c1410386be0d74155409185a6027404840538206014a100c2e304220b9a05cc02d040208d418383788023004405c41c78022071a197c011065d0d6600886e4869f00441ac40a58022029217ac011069d0aae00882f48033004400c4229805a08c2113c0a90845064e03a82aa80f701dc0c9815e802f06bc09786448023089c0088229002e01ec130434d87420b9a194c2df04de1b5a193c33506e509be19a86e68123024420c826e86170cd436b4305836a077402c411b82360b9a17dc123023e12ac26e810b09750bce11581990976137408284b0838b081c0da821b038a0f620aac1190531054613880fc827f054c0a882eb05e504f609e813f00060bac0aa408d85ca0232174c10b0c11084e10986f085af151c148854481470b5c2d240938146024a03fc07901fd01f603e807f0c56021c31c42d985be0de2133c2c9058e17d2049c26701250b4616482c709c50ade16682c9058e151214fc295053615fa0d6c213035a1bc2141c2830856068c2144283836206ac2374273854217c212bc55905ae1492126c2cb059a0b242a54005800a000c03d420186061be20f9c20103e6078c2a9407f810601fc3124211874203f20f4c21103d108e614a829b0bf908ae22886dd023a044c25641cd839a06a2112c2cb059217ea10ac6b70da1064e0c9818f0cf907a62ac855d034a12da0d4c215035207a42c442158b3a16340d784ca839b06cc0e642118422155c0d584b28423068c0d884b4840315540f2856683730a840dc41e98342069426041d985960b24163860c8247047c0ec810d024612da0ecc4a7022612a20eac2c104c107360e684c5035a12fa0d9c1b1035606cc2c341cf85c209fa0e6c1a3034e12f20d4c1a90342) (q (ReplayFast.packedGroup 6 0x14c407585c08093157418285ba805f02c403781b7005e048c11586d9032e104c178402f81620e04017809100ae072403b8267032a06e40a6402f816202f41c0806f036e09f4170804101d201fc04683a3072e04040178305013100be16d802f01560dbc02f812b00a207340248170820309f411c8267029903a6170856f03d2156414a82c9041a05d4032817f05ce149420280e90dad01061938335067e01041b040b1820a040408880b082030414058818d07020404008814b028602fa080c0310202053415882cb03aa05ba092c2070435044e09281130222132a092c4b5024a15720cac5670a4a03ac2b8405780ae144c0ca85f683130e040f841078806101435b83970af20262046c507011a1402007c2070d8e1b6c02f8095001d023627e808d0a19040e083810281cb04bc07241178702045a01dc189007502f606780bc839f028c2dc41af836e073a0c7c1b7031d058e17082e30ae503960d781ef02c5023607280c30119074e0638208813302642f1408d836a0b840ee8295011a074c15c839083b301d400482a88207040c37441d58c06030c2f34121852a04820e2c1b7038905fe0bf80f2839f048c0e2c381017a063c27a837b0a2e01d428881830a19063e048811d87020474051818f002200240a581430209063e00480be823b0024058c3810161028e0c7837b0146073c08e8113020e171c3698530823b15742b0811d0389073e0ea81cf031a01d41c085c30b82060c2dd41d5801206320e7c3810ab907163698522831f0e042db418d870207d2051c381014505fe1fb86e282970dec2d64101852a09ca06fc295012102e607280bb017203ec0c7818d079102360da814b06b501b6085821a80b307fc02c402f85be109c0174015811a0e1c080400f801e05d40d183c500da00540bf407780ee037a004c35f001105c605b8319062605c2076c1c50d9203b20e2c09d0692003a03bc2a704ca01da0a8c2cf0d8100a6014811f095504360a883d9034e04320c9c31b009e18a2086c1df043500a628a810d0a3a12ac00d850b0a2a081c28181ed0356086c1ed8397071a00a4279410d86fa148205ec0bd0052071205ec195021a02f209dc3810ba502f60ca80570196071409d8297017a064a0e2c195017d06861c0856e82770e042fb40bf870204ea05ec0bf017a15a2014c2df061601bc01441958702015c0488123052e06840658195032719bc0c981548343015c0488297059202c4082814d03e905560aa81fb0cd9065605f80bd0acd05f60d0817c822f0dec29f407785b609dc03b410d821a13dc08384f0821b045c086852683130a8c150829b0a310536088814c80a30444028416583ee089a0afc0110121054e0eb8322828b075c0e2412b82220e2208dc111071d03fe088812a813f007c04f40f3859a046a004c06f02ca0dcc19880088147048c2df85010aba0b2407985ba80af0e0402b82250246028c05880f306f6179a079c2a301e5015e09180568147015c07f4099814614e2044c4050112101a02bc35d06be01bc0cc819101be065c1b98351060e0bf40aa81fb00ae0abc34586910cd6073c12380988117021c318402f828a00bc015836e80a30dac03c808a80830ddc1b982db05e100f61328027007a0142013c027004609e201ec03d0082105a0a6c2e3069a0daa008c15f0022041419a830b00ee07541c084af09a6136407584ce820b0e04082413b86f617ea058c37b0aed0046058835d06be0654008813b0309037e037800881630e04058832708120b6c14282bf066a1b5c0af81e7001207e4184818902c2000c0dc86eb04c20a2c14380df039d02c60af838103ea05ec0f3835d06be07e40a9819500220bdc058824d029a07cc171836b0d6e100c1b382e6829b1a4c34a8679063e0c4419b8411081a0dec19540b183ce07e40af838103ea0534171807906d61adc20181d904ca0b7405882c30396055412e865a83b307640dc82e683eb0dec2e341f186f6175a0eac32700de0d7c0b241cf83f61a3c0aac1cf02aa07520f3c35f06ba0654008831d067507560fa81ed0a09073e0aa850d03e2173a0e5c1c104620332035c1d5051901a6034806a833b031c146804101b9062e14d857082e70b1c164857a82bf0bcc1c0815f06f60c2c26f415f824a04440a6c37b061615da082c37b09bd03fe1bd85168123024407f8601020a043c2c1410581fe183c0488601020a153c2e58129072e0f6c00d85df040e06ac057410581fe183c300809100620c2c2d980650b960c2c2d9801b0bbe07b437783db0772005435a40ff812203fc08881250ae503fe1c08573029a02442fb80ff0062057c08285a882bf0b8c20482db0b860dac35b840304720b9a0a6c38100620b7c20480910bee16a4082857282430a6c2d84029832e0c5c36386550052016c13041058286170a035c06b003103fe16682c90a8d03ae0da81dd01d500c601880ff0c2900c61be8030820709c4371403186f61802000c0310001022e1eb808a81ff0e0430140f38176080205cc3a3074a0814090814c812313a41c084da80ef0b6c1bb403180ee0e0403b837b0922119423c8031033a0a5416d848706ea0ddc1d6834b06be040a018c03100ee041c17182cd05ce100c35b836b085d01de24580b901e6127403b84a10062088c14984350036024424040f383ce129416d837503ce) (ReplayFast.packedGroup 6 0x31401282ff03260442062c01900ca05ec06281a900e61912033c4b900310186030816300ce031a030c06500c203320a7c311029d00ee157803b0d5d05461be811a828b073c0d5810280c7018c03280dc824b1b4c00c40eb820603640a680eb0285042e056816502ea069c04c40858226021434f815081a31b1409240b38176042c05e814507b20ad410a40a3823e0594085808a8093007406881b7031e05940a6801b03ca037c02482f30166028c0578070831f03440f1817f0036043c095418d819e00720c5c0df023202aa014c37d01b100460088028831300440e3404b8022012a09ac0110269034600880d0803b004400e401b8022006a056c0110159060e00885ea82ff004426a4175802213320b9c0110abd05c600885cc82df0044308416d802215420b2c01109b9058e00884e482bf00442de415d802214ea0acc0110ba1054600885e8829b00442f2414b802217b20a4c01109cd050e00885fe82770044300412b802215aa091c0110ac904860088574823b004425d411b8022145208bc0110c09044e00885f8822300442f9410d8022168a083c0110bb5041600884d0820700442ea41018022178207fc0110a4103e600884c881ef00442ad40f3802216ba078c0110b5503be00884fa81d300442c840e18022162a06fc0110b290376008852e81b3004429e40d38022150a066c0110a9103260088536818f004425840ab802214aa053c0110b31026600884c281170044255408580221722040c0110a6501c600885c480d700442c2405d8cfe022c31f405b802206fa024c011004e04b400d40358022067a013c165011100660088019006a0124044800f0122034402d80a101be009a02dc16d03f100d6044800f0122012401a8011026a0bbc05086350d1202fc04280810cca0f2c3264027826a0bbc3534019801e0244055801901b6016c16e80cd04ca0704013823080b70044024813505de02ac00c80db0112028435483650d5500d606686cb0452070200cc00f0122032404c80890156031c05380d3006a03dc15e828d03a6006412f805c806b03bc01a84f900e201ac02d8288818f003c04880dd01ea03c4063828b09f2051a064c0890156003c04880d9050e03d407883cb028d02ae00780910156032406fc2dd04ca0a9c01381ca81930044024813505de022406880a10d4d02ae024800f012202ac1538011026a0bbc06886b10d2e18dc05f8333048a0204356825f0ccd02ae008804901c202ac06882ef026a1ac41b286ae818b00442d5819b0ba9028605080478022011a061c01102b9028600884dd0992068c26640998142031406e40898022003c0488413061604d417780bf018602c4044810f0131030e00885e50b8a03440f384e103f216540a486a0817f004426e837d09d502660f3809881630044186409980f20df400885e10bda166c103810c811300441be858480b300442f283050ae900560088585038e0264051400f8022003c00a81cf099a157c008801b021e171200ac00f00b202241be80148113004405880598022028c02c80890022006c08786d30b09022636984ea80b3004426885d10aca0344044805900ad02c605880b3017e006c08784130b0102fe00883ff09cd02ce00883cc8163004437940af802216ac26e81a502ea0d1406440a38022181436985d48133043c275408d8022006c25d818309a900560088014811300440e184d0801f003c1be80110112104c2ff40898022171400ac4dd0aea01e400a85e4801f023400780890022157c08783050b790236008800f0999015e0d5810f0d721ba2007c0110112081c00784eb0b0a06ac046400f8112003c00880990616156c2be86d90dae01941a183250d6a0eec1f7801108261b6c02b8580813306ac103808c801f022418580110db20d0c264800f09a9023608786e90d6e0f6405740898022181436c86d7060206dc363832900b6104c16f840080af02540a84051802213aa017c159012100461c080b1002200bc2b181af00a21b4c1154051805e028c00885630162002404880750ae2098c25b81a102e6058c0c582e70132100c20283f304fe08dc028830b0dae15640f4832500ca0222028c011096e00bc2b180750ae2149412b8063064e0d0c093822d0ad90046017805700a200442048091058a028c046805700a21024162830b0456004404880df01d2030c100405180ae00bc05180b3017e01d4004818f035e0144054836f00be044407f811b0b4e060c2d24051856e0dac35b840302220b8c02882e70206048205fc02f014602cc05f8143005e04ea05fc02f07021682059c057016600240c781af01be02cc03a82d10da602fa074c38109a502fe171822b05ce0e0408340b3805e0e04267405780ae00bc051810502be03a405f4057820a00bc051836b0d6e100c0c4811d022207141718057022e02a4079805f016603e416282e7017e050c09040f3820a03fc08d814a80af041401780a306d61adc2018189031e0b8c02b40e98592023205ec1d7024902661ca83970d6e10141b5829f05cd023614a814c80af0a540794051856e053414882d7028614b2017c0b1036e00bc091822b00931b1c194841305be1b6436b805b05e20d040c8402f870200bc25b84d3016201bc182809103920d7c257819901d61362017c381016200bc08985bb0092024402b81c900ee)))) (q (q (ReplayFast.packedGroup 5 0x4d40968696806b0134015401f822a006c073801f0246006c0818049039e051403c806d07b21adc07d80bb02b100ce1b680048013002405f402b804a0442013c1e7012100961be8004802f0ab40c0868e80270df4038400d841e0112004c36d0011002e08f801a800b0014008800b001a007401a80170112007c0858012803f007c081820b0191007e103820f01b1004e005800d003a005c01a80890026012c07480a7031602ac06f80d10531004e00e800b001a00d40258017066a004c0c3801f006604fc0fc86a50d46094c0424013866a06140158012803f07e43244017806a011c00c804b0086009c0208073003e014400b802505fe04f40ad405181e203cc06e81290232107a023c03501c2016c0534041820e016c086403580361b4c0964027818603641078102803b0034005801d001a002c00d8019006a011c013403583ce010200ec12502590036005800501fe045c00681010312043c035400d822e06dc00c816d006a00340d58170801b052c03280bc80170144004c00501160494005840905b605241938343018e0594004817e801701240bf800b029201d408281b502ca031c03b809101fa0472005c0c702ca05fc006834300130bcc00580090209003607c8165018e01240bf816300e601840768105001a026417981ac801b01240fb865106c607643274005800a0474006800500a60cd436b80cf09da006c00e81fb0cfe04840d5817280a7001406780f7024204ac08481e10362006c3614043836606a2013c0730c7a007e031806101e500360358005819e028c00280bb001a045c028818903c204040fd861d02a602c2006c0bb019e007c0068164803f01bc051801b02aa032c021835f0516051c05b400d819e00740518175001204140fd81b5040e02cc30e80b8801301d40048149011a0242002c0cf014605340bf814b003607ec0bf801b02b2081c0f580cf02be01e402b865b0306001400681c9016a05040ae4001803e000408982dd02860b1415e811702ca0d14038811f0032019c00780a900be04ec0578093004e01a406f819d051e0444116831b009e049c1f2824a803f000416e811702ca006c0818019023605340ed81fb013500060a6811701b2085c07182c506d20594024807102260484179805300f2006c1ca8399073e040c35b83c7078610940da83fd068e01fc07d81bb026607440de817902ee0acc060801f05f20cf4000406587b60e5c094816e80b7012400c806500b603a408181ad0191019606980190092031406680ab025e0834032817d0101034e1dd83b50092031406680190156039406940cd8362046410940c582f60064039806501be) (ReplayFast.packedGroup 4 0x7400d8019028a003c04a801301b202740a1800506da000402c809104ca09ec013c35504f1003e00e80ad0142003c009c1ab00260012007c01b0032048406c800500e20c541ca86b70dd2009a001c0150036003c002836d000600ac153809106fa00b602c8102805704d402740038216003c00a801b003202840248041000a021c04180030056059c0b48339030e0584022402b80a200ac029802d083900ae32f804b0cc1000e041801500360064007804704be01f4330802b0cba0f7411782eb054e000c11f40478216003c00a80a100920104002816704be011603d8012808304dc318805d0106196c1ee868b008e04e200ac12d002a006200ec01d025a02a400c400f801e042a00ec12d0432006435e86db0001003e00e8091001e0bcc0248044803b0a9c024801d002a010200ec36d0039010600c80db05de0102022c0db01ae19ac06a866d011e033c154826902ae0d5c34680450d2205ac1898675013e1a5c19f8360808b011434582330d2e027c1d7867480a7014c34d80470d39014e025802b0d310146320804b0c850136026803501dd013e177863280570924015404d809e00aa025c2450055011e121802a808b09040154037806e053a019c00b0011006e00d8008802b010c05480f5006606dc000837d0029010e096801a8083)) (q (ReplayFast.packedGroup 3 0x19e401f80210149001e0008015001601240fe8028800b000400a800b0022012401a81fb0c61000e000800b03f60004008801f002a01243358003004600d4318400380920054000800b0022007c33580b5003a005402480070262004a000c01b00020ffc00740018006012400d8019003a00940818015000a0534016836d068e06d401880010d12003413282a7012a009a00ac009025a005400c82fa80370014015801b002b002400a80328037006c015c02b02a200641be82f301d500ae1b6813505de063406781fb007500a60048055009a18c200fc01d012e007a00ec0290009004e0128112801f010c00440038006) (q (ReplayFast.packedGroup 1 0x440248017000a006c00182dd000200f4024800702ae00140018001002a006c13e82dd005e096c128825d0d1a1a5432d830f007208ec1f183b1006e) (ReplayFast.packedGroup 0 0x240018001001607ea001c001002a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11665 : (runProg 5 (evenMask 217) (s11665,get4 s11665 0) p11665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  intro h60 h64 h80 h88 h103 h104 h120 h124 h127
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u103 Z2059 103) 104) 120)
  have u100 := (R u120 (R u104 (R u103 Z2062 103) 104) 120)
  have u112 := (R u120 (R u104 (R u103 Z2064 103) 104) 120)
  have u72 := (R u120 (R u104 (R u103 Z2066 103) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u119 := (R u127 (R u120 (R u103 Z2821 103) 120) 127)
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u123 := (R (R u127 (R (R (R Z3258 u111 111) u119 119) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3261 u111 111) u119 119) u125 125) 127) u128 128)
  have u94 := (R u95 (R u93 Z1484 93) 95)
  have u89 := (R u95 (R u93 Z1489 93) 95)
  have u85 := (R u95 (R u93 Z1490 93) 95)
  have u77 := (R u95 (R u93 Z1491 93) 95)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u127 (R u95 (R u93 Z1583 93) 95) 127)
  have u91 := (R u127 (R u95 (R u93 Z1592 93) 95) 127)
  have u87 := (R u127 (R u95 (R u93 Z1594 93) 95) 127)
  have u79 := (R u127 (R u95 (R u93 Z1595 93) 95) 127)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s11665 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u29 Z1470 29),Z3756,(R (R Z5738 u96 96) u112 112)⟩,⟨Z358,Z2211,(R Z4451 u112 112),(R (R Z7424 u80 80) u88 88)⟩,⟨(R Z750 u31 31),(R u113 Z2553 113),(R (R Z4968 u87 87) u96 96),(R Z750 u31 31)⟩,⟨Z1140,(R u64 (R u60 Z3283 60) 64),(R (R Z5293 u79 79) u112 112),Z1140⟩⟩,⟨⟨(R u65 Z62 65),(R u49 (R u1 Z1678 1) 49),Z3875,Z6533⟩,⟨Z486,(R u60 Z2259 60),(R Z4675 u112 112),Z7585⟩,⟨Z795,(R u113 Z2713 113),(R Z5049 u112 112),Z795⟩,⟨Z1202,Z3460,(R Z5432 u96 96),Z1202⟩⟩,⟨⟨(R u65 Z118 65),Z1821,(R Z4087 u102 102),(R Z6937 u80 80)⟩,⟨Z524,(R u109 Z2322 109),(R (R Z4788 u72 72) u96 96),Z524⟩,⟨Z932,(R u113 Z2927 113),(R Z5150 u100 100),Z932⟩,⟨Z1348,Z3539,(R (R Z5535 u87 87) u96 96),Z1348⟩⟩,⟨⟨Z261,(R (R (R u103 Z2029 103) u111 111) u119 119),(R (R Z4206 u79 79) u91 91),(R Z7076 u80 80)⟩,⟨(R Z617 u80 80),(R u45 Z2383 45),(R (R (R Z4863 u72 72) u100 100) u112 112),(R Z617 u80 80)⟩,⟨Z1014,(R (R u123 (R Z3049 u91 91) 123) u124 124),(R (R Z5233 u79 79) u87 87),Z1014⟩,⟨Z1419,Z3642,(R Z5645 u112 112),Z1419⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u29 Z1502 29),Z3763,(R (R Z5774 u100 100) u112 112)⟩,⟨Z374,(R u123 Z2229 123),(R (R Z4534 u96 96) u112 112),(R (R Z7431 u80 80) u88 88)⟩,⟨Z782,(R u113 Z2557 113),(R Z4981 u100 100),Z782⟩,⟨(R (R Z1146 u85 85) u94 94),Z3335,(R Z5316 u96 96),(R (R Z1146 u85 85) u94 94)⟩⟩,⟨⟨(R u65 Z66 65),(R u113 (R u65 Z1704 65) 113),(R Z3990 u72 72),Z6725⟩,⟨Z497,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R Z4740 u72 72) u96 96),(R Z7670 u88 88)⟩,⟨(R u49 (R u1 Z846 1) 49),Z2754,(R (R Z5068 u79 79) u112 112),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1207,Z3467,(R Z5458 u96 96),Z1207⟩⟩,⟨⟨Z141,Z1834,Z4115,(R Z6971 u88 88)⟩,⟨(R (R Z559 u79 79) u91 91),(R u45 Z2331 45),(R (R Z4808 u72 72) u112 112),(R (R Z559 u79 79) u91 91)⟩,⟨Z941,(R u60 Z2962 60),(R (R Z5160 u102 102) u112 112),Z941⟩,⟨Z1362,Z3574,(R (R (R Z5554 u87 87) u102 102) u112 112),Z1362⟩⟩,⟨⟨Z281,Z2136,(R (R Z4219 u79 79) u102 102),(R Z7189 u80 80)⟩,⟨Z694,(R u49 Z2505 49),(R (R Z4889 u72 72) u112 112),Z694⟩,⟨Z1030,(R u45 (R u29 Z3115 29) 45),(R (R (R Z5249 u79 79) u91 91) u102 102),Z1030⟩,⟨Z1424,Z3672,(R (R (R Z5675 u91 91) u102 102) u112 112),Z1424⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u29 Z1507 29),Z3820,(R (R Z5809 u102 102) u112 112)⟩,⟨(R u65 Z434 65),Z2243,(R Z4547 u96 96),(R Z7438 u80 80)⟩,⟨Z786,(R u49 Z2588 49),(R Z5005 u96 96),Z786⟩,⟨Z1155,Z3417,(R Z5347 u112 112),Z1155⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1761 u100 100) u102 102),(R (R Z4014 u72 72) u102 102),(R Z6782 u80 80)⟩,⟨Z503,(R u45 Z2298 45),(R (R Z4763 u72 72) u112 112),Z7720⟩,⟨Z907,(R u120 Z2771 120),(R (R Z5104 u87 87) u96 96),Z907⟩,⟨Z1215,Z3506,Z5488,Z1215⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R u109 (R u103 Z1912 103) 109),(R Z4146 u96 96),Z6989⟩,⟨Z590,(R u45 Z2335 45),(R (R Z4833 u72 72) u112 112),Z590⟩,⟨(R (R Z983 u87 87) u91 91),Z2990,(R Z5185 u112 112),(R (R Z983 u87 87) u91 91)⟩,⟨(R (R Z1382 u31 31) u59 59),Z3589,(R (R Z5593 u91 91) u112 112),(R (R Z1382 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z2176,(R Z4334 u102 102),(R Z7398 u80 80)⟩,⟨(R (R (R Z718 u77 77) u80 80) u94 94),(R u113 Z2512 113),(R Z4912 u102 102),(R (R (R Z718 u77 77) u80 80) u94 94)⟩,⟨(R Z1038 u88 88),(R (R Z3205 u125 125) u128 128),(R (R Z5261 u79 79) u96 96),(R Z1038 u88 88)⟩,⟨(R u60 Z1429 60),Z3715,(R (R Z5711 u96 96) u100 100),(R u60 Z1429 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z1626 64),Z3841,(R Z6043 u80 80)⟩,⟨Z472,(R u60 Z2252 60),(R Z4615 u102 102),(R Z7444 u80 80)⟩,⟨Z791,(R u123 (R u113 Z2616 113) 123),(R Z5014 u100 100),Z791⟩,⟨Z1167,Z3454,(R (R Z5385 u102 102) u112 112),Z1167⟩⟩,⟨⟨(R u1 Z101 1),(R Z1788 u39 39),Z4051,(R Z6886 u80 80)⟩,⟨Z511,(R u45 Z2307 45),(R (R (R Z4774 u72 72) u79 79) u100 100),Z511⟩,⟨Z923,(R u120 (R u104 Z2878 104) 120),(R (R Z5127 u91 91) u96 96),Z923⟩,⟨Z1327,Z3528,(R (R Z5516 u87 87) u112 112),Z1327⟩⟩,⟨⟨(R u65 Z221 65),Z1949,(R Z4171 u112 112),(R (R Z7070 u80 80) u88 88)⟩,⟨Z607,(R u45 Z2339 45),(R (R Z4852 u72 72) u96 96),Z607⟩,⟨Z993,(R Z2996 u124 124),(R (R Z5211 u79 79) u96 96),Z993⟩,⟨Z1415,Z3614,(R Z5610 u100 100),Z1415⟩⟩,⟨⟨Z308,Z2184,(R (R Z4379 u87 87) u96 96),(R Z7412 u80 80)⟩,⟨(R (R Z722 u77 77) u94 94),(R u49 Z2529 49),(R (R Z4932 u79 79) u112 112),(R (R Z722 u77 77) u94 94)⟩,⟨(R u29 Z1057 29),(R (R Z3209 u94 94) u125 125),(R (R (R Z5272 u79 79) u100 100) u112 112),(R u29 Z1057 29)⟩,⟨(R (R (R Z1461 u91 91) u96 96) u124 124),Z3722,(R (R (R Z5720 u96 96) u102 102) u112 112),(R (R (R Z1461 u91 91) u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u29 Z1477 29),Z3758,(R Z5741 u96 96)⟩,⟨Z359,(R Z2212 u59 59),(R (R Z4495 u91 91) u112 112),(R (R Z7425 u80 80) u88 88)⟩,⟨Z779,(R u113 Z2554 113),(R (R Z4974 u87 87) u112 112),Z779⟩,⟨(R (R (R Z1142 u85 85) u88 88) u94 94),Z3325,(R (R Z5298 u79 79) u112 112),(R (R (R Z1142 u85 85) u88 88) u94 94)⟩⟩,⟨⟨(R u65 Z63 65),(R u49 (R u1 Z1679 1) 49),Z3877,Z6535⟩,⟨Z488,(R u60 Z2261 60),(R Z4702 u112 112),(R Z7633 u88 88)⟩,⟨Z796,(R (R (R Z2731 u85 85) u119 119) u125 125),(R (R Z5059 u79 79) u87 87),Z796⟩,⟨Z1203,Z3462,(R Z5438 u112 112),Z1203⟩⟩,⟨⟨(R u65 Z125 65),Z1822,Z4095,(R Z6940 u80 80)⟩,⟨Z531,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R (R Z4794 u72 72) u112 112),Z531⟩,⟨Z933,Z2946,(R (R Z5152 u100 100) u112 112),Z933⟩,⟨Z1349,Z3566,(R (R Z5536 u87 87) u96 96),Z1349⟩⟩,⟨⟨Z262,(R u45 Z2084 45),(R (R Z4210 u79 79) u96 96),(R (R Z7078 u80 80) u119 119)⟩,⟨(R u45 (R u29 Z628 29) 45),(R u45 Z2386 45),(R (R Z4869 u72 72) u102 102),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1015,(R u64 (R u60 Z3064 60) 64),(R (R Z5236 u79 79) u96 96),Z1015⟩,⟨(R u60 Z1420 60),Z3651,(R (R (R Z5654 u91 91) u96 96) u102 102),(R u60 Z1420 60)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u29 Z1503 29),Z3773,(R (R Z5797 u102 102) u112 112)⟩,⟨(R Z375 u40 40),(R u123 Z2235 123),(R (R Z4535 u96 96) u112 112),(R Z7434 u80 80)⟩,⟨Z783,(R u113 Z2558 113),(R Z4986 u112 112),Z783⟩,⟨Z1149,Z3339,(R Z5322 u112 112),Z1149⟩⟩,⟨⟨(R u65 Z67 65),(R u113 (R u65 Z1705 65) 113),(R (R Z3994 u72 72) u87 87),(R Z6733 u80 80)⟩,⟨Z498,(R (R Z2291 u112 112) u124 124),(R (R Z4746 u72 72) u112 112),(R Z7675 u88 88)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z2756 u56 56),(R Z5083 u112 112),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1209,Z3488,(R (R Z5459 u96 96) u112 112),Z1209⟩⟩,⟨⟨Z158,(R Z1844 u40 40),(R Z4122 u79 79),(R Z6976 u88 88)⟩,⟨(R (R Z561 u79 79) u91 91),(R u45 Z2332 45),(R (R (R Z4815 u72 72) u87 87) u96 96),(R (R Z561 u79 79) u91 91)⟩,⟨Z953,Z2978,(R Z5163 u102 102),Z953⟩,⟨Z1368,Z3575,(R (R Z5572 u87 87) u112 112),Z1368⟩⟩,⟨⟨Z290,Z2157,(R Z4227 u79 79),(R Z7191 u80 80)⟩,⟨Z695,(R u113 Z2506 113),(R (R Z4896 u72 72) u112 112),Z695⟩,⟨Z1031,(R u45 (R u29 Z3124 29) 45),(R (R (R Z5253 u79 79) u91 91) u112 112),Z1031⟩,⟨Z1425,Z3707,(R (R Z5693 u91 91) u112 112),Z1425⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u29 Z1508 29),Z3823,(R Z5845 u112 112)⟩,⟨(R (R Z455 u77 77) u89 89),(R u60 Z2245 60),(R (R Z4571 u100 100) u112 112),(R Z7439 u80 80)⟩,⟨Z787,(R u123 (R u113 Z2603 113) 123),(R Z5006 u96 96),Z787⟩,⟨Z1158,Z3434,(R (R Z5358 u91 91) u112 112),Z1158⟩⟩,⟨⟨(R u65 Z71 65),(R Z1762 u100 100),(R (R Z4030 u72 72) u112 112),(R Z6790 u80 80)⟩,⟨Z504,(R u45 Z2302 45),(R (R Z4769 u72 72) u79 79),Z504⟩,⟨Z908,(R u120 Z2773 120),(R (R Z5110 u87 87) u112 112),Z908⟩,⟨Z1218,Z3508,(R Z5494 u112 112),Z1218⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z1943,(R Z4147 u96 96),(R Z7053 u80 80)⟩,⟨Z594,(R u45 Z2336 45),(R (R (R Z4838 u72 72) u91 91) u96 96),Z594⟩,⟨(R (R Z984 u87 87) u91 91),Z2991,(R (R Z5196 u79 79) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨(R (R Z1383 u31 31) u59 59),Z3591,(R (R Z5599 u96 96) u102 102),(R (R Z1383 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z2178,(R Z4351 u112 112),(R (R Z7399 u80 80) u88 88)⟩,⟨(R (R Z719 u77 77) u80 80),(R u113 Z2515 113),(R Z4916 u112 112),(R (R Z719 u77 77) u80 80)⟩,⟨(R Z1041 u88 88),(R (R (R Z3206 u94 94) u125 125) u128 128),(R (R Z5262 u79 79) u96 96),(R Z1041 u88 88)⟩,⟨(R u60 Z1431 60),Z3716,(R (R (R Z5712 u96 96) u100 100) u112 112),(R u60 Z1431 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1627 u31 31),Z3861,(R (R Z6303 u80 80) u88 88)⟩,⟨Z475,(R u60 Z2254 60),Z4651,(R Z7447 u80 80)⟩,⟨Z792,(R u60 Z2648 60),(R (R Z5016 u100 100) u112 112),Z792⟩,⟨(R Z1169 u31 31),Z3455,(R Z5410 u112 112),(R Z1169 u31 31)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1791 u39 39),(R Z4055 u79 79),(R Z6933 u80 80)⟩,⟨Z518,(R u45 Z2312 45),(R (R (R Z4779 u72 72) u79 79) u112 112),Z518⟩,⟨Z927,(R (R u120 (R (R Z2888 u88 88) u119 119) 120) u128 128),(R (R Z5133 u91 91) u112 112),Z927⟩,⟨Z1329,Z3530,(R (R (R Z5521 u87 87) u91 91) u96 96),Z1329⟩⟩,⟨⟨(R u65 Z227 65),(R u104 (R u103 Z2004 103) 104),(R Z4172 u112 112),(R Z7071 u80 80)⟩,⟨Z611,(R u109 Z2361 109),(R (R Z4853 u72 72) u96 96),Z611⟩,⟨Z999,(R Z2998 u124 124),(R (R Z5217 u79 79) u112 112),Z999⟩,⟨Z1416,Z3615,(R (R Z5620 u102 102) u112 112),Z1416⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z2185,(R (R Z4386 u87 87) u102 102),(R Z7418 u80 80)⟩,⟨(R Z745 u31 31),(R u49 Z2531 49),(R Z4947 u112 112),(R Z745 u31 31)⟩,⟨Z1095,(R u64 (R u60 Z3276 60) 64),(R (R Z5278 u79 79) u102 102),Z1095⟩,⟨(R (R (R Z1462 u91 91) u96 96) u124 124),Z3724,(R (R Z5723 u96 96) u102 102),(R (R (R Z1462 u91 91) u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R u29 Z1483 29) u31 31),Z3759,(R (R Z5745 u96 96) u112 112)⟩,⟨Z364,Z2217,(R Z4527 u96 96),(R (R Z7428 u80 80) u88 88)⟩,⟨Z780,(R u113 Z2555 113),(R Z4979 u91 91),Z780⟩,⟨(R (R (R Z1143 u85 85) u88 88) u94 94),Z3328,(R (R Z5305 u79 79) u112 112),(R (R (R Z1143 u85 85) u88 88) u94 94)⟩⟩,⟨⟨(R u65 Z64 65),(R u113 (R u65 Z1695 65) 113),Z3879,(R Z6716 u80 80)⟩,⟨Z492,(R u60 Z2262 60),(R Z4703 u112 112),(R Z7638 u88 88)⟩,⟨Z797,Z2734,(R (R Z5062 u79 79) u96 96),Z797⟩,⟨Z1204,Z3463,(R (R Z5443 u91 91) u96 96),Z1204⟩⟩,⟨⟨(R u65 Z126 65),Z1828,Z4099,(R Z6947 u88 88)⟩,⟨Z542,Z2329,(R (R Z4799 u72 72) u87 87),Z542⟩,⟨Z934,(R u60 Z2958 60),(R Z5158 u102 102),Z934⟩,⟨(R (R Z1354 u89 89) u94 94),Z3568,(R (R (R Z5537 u87 87) u96 96) u112 112),(R (R Z1354 u89 89) u94 94)⟩⟩,⟨⟨Z263,(R u109 Z2110 109),(R (R Z4211 u79 79) u96 96),(R Z7115 u88 88)⟩,⟨(R u45 (R u29 Z634 29) 45),(R u45 Z2395 45),(R (R (R Z4871 u72 72) u102 102) u112 112),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1023,(R u64 (R u60 Z3069 60) 64),(R (R Z5242 u79 79) u112 112),Z1023⟩,⟨(R u60 Z1422 60),Z3653,(R (R (R Z5658 u91 91) u96 96) u112 112),(R u60 Z1422 60)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u29 Z1505 29),Z3811,(R Z5800 u102 102)⟩,⟨(R Z377 u40 40),(R Z2237 u111 111),(R (R Z4536 u96 96) u112 112),(R Z7435 u80 80)⟩,⟨Z784,Z2575,(R (R Z4991 u91 91) u96 96),Z784⟩,⟨Z1151,Z3393,(R (R Z5329 u87 87) u96 96),Z1151⟩⟩,⟨⟨(R u65 Z68 65),Z1723,(R (R Z4006 u72 72) u96 96),(R Z6780 u80 80)⟩,⟨Z501,(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R Z4751 u72 72) u79 79),Z7702⟩,⟨(R u113 (R u65 Z872 65) 113),(R u120 Z2762 120),Z5095,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1212,Z3493,(R Z5462 u96 96),Z1212⟩⟩,⟨⟨Z159,Z1871,Z4130,(R Z6979 u88 88)⟩,⟨(R (R Z563 u79 79) u91 91),(R u45 Z2333 45),(R (R (R Z4821 u72 72) u87 87) u112 112),(R (R Z563 u79 79) u91 91)⟩,⟨Z954,Z2979,(R Z5173 u112 112),Z954⟩,⟨Z1374,Z3578,(R (R Z5579 u87 87) u112 112),Z1374⟩⟩,⟨⟨(R Z294 u72 72),Z2158,(R (R Z4235 u79 79) u112 112),(R Z7296 u80 80)⟩,⟨Z696,(R u113 Z2507 113),(R Z4910 u96 96),Z696⟩,⟨Z1035,Z3158,(R (R (R Z5258 u79 79) u96 96) u100 100),Z1035⟩,⟨(R u60 Z1426 60),Z3708,(R (R Z5700 u91 91) u112 112),(R u60 Z1426 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u29 Z1509 29),Z3825,(R Z5855 u112 112)⟩,⟨Z459,(R u60 Z2248 60),(R Z4595 u102 102),(R (R Z7440 u80 80) u119 119)⟩,⟨Z788,(R u113 Z2605 113),(R (R Z5007 u96 96) u112 112),Z788⟩,⟨Z1160,Z3451,(R (R Z5368 u96 96) u112 112),Z1160⟩⟩,⟨⟨(R u1 Z92 1),(R Z1763 u102 102),(R (R Z4031 u72 72) u112 112),(R Z6826 u88 88)⟩,⟨Z506,(R u45 Z2304 45),(R (R (R Z4770 u72 72) u79 79) u87 87),Z506⟩,⟨Z920,(R u120 Z2775 120),(R Z5117 u100 100),Z920⟩,⟨(R u29 Z1255 29),Z3510,(R Z5501 u112 112),(R u29 Z1255 29)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),(R Z1946 u40 40),(R Z4154 u102 102),(R Z7068 u80 80)⟩,⟨Z600,(R u45 Z2337 45),(R (R (R Z4844 u72 72) u91 91) u112 112),Z600⟩,⟨(R Z986 u91 91),(R Z2994 u124 124),(R (R Z5197 u79 79) u96 96),(R Z986 u91 91)⟩,⟨Z1413,Z3595,(R (R Z5603 u96 96) u112 112),Z1413⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z2182,(R (R Z4374 u87 87) u91 91),(R Z7400 u80 80)⟩,⟨(R (R (R Z720 u77 77) u80 80) u94 94),(R u113 Z2521 113),(R (R Z4926 u79 79) u96 96),(R (R (R Z720 u77 77) u80 80) u94 94)⟩,⟨(R u29 Z1044 29),(R (R (R Z3207 u94 94) u125 125) u128 128),(R (R (R Z5263 u79 79) u96 96) u112 112),(R u29 Z1044 29)⟩,⟨(R u60 Z1432 60),Z3718,(R (R Z5718 u96 96) u102 102),(R u60 Z1432 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u49 (R u1 Z1669 1) 49),Z3866,(R Z6307 u80 80)⟩,⟨Z478,(R u60 Z2256 60),(R Z4655 u112 112),(R Z7455 u80 80)⟩,⟨Z793,(R u120 Z2667 120),(R (R Z5024 u102 102) u112 112),Z793⟩,⟨(R Z1172 u31 31),Z3456,(R (R Z5420 u87 87) u96 96),(R Z1172 u31 31)⟩⟩,⟨⟨(R u65 Z116 65),(R u103 Z1809 103),Z4071,(R (R Z6934 u80 80) u88 88)⟩,⟨Z519,(R u109 Z2314 109),(R Z4784 u72 72),Z519⟩,⟨Z930,(R Z2916 u59 59),(R (R Z5143 u96 96) u112 112),Z930⟩,⟨Z1330,Z3531,(R (R (R Z5527 u87 87) u91 91) u112 112),Z1330⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),(R u104 (R u103 Z2007 103) 104),(R Z4194 u79 79),(R Z7072 u80 80)⟩,⟨(R Z613 u80 80),(R u109 Z2362 109),(R (R (R Z4854 u72 72) u96 96) u112 112),(R Z613 u80 80)⟩,⟨Z1005,(R u127 (R u123 Z3037 123) 127),(R (R (R Z5224 u79 79) u87 87) u96 96),Z1005⟩,⟨(R u60 Z1417 60),Z3619,(R Z5633 u112 112),(R u60 Z1417 60)⟩⟩,⟨⟨Z354,Z2189,(R (R Z4402 u87 87) u112 112),(R (R Z7419 u80 80) u119 119)⟩,⟨(R Z747 u31 31),(R u113 Z2550 113),(R Z4955 u96 96),(R Z747 u31 31)⟩,⟨Z1116,(R u64 (R u60 Z3277 60) 64),(R (R (R Z5280 u79 79) u102 102) u112 112),Z1116⟩,⟨(R (R Z1465 u96 96) u124 124),Z3733,(R Z5732 u96 96),(R (R Z1465 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u29 Z1501 29),Z3761,(R (R Z5769 u100 100) u112 112)⟩,⟨Z365,(R u123 Z2223 123),(R Z4531 u96 96),(R (R (R Z7430 u80 80) u88 88) u119 119)⟩,⟨Z781,(R u113 Z2556 113),(R Z4980 u96 96),Z781⟩,⟨(R (R Z1144 u85 85) u88 88),Z3333,(R Z5313 u87 87),(R (R Z1144 u85 85) u88 88)⟩⟩,⟨⟨(R u65 Z65 65),(R u113 (R u65 Z1701 65) 113),Z3881,(R Z6719 u88 88)⟩,⟨Z496,Z2272,(R (R Z4734 u72 72) u79 79),(R Z7640 u88 88)⟩,⟨(R u49 (R u1 Z840 1) 49),Z2752,(R (R Z5064 u79 79) u102 102),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1206,Z3464,(R Z5457 u96 96),Z1206⟩⟩,⟨⟨(R u65 Z128 65),Z1832,(R Z4103 u112 112),(R Z6959 u88 88)⟩,⟨Z547,(R u45 Z2330 45),(R (R Z4802 u72 72) u96 96),Z547⟩,⟨Z936,(R u60 Z2959 60),(R Z5159 u102 102),Z936⟩,⟨(R (R Z1355 u89 89) u94 94),Z3572,(R (R Z5540 u87 87) u96 96),(R (R Z1355 u89 89) u94 94)⟩⟩,⟨⟨Z267,(R u109 Z2122 109),(R (R Z4218 u79 79) u102 102),Z7125⟩,⟨Z671,(R Z2457 u40 40),(R (R Z4884 u72 72) u112 112),Z671⟩,⟨Z1024,(R u64 (R u60 Z3071 60) 64),(R (R (R Z5247 u79 79) u91 91) u96 96),Z1024⟩,⟨(R u60 Z1423 60),Z3671,(R (R Z5661 u91 91) u96 96),(R u60 Z1423 60)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u29 Z1506 29),Z3818,(R (R Z5802 u102 102) u112 112)⟩,⟨(R u1 Z408 1),Z2242,(R Z4546 u96 96),(R Z7437 u80 80)⟩,⟨Z785,(R u49 Z2587 49),(R (R Z4997 u91 91) u112 112),Z785⟩,⟨Z1154,Z3395,(R (R Z5335 u87 87) u112 112),Z1154⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1760 u100 100) u102 102),(R (R Z4007 u72 72) u96 96),(R (R Z6781 u80 80) u88 88)⟩,⟨Z502,(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R Z4757 u72 72) u96 96),Z7715⟩,⟨Z894,(R u120 Z2764 120),(R Z5097 u112 112),Z894⟩,⟨Z1213,Z3496,(R (R Z5476 u102 102) u112 112),Z1213⟩⟩,⟨⟨Z160,(R u109 (R u103 Z1911 103) 109),(R Z4134 u87 87),Z6985⟩,⟨Z565,(R u45 Z2334 45),(R (R Z4827 u72 72) u96 96),Z565⟩,⟨Z959,Z2989,(R Z5178 u112 112),Z959⟩,⟨(R Z1381 u31 31),Z3579,(R (R Z5587 u91 91) u96 96),(R Z1381 u31 31)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z2159,(R Z4314 u87 87),(R Z7300 u80 80)⟩,⟨Z715,(R u113 Z2508 113),(R Z4911 u100 100),Z715⟩,⟨(R Z1036 u88 88),Z3183,(R (R (R Z5259 u79 79) u96 96) u102 102),(R Z1036 u88 88)⟩,⟨(R u60 Z1428 60),Z3710,(R (R Z5710 u96 96) u100 100),(R u60 Z1428 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u29 Z1510 29),Z3830,(R Z6041 u80 80)⟩,⟨Z471,Z2249,(R (R Z4603 u102 102) u112 112),(R Z7441 u80 80)⟩,⟨Z790,(R u123 (R u113 Z2615 113) 123),(R Z5010 u96 96),Z790⟩,⟨Z1161,Z3452,(R (R Z5377 u100 100) u112 112),Z1161⟩⟩,⟨⟨(R u1 Z100 1),Z1765,(R Z4043 u72 72),Z6836⟩,⟨Z508,(R u45 Z2306 45),(R (R (R Z4773 u72 72) u79 79) u96 96),Z508⟩,⟨Z922,(R (R (R Z2808 u39 39) u56 56) u63 63),(R Z5122 u112 112),Z922⟩,⟨Z1307,Z3527,(R (R Z5510 u87 87) u96 96),Z1307⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),(R Z1948 u40 40),(R Z4170 u112 112),(R Z7069 u80 80)⟩,⟨Z606,(R u45 Z2338 45),(R (R (R Z4849 u72 72) u96 96) u100 100),Z606⟩,⟨Z989,(R Z2995 u124 124),(R (R Z5208 u79 79) u87 87),Z989⟩,⟨Z1414,Z3613,(R Z5606 u96 96),Z1414⟩⟩,⟨⟨Z300,Z2183,(R (R Z4378 u87 87) u96 96),(R (R Z7411 u80 80) u88 88)⟩,⟨(R (R (R Z721 u77 77) u80 80) u94 94),Z2522,(R (R Z4928 u79 79) u102 102),(R (R (R Z721 u77 77) u80 80) u94 94)⟩,⟨(R u29 Z1056 29),(R (R (R Z3208 u94 94) u125 125) u128 128),(R (R Z5266 u79 79) u96 96),(R u29 Z1056 29)⟩,⟨Z1453,Z3719,(R (R Z5719 u96 96) u102 102),Z1453⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u49 (R u1 Z1675 1) 49),Z3868,(R Z6311 u80 80)⟩,⟨Z483,(R u60 Z2258 60),Z4667,(R Z7567 u88 88)⟩,⟨Z794,(R u49 Z2682 49),(R Z5037 u112 112),Z794⟩,⟨(R Z1173 u31 31),Z3458,(R (R Z5426 u87 87) u112 112),(R Z1173 u31 31)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1815 u100 100),(R Z4075 u91 91),(R Z6935 u80 80)⟩,⟨Z522,(R u109 Z2315 109),(R (R Z4785 u72 72) u87 87),Z522⟩,⟨Z931,(R u123 (R u113 Z2921 113) 123),(R Z5146 u96 96),Z931⟩,⟨Z1347,Z3536,(R (R (R Z5533 u87 87) u96 96) u102 102),Z1347⟩⟩,⟨⟨Z247,(R u104 (R u103 Z2010 103) 104),(R (R Z4198 u79 79) u87 87),(R Z7073 u80 80)⟩,⟨(R Z616 u80 80),(R u109 Z2365 109),(R (R Z4857 u72 72) u96 96),(R Z616 u80 80)⟩,⟨Z1009,(R u127 (R u123 Z3042 123) 127),(R (R (R Z5230 u79 79) u87 87) u112 112),Z1009⟩,⟨Z1418,Z3620,(R Z5638 u112 112),Z1418⟩⟩,⟨⟨Z356,(R Z2210 u59 59),(R (R Z4403 u87 87) u112 112),(R (R Z7423 u80 80) u88 88)⟩,⟨(R Z748 u31 31),(R u113 Z2552 113),(R Z4961 u112 112),(R Z748 u31 31)⟩,⟨Z1119,(R u64 Z3280 64),(R Z5292 u79 79),Z1119⟩,⟨(R u29 Z1469 29),Z3735,(R (R Z5733 u96 96) u112 112),(R u29 Z1469 29)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11665 ok11665)
