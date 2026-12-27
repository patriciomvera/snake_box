import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1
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
private def s22991 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107215269232704) (lf 57349) (lf 57349)) (node (lf 101716168335497) (lf 783720897994670124) (lf 101716168335497) (lf 101716168335497)) (node (lf 117112149942421) (lf 1153011673955860492) (lf 117112149942421) (lf 117112149942421)) (lf 3375389)) (node (node (lf 9740205138888510980100) (lf 86867861291024) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16308936883) (lf 1135002771931267118) (lf 16308936883) (lf 16308936883)) (node (lf 8389369933) (lf 972868786359828518) (lf 8389369933) (lf 8389369933)) (lf 3375457)) (node (node (lf 14295670933) (lf 6420178592157042720796) (lf 14295670933) (lf 14295670933)) (node (lf 864792845495992488) (lf 140747891343368) (lf 864792845495992488) (lf 864792845495992488)) (lf 7986798631) (lf 138549404860432)) (node (node (lf 417827) (lf 6715398556030482104350) (lf 417827) (lf 417827)) (node (lf 581699) (lf 891820483057057819) (lf 581699) (lf 581699)) (lf 16577781943) (lf 783720896249823267))) (node (node (node (lf 7158066364012550996100) (lf 117653516124227) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 819749696624312364) (lf 11745452171) (lf 11745452171)) (node (lf 65426915254295) (lf 9076861010750892507148) (lf 65426915254295) (lf 65426915254295)) (lf 3162407)) (node (node (lf 24740152582155) (lf 94562832187408) (lf 24740152582155) (lf 24740152582155)) (node (lf 134702859460773) (lf 954862083492184116) (lf 134702859460773) (lf 134702859460773)) (node (lf 843877) (lf 1153040264211398712) (lf 843877) (lf 843877)) (lf 3342701)) (node (node (lf 14429708439) (lf 7822194192156302082076) (lf 14429708439) (lf 14429708439)) (node (lf 1466539) (lf 698139315632504846) (lf 1466539) (lf 1466539)) (lf 129758144315562) (lf 878301993364799516)) (node (node (lf 99517413499013) (lf 864777994974527518) (lf 99517413499013) (lf 99517413499013)) (node (lf 125357547602052) (lf 1098987171132375110) (lf 125357547602052) (lf 125357547602052)) (lf 14020088513050675347516) (lf 94568939520044))) (node (node (node (lf 10000375941) (lf 116554675683395) (lf 10000375941) (lf 10000375941)) (node (lf 1062952877763625100) (lf 9298113870836938735660) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53332287348821) (lf 9002758786880050085908) (lf 53332287348821) (lf 53332287348821)) (lf 3359035)) (node (node (lf 25840603766799) (lf 864790088797028368) (lf 25840603766799) (lf 25840603766799)) (node (lf 93696104730989123407855638) (lf 954868679756578880) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990851) (lf 140750642593860) (lf 1990851) (lf 1990851)) (lf 3416479)) (node (node (lf 1777801) (lf 7896026204447548293148) (lf 1777801) (lf 1777801)) (node (lf 12953559213) (lf 972858891627593748) (lf 12953559213) (lf 12953559213)) (lf 1941737) (lf 1135014318951071772)) (node (node (lf 100616656707719) (lf 7084324435803647606824) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259970569) (lf 17181139054) (lf 57729259970569) (lf 57729259970569)) (lf 17249050817) (lf 954858784151855150))) (node (node (node (lf 4765048839) (lf 864776894657298448) (lf 4765048839) (lf 4765048839)) (node (lf 3154485289) (lf 864786790799114286) (lf 3154485289) (lf 3154485289)) (node (lf 680011) (lf 8707610890496253411364) (lf 680011) (lf 680011)) (lf 3375437)) (node (node (lf 1224988445433233416) (lf 105559559241744) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 4362543159) (lf 698134917183275016) (lf 4362543159) (lf 4362543159)) (node (lf 15638241445) (lf 9076861061328427384936) (lf 15638241445) (lf 15638241445)) (lf 100066497314832)) (node (node (lf 8117414155484147122316) (lf 6346436652957855711262) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575607) (lf 1044925283906158628) (lf 12953575607) (lf 12953575607)) (lf 134706483601589) (lf 107212987531294)) (node (node (lf 2751782921) (lf 819747497601056808) (lf 2751782921) (lf 2751782921)) (node (lf 13557612686) (lf 8560181037701221892104) (lf 13557612686) (lf 13557612686)) (lf 3211529) (lf 98962489499700)))) (node (node (node (node (lf 548883) (lf 963875879145463872) (lf 548883) (lf 548883)) (node (lf 128105521160357) (lf 783720899605282860) (lf 128105521160357) (lf 128105521160357)) (node (lf 134704738771141) (lf 7969822179145682452492) (lf 134704738771141) (lf 134704738771141)) (lf 3490077)) (node (node (lf 9740205152083120300036) (lf 810740295393411088) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 31339638464533) (lf 819754094670823476) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832803997) (lf 140748629327910) (lf 14832803997) (lf 14832803997)) (lf 3490145)) (node (node (lf 117110136283269) (lf 7895918118056491204636) (lf 117110136283269) (lf 117110136283269)) (node (lf 1007677) (lf 738675560435449868) (lf 1007677) (lf 1007677)) (lf 15638257831) (lf 711654507528044572)) (node (node (lf 1466531) (lf 7822203200455068467230) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 972885282054144068) (lf 1630403) (lf 1630403)) (lf 7986913337) (lf 810742501865848876))) (node (node (node (lf 2483101701) (lf 138546787188803) (lf 2483101701) (lf 2483101701)) (node (lf 3020201997) (lf 7822284272944942678060) (lf 3020201997) (lf 3020201997)) (node (lf 103367511432038939215151126) (lf 9076473702282449567758) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3309863)) (node (node (lf 42334217805837) (lf 94564442800144) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857885867424759956) (lf 7822284278442500816950) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 843843) (lf 9076861034940148318264) (lf 843843) (lf 843843)) (lf 3285391)) (node (node (lf 7896026205551422750854) (lf 6641611578635998052380) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548349) (lf 828747553117241358) (lf 1548349) (lf 1548349)) (lf 16980484331) (lf 85767007789084)) (node (node (lf 8412526040113757855906) (lf 9298023791147809767454) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027736542807803314182) (lf 1062968269717995608) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 141304224719085) (lf 1135001672419401772))) (node (node (node (lf 13221666949) (lf 117654187327555) (lf 13221666949) (lf 13221666949)) (node (lf 7449468967) (lf 6715425586424339398702) (lf 7449468967) (lf 7449468967)) (node (lf 5973401673) (lf 9002983966861419020308) (lf 5973401673) (lf 5973401673)) (lf 3408193)) (node (node (lf 96217938911371) (lf 98962489376784) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802505322663) (lf 954868680561950784) (lf 135802505322663) (lf 135802505322663)) (node (lf 7315726437) (lf 972886378545872966) (lf 7315726437) (lf 7315726437)) (lf 3539325)) (node (node (lf 237595) (lf 7896071240443822080028) (lf 237595) (lf 237595)) (node (lf 12685058205) (lf 1107970730417373204) (lf 12685058205) (lf 12685058205)) (lf 16577896691) (lf 783713201077731358)) (node (node (lf 127005875364007) (lf 774711501327269928) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663115) (lf 7969732104954111623176) (lf 1663115) (lf 1663115)) (lf 3187075) (lf 1135002774548742190))) (node (node (node (lf 13355786375) (lf 85768349646864) (lf 13355786375) (lf 13355786375)) (node (lf 3154452497) (lf 864786792409727022) (lf 3154452497) (lf 3154452497)) (node (lf 1810587) (lf 7969885242734605287460) (lf 1810587) (lf 1810587)) (lf 3375445)) (node (node (lf 29139004465171) (lf 6443040784) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362543145) (lf 698140414741495816) (lf 4362543145) (lf 4362543145)) (node (lf 16443547845) (lf 1153056760375722092) (lf 16443547845) (lf 16443547845)) (lf 107215269134352)) (node (node (lf 10551960982613777399830) (lf 9297915704756752678942) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292319) (lf 140748495478820) (lf 12819292319) (lf 12819292319)) (lf 134705544077493) (lf 963857187447791646)) (node (node (lf 57727112241161) (lf 864783493874843688) (lf 57727112241161) (lf 57727112241161)) (node (lf 14295916691) (lf 9002983960264349253640) (lf 14295916691) (lf 14295916691)) (lf 3195149) (lf 864791194952532022)))) (node (node (node (node (lf 1335429) (lf 107215269396544) (lf 1335429) (lf 1335429)) (node (lf 1044928033423917192) (lf 810742496027377708) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8117540287063797563540) (lf 7969876222341210996748) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3440927)) (node (node (lf 1006739467) (lf 954855485616750608) (lf 1006739467) (lf 1006739467)) (node (lf 93089501971846011145191444) (lf 7822284277342989189172) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510338079) (lf 8560172056890246201400) (lf 6510338079) (lf 6510338079)) (lf 3178857)) (node (node (lf 30238650327047) (lf 6420223628153316507676) (lf 30238650327047) (lf 30238650327047)) (node (lf 94905178124558540946620442) (lf 891797947766325260) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1908841) (lf 783715955829489692)) (node (node (lf 88255274378863047984037892) (lf 7084360459103108497438) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412161093) (lf 107762542297156) (lf 46734412161093) (lf 46734412161093)) (lf 7852466233) (lf 819749701120606252))) (node (node (node (lf 4630618117) (lf 6443073603) (lf 4630618117) (lf 4630618117)) (node (lf 95119232770189) (lf 94563100852268) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311441649815) (lf 9002839848374808018958) (lf 119311441649815) (lf 119311441649815)) (lf 3244337)) (node (node (lf 95118293049477) (lf 864786790262095888) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499191) (lf 100062001168438) (lf 1499191) (lf 1499191)) (node (lf 1990885) (lf 8560181070686570725444) (lf 1990885) (lf 1990885)) (lf 3252619)) (node (node (lf 1515671) (lf 7822203199355556839452) (lf 1515671) (lf 1515671)) (node (lf 8389140541) (lf 1044920335231418382) (lf 8389140541) (lf 8389140541)) (lf 16980484269) (lf 963859940924637212)) (node (node (lf 1368103) (lf 954849988058906654) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 1062977065811017832) (lf 48933166964805) (lf 48933166964805)) (lf 1153060608667254972) (lf 864786796906020910))) (node (node (node (lf 1543577607) (lf 138549404860512) (lf 1543577607) (lf 1543577607)) (node (lf 61026049777679) (lf 7896017207143898185774) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510288969) (lf 7969822184643240591382) (lf 6510288969) (lf 6510288969)) (lf 3547567)) (node (node (lf 10671480967) (lf 954863182198259728) (lf 10671480967) (lf 10671480967)) (node (lf 9076653869361651925142) (lf 1135012667535917120) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7315693637) (lf 8707908156658962727000) (lf 7315693637) (lf 7315693637)) (lf 85766403489808)) (node (node (lf 1269907) (lf 954848888547278876) (lf 1269907) (lf 1269907)) (node (lf 16980091037) (lf 1044920335768289302) (lf 16980091037) (lf 16980091037)) (lf 1108019665060905138) (lf 819744752982736926)) (node (node (lf 8486322021408760414342) (lf 783718698971414568) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12249124496039062568972) (lf 7969822176946659196936) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3318163) (lf 864790095440904244))) (node (node (node (lf 11208417415) (lf 783713199668314128) (lf 11208417415) (lf 11208417415)) (node (lf 4362444817) (lf 954858784151928878) (lf 4362444817) (lf 4362444817)) (node (lf 120960373571738) (lf 1153055656032239652) (lf 120960373571738) (lf 120960373571738)) (lf 3359063)) (node (node (lf 10182981059645083369476) (lf 138546787221520) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12416639157) (lf 882790748243132424) (lf 12416639157) (lf 12416639157)) (lf 1892455) (lf 13086818320)) (node (node (lf 1302685) (lf 7084324430306089467934) (lf 1302685) (lf 1302685)) (node (lf 1564831) (lf 1044926383417786406) (lf 1564831) (lf 1564831)) (lf 1103514964915290292) (lf 1135014319085289502)) (node (node (lf 57728185999397) (lf 92365419773992) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933972254741) (lf 1153055654153191432) (lf 48933972254741) (lf 48933972254741)) (lf 3457297) (lf 954863187500105782)))) (node (node (node (node (lf 1597575) (lf 5100863555) (lf 1597575) (lf 1597575)) (node (lf 3154468875) (lf 9297969755648862617644) (lf 3154468875) (lf 3154468875)) (node (lf 9003002018649834291348) (lf 8560262104693537964044) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3227941)) (node (node (lf 11476787339) (lf 783720896249823248) (lf 11476787339) (lf 11476787339)) (node (lf 134702322573477) (lf 98962489540660) (lf 134702322573477) (lf 134702322573477)) (node (lf 1585320401457348696) (lf 9002902921859335503928) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3178861)) (node (node (lf 12282159251) (lf 6715389547731715719196) (lf 12282159251) (lf 12282159251)) (node (lf 1548443) (lf 85221547294732) (lf 1548443) (lf 1548443)) (lf 15638241449) (lf 810733699330375708)) (node (node (lf 95119098552453) (lf 7084369466302363254814) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681115941660810297348) (lf 972886381565771846) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1693417238545760312) (lf 107213927022636))) (node (node (node (lf 9463472261) (lf 963886879429279828) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877763674276) (lf 94564443062316) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1108004270019068054) (lf 9076861011850404134926) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3359031)) (node (node (lf 94568470126730) (lf 963865983540641808) (lf 94568470126730) (lf 94568470126730)) (node (lf 65424767508503) (lf 105558217130048) (lf 65424767508503) (lf 65424767508503)) (node (lf 1892547) (lf 972885279034245188) (lf 1892547) (lf 1892547)) (lf 3187075)) (node (node (lf 1515669) (lf 7084360458003596869660) (lf 1515669) (lf 1515669)) (node (lf 4094009373) (lf 747682760227078164) (lf 4094009373) (lf 4094009373)) (lf 1648378493627318318) (lf 85768349966364)) (node (node (lf 88859811120682653817520134) (lf 9298113863140357341214) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166964745) (lf 1099008061853302892) (lf 48933166964745) (lf 48933166964745)) (lf 17181884606) (lf 95662612267043))) (node (node (node (lf 2617368583) (lf 774704900767711248) (lf 2617368583) (lf 2617368583)) (node (lf 96218677297294) (lf 819750794525327406) (lf 96218677297294) (lf 96218677297294)) (node (lf 761939) (lf 9002983967960930648086) (lf 761939) (lf 761939)) (lf 3211591)) (node (node (lf 9346855575561) (lf 105557948629008) (lf 9346855575561) (lf 9346855575561)) (node (lf 1515577) (lf 1135023662652096588) (lf 1515577) (lf 1515577)) (node (lf 6778560549) (lf 1153051261475323992) (lf 6778560549) (lf 6778560549)) (lf 107213926793232)) (node (node (lf 10478164998020038606860) (lf 7896161312436369653788) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592287) (lf 828752501791981604) (lf 4362592287) (lf 4362592287)) (lf 7852433461) (lf 878307491057238046)) (node (node (lf 31338833174565) (lf 9297942731852075089960) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663175) (lf 7969876220142187741192) (lf 1663175) (lf 1663175)) (lf 3514795) (lf 954862087988478004))) (node (node (node (lf 1122313) (lf 86866250678288) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 7896161322331974303790) (lf 1466419) (lf 1466419)) (node (lf 8389402717) (lf 7969876236634862157862) (lf 8389402717) (lf 8389402717)) (lf 3359067)) (node (node (lf 117110136283283) (lf 117654187327504) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288703145) (lf 1062934733338279944) (lf 106115288703145) (lf 106115288703145)) (lf 7986864231) (lf 116561319460880)) (node (node (lf 1335331) (lf 7895981169550786134046) (lf 1335331) (lf 1335331)) (node (lf 12953559225) (lf 891813891691561016) (lf 12953559225) (lf 12953559225)) (lf 7986667575) (lf 810740302842593320)) (node (node (lf 7046766601) (lf 1134999473396383784) (lf 7046766601) (lf 7046766601)) (node (lf 102762089264516544363790356) (lf 8707538819708075819020) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3293461) (lf 1135007169977540662))))) (node (node (node (node (node (lf 548869) (lf 954868685058244672) (lf 548869) (lf 548869)) (node (lf 128105521160359) (lf 783720898263105580) (lf 128105521160359) (lf 128105521160359)) (node (lf 121510599237829) (lf 8707610877302113878028) (lf 121510599237829) (lf 121510599237829)) (lf 3391773)) (node (node (lf 79791760605864921497911300) (lf 1134993975837704208) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12282388627) (lf 7084369478396991160372) (lf 12282388627) (lf 12282388627)) (node (lf 6241755165) (lf 9002983976757023670310) (lf 6241755165) (lf 6241755165)) (lf 3408225)) (node (node (lf 99516339626117) (lf 6641539521041959993372) (lf 99516339626117) (lf 99516339626117)) (node (lf 516157) (lf 698136016963354636) (lf 516157) (lf 516157)) (lf 6912794663) (lf 138546787147792)) (node (node (lf 1351843) (lf 7084333437505344225310) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 891820488761327684) (lf 614467) (lf 614467)) (lf 16577650871) (lf 783720904101576748))) (node (node (node (lf 1089541) (lf 117660831105096) (lf 1089541) (lf 1089541)) (node (lf 15772016811) (lf 9297978762848117375020) (lf 15772016811) (lf 15772016811)) (node (lf 65426780905495) (lf 1098955282677874700) (lf 65426780905495) (lf 65426780905495)) (lf 3211559)) (node (node (lf 24740957921293) (lf 94563100622864) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702322458773) (lf 1135006070466150452) (lf 134702322458773) (lf 134702322458773)) (node (lf 876645) (lf 1044936276002537528) (lf 876645) (lf 876645)) (lf 3162479)) (node (node (lf 12282159239) (lf 7895981168451274506268) (lf 12282159239) (lf 12282159239)) (node (lf 1466523) (lf 698140415144149006) (lf 1466523) (lf 1466523)) (lf 1941613) (lf 864780749122306076)) (node (node (lf 125906229502117) (lf 7822284265248361283614) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276495052932) (lf 1107994370387132486) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 14020088513050675216444) (lf 94564442988588))) (node (node (node (lf 11074117765) (lf 116561319559252) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 963864884700430380) (lf 1433647) (lf 1433647)) (node (lf 5973401685) (lf 9002839851673342902292) (lf 5973401685) (lf 5973401685)) (lf 3391803)) (node (node (lf 25840603750411) (lf 98961147199504) (lf 25840603750411) (lf 25840603750411)) (node (lf 101717107859607) (lf 963875879145537600) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990819) (lf 1153055658179723332) (lf 1990819) (lf 1990819)) (lf 3441021)) (node (node (lf 1777849) (lf 819740900531290140) (lf 1777849) (lf 1777849)) (node (lf 12953559197) (lf 1044920335634071572) (lf 12953559197) (lf 12953559197)) (lf 2105581) (lf 774708756708950046)) (node (node (lf 127005875314855) (lf 774711499716657192) (lf 127005875314855) (lf 127005875314855)) (node (lf 57730333745161) (lf 6051162634893771505672) (lf 57730333745161) (lf 57730333745161)) (lf 2105537) (lf 954870335063883822))) (node (node (node (lf 9597689991) (lf 85767007469584) (lf 9597689991) (lf 9597689991)) (node (lf 4362461229) (lf 864786791067549742) (lf 4362461229) (lf 4362461229)) (node (lf 104576584825608356753915930) (lf 8707691955289546227748) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3391821)) (node (node (lf 1543675923) (lf 1135012667535654928) (lf 1543675923) (lf 1543675923)) (node (lf 3825655849) (lf 698136016694919176) (lf 3825655849) (lf 3825655849)) (node (lf 16443613413) (lf 1153055660595642472) (lf 16443613413) (lf 16443613413)) (lf 100060054863888)) (node (node (lf 1302559) (lf 6420223629252828135454) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 1062939682415673380) (lf 12953575599) (lf 12953575599)) (lf 139104664461525) (lf 954852741804097566)) (node (node (lf 7046766631) (lf 864783492264230952) (lf 7046766631) (lf 7046766631)) (node (lf 5839167571) (lf 1153030365385375752) (lf 5839167571) (lf 5839167571)) (lf 3227913) (lf 107214464090164)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105559559241763) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447385737) (lf 9297942734051098345516) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311307415701) (lf 8707691942095406694412) (lf 119311307415701) (lf 119311307415701)) (lf 3522845)) (node (node (lf 11342520455) (lf 819747494782369808) (lf 11342520455) (lf 11342520455)) (node (lf 64325255864357) (lf 9297978767246163886132) (lf 64325255864357) (lf 64325255864357)) (node (lf 16980353181) (lf 1153055656166457382) (lf 16980353181) (lf 16980353181)) (lf 3514795)) (node (node (lf 7822230220957683957892) (lf 711654509474201628) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516147) (lf 747682759690207244) (lf 516147) (lf 516147)) (lf 16577781959) (lf 756694358065217564)) (node (node (lf 1351717) (lf 7895990176750040891422) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 972885279906660420) (lf 1663171) (lf 1663171)) (lf 7986815065) (lf 810742495423397932))) (node (node (node (lf 4630585349) (lf 116553870311491) (lf 4630585349) (lf 4630585349)) (node (lf 7315234853) (lf 7896071249239915102252) (lf 7315234853) (lf 7315234853)) (node (lf 119311441748167) (lf 9002758783581515202574) (lf 119311441748167) (lf 119311441748167)) (lf 3326247)) (node (node (lf 80999653353768227677749252) (lf 1135001672419213328) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9002839869819446395028) (lf 7896071254737473241142) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 106994141370981130044981282) (lf 1098979471933685816) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309935)) (node (node (lf 1237141) (lf 6715398554930970476572) (lf 1237141) (lf 1237141)) (node (lf 4362575925) (lf 882790748645785614) (lf 4362575925) (lf 4362575925)) (lf 15906726061) (lf 107212853313564)) (node (node (lf 8412490009117514285188) (lf 954849988058873886) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 118757658574936) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1153060609204256988) (lf 1135014320024813612))) (node (node (node (lf 13221798021) (lf 117660831187030) (lf 13221798021) (lf 13221798021)) (node (lf 7449468943) (lf 7084360467899201519662) (lf 7449468943) (lf 7449468943)) (node (lf 53332287332425) (lf 9076861015148939018260) (lf 53332287332425) (lf 53332287332425)) (lf 3440961)) (node (node (lf 10671480971) (lf 1135006070465789968) (lf 10671480971) (lf 10671480971)) (node (lf 135801968320663) (lf 9298113881832055013440) (lf 135801968320663) (lf 135801968320663)) (node (lf 7852597349) (lf 1153040265150922822) (lf 7852597349) (lf 7852597349)) (lf 3383707)) (node (node (lf 253979) (lf 864776896805077020) (lf 253979) (lf 253979)) (node (lf 16980091061) (lf 738675561106538518) (lf 16980091061) (lf 16980091061)) (lf 16443662547) (lf 810737553727979550)) (node (node (lf 6715398561535624495238) (lf 6641611585233067819048) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59928551710789) (lf 7969741112153366380552) (lf 59928551710789) (lf 59928551710789)) (lf 3195139) (lf 1135002771931029550))) (node (node (node (lf 10134610055) (lf 1134992876326060048) (lf 10134610055) (lf 10134610055)) (node (lf 4362461201) (lf 9298023799943902789678) (lf 4362461201) (lf 4362461201)) (node (lf 1728715) (lf 8560262117887677497380) (lf 1728715) (lf 1728715)) (lf 3391829)) (node (node (lf 46732801187861) (lf 116553870311440) (lf 46732801187861) (lf 46732801187861)) (node (lf 11511056563710617616424) (lf 738675560167014408) (lf 11511056563710617616424) (lf 11511056563710617616424)) (lf 16443547813) (lf 4832124944)) (node (node (lf 10551960982613777399822) (lf 6420241643651337650206) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564855) (lf 828753601303609382) (lf 1564855) (lf 1564855)) (lf 1135041812513980628) (lf 86867861594142)) (node (node (lf 3825541157) (lf 9298023796645367906344) (lf 3825541157) (lf 3825541157)) (node (lf 14430134419) (lf 1153040260990173192) (lf 14430134419) (lf 14430134419)) (lf 3244301) (lf 864791188510081078)))) (node (node (node (node (lf 1597573) (lf 1135012670153392192) (lf 1597573) (lf 1597573)) (node (lf 8560118005452542083208) (lf 7822230229749414133804) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 9003002018649834406036) (lf 8707745985290935238668) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3522847)) (node (node (lf 9597722763) (lf 963862685005709328) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337380) (lf 7896071253637961613364) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6376054815) (lf 9002893914660080746552) (lf 6376054815) (lf 6376054815)) (lf 3211625)) (node (node (lf 47832447049751) (lf 7822176177757792567324) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564861) (lf 972862741059141644) (lf 1564861) (lf 1564861)) (lf 7047028777) (lf 783712101566103580)) (node (node (lf 88255274414891845003001860) (lf 810734799445983262) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 42336097181701) (lf 1098986071620747332) (lf 42336097181701) (lf 42336097181701)) (lf 7047159865) (lf 864785697394393132))) (node (node (node (lf 2483200005) (lf 13087014988) (lf 2483200005) (lf 2483200005)) (node (lf 130303739076749) (lf 954857684640268332) (lf 130303739076749) (lf 130303739076749)) (node (lf 135804116164807) (lf 7969876223440722624526) (lf 135804116164807) (lf 135804116164807)) (lf 3309873)) (node (node (lf 774704907278172292) (lf 95662343831568) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339772796951) (lf 963870381587398710) (lf 31339772796951) (lf 31339772796951)) (node (lf 1876163) (lf 1153030369411907652) (lf 1876163) (lf 1876163)) (lf 3424633)) (node (node (lf 1777815) (lf 7895990175650529263644) (lf 1777815) (lf 1777815)) (node (lf 4094074925) (lf 1062934733740933134) (lf 4094074925) (lf 4094074925)) (lf 139104127590573) (lf 963856087936163868)) (node (node (lf 30239724216359) (lf 963857187447865374) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259987013) (lf 127553751597160) (lf 57729259987013) (lf 57729259987013)) (lf 1139544861982818492) (lf 864786790463569966))) (node (node (node (lf 2617319431) (lf 138546787385411) (lf 2617319431) (lf 2617319431)) (node (lf 96218744414351) (lf 810743596881182766) (lf 96218744414351) (lf 96218744414351)) (node (lf 14564384981) (lf 9002839852772854530070) (lf 14564384981) (lf 14564384981)) (lf 3195205)) (node (node (lf 11745222791) (lf 963870381587218448) (lf 11745222791) (lf 11745222791)) (node (lf 9076626847213796245654) (lf 116554675683400) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7315693605) (lf 1044953868188581976) (lf 7315693605) (lf 7315693605)) (lf 107212852920336)) (node (node (lf 1269899) (lf 963856087936237596) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 1062934734277804054) (lf 1564735) (lf 1564735)) (lf 2007157) (lf 819741998096760862)) (node (node (lf 8486322024707295297670) (lf 7822203205952626606120) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249124504285601153036) (lf 8560117987306438590472) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 3350935) (lf 864790088998453300))) (node (node (node (lf 13355901063) (lf 810734797835190288) (lf 13355901063) (lf 13355901063)) (node (lf 4362412049) (lf 963865983540887598) (lf 4362412049) (lf 4362412049)) (node (lf 1810525) (lf 7969822193439333613606) (lf 1810525) (lf 1810525)) (lf 3408215)) (node (node (lf 12147925139) (lf 963886874261880848) (lf 12147925139) (lf 12147925139)) (node (lf 106115288719529) (lf 891797947497889800) (lf 106115288719529) (lf 106115288719529)) (lf 7449944167) (lf 10939367440)) (node (node (lf 1581215) (lf 774706002158518302) (lf 1581215) (lf 1581215)) (node (lf 1581121) (lf 1062940781927301158) (lf 1581121) (lf 1581121)) (lf 9298262528114529304756) (lf 774711505823563816)) (node (node (lf 57727112224777) (lf 92365419806760) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327403610133) (lf 6051198665889813790732) (lf 64327403610133) (lf 64327403610133)) (lf 3178773) (lf 963870381587324982)))) (node (node (node (node (lf 1335435) (lf 13086851144) (lf 1335435) (lf 1335435)) (node (lf 11745468587) (lf 7084369473998944649260) (lf 11745468587) (lf 11745468587)) (node (lf 1761367) (lf 9002983962463372509196) (lf 1761367) (lf 1761367)) (lf 3260709)) (node (node (lf 7453250302387237781643) (lf 810742494416699408) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973625493) (lf 954862082686812212) (lf 101716973625493) (lf 101716973625493)) (node (lf 193520556818524) (lf 8560262128882793775160) (lf 193520556818524) (lf 193520556818524)) (lf 3195245)) (node (node (lf 14429642899) (lf 7084324429206577840156) (lf 14429642899) (lf 14429642899)) (node (lf 1564851) (lf 1098963530625744908) (lf 1564851) (lf 1564851)) (lf 128108541542568) (lf 878300893853155356)) (node (node (lf 125905692598437) (lf 819742000042917918) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681115943859833552900) (lf 1044943975603830854) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1024123) (lf 94563100622883))) (node (node (node (lf 10000343173) (lf 963886874261880899) (lf 10000343173) (lf 10000343173)) (node (lf 1062944631225090188) (lf 1135001672419475500) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1108004270018969750) (lf 1098956382189502478) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3424567)) (node (node (lf 774704907278172292) (lf 95663954444304) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 65424633159703) (lf 954868679756546112) (lf 65424633159703) (lf 65424633159703)) (node (lf 1892515) (lf 1153040265016705092) (lf 1892515) (lf 1892515)) (lf 3219847)) (node (node (lf 1777813) (lf 9297969746852769595420) (lf 1777813) (lf 1777813)) (node (lf 8389107757) (lf 828747553519894548) (lf 8389107757) (lf 8389107757)) (lf 201218077835310) (lf 107212853477404)) (node (node (lf 100617059377319) (lf 1134993975838244894) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259986953) (lf 1108015261108060268) (lf 57729259986953) (lf 57729259986953)) (lf 2097342) (lf 95668450983982))) (node (node (node (lf 4764852231) (lf 783712100156669968) (lf 4764852231) (lf 4764852231)) (node (lf 104465350082702) (lf 819750794793762862) (lf 104465350082702) (lf 104465350082702)) (node (lf 761931) (lf 9076861016248450646038) (lf 761931) (lf 761931)) (lf 3227975)) (node (node (lf 1140973581) (lf 105558217064464) (lf 1140973581) (lf 1140973581)) (node (lf 35737953558581) (lf 1135024762163740748) (lf 35737953558581) (lf 35737953558581)) (node (lf 15906709733) (lf 1108004263508688984) (lf 15906709733) (lf 15906709733)) (lf 95668450738192)) (node (node (lf 85837127663780156267462668) (lf 9298113862040845713436) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228309039) (lf 882795697320525860) (lf 4228309039) (lf 4228309039)) (lf 68727329169461) (lf 86866250981406)) (node (node (lf 22542605918217) (lf 810740298346299432) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663119) (lf 8560172030501967134728) (lf 1663119) (lf 1663119)) (lf 3547567) (lf 963869287243235380))) (node (node (node (lf 40133315338245) (lf 86866519113744) (lf 40133315338245) (lf 40133315338245)) (node (lf 3691421747) (lf 954858784957300782) (lf 3691421747) (lf 3691421747)) (node (lf 6510321693) (lf 1153029267886997542) (lf 6510321693) (lf 6510321693)) (lf 3391835)) (node (node (lf 12147990677) (lf 1135024762163740688) (lf 12147990677) (lf 12147990677)) (node (lf 12953526453) (lf 85221278859272) (lf 12953526453) (lf 12953526453)) (lf 7449927751) (lf 10939531280)) (node (node (lf 303139) (lf 774706003769131038) (lf 303139) (lf 303139)) (node (lf 17248559293) (lf 1044936279022436408) (lf 17248559293) (lf 17248559293)) (lf 16577880279) (lf 864783498371137576)) (node (node (lf 101716168335525) (lf 6641611587432091074604) (lf 101716168335525) (lf 101716168335525)) (node (lf 102762974726248130400632852) (lf 7231862344203410636812) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3162391) (lf 1135014320695902262))))) (node (node (node (node (node (lf 155655) (lf 954868679756505152) (lf 155655) (lf 155655)) (node (lf 128104447402121) (lf 7822203208151649861676) (lf 128104447402121) (lf 128104447402121)) (node (lf 134705007239381) (lf 7231952416195958210572) (lf 134705007239381) (lf 134705007239381)) (lf 3440925)) (node (node (lf 9740205152082650513412) (lf 774711497837576208) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16308953267) (lf 819754093060210740) (lf 16308953267) (lf 16308953267)) (node (lf 8389369885) (lf 1153040263003439142) (lf 8389369885) (lf 8389369885)) (lf 3440993)) (node (node (lf 117108525670533) (lf 7084261378811794538524) (lf 117108525670533) (lf 117108525670533)) (node (lf 499763) (lf 698139315498287116) (lf 499763) (lf 499763)) (lf 16577798375) (lf 138551552344080)) (node (node (lf 1368227) (lf 783713201413275678) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 891820486613844036) (lf 680003) (lf 680003)) (lf 1112522164304265398) (lf 783720897659125804))) (node (node (node (lf 872488965) (lf 6443040835) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 864785691287486508) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 103367511432038939215151174) (lf 7305586271203111387150) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227943)) (node (node (lf 42333143965709) (lf 954857684640038928) (lf 42333143965709) (lf 42333143965709)) (node (lf 6936804533563976614036) (lf 864791188845625398) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 827427) (lf 9003056044246666379320) (lf 827427) (lf 827427)) (lf 3211631)) (node (node (lf 14429905047) (lf 774704904257503260) (lf 14429905047) (lf 14429905047)) (node (lf 1400987) (lf 738675560569667598) (lf 1400987) (lf 1400987)) (lf 68726792233005) (lf 864776894858919964)) (node (node (lf 125905692565637) (lf 7896071241543333707806) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630279) (lf 140750776918086) (lf 1630279) (lf 1630279)) (lf 14020088513050138345532) (lf 107213927219244))) (node (node (node (lf 13221601413) (lf 1135023665269669972) (lf 13221601413) (lf 13221601413)) (node (lf 3154468879) (lf 9298122878036193493036) (lf 3154468879) (lf 3154468879)) (node (lf 53332287348809) (lf 7969876226739257507860) (lf 53332287348809) (lf 53332287348809)) (lf 3350935)) (node (node (lf 81604190059559036492267526) (lf 954862082686615568) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 135802102669479) (lf 105559559340096) (lf 135802102669479) (lf 135802102669479)) (node (lf 8929278100447367282850) (lf 8560262136579375169606) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473789)) (node (node (lf 14564139145) (lf 864776895462899740) (lf 14564139145) (lf 14564139145)) (node (lf 16980123837) (lf 1062934734143586324) (lf 16980123837) (lf 16980123837)) (lf 2105577) (lf 774706001822973982)) (node (node (lf 127004935774343) (lf 774711499985092648) (lf 127004935774343) (lf 127004935774343)) (node (lf 1663051) (lf 6789032397843495747592) (lf 1663051) (lf 1663051)) (lf 17249050817) (lf 95663954616366))) (node (node (node (lf 10134560903) (lf 954848888546885648) (lf 10134560903) (lf 10134560903)) (node (lf 3154485265) (lf 7822284274044454305838) (lf 3154485265) (lf 3154485265)) (node (lf 1810643) (lf 9002839860469435924516) (lf 1810643) (lf 1810643)) (lf 3457357)) (node (node (lf 7748434236364146507923) (lf 116553870278672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543157) (lf 698139315229851656) (lf 4362543157) (lf 4362543157)) (node (lf 15906676933) (lf 1108015258624966764) (lf 15906676933) (lf 15906676933)) (lf 105564055535632)) (node (node (lf 10551816850382935736334) (lf 6715371534432717832222) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1581247) (lf 90170356252708) (lf 1581247) (lf 1581247)) (lf 139104664461493) (lf 954849988058832926)) (node (node (lf 31338833174537) (lf 7822284270745919422504) (lf 31338833174537) (lf 31338833174537)) (node (lf 14430150867) (lf 8560262102494514708488) (lf 14430150867) (lf 14430150867)) (lf 3293449) (lf 1135006073083625524)))) (node (node (node (node (lf 1106053) (lf 105564055797824) (lf 1106053) (lf 1106053)) (node (lf 828755251310133384) (lf 6715425585324827770924) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 121510330671253) (lf 9002839847275296391180) (lf 121510330671253) (lf 121510330671253)) (lf 3359007)) (node (node (lf 11342520453) (lf 864783491727163408) (lf 11342520453) (lf 11342520453)) (node (lf 64325255864341) (lf 864790089333997620) (lf 64325255864341) (lf 64325255864341)) (node (lf 138553297895580) (lf 7305793459875714990136) (lf 138553297895580) (lf 138553297895580)) (lf 3539297)) (node (node (lf 1237015) (lf 9297870667660967264284) (lf 1237015) (lf 1237015)) (node (lf 516123) (lf 828747552983023628) (lf 516123) (lf 516123)) (lf 16577781927) (lf 774708756574732316)) (node (node (lf 29140078370853) (lf 783713203023888414) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 1044942876092203076) (lf 1728707) (lf 1728707)) (lf 7852597337) (lf 878300894926897196))) (node (node (node (lf 1409392645) (lf 116561319460940) (lf 1409392645) (lf 1409392645)) (node (lf 7315234829) (lf 864785692898099244) (lf 7315234829) (lf 7315234829)) (node (lf 135804250415315) (lf 1153012773601722382) (lf 135804250415315) (lf 135804250415315)) (lf 3178801)) (node (node (lf 81000834017446539126980612) (lf 810743593928343568) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002857884217955877012) (lf 864791190456238134) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1892581) (lf 1153055657374416952) (lf 1892581) (lf 1892581)) (lf 3342703)) (node (node (lf 12416376981) (lf 7084333436405832597532) (lf 12416376981) (lf 12416376981)) (node (lf 4362575917) (lf 891797947900542990) (lf 4362575917) (lf 4362575917)) (lf 16980484325) (lf 954852741669879836)) (node (node (lf 8412526037914533249156) (lf 963857187447832606) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503909063) (lf 118755511091288) (lf 15503909063) (lf 15503909063)) (lf 1153060609204256956) (lf 810743601377476654))) (node (node (node (lf 1105927) (lf 1135024762163740739) (lf 1105927) (lf 1105927)) (node (lf 25841409253391) (lf 810743595539005486) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510288981) (lf 1153055654958497812) (lf 6510288981) (lf 6510288981)) (lf 3506497)) (node (node (lf 11745222795) (lf 864791188308672528) (lf 11745222795) (lf 11745222795)) (node (lf 7010591510958326464662) (lf 963875879816708160) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7047258181) (lf 9076861042636729712710) (lf 7047258181) (lf 7047258181)) (lf 98966985793588)) (node (node (lf 1286299) (lf 9298023790048298139676) (lf 1286299) (lf 1286299)) (node (lf 12684992669) (lf 882790749182656534) (lf 12684992669) (lf 12684992669)) (lf 16577880275) (lf 810734798842003486)) (node (node (lf 8486322024707362447522) (lf 6715398561528040243240) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59928551661581) (lf 7231952413996934955016) (lf 59928551661581) (lf 59928551661581)) (lf 3219847) (lf 819754099167117364))) (node (node (node (lf 11208351879) (lf 756691601501437968) (lf 11208351879) (lf 11208351879)) (node (lf 4362444841) (lf 963865983540854830) (lf 4362444841) (lf 4362444841)) (node (lf 1728667) (lf 1153040262869221412) (lf 1728667) (lf 1728667)) (lf 3424597)) (node (node (lf 10182836931262867980292) (lf 117653516156944) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115288719541) (lf 747682759421771784) (lf 106115288719541) (lf 106115288719541)) (lf 15369543845) (lf 10939334672)) (node (node (lf 10671546511) (lf 6641602572536254922782) (lf 10671546511) (lf 10671546511)) (node (lf 12819226783) (lf 882796796832153638) (lf 12819226783) (lf 12819226783)) (lf 1135041812513980596) (lf 107212987695134)) (node (node (lf 2751766537) (lf 954855485617012776) (lf 2751766537) (lf 2751766537)) (node (lf 1744981) (lf 1153049057083326472) (lf 1744981) (lf 1744981)) (lf 3162383) (lf 878307492667850806)))) (node (node (node (node (lf 1138823) (lf 1135012667535679552) (lf 1138823) (lf 1138823)) (node (lf 1044936279962468488) (lf 7896017206044386557996) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 9002984002601856041108) (lf 9002893890470824935436) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3178789)) (node (node (lf 11476770955) (lf 92365419511824) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593337364) (lf 864790090944610356) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1585320401457348696) (lf 7969885253729721565240) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3309929)) (node (node (lf 10256777044238822162438) (lf 6420241642551826022428) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548467) (lf 1044920335097200652) (lf 1548467) (lf 1548467)) (lf 13282128667113555558440) (lf 878297595318222876)) (node (node (lf 88255274414894044026257412) (lf 810734800788160542) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926090784102505085681668) (lf 1107993270875504708) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1693418338862694456) (lf 878307491996762156))) (node (node (node (lf 4630683653) (lf 138546787221571) (lf 4630683653) (lf 4630683653)) (node (lf 130304812884109) (lf 94564443029548) (lf 130304812884109) (lf 130304812884109)) (node (lf 135804116066455) (lf 8560262105793049591822) (lf 135804116066455) (lf 135804116066455)) (lf 3424565)) (node (node (lf 85771370446980) (lf 95662612267024) (lf 85771370446980) (lf 85771370446980)) (node (lf 31339772698647) (lf 100062001201206) (lf 31339772698647) (lf 31339772698647)) (node (lf 1876131) (lf 8560262135479863541828) (lf 1876131) (lf 1876131)) (lf 3449251)) (node (node (lf 14564139159) (lf 783712103512260636) (lf 14564139159) (lf 14564139159)) (node (lf 4094074909) (lf 85221681512462) (lf 4094074909) (lf 4094074909)) (lf 201218077835366) (lf 963877533110681628)) (node (node (lf 88858040197222780681601030) (lf 1134993975838081054) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 40136939708425) (lf 1099005862830047336) (lf 40136939708425) (lf 40136939708425)) (lf 2097398) (lf 878307492130979886))) (node (node (node (lf 4764803079) (lf 138551552344160) (lf 4764803079) (lf 4764803079)) (node (lf 855780147877691534) (lf 9297969756748374245422) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14564376788) (lf 7969885235038023893014) (lf 14564376788) (lf 14564376788)) (lf 3293509)) (node (node (lf 11745353871) (lf 100062001020944) (lf 11745353871) (lf 11745353871)) (node (lf 9076653869361651826838) (lf 138546787385416) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852564549) (lf 1153049062452035672) (lf 7852564549) (lf 7852564549)) (lf 92369915805712)) (node (node (lf 1286173) (lf 85768350040092) (lf 1286173) (lf 1286173)) (node (lf 4362592311) (lf 85222218383382) (lf 4362592311) (lf 4362592311)) (lf 8389566549) (lf 864780749256523806)) (node (node (lf 1384489) (lf 7895990182247599030312) (lf 1384489) (lf 1384489)) (node (lf 100344827939107644646129676) (lf 9002839845076273135624) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 3416479) (lf 878307492533633076))) (node (node (node (lf 13356032135) (lf 819741997224149008) (lf 13356032135) (lf 13356032135)) (node (lf 1369119578441187344) (lf 95663954690094) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 6510321749) (lf 9002839861568947552294) (lf 6510321749) (lf 6510321749)) (lf 3424599)) (node (node (lf 14295408787) (lf 116554675683344) (lf 14295408787) (lf 14295408787)) (node (lf 12953526455) (lf 972862740790706184) (lf 12953526455) (lf 12953526455)) (lf 7047274567) (lf 13086851088)) (node (node (lf 1581213) (lf 774706002426953758) (lf 1581213) (lf 1581213)) (node (lf 4362575929) (lf 91269867880486) (lf 4362575929) (lf 4362575929)) (lf 1135041811574325428) (lf 878296496611885096)) (node (node (lf 3825541129) (lf 1134999473396219944) (lf 3825541129) (lf 3825541129)) (node (lf 64327135043605) (lf 8707529812508821061644) (lf 64327135043605) (lf 64327135043605)) (lf 3195157) (lf 100062001127478)))) (node (node (node (node (lf 1597579) (lf 116559171977288) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 819749695282135084) (lf 11611234443) (lf 11611234443)) (node (lf 65426915254343) (lf 9003056020057410568204) (lf 65426915254343) (lf 65426915254343)) (lf 3309861)) (node (node (lf 1155085) (lf 819749693805658128) (lf 1155085) (lf 1155085)) (node (lf 134702591025317) (lf 963869282075770932) (lf 134702591025317) (lf 134702591025317)) (node (lf 193520556818520) (lf 972878681964478520) (lf 193520556818520) (lf 193520556818520)) (lf 3244397)) (node (node (lf 10671546503) (lf 774704902646890524) (lf 10671546503) (lf 10671546503)) (node (lf 1564843) (lf 1107970729880502284) (lf 1564843) (lf 1564843)) (lf 7449976939) (lf 819744752848519196)) (node (node (lf 99517145063557) (lf 9297978755151535980574) (lf 99517145063557) (lf 99517145063557)) (node (lf 125358554259650) (lf 1062958374113345606) (lf 125358554259650) (lf 125358554259650)) (lf 2072701) (lf 94568939356204))) (node (node (node (lf 11074084997) (lf 963886881576763476) (lf 11074084997) (lf 11074084997)) (node (lf 1062952877763674252) (lf 7896161321232462676012) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1108003719927611542) (lf 140747018715150) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3211577)) (node (node (lf 94568470126724) (lf 1135002771930857488) (lf 94568470126724) (lf 94568470126724)) (node (lf 93694038668630720082395158) (lf 105559559307328) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1990891) (lf 1153049061109858372) (lf 1990891) (lf 1990891)) (lf 3375485)) (node (node (lf 14564139157) (lf 7084369465202851627036) (lf 14564139157) (lf 14564139157)) (node (lf 8389107741) (lf 882790749048438804) (lf 8389107741) (lf 8389107741)) (lf 201218077802542) (lf 1134996726765027356)) (node (node (lf 96218610196615) (lf 6420241649148895789096) (lf 96218610196615) (lf 96218610196615)) (node (lf 57730333745221) (lf 134150821412974) (lf 57730333745221) (lf 57730333745221)) (lf 2015422) (lf 95662612439086))) (node (node (node (lf 2617434119) (lf 810733698323546128) (lf 2617434119) (lf 2617434119)) (node (lf 104465350049934) (lf 819750796135940142) (lf 104465350049934) (lf 104465350049934)) (node (lf 778323) (lf 1153055655092715542) (lf 778323) (lf 778323)) (lf 3293511)) (node (node (lf 1140973577) (lf 954868679756480528) (lf 1140973577) (lf 1140973577)) (node (lf 31339772813353) (lf 138546787385420) (lf 31339772813353) (lf 31339772813353)) (node (lf 16443580645) (lf 140751984771160) (lf 16443580645) (lf 16443580645)) (lf 98966985670672)) (node (node (lf 10537312397) (lf 963856088607408156) (lf 10537312397) (lf 10537312397)) (node (lf 4228309023) (lf 891802896575283236) (lf 4228309023) (lf 4228309023)) (lf 139104664576213) (lf 107212987498526)) (node (node (lf 57727112241189) (lf 9297969753449839362088) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630351) (lf 1153029265873731592) (lf 1630351) (lf 1630351)) (lf 3383707) (lf 963869282075697204))) (node (node (node (lf 40134926016521) (lf 954849988058529808) (lf 40134926016521) (lf 40134926016521)) (node (lf 12282405043) (lf 963865984212058158) (lf 12282405043) (lf 12282405043)) (node (lf 8389369941) (lf 7969885243834116915238) (lf 8389369941) (lf 8389369941)) (lf 3539291)) (node (node (lf 14295474325) (lf 138546787385360) (lf 14295474325) (lf 14295474325)) (node (lf 12416622761) (lf 1098963530357309448) (lf 12416622761) (lf 12416622761)) (lf 7449927719) (lf 6442999824)) (node (node (lf 319523) (lf 9297933719155262193694) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 1062950677531951160) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16577880247) (lf 107213658619944)) (node (node (lf 92919941079177) (lf 6715398563727063498796) (lf 92919941079177) (lf 92919941079177)) (node (lf 134704738771155) (lf 7305649320498383061004) (lf 134704738771155) (lf 134704738771155)) (lf 3211543) (lf 107215269199936))))) (node (node (node (node (node (lf 548871) (lf 963875884313002048) (lf 548871) (lf 548871)) (node (lf 101716168319113) (lf 7895990184446622285868) (lf 101716168319113) (lf 101716168319113)) (node (lf 121510599237781) (lf 7305739392490930634764) (lf 121510599237781) (lf 121510599237781)) (lf 3473693)) (node (node (lf 9740205152083120300038) (lf 783718697226534928) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1482805) (lf 7822239241346715402292) (lf 1482805) (lf 1482805)) (node (lf 16980353237) (lf 9076861025044543668262) (lf 16980353237) (lf 16980353237)) (lf 3473761)) (node (node (lf 117110136348821) (lf 7822131141761518780444) (lf 117110136348821) (lf 117110136348821)) (node (lf 499739) (lf 698140415009931276) (lf 499739) (lf 499739)) (lf 15638257863) (lf 734173611149213724)) (node (node (lf 1400995) (lf 783713201681711134) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 972885277557686299) (lf 1614019) (lf 1614019)) (lf 7986913385) (lf 878297596391964716))) (node (node (node (lf 1409359877) (lf 13087014984) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 864785691555921964) (lf 1417261) (lf 1417261)) (node (lf 103366625961301253300994070) (lf 7969669057857863204878) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3260711)) (node (node (lf 42334217707533) (lf 963864884028997648) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857885867424759972) (lf 864791189114060854) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 876647) (lf 9003074058645175894072) (lf 876647) (lf 876647)) (lf 3244399)) (node (node (lf 118209782210711) (lf 9297933718055750565916) (lf 118209782210711) (lf 118209782210711)) (node (lf 855787295240175770) (lf 747682759824424974) (lf 855787295240175770) (lf 855787295240175770)) (lf 13429720636300764741676) (lf 85766739353628)) (node (node (lf 6641602578041397330052) (lf 864777996316704798) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027664485213765386246) (lf 1044953871208480856) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 114852565098911132447113276) (lf 1135001675037114412))) (node (node (node (lf 11074183301) (lf 1135023662652096579) (lf 11074183301) (lf 11074183301)) (node (lf 3154436111) (lf 1135001672419639340) (lf 3154436111) (lf 3154436111)) (node (lf 6510288983) (lf 7969885233938512265236) (lf 6510288983) (lf 6510288983)) (lf 3375425)) (node (node (lf 9961448974183116652550) (lf 963869282075574288) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 135801968418983) (lf 1135012667535753280) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876069) (lf 8707836089169320017990) (lf 1876069) (lf 1876069)) (lf 3506557)) (node (node (lf 972878684649324680) (lf 7822284264148849655836) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12685058221) (lf 85222084165652) (lf 12685058221) (lf 12685058221)) (lf 1990771) (lf 878296495940796446)) (node (node (lf 100617059360903) (lf 7822194198753371848744) (lf 100617059360903) (lf 100617059360903)) (node (lf 1925323) (lf 9002650693891923230728) (lf 1925323) (lf 1925323)) (lf 3162371) (lf 107214061436974))) (node (node (node (lf 11208302727) (lf 963856087935844368) (lf 11208302727) (lf 11208302727)) (node (lf 4362461225) (lf 7896071250339426730030) (lf 4362461225) (lf 4362461225)) (node (lf 1810635) (lf 7969876235535350530084) (lf 1810635) (lf 1810635)) (lf 3490125)) (node (node (lf 1220629) (lf 117653516124176) (lf 1220629) (lf 1220629)) (node (lf 3825639465) (lf 666607519896076296) (lf 3825639465) (lf 3825639465)) (node (lf 15906676901) (lf 9076897092324469669996) (lf 15906676901) (lf 15906676901)) (lf 105557613084688)) (node (node (lf 10551960965571011592206) (lf 7084306415907579953182) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819292335) (lf 1107975678689460260) (lf 12819292335) (lf 12819292335)) (lf 139104664330421) (lf 954870333990141982)) (node (node (lf 57728185999399) (lf 7896071247040891846696) (lf 57728185999399) (lf 57728185999399)) (node (lf 16309199059) (lf 972852293685411848) (lf 16309199059) (lf 16309199059)) (lf 3326217) (lf 1135006070465912884)))) (node (node (node (node (lf 1138821) (lf 105559559266368) (lf 1138821) (lf 1138821)) (node (lf 1044936279962468516) (lf 7084360466799689891884) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 134704470204565) (lf 1153022669072302092) (lf 134704470204565) (lf 134704470204565)) (lf 3408159)) (node (node (lf 92368171745412) (lf 92363808899088) (lf 92368171745412) (lf 92368171745412)) (node (lf 64324987297813) (lf 864790089602433076) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510338135) (lf 7969876246530466807864) (lf 6510338135) (lf 6510338135)) (lf 3162467)) (node (node (lf 30238650327059) (lf 6346436651858344083484) (lf 30238650327059) (lf 30238650327059)) (node (lf 1007679) (lf 882790748511567884) (lf 1007679) (lf 1007679)) (lf 15503777959) (lf 878296495806578716)) (node (node (lf 88253503491431971867082756) (lf 9297942726354516951070) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 1062957274601717828) (lf 1613893) (lf 1613893)) (lf 7852597305) (lf 819749693805658147))) (node (node (node (lf 2483134469) (lf 117653516156995) (lf 2483134469) (lf 2483134469)) (node (lf 59926403915789) (lf 9298023798844391161900) (lf 59926403915789) (lf 59926403915789)) (node (lf 135804250415303) (lf 7969822180245194080270) (lf 135804250415303) (lf 135804250415303)) (lf 3211569)) (node (node (lf 95118293049483) (lf 819750793317302288) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857885867424645268) (lf 9298023804341949300790) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1925349) (lf 7969885260326791331908) (lf 1925349) (lf 1925349)) (lf 3482023)) (node (node (lf 1237129) (lf 783712102170083356) (lf 1237129) (lf 1237129)) (node (lf 4362575901) (lf 972862741193359374) (lf 4362575901) (lf 4362575901)) (lf 15906676909) (lf 954870333855924252)) (node (node (lf 8412526040113556504708) (lf 1134993975838048286) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 140751984877656) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1153060609204125884) (lf 864786790262095907))) (node (node (node (lf 1006706695) (lf 1135024766928781398) (lf 1006706695) (lf 1006706695)) (node (lf 61026049810471) (lf 7822230230848925761582) (lf 61026049810471) (lf 61026049810471)) (node (lf 5973385289) (lf 8707601875600417259542) (lf 5973385289) (lf 5973385289)) (lf 3522881)) (node (node (lf 96217938911367) (lf 100060390408208) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076653869361651925158) (lf 9298122889031309770816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7047258149) (lf 1153055658313941062) (lf 7047258149) (lf 7047258149)) (lf 89620666875920)) (node (node (lf 1302683) (lf 954848888547246108) (lf 1302683) (lf 1302683)) (node (lf 16980091053) (lf 891797948437413910) (lf 16980091053) (lf 16980091053)) (lf 16577880243) (lf 878300893987373086)) (node (node (lf 8486285992611741450374) (lf 7084333443002902364200) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249052438445024641036) (lf 7305739390291907379208) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 3260675) (lf 819754092724666420))) (node (node (node (lf 13355835527) (lf 774706000279355408) (lf 13355835527) (lf 13355835527)) (node (lf 3020234769) (lf 1135002771931070510) (lf 3020234769) (lf 3020234769)) (node (lf 1663131) (lf 9076861023945032040484) (lf 1663131) (lf 1663131)) (lf 3539285)) (node (node (lf 10182981046450943836164) (lf 6443073552) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107974313) (lf 828747552714588168) (lf 101717107974313) (lf 101717107974313)) (lf 9003074085041038983332) (lf 4832387088)) (node (node (lf 855771350710796430) (lf 6715389548831227346974) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564847) (lf 891803996086911014) (lf 1564847) (lf 1564847)) (lf 1135041812513849524) (lf 1134993975838007326)) (node (node (lf 7046766629) (lf 963862685005971496) (lf 7046766629) (lf 7046766629)) (node (lf 51133264076821) (lf 9076861008551869251592) (lf 51133264076821) (lf 51133264076821)) (lf 3244303) (lf 100060658950198)))) (node (node (node (node (lf 1335431) (lf 1135014321366990912) (lf 1335431) (lf 1335431)) (node (lf 1044936279962452104) (lf 810742497369554988) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 9003002017000365523092) (lf 7969885229540465754124) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195173)) (node (node (lf 13624254603) (lf 1134999473395925008) (lf 13624254603) (lf 13624254603)) (node (lf 101716973740197) (lf 9298023803242437673012) (lf 101716973740197) (lf 101716973740197)) (node (lf 1585320401457348696) (lf 8560181064089500958776) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3342697)) (node (node (lf 10671546515) (lf 6641602571436743295004) (lf 10671546515) (lf 10671546515)) (node (lf 1548459) (lf 1062934733606715404) (lf 1548459) (lf 1548459)) (lf 15638257833) (lf 810737553593761820)) (node (node (lf 99517413531813) (lf 9297969747952281223198) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681079912863791333380) (lf 140750642962500) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1693418338057388088) (lf 94568939323436))) (node (node (node (lf 4630814725) (lf 138551552344140) (lf 4630814725) (lf 4630814725)) (node (lf 846771849111306380) (lf 963864884029259820) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 972895731106496662) (lf 9002983963562884136974) (lf 972895731106496662) (lf 972895731106496662)) (lf 3506485)) (node (node (lf 94567463469188) (lf 954858784151683088) (lf 94567463469188) (lf 94567463469188)) (node (lf 65424767508519) (lf 1135007169977778230) (lf 65424767508519) (lf 65424767508519)) (node (lf 1990887) (lf 8707836088069808390212) (lf 1990887) (lf 1990887)) (lf 3539321)) (node (node (lf 1220745) (lf 9297942725255005323292) (lf 1220745) (lf 1220745)) (node (lf 8389107765) (lf 738675560972320788) (lf 8389107765) (lf 8389107765)) (lf 1648378493627318318) (lf 89620667432988)) (node (node (lf 88859811084653856798556166) (lf 7896161313535881281566) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745223) (lf 129752774852716) (lf 57730333745223) (lf 57730333745223)) (lf 17181884606) (lf 107214061240366))) (node (node (node (lf 1543626759) (lf 711654505045000208) (lf 1543626759) (lf 1543626759)) (node (lf 104465350082726) (lf 7084369475098456277038) (lf 104465350082726) (lf 104465350082726)) (node (lf 778333) (lf 8560262110191096102934) (lf 778333) (lf 778333)) (lf 3162439)) (node (node (lf 783713206178758790) (lf 1135007169977434128) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653868811560468630) (lf 116554675683404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852564517) (lf 9076861052532334362712) (lf 7852564517) (lf 7852564517)) (lf 94568939094032)) (node (node (lf 10478164998020038606868) (lf 1134992876326453276) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592303) (lf 747687708499165220) (lf 4362592303) (lf 4362592303)) (lf 8389566517) (lf 864777994370547742)) (node (node (lf 2751782949) (lf 783718700582027304) (lf 2751782949) (lf 2751782949)) (node (lf 12249124504285601103884) (lf 7305793433487435923464) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 3449251) (lf 107214463926324))) (node (node (node (lf 7305658333200028598407) (lf 864777994168942608) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1369129474045837328) (lf 1135002771931103278) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 6510321741) (lf 1153022670817132582) (lf 6510321741) (lf 6510321741)) (lf 3539287)) (node (node (lf 99516339626131) (lf 1135023662652096528) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416639145) (lf 1044920334828765192) (lf 12416639145) (lf 12416639145)) (lf 7047274535) (lf 116553870237712)) (node (node (lf 12886196380) (lf 7822194193255813709854) (lf 12886196380) (lf 12886196380)) (node (lf 1441187619047702584) (lf 882806692436803640) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 2023543) (lf 783718705078321192)) (node (node (lf 7046897705) (lf 954855486422417448) (lf 7046897705) (lf 7046897705)) (node (lf 102762974726248130400632900) (lf 9002677717688710758412) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3277077) (lf 107214598307894)))) (node (node (node (node (lf 1335443) (lf 116561319460936) (lf 1335443) (lf 1335443)) (node (lf 15772000427) (lf 7896026213243641315372) (lf 15772000427) (lf 15772000427)) (node (lf 48934106488855) (lf 9003074034455920082956) (lf 48934106488855) (lf 48934106488855)) (lf 3326245)) (node (node (lf 15944059559947) (lf 864785690750451728) (lf 15944059559947) (lf 15944059559947)) (node (lf 134702591025301) (lf 1135006070465986612) (lf 134702591025301) (lf 134702591025301)) (node (lf 193520556802136) (lf 9002983986652628320312) (lf 193520556802136) (lf 193520556802136)) (lf 3309933)) (node (node (lf 12282224791) (lf 774704902915325980) (lf 12282224791) (lf 12282224791)) (node (lf 1564827) (lf 140747891376140) (lf 1564827) (lf 1564827)) (lf 15906726091) (lf 819740898585133084)) (node (node (lf 125906229469349) (lf 864777994706092062) (lf 125906229469349) (lf 125906229469349)) (node (lf 116561454579844) (lf 108862053924934) (lf 116561454579844) (lf 116561454579844)) (lf 14020088513050675347548) (lf 107213927055404))) (node (node (node (lf 13221568645) (lf 116559172075604) (lf 13221568645) (lf 13221568645)) (node (lf 8707709974640019669132) (lf 954857685445673004) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1777753) (lf 9002749779680795328532) (lf 1777753) (lf 1777753)) (lf 3277113)) (node (node (lf 1171471) (lf 819754091852234768) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855654) (lf 1135012667535720512) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1925315) (lf 9076861041537218084932) (lf 1925315) (lf 1925315)) (lf 3391869)) (node (node (lf 1515657) (lf 7822239228152575868956) (lf 1515657) (lf 1515657)) (node (lf 12953559221) (lf 972862741596012564) (lf 12953559221) (lf 12953559221)) (lf 17248919785) (lf 1134992876326379548)) (node (node (lf 127005338443943) (lf 6641602578033813061672) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166948361) (lf 135250333057134) (lf 48933166948361) (lf 48933166948361)) (lf 2105597) (lf 107214061273134))) (node (node (node (lf 4764917767) (lf 819740897712504848) (lf 4764917767) (lf 4764917767)) (node (lf 855780147877691534) (lf 9297978763947629002798) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 778315) (lf 7969741127546529169444) (lf 778315) (lf 778315)) (lf 3342663)) (node (node (lf 1140957193) (lf 963875879145439248) (lf 1140957193) (lf 1140957193)) (node (lf 3825655861) (lf 1135023662652194900) (lf 3825655861) (lf 3825655861)) (node (lf 15638241477) (lf 1153055659521900632) (lf 15638241477) (lf 15638241477)) (lf 107214463729680)) (node (node (lf 14832345229) (lf 1134992876326617116) (lf 14832345229) (lf 14832345229)) (node (lf 4228243487) (lf 972867689868099620) (lf 4228243487) (lf 4228243487)) (lf 139104664576181) (lf 86866519416862)) (node (node (lf 3825541159) (lf 7084369471799921393704) (lf 3825541159) (lf 3825541159)) (node (lf 13624729743) (lf 7969885227341442498568) (lf 13624729743) (lf 13624729743)) (lf 3178761) (lf 98966986031156))) (node (node (node (lf 9740061023700435124228) (lf 963857187447488528) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12148170899) (lf 9298122879135705120814) (lf 12148170899) (lf 12148170899)) (node (lf 6241820701) (lf 8560262118987189125158) (lf 6241820701) (lf 6241820701)) (lf 3318163)) (node (node (lf 12147925125) (lf 6346391615862070296604) (lf 12147925125) (lf 12147925125)) (node (lf 12953526441) (lf 1107970729612066824) (lf 12953526441) (lf 12953526441)) (lf 7986798663) (lf 13087014928)) (node (node (lf 352291) (lf 6641611579735509680158) (lf 352291) (lf 352291)) (node (lf 565315) (lf 101165472530488) (lf 565315) (lf 565315)) (lf 16577781975) (lf 107213658783784)) (node (node (lf 128104447402149) (lf 7084333445201925619756) (lf 128104447402149) (lf 128104447402149)) (node (lf 119311307530389) (lf 8707601870102859120652) (lf 119311307530389) (lf 119311307530389)) (lf 3277079) (lf 105564055633984))))))
set_option maxRecDepth 524288 in
private def p22991 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x158e1b585629a5701d46954d3f870e34fa6fdc321063a0b3a161c1170041090610082c2847708ec18b82409b5b00d46d64d3583c634d26fcc4e51bb133ee1b38cfa9bb7019c1008dca8c5719143154d6f83ee14520f3c1e71bb534d60be82491add0b2e0c282cb1a6937de6db85148cb3172c32c4dcb830a372a6fac3f70d0619ae360866a9b5b0dfc2668dac9b6b0e046da439986fe0e620dcc17d0371376e0be84f71bb537ce06c808283a701c40c282cb03a537262718dc8858706141614df1819a00826dac41f0755347e0be8db485870b0c68f4def89ee36f26f6c4cd09e614522eac3f90baa19aa044c54909d202226e5c50d1b95195e2f386570a2937ae32b85e68bcb01fc11685e504ea19fc3194dd180e63742310c6210d7210362ef807e87ff0ffc2384401881a100221ac38900e610d41d74de981ba01fa354c05d0d511a6e35d869a8d63031c2f6c6b90bd91a9e35886a69bcf08b426883cd1bad36fe31682748bff0aec21185ff1b7d379629c862b0c8a1ab26e0c4df08163702320c6cb0c820c426f1c3f1006a03c26dec17d03c236f26dcc41f070207946dc4de1810a35e46ef4db98a0636e46efc2b51b7d37760c28d1e883336840634415882a119420c45058a0a34621d1c387074536e66dc83aa8cb7031c2f7865a8c5b18b431045fb8d7217ea252c4a50942376e15a81b89bb30e1c02283a0810f05f40434dd78a3a149a6eac15d0169374e07181149ba3141c30f4dab87020aec6d58dbf1b7336e432e4dcf886611c26a6c3890a0a35326e6c4fb0a71194e27d83a88a03057402080b489ff01541d442c980aa13fa163c2c705920c9a0e8c18503a10ade32980808113103c14f8570810f140415b4001810e00040444dcb858a07426e0c3871b8137262a485a90ad5371e301860e9b8b088c1934dc3844635c61e385208ca735c43294dc180920e8a6dfc17d0a0606e26a8c5091aa114de28e85369af705f415a8d7b010d36f612381b689ff0e0427f841d075536ee006801909d210241d14db39b6602126dcc67f0c5136de1d48d670d2136d612481b69b67179c322865f07510e9e1c083a69b63114c6d7c3e5087136b61f883988c9f0e1c3274dab89fe108c1d54da98d2a021416ac67f0bc90b4e169831b05a9369e01c8d8e9b4b137428d4d6382f6358a6d1c56b050215ba6d0c6250bdf1ac42f746a982fa038c15a81b90bff045431382af8d5217fa084c19d02120aae15783150555347e03a8d1e9b3f03f424484129b3b0dbc2dd4d9b8aea2a5c19d8a0e8aeb0cc4195832d143115be2ba84b10add36662ab85591595365e27681ae880310042384d958a9215b26c9c54909d215b234bc3670599195e3228696845f1ae432b83a8832305ec017822f0321364604980d69b1f024c05b4d8d8a9215c26c5c18503a714340e9463b8d6a18ea6c4c2390482087405a4d87812602d26c2c153029a02d21f3c3e70aa1360e0c3821d004135b602a8d6c856f0adc0dc4d818a060ea61c083a89aff09f41934d7d86320c9411b4d7b837235e62ed85de9aef018c6b04d759aea232c2aa88c49aeb155c2ac88f69ae7020c30bc6171ae31aec2f046318d6218c26b7c515036e176c348462d8d7218b26b6c3810752020c6b5c6570d72177a336c6b50cd91afe35f85d58baa1a0c24c4d698d861ace2ca85d78bae1aca1cbc37f072d359e35c86569acb05ec0c845a18b3616822cfc59b0b3d152e2a584709ac70a2426780330325358610d809901ad357e2b385ae9abb04840b740bd86e216ea05cc0b9001e02f22b1c5830b7115762b1855d0989116e19d85250b490f5e344868b0c990f461e8845b07ad19d61b285ba885310a433a86109ab716bc2d8854909c613126acc183007a13ac14e820703591736024839e8b97002c2e685ca9aaf025c05b4d5586de16f26a9c4df073935460c282c3040607426a7c4cf0321187e1c4861e8bf30dac2db45d18ba217e26a6c42f075d094e04c825301ad352e14283269a930e2428383ae8c7b34f431e463f8d5218fa6a3c3870306012c0104d4587ca11c22fac6bb0be91a8e35c86a29a872cd42384d419a7a1a4a69fc4ed00960e8232ac67f0ca934f635d86169a3315242c2461f88620eba2e9c5d30c3d026e0a9809a8c1b34643064d3b87ba096a698cd310c19177630685dd1a731a0424d4d3783a614342de4d358a1a0742699c18503a534c636586809a5f035410d825a9a5b346c24d4d2b830a143c0e94d298b7e349e2e18ad08bd71ac42f54d258b862b1256ec5bf15b917de35485f68d3b1ac434e4d238a9215aa690c6bb0ca5347e28781d08ce31b2c3384d1d8c061a0a68dccf10d05346636586bc8ceb175c33a4d178caa19fc30e4d158c6a1ad43024d138aae0cdc2d14d118c6a1ad43614d0f8436095a686c5d90d8d341e19a8d069a17061c0c483269a13086c11e468f8b361a3a683c59b090a155c2d14d0599ea0dda681c6490c071b043014d01832e0d1c11b4cff87160e342384cfd87c610a267dc27d19f3086c1a3832699ef0524242815699eb33c43244a5986ae0d5452c468f890a168a327c4e90745176e35c86208b93176c32744ab8b921a3c2554cf387ca104a678c6c10d7d33be3238ced8d961832304c347047117662ec8608893f052c248835902d1127624f8457093933ae290832508e1) (q (ReplayFast.packedGroup 6 0x344668882949be733c433c4def863a08e26f4c47d0aaa168a6eac5550d1d36d61fe84708d8b09ec32046078c0e0f3a0adc0eb02b5181e33286068c8b191436343d38d8a19941e94d73809234d20d3c047034d35ae086857705a133a60dd825497db144c5f64ce780a60ee428180851ad60eaa672c4d9005d3386270803d0355335e0278de88c2f00d430b8000999b00a406f8d73081532fe267851489ab0fd426a4ca9856a0baa643c027077e381a637c0430355063e144818e989707b426b828f00fe185c0c9453d808e14f261cc1ff035919ce3398424984301141cf440b899e00ba203c4bd095e15c2201cce51c2233a4670840b1842100c2038c6f17df133c2798e09005d128e012804f1be5101e2038cd718720b5434a84a2880f30e42ef85db19ca38442038bef1896321c62dc0531a3d312e61c82d50d2a100c6728ce919c213cc7088d370a2a32fc26384cb0b26012c6738ca9053a07ec0d64c398806102c6108e11080e2fbc32bc0df000110c621886c08947100c6728ce919c213cc70885151a6e131c2658cbf19ce102402583a28833195c041440399d2338420c8c5b094631bc26784028947101c5f78ce919c20f0469f8cbe8833102c6108ce919c2101c5f783bb199a0f0c66b84a319ca187c28783dd190e30e40298251012210647144403881630846748ce1080e2fbc1dd8ccd09460094708805100fe101c5f78ce919c20f0465f83c319ae0eec666840b184200947088bbb0bc2177c69e85db032636d46ea84030b9b0f64215440388060e742e684e918960a3c6734db599d23384672840717de01d40378db49bab101c5f78ce919c20eec6668ce50d820f746dacc871c5230e2215c42b08e1128e2038bef01b23852205cce919c238442038bef09460eec1e183c1199a335c65f80451bb234fc1cf84c7095a13a463783ed0816187c67380291896316c14780e30bcf37bc0c944a39baa38442038bef0bce30e402780850bce30e46728ce919c213cc70885df05aa1a8c34a84a30a29179e2f38db49c5309440f44df78a2a36ce34a82d50001179e2038bef00aa33946748ce109e638442f38045197e13346fb45e7880e2fbc02a8ce51c2236cc61c86530cbe179c0428dd5880e2fbc014802b18de32fc2768dd89b67024c2038bef1b66009c6ea8c4a9c4f13cc6fb4db399d233842038bef00aa33942798e111b6508be11786149c4b137c6ec440f8092103a702c1ff1c090f7e1ef84709a3f13f468f453d8412138414d81ac8a7713f434444a78a76129c29e4e2389b20e5a70bc4fd004a036470b4e218bce021270fc1010551387613e82d09bdf37bc0784e1b87e2345a70cc5071b49385e12880831af206da70ac3dd18711ac635885de9c27143c0e7408181020ea2708c40717de38440f68c6e9c23101c5f78e1103c2321a708c1d5080e2fbc0fc8ce109c206e6284851a810335ac040402f805e08a46b24035806a0a240c9405d80ba0ad40dc44078282101a707c3471a113836283851a99e70404679411b82360392705c4e10355382669e86930a29381e1f88398880f335c203859319c233a62a28ce89a2f13646b28d170731381628484e11c0707440e781ad19f606aa700c31d047937fe27681aa8017038c00581148cb3038c048802d0702196402f4dfd807a069a6f7c5f70c3536d61ee8ccc880f04fc65441e989ee07a40db4395806a0e521ffc40707fd017e02f8db49bbf0d841be4dad8932196e2e786828947128c6d6405b80b6194c125865a9b7b14340e743e7850a0f9a6dcc223098936b612585389b570464010467d83be19f26d0c4f703c6344a1cac3f10729365e1b5832683cf01740f340f981f2039226ac4d5073135ee26686ba9adf091c0db4d13848e344a354c3f11a9d193e28181df0d51103e207864e9a9301a46a442af96ba11c2005c2af0015353e69b84cd006a1a4c69083989a6f133428a4d3589ca0e82689c0c71b4206da315c62b036d1b2e2fb800a8d83143c1d741e583ca35ea35dc4f71a691ae62648d6e8bff01842ff46b580c236e2357c1851a6d1a2e0278dee8d13014c6de44a580ba129233fc0611b5519f60308dde8cf705ec6a7445b8b36116a0abc14902ad05960a5816482d7052c0b545a78b36169a0cac17b0329063e0bd818e832705ec0c94159829205620adc14902b50e561bf839487370dfc1cd4169829605a20b3c14b02cd06d60be81b487570e041d541b782fa06da33cc59b1a25168e2cd85a28b4b166c2d24651877a36b2309c6510c25182e328860a8ccf1a2c34446458d16199a2f3c6450bcd197633f865c8ccb1abc33245f18d5e17c231ac6b50c69173e36085ce86231b0418846638d82198a321c6cb0c8518e636586388bd31aec2f445c78d72171a231c67d08c5190e33c84628b9f19ec23143118c860c42005c5cf0015171e2e3800a8ca7016c32942c987720b226c0c1831b2d064626981909ac701846c04d5d829e35720f8c1f11ac517361c385cc9aa70e1c6a9461f80e6187a129c06d04a503960a880e4844b061c11241cf830a073a0e6c185039905860a68160835f060c0d741ad830606b20d4c183035106ae0c181aa839706140e5439f870e0e7a1d7c389075d069e0c181a682df053c0b7468f867a1a3a1d0c38707410e761c3839c859701c416544358a1610d26a8c0711aa1) (ReplayFast.packedGroup 6 0x36a40bd8c5b161505ee28e8b0909a6008c0f68d651a7a1a4c30e82d50c2a17ec0bd801100263a7c58a8509040634cc3c58b0f06fe3ac425585470a321312758c4fb16220f7466b8b028f172c34584817b0022004c18c83230092137c58282a5098a0a242a3878b095613e42be8b1c9d3f13cc28a83c107760f0c5878b111626012421886c11a562c14583841b056201446e94da986320c9411e8153029e3ac44de47b786320c9411e818b0d72030c74a8da916123a7c0ea81ef03ae2c543db8b0a9d3f3acc581824b011a26f26d4c18b007e0c64192823d0d72030c74a8153029e36a474f81910c321a743188de71d56035c5954eab8496036c13a4e9f807e054c0a78b5b079a280c1258e9381ae2c926d4c03f1d262d6c1e68da89d27075401f81ef03ae36a41e68b8d0f6e2db26d4ce931405030e74a8b1916ca030c74f8afb007e2e441e689c503de075c6d44e9f81862c6406f81ed1109030e2698b19004607540c886190c3a17ac16a8655018600fc57d80df1a870754237846908da335c03f8d4300aa3a6e1ee8b9e81872c64011814f17220f345018975072e030c0468afa818711bc234846d01be0ed40568b9f0186389e1ee8d428d73062c18c8325047a05440a98d47007a1ae45c88b1915f60f3411680df114536a65ba8bb30f6f14240e746b982a605446a3818b007a0c64192823d0a3a1ae46d48b0f15c213443db8b0b039e143c2848b11162a0ed402a81f91c4d1ede0f087b69b5308b46d483cd14062714749c269114536a61168af116722db40e7850f0a122e0c5c683bb03f2270a59cc24903c226f235cc047007a054c0a88d47004607540ce8da9045a2ce457880df0d722db46f5c24909fa014c316c2750c5a06da35cc1d502a605446a381fb03fe2ddc5c684f31bca1ae46f586569bcb0c7c19183bb07862e0c5c48d2b0d82143c30f842f05a12ce6116814d079a13446f38a03123e284434f82490caa0e5c1cd80eb16722b940ff83c1168536a60ea851d007a054c0a88d47161e2b8426887b7161607fc58a84f31d251ede12484fd00a61e666f281b683170c64192823d02a20c7c0a987990306062c6a38eab00420e2474f8eb7045a36a458c8b0f16222c2c74d825704922c541058ae1076a1eda75bc389064a053418f8b17176e2e3c5ce8eb704ae2dcc12487bf01521c5275bc4fb006207540fe81ff15f22ec406f83b500aa020c6f58d369d3f0c64192823d0f32054c0a8818300420534753870f1d760c64192823d02a605443cc81830042062c18f8da904ae3ada3ccc319064a08f40a8831f02a63a547538eb904ae06140108e9f0f322c542a28b1e9d3f053474f4ebb9d3a2c5a75cce951d6f3a5c759846f02a2054c757818500423ad61c483e09d67054c0a780d69d63092c06b8b029d2b3ac474a8b169d6308a41168b629d5f3abc125824716e93abe237846908da2c9c1248d429d5705440a98eaa9d5b35e40414eab8356060c25980209d530d641bb4ea782a2054c3ce879f00413a9675281d703da2bb2752cb5703c22baa751cea303de078c5ab4ea396c2075c5b84ea189ea35b2704ce090cf536a62598389070e05346d4822d0f3e3a7e3878e9d814a1b626d4cb0f16222c2426881ab03aa07f40ff8ae1162a00ac1e0805509ea36a428a479986320c9411e8b1702a2054c58c8e9b030a1e6401081d503de12cc0d58b089d372c6458b84c906320c9411e8151063e054c585825704923a5c1158b090306351c0108b0f07122c4474cc06107661aea74bc15102a61e1c3c180208f3313cc264815102a60614010838707122c3c58883b30a2a1a446b384ff0f323a561158b0889ff06140a8815309fe07540fc8ae1007a008425981aa89ff054c0a88d47161e13cc0c28e9300420e242598b1103560ecc0fe84ff15c13a4e0a981511a8e2c3c011803d15c20f0428a869505aa021466b805516063a461ee8b108f330e2458883b30f31357e243834b1abd3a3e14e81a89d1b02a40ac4e8b83760bdc10a4e8982020bf40a34e87916e112c459464b871a0e2421b463b8c76192a742c22104b53a0e296852909893a062af8565098939fe25b84ad0ae139f60dd86971cf70c8412b4e7988f639c268ec47b1ce2347424c4e779a3a126a73ac46b087139ce0b58d319a621262734c4531cd139c619c80a302b139be0dd825885a707041694e6d86a216ba72bc48b1cad39ae07d82aa84bb0bdc0e0820c84b3097418e825888b711dc35f845a9cc3160c7304a8585ca0b845424e6981fa10426fdc1bb1bf6095a716c2e51c59118e2e484629ccf33c46ea41cd8a1a0732732c4790cf1398e1a285b09cc30494168409b8792026a72fc4e7035510ae21583e0853f0a7c2b6429384f60b7c1494e5d88ea113424a4e5b89d6139c2d94e59874a0f8272bc3510b613956240845a9ca7110c2aa85949ca319b41fd4e4f838e1a5a726c57d0b02392e297852b0989328e1718ca29c930cdc2ad85a29c8f0dac2dd4e4584360dbc12d4e43832e0a92720c4e5074538fe13d8d109c7b06c415f4d11866e34442d146118c76184271dc4e9074138e61b7825700da096a71bc3e901c919be305866e8d6f172435b4e3581f60aa2719c5a9047138c60cb82a69c5f0f9421b4e2d8ab21652715c1b3057d38a603680209c2b14c42d84e11888e12722a5c54b0ae1))) (q (ReplayFast.packedGroup 6 0xc9411e80c3162e063c5c7800515f200f474a80ad173a00ec01e817b16660c940a6831f1d66095c0a288a1123a02945184145968a2d8c18c832307620ecc5d48bb1028a08145be82a503d60a244df417b973a036c45080878762021a056c0c30316001457c803d16c60c64192823d031e2e3c58b819519ca18642f580231d2a00ec5a28bb702f60c7c234846d07ba34ec5998141049602b420883911409065623681d703d607bc5b98b7d176209046ed8d49028a10e20bdcd1707e2021e0a08ba8800b030c18c8325047a062c0c78b8f162e008c008801301be06545b18047000a2ec404382c9078207e4750408781860c64192823d0316063c5c780130022008c58b819516c6011c0028bb1078207e459984a305aa1a546f68bb6800b2e3c0ca8b6301be021c00283b5077e2e745d4850707ba187c5db8b3316a60244125804f0d62108a043c4e108de0c940ea81e103ea2dcc5be850902f614842624005971e06545b184e1168a0e6c2f085df1a4217d42ed8d67000a021c5ce8d6316e607fc0dc408789c2141c0d48d4d0a36100c0ff820916e6021c5be41a9968a2e3c0a6846908da2ea4208839507e228cc054894e800b1384002805500a601445ce8b7316a607fc6e881a917520a1c6f1439b81be1084211808317522d4c02a8dd1173906560f68ce50c3a0b5432b8cd7076a0e6a0c7cb170046012c01f80491d2a2d8c57c8b4503da037c0c784211752108c5a981951762195c03f83bb00a62e742188b72832b008c2118b531ba206545ce442380a201fa210c65719ae0ee41cdcb3305930f745ce418f962e07b42f085df1a7a176c6b38d650816063c25084c709ae2ec45be8bb9072e2ea41648b9d1c32080c5b980531a3e2eda1cbc40907390b2602a83b90592270c1d58bbb05ee106c28242c5827e0a92056c09101b602b213bc40b0c3a0b5432b419580aa01fa0bdc32308da372c21040c3831600440098319064a08f4237831f08d20c8c2368ceb0186095c0bd81d5032a07b40fc81f5072e09dc5b28bb3058a2dfa1cbc32308da2c2458a8b0d058b13842848dcb084509de234846f031611b46758325063e030c12b817b03aa06540f681f903ea0b1412d80230022004c18c823d01be0e5c1cd83cd04ed0e6e11688a2872f0e6c5c684d11bce0f341da869f0caa0e5a1cdc4fb070208b428e850907362d645bb84e109a2379c1e684c50d321e6c2a384aa87371424191846d1aa2372c1cd84e108471314210ce8f0aa10e6e1d2846d087a2d6c5a58b67079a108c51b42c58022004c191846d00962d841cd8b58832b05ec0ea8325063e030c12b846908de11b4675818b0022004c1918195058a0e3c1d481ef03d62bdc577839b8a12137c6e584c51b4a1542162c19515c2062c061817b09a614741218af11bce1a643518dcd0bc906560c5803d1d2a00fc18c8325047a0c7c061825702f6134c0a6846d032a0ea458781ef03d62e345bb8ddb1aa205145ca8b4d171210e42108923146e02944534195864a0c7c061818b007a3a54234846f007614740bd82570486008c18c823d08da06545848de70d321a8c29c84fb1a760aba0cac1d5063211a4191846d03de07ac0ca83cd162a2c1458685091b4a051458d8413055a0fd41478a12832b134428e814d123e149c34c869f0d421a8c32a85d30a720e6c0ca84f109f203ac0e88b3b058a2d22269cafb0c6607ac09f8b7e82f7030c0c5802302f613fc1d4822b09a6359430a86a30d722bec01f8b908d73090c192831f0a3a14e427d85e5007e34ec5c145e5864a0c7c69d8af289ff0c64192823d04860c7c12d84ff0c6614742f28ae11bce1a6469d86a31b9a2bca2f2c03d1d2a1794584463395f600f45b244ff89a2008c1158d650c2a1864351869d09fe2c6457d85e5879a02344e244ff8a3a14e46f384fb1d21106669e862e87530ea4025803f15d50ea6578803d16b505ee192831f0186096c121818b00460ea474a817b09a6359430a86190d4618c413a8325063e090c06f8b191a76147429c84fb16210ea6192831f0186095c12d824303160c6411e815102a6351c20c80df16321ae469d851d162213ec02a8539075219743554419808e054c0a88d470486008c20c863309fe179435ccb0f076a3a4227fc15302a2351c04185e10bbe178c6908d670c6209d41168b0f160a134426a8b1b09fe2c540ff85091b4918ce58c8b91045a0f344e2819d037607ec5088a1d05be2dfa20cc15302a2351c02a8e911d3608b413a862f0d36379c13bc3dd170505ee011846f08d211b474a8b0901be09d431982d500fe01541ee82ae8187062c18c8325047a1ae474a80c30f6e05ec13b8aeb01be36a420c8deb16ad106635c87b704ee36a40bd8aeb01be0c64192823d0316030c74a802302a6053c20c8d331d3e178c3188eab1d253ac62488e729d3f037c011846f08d211b403f805500a20abc5a581250d811066278850f0a122d745b0805509920eec20c4da995d6075475281f9039e14245b042778f6e1ae413b81d51d4a07b40f781cf0a122bda13bc17b0f6e0c64192823d03161ae40618e9502a6053c0c886190c623aac13b80d715c509de0bd86b91d2a064430c863101be09dc1b98c5b829a1e2e0a7817682f71edc18c8325047a062c35c80c31d2a11a4237846d19d6008c5848ae109a607b46b286150bb6) (q (ReplayFast.packedGroup 6 0xfb411e8e4115e10fd668f8afa875306e4576805b001a0c9418c81d51d4a078c57b8e0b0a8208f21ccc0df03722ba420f8aed029a0c7c1918aef059a0ad44a080a5156506e602d806500ce01a40318399028206e41d4841f027e04dc1fa80db16522c9c3278b2087eb2c34585864f16090ea658880db16590e6658380db164506e658980db165d016e002805b07520e6404681b887530fd40a9815107520084002805b073206e42058543094207f4255822916d112ae0a6870f1d3a3a9a250c325029a0c7c12b8eb31d5e1c5474b80a90f7d102e0a9815107520084002805b073206e41928319046e07f41c4846f064a0c7c25043f582a605441d480210712001402d8399037207545888399161e2c642a084fb162a0ecc26685150d2205046b38b1300be04bc58343a9800a0c9418c814d063e060c0c282370a86095c7598eaf1d2e1c443dd80a9163d0e6627282c5807e0e820dcc3f506320c9402d8399007a08dc0dc83a90076008c0a68141058a2c1459e8b3f0452030c1de8885121e187405286551c450b1623684690076104401e82c5081208a458983bd09a50b1618c814d0646271c48780eb058a26fa1d4c03b007a01e40a6846908da0ea45848b3702822d7c20883f1138e244c051889087eb016c1cc803d037207dc0f7813f16b10e66047805a8373016c0dc840b07e906e60dc8b15064a0c640c18011030a08dc5b08ea304520e621fac1b9171a2c5402d800508d211b41fa84ab098e0f745cd8141026e2e9c2088b430762134e1f889ec89570c9418f825b0955131e02d808f00b606e401e8b6103d604fc5bd44ab88de3acc70983e087eb2ecc5c6832502a20c7c234846d02a62dc412b82491d662cc406d88871d46077c273803d035a2dec0108d5905362ed420b8b4307ea1f0a250c2571d660f82218cb1504522d82204c409161d1086598824716e1102e0a88153070e00fc010440984522d6a201c325063e054c0a7839b84ae035a1ccc15102a61dcc3ba8020872f0bf41064395863e14fc2dd42c982862dea157c53f160109de0418d791a3d031e02986211a3d02ae0c1802081030f74598405b815606e457b805b064a0c7c1ee825b01022c5459880911766092c02780df004a031c2f785e319ad02060ea81e11c262dc202dc0ab03722bdc58a80df004a2ecc002832502a20c7c0a98b9b09f6016c12b8185055e2ecc5cd84fb15ee037c0128b8d076a0154040405b815606e457b8bb3162a054c0a78277030a0b245c683b500b6035c59842c989f62c5406f8025000a05440a982af870e13946a3802116c201240f682af072e2e9c1dc8d6c855f2d0c5b0805501be00946258bb484ef02ac0dc8bb309f62bdc02a8b1501be009419281510632054c5b881e1049206dc31482d501060ed45c68d47046e2d841088229167106e62a08004835300940158b0e832b11bc1f040ad8052009458440ab815a00141928319037208dc13b83c307820eec0558b1316122c3c588802909ca35cc1ce83dd160a10240d48b031636013c62540ab83f20c64191802501be0a7c0558b6517562e44114840b09ca35cc1ce861d168e102416a8bbd055a350c14789be81570f740fc82af01562d7c0ca8b2e855f2d6c0ca8b2a81570f740fc83190646139469a8049073a102415680ab166e2c840cac2290816106475540ab864a0c7c1ee825b01be00940fc814d015608a45928091009e092c42d80a9149a065405480e90f721ef42e540ab81be00940fc82af0bd234f40618b250122013c12580ab0f021e144fd80e90b950abe06f80250bc218bc2118eab04ea2c8c2188eae853f037c01281f908de11a423682af17062e7c5cc8229081613941ce86190c3a102431882d5174209d42118587048609245a78ba303a62dba13bc0050a862c020dcc0ad064a054418f81531a8e06e45708afb15e20ecc57983dd15c6096c06d824b04ee07540f18e1315d909de0a9815103060e24010814d110e216c45a8199048302a444c41b982a605446a38325063e07e41e083bb161e2e445c180df09e60f7412d8b2b0122013c1258d13110e2db40fd8de4832b178403f418f975637b45c44145809e0144597861f164502b60ca80ad0372063c0fc815102a62c4c5d58b99004a037c2798bef00aa2d7c0418d4705aa05145c441b9832a07e4056815102a606e45898bab09e62fbc5af8d47171234dc34a82d509460f7459741b987ba0c9418c831f0646096c0d4888f11663abc2878d330d82187c21782d103f60bcc11b88d904c622820d4c0dd01be2c0a0cac0ad15ea063e002818b8a8605ee18c814d063e053c0bb814306f904b603086ba80b7024406d805a818707bc20540ad82a2054c05680c315c22bc46a38aeb03de2fbc57d40c3887e00142c9858d0b16030c0a981511a8e07e42a18b1f04ee2da2061c46908da2ddc5c98b9701862e52056c43f000a0e3c2c9858d0b1604b40fc80ac825b11a42368aef15fa2c0457f80c389c637242a485a9053e1042056c0050b2604b40568d210d2634dc0028593025a02b469086931bda13d40618b9e825b00ac2c5858d099a178416a8d210d2a0e646f683ed0259051634a8d36825b2efc5e08dc91779030e1ee8b1909462cd2056c1f9005619440568b0d01be128c0418b2900aa0f745bc40ad8cae2c14096808500a22c1a002c18b0632) (ReplayFast.packedGroup 6 0x2c043806500b60abc0368194810f07e40f68b6080170e5400581d503722bdc03281ef15d50196021806480f7160c16b406589ce08cc0d5405f81d61cea005c395001600be006803900b5002e017813f16f6002c0ef8b70805f04fc00581f703c62daa005c0671b0a016a002c005001a00bc5c7805f02f62dcc0058b3300de018c0358b9d15f22d4c1dd83b917622ea471284df1b8236ec58b83a3168a2ee403d802507da038c5b181db09ae0a3c2f3400b82f62dcc02f802f171e0014006832506320c7c19180bf00162d4c032807315f22e741dd83b917622ea47128dc11b762d145dc807b16c608fc156828f04aa091c74a89fa80f737047128325063201ec11e8dfe80f70c9418c8323041208f41548d80801700bc5c78005001a002c03d8af900522d8c27683a080f7002c06c805f005e2e3c03d84d315f22c5c0168086801700bc5c7800b09a6027a005c00b000a022c0178b8f09a62c5c048800b03aa05ec5b98005009a2be40da85df036e03120dac005009a01fa0bec0c508190366002806902f62e740868b73063e0c8c2368141027e2ea421b8b7d059a107c15a88d28017001406c8af900d22e741c0817b16e605f40178b8f009a134c58b8091028204fc09b8ba916fa2d1420f82b5001503660178b8f036a03642698b16836f09445db41b5817e05ec5b98325063e09540f08247110d05ee02f802f171e0014026806d00ea019c5998b9d15f20eec1dc8bb11752389426f85091b8236ec58b8b451772009406c851b03fe312c5b1405f800a05ec03a8b9d070201c45a9806d1666017c57c81b5005e2e3c026814f09a62c5c01280d90946024443c86eb111e17840e085cb021e233a0bdc05f15f200bc5c78005036e2ccc037806b09a62d4c58b802502f506de5b9805f15f206d40178b8f000a01342698b171c2e2eda02fc1b5029e0014026846d00c6019c034806502822ccc5b98b9d16a62ea421b8503083e017c4d688e70cbe030431541b5805e2e3c002804d036a2be4031806700d201940a08b3316e62e745a984d3175204dc0be8503162e19645a241b583f22ec40178b8f000a003471281d5064a0c6411e81ed1c162d8a017c005009a003401781b500da019c5998af901ba0adc0fc81ed03ea2ec45b18b7d09c206dc61c42b7800a06d40338af9005601b459980dd00ea2e74017804d056d06d60178005009a2dcc0da8af90056078426a8b9d0a0612ac0bdcb7315f22e740bd8ba903c201340a18de116f913565b981b515f200bc0028325063e01bc5998255048e0374459417b83c20134281817b09572d4c0358b3301ba3ab434441b596e600bc0028325063e11b4031806900ca05045998255173a2d4c5d48437048e107c5364087826e2d12017c08715f20f041da802b17622e740da8b6309b2001400c800d09422dcc5b181db00e62d4c0378b33009a0c9418c823901ba091c2558b17012200bc06286148957001400684aa836b00140398b53003200342508b7300de2ccc02684e1036a2df41048e0c836b078412382b519ae35e40da4087800a01a40438b9c800b131c00244d3808a3612263c325063205340a980b5008608e405c44ab829a054c05944a98072023a250c15102a6061403a8020856f020c2ef8d670ca62eda0dbc02b0a7a0a745a28bb9056e1352062c17d0bda176c0db81b5018a12a408785c688332e7c5aa8b7502f62eaa205c485067a16921d5ccef06ed0ea60fc888c874b0f041e18b88855f07840fc8b70851b0bec1be4275883209d20dcc09f00b60134006832506322b840dc8ae300da0a34157823d15f208b45768325063e2bec12b8249075207541cc42af855e0a321ccc2491b7e347a146c05b03722b8c0368aed15c2027c146824915f50a36571806d15ee0a3410a8ae3051a01b457681e3009a01bc5798503036e1894318839915f2188c69e80c315d6139c00683a5044e0bf40d743a595c601b457681e3009a01bc57985030c590a360368aed03c601340378af30a0606dc312863107322be4006828d04e906e6570809f00b6013404881b915e601d457683a51b422bda1d2c1b915e60e941d584db1c190fd636580f08753382c1d443ab874a016c0dc8af300ea2bb4123831f017e0c9412a8ae1001a0c6411e8af91c1608b41d4cea513790e9602d81b915e601d45768247063e02fc192825515c2027c18c83a5047a2be41168898874b15040ea805b03722bcc03a8aed15c2024404f804d15ee13dc6894399845a09d2146c2270452397c57541b9874a02fc0ca409f8372027c06d80dd15c1027e0dc805b013e2b84581806f00da01ac5888b0b160e07841cc8b0d0cfa189c314863f05aa0a3458983b90d690a361cc8b0d009a05340a7817702760dcc5828ca9004e0a340428b1b076a36ec5874399814205ec0a18b1282f7107c67340a1804e04e4582409f8372037c57181b901be016c0368aed02fa01bc579838100d62ba402683250632053418f8323029e0e6457a813b02f6050c0bb8ae515de0b341b980e3005a077c15a867d0bfe188c3138aff0bea172c31f809f01420bac0778919051a0fb411e8dc915f90e6606f81b900b601bc579806d15da140c0be838100d62ba4026800d064a0c640a6846d087e107c21b839902722b94071802d07520fd431186290bea172c32e809f01420eac07789230762)))) (q (q (ReplayFast.packedGroup 6 0xa7e0cb80ad05490a6e089849302d10a3e1a38197015a0ab213bc101082901ce039802084bb1214738425182ba0a9211fc0fb06920582117c197042d08261a381a303ff086c11c40c783c2031a0fdc4e9073904b6247812c83ef0dac73041f5811609720f7c3e51cd107a61a48e3483cb0d1c718405980b235ba0d4c3390351021619e808480d301a425441e388fa39220efc4fb049614da025c04b1bfd076e2458e6c8373082c67041b780ea1b020dac04b1b0106a62418e8c832b120c1bb8d031d1904160828160831f06ec34b404d890601320c5c36d01aa05ba0bec21b069a08dc05880af004206f4106806304b105ee0bd84c5050233e20bdc1bf1a1d05162e18674826b123c23d8498812310a40b4402d812200b41fa412d888233f2074c36719d1036608f8369059902b61908315032e08e2050c25704b6024c7144089866237a2042c48502b1020e614841d184d02060ac860b0d92169203fc06d1b1501be1b28abd00de11dc55c406f86ca0dc446c8abd133e12441a9836f14c20304027c5dd02d501360528158806b0dbc2db4029854a03dc6c1402386e205ba005c1fb1b9500160a8815300dd00060028541009a00040148023006a2bd40dc800b000a2bdc57d84f3009e2bcc1c484a11bf201045788ae500ab0ef4354404f88de3962026c0010052001401a8af500462b8c576805915da06e46fc8af115f601342a08af6809b13341de86ba804700d4000802915ea06e4005814d1b0a0f7426980b9004601040218af315e2089c5728aeb0762386a017c2ff041900a6017805b00d200a2017c02f1b0900d60c58004805700dc26c8d64805311bc03183e0800300042a08004804b136401a400180160014192814d063e00940008df900520eec1e083a51706361400680230082010c59e8b5b17220f7412d84cf1656013c06e824b10b601fc06385e10bbe2db469e85fb0a1e1b0469581930c3e106c15880e9022a2d32014c001004a00146fc800b171a36141df8ba7076a2e6c0158325063e0034020808116862ecc1ee8b3104b6013c03f80c70bbe2dc42fd850f0d8234ac30f841b0562374c5a8400180160c9418f8153029e00a40008b7100aa2e6c041800d009a03741cd8b30809b140c02640839b0a009202ac02501420e24014802502a2054c02a8b6100df060c021802080ab0094000802916e2002c02984d3171a00ac04080830bc2348426c8d8500822d0c703861705922e9a000c029004a134c5c6800b00aa0e24250804100862d0c5b084d90102185c0378b7b00a22d4409a8001174e17846908c8681030374040406f805200942698b8d00aa0e24250804316c213640208b430056002c04186170bc22dec6908e0702862e9a02ac005029a054c5cd805516c208cc02180ba80ab01542698b8d0056002c0a684d901722ecc11384fb045e3592014c02500f200140378389010a008c0158029004e12846fc8088810b009403780850712002c06c84a1008a010c05680dd07ba2caa06cc025010a028400580051bf22db42018053165603740418eaf01b102160128085014300346c24085810a13341c7806f0016100c75780a1009e036406e808281b3177c16a85db0d2a07a40be40a1964e036402986ba810b01bc1c480250942010405080dd010a0f7459040858a1e002c06e80d9025a13cc34a8d4f05aa0fc404283dd02890286012806f07121284020800b1b6602846f68b468143002c0378389094200940218db3071e00042f08d21014104b66f680d988de11a42368e26815b2d6c2678b9109e637da050c00b1bda19445b280a10016063a050c4cd0016185c0bd408996b62cf42738065046606bc14d821480df0094005814d00de015427a80891b0a02e40118043044e2d94117867a811313d4005814d0112361405c8023008a010c1138b5b099e3822044c4f500aa002c6db8dec80df002c0a68b9f1b0a134c05c802300862e0c1138b5d1bda350433d404d804635b2012c00b000a016c04f800d009a01bc050806d015a0224585802501060b5434a8d3502f90226005805b014201b4002806f015a0364035804d013e13dc0da81a9004a009c5888b07032a2c64582812d03ca132c5868089163506d602d804d013e002c04185df0bb607a4124805b009a002c27b809f00da01ac5aa841903ca05ee0a18b7e81b3016c026809f162a2dc45d9802504ed02b602d800d01b205ec0568b9a82f70eec0bd4195962a2c1c5858b1d077619fa0bdc3c11a7e2e0a06cc05b001a02b45cd8b1107820f0c14f40ad87760ed469a8b8c814301bc0ca40878b0610f2037c07900b601d40438211063e01bc1928255009a003400580051a6a02845b88b57161602b45b640a180b601340508bb316ca2c645c880ad87823332050c0ad1afa016c026809f1a3e18a416a808302f609444de8409078210c2043c05b00de01d4039804d013e01e404382151a7e002c06c80a1166a2cc45938d7b1655028605085df05aa176c34a817d0d1614ec5d9417d96e22dd46f68b6c81b3002c69f81a902f603641e08b6d169a1a2c31482d5084503660bd81a9162a2d445b8842101b105ee59883c116550366048817c8143020c25180a0818b34b42d2408780b601bc03a800b1d5e0c7c02d806f064a01d412a809f110d002e00281d5072a002c157808700ca016c03a81d5072a) (q (ReplayFast.packedGroup 6 0x108c0cb807104fa07040e182a50052020c0bb4029820600a2041c34704fa053c2f281e5032e18bc40688110a1e047c10b867d05a101c631786510842108c0cb880d10220d1c038817702aa03ec04182a5042e0a0405685091c9501c631786510842108c0cb850f00e114ee097820c884318bc328880d102210840cb820d0c5a143c0bb808b0053065c1a380288a1f065c3178633068e04dc0b882a50a1e252a210c62f0ca2108a0b7c50302dd020e6958197030a0d1c31880670c5a34cc21084b9010600a631f8d01064200a2041c53b1216250c0978141087625740898083184901c610b850900e234ca344c46707c101c603680708cff15ac153467d8a921374262450f890a0cf419080ad1a02148c287465f9ac2364411e462d832e0d1c01d80390c5919662b582ac80e301c40b7463f816218fa319c62f15a20bec319409f99f6000404f8523098d19561b1864e8ca7019c0e84651868e193e2e1837c8c7f0d1c0ae80af09c20a92319c6330c5e349a319c62f15a20d1c1b2837c82f70824295817a8c63019c6c5462f86e60422104c52f041118b6680832105490e76244839c8c3f0dac30f41cb839a34ac0e580710875074e1b881d28c570c8415646298902189e19885a28c3f160c2de44e789ce0a9228bc1bf0a2e187c12c462184360d2c29885b3053a08e20bec0fb069605f2128c14d04a20c9a273c5310159107608082aa8467065c11d417d891639ac0b082330b65042620e810909ce05f46ce461f9b4e08520bec27304e216fc428885513f2291c1b782fd032e05440be44e7883a042423784e70c2f14c42ffc5bf1cad17ee67f8d5a8bdf143412b45ed833a0a922f5c19d05550b0e1b782570a1a0e8208ec11d004633fc161441f8aee35520e9c1d307411076236841d0212107c2f585bf04e2291a2f5c78b19f5139e1358a80883b0424273841d156e179e2df8d9c883b11b41aa8109083a0cbc17083770c92180c0268adc8a7b0d2c0cb85311b1202b407f82a489cf107c236c0bd02ed107e084826b0b7e2a0220ec5bf12bd06f61b681768213042417e842902120bf420e821b1c720dbc0de8d54883b107c08443d18262008a0decdcb1a1d04260de80fb069210742ce810904fa07a415284eb029a35542be853d0961097e1c883d08213107427381bd02e2128407d834906620dbc2148d550aee09c45108a3905c212041bb846d0c8e1924244863919e205842d1855303d204246c7825e837b10742f381bd04fa06ec06c8176837b10742f384e704e224940bb8a2106aa1e843d2836f066206f4170846d06ee1924678868f0aa6042408b80c90bd33a140104117820209fc08b45e789ce10a22d0c12f004605da2a8c1210315143e04e808089cf10742a8834701f60534198836f0bd6139c68585230a5614bc0b884a104e6168436485c906ee143c0bd82e10fed16862d285a1090227ca2a8c41d066217ac2f385e90d8e0d542ec85508bd70dbc67d80010a46139a2f4c36f1a1e061410d83470662179c36386c90bb217241bb850f032e340411c809d0a4614ac297808500021cec0bd45e786de343c722821b1aaa143421885a11a0203fc6c345e5843e0c9a2f1c063011d16861a381970b4114ee48580c112691076237841d0b3a178c29d81768bc70d1c1b5827d029e0e8408f8d0b0b0215f401184a3032e079415280f301fe040428184b30ad5107620e846e822f045c71b450381a2140a20ec347083a0cc413583f114ba065c17083770c9233c40448a7b0202168615282ab015a154c29185a08bc3065c10745df88a60f946cf45d3890a16922e5c35f02d516de0698df082a3054413f8cf8819f121419e858b02ad032606780c88b53068407f82aa856f03041af82b68947036408f84a3039d16361348a688b173434347458788ce0582287c2e90a1d15464a1804d156915360d08d868a8f36440068d8e8a7b15ac2448cfe84a30d1c11882508a770d1c1b5827d029a03ec0f48327054a065c0d1823102c212242b584b70afa0b3c168852780e2073a28ac56b0551139e10484e68a1f0b844f045078aa61652282c11f0315140e065802083a7074c35784a380da008a192c321062e0c9425140c98192008227fc38b1d6913e6140855089e31e843d284c489db0dbc69744e784360d1c687825b1c1e08e40c2809300da131c0cb81a11c0633e425c84e184fe008208ec11d02dd137e095816e89b728b41328a6889af15e472944d5945a0bf426744d38a923552267c26f13d1019603282ac873716041cd41bd837a033c12c443184ae10c412d44cb8a161612219cd5508e2142c2a684330b0912c61b785810afa128a255c0fb0559128e6858db9064d097e13c8321057e06c412f44a186b20d544cd446f84d609c4504441d86ae1072236c331144228fc1aa8d05011110f60368dca886301b40e8442984e609c44e4404b80960ab2211ca6904d227a2210cd611b22340220fc2fd07e110761aa8a5c88330a04193440d82020ab2204c4b1095a1612201c3271a16087c2624297868e0a5a005c34706de086c6878e390472002c2de43f5808a0e8a1f8c27304d6275a1d2c06703950a5e11c8297064d0e861b885bc873b041c0b0439b8afa13121cac3551a090c8e2e4837686331a3c073855308290b261388a16856f124c0b542b186b205aa157c369064d) (ReplayFast.packedGroup 6 0xe74025801513dd012e0a6848919fe0d241b5827d064e0e7404a85bd1a1611ac1e3839b044a15a4737804a84a709f419380951a16094c17882cd008201ac6d544af86d616f42df86588357089425781aa8cb309f41a480fb05e2136a0d5c1ab0cb127be1b585bd0b02187c1d783e093db27844f6896304c625824f6c26704da25aa4f0c49106b239ca4ebc4110a9311ac1f0439983c20e6226dc2a90a92136a28ac16d0a0609fc71b44db89b6145244cc349029a041c1ce8489046233fc15685690989221e333849c910b221444c826d110d26f6138826b04e626f24e2c32d066222aa315c5bf0a3214fc262856b078e18ac290499b888e11444f7495f886a0f824aec48f08491ed602182168f2b27fc19d8a6a8dd31ed43ca82650dd1253e45e8089116d221613182671109250e26084b90b0925061348261113d135e4f589e509ae279a491c8e31bd2237248fca57119a099450d424d86be052c12646cb898212cc2b845d3890e15742d742bd867a180c67880850ba6027436540f78ab203da126cced0c7219040b2824d0579247607e8160919f0d942dc46eb919e1bac55148cf8aae233a0f7c48903dd094e12982c6922736342dc490f862616ba485c27b047f0d7411f48e7890e16c20adc33508fe056a306c1190c190416244834d01620412467c555154121e613d80f6852b0cac14a47c3866216923dfc0451b1d1ef62448d448f7306ec14c47b78aee165234fc39107ed18ee172869e857f09ec1aa84230c760afa3cdc19b041d03de19a80f705951e2e00d801701ad1e162bc84430b291e061a0864e8eeb364c20946eb8ab22b7a365c52304751b161ad86c48d83160c6d846bb821a36c235cc2db08451ad635a8a9505c22a2235ac2e505be2ab2358c285059d1aa60dd83671a1d1a8624383e508a60f7e1ef84368d3f34146834699859634340f146979a1a1422349c183030a083a07bc0eb01ed1a4601c80b485a30a0c168468b85ca0dda32ac11f0045193e17f837c8c43110c71640e98c4203a2317c167021a39ec0c746218642063a308ca4704e22b42306c283031d18162bb8e3c8b1b02fc72245178c1a19e2165c33508fe03ac0ab418b83160b2c14c44d58c92108e1aa83768523086c148429b86ba0a6a160c55708450a462878d0e851b181431a8290847f044c24982c10c2205a2084c36306f903de68a82948107121419e8083010901060218041054902862df80bc805300a4146810901421674694402981ee0bf426a828d0212203440880a1047e16340148e5703b6157c28b8e8289ab0a3408480a10b3a34a4146846c81ef00a414680f689a705743104015802a003405b44b1803a004c05942a78696159c24385b2851b16341b180a10b8a0d2c146404b8692041c02584168533035412c40f7885207ea050c0f7014200a408484d483f7133c51640f785f6028632782a7014216340148109145a204413789e906ce0d240a684b081430a9c31784d30caa0a9c327858d02122044050832104ae0a040c480f70a1d028655e858d064220440148a2d04fe0a040c4834905323674050839d0ad62b240fd84e31a4a029c29283911825028612b8d9d0142143a33ec50d0b09134e32782a70caa0d240a68d0b0b1a3714014810903d203ec40884db09a60d242b584c5073a145c081465586de16322f5c187030a095a153c1750c9d040e1a4839d020e1882050c0a10072085c29f85191b860d242b584c50a2e0e7207bc0f7064209fc12d85b7020617aa07bc349029a17b46e282a9054e03dc0cf85b7098a06fc12c44b184fa06ec0c782cf0256136c258464f8c9e04244a58029021228b4568825d0c161b2472a8ac48c9f0cfc32a858c8c67010402182aa8bdb0d2408185ec8c5f0424568462189b631bc152423f891608fa26dc2a509d60aa2230c6630cd60f3c23083f6855f09f4157446f88de136a2d4c0ff0bd516363178029028a136a2c5ccf50d1d14f62e2867489cf09f40fb44238b1609721f8c3650c9d020e305808284a3065c73540c98a6207fa014c02904a203240cb834705fa03ec27342a39a060dda14bc57907c60246249809084a300a406482fd0a7906f66c8800d1b0d03261f8858d019200a410d85310c420a5c24581bc82fb048c72740c98b1a0424406881107e200a41518151043609440be85a902ee032412d425180520fc41518423091614c412844238b1a086c01483470f1633e414c853104710a8e1b783f084a30d1c151825106420a6411c42a3868e08ec151816087e316341f884228c5b17142988def06f90a5e1a38297047211a414e85b28b1b0bec2c645a7834608e22c6c029068e0d942e0837c8a670d1c2b285330b59142619e804c805314241b780288a13142417e858c8a1300a418d83470b1a065c0f282a50aa618bc0148365063a18cc1a3810101f61424564894b0c1611f419e86c90b4e148c11c458d8c5e00a41b289e90c5e00a41b2858c8a13039c07d894b02f70cf467b409f9c9635c426240298052027c014821b0c5a18bc284880d102205ec287465185c62f4a316c2fb0ca105ee10d8347032e08e4291800102f5143e6aa850d086114266878028884309f416640298c5e108453482690c5e108401482fd13d1108617d802881030cf4242808081071b242d34071816a08da014c62f068e1944408880d0842))) (q (ReplayFast.packedGroup 6 0x11e423b8ac68833106422dc04f08f211dc4cd827311e110664f389af08f227ca1d2c46b0f7e10421bac5bd0832132a0e8c349029a342c27083268397144c53041ab85fa1782007c0fb001e05c41a485bf0b86072c0e882fd0a1e06ac0cb845a835727e431581ab0922013c24d83750d06030467883a48a1f0dbc6aa896304b50dd624d868319e225020e8c00f03a239140e585bf13f2012c0b885c30c561d84248849b0d061a3467885c906e914361358273089a274a25ec44d08a22392122c447089a23ca0e8c0fb001e012c1a484bd1aaa09642868ddd048a074225ec4bd03950e9622688eb114a395447b41cb81f60d242df81cb074a065c17e845b9cd60a94056852f1b450e9600781cb1c8a16fc4fc804b02e2170c22d8545093a225c341868d19e217243b08375074a05041d48a6114ae273c458851300fa19421d4c24b0182223446c88cd0a26328a1d2c3a514c2295c4e7851305c6326a1d2c885074a0ea21bac4af06ea09ac13382e1111512be159894f066209cc6f489d288b716fc4fc85c305b2050c09f8545093a225c341868d0ec233c42e483750752273c53088b10a2603745f243a98496030466983a917cd0dd61ac837706620ace159826b10d90ace4a7827313b1072e07d800f00960d242df81cb06de355412c825b0642136c17e8ddd1b9609161f080150b0d072e24e868d0b921a0467686830a8a03ec2df800f13f2012c0b885c3039612bc32f808d02820e7c122891f05660dd40b2849106ba05a415c850f13fe29ac22d8a628a1f092c442863119b505964b8816513050dd63f6850e856730bc64e8c8f04962984531839114c90916678825302960d643f6849f0cfe0dd44a0824b048a09ac1318bad06220acc44e4941929e09c45028089141519fe129835913de32741bb824b0662282a32fc349042e08540ce8d2b07c2119c6ab8160895f170c069c65f095e250406941cb893a1a142eb868119da27e416c814305fa225c32f891f0ec20a6c33f84af039622161258247190119fe26b894114cd197e4de8884896f12dc256856a8523060c0c4867e80d701ac0318146841311344dc400f801e012c0a685bf0cbe0dbc1488cf90412065c6d182fd1cd5258e19084da8cbf16fc4fc800f017e012c0b883490b86150c32f806300da0e5c44b862b009e1d8244bc7610fdb1fb4758486d84ce225a1cbc197072d1fb64f0835f06ba295a3b0c7ed0ec209ac13989628fdb21c443b826710d91d864c1826912cd19fe26184b50cfd135e26b89de8cb302241988d04801f003c1b78353017e012c0b885bf0b8627e432c862b009e06aa32cceb104a6143e48f89ad1305094e129896b04d621ba129c26304e221c2027c49106b2013a0d5c97304e2113443e416788a2267a0b2c26510ed02661d5816a80ff0d7c758403192ce0b8c4cc400f8b7a0d240a68d0b017e012c0b885bf0b8603ec04c8279064209fc140800f035600c412b85b713f2143c259856b1cd607f40b3868302ca33c4086807f028e124421f8e7313c20d743f64167893a126c248875d089e1d9a0b2c6810d0633b4678807f0922059a03fc7610e8e39543b8403180fe00c412981650cb2270c74382711402113c50249c384c609ac4e3497392e6113c4bb42538282151410a41658b7e27e403f85c3017e05944e1891f1306124412949c393f2278443889c184e225aa0b2c43d02ca247c4d6c35b1d6221dc132897082cb278413180c785c225ba018c39f0aee02fc2df85c30bc600c421f849d0d0633c40638165095d031e24e86850bae1a0431c85bf13f2170c4f6891f018e0b8c069c0d31381031e1ad8e2b0b2a27ac2aa89e48063151c03f80bf028e043425e85bf13f2170c24e86810d0633b46788031018e059448f82e3139d05964fc89e1129e25ac1378962818f170c4f6891f06b60b8c0b28966806331cc64e8c8f18122f4401880df018d10f66398249193906ae0b885c301320c842de85bf05fa10f412b81ab097b196425e89bd1d0d19662e1862b88a2113455d44bd84c6270c13489c6835727e405f81ab13da12be45889cf04de27fa0d5c0bf035508961ad8e2a835727e40d589ed113e09a44e041ab93da034e13082651119003e2de800f0026003406b82570a1e143417e819d011a18ac10b409981f616f41a4814d1a16012c2df832709b6026417e8131028612bc0d580d31b1e058423280e50042130425c864b0b0906ae0d584bd044912be2df83490b7a03ec26d82fd05b205c42bb80bf0096170c1ee89f91412010c0b08465086e12bc32c89ad09361a043468ced0b9227bc15889e6941327e417e82d9055a154c3598a091386271c1398a25089e28a24e3c44d1149270e4e1844f138d282616c89f3141209bc22688dc941311444f149f393de0cb4324864d19e2199c4f949f988f211dc23a8ad893e7168c24d8491135f11444d746b3893a1acc34249ef865a0ddc211827106b221d24d6c491091e26b422789b693cf111c4bc46598cb2124444c835d009d22662238aaa8cb3111c4d244af8cb212bc4f0889912c112be4ef89e7095e259a44cc9e104e221b232cc6591132286c51584af12e122664f0827310dd1966136826f119a237c43b84af8926094e1ae8e72809705c41a4814d04fa0dac1938d0b0b7a15f42c084af073a122467f82530096179444c404b8692) (q (ReplayFast.packedGroup 6 0x2e02585c3001600342d0404b8b7e002c006807909fe01dc02585c30a8a0bf4080806f042a085c0ce819f032e34fc03583e108d6119c1e383c90822105c21f8561098a06fc0e281c303a60344036406b820213fc03a81b700d60f9408d836f0bd103460c280210d5e03e41a98093821a06aa006c00d00ee012c00585bf0b86150c2a283db0125032e140886e812705dc21f814f06e2035406580d102820ffc0b2811d051e045c0c1819d00421ba424e868319e2024c01c86d91caa1c12049c26b04e21e1a037c1830379003603b800b0a86151412d8093016a02e4348800d033a0d1c03781ff06e2047212dc5bf00160f742a2854300ee012c2e1823304b50a0642b81a910f5096e03c817702da035408b82fd02023a247178693011a140c1c386e9082a154c12d849d0d06180c67886270e821c1473887aa84ff09fc36d82630dad09fe138826b0f0509164b881a91209062e1b582cc81f309fc07c411b84fe046a03bc00b0b8601dc0bb407988f211ec23b895680ef012c2e183710742150c0c5807709be008c09984351aba047c1f0840908d6119c2088d3f053901de1d0818b06e2053c02585c307b601dc1ff816501a236f40b6814308a61084155894300f105962028db480f3060c03c851480ef0e840c580d10a86012c2e1807702ca12a414040778742062c1ed83dd029e09142008d3f02da01dc71782f108120a766ec82818476034a122c3a1031615dc0b68101028e105416c85530d661144122828104e609a4530428191b2099c4594245911e274413589e2845f0d1c201420d88f211ec23a895a83971144226881c80d701ac695411d823a085a0dec1850419068627283f4806300c417482e112c903861b5857d0d61012e2e185bf0016012c070411d84220bbc35740e182ee12340a7837107420f4426f8023086a048408f83e108120f2469182ab030604742d483d106e2137c1d080230242047c2048d230556123421a83e10792062c1b8814f0306047403cc1a101a501be1a38233032e07fc0de404b87b60f7405f800b0b7e12342a285430b8605dc0b68c5b074203540658cff08e208bc02582fd0d2601bc0a380790d220234119850304fe0fac26d8329062e35c40e582ab0aa609144fc849d0d061a1c67885f10b460a044918ac7145e029c0704281928209ac13188aa8397170c046839f05fa1a4c0bb83a1033e07f4150839b0396091612d862a839716fc2e1849d0d0633c40e5891f048a0a042c78c59056a320a140cc7f056a315a122cc9d191e31cc64a8c9b099a3a620e5c941087a09ac13182e11139012e0bb83a1091a11c41178577019603540b6804b0172361c3488501068e06840a3823905b20c8415685530d6618ac2868e87089a099c448404b82ee0e8406a848d08e215dc67f8371048a0d1c11d823d1a16068c0d08321043e01bc1cd850309b60fac16c81cb009618aa0e5c49d0d061a143468cf10bae17240e5828111ba238c72988de850312bc159835706620dda0e5c28109ae165c13481ca850309ac257424582ee0354069422f885a11520e8c32f065a0cc449341ab892234c40b44165807a178a094c27d1b2d039650d88cd1a3a24f203bc16d028d01be07f80f30a0501b6129816480d7187c1b583af0b0216f2031c321062e0ab2025c24504e6266a01cc8b504c6228a00ac1430821003e23c84771369002e005814d001e122467f8349073a041c02581710b7e170c0318545002a0414722803908d60f64035843f08a604cc0a0806d00ee08bc24e868319e21a04676850f039a16f418d81e90aa61d8403783a914ce01ce14d8a5680df01bc0398267117a02ae23c862680e7222c14d889280df09cc13589d505362732036c0af069201b418d82a501ca02aa036c0af0692053468581d1046218fa035c48906920e740838d9f00d310442b48dd880730d241ce80af020a05342448cff020e35141f0847100d606dc1f481e9054a06ac1fe818300d201cc0a34015801e002c1a485c300c615141ce806d002a355c01c87b4802b170c2df81710096003c005806306920e7400a8489029a35141f0847100d60ebc21981b703d2142c1fe85bd06a604a412d845100dd096e12d828104c61144459428188a2228212dc27104d6111c5034129893a1a043468ced0b9204a448f8165053628ac46f815184ca299a094c253092205ac442867f025209c417088ae82530b844fe406d82060c6c190825b01a501ae190831b1a8a0dd41f040638692003c2e1800b09120e74083804b029a0bf409881430a860a74031806b04720c8418e82ad0b7a15a468c8dd90a16275a035c01501a635546e5825880c70f946a283d9086d002e0a6800f091233fc1a4839d020e012c0b885bf0b86002c0368d4508e20fa4094810500c60dbc035412987d2369c00a8d8f025218cc1fe814680db0d241ce814d091233fc0838281020a018c1b7815100d7342c2db4063817e3644031806d00d60e5c21f850e85030e946c7854708a601041b78d5506420a042f7858480170d2400781710b860e7405f8489020e012c0a685bf05fa050c20c83db0a863514005850f09c2116c3b0429d9a7e0a7420a450f912e11e423b88f1158e09cc4fa441985b202fc2df85c3074a35146c78547008a355420a85770aa61acc20c84e182ce2264248835d02d633b4340849b0997) (ReplayFast.packedGroup 6 0x5040a1817502e6017c1f9873b0eda210c1438453104e212c07887f706c206440d781ad0f0206f62e2802a83231cec37f83f307120e1c0de87a509620644051828917f62f0c1da8bfc837b0d04316802a83231cec37f8389070e1e9425880a3180a2f141da8c0681e309ec16f8579047d017e0ba805f07e5030e0128826815b0e1c1c68487082101860a6848b19fd017605681e480b309f417682a8807b05d439d40379caa1c3a012c02508a2009401b8449109500de1c4838d01e210da015c05310a9009601e83bd037a00ac1058c6d004a0164030803d077a00dc0ea83871976336420086150bb6347c66e4059807a06f41de802b040a321201ec545005700dc01283bd03aa06f41c3802b00b232d461a8cd109a2334c27d851d0496077c0c8803d0d4a31fc1c98d3d040207f464d81eb18d501660158037004a0e1c1d98c33196e079c1c3802507660ef40de84f5005630cc01b8cb7099207c4633820700b231e41008c8f0c32030a02cc3bd03aa06f41c380590c4634f402e8d64840f00941d98387037a0ef40158c33006e32dc0f8822b18cd07c627a81d503fa31e402c862503cf1a9c0ef8cb880bb00cc02e403d99a214740ea81910a7231fc35281fd0d360e7c6eb402b803206f401b8025077a075400e803d0766334c66884fb0a3a064463f81fd18d60e7c01586150c321a8c34e85391bce090c60c8d9102e21a420c8c4fb063100f61c381bd004a0ef40ea8cb5197232dc27a851d032200f418c8c788323075400e81911b4e1a441a6823902e235da0c8c387196e319c28e8c1103221854351853481e304bc0de40c383e2017609b8c44806f15042a18cd5070e00941d98cba804b0e241c38caf037a0ef40128c7d040a33140fe8c69006e0754009801d00ba030c33d8c17044e02da02ec389037a0e1c65783bd004a31f41008c9503fa31a430d85f70c321a7426c80371996150c09781371992331c62a8c470456375c14480e3072203c2012c389037a009409f8c94804b079c1de81bd05b20e2463481b1070e32bc0ea820f040e0094138802b025e18546648c550bb613f402e4025825e04dc62a8c47056a0094144863d05d5081e1c48387195e136401b8ccb0a7e33246638249045609d40f541e787120ef40de820b198a13dc1038c95025e31540f386250d4e332c2a18cc9198e092429b43bd8026006404781bc873f31ac1158cd0837b0e1c1c481bd073e06da1dbc8870d8d0e7e2a28402836f06dc1dc83c3077e32c20dec3b70a8a0e7c0de43b7870e0e24201439f87120e1c1cf83b187620edc5ed41bd87120e1c0de439f97ae0e5e1de8be086330184124879880a7014c12ec83300a6121412e867907e5097602986c70bb2142437f4181850e0fca03ec3970351014e2228053105a1be420a850880a7004c0aa801d016a0e7c24284b909660e1c0298415079a1bd412e879f08a212743418cf10632102c33c81410a46060400582330a361df403e8bec879b0e7c1e683e8882b0e7c30183e880a70e7c02983e98d060fa2188c4150a11014e24283870c0633c418c843d08d2050402986790301014e678840b0c0602141cf83890032004c1c3800b19662f741dd8cbd198208b406f86d900a60af47028c7a83031b7c28487d682ff05fc0c08310888b0e7c222844b093a399c34144458d320fca1e6c60319e202141e6840a882b029430343f38dfe00a43f143198c0633c418c817a873f209c1f984850712105424e849b073e1244247881f0eba208c0908e2e882b0fcc19e83870d06180c678817b0d1e039c2a984151bd2207a21ec387071a180c678817b0d1e039c2a9841687e710fc40d8827067a12743418603009a1bc21cfc3ed08f20fcc1cf86830936124432581210eb90fce6788603070e1a3c0bd855301ce0fcc20a881e886b159c1fe41eb845607ac6b24423805222521ccc33d1a0a102a029c0530731019e5428aa505be2a3201ec067007a07f404740c589220312202c2e10845064e071803301da17cc2e885db0c3a12940c94403880610145f14419856a1f32145c28905163132202ccb3077e332a201c40317d60ed465d440387620ee45ee4401845600aa1ffc6270b120dda1fec27d05e2387a1facd690c4d0f2e22685550902166c1f1848f1cba1a04341866b19e20fdc2d1859f060e0f2c32143e988a212721e8c32b0d150f262478447093107b619781ec875f0bdc30640c588f203121d4c3671cf90e76197839c874b0cec2d141ed867207b21cfc39f1046110440f439f888a112c41e439d8546056203fc0c100fd0e5e6868e5486eb395444f42ef8182172a159c4911ced0abe341849a80d301a420942a1979a0ecc5e7421f99220ed464b409f898a087c04f429d836e06f65ec81bd17c90a3e235846708250a0619c8156837f060c0df425b868e08e42a6823c842b122c2d941ed867a28ba0f0c3490739074e23d847710c507160a782ae832b0ce40ca41c3865e05620dbc1b7196a0ed466241bf830e08e20dec3b317bd06de1dd83c1195d067e23b84751581067623b847514e1059642c826310b5047608e891b04d6245208ec27104ca24b208dce55126d045e23b847511d503e62ec81a881a300e446d407788f211d4565407588f611dc23a895080d7111c22689b680971dcc138877a801b00345e581d7179100360f681e118bd))))) (q (q (q (ReplayFast.packedGroup 6 0x61400b84c30036204c2b685570bbe0dbc0e587b101ae221461b4229805e17ac115418f85ee01be0c4869300de04bc1248229031e09fa114c12f028214440c2828b0dc21b5c376835505c20cb437d845118e6314415d82288517050413887970f220b843d084510a8a3282124c02f0f260924125c36f0bd50926372822b84ca1ec20f3c48b03cd08a61bb86b70b2d00be1b2802e818b31941158ca68167092c1248c2c80c3155c3a5405b854a0404148402f830e06240178345018900be0178187002e06241bc805a805f08a4017833f0f4e12d4261856d079a0cfc3c483430e1a060c1bd80cf195a31c4073828a805f00bc114405b864e0534059805a805f0dec1a1802f0166060c11680608167004400d80b28453061c0c480c587d20c9a041c0830fca156442240838aae15543ec402f8002342c0178082811f155c39e408386860cfc25a84c306f615b4367870103061b5c1f08083045231c2017c0011a16023c0178363018900be0c28183005d03160c281870ee6099412b8776811f03140088017011d03161a18011003602cc19f8329030a06240c183f506f204bc09b80c902e603145ff8c0318162fe41f98bf4818b06140c180c50452028c6308c63189e0ad438e40c58f4e1e84062874287eb150417f869287e70a2420c43e98022005c00d814d0166016a1f0c7010aae1b72038c3410022061c0c1801b00e10f5e16d82bd09a9062e0c2818903150f363c485570f4d0ef62c18d5486c709bc0c2818704e609a43c9878306c6095a1d9c2db12150eae29485bb06260c742d884670a410e7e17985f8873715fc2da439385b621e21c6c56719e50e2e1d88bd6852f110c14b4389875605a21c3c27d05e20aa21b0c483014a0e72191c48f064509762bf857b04b9033624882ee8137086c05780cd01350c962ab82e507e902d623f80eb01690c8e23a8498845f1af43638ced0bb205ac016c17b005a02120d0c04503420e8c27485b28027004c117409f8026027a18cc0130ba505be009816e862f004c281430b80260c92179c01307350bb60098e4c85d7004c72542b380263a0a150c0131d0109de009855c84eb004c6ad425d80261312010c0130041087e2b78d930821082e197847b056605620f2c1610822104c0228e3a83af0c8418b82a4800b004c002805a803303ec72140138032004a0e7c32f080906f61958ea8835b0d841768e1c8323111c68e40c38cf2111c35f4087867e0792030c22b180100de0998022804b125c00ec6650d0d006601b80610186021c01b8171003200941c4838b07c202fc0274019804a0e2400c838b003a1dc41f0800b01ae1d743a78d5508a2060617285570aee0fd201bc0370b7e021e6ce838900320e2c00e818080a70f5c1bb4037810e00dc0298836825b002c2dd4087804a00dc029847b010e06440d6835505c20e740528704815b16fc7234087804a00dc197847b037a106c1e486810d061a3433886030b92056402681a9013a021c2df80ad1abe0d2c36c85310466383c09689431c0216e2096c4b90032073c1b5827d05e217e425182cd0aee043424f812d0ecd02b62df80ad0f1a0b9475480a10e8d02b61a7803d0a62239c3654087806e014c3824037804a021c39a8e110d061a3467885c9015a06443a08331011219e431384050e5e1c6c2a9872107fa0d1c01b872a810f0094043872104161d042df81d684170e1c1988479080a1924678820a810f0e241c68086837b00941c3860f19da33c434081bd1c221cd40eb85bf0e8211e4105c0890cf2189c397871b0aa6114c13b41d79b3a1c5413586d2837b33b43408647004a11ec029832f079210140c881ad87120e3442787fb010f049404341918b7e00941b9846c83030f8405e80d6804b0e2400c838b003a0f840a287fd1002009423b843f0302035c3ac8d9d092216fc0058495102e1f546f98682830305143fe8025087e200423b80bd0b7e002c40b87d5027b0edc33c40c98a760b32061c47908ee20da056c47b08ee1caa01ec34f0a6216b2015c34f1c29004e01e802b07e60a1c00985bf0079004e72b81db0a621b2c00980fd0159004e1a8848b0026007405b813b02c102d6165866f07f500ae39d802b102200f425f84b90966004c260801d0dfe09ac13887c709e2086c1a78531016a08f201ec03d07e5017e0ef821f17a500f601e881110aa017c06184811065030e1728557066219e468886c906160c8a01ec03d00570324015813d018500ae0de80c900561f1c0c087e300be12e400c81ad0fee34cc17f820b0efe06440d98c40835b1f8c02f84b90966006400982f30efe06b40e78191041631040eb8c3e841712cc260856d0ae2081e24382018b8a14c473141bd819200ac17f81bc83230e1c1c685530aae156442a8191108506f63d287c704c21dfa064c25d10aa02ee1a283f0805700ac0de8363068a02ec327877e81770d140de81810fc6055402f84b3002600740ea81ad021220cc06487a501760634054813917e507f62e28d5e83e333d475441eb8d6e16620f3c35102c107961768dde80b30cfc02c41df85420eec1e08c8c8323121c20b405f8186050c0a0805f1022064441386ff00520fcc259838909820e1c172806110aa15b42ab8bd519260ed464c419187e6017c1c5838d0e7605dc075814f1086014c42a848708e1017e06184b30026) (q (ReplayFast.packedGroup 6 0xd4424581a103ce012420783a309ca0322012c09d004a0f3a13fc385070209fa145c37f07060c4213fc22b0ce509de11385b484eb052c1c283830902118c13440b58ab202d20fbc27d05e207da134c3311d51097613587c0849f0cc42cd814b070a0e0c32186470d7a3aa42c8862684970e141c08113084e19dc309829a812315e41ae8113012109262bb85bc846f0cc41ac83fe846300a4470410783c2041c1a4810304620a9211ac231016d08be01488fc80cb0a9c2b38064845b086c18a828304723424021801a84570e0c1c285ce84530d9c6fd400180020e7a113c00104b9027e000809e842b000418c416f800205ba108c001062d07fe00082f2837f0004176419b800217ea0c5c00105d5061e00082b2830b0004150402f800209da010c00104e9006e0108001805e006c000826d04c2092c3d8401b830e061400d4189801602f20c3c02f0ef606143b9826304961dda017c02f030b089c0004183863e16ea0bcc4790d7e078a085c347025103660cd81fe81af013473c8a3a819f11e42ab8d690cf103261a8821481670b9400840538656014a049c453071901be1ae806e811f0ee41d84081824a1b0203dc5bf075501c61a5843480c313746ca405b863a0c2a029c2db057d004e1a484d28023014c24c400180c201c4000400d816630f41238c888003092c0308187030600040df823b0c120d3c1a6809d001a004c40980110e45004e006809d002609ac1ab808f0e021214172839c8027023c3e48011890a021430586c90cf1000612580610022000418983530a4614c400987c90f760cc424085a50d9217241bb82d905ca016c3d6401384d61c0437983310902169436485c906ee0b64172805b0db90006291853100021eec13586f28003000425d84b5030a061c261818903060c9c009834d001a023c040826b06ae099c38083990daa01ec16c80c90dc102063e486db014a0202008c24b00c200442988235013a1ec429184b5030a130c409859b01021c8c3ff84810dca024c13486bd0ef6033c17b82fd0fd21f442b6835b04f60cdc2ab80d70f161d540a580c10c8230ec1278c2a819f1dec2a08692802301840c38183046e018429187ff00221b92049c189030616942cf83370aa612ac3e840118022204c2408329069a169434b872280e305d4038408386de0c9a03dc32f07ad0186017879300361dcc133824b0f05012e16d827b05290046008834f0a6206fa00fc0c1009d005609c8014802f0cd40264011802e00bc025827304de1e4a006c7d10fca023c00682110f9a0d54114400d8fbe004400f82f70ef201ec0c281830fb6111c0a1813f0019007e008818503120362008c08f00220fb43ef87e5003e11ec030835901060b642c880930315020e3ef808f00220fb43f2801f00c20d64114401f88f61b341978179019e02ac35e86c70d9233b433385c9079210143ed87cd00f61d2c1ac849102d6127c02b80e3045d0046047832f010600443ef87e50fb211ec05586c70d92199c2e483c91cba10143ed84910f9a01ec3a54011803e0044085808f045a08ac428422d810612d4261857305ca08b4172847b065e211468381eb024e1b1c3b183550cce1fc41e4807b107108b6075844d1886050c624422b8d3220fa114c485065e060c1bb812707320e74324822d057a0f32108c2e505c21f3202dc1890306016a0f8c2db03030cc41ca85a2811f023c38e835505c209240c0873d011e1c741988183080a1cdc324847919e202ac33c8553083a1c5a0c0c73d011e1cdc23c81f10e3a06240c182fd0e1606042a985550e5a0404156834704da1c320c0c331030202aa0f8c08f0e3a1cf419887170cf2060636485c90809023e39e81810e0e023c398812503e21c5c0f5873683e306140c4818305e21084189805a83d711e40c7c33105ca07c433c4181830a062406c82f70e1609cc367408f8e7a06140c4808f0e0e036408f836905e21cdc16b871708f2111c0c0408f8e7a063c1788717011e1cdc0e5c4790156065668d83c8831f062c086849306b21cf4198818f0e2e0b941c4418f8e7a12d42618183031e1cb42b5847d07c602242aa844305561b0c0738e50831f06240c18101054a0c4c1a3870d04c617ac38841278b160dda06bc14f039501be0898296803701bc17e812700de063c25a80110986006c09c856d06a2035a0c7c017005e1b94093855300de0b640c281830d9e0bdc09f86e10422144437686fb08a207ac0e74127845608a400b806f05b2063c0b886d70d9e1b841aa81950de501ee1b481850312049c03d42298456005c03782d9030a060c17b82fd027e084413f82290516076c1a8848b0a7e16ca145c02f02ed08a611483770c921b7437d870119e2399213fc35906aa1d4212ac4790931092639686590e7908ae00b802f0dc908a6195832d0f11005e03782fd002d072e1b88d0a802f063c1f4806f05b200bc098801703961e4c3e887e90e4609ec07b880302ee203473c847b0c06182c34186c91a0e204c01186a10792201a0e5c01700de063c16c82710f221c341aa83610f39005e037818f005e0b640c2818702e2005c3c987910e861e243d0835509220cac1bb826b0c8e1e0c676816b017e0dbc12a401784e200bc0c787e900de05c43aa87d101e2201c09c81430022006c1148313002e035e24580b702c1005e40687d1096a) (ReplayFast.packedGroup 6 0x159c3f080251092007442985bf014216d4723876b0aee01d2012c01d10a616fc01285b481ef16ec0c18313033611c428f85b0811709ec16f80f6804b160c3fa801d10a614f440782770dfa000c1aa836110610076418801d000600943e284ed00fa1e8a012c145101e09ac37e401d828a203c001833d0ed60d6400e8493109209dc0938557004a1f8200ec003090a0e0c1c2859b0292190c35e8647028a203c19e824f1d5208dc13b827f1091000e00e80030116210422788248117007439c8295003a079442982b30e72000c045884902ea04f440741e5803a1ce4045884902e21dac37e80290fc203c405687f4827b124c127408b803a1ce42448003087e0f9407e85df03de13a4045813d1b2a0aec0f2413d803a1ce407e848907ca000c21f835103c9022e00e8024810302341d7808b003501d61d987f4803b007400184510e4d00760018081003a0a9c124817100ea122c29e813d06b212440a682ad00920afc23582eb1b9e0b5a175c37f070a0e041c18b81170a173c307816b017e152215fc2bf05af16fc2da42bf849205342458471078e0d442bf85bf00410a9e2268846803b020400182a7057e03f40f3809d02e2111c3b48491105e0dfc1c18477079e007424d42bf888e213215dc3130b790a9e22881ef0bbe13a407e88291bb2079a14bc5570301020623c859b00060e141c18081029612443218d3881030a5c0b8817508f21d5c04084470ed102062ef80810aa61d4c1708180852f05c403a84910b3611e40a58383070a190c3408291892211e424d4249888e113441d413d889a201203ac44d0ec9009601486fc800701d4012813d00060924429427785b20b8417287f509ce1f82124c53d101e185c2df8d9d0f46098c3e240ed8b7e395c294852d04ed000e00182ad00ea09240018025027a03b408ac5bf1cae076c294839b005d03b623b8834800709240128075027a000c0ba88150012032424882a680130b6417082e50ff2139c3f3400380ea05d41248075070a0e0c00180090fa61b9c0b88757029612446d68499061e1a1475885d701821ecc1de8d550fd615dc16f85950aa615642ef880480131b9c1c2838302e21d5c0a584911b5a0c3c75880c10f66001e1b7812c8007092403a82910006032424881710575000e16c82e10006139c3714003850e01d40b880fb0006139c3a94003804a00240038003070a0e0c0a5849106b227840d58dad022a17f42fa80dd01da2b9c0a08b408523092414880c9092201d414b82bb8c2e16fc6ce874504c61d2214bc17100e90a4617082e50f9e16fc2b14249804a01d409e884d0a7a2024124829705ca0a443ee4297819212442df80bd0ed10a461a8837f070a0b6417087f304fa05c403880fb05521da441d855309220a42124c477105d04f61248849052e1da41b8813d054304b43ee424984920a5c150817102ea1d5a150c249027a0a8416c82e10576160c1b581251c3a05c43a642bb82e21d4a150c2a1056b221c32642a1866210141bb83530b7a160c13ac12d0f9d04f623c813c84930acc0a2880f066209243b583590dfa00a43f082e51a0a19e2124c1450dfa0dc440780290fc2092419241a1870a0e0c0a584911b5901d601287330e720e141c0838304ea1c240a5849100ea1c941b282a103421cfc2e085b91b5a2e942178bae834301d439282a10e7209d4384849103410a8639c84790a7a1cfa03ac73904ea1c2424880250e660a5c39f85bf0ac61c7c2dd831300f60e6c170821500ea032214bc491052d09d636881730e4a0094399824b01aa09ac389424b86e23572012c02504961c9413a81730e1109d60a5802504961c9413a8739091e0e141c08383093236b4340859b0ce21cfc4ae85c10aee009412588cf0e49092e0128739091e0ad4125871f04ea0dac1ac8385070206ac24c80c9021a1a0416c867112ba15dc15042b5804a1c2401282750e720dc424783850702032424c82d90d0219c44ae84270aee043415c871f05433874172871884eb009439c84770e51009613a80250dfa0a840ba8171101e1dac01483590fc20cac15a86470d150ad622b81710ed61bf41c2838119da19c415b8425083e1f12150c831056a33b40b8876b09260adc15087c4856b122c1bf83830cc219a415d82b507aa148c2ff42bb86fe0e1407380fd07f22102150c385070219c420f8424804b09d4247802502e21d7c12580ad0fdd0096247827508ee009407e804906fe0e141c1813b092e2e2c5c3865a804b11dc1bf8383004a079a13ac2a102ea09d424782b30b360aec1c2838302e2125c3ab86810296190a15dc48f070a0e0412a80c90d021a0c3388cf112ba1624055427582ea0a8437e8831101e166c0b8876b0052124c13a82e50fc10ad604e80a702c20d343d142a186fe0e14381883510a6123c23b82a101ce03f42ea88468543214c23b848f06fe0e141c08383056a125c34086830ce2198c4ae83cf0aee029c3d4834d02c212240b8884705421dba15ac85308ee123c1bf838300490ace23c848110610ab623a8477105506862cd81a0854f05c43b742a188ea123c24c868119da03346aa87ca852f052c1c183850b3611e42e7868304a90a560b8876a852337d424c41a1870a0e0c0a58dac81930e141c1849901921a0418483070c85065623c81950cf103261c2838300220c341878dac8093))) (q (ReplayFast.packedGroup 6 0x12444f0849901821a0c3468cf10b9206f416e862685db12743418cf104d603720fcc9f905b20d3430f826905da1274340868319da33c406681f885db295c16f8a4a84d3002c09680fb0b6a0c6c26d41f9932219e44d4402782e20d34171802701b2187c24e81df8d061a3467885c904d6037413481bc81bb2624044898e804f0b8c2b782db05d60bb464f8cab0266050409d8c5317aa310c02880270a8615146538ca501ba037c28e81f909e630c4606853507ba308435681df1c410bb624e86850bae04c40a182ed07ba1edc21d42eb85d632b2176c13f02862fa406e8c3685d7050c66f42e3869a002c09685b507360c742bd818b0b4e027a16ec679066215542028a8685b7366454b855515210b5e295852f044e0e82153c87d10ea0a9c43942c791ba238c0f188c085730ae40f742c382da38ba15fc47908ea23da108c21107d60f7a148c6c70cce0a4215dc1ef020a0ae671d85de856b0cac35c40b1815e02c2159c09b016234220deca5f14aa0b6c0de42af889a268a156c47508ee26c2155c55b13610a9e16d855b03010896171822481b3086c1b78d550c3e15ec2bf84310316036404f4299915a099c4444295889a2b2a00cc34d00310a360d0853d003d091e0b9801e83af075c71982aa841705d400f403583fe00d200fc24702ee007c0438acd04d629f4276820a848f007c56680870342185c105c271148505462268a3c803f0a3400f81a1010e179c0a8401f8342185c0d080870142007c0d08531069e34242638298803f091c00f826b14e6262c052820a851b068414680a102ed0a360d080870c2e28ac2df8265051902c6058801a803f24cc00f8908851b3674533424788f611dc4a941a1828a0684567808704e229141358a7f18b6091c2768176848f0d3414c415182a20a520d0c145051a05dc146808703420a9c1b7824704e225e4521812d03d62852123cacd048e2b0a150c34d05410a9e1a681a10543053414cc21b06de0c9c68785bd04a30b1c2a7867c8343021c0a88295051a021c14c826b04e629f44c589d508f2124424d86830d1a33c42e480ab04d2154c16c825103410a661468087159a299c4d280cd19da1a04566829113490a360438171051a13b41508271148635542bb836d025a0a642828a150362014c50f42a19456252403e8ac2852b281c1358a2a851b0a34135893314fa0dc424285bd025a15dc528832508a229b2146c94906e22b340968a931a0e1b1c2ec850915850a2e0f58a9c810314640408e8a848f0a2c515827f00fa1244123428b88f213b44d2849109361a0c6788679000e2a4a13fc479093609de68d8e5484eb0bbc12ecdc71cf1093e19d8108849312442ee80cc848f26940b88948805b065c3044003800600b211bc0030b8d08b610d836d029e355416183271a1e153c16385848457082c06d804e82a309c40a841e5837639bc05f862e834319e45284169831608b2067c48b040103260d480eb04f6063416e828c810f021c43f80a102d2219c47d88ed00fa229c0b4886711f20324067419b8d7e19e20b4c08702e221fa084cde91a363972067c8df010e21fc1b8833d09da04b445c88c706ae18ea064c08702e621fa043c0870192185c06740c9819223e447d816911be04240f5800b118d05a62e1810982120d7c0a288df066205a40b58ced029105a606781450b760dac46985b50aee0c6c46f8087069a099c123889300a6231c07d82fd1c85058e0a281768213367445c4087821223ec453814511be16fc043410991f2051446f810911720dbc0f5812d118d052632386810d7a0ddc12a8591015504260a288df04c6229a043cd9d010d033e0a2816302ed032624888f8810f098c45c4075868a171417d8108803b171404340098b7e00aa001c003003a114422388210006007422880c906e2053c00481211aba1a8440c882903361bba004c01d0006113406486f7028a20142a8825c800703241b88145003a05a42de85770012123c00188151012160c3f5812d0fa60b7c0674003803a002424780c906e216f42bb800308f601d419282a10006007423d80c906e216f42bb8075064a160c24e868d0b92073c13a407580060cbc00e8009091e05a406483710b7a21342c187f9056a1012004c169028a03241b885bd0aee000c00e847b02920e141c083831b5a12642cd830f06121a0440a80110ce2002403a4169814203260b4801d019211443ad40c9803a0ad40b4800301921da40a28757039e187c3a940c9800605a40a28757065e007423d8149070a0e041c1848f026a36b406486810d1a0c3c16c86710b92109c4ae810d0aee0ae43a9836b1c3a1a2c3a6419b8006007423d828a82d3000c00e847b03360684184849109321a0c3018159061e3ac42cd816901b61c0a0cdc169003a066c2cd84511051066e001801d08f612440a4822b055d03de1f284870b7e16d41cd80f682d3058c00181550a7a05da09ec55307f901d64ae884c804b121c01785aa803b00740a2880e803b000c03a884108fe0094424801d10a60dfc1c2832f027a1dac1ac844300de1fd41b5819b0fc20d2c13e82f102d21804334815707ee039c2a9838682d3124c1c2838119da19c40b48d6b0849066e0018385016904f600e80a110a501d600e8853090e01d409e4183865e044c2498388827b16fc48785ba80eb0074429853d101e) (q (ReplayFast.packedGroup 6 0x24a41a680dd14aa11e41988109053e06ac52782d905c20ba4086848901fa29244e5816106d600942de80b1023716040e082a681bb015c456809513f6047c4bf82090c2e24a204ac057023e25fc248809514aa09fc526409580ae09c429e8a4a80af051402b4073888e068202bc11f012a015c03980dd0236047c0bb411b888e046c00f85df0aa60a44055411b888e12441988109051a060a06ec095066212441ac814919da127c0b5810908f2052c2ce859b09320a7c34182d905d2180c678817f000602ac18685530a46037411d8911020209a408d892e81bb07a418d812c80e701cc2288a6080e71ebc08f809500ae124423c84990d06180c6788073125a0cf43478dd50aa6299406e834707fa295c1ae81ab00063ac206ec9ff00fa298a039c0570922167423c84990d0633c43408ced01ba01cc2a983a513fe0a3414d830914ad01ce1a485df07fa01cc0d040dd8b3a0624532828d0796298a02bc98300ae0374228898481bb127406e83130259037619886830d1a33c42e480ab080a154c1fe898080af0cc42ce898901ba0424364848f0b92262c20281f71301000e02b800302ad02560a2809502521144537412981fe111c226819914f1025608f8185046a02545358a7f033a11640488128833b0d640d5811302530c2452f4095812a11dc22c801f012206740388a5a812b08f41ac81ab01d606640948095003d04a60758617003e044c094423d94ce08f434083c908ee298a11ecced053603ac52b42359306263c4c5848f046a126434685c901d6260411e81cf120108f64388617138108d623b8986830b03fc53580270309060e45b8271140904a64fe8271115d025604a8209030622ba04ac93100de24aa020c2f104fa0d2c0a680fb03ce04a41528041012a08d210ec2f907e106264c1849114ca29ac3ca8108823f087408f818902e6292a11dc109126108760c4811f047605cc0c4821d02e20a3408f893908f60f24341860301422a5c2848a8e843b062408f821d047705cc460421d82e6062408f8265141d075e49d8d1d143106be6af8101068e0bf40eb41998b7e357a0cbc4411a39061e1428aa682df111c2268958823f047c0c48187023e0624456816f13f60a34223832f026a1a0c301804d149905be08f8189032d047e050818904d606bc0c4826b119611e41b8833106ae098c44d828d091e0f2422382bb02121a0c17088c5053222fc15e811f033200940b741ff88f211ec49d41f5888e007a0d7c17110b906160c288bc832f09c4456418782e224a20c2c2711415056e08c82d0802b04e40a18775002903d63758cac81e708ec11e84eb063a244a012c28301ea38da000c5bf00f60004012404785ca0c62017c3510916396c023402d85e200b40cb826903ea0874079402580f616fc012802f0a5a07fc0c340ff8b7e0e6c0c240eb80f616fc2fc8581035d012e0258d1502b5012e075804a81e703cc07f801a80971564025432384f208fa074c2f701d102661728098863f08fc18281d883070b840c141ff83fe0f9a18cc2e913b5097e29284810aaa097c322859e862f0f141e7431585d21962071c29d036e0e2a001c0e300050c462ab82e5024d020e0a6834d01050c3e1aa82ba861b11e43e14001895a0002185c30b132506be2be81ff030e06ba185c195136907161a083f0806b01ec2df80350a5a16c208dc11b1229068e1a381c4829f0d1c1b5827d029e17940d181ff07410c261b5812c860f088416e42f38aa602aa0d4c89f03522182176c32d0656226a12ccd550c0a0962109c1bb04250b8e1ba88e285bb0d9c6bf42d7844e35520f6c47703d909064df8e5513b9029612080a5014e2452120c24110b5060e1ae818280cb0d2c03242cd829a1ef200cc2fd00310b1e2208322820f0c8408341938512064a146c0270519049e197812683b30d641c4419383b2064a14fc479053d06162df807b03090a7e1988010830b0d2c14f818508ca16b42968187044e13e2161c331065e255a15dc47b065e004214fc34b030a16ba142caaf1caa286a0f6c27f1caa149422f83d2835f0d2c2b285ac808f06bc023804303cd07460d6854a838f074414f8d9a82b307b40ac400584360012013c027057619d20b4c5b10b5a121c73f4005838e05a4002832682d30a140e48168835b121c6a2403f89b606b201dc03f0076104215dc5c3004d075e0cb81d6854f0a9c1668285013d0a9e28c879a853f0cdc19a894c8127121c0494269868e0a7a090c347001604b41cd85b5063615ec04f81a30ad21032013c027024205da115c45d1cb904861b8812d024108466ea844d076d082623d822a8243009c090817683f3114446c41218496048422983dd0585069613589368243009c0bb80a1004e05dc05e802702ee009c246814f04960e842bf857b013e0b5c2b78121034a10b41ed8470834b053c10881a50a8a08ec61084ee83bf0d5c1e841bd90c20b2c46040278576187c01340838436020a033c35907a1009e0b880270c2e12f40de82bf00ce124424c82bf0d061a3467885c9058e0d640ef83d11195077e6ba862680cf21dc1538882804f185c15d834d004e27e40b880d905c6187c315845100ce29640ef849b0922082432c89aa837b04b4005831d0b6a0e6c2bd818b013e068c30440c1889a2992013c34d02e2009c16c80d913f207e430f826905da) (ReplayFast.packedGroup 6 0x10240958d95051e257a00ec48f00f2126c34685c90d06180c001801d007e038c0ef80a502b1015e2028056807f123c06188f0803b074c247885d018621aa006c171001a007408f803f00ee05cc4a38a291cf2182c36480a11a0e2b2a01fc01d001a01cc038401d801a007401f8173145100fe034800d003a01dc247819100d900762a8800d0006091c00e8271142606540508a40803b000c4628195014223da006c01d001a047c16586030d06113411580b4803b05cc00e800d007d00760b9801d001b1544063800d048e123c16386830c060b2c02c400d82e6003408e8090801b031c0b980030196007c16386850bae0034282893c801b156400640cb82e624e2063c09100060dcc00f848f08820b1c3418603018e0b2c19781090142075a063c373003e0b1c3418cf10122031c0f182710142249a063c091000609c448b40918006021c16386830c0602440b981bc8123021c163868319e2180c247800305da024416581090142232a048c85d03c60284435407782e62372039c27104d62812038c8b704c62292036c173128d01a62a8824680b305cc001801f1182065c507405784e2283201fc11d10c1007608e8164801b0b7c3c24003850e001c08f800300d200741438007023e00fc0018129001a015c1e486830c06098c0a28245134100761438007023e00fc0018129001a106c4be88ff07921a0c678816b0aa600744b88309018d00760018287000e047c00683c900ae1a0431c801d02020cfc17d8059055225bc13c8579044a00e44b0406982ea01b201fc1990039000e1438007001a111c0a2803f050e001c02b800308f201a4131826511c501a6455826b145d000e0a2803f050e001c02b835f003a0034247807f093206ac341811319e2000c1a4806904c6238c466813d074901a644e889f11560bcc1fe4003850e001c0068057028a00fc00e8309091e12643418cf106be06ac08983ed0006098c0c340038356044c0be878f0006058448c403f803a00fc1438007001a015c034826302c201c413288cc80d3007401f828700e2001c006841b00ae06dc0b0807104d6227201fc1fd003b0a1c003800d091e047c00e8069007e094c065403f850e001c08f800d091e00fc00e806902ea241c47f824f121901a6075801d050e001c006841b00ae01dc039806880ef055c03b4069850e001c02b800d01d60244178827d003a00fc247807f00d2045c0f482630aa6072c45540eb850e00741b98151007e001c006813501d505460d0820c826b106c0ba816e81d70a1c0038057003a00fc006848f00fe05d4034401d81d600741438007023e01b2075c3650259007600e8287000e003420d81f5003a0a1c003805701d611d409a826304ca237209ac0eb08ea0074143800700ae22941358a2881d70a1c0038057001a0074048803f00fe03ac131804110c103ae01f804110b10246048847502c223441358aa881230d7c0d5807f0422044c13188cc803b0a1c0038057001a00fc0ba801d083605bc075845908ea024449f40eb86be06ac03f811310bd032e0c189a8807f05541438007001a123c20d811f019600fc03580eb0672347443e8109110503ae1438007023e067201fc0cb08f60a1c003800d091e106c02b835f01d609f4178815102fe01cc09a81ab0d060434301828104c6039c08b833f007d05fe12e82b682a311ec0aa841b02a2062403f8683114a399c45540eb86be11ec20d823500e604d40d58683022633c446b8dd511a10396223817e819703ac0aa8287000e003420d811f01ca01ac09a86830c06032c73c80c7028a25c2072c47b02aa0a1c003800d091e106c02b835f042205140fa81ab0226098c072423588f60876223807e84230d7c20d815100fe06ac089889c83c309b44b440c792f2031c4b78447091e0c3a0e2c271110507065678161155d06de50d8161145505f65118161888e0582090c2fd069209f41d7812102fa17b400d41a984e221d20d0c17500ed0546223815082ff124424c86830296166c19e810902fe000a0cec97711fe08444be4189826a0b1c4904185822e124443b41839346093c4b8416b8d1e0e9447f416186ba044c04884590355054e08981d88243054c18341178306238a071c1a911b503762268ac0811f1134514407d853a038c0db808f072d01a64358865049e2162006c145001900e619f821c801b007c06e807d012a047c006817701f60a3407f806908ee09244e2803904c6271a01cc35f0922004413182e103ee2272006c0dd00fa025401c80ff022e048408b82c3012a0d7c248816119da05ac24f80bf021a114c0fb8e2f1a56002c006416184c6052451d411789220b0c08b8094807303ec14680690071045e135809391e204244754039812600e41358116812709ac25e403980fe00e203ec1610126132c06e8095030a06240498249004e2184471807d113d06260c4894480070cf400141898922009c46d8275144d0616080806988a60f94244806903c1058604a80dd033e0584124828d0922060e44f824f11b905860cf80ff1596113403f88e281bb047c06e415784d60afa094c47908f6243206ec02700d9000e24881ab1d62126434186030005025602b811f12fe22b404a89fb051a03745258175125211ec1e4868119da0a6c52482f50389037602b88ad012a27ec1468447023e25fc24883590412)))) (q (q (ReplayFast.packedGroup 6 0x33b41048036804b003400080270541004600680011c8a02fc10d8e3900120a342478027001e051446084cb13222a5c034844707923ac4341830319e204242d28a910a460094008893900b22a3a008c34d05650036007809500020a34004800d06ae0044135801b919621cc05a885c8023003c04a8001051a0024006826b00020d340078095051a00240068357091e232c43984790662072c223816100220a646ba81ab117e0b640828099021a0dac01280af007e046c00d400d801e051446084cb043a2642004c28d091e003c30b85bf00f60024298803d069e05a410a85e7088e11cc04a8499001a1a043418ced0c06029404881c2814b003c0a288c1019a2642044c8cb041224ea03bc4ed000101ce26588e3043a26a2007c0730142003a039c001001e01ae30b816280cf35540358256807f0bdc0ad80b102460b4a007c00f028a00040138195003d003e000800f09da003c0b8806701860514013801f00ce0cac1e480890d0622f449b8603002e29da007c06706560514013801f016600fc007858d00e500fe0a28027003e0cac1e480770d060d641aa8cf1014a00fc13986a912d102ce06084770165030e23d81a503a50306195807701120d644c74067828a030453584ed028a0304535836f004e019c0a68083069a35540358d0e80cf0514013801f09960f243418603088e238c143894d002e019a060c1450996009c00f844711c601fc4d48171028a238c1e486830c06253400b8ac6816b11e407240a5832a220a04cc4891239024e30b817681230274079408f86660322044c35700ed01ce2488359013101b604a8a5280d70c8412840599cee142200ec16111ad00060a28000801b21741248902800300340018059003a01ac5138971141e11dc248806d09361a0c3318cf11cca28bc00080fd03ce027423b814d01250006036806b003a000c507800d12e21244513847709361a0c6788e65145e00040db406d803a003403589710922289c23b8003141e28a4047889f049205e44ff85e7145d01ae02c806b00da01cc248808908ee0294053849b0d06198c2238091003d029600e81f900d90226036801d08a22ae2039c06d003a00340b3406d80b201ac044847700da029c24e86830cc601cc048c1ef071e0f3c1e282cc80e7022423b806d01220924248849d0d0233b405381ed00d6007400f8161014a29ac0e0807306de0bdc0f240a5800216fc6ce8a56812707bc1c7831703590246044806d014e07b402c806b003a00344d48091001a0074035808900da000c4c880a703da26a424e86850bae016400085bf1332076c16f85790a0d01b6044847700b201ac00e800d10ee124424c868319e20b8c048816100d9022602c806b003a003400189a100ce0224048c115003d02260b08001154d01ae00e800d033e01ac157849101ba113446e824904fe03042f3829480d700740cf800d000601ac048818505b6029c0f6849d15961a0c2308391157d01ce13789ea80db02b4466406b803a003400189a111b6019c0cf807f0bce298a033c4cb13422a3c56384910335015e66181b518e1013e09c81e6803b000c00e806b009e01cc036404f80d6124423b806708ee01ac1ac8491003a000c44d82490936013c04a8681017e33b431c849f04e604344df80570112007c04983bd1419024e18282e104b1022600e800300d605840748a0c80af000c248847709361a342e48273137e013c05f8249012a39bc02b4073803a228c13585e7140501b650881eb147501ae00e800d000625d44b68477011225f40ca8557003e07c430f896e803b000c035847700da1244138801d00e6019e033864d0cce126a039c27f1195007600e80ed00b101b6035801d001a000c039806d04e211dc44182e504c6155c4388181077a06a2039c00d04e2098c2f3887080d7007402c800d000601cc03584910126177c0f78d93014a09c40f588c2814b0cb454f82e50d760762049c00d00e601ac248832d04e2024a035c27110f5007600f801d00d611dc1968003014a0d64138807708ee232c13b83c880ef123c03b40a5803a0034001806d032a071200ec06b08ee0074001801f011209c40528161000222fa052c4470149022600685e704a501ae006800300e6022403589b2816723c41358a76811301cc0068003061602240f5827111e1022613888c280e7179c039401d803a007a035c28b15b5007604889f900d6000c044801d03ea02961ac8491065a02ca00ec3590922000c223801d13c206ac24c80bf04da0434089868319e2395412080e9151502264fc835909220cb4223849900221a0c67882e5153e022454d409180b20d44001848b00f616fc0ed80799cfe00842da407384e20342035c01f0006003402c806b055a123c24c86830d0a1a3467885d70b9201cc1318079132e26e44c782b50c4207841b7899d0aee0bdc6fd4079801a000c245835100da0ad41298271006a21d203bc447016501ce72a80ab0556264a038c2f7042501b6138887280d32a4c0b08a8280b300340bb403f8cf22672012c119004900de0a4893a804715dc0d88052803b098c04a400d82e605c4001800d0046028406a816d006e047c1ee8e2f048e111c00e40378006003401180d5023e028421f8453048e007624780790006071c24a86830c06007408e80c301ad008e1b885bd014219541258023006e) (q (ReplayFast.packedGroup 6 0xbe01780071b3a004a018c56f01e900be2a28005041600840088007005e00c42b7848907ca087c01acd55002500c60008147024a177c3758c9f17aa329462183c3157a2a645698ad515620fbc0f8402f8002057407e856f0dd6303464f8bd5194a0f0c01781d503e6069c632402f8cae0b5434a8cab09e632fc69b8c65036a324a010c00501da082a00ec0211cea074200cc001145a133c4704011800e00141058453028605040088019005e354c00084530dd615bc01886b5003a00cc6618bf1076a333c2178229002500c600084530dd615bc21f82ea805f0044002820b08a6122c1a881db080e01e200cc001002204ec0a08143000a082c229843f000e00bc2b786eb00620e3c0da8019195a1ad4038803280330004375856f000e0bac626805705120064036403185d600746618ce307822fc2017c141028600141058453000e0534245802f0092085c01840118a8a000400880330282050c002820b08a6001c01a856f0dd632945ea80d31aaa10bc64c83bb006f2af451a827111d100d60088141028600141058453000e05342458049006100ce0008047152a0b9c4f4403180621734000805f008e07ec012403180022af451a826d13e100460a08133028600141058453000e004400083a90d6a082c01882170a3214fc6e182d680630004121802f036a15bc3758c5317aa324c6558d5500a2129c21786ab193219741da83a6802700042378012802305040a180050416114c0b880070022151410b402984d60b9403640138002004a012c00111920b94470401d80022af41728a9880230004017856f0dd6187c35a8bd50022303406f801391c222a413188ba802305340af80430a8e02dc04b842a800f05d4003400f889e27da004c0011192002447e4007800e0d3400280d90415001e00080070c2e05c4002820b02aa187c35a800f04d600040368a7514ba2a042408296801f000435a8a6910162a545688ac5134e2ab455e859b066e155c240814b04f638fc2d186bd0d8633b4362824d0c6a19b417782190222043c149845d006608dc2f980ef089e1a7a003c00102e2232447088810c2e004447e400582ea000e0b88001000600a40008003001e0034002800711c22204009835904fa04841788103112a0c5447a40058002003c0018349000e086c0b8800500ca0032009c00100ba2382007c00301f60a1c003859d02e2079c018800f003a09f409082f10025007600080030b3a05c402c800f11520cb400e400f800601641438007029a33ec012803e8007000c007817102ea000454489950226124c2bc8a950d6a0c7a007c001000605d454a80010006232403382c8800705d4000800f006a000c35a8069006e05c41388001144225ec2bc890a80d3000447788d50aae12040f84003800600d4003803704e2000400d82731391000e01a8001000e000c454826d00362252033c003000d00d603381710069019e00088e1000e00dc516801b099d016e29280a7183d006e1b781bb05ee08a407082570b020884040805a801f05c400d80370002003c03385e7000d003e000800f0c21019e55b80f1137500de003808306de086c1a6841b029a019a01ac001155a03c44d3401b8002220447e800f01e22352007c351091600d4003400d800208ba003c001000e00340368029117500360b880070036003c0ba8001001a00dc032c041005201760008331003b220446a849305c2054a006c175000200c400e8059007e003202cc001005100fe00080fb110223f446a88f5035e079c170857906460192007c1750002001c0078037007e01060008230806f000400cc01d1529003e007859d06d6001c0a68031003a09f408582f1006e0064083400f800e05d4007401b8036001c0ba8031003a000401fc0290019006e003801b004a00042ce83ed06d600dc00e8175152900de1a680fb04fa0bc41c3801909b60b3c25b85271c390076000801c8063000447080291529006e0ba8007003600960128027800200a4440806f11a900960008a8900de265200dc007001f003c000801b003b09ac464401b80020104117400f80022b440208a94800f05c4003400983c623d2003c001001e001c004898c800f001c007801b0002063c135848114e9006e003800f000200460c7848111dd003e0ba8001000e29a447089a7158a0adc24085168017000433c81e309022b5a003c001000e2a04000898d01e202b452e40078002001c005800704d6001c30b8001001b098c454400b84d623f2004c26b1101001e0008175134e2b4407880ad155900160a682dc80070d340a6809b04360d9c6a58d0f039200140c582388003003c0008003068e009c003822d023d001e0008007001e025400583570002000c146848f068e111c004833104aa0a7c084868305b20ba4170826b19e20c3405585230aa6017444583fd11210026005800f012a09ac0008003051a0024006801d11050036000806b0005002e00684790012003c04a800100060514146848f088e004403f89a100b224140a28999001e02540008003025a002c18d85b50032259c01881cd036632140a18c76802321dc0b088cc801b003c04a800100060514146809300e500261848001801e000403b811e8003003c000828d091e00240068e45017e004401281ff003621cc4cb890300b2264a00dc48f06b20224158801b0662) (ReplayFast.packedGroup 5 0x9603282670021006e02c8043009a00ba009c14f00c6068a000c06b00820004174806f0036004c0238155005a05dc0df83a0800301ac02080250002006c014404783ee016400f8003002901060208043000e00bc023805f009b02f419a80690aae1a3c36385d9009a013a019c2c1006501c6003817680d701ac020806b05c20164033404782ee010400340018002011a037c001084501ae00086b480d30004694406780022352032c001117501860008a8080bf0004470405d800223ba02dc0011559015e0008ab680ab000447a405380022202028c00115a1013e0008ac48093000450b404580022322021c001152900fe0008aa28077000445440378002288201ac001148d00ce0008a2c80630004492402f8002252a00ec00112a9005600088688023000444a400f800223f2005c00114e900260008934800f0004003800504160044007813f0012005400e802f0bbe1bac5f88cdf00160efc6a98cc2805f0014105800f0262005400e856f00c236c200ac0010012003c09f8011000e007400a856f0dd600ba00ac01d001e04c40088005041612241f28015087100be6718bf119be0f0c005401d801e0014105804f003a07bc02282b8803b00240ed8e5709c6003c1a8848b02620044002820b029a39fc203801c8013003c09881390022001c002820b0b7e00bc004861f0602080c28c801306de355412b8223044d00be24485df07ca087c6d740098b7e003c09f813905b200440b88007005e0c040ea80088017000401b40098a8600c461080010dd615bc01d857509420ddc3248cf1001209c450b800b148d00c600086eb0ade00cc0188001007615d425083770c9233c4004803500fa0f7406f80db178d00ee0008a2d11c22b4402d8ac48067053404e815f000200cc2ba84a106ee19246788009006a01f41ec8433002500d60008271146900ce0008a2d15922af4568825f158900c660a8c1d17ee308c60d84f300a900be002820b077a004a010c0010851003e0088007000a082c0aa8021005e04bc09b800f006200cc04682b9000215bc3758c4d19be31742c98ce3037208146388193191500c6007802f0042001410580310bbe07bc27482c480630004018400f80020014105803f005e0044002820b001e12241f2803b0571003e0008021005e05c40038005041615bc375800f037214fc062861f145a291c51f84a10cb1003e000802f004215bc3758011193e04dc62180050416001c65280350afe160c65584f30086194c6fe8c7518ca077400789f0808700042bb8ca503aa023402a8c93036a390410780c50362285c5168053144100be0008005041600bc01fc61f0d69))) (q (ReplayFast.packedGroup 4 0x1c0048d070d8e176400b800a802b05d4009c14502ee0074282801500ca05cc02f8357003e00ec00e832f00020a8c050800100be003c188812702f601142a980e70025007e00e817300be195406a801e803b00540b9805f00ce073c3248603001a0214011801d0075008e00a817300be019c0e786490c060034042809d06aa00041cc85230622011470782330049007e1318064802305d4003400d828a004402080a10022051400f800d007d007e028805704e200d4135806106de355410d802304ad0046007800380ce000c00880cf040e005402a80430b8a081c02a803d0a6208040678173068a0bec299855f004e0df4043831d013e096c1d68688802300ec00f8075007201941308010803f00ec02e83450b8a019c02281750666005400f8011031a023c02a84870b5e154c0168292803f0bfc05d40038b7e007c003800301fe021a00fc01f0056121c02a803d0aa6005402f80670142011c1c980448087022c022401f8002019c02180551abe011413d80f7003e15e411f80a100a5010e01d805f002a019c05c801d00960114021826d0021010e00082fd181d00de02182710091008602d8271006d00660108018808f066407f8055004e007a020c05900e100b607c8636803b007402e80a90029007605380a3003900a6036826b0085) (q (ReplayFast.packedGroup 2 0x1ee400684ed004200dc004827106aa0c440184009806600ba002c17309da0062001c0590003000400481f70009000600a805f00ce0d54001800f06620004009800b00aa0ddc3248cf1000a177c2a9862900b9002e001800f002a017c033835500021962002c013000a021a004c0110025001e0a2828700ca) (ReplayFast.packedGroup 1 0x20514020800502e6000c0148009000e0284030400982e605c4135801a800b000c0088173000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22991 : (runProg 6 (evenMask 217) (s22991,get4 s22991 0) p22991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h24 h60 h64 h76 h80 h103 h104 h120 h127
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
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
  have u124 := (R u60 Z3052 60)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s22991 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4520 u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1023,(R Z5421 u100 100),Z1023,Z1023⟩,⟨Z2171,(R Z6958 u64 64),Z2171,Z2171⟩,Z3451⟩,⟨⟨(R Z163 u12 12),(R (R Z4779 u72 72) u112 112),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1287 93),(R Z5579 u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2337 45),(R Z7614 u119 119),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3758⟩,⟨⟨(R u76 Z501 76),Z5059,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1461 u124 124),(R Z6026 u64 64),(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u49 Z2590 49),(R Z4042 u72 72)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5223,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6533,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z3043 127),Z4313⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4567 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1082 93),(R Z5449 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2199,Z7029,Z2199,Z2199⟩,Z3498⟩,⟨⟨Z250,(R (R Z4803 u72 72) u100 100),Z250,Z250⟩,⟨Z1351,(R Z5633 u112 112),Z1351,Z1351⟩,⟨(R u49 Z2490 49),(R Z7717 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3817⟩,⟨⟨(R u76 Z545 76),Z5095,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1493 93),Z6102,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R Z2731 u119 119) u125 125),Z4144⟩,⟨⟨Z926,(R Z5259 u102 102),Z926,Z926⟩,⟨(R (R Z1761 u100 100) u102 102),Z6590,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R Z3180 u64 64),(R Z4350 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4655 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1147 u88 88),Z5492,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2243,Z7224,Z2243,Z2243⟩,Z3589⟩,⟨⟨Z308,(R Z4827 u72 72),Z308,Z308⟩,⟨Z1383,(R Z5718 u102 102),Z1383,Z1383⟩,⟨(R u113 Z2518 113),(R (R Z7765 u64 64) u119 119),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3875⟩,⟨⟨(R u80 (R u76 Z609 76) 80),Z5132,(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨(R u93 Z1528 93),Z6207,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u120 (R u104 Z2878 104) 120),Z4184⟩,⟨⟨Z970,Z5316,Z970,Z970⟩,⟨Z1834,(R (R Z6698 u64 64) u119 119),Z1834,Z1834⟩,(R u127 Z3294 127),Z4395⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4757 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1202 24),(R Z5532 u100 100),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u45 Z2306 45),Z7496,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3671⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z4854 u72 72) u112 112),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u60 Z1420 60),Z5954,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u113 Z2552 113),Z7835,(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R Z4002 u72 72)⟩,⟨⟨Z722,Z5193,Z722,Z722⟩,⟨(R u93 Z1580 93),Z6378,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2982,(R Z4220 u102 102)⟩,⟨⟨(R u24 Z995 24),(R Z5358 u112 112),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R (R u103 Z2029 103) u111 111) u119 119),Z6850,(R (R (R u103 Z2029 103) u111 111) u119 119),(R (R (R u103 Z2029 103) u111 111) u119 119)⟩,Z3352,(R Z4451 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4531,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1030,(R Z5426 u112 112),Z1030,Z1030⟩,⟨Z2176,Z6985,Z2176,Z2176⟩,Z3456⟩,⟨⟨(R Z167 u12 12),(R Z4786 u72 72),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1321,(R Z5593 u112 112),Z1321,Z1321⟩,⟨(R u109 Z2362 109),(R (R Z7629 u64 64) u119 119),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3762⟩,⟨⟨Z505,Z5067,Z505,Z505⟩,⟨(R u29 Z1472 29),Z6046,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u113 Z2605 113),Z4123⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5228,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6542,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u60 Z3056 60),Z4318⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4583 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1107 24),Z5457,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2212,Z7066,Z2212,Z2212⟩,Z3505⟩,⟨⟨Z267,(R (R Z4808 u72 72) u112 112),Z267,Z267⟩,⟨Z1356,Z5656,Z1356,Z1356⟩,⟨(R u49 Z2497 49),Z7725,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3823⟩,⟨⟨Z564,Z5102,Z564,Z564⟩,⟨Z1500,Z6126,Z1500,Z1500⟩,(R u120 Z2762 120),(R Z4155 u102 102)⟩,⟨⟨Z931,Z5266,Z931,Z931⟩,⟨(R Z1788 u39 39),Z6634,(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z3195,Z4363⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4675 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1155 24),Z5509,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u60 Z2250 60),Z7275,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3615⟩,⟨⟨Z340,(R (R Z4833 u72 72) u112 112),Z340,Z340⟩,⟨Z1404,(R Z5733 u112 112),Z1404,Z1404⟩,⟨(R u49 Z2523 49),(R Z7778 u119 119),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3879⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5142,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1532 93),Z6226,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2921 113),Z4199⟩,⟨⟨Z980,(R Z5322 u112 112),Z980,Z980⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6799,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z3318,Z4414⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4763 u72 72) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1207 24),(R Z5537 u112 112),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u109 Z2317 109),Z7532,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3707⟩,⟨⟨Z465,(R (R (R Z4863 u72 72) u100 100) u112 112),Z465,Z465⟩,⟨(R u60 Z1431 60),Z5966,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u113 Z2556 113),(R Z7848 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z4008 u72 72)⟩,⟨⟨(R Z747 u16 16),Z5206,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1591 93),(R Z6398 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2992,Z4231⟩,⟨⟨Z999,(R Z5368 u112 112),Z999,Z999⟩,⟨(R u109 Z2116 109),Z6866,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3373,Z4470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4536 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1038 u88 88),(R Z5434 u102 102),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2184,Z6994,Z2184,Z2184⟩,Z3463⟩,⟨⟨(R u1 Z195 1),(R Z4792 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1328,Z5601,Z1328,Z1328⟩,⟨(R u45 Z2386 45),Z7691,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3793⟩,⟨⟨Z529,Z5074,Z529,Z529⟩,⟨(R u29 Z1483 29),Z6066,(R u29 Z1483 29),(R u29 Z1483 29)⟩,Z2628,Z4134⟩,⟨⟨Z906,Z5236,Z906,Z906⟩,⟨Z1723,(R Z6554 u119 119),Z1723,Z1723⟩,(R u60 Z3068 60),Z4322⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4603 u102 102) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1127,(R (R Z5464 u100 100) u102 102),Z1127,Z1127⟩,⟨Z2224,Z7125,Z2224,Z2224⟩,Z3547⟩,⟨⟨Z290,(R Z4815 u72 72),Z290,Z290⟩,⟨Z1360,(R (R Z5667 u100 100) u112 112),Z1360,Z1360⟩,⟨(R u113 Z2508 113),Z7735,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3854⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z5108,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1504 29),Z6146,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u120 Z2775 120),Z4166⟩,⟨⟨Z936,(R Z5278 u102 102),Z936,Z936⟩,⟨Z1820,Z6654,Z1820,Z1820⟩,(R Z3208 u125 125),Z4378⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4702 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1167,Z5515,Z1167,Z1167⟩,⟨(R u60 Z2259 60),Z7346,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3620⟩,⟨⟨(R u103 Z344 103),(R Z4842 u72 72),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1409,(R Z5745 u112 112),Z1409,Z1409⟩,⟨(R u49 Z2528 49),Z7818,(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z3979 u72 72)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5158 u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1536 93),Z6270,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R Z2942 u125 125),Z4206⟩,⟨⟨Z986,(R Z5330 u100 100),Z986,Z986⟩,⟨(R Z1947 u40 40),Z6832,(R Z1947 u40 40),(R Z1947 u40 40)⟩,Z3326,Z4426⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4770 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1215 24),(R Z5552 u102 102),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z7565 u64 64),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,Z3716⟩,⟨⟨(R Z483 u12 12),(R (R Z4874 u72 72) u102 102),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u76 Z1442 76),Z5990,(R u76 Z1442 76),(R u76 Z1442 76)⟩,Z2575,(R (R Z4012 u72 72) u100 100)⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z5211,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6426,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R Z2996 u124 124),Z4248⟩,⟨⟨Z1004,(R (R Z5377 u100 100) u112 112),Z1004,Z1004⟩,⟨Z2151,(R Z6882 u64 64),Z2151,Z2151⟩,Z3395,Z4486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4555 u100 100) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1056 29),Z5441,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2188,Z7016,Z2188,Z2188⟩,Z3491⟩,⟨⟨(R u65 Z232 65),(R Z4799 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1342,(R (R Z5612 u100 100) u112 112),Z1342,Z1342⟩,⟨(R (R Z2458 u16 16) u64 64),Z7702,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3810⟩,⟨⟨(R u76 Z541 76),Z5090,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1487 93),(R Z6086 u119 119),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u120 Z2667 120),Z4139⟩,⟨⟨Z921,Z5247,Z921,Z921⟩,⟨Z1736,Z6574,Z1736,Z1736⟩,(R (R u60 Z3078 60) u64 64),(R Z4332 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4650,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1143 u88 88),(R (R Z5476 u102 102) u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2238 u111 111),Z7165,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3572⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4820 u72 72),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1370,(R (R Z5708 u100 100) u102 102),Z1370,Z1370⟩,⟨(R u113 Z2513 113),(R Z7750 u119 119),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3866⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z5116,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1508 29),Z6182,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R (R Z2810 u39 39) u56 56),(R Z4171 u112 112)⟩,⟨⟨Z960,Z5296,Z960,Z960⟩,⟨Z1827,Z6678,Z1827,Z1827⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127),(R Z4385 u102 102)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4753 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1197 u88 88) u119 119),(R Z5522 u100 100),(R (R Z1197 u88 88) u119 119),(R (R Z1197 u88 88) u119 119)⟩,⟨(R u45 Z2298 45),Z7380,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3644⟩,⟨⟨Z354,(R (R Z4849 u72 72) u100 100),Z354,Z354⟩,⟨Z1413,(R Z5800 u102 102),Z1413,Z1413⟩,⟨(R u49 Z2532 49),(R Z7826 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z3992 u72 72)⟩,⟨⟨(R Z695 u16 16),Z5172,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1556 29),Z6358,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u60 Z2962 60),Z4212⟩,⟨⟨Z991,Z5338,Z991,Z991⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6841,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,Z3337,Z4442⟩⟩,⟨⟨⟨Z141,(R (R Z4774 u72 72) u100 100),Z141,Z141⟩,⟨Z1254,Z5566,Z1254,Z1254⟩,⟨(R u45 Z2332 45),Z7590,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3733⟩,⟨⟨Z495,(R (R Z4889 u72 72) u112 112),Z495,Z495⟩,⟨Z1450,Z6010,Z1450,Z1450⟩,(R u49 Z2586 49),(R Z4024 u72 72)⟩,⟨⟨Z830,Z5216,Z830,Z830⟩,⟨(R u80 Z1644 80),Z6498,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u60 Z3009 60),Z4262⟩,⟨⟨(R u24 Z1008 24),(R Z5410 u112 112),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2158,Z6927,Z2158,Z2158⟩,Z3418,Z4507⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4526,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1024,(R Z5422 u102 102),Z1024,Z1024⟩,⟨Z2173,Z6966,Z2173,Z2173⟩,Z3452⟩,⟨⟨Z164,(R Z4782 u72 72),Z164,Z164⟩,⟨(R u93 Z1292 93),Z5587,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2338 45),Z7615,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3759⟩,⟨⟨Z502,Z5060,Z502,Z502⟩,⟨(R u29 Z1468 29),Z6030,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2591 49),(R Z4043 u72 72)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5224,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6534,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z3044 127),Z4314⟩⟩,⟨⟨⟨Z35,(R Z4568 u100 100),Z35,Z35⟩,⟨(R u93 Z1083 93),Z5452,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2209,(R Z7031 u119 119),Z2209,Z2209⟩,Z3500⟩,⟨⟨Z261,(R (R Z4804 u72 72) u102 102),Z261,Z261⟩,⟨Z1353,(R Z5645 u112 112),Z1353,Z1353⟩,⟨(R u49 Z2491 49),(R Z7719 u119 119),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3818⟩,⟨⟨(R u76 Z546 76),Z5096,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1494 93),Z6106,(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2734,Z4146⟩,⟨⟨Z927,Z5261,Z927,Z927⟩,⟨(R Z1762 u100 100),Z6594,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z3181 u64 64),(R Z4351 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4656 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1148,(R Z5494 u112 112),Z1148,Z1148⟩,⟨(R u60 Z2245 60),Z7245,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3591⟩,⟨⟨Z314,(R (R Z4829 u72 72) u102 102),Z314,Z314⟩,⟨Z1394,(R Z5719 u102 102),Z1394,Z1394⟩,⟨(R u113 Z2519 113),(R Z7767 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3876⟩,⟨⟨(R u80 (R u76 Z610 76) 80),(R Z5133 u112 112),(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨(R u93 Z1529 93),Z6210,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u120 (R u104 Z2880 104) 120),Z4194⟩,⟨⟨Z971,(R Z5317 u100 100),Z971,Z971⟩,⟨Z1838,Z6717,Z1838,Z1838⟩,(R u127 (R u120 Z3299 120) 127),Z4396⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4759 u72 72) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1203 24),(R Z5533 u102 102),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u45 Z2312 45),Z7517,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3672⟩,⟨⟨(R u1 Z408 1),(R Z4857 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1422 60),Z5958,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u113 Z2553 113),(R Z7841 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z4003 u72 72)⟩,⟨⟨Z724,Z5194,Z724,Z724⟩,⟨(R u93 Z1581 93),Z6382,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2989,Z4226⟩,⟨⟨(R u24 Z996 24),(R Z5363 u100 100),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u45 Z2084 45),(R Z6855 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3353,(R Z4452 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4533 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1031,Z5429,Z1031,Z1031⟩,⟨Z2177,Z6987,Z2177,Z2177⟩,Z3458⟩,⟨⟨(R u76 Z175 76),(R Z4787 u72 72),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1322,Z5596,Z1322,Z1322⟩,⟨(R u109 Z2365 109),(R Z7631 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3763⟩,⟨⟨Z510,(R Z5068 u112 112),Z510,Z510⟩,⟨(R u29 Z1473 29),Z6050,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2615 113),Z4126⟩,⟨⟨Z883,Z5229,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6543,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u60 Z3060 60),Z4319⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4595 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1108 24),Z5458,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2217,Z7104,Z2217,Z2217⟩,Z3506⟩,⟨⟨Z268,(R Z4811 u72 72),Z268,Z268⟩,⟨Z1357,Z5657,Z1357,Z1357⟩,⟨(R u49 Z2505 49),(R Z7727 u119 119),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3824⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5103,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1501 29),Z6130,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u120 Z2764 120),(R Z4156 u102 102)⟩,⟨⟨Z932,(R Z5270 u100 100),Z932,Z932⟩,⟨Z1789,(R Z6638 u119 119),Z1789,Z1789⟩,(R Z3205 u125 125),Z4364⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4676 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1158 24),Z5510,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2253,Z7285,Z2253,Z2253⟩,Z3616⟩,⟨⟨(R u103 Z341 103),(R Z4836 u72 72),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1406,Z5736,Z1406,Z1406⟩,⟨(R u49 Z2524 49),(R Z7781 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3881⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5143 u112 112),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1533 93),Z6238,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2927 113),Z4202⟩,⟨⟨Z983,Z5327,Z983,Z983⟩,⟨Z1930,Z6811,Z1930,Z1930⟩,Z3319,Z4415⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4766 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1209 24),Z5540,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u109 Z2322 109),Z7546,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3708⟩,⟨⟨Z478,(R (R Z4869 u72 72) u102 102),Z478,Z478⟩,⟨(R Z1434 u12 12),Z5974,(R Z1434 u12 12),(R Z1434 u12 12)⟩,(R u113 Z2557 113),(R (R Z4009 u72 72) u100 100)⟩,⟨⟨(R Z748 u16 16),Z5208,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6406,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R Z2993 u124 124),(R Z4235 u112 112)⟩,⟨⟨(R u24 Z1000 24),Z5371,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u109 Z2122 109),(R Z6868 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3375,Z4471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4546,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1039,Z5436,Z1039,Z1039⟩,⟨Z2185,Z6996,Z2185,Z2185⟩,Z3467⟩,⟨⟨(R u65 Z221 65),(R Z4793 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1329,Z5602,Z1329,Z1329⟩,⟨(R u45 Z2395 45),Z7694,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3794⟩,⟨⟨Z531,Z5081,Z531,Z531⟩,⟨(R u93 Z1484 93),Z6074,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u60 Z2648 60),Z4135⟩,⟨⟨Z907,(R Z5238 u102 102),Z907,Z907⟩,⟨Z1725,Z6558,Z1725,Z1725⟩,(R u60 Z3072 60),Z4326⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4604 u102 102) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1140,(R Z5466 u100 100),Z1140,Z1140⟩,⟨Z2229,Z7130,Z2229,Z2229⟩,Z3550⟩,⟨⟨(R Z294 u72 72),(R (R Z4816 u72 72) u100 100),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1363,(R Z5674 u102 102),Z1363,Z1363⟩,⟨(R u113 Z2509 113),(R Z7740 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3860⟩,⟨⟨(R u80 (R u76 Z598 76) 80),Z5109,(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,⟨(R u29 Z1505 29),Z6150,(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2778,Z4167⟩,⟨⟨Z941,(R Z5279 u102 102),Z941,Z941⟩,⟨Z1821,(R Z6658 u119 119),Z1821,Z1821⟩,(R Z3209 u125 125),Z4379⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4703 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1186,(R Z5516 u112 112),Z1186,Z1186⟩,⟨(R u76 Z2272 76),Z7350,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3633⟩,⟨⟨(R u103 Z345 103),(R Z4843 u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1410,(R (R Z5769 u100 100) u112 112),Z1410,Z1410⟩,⟨(R u49 Z2529 49),(R Z7819 u119 119),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3980 u72 72)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5159 u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,Z6274,Z1553,Z1553⟩,Z2946,Z4207⟩,⟨⟨Z988,Z5333,Z988,Z988⟩,⟨(R Z1948 u40 40),Z6833,(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z3328,Z4427⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4771 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1218 24),(R Z5553 u102 102),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2329,Z7581,Z2329,Z2329⟩,Z3718⟩,⟨⟨(R u76 Z488 76),(R Z4883 u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1444,Z5994,Z1444,Z1444⟩,(R u49 Z2576 49),(R (R Z4014 u72 72) u102 102)⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z5212 u100 100),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1606,Z6430,Z1606,Z1606⟩,Z2997,Z4254⟩,⟨⟨Z1005,(R (R Z5385 u102 102) u112 112),Z1005,Z1005⟩,⟨Z2152,Z6903,Z2152,Z2152⟩,Z3412,Z4491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4556 u100 100) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1070 93),Z5443,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2189,Z7019,Z2189,Z2189⟩,Z3493⟩,⟨⟨Z244,(R Z4800 u72 72),Z244,Z244⟩,⟨Z1347,(R Z5618 u102 102),Z1347,Z1347⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z7712,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3811⟩,⟨⟨(R u76 Z542 76),Z5091,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1489 93),Z6090,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R (R Z2678 u100 100) u124 124),Z4140⟩,⟨⟨Z922,(R Z5253 u112 112),Z922,Z922⟩,⟨Z1737,Z6578,Z1737,Z1737⟩,(R u45 (R u29 Z3115 29) 45),(R Z4333 u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4651,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1144 u88 88),(R Z5479 u102 102),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2240 u111 111),(R Z7167 u119 119),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3575⟩,⟨⟨(R Z298 u102 102),(R (R Z4821 u72 72) u112 112),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1380,(R Z5710 u100 100),Z1380,Z1380⟩,⟨(R u113 Z2514 113),(R Z7753 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3868⟩,⟨⟨(R u80 (R u76 Z604 76) 80),Z5125,(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨(R u29 Z1509 29),Z6190,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R (R (R Z2811 u39 39) u56 56) u63 63),(R Z4172 u112 112)⟩,⟨⟨Z967,(R Z5305 u112 112),Z967,Z967⟩,⟨Z1828,Z6682,Z1828,Z1828⟩,(R u127 (R (R (R Z3261 u111 111) u119 119) u125 125) 127),(R Z4386 u102 102)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4754 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1198 u88 88) u119 119),(R Z5523 u102 102),(R (R Z1198 u88 88) u119 119),(R (R Z1198 u88 88) u119 119)⟩,⟨(R u45 Z2299 45),Z7390,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3645⟩,⟨⟨(R u24 Z356 24),(R (R Z4850 u72 72) u102 102),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1414,(R Z5805 u102 102),Z1414,Z1414⟩,⟨(R u113 Z2549 113),(R Z7828 u119 119),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R Z3994 u72 72)⟩,⟨⟨Z696,Z5176,Z696,Z696⟩,⟨(R u29 Z1564 29),Z6362,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2965,(R Z4215 u100 100)⟩,⟨⟨Z992,(R Z5347 u112 112),Z992,Z992⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6842,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,Z3339,Z4446⟩⟩,⟨⟨⟨Z154,(R (R Z4775 u72 72) u102 102),Z154,Z154⟩,⟨(R u29 Z1255 29),(R Z5567 u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2333 45),(R Z7596 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3735⟩,⟨⟨(R u76 Z497 76),(R Z4892 u72 72),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u76 Z1451 76),(R Z6014 u119 119),(R u76 Z1451 76),(R u76 Z1451 76)⟩,(R u49 Z2587 49),(R (R Z4030 u72 72) u112 112)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5217 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1648 80),Z6510,(R u80 Z1648 80),(R u80 Z1648 80)⟩,(R u127 Z3037 127),Z4270⟩,⟨⟨Z1017,Z5418,Z1017,Z1017⟩,⟨Z2159,Z6949,Z2159,Z2159⟩,Z3422,Z4508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4527,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1025,Z5424,Z1025,Z1025⟩,⟨Z2174,Z6982,Z2174,Z2174⟩,Z3454⟩,⟨⟨(R Z165 u12 12),(R Z4784 u72 72),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1293 93),(R Z5588 u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2339 45),(R Z7617 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3760⟩,⟨⟨Z503,Z5062,Z503,Z503⟩,⟨(R u29 Z1469 29),Z6034,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2603 113),(R Z4044 u72 72)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5225 u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6535,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z3049 u124 124),Z4315⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4571 u100 100) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1091,(R Z5454 u100 100),Z1091,Z1091⟩,⟨Z2210,Z7059,Z2210,Z2210⟩,Z3501⟩,⟨⟨Z262,(R Z4806 u72 72),Z262,Z262⟩,⟨Z1354,(R Z5653 u100 100),Z1354,Z1354⟩,⟨(R u49 Z2494 49),Z7720,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3820⟩,⟨⟨(R u76 Z548 76),(R Z5097 u112 112),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1496 93),Z6114,(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2754,Z4147⟩,⟨⟨Z928,Z5262,Z928,Z928⟩,⟨Z1765,(R Z6599 u64 64),Z1765,Z1765⟩,(R Z3182 u64 64),(R Z4352 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4666,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1151 24),Z5497,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2247,Z7250,Z2247,Z2247⟩,Z3613⟩,⟨⟨Z321,(R Z4831 u72 72),Z321,Z321⟩,⟨Z1395,(R (R Z5720 u102 102) u112 112),Z1395,Z1395⟩,⟨(R u113 Z2521 113),Z7776,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3877⟩,⟨⟨(R u76 Z611 76),(R Z5139 u102 102),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1530 93),Z6214,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u120 (R u104 Z2883 104) 120),Z4195⟩,⟨⟨Z972,(R Z5318 u102 102),Z972,Z972⟩,⟨Z1871,Z6720,Z1871,Z1871⟩,(R u120 Z3305 120),(R Z4403 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4761 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1204 24),Z5535,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2314 109),Z7519,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3675⟩,⟨⟨Z455,(R (R Z4861 u72 72) u100 100),Z455,Z455⟩,⟨(R u60 Z1426 60),Z5962,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u113 Z2554 113),(R Z7844 u119 119),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z4006 u72 72)⟩,⟨⟨(R Z745 u16 16),Z5196,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z6386 u119 119),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,Z2990,Z4227⟩,⟨⟨Z997,Z5366,Z997,Z997⟩,⟨(R u109 Z2110 109),Z6863,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3357,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4534 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1036 u88 88),Z5431,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2180,Z6989,Z2180,Z2180⟩,Z3460⟩,⟨⟨(R u76 Z181 76),(R Z4788 u72 72),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1323,(R Z5598 u100 100),Z1323,Z1323⟩,⟨(R (R Z2381 u102 102) u112 112),Z7688,(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,Z3764⟩,⟨⟨Z512,Z5071,Z512,Z512⟩,⟨(R u29 Z1475 29),Z6058,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2616 113),Z4130⟩,⟨⟨Z894,(R Z5230 u112 112),Z894,Z894⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6546,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u60 Z3066 60),Z4320⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4596 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1111 24),(R Z5459 u112 112),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2218,(R Z7106 u64 64),Z2218,Z2218⟩,Z3545⟩,⟨⟨Z270,(R Z4813 u72 72),Z270,Z270⟩,⟨Z1358,(R Z5658 u112 112),Z1358,Z1358⟩,⟨(R u113 Z2506 113),(R Z7731 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3825⟩,⟨⟨(R u76 Z594 76),Z5104,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1502 29),Z6134,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u120 Z2771 120),Z4162⟩,⟨⟨Z933,(R Z5271 u100 100),Z933,Z933⟩,⟨(R u103 Z1808 103),(R Z6639 u119 119),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R Z3206 u125 125),Z4370⟩⟩,⟨⟨⟨Z88,Z4687,Z88,Z88⟩,⟨Z1160,(R Z5512 u102 102),Z1160,Z1160⟩,⟨(R u60 Z2254 60),(R Z7291 u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3618⟩,⟨⟨(R u103 Z342 103),(R Z4838 u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1407,(R Z5738 u112 112),Z1407,Z1407⟩,⟨(R u49 Z2525 49),Z7789,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3923⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5146,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1534 93),Z6254,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2933 113),Z4203⟩,⟨⟨Z984,Z5328,Z984,Z984⟩,⟨Z1943,Z6829,Z1943,Z1943⟩,Z3320,Z4422⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4768 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1212 24),(R Z5545 u100 100),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2324 109),(R Z7551 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3710⟩,⟨⟨(R Z480 u12 12),(R (R Z4870 u72 72) u102 102),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1440,Z5978,Z1440,Z1440⟩,(R u113 Z2558 113),(R (R Z4010 u72 72) u100 100)⟩,⟨⟨(R u80 Z755 80),Z5209,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1593 93),Z6410,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R Z2994 u124 124),(R Z4236 u112 112)⟩,⟨⟨(R u24 Z1001 24),(R Z5375 u100 100),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2136,(R Z6873 u64 64),Z2136,Z2136⟩,Z3382,Z4472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4547,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1040 u88 88),Z5437,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2186,Z6998,Z2186,Z2186⟩,Z3488⟩,⟨⟨(R u65 Z226 65),(R (R Z4794 u72 72) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1330,(R Z5603 u112 112),Z1330,Z1330⟩,⟨(R (R Z2456 u40 40) u64 64),Z7698,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3799⟩,⟨⟨(R Z536 u12 12),Z5088,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1485 93),Z6078,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R Z2651 u56 56),Z4136⟩,⟨⟨Z908,(R Z5242 u112 112),Z908,Z908⟩,⟨Z1734,Z6562,Z1734,Z1734⟩,(R (R u60 Z3075 60) u64 64),Z4328⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4615 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1141,(R (R Z5468 u100 100) u112 112),Z1141,Z1141⟩,⟨Z2235,Z7152,Z2235,Z2235⟩,Z3566⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4817 u72 72) u102 102),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1368,(R (R Z5675 u102 102) u112 112),Z1368,Z1368⟩,⟨(R u113 Z2510 113),Z7748,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3861⟩,⟨⟨(R u76 Z601 76),(R Z5110 u112 112),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u29 Z1506 29),(R Z6154 u119 119),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R (R (R Z2808 u39 39) u56 56) u63 63),Z4168⟩,⟨⟨Z957,(R Z5283 u102 102),Z957,Z957⟩,⟨Z1822,Z6662,Z1822,Z1822⟩,(R u127 (R (R (R Z3258 u111 111) u119 119) u125 125) 127),Z4380⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4704 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1195 u88 88),Z5519,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z7363,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3639⟩,⟨⟨(R u103 Z346 103),(R (R Z4844 u72 72) u112 112),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1411,(R (R Z5781 u100 100) u112 112),Z1411,Z1411⟩,⟨(R u49 Z2530 49),(R Z7822 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3986 u72 72)⟩,⟨⟨Z671,(R (R Z5160 u102 102) u112 112),Z671,Z671⟩,⟨(R u29 Z1554 29),(R Z6278 u119 119),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u60 Z2958 60),Z4210⟩,⟨⟨Z989,Z5334,Z989,Z989⟩,⟨Z1949,Z6836,Z1949,Z1949⟩,Z3331,Z4428⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4772 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u24 Z1224 24) u56 56),(R (R Z5554 u102 102) u112 112),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨(R u45 Z2330 45),Z7585,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3719⟩,⟨⟨(R u76 Z489 76),(R (R Z4884 u72 72) u112 112),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u76 Z1445 76),Z6002,(R u76 Z1445 76),(R u76 Z1445 76)⟩,(R u49 Z2578 49),(R (R Z4016 u72 72) u102 102)⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z5213 u102 102),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u24 Z1617 24),(R Z6434 u119 119),(R u24 Z1617 24),(R u24 Z1617 24)⟩,(R Z2998 u124 124),Z4256⟩,⟨⟨(R u24 Z1006 24),(R Z5388 u102 102),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z2156,Z6912,Z2156,Z2156⟩,Z3413,(R Z4495 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4562 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1076 93),(R Z5445 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2197,Z7024,Z2197,Z2197⟩,Z3495⟩,⟨⟨Z247,(R Z4801 u72 72),Z247,Z247⟩,⟨Z1348,(R Z5619 u102 102),Z1348,Z1348⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z7714 u119 119),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3813⟩,⟨⟨(R u76 Z543 76),(R Z5092 u100 100),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1490 93),Z6094,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2682 49),Z4142⟩,⟨⟨Z923,Z5256,Z923,Z923⟩,⟨(R (R Z1759 u100 100) u102 102),Z6582,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,Z3158,(R Z4334 u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4652,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1145 u88 88),Z5488,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2241 u111 111),(R (R Z7169 u64 64) u119 119),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3582⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4824 u72 72),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1381,(R (R Z5712 u100 100) u112 112),Z1381,Z1381⟩,⟨(R u113 Z2515 113),(R Z7758 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3873⟩,⟨⟨(R u76 Z607 76),Z5127,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u29 Z1510 29),Z6194,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R (R (R Z2812 u39 39) u56 56) u63 63),Z4182⟩,⟨⟨Z968,Z5313,Z968,Z968⟩,⟨Z1832,(R Z6690 u119 119),Z1832,Z1832⟩,(R u127 (R (R (R Z3263 u111 111) u119 119) u125 125) 127),(R Z4387 u102 102)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4755 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1199 u88 88) u119 119),(R Z5527 u112 112),(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,⟨(R u45 Z2302 45),(R Z7396 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3649⟩,⟨⟨(R u24 Z359 24),(R Z4852 u72 72),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1415,(R (R Z5809 u102 102) u112 112),Z1415,Z1415⟩,⟨(R u113 Z2550 113),(R (R Z7829 u64 64) u119 119),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R Z3998 u72 72)⟩,⟨⟨(R u80 Z708 80),(R Z5178 u112 112),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1565 29),Z6366,(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2978,(R Z4216 u100 100)⟩,⟨⟨Z993,Z5350,Z993,Z993⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z6847 u64 64),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,Z3341,Z4447⟩⟩,⟨⟨⟨Z160,(R Z4777 u72 72),Z160,Z160⟩,⟨(R u93 Z1281 93),(R Z5572 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2335 45),Z7598,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3741⟩,⟨⟨(R u76 Z498 76),(R (R Z4896 u72 72) u112 112),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u76 Z1453 76),Z6018,(R u76 Z1453 76),(R u76 Z1453 76)⟩,(R u49 Z2588 49),(R (R Z4031 u72 72) u112 112)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5220,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1654 u88 88),Z6514,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u127 Z3038 127),(R Z4280 u102 102)⟩,⟨⟨Z1018,Z5419,Z1018,Z1018⟩,⟨Z2165,Z6950,Z2165,Z2165⟩,Z3424,(R Z4516 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4530,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1029,Z5425,Z1029,Z1029⟩,⟨Z2175,Z6983,Z2175,Z2175⟩,Z3455⟩,⟨⟨(R Z166 u12 12),(R Z4785 u72 72),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1307,Z5591,Z1307,Z1307⟩,⟨(R u109 Z2361 109),Z7625,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3761⟩,⟨⟨Z504,Z5066,Z504,Z504⟩,⟨(R u29 Z1471 29),Z6038,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u113 Z2604 113),Z4122⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5226 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6541,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u60 Z3054 60),Z4316⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4572 u100 100) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1095,(R Z5455 u102 102),Z1095,Z1095⟩,⟨Z2211,Z7061,Z2211,Z2211⟩,Z3503⟩,⟨⟨Z263,(R Z4807 u72 72),Z263,Z263⟩,⟨Z1355,(R Z5654 u102 102),Z1355,Z1355⟩,⟨(R u49 Z2495 49),Z7724,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3821⟩,⟨⟨Z557,Z5100,Z557,Z557⟩,⟨(R (R u93 Z1499 93) u125 125),Z6118,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R Z2757 u56 56),(R Z4151 u100 100)⟩,⟨⟨Z930,(R Z5263 u112 112),Z930,Z930⟩,⟨(R Z1787 u39 39),Z6630,(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z3183,Z4362⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4667,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1154 24),(R Z5501 u112 112),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u60 Z2248 60),Z7258,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3614⟩,⟨⟨(R Z323 u39 39),(R Z4832 u72 72),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1401,(R Z5723 u102 102),Z1401,Z1401⟩,⟨Z2522,Z7777,Z2522,Z2522⟩,Z3878⟩,⟨⟨(R u76 Z615 76),Z5141,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u93 Z1531 93),(R Z6218 u119 119),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2893,Z4196⟩,⟨⟨Z979,Z5320,Z979,Z979⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6745,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z3317,(R Z4404 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4762 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1206 24),Z5536,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2315 109),Z7524,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3677⟩,⟨⟨Z459,(R (R Z4862 u72 72) u100 100),Z459,Z459⟩,⟨(R u60 Z1428 60),Z5963,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u113 Z2555 113),Z7846,(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z4007 u72 72)⟩,⟨⟨(R Z746 u16 16),Z5197,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1590 93),Z6394,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2991,Z4228⟩,⟨⟨Z998,Z5367,Z998,Z998⟩,⟨(R u109 Z2115 109),(R Z6865 u119 119),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3359,Z4463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4535 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1037 u88 88),Z5432,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2182,(R Z6991 u64 64),Z2182,Z2182⟩,Z3462⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z4789 u72 72) u100 100),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1327,(R Z5599 u102 102),Z1327,Z1327⟩,⟨(R u45 Z2383 45),Z7690,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3765⟩,⟨⟨Z524,Z5073,Z524,Z524⟩,⟨(R u29 Z1476 29),Z6062,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2617 113),Z4132⟩,⟨⟨Z904,Z5233,Z904,Z904⟩,⟨Z1712,Z6550,Z1712,Z1712⟩,(R u60 Z3067 60),Z4321⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4599 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,Z5462,Z1114,Z1114⟩,⟨Z2223,Z7121,Z2223,Z2223⟩,Z3546⟩,⟨⟨Z281,(R Z4814 u72 72),Z281,Z281⟩,⟨Z1359,Z5661,Z1359,Z1359⟩,⟨(R u113 Z2507 113),Z7734,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3830⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z5106 u102 102),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1503 29),Z6142,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u120 Z2773 120),Z4164⟩,⟨⟨Z934,(R Z5275 u100 100),Z934,Z934⟩,⟨(R Z1815 u100 100),(R Z6651 u64 64),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R Z3207 u125 125),Z4377⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4688,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1161,Z5514,Z1161,Z1161⟩,⟨(R u60 Z2256 60),Z7315,(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3619⟩,⟨⟨Z343,(R (R Z4839 u72 72) u100 100),Z343,Z343⟩,⟨Z1408,Z5741,Z1408,Z1408⟩,⟨(R u49 Z2526 49),(R Z7795 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z3978 u72 72)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5150 u100 100),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1535 93),Z6258,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2934 113),Z4204⟩,⟨⟨Z985,Z5329,Z985,Z985⟩,⟨(R Z1946 u40 40),Z6830,(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z3323,Z4423⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4769 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1213 24),(R Z5549 u100 100),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u109 Z2326 109),Z7559,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3715⟩,⟨⟨(R Z481 u12 12),(R (R (R Z4871 u72 72) u102 102) u112 112),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1441,Z5986,Z1441,Z1441⟩,Z2574,(R (R Z4011 u72 72) u100 100)⟩,⟨⟨(R Z776 u111 111),Z5210,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6414,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R Z2995 u124 124),Z4247⟩,⟨⟨(R u24 Z1002 24),(R Z5376 u100 100),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z2149,Z6876,Z2149,Z2149⟩,Z3385,(R Z4479 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4548,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1041 u88 88),(R Z5438 u112 112),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2187,Z7002,Z2187,Z2187⟩,Z3489⟩,⟨⟨(R u65 Z227 65),(R Z4797 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1335,Z5606,Z1335,Z1335⟩,⟨(R (R Z2457 u16 16) u40 40),Z7699,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3800⟩,⟨⟨(R u76 Z539 76),Z5089,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1486 93),Z6082,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u120 Z2661 120),Z4138⟩,⟨⟨Z920,Z5245,Z920,Z920⟩,⟨Z1735,(R Z6566 u64 64),Z1735,Z1735⟩,(R (R u60 Z3077 60) u64 64),(R Z4330 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4616 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1142 u88 88),(R Z5475 u102 102),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2237 u111 111),Z7155,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3569⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4819 u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1369,(R Z5700 u112 112),Z1369,Z1369⟩,⟨(R u113 Z2512 113),Z7749,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3864⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5113,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1507 29),Z6178,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R (R Z2809 u56 56) u63 63),(R Z4170 u112 112)⟩,⟨⟨Z959,Z5292,Z959,Z959⟩,⟨Z1826,(R Z6674 u119 119),Z1826,Z1826⟩,(R u127 (R (R Z3259 u119 119) u125 125) 127),(R Z4384 u100 100)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4751 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1196 u88 88) u119 119),Z5521,(R (R Z1196 u88 88) u119 119),(R (R Z1196 u88 88) u119 119)⟩,⟨(R u45 Z2297 45),Z7377,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3642⟩,⟨⟨(R Z347 u72 72),(R Z4847 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1412,(R (R Z5797 u102 102) u112 112),Z1412,Z1412⟩,⟨(R u49 Z2531 49),Z7825,(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z3990 u72 72)⟩,⟨⟨(R Z694 u16 16),(R Z5163 u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1555 29),Z6350,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u60 Z2959 60),Z4211⟩,⟨⟨(R u24 Z990 24),(R Z5335 u112 112),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1950 u40 40),Z6839,(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z3333,(R Z4436 u102 102)⟩⟩,⟨⟨⟨Z139,(R Z4773 u72 72),Z139,Z139⟩,⟨(R (R u24 Z1227 24) u56 56),(R Z5557 u102 102),(R (R u24 Z1227 24) u56 56),(R (R u24 Z1227 24) u56 56)⟩,⟨(R u45 Z2331 45),(R Z7587 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3724⟩,⟨⟨Z491,(R Z4887 u72 72),Z491,Z491⟩,⟨(R u76 Z1447 76),Z6006,(R u76 Z1447 76),(R u76 Z1447 76)⟩,(R u49 Z2579 49),(R Z4023 u72 72)⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),Z5215,(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6494,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2999,Z4258⟩,⟨⟨(R u24 Z1007 24),(R Z5398 u112 112),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z2157,Z6914,Z2157,Z2157⟩,Z3417,(R Z4496 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4564 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1077 93),Z5448,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2198,Z7028,Z2198,Z2198⟩,Z3496⟩,⟨⟨Z249,(R Z4802 u72 72),Z249,Z249⟩,⟨Z1349,(R Z5623 u102 102),Z1349,Z1349⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z7715,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3816⟩,⟨⟨(R u76 Z544 76),(R Z5093 u102 102),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1491 93),(R Z6098 u64 64),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2713 113),Z4143⟩,⟨⟨Z924,(R Z5258 u100 100),Z924,Z924⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6586 u119 119),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R Z3179 u64 64),(R Z4336 u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4654 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1146,(R Z5489 u112 112),Z1146,Z1146⟩,⟨Z2242,Z7212,Z2242,Z2242⟩,Z3585⟩,⟨⟨Z300,(R Z4826 u72 72),Z300,Z300⟩,⟨Z1382,(R Z5715 u100 100),Z1382,Z1382⟩,⟨(R u113 Z2516 113),Z7761,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3874⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z5131,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1527 93),Z6206,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u120 Z2877 120),Z4183⟩,⟨⟨Z969,Z5314,Z969,Z969⟩,⟨Z1833,(R Z6694 u119 119),Z1833,Z1833⟩,(R u127 (R u120 Z3292 120) 127),(R Z4388 u102 102)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4756 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1200 u119 119),Z5530,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R u45 Z2303 45),Z7494,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3651⟩,⟨⟨(R u24 Z365 24),(R Z4853 u72 72),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u60 Z1417 60),(R Z5845 u112 112),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u113 Z2551 113),(R Z7831 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R Z4000 u72 72)⟩,⟨⟨(R u80 Z712 80),(R Z5185 u112 112),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1567 29),Z6374,(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2979,(R Z4219 u102 102)⟩,⟨⟨(R u24 Z994 24),Z5352,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u103 Z2016 103),Z6849,(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z3351,(R Z4450 u112 112)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4778 u72 72),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 Z1286 93),Z5575,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2336 45),Z7612,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3756⟩,⟨⟨(R u76 Z499 76),Z5058,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u76 Z1456 76),Z6022,(R u76 Z1456 76),(R u76 Z1456 76)⟩,(R u49 Z2589 49),(R (R Z4032 u72 72) u112 112)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5222,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6518 u119 119),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z3042 127),(R Z4296 u112 112)⟩,⟨⟨Z1019,Z5420,Z1019,Z1019⟩,⟨Z2166,Z6954,Z2166,Z2166⟩,Z3427,(R Z4518 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22991 ok22991)
