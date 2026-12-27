import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
private def s21410 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9150548916650155622428) (lf 286725) (lf 286725)) (node (lf 8707709976289488486564) (lf 137998642118676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 999917328870719638) (lf 8560118003799113007142) (lf 999917328870719638) (lf 999917328870719638)) (lf 3162383)) (node (node (lf 9597722763) (lf 954857684640301100) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424759956) (lf 138000521166896) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1925351) (lf 3490125)) (node (node (lf 1237015) (lf 1116992771199860790) (lf 1237015) (lf 1237015)) (node (lf 2056371) (lf 1108016360619688046) (lf 2056371) (lf 2056371)) (lf 15906726061) (lf 954857689941966892)) (node (node (lf 125906229502117) (lf 792718755695558664) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504451858498) (lf 8560027917512914272268) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 136905775308983) (lf 105559559241744))) (node (node (node (lf 1089541) (lf 95668115193886) (lf 1089541) (lf 1089541)) (node (lf 7010555477762724118670) (lf 1130511268676403222) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 778323) (lf 9076626843361478115376) (lf 778323) (lf 778323)) (lf 3473693)) (node (node (lf 85771370446980) (lf 98967723868206) (lf 85771370446980) (lf 85771370446980)) (node (lf 135802102669479) (lf 1062950677531951160) (lf 135802102669479) (lf 135802102669479)) (lf 6778560549) (lf 3211625)) (node (node (lf 118208171532423) (lf 117660629778496) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559213) (lf 7305649318299359805448) (lf 12953559213) (lf 12953559213)) (lf 1958125) (lf 13087719478)) (node (node (lf 8486322024707295297670) (lf 1098963530357309448) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 6789140487533087719438) (lf 1663051) (lf 1663051)) (lf 66528306077785) (lf 136347495694352))) (node (node (node (lf 11074183301) (lf 9150539910550412492830) (lf 11074183301) (lf 11074183301)) (node (lf 4362477585) (lf 1130512369127571492) (lf 4362477585) (lf 4362477585)) (node (lf 1728667) (lf 1044943972181147718) (lf 1728667) (lf 1728667)) (lf 3359023)) (node (node (lf 783713206178758790) (lf 1116988373153349678) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 66524816023605) (lf 1107993270875504708) (lf 66524816023605) (lf 66524816023605)) (lf 7047274535) (lf 3424633)) (node (node (lf 1302683) (lf 116554675683404) (lf 1302683) (lf 1302683)) (node (lf 12953575607) (lf 792708307113869320) (lf 12953575607) (lf 12953575607)) (lf 9224480056519836713138) (lf 1597536)) (node (node (lf 7046733833) (lf 828747552983023628) (lf 7046733833) (lf 7046733833)) (node (lf 16040648847) (lf 6494001593950499291158) (lf 16040648847) (lf 16040648847)) (lf 1024123) (lf 7895981168451274506268))) (node (node (node (lf 11208302727) (lf 7896017206044386557996) (lf 11208302727) (lf 11208302727)) (node (lf 31339638579221) (lf 137999850078246) (lf 31339638579221) (lf 31339638579221)) (lf 6510338135) (lf 3473729)) (node (node (lf 10182981059645083369476) (lf 9150539922645040398388) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1007677) (lf 138005084799064) (lf 1007677) (lf 1007677)) (lf 13282196222757368004680) (lf 10939334672)) (node (node (lf 12819095703) (lf 136353804124246) (lf 12819095703) (lf 12819095703)) (node (lf 565315) (lf 1071931485487562760) (lf 565315) (lf 565315)) (lf 136905641205973) (lf 963864884028997648)) (node (node (lf 59926672416805) (lf 137998239465486) (lf 59926672416805) (lf 59926672416805)) (node (lf 1098999269653364932) (lf 828752497295687716) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 211114286383168) (lf 9298023790048298139676)))) (node (node (node (node (lf 1138821) (lf 10469769244) (lf 1138821) (lf 1138821)) (node (lf 8707709976289488437388) (lf 1130533258775068692) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9076798001593970114710) (lf 882796792335859750) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3408145)) (node (node (lf 7453250302387237781643) (lf 7896161321232462676012) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1499191) (lf 1130533260654116912) (lf 1499191) (lf 1499191)) (lf 1990891) (lf 3211609)) (node (node (lf 10256632915856606773254) (lf 138550679928886) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9224227824150015983770) (lf 6124949611188743929864) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16980484269) (lf 13087637548)) (node (node (lf 1026915284114751620) (lf 882790748243132424) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14430036103) (lf 7231916387398939181068) (lf 14430036103) (lf 14430036103)) (lf 1117028513516011702) (lf 6443040784))) (node (node (node (lf 4630585349) (lf 819742000042917918) (lf 4630585349) (lf 4630585349)) (node (lf 8781505959783715618958) (lf 1130531059885998102) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 104576584825608356753915930) (lf 1044931877553242160) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3408159)) (node (node (lf 1171471) (lf 864786792409727022) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925158) (lf 1130537659237564472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15638241445) (lf 3244397)) (node (node (lf 10134659209) (lf 136352327729216) (lf 10134659209) (lf 10134659209)) (node (lf 12685058205) (lf 9002749773083725561864) (lf 12685058205) (lf 12685058205)) (lf 1941737) (lf 12886237248)) (node (node (lf 7046750245) (lf 698136016963354636) (lf 7046750245) (lf 7046750245)) (node (lf 59928551661581) (lf 9002758783581515202574) (lf 59928551661581) (lf 59928551661581)) (lf 8120901689) (lf 6346391615862070296604))) (node (node (node (lf 1105927) (lf 1116979577060327454) (lf 1105927) (lf 1105927)) (node (lf 12953460909) (lf 1071946881670430756) (lf 12953460909) (lf 12953460909)) (node (lf 1810525) (lf 9076870070726705397868) (lf 1810525) (lf 1810525)) (lf 3424565)) (node (node (lf 26939175837705) (lf 138550143057966) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416639157) (lf 1044943975603830854) (lf 12416639157) (lf 12416639157)) (lf 6912794663) (lf 3391869)) (node (node (lf 10478020865789331144716) (lf 138546787385420) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819292319) (lf 7231952413996934955016) (lf 12819292319) (lf 12819292319)) (lf 68727329169461) (lf 16913031292)) (node (node (lf 7046897673) (lf 85221547114508) (lf 7046897673) (lf 7046897673)) (node (lf 16309199059) (lf 6494001601647080685604) (lf 16309199059) (lf 16309199059)) (lf 2072701) (lf 94568469331996))) (node (node (node (lf 13355835527) (lf 98967589650476) (lf 13355835527) (lf 13355835527)) (node (lf 64324987297813) (lf 1130533259983028262) (lf 64324987297813) (lf 64324987297813)) (lf 14967038111) (lf 3195205)) (node (node (lf 99516339626131) (lf 1116991671688233012) (lf 99516339626131) (lf 99516339626131)) (node (lf 94905178124558540946620442) (lf 1071984265065775208) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 7449976939) (lf 774708756574732316)) (node (node (lf 1581213) (lf 16912449632) (lf 1581213) (lf 1581213)) (node (lf 1728707) (lf 9076861008551869251592) (lf 1728707) (lf 1728707)) (lf 139104664330421) (lf 963865983540641808)) (node (node (lf 90673421184014633310388236) (lf 1130534357884059662) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 9003002017000365523092) (lf 882795692824231972) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3219847) (lf 85768350007324)))) (node (node (node (node (lf 1138823) (lf 774706002158518302) (lf 1138823) (lf 1138823)) (node (lf 61026184060943) (lf 738675561106538518) (lf 61026184060943) (lf 61026184060943)) (node (lf 53332287348809) (lf 8707908129171172032550) (lf 53332287348809) (lf 53332287348809)) (lf 3522833)) (node (node (lf 24740957921293) (lf 9150548925446248644652) (lf 24740957921293) (lf 24740957921293)) (node (lf 30239992635415) (lf 882806692436803640) (lf 30239992635415) (lf 30239992635415)) (lf 7315726437) (lf 3375457)) (node (node (lf 14429642899) (lf 12885491776) (lf 14429642899) (lf 14429642899)) (node (lf 8389140541) (lf 6051171642093026263048) (lf 8389140541) (lf 8389140541)) (lf 1648378493627318318) (lf 819754099167117364)) (node (node (lf 3691372583) (lf 85221278679048) (lf 3691372583) (lf 3691372583)) (node (lf 40136939708425) (lf 7231952416195958210572) (lf 40136939708425) (lf 40136939708425)) (lf 8121147509) (lf 6443073552))) (node (node (node (lf 4630814725) (lf 86867861635102) (lf 4630814725) (lf 4630814725)) (node (lf 35737416622125) (lf 1130537656955863062) (lf 35737416622125) (lf 35737416622125)) (node (lf 2056413) (lf 7305793459875714990136) (lf 2056413) (lf 2056413)) (lf 3309861)) (node (node (lf 25839664226311) (lf 95663954657326) (lf 25839664226311) (lf 25839664226311)) (node (lf 1515577) (lf 107762542116932) (lf 1515577) (lf 1515577)) (lf 16443547845) (lf 3211631)) (node (node (lf 1220745) (lf 1117009263874179144) (lf 1220745) (lf 1220745)) (node (lf 16980091037) (lf 7305658325498614562824) (lf 16980091037) (lf 16980091037)) (lf 130857723297968) (lf 963886881576763476)) (node (node (lf 3825524745) (lf 738675560435449868) (lf 3825524745) (lf 3825524745)) (node (lf 1663175) (lf 8560117990604973473806) (lf 1663175) (lf 1663175)) (lf 136905775554745) (lf 9150296715071022415900))) (node (node (node (lf 4764803079) (lf 138549069316126) (lf 4764803079) (lf 4764803079)) (node (lf 12282405043) (lf 1130500274633703462) (lf 12282405043) (lf 12282405043)) (lf 6510321693) (lf 3424567)) (node (node (lf 1225005488064790536) (lf 864790090944610356) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 16711622839) (lf 1130534361642156102) (lf 16711622839) (lf 16711622839)) (lf 15638257831) (lf 3506557)) (node (node (lf 10537312397) (lf 9150548947436481200212) (lf 10537312397) (lf 10537312397)) (node (lf 4362543153) (lf 8707691939896383438856) (lf 4362543153) (lf 4362543153)) (lf 112434676557187076642734132) (lf 85768349646864)) (node (node (lf 11745468587) (lf 1130531059214909452) (lf 11745468587) (lf 11745468587)) (node (lf 64327403610181) (lf 8707610890496253411364) (lf 64327403610181) (lf 64327403610181)) (lf 1139548161054703804) (lf 95667980976156))) (node (node (node (lf 7305658333200028598407) (lf 7822284272944942678060) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716973740197) (lf 1130538757541249062) (lf 101716973740197) (lf 101716973740197)) (lf 942181) (lf 3162439)) (node (node (lf 14295474325) (lf 138550545711156) (lf 14295474325) (lf 14295474325)) (node (lf 1548443) (lf 1071986464089030764) (lf 1548443) (lf 1548443)) (lf 9224444023324234301610) (lf 783720904101576748)) (node (node (lf 1351843) (lf 698136016694919176) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 6493920523659648335884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9298262528114529304756) (lf 954862082686615568)) (node (node (lf 97318390292645) (lf 792718756500865044) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106488855) (lf 9003056033251550101540) (lf 48934106488855) (lf 48934106488855)) (lf 3350935) (lf 85768350040092)))) (node (node (node (node (lf 1204363) (lf 774706003769131038) (lf 1204363) (lf 1204363)) (node (lf 105015240155303) (lf 1130500273559961622) (lf 105015240155303) (lf 105015240155303)) (node (lf 66526963769417) (lf 828759094365454384) (lf 66526963769417) (lf 66526963769417)) (lf 3277079)) (node (node (lf 81000834017446539126980612) (lf 11543511084) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93696104730989123407855638) (lf 101165472350264) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7852630117) (lf 3539297)) (node (node (lf 14429642887) (lf 954868680561950784) (lf 14429642887) (lf 14429642887)) (node (lf 4094009373) (lf 6125057697579801018376) (lf 4094009373) (lf 4094009373)) (lf 16040911023) (lf 12080930868)) (node (node (lf 819750800901554310) (lf 1062934733338279944) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333745221) (lf 9076861010750892507148) (lf 57730333745221) (lf 57730333745221)) (lf 8121147481) (lf 1117009263874179088))) (node (node (node (lf 13221568645) (lf 1116979577060163614) (lf 13221568645) (lf 13221568645)) (node (lf 35737416622097) (lf 1130500274499485732) (lf 35737416622097) (lf 35737416622097)) (node (lf 2056415) (lf 891820484265033796) (lf 2056415) (lf 2056415)) (lf 3391789)) (node (node (lf 11745222795) (lf 11677564974) (lf 11745222795) (lf 11745222795)) (node (lf 4362543159) (lf 1062957274601717828) (lf 4362543159) (lf 4362543159)) (lf 1892455) (lf 3277173)) (node (node (lf 101165137297544) (lf 786504) (lf 101165137297544) (lf 101165137297544)) (node (lf 4362592287) (lf 9002758780282980319240) (lf 4362592287) (lf 4362592287)) (lf 16443662547) (lf 14362894422)) (node (node (lf 3288637449) (lf 1130494775330652172) (lf 3288637449) (lf 3288637449)) (node (lf 1630351) (lf 6494001592850987663380) (lf 1630351) (lf 1630351)) (lf 136905708437688) (lf 6715389547731715719196))) (node (node (node (lf 4764917767) (lf 95669054717996) (lf 4764917767) (lf 4764917767)) (node (lf 16308953267) (lf 1130511269750145062) (lf 16308953267) (lf 16308953267)) (lf 8389369885) (lf 3506491)) (node (node (lf 7748434236364146507923) (lf 98962489540660) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711688377) (lf 138004279394392) (lf 16711688377) (lf 16711688377)) (lf 15503777959) (lf 94568939094032)) (node (node (lf 10551816850382935736334) (lf 136353669906516) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559225) (lf 891787498916200456) (lf 12953559225) (lf 12953559225)) (lf 139104664576181) (lf 783720896249823248)) (node (node (lf 15772016811) (lf 747682759824424974) (lf 15772016811) (lf 15772016811)) (node (lf 102762974726248130400632900) (lf 7305703376888051138596) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8389599329) (lf 98966515908636))) (node (node (node (lf 4899086345) (lf 94563100852268) (lf 4899086345) (lf 4899086345)) (node (lf 134702591025317) (lf 1130511270421233712) (lf 134702591025317) (lf 134702591025317)) (lf 1925349) (lf 3293511)) (node (node (lf 99516339626117) (lf 12214435894) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564827) (lf 1108015261108060268) (lf 1564827) (lf 1564827)) (lf 13429788191944845590604) (lf 864785697394393132)) (node (node (lf 1351717) (lf 1130485978969063432) (lf 1351717) (lf 1351717)) (node (lf 116561454579844) (lf 6125057699778824273932) (lf 116561454579844) (lf 116561454579844)) (lf 136905775538391) (lf 963870381587218448)) (node (node (lf 130304007577765) (lf 1130511268542185492) (lf 130304007577765) (lf 130304007577765)) (node (lf 135804116164807) (lf 792724799788285990) (lf 135804116164807) (lf 135804116164807)) (lf 3178761) (lf 954848889352650780))))) (node (node (node (node (node (lf 155655) (lf 117658213859356) (lf 155655) (lf 155655)) (node (lf 8707655931444491223180) (lf 1044920335634071572) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1108007568553951382) (lf 8707691956389057855526) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3211535)) (node (node (lf 11476770955) (lf 963864884029259820) (lf 11476770955) (lf 11476770955)) (node (lf 9002839869819446395028) (lf 1044931880975925296) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1990887) (lf 3391829)) (node (node (lf 30238650327059) (lf 1135007169977778230) (lf 30238650327059) (lf 30238650327059)) (node (lf 1400987) (lf 1130538762373087342) (lf 1400987) (lf 1400987)) (lf 139104127639725) (lf 94568939520044)) (node (node (lf 125905692565637) (lf 1130500272620437512) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736542807803314182) (lf 6494001588452941152268) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 135805995245751) (lf 12885426192))) (node (node (node (lf 872488965) (lf 810734800788160542) (lf 872488965) (lf 872488965)) (node (lf 8781505959783715651750) (lf 1130512368188047382) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 778315) (lf 7305793455477668479024) (lf 778315) (lf 778315)) (lf 3490077)) (node (node (lf 94567463469188) (lf 7896026214343152943150) (lf 94567463469188) (lf 94567463469188)) (node (lf 100617327796375) (lf 1130533261190987832) (lf 100617327796375) (lf 100617327796375)) (lf 15906709733) (lf 3309929)) (node (node (lf 118209782210711) (lf 1116998268757999680) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559197) (lf 738665111585325064) (lf 12953559197) (lf 12953559197)) (lf 1958121) (lf 105564055633984)) (node (node (lf 3288653861) (lf 1130537656016338952) (lf 3288653861) (lf 3288653861)) (node (lf 1925323) (lf 6494001589552452780046) (lf 1925323) (lf 1925323)) (lf 66528306077753) (lf 786448))) (node (node (node (lf 13221666949) (lf 116558836432926) (lf 13221666949) (lf 13221666949)) (node (lf 106114751783085) (lf 90170356072484) (lf 106114751783085) (lf 106114751783085)) (node (lf 2056395) (lf 9076861042636729712710) (lf 2056395) (lf 2056395)) (lf 3408175)) (node (node (lf 9346855575561) (lf 1135002771931267118) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639541) (lf 1130538759554515012) (lf 8120639541) (lf 8120639541)) (lf 7986864231) (lf 3449251)) (node (node (lf 1269907) (lf 14227767372) (lf 1269907) (lf 1269907)) (node (lf 12953575599) (lf 8560081958509419560968) (lf 12953575599) (lf 12953575599)) (lf 2007157) (lf 16644333688)) (node (node (lf 3825606665) (lf 1130504670935449612) (lf 3825606665) (lf 3825606665)) (node (lf 1071978770662473870) (lf 6789194535126662774806) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 2072827) (lf 774704904257503260))) (node (node (node (lf 13355786375) (lf 810742497369554988) (lf 13355786375) (lf 13355786375)) (node (lf 64324987412517) (lf 1044926383417786406) (lf 64324987412517) (lf 64324987412517)) (lf 6510338079) (lf 3522881)) (node (node (lf 10537312403) (lf 116560312827956) (lf 10537312403) (lf 10537312403)) (node (lf 516147) (lf 138005219033176) (lf 516147) (lf 516147)) (lf 16712016103) (lf 13086818320)) (node (node (lf 8191210140077751713934) (lf 138552827412566) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 581699) (lf 1098953083654438920) (lf 581699) (lf 581699)) (lf 136905641205941) (lf 94564442800144)) (node (node (lf 59926672416781) (lf 1044920335231418382) (lf 59926672416781) (lf 59926672416781)) (node (lf 990909030104334484) (lf 8560118002699601379364) (lf 990909030104334484) (lf 990909030104334484)) (lf 3162371) (lf 105563585773596)))) (node (node (node (node (lf 1204357) (lf 136349911810076) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 1130534358286712852) (lf 1433647) (lf 1433647)) (node (lf 53332287348821) (lf 891803991590617126) (lf 53332287348821) (lf 53332287348821)) (lf 3440913)) (node (node (lf 1155085) (lf 954857685445673004) (lf 1155085) (lf 1155085)) (node (lf 31339772698647) (lf 1130537658700693552) (lf 31339772698647) (lf 31339772698647)) (lf 1925283) (lf 3277145)) (node (node (lf 10256777031044682629126) (lf 954868679756546112) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362575925) (lf 6493884492663606050824) (lf 4362575925) (lf 4362575925)) (lf 139104127590573) (lf 954858784151855150)) (node (node (lf 1026919682161262724) (lf 1130511267736879112) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1035945575395639430) (lf 792710506137124876) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1117028512710705334) (lf 136347495497744))) (node (node (node (lf 1409392645) (lf 100066161770526) (lf 1409392645) (lf 1409392645)) (node (lf 8781505959233624260750) (lf 1062934734277804054) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1827037) (lf 1071953475720118320) (lf 1827037) (lf 1827037)) (lf 3440927)) (node (node (lf 17043571204107) (lf 9298023799943902789678) (lf 17043571204107) (lf 17043571204107)) (node (lf 9076653869361651925142) (lf 1130538758749208632) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16443613413) (lf 3309933)) (node (node (lf 1237129) (lf 138551351017536) (lf 1237129) (lf 1237129)) (node (lf 16980091061) (lf 6494001586253917896712) (lf 16980091061) (lf 16980091061)) (lf 15906709681) (lf 13087801408)) (node (node (lf 3825606695) (lf 1130481581190922252) (lf 3825606695) (lf 3825606695)) (node (lf 12249052438445024641036) (lf 6789194530728616263694) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 66527500640313) (lf 6715326497336932417564))) (node (node (node (lf 1006706695) (lf 1134993975838244894) (lf 1006706695) (lf 1006706695)) (node (lf 105564995961004) (lf 1107975678689460260) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510321749) (lf 9076897092324469669996) (lf 6510321749) (lf 6510321749)) (lf 3506485)) (node (node (lf 10035244958226898321416) (lf 819754094670823476) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 136901614297269) (lf 1130531063107223622) (lf 136901614297269) (lf 136901614297269)) (lf 16040927463) (lf 3416479)) (node (node (lf 10478164998020038606868) (lf 786508) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819226783) (lf 7305739390291907379208) (lf 12819226783) (lf 12819226783)) (lf 112434676557187077582389332) (lf 783712100156669968)) (node (node (lf 10920940896786848186376) (lf 76974069055500) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 14295916691) (lf 6789149506826970382372) (lf 14295916691) (lf 14295916691)) (lf 8389566573) (lf 7822203199355556839452))) (node (node (node (lf 11208417415) (lf 819749696624312364) (lf 11208417415) (lf 11208417415)) (node (lf 93089501971846011145191444) (lf 1071947981182058534) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1826975) (lf 3227973)) (node (node (lf 117108525670547) (lf 1135006070466150452) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564861) (lf 1130534363923857512) (lf 1564861) (lf 1564861)) (lf 16040960235) (lf 783715955829489692)) (node (node (lf 12886196380) (lf 138555109113976) (lf 12886196380) (lf 12886196380)) (node (lf 1613893) (lf 6051171644292049518604) (lf 1613893) (lf 1613893)) (lf 9298276040563618513108) (lf 95663954444304)) (node (node (lf 90673421238059478307651596) (lf 1130485979774369812) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1098999269653250196) (lf 891802892078989348) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3260675) (lf 10469572636)))) (node (node (node (node (lf 1204359) (lf 774706002426953758) (lf 1204359) (lf 1204359)) (node (lf 61026049777679) (lf 747682760361295894) (lf 61026049777679) (lf 61026049777679)) (node (lf 66526963769431) (lf 9003056034351061729318) (lf 66526963769431) (lf 66526963769431)) (lf 3277077)) (node (node (lf 42333143965709) (lf 117659287601196) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424633159703) (lf 1130511270958104632) (lf 65424633159703) (lf 65424633159703)) (lf 7852597349) (lf 3408225)) (node (node (lf 10671546503) (lf 954868679756578880) (lf 10671546503) (lf 10671546503)) (node (lf 4094074925) (lf 6124958618387998687240) (lf 4094074925) (lf 4094074925)) (lf 1958123) (lf 864790095440904244)) (node (node (lf 100617059360903) (lf 137997836812296) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745223) (lf 828739303156154380) (lf 57730333745223) (lf 57730333745223)) (lf 66528440393833) (lf 136347495530512))) (node (node (node (lf 9463472261) (lf 10603790366) (lf 9463472261) (lf 9463472261)) (node (lf 26941189365777) (lf 1130538756467507222) (lf 26941189365777) (lf 26941189365777)) (node (lf 1810587) (lf 8560172056890246201400) (lf 1810587) (lf 1810587)) (lf 3326245)) (node (node (lf 25840603766799) (lf 11677532206) (lf 25840603766799) (lf 25840603766799)) (node (lf 35737953558581) (lf 138001863344196) (lf 35737953558581) (lf 35737953558581)) (lf 16443547813) (lf 3285391)) (node (node (lf 1515669) (lf 1135023662652096584) (lf 1515669) (lf 1515669)) (node (lf 1564735) (lf 747672310840082440) (lf 1564735) (lf 1564735)) (lf 1990771) (lf 116561319559252)) (node (node (lf 7046897703) (lf 738667312957390860) (lf 7046897703) (lf 7046897703)) (node (lf 1663119) (lf 1071934784022446094) (lf 1663119) (lf 1663119)) (lf 136905775456441) (lf 86871887822876))) (node (node (node (lf 1543626759) (lf 7084333445201925619756) (lf 1543626759) (lf 1543626759)) (node (lf 12148170899) (lf 828753601303609382) (lf 12148170899) (lf 12148170899)) (lf 6241820701) (lf 3359035)) (node (node (lf 1204243) (lf 9298023803242437673012) (lf 1204243) (lf 1204243)) (node (lf 12953526453) (lf 1130537660177088582) (lf 12953526453) (lf 12953526453)) (lf 16577847527) (lf 3539325)) (node (node (lf 14832345229) (lf 9298122900026426048596) (lf 14832345229) (lf 14832345229)) (node (lf 11806208975238779568176) (lf 7305793433487435923464) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 139104933028083) (lf 10469212176)) (node (node (lf 11611234443) (lf 1062934733606715404) (lf 11611234443) (lf 11611234443)) (node (lf 48933972254741) (lf 9002758795676143108132) (lf 48933972254741) (lf 48933972254741)) (lf 1139548161054572732) (lf 810733699934355484))) (node (node (node (lf 1122313) (lf 864785692898099244) (lf 1122313) (lf 1122313)) (node (lf 134702322573477) (lf 828759098861748272) (lf 134702322573477) (lf 134702322573477)) (lf 843811) (lf 3211591)) (node (node (lf 12147925125) (lf 864791190456238134) (lf 12147925125) (lf 12147925125)) (node (lf 2056381) (lf 1130534364192292972) (lf 2056381) (lf 2056381)) (lf 1941613) (lf 878297596391964716)) (node (node (lf 1368227) (lf 698139315229851656) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 6789068428839538032652) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 2023543) (lf 98962489376784)) (node (node (lf 130303739125901) (lf 1130500273425743892) (lf 130303739125901) (lf 130303739125901)) (node (lf 65426915254295) (lf 9076861023945032040484) (lf 65426915254295) (lf 65426915254295)) (lf 3449251) (lf 1134992876326453276)))) (node (node (node (node (lf 1335435) (lf 9150359766565317345310) (lf 1335435) (lf 1335435)) (node (lf 97318524477583) (lf 828747553654112278) (lf 97318524477583) (lf 97318524477583)) (node (lf 12691900403601495457864) (lf 8560118009296671146032) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3375389)) (node (node (lf 95118293049483) (lf 136350985551916) (lf 95118293049483) (lf 95118293049483)) (node (lf 101717107957927) (lf 138001058037816) (lf 101717107957927) (lf 101717107957927)) (lf 7315693637) (lf 3162467)) (node (node (lf 14429905047) (lf 9150539929242110165056) (lf 14429905047) (lf 14429905047)) (node (lf 8389107757) (lf 6493992579054663139336) (lf 8389107757) (lf 8389107757)) (lf 1958063) (lf 13087703092)) (node (node (lf 1035927981531652258) (lf 1130533257969762312) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933166948361) (lf 6493920524759159963662) (lf 48933166948361) (lf 48933166948361)) (lf 66528440295513) (lf 14227767312))) (node (node (node (lf 10000375941) (lf 10603823134) (lf 10000375941) (lf 10000375941)) (node (lf 4362477613) (lf 828752501791981604) (lf 4362477613) (lf 4362477613)) (node (lf 1826971) (lf 8560181070686570725444) (lf 1826971) (lf 1826971)) (lf 3440941)) (node (node (lf 10671480967) (lf 954858784957300782) (lf 10671480967) (lf 10671480967)) (node (lf 66524816023607) (lf 1130533261996294212) (lf 66524816023607) (lf 66524816023607)) (lf 7449944167) (lf 3309941)) (node (node (lf 237595) (lf 16643981384) (lf 237595) (lf 237595)) (node (lf 4228309039) (lf 6789194527430081380360) (lf 4228309039) (lf 4228309039)) (lf 16443662515) (lf 786467)) (node (node (lf 7046832165) (lf 792710503452598284) (lf 7046832165) (lf 7046832165)) (node (lf 1958031) (lf 6789194534027151147028) (lf 1958031) (lf 1958031)) (lf 1121531563521933496) (lf 774704902646890524))) (node (node (node (lf 4765048839) (lf 7084360466799689891884) (lf 4765048839) (lf 4765048839)) (node (lf 8929043885775664726162) (lf 891803996086911014) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 16980353237) (lf 3350935)) (node (node (lf 1220629) (lf 12080185396) (lf 1220629) (lf 1220629)) (node (lf 1116998273120780468) (lf 129752774836312) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 9076870068535266164902) (lf 95668450738192)) (node (node (lf 10551960982613777399830) (lf 138552693194836) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559217) (lf 8560181037701221892104) (lf 12953559217) (lf 12953559217)) (lf 139104933028069) (lf 864785690750451728)) (node (node (lf 8633859947400709554314) (lf 792718756098211854) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102762974726248130400632852) (lf 792723700276658212) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8389599297) (lf 819740900531290140))) (node (node (node (lf 9740205138888510980100) (lf 954857684640268332) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 134702322458773) (lf 891809493645049904) (lf 134702322458773) (lf 134702322458773)) (lf 1990885) (lf 3342663)) (node (node (lf 117108525670533) (lf 954863183003811894) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056383) (lf 1130538762238869612) (lf 2056383) (lf 2056383)) (lf 13429788191944845590572) (lf 94563100622883)) (node (node (lf 3557138469) (lf 738675560167014408) (lf 3557138469) (lf 3557138469)) (node (lf 125357547602052) (lf 6493992581253686394892) (lf 125357547602052) (lf 125357547602052)) (lf 136905775538359) (lf 100062001020944)) (node (node (lf 103915460010125) (lf 891797948303196180) (lf 103915460010125) (lf 103915460010125)) (node (lf 118211661586583) (lf 8560081975002093977638) (lf 118211661586583) (lf 118211661586583)) (lf 3211529) (lf 9150539909450900865052))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1116978477548699676) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709976289488486540) (lf 1130531059751780372) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1108003719927611542) (lf 8781478932684030279718) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3244303)) (node (node (lf 13624254603) (lf 94564443062316) (lf 13624254603) (lf 13624254603)) (node (lf 9002857884217955877012) (lf 1130531061630828592) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1892547) (lf 3539285)) (node (node (lf 30238650327047) (lf 12214599734) (lf 30238650327047) (lf 30238650327047)) (node (lf 2056363) (lf 1130538762775740532) (lf 2056363) (lf 2056363)) (lf 16980484325) (lf 1116987276527599660)) (node (node (lf 810742502000967812) (lf 828747552714588168) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98531217821732469624815622) (lf 6789149493632830849036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1117028513516142806) (lf 5100863504))) (node (node (node (lf 1409359877) (lf 98966650126366) (lf 1409359877) (lf 1409359877)) (node (lf 8781442908838841073806) (lf 137998776336406) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1007711) (lf 882802289893998640) (lf 1007711) (lf 1007711)) (lf 3522845)) (node (node (lf 94568470126730) (lf 819750796135940142) (lf 94568470126730) (lf 94568470126730)) (node (lf 135801968320663) (lf 1071957876786708536) (lf 135801968320663) (lf 135801968320663)) (lf 16443580645) (lf 3178861)) (node (node (lf 7896026205551422750854) (lf 1135012667535917120) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16980123837) (lf 8560027915313891016712) (lf 16980123837) (lf 16980123837)) (lf 16040927409) (lf 105564055797824)) (node (node (lf 3825524773) (lf 1107970729612066824) (lf 3825524773) (lf 3825524773)) (node (lf 1663115) (lf 6789149494732342476814) (lf 1663115) (lf 1663115)) (lf 66528305946681) (lf 16643981328))) (node (node (node (lf 13221798021) (lf 9150548917749667250206) (lf 13221798021) (lf 13221798021)) (node (lf 11879702701) (lf 1044925283906158628) (lf 11879702701) (lf 11879702701)) (node (lf 1663131) (lf 1108015258624950360) (lf 1663131) (lf 1663131)) (lf 3457327)) (node (node (lf 26939175854093) (lf 11677728814) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120705081) (lf 108862053744710) (lf 8120705081) (lf 8120705081)) (lf 7449927751) (lf 3187075)) (node (node (lf 1269899) (lf 14362001484) (lf 1269899) (lf 1269899)) (node (lf 12953575583) (lf 9002803816279254106120) (lf 12953575583) (lf 12953575583)) (lf 68727597867061) (lf 16644595832)) (node (node (lf 7046897713) (lf 882790748511567884) (lf 7046897713) (lf 7046897713)) (node (lf 5839167571) (lf 9076590800270807924758) (lf 5839167571) (lf 5839167571)) (lf 2056435) (lf 9150359765465805717532))) (node (node (node (lf 10134610055) (lf 9150395803058917769260) (lf 10134610055) (lf 10134610055)) (node (lf 31339638464533) (lf 1130531060959739942) (lf 31339638464533) (lf 31339638464533)) (lf 6376054815) (lf 3547567)) (node (node (lf 12147925139) (lf 9150548929844295155764) (lf 12147925139) (lf 12147925139)) (node (lf 516139) (lf 1062977065811017832) (lf 516139) (lf 516139)) (lf 16712016101) (lf 1335312)) (node (node (lf 1302685) (lf 1135043453861691488) (lf 1302685) (lf 1302685)) (node (lf 1614019) (lf 8707908112678497615880) (lf 1614019) (lf 1614019)) (lf 136905641074869) (lf 11543085072)) (node (node (lf 59926403915789) (lf 1062934733740933134) (lf 59926403915789) (lf 59926403915789)) (node (lf 1098999269653364884) (lf 8707691955289546227748) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3187075) (lf 954848888547246108)))) (node (node (node (node (lf 1335429) (lf 138548935098396) (lf 1335429) (lf 1335429)) (node (lf 26941189316623) (lf 1130537656821645332) (lf 26941189316623) (lf 26941189316623)) (node (lf 48934106603593) (lf 1044926379995103270) (lf 48934106603593) (lf 48934106603593)) (lf 3457297)) (node (node (lf 15944059559947) (lf 9150539918246993887276) (lf 15944059559947) (lf 15944059559947)) (node (lf 65424767508519) (lf 1107982275759226928) (lf 65424767508519) (lf 65424767508519)) (lf 1990819) (lf 3391835)) (node (node (lf 10256777044238822162438) (lf 105559559307328) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362575917) (lf 6789032397843495747592) (lf 4362575917) (lf 4362575917)) (lf 1135037413930598572) (lf 11678277678)) (node (node (lf 8412526040113556504708) (lf 891797947497889800) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964805) (lf 8560081960708442816524) (lf 48933166964805) (lf 48933166964805)) (lf 1112522164304265398) (lf 589840))) (node (node (node (lf 4630618117) (lf 864777996316704798) (lf 4630618117) (lf 4630618117)) (node (lf 1450033) (lf 1130533258909286422) (lf 1450033) (lf 1450033)) (node (lf 1810643) (lf 9003056039848619868208) (lf 1810643) (lf 1810643)) (lf 3473695)) (node (node (lf 25839664226315) (lf 105564793733166) (lf 25839664226315) (lf 25839664226315)) (node (lf 9076626847213796245654) (lf 891820488761327684) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15906676933) (lf 3342701)) (node (node (lf 1515671) (lf 116553870311496) (lf 1515671) (lf 1515671)) (node (lf 12684992669) (lf 6789149491433807593480) (lf 12684992669) (lf 12684992669)) (lf 1941681) (lf 117660831105096)) (node (node (lf 3288653833) (lf 698139315498287116) (lf 3288653833) (lf 3288653833)) (node (lf 12249124496039062568972) (lf 792711605648752654) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 113643491687329514818043960) (lf 711654508132024348))) (node (node (node (lf 1543577607) (lf 10603986974) (lf 1543577607) (lf 1543577607)) (node (lf 1466419) (lf 792724804284579878) (lf 1466419) (lf 1466419)) (lf 6510321741) (lf 3359031)) (node (node (lf 1225005488064806924) (lf 864790089602433076) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 12953526455) (lf 1062958374113345606) (lf 12953526455) (lf 12953526455)) (lf 16577798375) (lf 3441021)) (node (node (lf 10478164998020038606860) (lf 16643981388) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 864796144030826654) (lf 828737104132898824) (lf 864796144030826654) (lf 864796144030826654)) (lf 112434676557187077582258228) (lf 85766739034128)) (node (node (lf 1400875) (lf 137998105247756) (lf 1400875) (lf 1400875)) (node (lf 16309215443) (lf 747687704002871332) (lf 16309215443) (lf 16309215443)) (lf 114852565098911132447113276) (lf 783712103512260636))) (node (node (node (lf 13355901063) (lf 100067101294636) (lf 13355901063) (lf 13355901063)) (node (lf 93091568025198314593337380) (lf 1130534359494672422) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1585320401457348696) (lf 3260741)) (node (node (lf 10537312389) (lf 12080382004) (lf 10537312389) (lf 10537312389)) (node (lf 1548467) (lf 1130537662458789992) (lf 1548467) (lf 1548467)) (lf 15906726059) (lf 89620667269148)) (node (node (lf 303139) (lf 698134917183275016) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 6124958620587021942796) (lf 46734412161093) (lf 46734412161093)) (lf 9298276040563618513076) (lf 11677319184)) (node (node (lf 90673421238057828838834188) (lf 738675560972320788) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1761367) (lf 1044925280483475492) (lf 1761367) (lf 1761367)) (lf 3285391) (lf 954848888547278876)))) (node (node (node (node (lf 1335431) (lf 7822194193255813709854) (lf 1335431) (lf 1335431)) (node (lf 91276186993368266130636814) (lf 1130494776001740822) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 53332287332425) (lf 9076861025044543668262) (lf 53332287332425) (lf 53332287332425)) (lf 3293461)) (node (node (lf 42334217707533) (lf 1116987273641721900) (lf 42334217707533) (lf 42334217707533)) (node (lf 93694038668630720082395158) (lf 891813891691561016) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 7047258181) (lf 3473761)) (node (node (lf 12282224791) (lf 105559559340096) (lf 12282224791) (lf 12282224791)) (node (lf 4094074909) (lf 6493893499862860808200) (lf 4094074909) (lf 4094074909)) (lf 16040943791) (lf 98966985867316)) (node (node (lf 127005875364007) (lf 1044920334828765192) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964745) (lf 8560117989505461846028) (lf 48933166964745) (lf 48933166964745)) (lf 66528440393817) (lf 622608))) (node (node (node (lf 10000343173) (lf 954849988058906654) (lf 10000343173) (lf 10000343173)) (node (lf 4362477615) (lf 747687708499165220) (lf 4362477615) (lf 4362477615)) (node (lf 1827027) (lf 8560181064089500958776) (lf 1827027) (lf 1827027)) (lf 3457321)) (node (node (lf 9961448974183116652550) (lf 95663954690094) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3825655861) (lf 1044942876092203076) (lf 3825655861) (lf 3825655861)) (lf 15369543845) (lf 3482023)) (node (node (lf 12416360585) (lf 14227767368) (lf 12416360585) (lf 12416360585)) (node (lf 4362592311) (lf 8560036922513145774088) (lf 4362592311) (lf 4362592311)) (lf 7986913395) (lf 1135023667417153620)) (node (node (lf 7046750217) (lf 1130493675819008012) (lf 7046750217) (lf 7046750217)) (node (lf 1827015) (lf 9076861011850404134926) (lf 1827015) (lf 1827015)) (lf 136905641238713) (lf 6420241642551826022428))) (node (node (node (lf 2617368583) (lf 783720898263105580) (lf 2617368583) (lf 2617368583)) (node (lf 16308936883) (lf 1130504672680280102) (lf 16308936883) (lf 16308936883)) (lf 8389369933) (lf 3391803)) (node (node (lf 1543675923) (lf 105565196386356) (lf 1543675923) (lf 1543675923)) (node (lf 136902151184565) (lf 1130538759688732742) (lf 136902151184565) (lf 136902151184565)) (lf 16040911015) (lf 3383707)) (node (node (lf 8117414155484147122316) (lf 117661971955796) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575609) (lf 882780299661443080) (lf 12953575609) (lf 12953575609)) (lf 136905641320661) (lf 86867861291024)) (node (node (lf 15772000427) (lf 1098963530625744908) (lf 15772000427) (lf 15772000427)) (node (lf 64327403610133) (lf 6789194542823244169252) (lf 64327403610133) (lf 64327403610133)) (lf 1139548160517701820) (lf 7822230220953321111580))) (node (node (node (lf 4899020807) (lf 9298023798844391161900) (lf 4899020807) (lf 4899020807)) (node (lf 103916265447589) (lf 1130504673351368752) (lf 103916265447589) (lf 103916265447589)) (lf 106994141370981130044981282) (lf 3227975)) (node (node (lf 14295408773) (lf 105565330604086) (lf 14295408773) (lf 14295408773)) (node (lf 1564851) (lf 1099008061853302892) (lf 1564851) (lf 1564851)) (lf 68726792478797) (lf 810742501865848876)) (node (node (lf 1400995) (lf 1130484879457419272) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 666609716570521612) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 66528440148023) (lf 12080021520)) (node (node (lf 103915728511141) (lf 828747553519894548) (lf 103915728511141) (lf 103915728511141)) (node (lf 65426780905495) (lf 6789194543922755797030) (lf 65426780905495) (lf 65426780905495)) (lf 3514795) (lf 10469605404)))) (node (node (node (node (lf 1597587) (lf 94568603549726) (lf 1597587) (lf 1597587)) (node (lf 131403519221927) (lf 1130504671606538262) (lf 131403519221927) (lf 131403519221927)) (node (lf 12691900407449987481672) (lf 8707691961886615994416) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3391773)) (node (node (lf 95118293049477) (lf 138550008840236) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015777091751) (lf 1044936279022436408) (lf 105015777091751) (lf 105015777091751)) (lf 7315693605) (lf 3195235)) (node (node (lf 118208171532435) (lf 9298113881832055013440) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107741) (lf 6789140484234552836104) (lf 8389107741) (lf 8389107741)) (lf 16040943791) (lf 864791194952532022)) (node (node (lf 1035923583015338118) (lf 1071941932593037320) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259970569) (lf 6125057700878335901710) (lf 57729259970569) (lf 57729259970569)) (lf 8121131113) (lf 1117010363385823248))) (node (node (node (lf 11074117765) (lf 7896161313535881281566) (lf 11074117765) (lf 11074117765)) (node (lf 3288702993) (lf 882795697320525860) (lf 3288702993) (lf 3288702993)) (node (lf 1728715) (lf 1044942872669519940) (lf 1728715) (lf 1728715)) (lf 3457325)) (node (node (lf 11745222791) (lf 116559910174766) (lf 11745222791) (lf 11745222791)) (node (lf 8120639543) (lf 1130534361507938372) (lf 8120639543) (lf 8120639543)) (lf 7986815079) (lf 3252619)) (node (node (lf 253979) (lf 16912449608) (lf 253979) (lf 253979)) (node (lf 4228309023) (lf 7231916385199915925512) (lf 4228309023) (lf 4228309023)) (lf 16577880243) (lf 1335392)) (node (node (lf 3825508361) (lf 792718755963994124) (lf 3825508361) (lf 3825508361)) (node (lf 13624729743) (lf 8560081965106489327636) (lf 13624729743) (lf 13624729743)) (lf 136905708339384) (lf 774704902915325980))) (node (node (node (lf 9597689991) (lf 810742496027377708) (lf 9597689991) (lf 9597689991)) (node (lf 1482805) (lf 1130512369261789222) (lf 1482805) (lf 1482805)) (lf 14832803997) (lf 3375425)) (node (node (lf 29139004465171) (lf 98962489573428) (lf 29139004465171) (lf 29139004465171)) (node (lf 499763) (lf 138004547862616) (lf 499763) (lf 499763)) (lf 1908841) (lf 98966985670672)) (node (node (lf 10551960982613777399822) (lf 14362083414) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953526449) (lf 1044909887320686600) (lf 12953526449) (lf 12953526449)) (lf 139104933028053) (lf 94562832187408)) (node (node (lf 1417261) (lf 828747553117241358) (lf 1417261) (lf 1417261)) (node (lf 134704470319301) (lf 8560081973902582349860) (lf 134704470319301) (lf 134704470319301)) (lf 8389402689) (lf 100066027552796))) (node (node (node (lf 9195012228) (lf 94564443029548) (lf 9195012228) (lf 9195012228)) (node (lf 6936804533563976614036) (lf 1130512369932877872) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1876163) (lf 3391821)) (node (node (lf 117110136348821) (lf 116560447045686) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466539) (lf 1099009161364930670) (lf 1466539) (lf 1466539)) (lf 13429720636300764741676) (lf 94568939356204)) (node (node (lf 88255274414894044026257412) (lf 747682759421771784) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1026937276495052932) (lf 6789140486433576091660) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 136905775440087) (lf 1116992771199516688)) (node (node (lf 130303739076749) (lf 1130512368053829652) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609976533143) (lf 8707655927592038826022) (lf 122609976533143) (lf 122609976533143)) (lf 3326217) (lf 9298113862040845713436))))) (node (node (node (node (node (lf 1106053) (lf 1134992876326617116) (lf 1106053) (lf 1106053)) (node (lf 8707709974640019669132) (lf 1062934734143586324) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1108007568553853078) (lf 7305793449980110340134) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3260687)) (node (node (lf 11476787339) (lf 11543347244) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424645268) (lf 1062946279485440048) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1892515) (lf 3424599)) (node (node (lf 47832447049751) (lf 136351656640566) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056347) (lf 6051162634893771505672) (lf 2056347) (lf 2056347)) (lf 15906676909) (lf 11544059948)) (node (node (lf 1026919682631049378) (lf 1130504670667014152) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15503909063) (lf 6789194529629104635916) (lf 15503909063) (lf 15503909063)) (lf 1117028513516142774) (lf 117653516124176))) (node (node (node (lf 2483101701) (lf 7896026205547059920926) (lf 2483101701) (lf 2483101701)) (node (lf 8781505959783715651726) (lf 1044920335768289302) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 680011) (lf 891809489148756016) (lf 680011) (lf 680011)) (lf 3359007)) (node (node (lf 94568470126724) (lf 100067235512366) (lf 94568470126724) (lf 94568470126724)) (node (lf 7010591510958326464662) (lf 1130534360702631992) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15638241477) (lf 3195245)) (node (node (lf 1237141) (lf 12885688384) (lf 1237141) (lf 1237141)) (node (lf 12685058221) (lf 8707601867903835865096) (lf 12685058221) (lf 12685058221)) (lf 1958065) (lf 107215269396544)) (node (node (lf 2617548809) (lf 1130538755527983112) (lf 2617548809) (lf 2617548809)) (node (lf 59928551710789) (lf 747675609374965774) (lf 59928551710789) (lf 59928551710789)) (lf 8121032793) (lf 16912449552))) (node (node (node (lf 7231862348606289805445) (lf 117658348077086) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12953460911) (lf 1062939682415673380) (lf 12953460911) (lf 12953460911)) (node (lf 9224371956932425629850) (lf 9076861061328427384936) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3391797)) (node (node (lf 26939175854089) (lf 136351119769646) (lf 26939175854089) (lf 26939175854089)) (node (lf 106115288719541) (lf 138001997561926) (lf 106115288719541) (lf 106115288719541)) (lf 7986798663) (lf 3219847)) (node (node (lf 1286173) (lf 136347495694412) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 9076590792574226530312) (lf 12819292335) (lf 12819292335)) (lf 66528305913909) (lf 16912769148)) (node (node (lf 7046832137) (lf 1130512367516958732) (lf 7046832137) (lf 7046832137)) (node (lf 14430150867) (lf 9076861016248450646038) (lf 14430150867) (lf 14430150867)) (lf 2056427) (lf 9297933718055750565916))) (node (node (node (lf 11208351879) (lf 9297969755648862617644) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864341) (lf 1062940781927301158) (lf 64325255864341) (lf 64325255864341)) (lf 1827031) (lf 3178821)) (node (node (lf 14295408787) (lf 117659824472116) (lf 14295408787) (lf 14295408787)) (node (lf 417835) (lf 1130533264412213352) (lf 417835) (lf 417835)) (lf 136355080093924) (lf 1597456)) (node (node (lf 1581215) (lf 16643981408) (lf 1581215) (lf 1581215)) (node (lf 1630403) (lf 9003056017858387312648) (lf 1630403) (lf 1630403)) (lf 139104664461493) (lf 864786790262095888)) (node (node (lf 90671650296583557193433100) (lf 1071941932995690510) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1098995421161226388) (lf 7305793448880598712356) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3195139) (lf 963856087936204828)))) (node (node (node (node (lf 1597573) (lf 7084324430306089467934) (lf 1597573) (lf 1597573)) (node (lf 61026184060967) (lf 1107970730417373204) (lf 61026184060967) (lf 61026184060967)) (node (lf 66526426882133) (lf 1071947978161979430) (lf 66526426882133) (lf 66526426882133)) (lf 3490065)) (node (node (lf 15944059559941) (lf 116559775957036) (lf 15944059559941) (lf 15944059559941)) (node (lf 65424767508503) (lf 1130538758212337712) (lf 65424767508503) (lf 65424767508503)) (lf 8929278100447367282850) (lf 3318163)) (node (node (lf 10671546515) (lf 1116998268757803072) (lf 10671546515) (lf 10671546515)) (node (lf 4362575901) (lf 8559919828922833928200) (lf 4362575901) (lf 4362575901)) (lf 1957999) (lf 13087653934)) (node (node (lf 1368103) (lf 1130512367248523272) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 9076590794773249785868) (lf 57729259987013) (lf 57729259987013)) (lf 2039929) (lf 116553870311440))) (node (node (node (lf 4630683653) (lf 105563719991326) (lf 4630683653) (lf 4630683653)) (node (lf 3288719405) (lf 1130534358420930582) (lf 3288719405) (lf 3288719405)) (node (lf 1810635) (lf 9076861030542101807152) (lf 1810635) (lf 1810635)) (lf 3227941)) (node (node (lf 17043571204103) (lf 963865983540854830) (lf 17043571204103) (lf 17043571204103)) (node (lf 9076653869361651826838) (lf 1130512371275055172) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15906676901) (lf 3162479)) (node (node (lf 12416376969) (lf 963886874261880904) (lf 12416376969) (lf 12416376969)) (node (lf 16980091053) (lf 7231871349203642138632) (lf 16980091053) (lf 16980091053)) (lf 1908913) (lf 1597512)) (node (node (lf 7046832167) (lf 1130484879725854732) (lf 7046832167) (lf 7046832167)) (node (lf 12249124504285601103884) (lf 8560081961807954444302) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 136905775554793) (lf 711654509474201628))) (node (node (node (lf 2617319431) (lf 136350046027806) (lf 2617319431) (lf 2617319431)) (node (lf 3691421747) (lf 792724802137096230) (lf 3691421747) (lf 3691421747)) (lf 8389402717) (lf 3408183)) (node (node (lf 1225005488064806920) (lf 7822284277342989189172) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 136902151184567) (lf 1130533262130511942) (lf 136902151184567) (lf 136902151184567)) (lf 15638257863) (lf 3473789)) (node (node (lf 85837127663780156267462668) (lf 16912449612) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1581121) (lf 8560117987306438590472) (lf 1581121) (lf 1581121)) (lf 112434528969722038816768052) (lf 85767007469584)) (node (node (lf 3154485291) (lf 1044920335097200652) (lf 3154485291) (lf 3154485291)) (node (lf 14430134419) (lf 8560036937906308562980) (lf 14430134419) (lf 14430134419)) (lf 1139548161054703836) (lf 9297942725255005323292))) (node (node (node (lf 13356032135) (lf 864785691287486508) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593337364) (lf 1130537658029604902) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 843877) (lf 3293509)) (node (node (lf 12147990677) (lf 136351522422836) (lf 12147990677) (lf 12147990677)) (node (lf 1548459) (lf 1130538761970434152) (lf 1548459) (lf 1548459)) (lf 16040943787) (lf 86867861331998)) (node (node (lf 319523) (lf 1130480481410842632) (lf 319523) (lf 319523)) (node (lf 97926681115943860034904130) (lf 6051198665889813790732) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 9150688575524852891828) (lf 98960878764048)) (node (node (lf 90673421238059478307602444) (lf 1130494775867523092) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 65426915254343) (lf 8707908128071660404772) (lf 65426915254343) (lf 65426915254343)) (lf 3318163) (lf 963856087936237596)))) (node (node (node (node (lf 1597575) (lf 7895981169550786134046) (lf 1597575) (lf 1597575)) (node (lf 97318524510375) (lf 792718756635082774) (lf 97318524510375) (lf 97318524510375)) (node (lf 66526963769429) (lf 7231952435987167510576) (lf 66526963769429) (lf 66526963769429)) (lf 3162391)) (node (node (lf 42334217805837) (lf 1135001672419639340) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104730989123407855654) (lf 1130512370469748792) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7047258149) (lf 3514795)) (node (node (lf 14429708439) (lf 12885524544) (lf 14429708439) (lf 14429708439)) (node (lf 8389107765) (lf 666607517547266056) (lf 8389107765) (lf 8389107765)) (lf 1958119) (lf 954870335466537012)) (node (node (lf 127005338427527) (lf 1130531058946473992) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729259986953) (lf 882782498684698636) (lf 57729259986953) (lf 57729259986953)) (lf 8121147497) (lf 116554675683344))) (node (node (node (lf 11074084997) (lf 86867861667870) (lf 11074084997) (lf 11074084997)) (node (lf 3288719377) (lf 792723704772952100) (lf 3288719377) (lf 3288719377)) (node (lf 1827019) (lf 9076861034940148318264) (lf 1827019) (lf 1827019)) (lf 3375405)) (node (node (lf 10671480971) (lf 1135002771931103278) (lf 10671480971) (lf 10671480971)) (node (lf 66524279136309) (lf 1130531062973005892) (lf 66524279136309) (lf 66524279136309)) (lf 9003074085041038983332) (lf 3195253)) (node (node (lf 1515657) (lf 14362001480) (lf 1515657) (lf 1515657)) (node (lf 4362592303) (lf 8707610875103090622472) (lf 4362592303) (lf 4362592303)) (lf 16577896691) (lf 117660831187030)) (node (node (lf 3825606693) (lf 747682759690207244) (lf 3825606693) (lf 3825606693)) (node (lf 1958087) (lf 6493992585651732906004) (lf 1958087) (lf 1958087)) (lf 136905708437736) (lf 6641602571436743295004))) (node (node (node (lf 4764852231) (lf 783720899605282860) (lf 4764852231) (lf 4764852231)) (node (lf 12282388627) (lf 882796796832153638) (lf 12282388627) (lf 12282388627)) (lf 6241755165) (lf 3473723)) (node (node (lf 12013707411) (lf 954862082686779444) (lf 12013707411) (lf 12013707411)) (node (lf 16711622837) (lf 127553751547992) (lf 16711622837) (lf 16711622837)) (lf 16577781927) (lf 3277185)) (node (node (lf 1302559) (lf 14227865684) (lf 1302559) (lf 1302559)) (node (lf 12953575601) (lf 8560172030501967134728) (lf 12953575601) (lf 12953575601)) (lf 136905641320629) (lf 10603446288)) (node (node (lf 11745452171) (lf 1130485979371716622) (lf 11745452171) (lf 11745452171)) (node (lf 64327135043605) (lf 7231916400593078714404) (lf 64327135043605) (lf 64327135043605)) (lf 9335178535360133824700) (lf 810733701276532764))) (node (node (node (lf 40133315338245) (lf 105564659515436) (lf 40133315338245) (lf 40133315338245)) (node (lf 101716973625493) (lf 882802294390292528) (lf 101716973625493) (lf 101716973625493)) (lf 1892581) (lf 3260743)) (node (node (lf 14295670933) (lf 100062001201206) (lf 14295670933) (lf 14295670933)) (node (lf 1564843) (lf 1130537662727225452) (lf 1564843) (lf 1564843)) (lf 68726792233005) (lf 819749701120606252)) (node (node (lf 1466531) (lf 698140414741495816) (lf 1466531) (lf 1466531)) (node (lf 125358554259650) (lf 8559955859918876213260) (lf 125358554259650) (lf 125358554259650)) (lf 113038991888536552793096246) (lf 100060658843664)) (node (node (lf 97318390243469) (lf 1130504671472320532) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511432038939215151126) (lf 7231916401692590342182) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3547567) (lf 7896161312436369653788)))) (node (node (node (node (lf 7158066364012550996100) (lf 783713203023888414) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384938639) (lf 882790749182656534) (lf 131403384938639) (lf 131403384938639)) (node (lf 761931) (lf 9002839867066505691184) (lf 761931) (lf 761931)) (lf 3440925)) (node (node (lf 774704907278172292) (lf 810743596881182766) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 101717107859607) (lf 1130531062167699512) (lf 101717107859607) (lf 101717107859607)) (lf 7852564549) (lf 3178857)) (node (node (lf 118209782145171) (lf 116561118134336) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559221) (lf 7231862342004387381256) (lf 12953559221) (lf 12953559221)) (lf 16040960233) (lf 12215148598)) (node (node (lf 1035927981061849222) (lf 1130534357481406472) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745161) (lf 6493992582353198022670) (lf 57730333745161) (lf 57730333745161)) (lf 8121131097) (lf 14362001424))) (node (node (node (lf 13221601413) (lf 954849988864278558) (lf 13221601413) (lf 13221601413)) (node (lf 35737416605713) (lf 891802896575283236) (lf 35737416605713) (lf 35737416605713)) (node (lf 2056403) (lf 9076861041537218084932) (lf 2056403) (lf 2056403)) (lf 3506477)) (node (node (lf 11745353871) (lf 117659421818926) (lf 11745353871) (lf 11745353871)) (node (lf 4362543157) (lf 1130537660042870852) (lf 4362543157) (lf 4362543157)) (lf 7047274567) (lf 3277175)) (node (node (lf 1286299) (lf 963886874261880908) (lf 1286299) (lf 1286299)) (node (lf 4228243487) (lf 7305703361494888349704) (lf 4228243487) (lf 4228243487)) (lf 16309182643) (lf 786499)) (node (node (lf 7046897701) (lf 792710508485935116) (lf 7046897701) (lf 7046897701)) (node (lf 14966907023) (lf 9076861015148939018260) (lf 14966907023) (lf 14966907023)) (lf 136905574121656) (lf 7822194192156302082076))) (node (node (node (lf 10134560903) (lf 7822230229749414133804) (lf 10134560903) (lf 10134560903)) (node (lf 31339638579237) (lf 91269867700262) (lf 31339638579237) (lf 31339638579237)) (lf 16980353181) (lf 3408193)) (node (node (lf 46732801187861) (lf 12080218164) (lf 46732801187861) (lf 46732801187861)) (node (lf 499755) (lf 138004682096728) (lf 499755) (lf 499755)) (lf 8121032777) (lf 4832124944)) (node (node (lf 10671546511) (lf 9298276023513268551766) (lf 10671546511) (lf 10671546511)) (node (lf 869299194305118384) (lf 1062924286098604040) (lf 869299194305118384) (lf 869299194305118384)) (lf 139104933028021) (lf 94563100622864)) (node (node (lf 26941055082509) (lf 1130511268139532302) (lf 26941055082509) (lf 26941055082509)) (node (lf 134705007206597) (lf 8707655926492527198244) (lf 134705007206597) (lf 134705007206597)) (lf 8120967233) (lf 864776896805077020))) (node (node (node (lf 1006739467) (lf 11543314476) (lf 1006739467) (lf 1006739467)) (node (lf 9002857885867424759972) (lf 96767425839152) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1876131) (lf 3457357)) (node (node (lf 7822230220957683957892) (lf 117659958689846) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466523) (lf 1130537662861443182) (lf 1466523) (lf 1466523)) (lf 16980484331) (lf 107213927055404)) (node (node (lf 99517413499013) (lf 1130494775062216712) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 738667310608580620) (lf 1630279) (lf 1630279)) (lf 136905775440055) (lf 12214255632)) (node (node (lf 6936768500368374268044) (lf 85222083985428) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1108007568553951430) (lf 9076590809066900946982) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3244301) (lf 116558702215196))))))
set_option maxRecDepth 524288 in
private def p21410 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe4253837a893312642e585509963094c06c4ca580c201f2642c4cd0b5e3372629c06300f91b163628be3179606bc5ea458b897e162a361c0610d85313616882ac9483018c64546d7947e290422346d5850e00122f1c5e30ccd1b2e2df85370b791b163628bdd03562f3a362c1b3038a2f22361c21d0d7f13540ce46b58c260012359c4d907151a5e26b8ca482170164085468f8632314a346c5c718991a061b28cb0855f0d8c157441f8b86107a0a5c13b0295056609e815882bb04f40ae45cd8b8217320bec16d02f9053609d814c829f04ec0a74149827605221b7c36106dd0dd61b0837482b704f40ad466587323212312c6650c49184633286108cb71a5c34045fd8cb617f233cc68f0cf119fe35a867e8c6b1ad431a460d8d6a1832324c6c30c9110a636584288bd71b2c2f5467d8d9619f2326c6d50c99195e35986d68cab1acc35f45e38d8a178a214c68d08510ba632b82e88bd7195417440058bd600122f1c5e30009015e02b8cc68d3b0e5434e4c9f8b8a327a64cc05b1931029e0a080a68bd30d942f445ef80d617ba06cc14301b115062e2854083b705d40ed419d82e606720cdc1730335055609f8154831b05c40c6418b82e2062a0c3c171030d06260b88188833305cc0cc437986ca0de2278c5c709e1174e2e185d28ba3170c2e845cf8b86173a1c5c3670715096e0bb825a830b05c40c241638282058a2ebc5c30bad0dee1b2837a86ef0d941bb42a580d60a9265dc06b197533360338ccc990301bc6404c8986ca3222087c10f003d0826030817304360672101c20305de0822657c399195d32160178cae98bb12b43444659868e3172311c62305d21a5c32c46bd80c23312084c15707061af408442a582e60a946424cf78bce19ca67ac43d081133ce10580b499e305cc15084d70335067e0b9819f033a0a6c10b4cc582e63312677c6930d071b2c3414caf86c212546574ced82ae05aa675c61d06a50e161b1838499d30f5c1b9c36106e5339e25f838299c705cc6714ce58172007a1c2c3f1070931e60b982a118f1338e14f8c78998b135c66243bf877e111a363ccab02d51a9e36386a68a9f127c1eb854e8c031b143004cd183c6126c1d48cd08ca71b5432982e899c3035466fc3d3005e038266ec5370b09335666a8cc699b70cac13e4cd982e631e21f5c58105590f9e1f3842d07d5335e2c0840499ab02d4302867499a7123c0ec8515044d185e36286168d130d9401f837a8cd3082c288441d8cd20f4c36386890839334627484fc999f03540864ccd8436323a665c467088d33262628510998f13141c1469d80a232e223ac6c70d3a11d235dc173033d19be35d866e9927324c03d4cc58542067a661c36100520dca660c60f0c5132fe0ec83089927324c3344cbd8052101a65dc4d10bdd32e61b184c707de0e1265bc21d191d162e2c58666996b1a1c34f440786c2127c1e88372880b101421a840699670f1c2014cb18a6e12c42474caf87a60dca085c363070a042c35ec2870ced0abe26383f507090ab615682f5055d186625285b509cd181635e8604850f1acc30c4283850e0bb41414c7980de31e2656c11708d2100a655c0f108ba0f92469c86711a60c6c42d486786220c2c1868866995305c401e8184994f1b3c31ec6b50c7919c61a382a68b171b1433883828103020406045898b12120c2c541a182e6135c0d043af86860eba328c6c30ca132962c38585054a1002651c081014132860a2813f0141327e1e485408d6f1b1c35b4c9d82ea074c00f4c9b802a123a64cc4c907070d8c1c14c9786c6016c1c246b98d661ae264ac17309aa123a649c6c70bf5324633886c50bf11b060e882208be717cc360437186c20dc21c0c36307011a1e36286708a73171429c8446810f074404380c0883f15a42e940a7822e11a40b140a5814a002405343af83a2090c11343ad875a107c1d743f787ee1a1c31545d58b86174c2ea85370956123a30ac171006e12cc13c818a8bd3010c1bc45e7800a17a42f345ef82e60a7c0cf43df8bde18521eec3dd07be111a647c17309a20672646c2590611322e1b384cf07151a2e12882a88bdb17b4345841a86fb0d941be49e986ca05c4022801e8d5f1b1435746bb8bde1aea1dac3b1076a0fec22349e793d2279c2234c89896a01141bd46338d1e19ba2f8c5f10c65086600f8089828a022210bc219042e0c22643c6b30d15189e1dc8c8681eb03d43134c87876e089a642c4d7033d320e05f822681eb1b5434840eb81f603ac00f40e781ce03d400f4c8182e613640d04c7f8cd617fe35e85fe8c271acc30946a98d7a1aa263ec5c30ba931ee363866898f313640cf4c778c1e1a4a31cc6cb0c711a1e2f9868698eb31ac41781690f6531ae0b38c6a98e70c846304c71883631be33486c70d1131b632486c30c3d31ae0b287e298d319a436386a08d9b192436186cc98cf074411144d389a6161a632c2fd0455318e0ba8177061131860e882048dc70bbc111461d8cbe183e365861c8beb17d430746478d96191a370c6e30dc2007a62fc40f078a0f6a62ec2510d37074419383088cc704ec22c814a8bef17dc33145e58bca1a6c23a46458d6a1912320c6d50c81316e1e383e48d931b2c3644c598cba315e36a862698ab17d43114c53827602440a68c51819a313e30e86cb0c1131362788303088d) (ReplayFast.packedGroup 6 0x353e231882e9a9b11742ae8d498662174a645c45f19152fbe18682311a9108a65938bef036a2f42112c22905ee08926a5c4670222100a6a4c1cf03d5351e07883e29a8b15142a389329a87307c5da8bd49a83176449e4d3f89ae066a69ec54904dd34e61e780d89a6f0c9463e4d3580ce0662699c3a50111348625781889a3712bc0c346cd8d9a09b267dc2e704d933ce12782b704d933a625984af0bad335627b84550b99322e1988c7c98e3141c280848e98d319443154c4b89620dea624c4d50335311e0d38bfa8d0b18943424c45840a07fc257818a988703bc1404c3f878e100261bc191052d30be2848c7c982b14e42b74bf385ee08025e3c343044d098e127865283db098c0f64bbf81be053a368c65b0da12ed62598186973301040c24b698952061a57dc187030a11dc003819c95f30254059823302ba181e06685f98c1a18b214dc3d3005e31c41b940d781ae096a10fc3d719f50876033821e804b00941cd8d2480eb00f40c4405580aa2da410e8c1500ea06d4623407580ea0a6c2928c2e8433010410c453b800e062a277c53b04b509ee02084b304f6062a14ec4b50bf1087610e8c2f053701d414d8523188d0a6e02a81c716d1087603a84d500aa2da457d8af9043a06740cd8011000e149462381c9038230dc5f9829d053634fc18481f109de076a300c48908f215ba2fdc279031517e6022837c877f31a41b84287894e1a2213ac3bd077d086625481fb84ee062a0cfc3910705043607b82808213094415540d38b6a0b6a03acc4900aa2da403a80d3188e04340848b99007a2fcc0dc8d36821b34dc02a8b6903722fcc0228c3f07363112084c0d3188e0084003805516d2042461781ad038606e40648c15186e2fcc2688cbb00821aec5e38bbf0512013406a807b0bf2185c08683ed1916346c62141099a42034e0108007001201545b481b5097607240e381c1182a30dc6178bf3008a010401e8c3f177e2e641ce80d3188601440848bc7053e0664105821b176a01fc0618cd4821301545b4805101aa34cc5da821b03320304144810881a7125402a8b69073a07045f981c7185e072461b81b5182a2bec57c8d3d09b22ed40cf804b018607d413a807b030e17ec2598c7b19d2312a03acc4900aa2da457d8af903f62e64300807517e6034c62381b50392071c1cb8c15186e30bc6a08c4281a701d45f9805516d212a40c5818901a630dc0e18d3681a701545b4852f185e34ac0d68c1509a2139c165819a80eb01545b4807500f22e6457d8af90382069c0dc81bd188e30546178c3702e613446668cbb176a2f1c03f8cf318860d9c0378cd9033e0674645828905de082c1f68467016a181c143810d0806034c21e821899e701545b483951889180602a8b6900462bec57c8d39188634d45da804b018601ec2fc860119e6311c0da81c9038e070460a8c37185e2fcc6a0c06f09b2067c69fc1f504ea0612679c05516d2030c03f804b1a7e2fcc0d38c1500de33cc6474d3f80aa2da457d8af90a5e30bc0d68c1500de347a69acd3d1a6a311a69ec06900aa2da40da81c7182a30bc10d8d3b89b2067269cc05516d22bec57c8d33176a34d462381b50392071c0e08c15186e30bc5f98067043606640ce829b053a11dc0c5818904ea07c41844d359a6a34de2978c2e9a6b01545b48afb15f206b40dc8c1517e6019c68f4d338046030c6994c9199220e0a699c04b1a6507ee02a8b6903f62fcc0dc8c2f038234820fdc05516d234dc61b81fb182a06d40d68d349a6f01545b481c3039234d66178c4703ee349a0fdc05516d22bec57c81fb185e071c62384a909a2062c16b84e683f707ec0fb8189195211dc23c8271033e085c008819b03b60a741844d3380ae3246648807a83f709d40fd4d318966062a697c251068e0aaa696c42b080534ae1938c609a53044406c4d2789520622665c3c7199534961e9837283f707ec0c24d2380ba01f268fc4d10952343635d819d031619640c4416d896a062a02ac13700aa30bc61b81b717e600dc03e80610356305202ac055182a01840b68d0b187e31141cc8d2082db311402a8c1500c2342c61f8131177e347c5cc802b1a1a2ed43618c4902da310c02b867318f632bc690c52f188d347e02a8c1500c2344a68ec4b50311346e1f88c4482db015460a806102da2e64689c03300f905b602a8c1519b20a240308131177e34345da807f00561acc03e83ed007200dc08d8c3f17e62f1c1b0816d00a61b5606a86d502191e760fb818880ab04ac5e380551886018c03e803717e604dc0d28c3680ab04c45df8c451a2634345da805509920e141f88677050e333c145879c9a330e141f885ed8bda19da68bc0d500fe00ac67bc36319ee0e1268ac0370309344e622852f188e0e4c1cc8c43187e018c6854d11805e0d8406a86b519c1343e23383fe9a1b017403e803717e604dc61b81bf034a311c6668c149a1700e403e479d826e30da35fc79d0f42102c3cc421f843e1afa1c2c059070913b629a84070aee195433641f38b2e1382041c1f309da020a684c34106bd0ba631e82e89a0f07642474d0588d6058a041c08303b5340e3328d0198d2138263fc49b00fe00b40f1809918fe0dc2085c4c906c601540b780d5005e179c055810a99ff0f4c20d4cfd8922138220ec41d0cc933ee24f837299f311ac1a48162998f)) (q (ReplayFast.packedGroup 6 0x14320efc52901330c0c17882050de6026454389bd03be29dc01c8981008627c453f8045146e079409f843b088207040de81a7043a2a0c5398a4d198a32ec2688a8d0806285c35d83f30f82222406f82c910c1087601c8981008a28dc021843308820f940e081bd034e2a0c5398a4d09a218620efc099137a2a1c379813f086611041b583a903be079451b804113e229fc1f183d30fda02443c741df813226f454383a90de60bc4181820503be01044f8836b086611042538a7e83bf0dac04c89bd150e0ea437982f1060608140ef80470266260451b81bd14e5077e51b803513e2077c132813714e5077e17882ff0a21026637982f10606081404c89d306ea2ae410e8999006e077c2448acd027e12743ae87bb012621e224ec38d15b5122604c86f3043a266401b8a47087611040d181b70376299c5508ae519c61af42018a40843b02641788303040a1bcc006800f043a071c572421d8372087452343f587362b6a10ec4a9088a0c0c17c81ad0386299c55084d1033a0fd424784f1043a334a1bac0450072279c52340998de60bc4181820506ea122404c8441086600e401a83e3006e130c0f1849d075222042ff89ff0d4a0edc4fd45ff827e1ef417882ff01be144642e813704f9127601c8d6714d5026637983750912130c04c83a914d6148c319409989120dd437982f10606081426183b7131a26440f180210d4a29ac4c4804312e6127431785ff0a2201fc06280988d4b0e3443c463383762652288c3bb12e1127624e817903c605f40db8d6d037609a44c284d5132a18644d044c392da00dc6b589b0894f0f8c1e988808913129c1ba84c3038e273c26589cf0de6003400782f10606081417c81ad0372070c4db89b10a220674254848919a5130e0d6821d136d129e1ba86f3098618cc25381c70776278a253c1c7094e2ad4022868d83722912253c0c90722129a319c3b7038e2b22261c52306e9129e1d48c7e87eb0bfc2208cc509850dd6379800d001e0bc41818205088a10ec17c843305fe1104346885504460dd40dc81c7038614441fa8a4915d2129c552451185fe11044d889cf1382129e25484d1198a14421fac433088a1bcc21d84410d1a0c0c17c885504460dd40dc81c70386129c1138021001a003c178820501920fd431983a914ad18ce0f1875e87eb0fd455a849b19a20ea41c885338d5618cc1b843f5898a0d8c0f184e909a20fd451d8a910952126c66883a9091e1a9437d85330bc90fd626882ff088232ec66283f50952144624784c39ac615021fac43b06fe11042048a3d1422292c1d483f51105129e006800f05fe11040228a45094e28ea1bac30305f22154111843308761114220868d0de6003400782ff06ea130c1b58a6b037606dc4ca8985094f13442538cc5091e18642a044c386ea25b43798855191e13a4105898919a21a943578cc919710dd6379803703be00e41788303040a0be442a8223191e04fc21d844106ea29ac4e281bb036e2ad454886bd19762b0450f8ab108060fcc3e0888301261d821bac30305f22154379803703be10cc222803509d2088c105802105e2081421d844106ea26c466886a50d5e144426286270dad0dd6178843305fe11040dd81b706ea0ea44e789ad1382134430c89d507ca0a141eb826910bd0dd624d84e9027e1ef427e86a50d561ab435786330be214441ba817d0972130c06f86bb13ea0a845074c8f933a323c0db8137154932e618182f90c4e2632647c99d006e2922535ca6b008a00e44bd4a6b931200dc51e4a5787722ab242aca6b10aa295c4bd8d6d038e06742688a4494af21545358d6d037206ec0ce84d1132921565358855136206ec0d189cf191e26da42ac6f305e20c0c1028a6b03be00e442a8cb91479215601c81bb034621541d48ab5191e295a535c145028627a4379803705e20c0c1028a6b12da06b44db819d09a2071c4e74a6b83c629ac65cc3a910ab215411b875e94d726240d68a57033a13440e38ab48dff0e7c55846f385e20c0c1028d6f1aca0bc4181820502860be40a286ff03be1bcc11181730e12007a4f3c1b913311bce0ef86f314d611140a1843b028a279c0b9801f06ce0f0a535c145028203020efc1df1972274a0efc1df03c6291a4f3c9e70422083453549e7888a10ec219844113b2083c4f346ff85e20c0c1028a870dfe26f26b2c2f1060608146b28a87137a35c437fca3703ca050c0a286ff075229dc1b2801f08fe0dea6b8c2f1060608146b74d6585e20c0c1028d651ade148c6b44d6f828605140c4817108fa007a37fc143028a1bf437f801e9adb35b40d181b912f935b651a81ad12f535a66b481bb035e28d26b4ca450346298a6b2c143028a05cc00f847d1aca35a40c48a469ad306ec2918ae49acb35940f086ff1ad235ae29181bb139d35a61b283a91acf06ec2918ab49acb11f41b28d6503c61bfc1d48189147935960c489b08de7050c0a286f30de2007a65cc1e11361107e22d832b083d17b61f785ed1971358e13c81869ac3025c0a6478b882a105c3c54d5f86d20d9c2004d5d88d2160409184029ab70cc422f8d4918fa154c6ab4d59823a048400f4d578a0a13fc2474d5588c224826a9c48308ee15ba308c4511aa110de06686110d310b7e11e807901a107be21e8437080507a60f782df03d133d62338cf50785354618c80910299) (q (ReplayFast.packedGroup 6 0x42c1fac131140d037604c836b009610ec219844101ba299c037806b159a28ac1fa8aa102662b6c2008a0707c60fc41e9892e87eb07242978ae481bb063c2978784813302641fa89988133012c031849d1599012e4138ae512da2ae4025839915b5012e43089d3104e2b9404c896d157218cc37089e500fe1254016836106060bc409f86eb1332030c355874d0dbe081c020817f140e1dbc06f80dd06e6012c2f146eb8c6625b455c843310c2274c18182f1027e110401a803715b60f8c503820707a61f94496809710f51b860a281410182086c53381b50352266401b8a468c67218404c882715ca05140a086330182086c53381b512e118ce4b68ab910c2274c4138ae50606050c178814513ca1b841c7839d159a26641b383b7003e18cc10386ea8dc321844e98143028a1b84061897180fa2662375c9e502e6299c181813f05f22bc411582130db61bac04886f092db25b44138ae5028a050c4f48a4706ca007c0b981a914cd25b60a2814313d2291c4138ae5007207044cc4861904e2b9409f814510f225b404f81f7148e0704430496d806600f44cc81c1148d228e01f8ca090f30c0c178813f028a0284052803d0401217e02886670d0e067a413c85f104e21866898998904f217c4138a67035a069c5438a47007a07dc6b7482786060be4268819d104e14bc313482789a21aec42f8827150e06e40e18a47154200f4254818b0596139a42fc52f013121564cc839515b5209e222843b199a32dc1e147e7835a26623ddc029043209e45038af51926087a319c143028a18ca1f2c27707c91e1653381b515c91d863d1872d8f06177c3d2470b95060e5c53d46b580de34ea290c65f06a503860a0816a8193032452681c714c503260d681b515050316012800706060bc4062897100ce0384290820501922602290c52901c30094062897100ce25f42908980818b260401280c5131a01bc4be80e10a4306bc4ca40e193020094062898d00de01b417c80a9060608844be820d0f0a05bc4bb896d00fe012400382f10a42128c06481ff031609742198441043209e44c8897307ca26841ea80d500561c2c35a80e08a43260401280c5131a01bc181800705e20814064cd271ad903164c88025018a25f4035897707e210ec220837f080225b44c0804f06060bc40648211133a148439640c9804a03144be806b12ee10ec220837f080202a418182f90192089c29083f112da2604027830305e21cb6102899903c61d82064c02500d625dc1f8843b08820dfc200804f0ed103161bf80a9130200940c78071035604b44c2404f809e1cb406480c5018e25b2064c72d009e0094064896d1352019c0d689b681931cb402780c912e2013c064802500ce1cb44be804f004a001c18182f11ada06bc4ca8d270a5208123c2c97d03562612396c04f004a018402e81370e5a03144ee81ab13b11cb64e081ab136d013e012830308760be422089bd009e276c061898100be01840318a17044229ec53f840107e204dc37fca4d142e0be417f814114e60a9c14588270166228a027c049027e10ec220805d00d2019c032898114f6293450b802302de132453f8401072a0fc40d887e714e602340998cf701aa27c2012c099009e00940efc4ad00720dea012c1df004a1cb40278785006e1bfc01281c5037604dc51d47858dfe013c0128143028a007c0e2875f86ce10ec2198441026204ac09b83e313ea100450d8a91152a2a641e9875d87e21cc2396c17102e635a237fc04f00fa013c0ef8025006e29140db813715391bee168811b0b020aaa379c143028a0d9401c801e8d571e143a680970eb91a9628d82228c6705c401b801e8bff0c0c17c8145028203041e082228a23147c57e8c85160113162a985408987154c2e9404f804a013c0ef8995098a0c0c26182f90772089c0d68d3b14c5131602781df132a00944e784c3028605142888ae9159213144ca80c900462ad41c885fe8c5f070c54e45ff80a23242288c9e90d19130e2908098894f003c2474125824a0e441cd8ac4824b2ab41ca8ab0809f02642908025038e013c14f8024809f013c012830302860be40a289e9024a26241c7898d0772089c0d78d3b12f9101e04b8758824b05140a189e9073a1bfa027c025038e26440128143028a013c092898913d20a7e0dd897a824b071c012404f804a169c0e381c5092a25b44c2802d037606bc4bd897d009e1994203897304f62682027ccc5134a12f4680402583be2a0c0128a73009e07244c0404f83be2a0c0128a73009e05c4092404f83be2a0c53f802514e60264027829f0b56050c0a2801f06ca0d9c53b8a7b092a04c409589f1142e0fc414d429f806e04960df8a36809f0e642618510804b04940ef8a83013229fc0128511025a285c0a18145009e007c1b38a7b07e21cb2027c04f150504960ef8a83004a04b40a1843b028a357c00f804f82e205cc51b81a91499009653f81df150610ec22084a7149a33145468125142e100c01283930d6629ea012c3f30b36009409b8980804b013c0a18145038228dc4f4804114ee27c40128c6f19fd04960a1843b0882050414f812519c60ffa288c39914ee12b41bd44c3807229da253c1a9036a28dc01b8980892f070451b404f892a125c53b8045146d0136028804f009a29ec5268ce3142d12262ae85d286eb0b441af421d8902) (ReplayFast.packedGroup 6 0x72e03c84df03951eee19f815c8f3b02f4672469b8286094c34d4787975634d45fa466f81660cfc337478597de1de631e86208ee330dc17382148edf05fc651404b8a6a164c0254769822a077a3afc3370672207a05bc0b7003d1d760e683088e9b064415c8bf48e2f0bf417783030dc11c2e12a85408097012c10f46ff84fe0a0402081888de70e8c2784163824e058a148c21505220562375cc5702b91b8e11186d5044d1b866318d0706111b7e19c833510511b5e11c823f10ad1ace19b86b28dab019c35d46b3866a2292355c7f900ee25022fec8c101662122142c5fd050909c619382708d1b1a7c34380568cf731641a9467580c20662138c20104e20c222f3c4f70bcd19be232815c8c67075427846318bb6259a317c03d0f39189e083846502b5185e07b83e68c0b01dc4a5460388b235422ffc48f0bf20aa60ca82a88bfb0bf410345fb82f207a22fcc57b0afe123a2f3c09503d5178e2898517091d153e0e882008a2b145428c848e8a230cfc57c40c586860312036c39f00d910761cc841c89d712c41bb44a3897633f20cfc051033d12861e78d4a893b0f1c6a344978652310a239c02f1a490bfe18c82fe81330cac04c407f863a01fa222c0631a2510ee1cd8cbc843f00bc10f43f786363352157c4a90315016602c82ae83bf11ac0ef43f5808a34721efc45f1a910e0e03786b286c733ec0f342ff88ae358214fc45719d63582143cc8918ba07fa07dc0fb02a907f6186823f06a507e62298d5080ef115c03b41df869602fc0b1410b939a272422340dd824633e206ac3f702b503260ae80c78bf2033a062c2470dc60d7a05ac11506920a9a04cc55f0ba101fe22c814c80f703c40aa407781260532036c495197a168468040699626068c5884053973e2e8c0d38b148047050c0a28022809b01a42ff4027802e326a011c171007a007a010c02700a614a401080c9009a00e4012806f0a5200840268039004a03240338022809b013424b8a82809b071c34640238042111421d8023078500862948021018a26044ca8039053d008e275852905fe110406484d500da17bc02681c703722b244f18a27148a0d8c02880c7095e00e401289cf002e001c011807f192a062c13b82791406150406a8cf1041602d430186050bce19d4239819f19122ad2026c52900da1c2c53d8a83009a070425f8a37070600e433d804f137a17f4011807a80db01b40e481c714e501b63178a82807300f401c405f8c4e1ad2029c52d004d0126024897b12fa06944c2404b8cde153a024c049037a06c451a404994a6069c51d4039895e07f40c44021825604c401081370072012c222843b05f20bfc2208ca500fa0a9c02e8063080201240298a5f14b60fc403689d909460c0c17882f905fe088452681b7146a062c0c4828103fa150c02787790ed20a3c108851080a7012421d8441080204dc17f82f9054e0c0c0d5828b00ee088402f805313b60fc437f877880ef111421d806d8a4a0f0a024ca130356069450b80491421017e53f81ab14bd014e52d81ab14f5012e50d8a990876110403e806308022a541f881df153227d4219844107c62a441e9838d125d00e600380330a560092010c137009600dc0108039153a29140d28a62807300e40df81b3146900e651d81a914a5008601980370072008402f806d143627d454c8007006600943618aa5097600e45488021195e0e6433386870c2e0e1454a8d3b19b21acc10d828907da27740298cce80db001c01b8073037e28444f68a6b092a290c2d5839905360fb41f886b3147d017e17882ff04fa289c5018a9d148a273c06a8265156a1284501813f086611041f18ad719be0f4c1ef87710faa18c4048817c809704dc0a182f108660bfc22081450096280c54e805f009209f452281a504ca298c0b980610de6007c55a83e315ae0f4c38b405f826e2a7402f8a830356298a025c1370096017c0368a4d036629ca036c1c5035e294a02fc06119420092025c13702860514024804b037e06a4529817300c21bcc3af801e809711140a1843b086611040a28a1113da28ec0d98a3502e60184379801f07c628f41b38d5f14860f4c3ae86d6809300dc0fc8d20805712cc2fd40278096042c01389e500d2017414340278216012c0138a2b00be01b4143402781322ae40258007009200ac4cc8027148e12d41bd402b809203740858099157201dc451899913a600ac1fa40dd8096018c24e8acd0202299c21d82f905fe110409b8adb08022a8415383f105161de2024c04b01ba26640318acd06c61274533816f01322ae402488a313a601fc09b813115b62a8450383f105161b5224ec10b009601bc030828790aa2b32085c0991572012c02480dd13320174030806300be27945338acd1456228c56d813102de13244e98d17140d037608580dd15c9042e04c8ab90096001c2198441038207245238aa1096a062c2fd83e506f9037604c8ab90096001c143852f06060bc454382050372349c523409980960124003809901ba2a1c085806700c227944cc80c7038e06e40e18ae5148e2a8425487bb0315042e06e8a8714ce1f9c53380dd150e0264025830308760be4220805d00c6017c4f28221159a28ac56d8401041a0fc445740dd8132012c21d844101ba266402e806100c6017c4f28a67159a28ac56d840109920fc41c287870ce6)))) (q (q (ReplayFast.packedGroup 6 0x144308970933b0cfc426497192e203344048091113126665968b19037e2cd24b8c9690c12183c42a48b190922312445c43f08620f8a1dfc3a9077d218611b823d10ad20de1e784008fcf15d406ac3c508ca0352377c6ef02d51cfe040800719451cee66c83c28bc317845ee8c4716851c2e05480cc8bc317840da81c117910016002881e8ddf049c4c2427385fa09cc10040c381862cea331c241046e22a232bc34306bd17f65f9835e8bc32c6c0d48b2a800b0b4c19380050686090c1af400582ce0012047c3270ace142c2e8400584920014193835f06822412002c289011e00140cd8c4909a20d562848530811f00140b483270a120d7c17a82f7040208140bf8ca3118a0a240c8808e868b026c0444105863a01da002c0050dae22c41a189268207070c0e381ad1801001636b8005124d02c618e8662811b138c2de400591620d544588341000a063c4cc819b1a6a066433a84d10022001c1a0834502d20284462808d046e25c2046c7e7016608dc41b8831012601e4585400591620d0448288b1068a2664046800506820bd404788c4815b0f342bc85570e1502ae63886f3091d023e11b8ba30bfa02cc05680b10dde023c4c880790155023e430832704ba04ac0988bc104fa0a045dc8bf902fe1594688837d17ed02360c888c4800b22c41a28999068225a436b80a9118a213439f873b032208dc3c382bd0bc2195c0b48809000a264403c8938800b01cc095888b178202340478105020600124ccc357116322c440f499584a20a9a458c2d31161264611b81911655263636985cc931302840ff48b18dae22c44934985816e3412458c8b1064e0d7a4c0c97b130e07144cb497d885610bc1e1497b930629d40e48a8492ef15d4610497388860f0a4b8cb150f0e07245d7496d94ea29440d889828bfb02cc2fe882903220af45fa492f80f2243230cc4cd0c3122c6124881e9147017403e80090181222e03f8c4f0195209e326861a903f1b5c49347c38152146c11346df80c21aea36bc34f00711b3e12281d1052f0d2c14b45db9a7e32040cc806b0809085e12888610cb2171410b42bb819606c410a42978a36320a148c52b0b7d085e1288659068e171c2ff411388ce0e0a07bc56501ee0a0a01cc0390f86157c14883df113208fc186832b0abe0b5c404809102262414128828104fe17ec0bc86210c7a07a427985d082270b5c2af88991012044c32f823f066a0ae42ed4113812208fc186832b0c1e18e410b85fb02250a4601c80750f8503862af83de80eb142404c40398522094407082c901de0ca413e807512d2117c0aa803919150a460708075052203bc194896908be0f7c645815502ca15642b384f30a12022c36f873d0e8224144b388990a2a355c15d830d047e07f432e865f0cc2193431c860d03d6033417380a90a5a08940c784d709b20a5c14a8575020210144ae46b383b21bca148c6b301c201d40b286cf0dae24144b388c51132213415d82908d9f25a4212c50919150a4618681cf03fa19740aecc5701660a44212815c8bf7036c07b814b0292114c048888a8a4333ac03b421788b61482089c5d7050613cc2fd40e180ea207c089825105921b3c070896912ce202444c832b012208fc052816b028202d410b82c5170d207e2e189688d9f090436789671012231444c894b061e0cdc162829e8d9f044c12883270f86170c28485d10ab2159c36747c380ea25a2070c0e10cb11b3e0b58141022a02d41a483090556135c0ea80270339044e482833512ce202408982bb061e183c32f860584820d4a2edc35303fa0c3c3e14521861e1aac03b81f91109125e1878076822720241878604815f04b40ef407580ea0b5c31840ab916202cc4184075815e03bc19480ab0a42094424b827d0a8612cc49c8899022601d40aa41138226252c33f86cf07ed148605580af02ca1b7c49c8899047e2414077832906220ae403c83530cbe198433e860d0226055404580d0822711744a5895709ee0254063c36d075902be0638159015609041888855120a183c19a82b90a4102ae063881f0bb602bc12080aa815f03bc09f832704a20d1c32c849704fa1cf43a089670b8a171c25985fe815703bc122831104ba059436f873b12722134482807905722cec0898bbb025602a405780ab1786306428d82251a2201846858c16903f09042ed881f064e094439e874112ce2184451816a903f0c4440489050572181419a8cea8c6f045c0ef41598ed205aa063c311104e094406386d70bb6231444c8967066e073c31b88c518ae19040ac884d069202d408a818f042a02a468240c7904e0944193881f01de125c13e84b302e209042ed8741118a24e44b3833700f2228c42680b3018e056240fc8c5064e209c1288311066e176c39e87411012259c43088a3109a056440f862882b302cc337815912ba04042c088af855a1ad466b48a382820d2408a82ab0bf221ee2e381d50611218619381810ac609fa31bc6370bce252a148c13d18ae1904148865290ab22643018808904f1acc18888c5120a24e411c88271012059442680b302252126059884c904f231411c89050d660c4415c83530cbe207e307860482270ae403c83530cc21834067410f8226043a3f3c7af01661f3205dc56309ca16fa05bc0bb016d1f9615c83528ee31934320819105721dc23eac3c71955) (q (ReplayFast.packedGroup 6 0x29de5338a6b96aa29ac5ae4a75846621da539c239047e21624e6c911082a247a00cc3491399002e00c800b01451dbe19382010ede0812531c6d9045e1b6a4bdc1b514a11d9e3b3897a90eb0c7443a4a4d949a298a0aec50902b92606228868e8ecf26040e181c7153d040e081876694cf299c61e8391188129ae1c78b5894cf0e5c1ce8c3892271134225891294c730645a081bd17b5094e1e7825294bf1134225878e8bd3315417f428399120ddc2f484b105052476227844b1239296e187830d0f8921163f1891701261e0a420c7650eda08c43c1404588a2113422587ec80870114021483d9082104c20b883c90832104205884484e70c9c1394a57863208ec14f4a5394a6104c20b895494a7258420589588207040c52981af038a2cb2529c103166a06ac5a74a4d949a2ccc0d18b22949b06e40d68bcc8a1b024c3d4448b88fe122c286425384a634a210ec47704391fce2278451089a1fca060c009000e03023fec44f08a2112c3fe4a4b8c1e0bfa256c4ad06ed1f1e187830d06221f1a524c063133300dc03e499581ea056a3d6c09501221eb248dc0371a45214e4298995123606a40e08998932b214c0e481b31331246e58e81b51795214e429891b034a06f44cc491b9802069c5a7485397c62f3c0d88b24850b03cc07280b680870c9c01f804305091d9e3b38bf517f6072459547678ece2d0c0d98b3a8ecf06d40d88c1a87f30fe413a475b80ca019c4ca47598eb21d6c429823d0ecd0836108820d181d1d6612087588427084c61540cf80f2033a487ca49123610544874a498832105c4854a47867630da21ec43d0785291603c89908eb308d411d87588eb708dc117875a8da7004c00380fe8aab155436942e988b60ba2521c3391099290621989b7004128fe1c3840884df151c1374a3d8a86174a2b6c4b30ad9127622e849c88f734c40c584af0ba1096e0c5801308f6096a51dc0190026030251bc2bf0586248a51acba5174206a45d844a7805612cc2534a2b84b60c22513c50b0ab6174250fc17b17a9286e5c18b0b036a2e3250bc2cd06bd14f629e825a85330cf414c4a13862a114c5df4a11827604f43d74a0f88b60f824d2c5650219098609d89a504c2053a07dc45d065a027407d40c981660322503cbb51a361742501c32506eb0d041ba49ff849e09ba4fdc325091127d6185830d10c527c62bc857d18e127b622e8cca93d30cf448249e78a3614c24f2c1cf062617aa2e6c3170b99130e19784c293c70acc33d49dd865e0c22137c31504de052a131c33b04c51d7618a814b18da1d7229fc53f079e096a4edc2d906bd276628486190ba12756127826c93a713cc2a185cc87770eec29849cf8c1e052a4e6c1151a0927262c085bc8913116c244426f81be09ba4e2c0330141270619a8904937b15742dc49b789e634da4d8c4cf091d0ba62ae85ce84c3099413082e903cd269618989a48a6f14dc6a98586935b0acc48249a9866a07f24d2c61b0c42194c31e825f85ce097c0f3422183260882151c2a3044124be0e88c61115f0804430c03d055d21562aa8c9e9093160408d88ae906314ac2de481f8236119c659475d81be34f239dc5610b7d052e18a845301be052a313c33d0c4d05b6022816c88cb187c324826a8533041c232829918d2056a32bc2470cad1c9e39388cb057e23ca393c2b505722342137cc6d04dd1b4e2b0848e8c4b116418e886100fd186610282010aa300f4698454d80360034050403b807a00ec13e44718aa211c42a640c3970e030c5d54569861a07aa002c005103d0576195856908b6175a002c15d06860014195824705a60d7a2ffc61d03f9169e39d822a817f268c2e5899a80730cd41a94005903e057412385ff017e001401c82d7026e21cc11e8923125e2d042cf85a70b322d145a18619168d17fe16980bf903e02fc194865702b9075e0eb8d328bf705d40b98222852b0e8c665416398d20a5205fc7270072001443987df012205740b5834b0eba17fc05f85fb02c60bbc14b45fb82ba0bf414b4163828217ec140843902c502fe05f815c8bff1c9c002803910e624943ef86030c4a1b4c2a183f71229155e12885630aae17fa3bcc5c7197d1d763938005007208f4439472782ba1c9618f865689ab089c11084d50d7518c6318896882bb0574169881e8cfb12bc13f40fd8aca117407e415d82ba207a318c631124d109e33e86830756109c1ec415d82d2057207ec0fd18b51aae13f84af0dfd190604a84f703d105760ae88088bf71d742fd415d82ba0cac320841f0ba213cc46289a50632024411981cf0d561b5e3bc81ea82bb202436b815c8bf70c6413f828102f2036c2fd46ef839e079a2fdc9a10291057609d8641000a057449288a910e6170418d8603012208cc0e7861b0c4218f40f38179050603cc07285fb04fe0bac39287270ddd17ee12682510ca60cec479415d863e23140b38641000a26744d283190466073c2fd825102b917ee0488319000a09fc1408179134217ea0aec96902ba2152320c641103d179e18d83f7194e179a320c167109226944628569101226740e7823306320244355861b0c421904306863d03ce26a416f8830935302cc10a81a70195057630d884d02ba2412355c31903f21aaa4d2c005113126863bc81e6931b049c13e4971837e2fea430c625131921260b388c51092) (ReplayFast.packedGroup 6 0xf84030805d03e604a41c286770caa08241e883d5158627e429a857705120a3c36f8a9308ee07ea104c3f108720dfc21f83ff0b6e2542094c43906fe00bc21f843107c2124c0f983ff0b420184094812f14660fbc2db85c312be25442a483d107aa239413b89f8825310e41bf802f087e10c41f0849303e60ffc2d0806100ba16ec09481c5055e14b4361821b071e19e435184a3041104a621c837f087e0ffc555812915250abe1578a8e8437018401785bb08720dfc21f83ff0b4210c41f0852d0d860e3c02b820996062af4094c3ef07c9015e249803700ba0bcc18084a300ae13a435086a7043604a4140818b030a11dc0ee81f7041213f44d583a913bd086e17d83010556275c10d867483e712fc017805d0d7a135c15281f3070a28740e28a190d860824517805713ad07ce01785a1097e0174085c6790d46138202cca9315760714597402f80ba01640f9802f0ad62a6c57185a3039206cc0e2899314c22a0426b852d0d86082456e8adf0d1a2782017c06115b200bc24a8ab2805f07cc26386a118f601745598a9b15c212cc13d8a01005e0dc408581c51501042e2218439086210fc296810a898f12fc02e8ae109660a742c784e086e7171426b82a10b0d0dbe55b8a05043e199c343836f09ae3264532436f8b8a16142c383ed0542132453241f380b2018456c8ae3097e131c5708ab315b201740f9836f14020dcc4c944c78b6215b21b9c277173206d40e38a6115020914678436f9566017430a8ae103e604d450041f3892a087c63d86a10b3a1382000c4950a6a164c27086a118f61adc595837306de152c000899a80b3131c030805d15b22acc24a8597144a016433c86a303e5165e559806115b2246c43089930052125402e81b5038e25b45308a8106e217bc296852718f611dc56e8adf0d42165c251496d888610e4218843f036a071c5308a810bde14b423b810b95ba18bc085491b80c22b6454d81b314c2072457e899290c32acc24a84c700ba1854570859309c21a8434f8c7b0d0e2cb402c8a010252289242fc99b0a5a260a0fdc04103f5165e2c78593053a2b822c8caa30392266a2b5c06115b112d62cb859115d90abe21f843107c210e41bf857307fe29e454082af15150f961e88950871f10fc21883e108720dfc1ff8af715762b74157805486a3217c21d429d8b8a170c13d888b0ad5042e1d4810a80c30a74297852900e60d4426884cd09c60e3c544896d151e01842b68a8a871f133426881ad038629a45388a5500c215b45374351895201742e385c502e21cbc247429d8a520d4414e899a86a30dfc22184390a46246c1e142af87a216541f78950853b262c24d805d0a5e148c4c1899f02fa25bc430898b00ba10c42e1843f053a086413c83e912ea268c05f83d712b50a764c182f305f6261c1af835112210176546805d19122c62030c5c30b22172c271896a80bb2a3401b805d055e05b40308b1315950186546805d02da00dc1578061071e2c7a030cb13156d01764cc805d0872005c54685c7088617140b883e500c22b2c2548b33091d01864cc8a8d00c229740d9829c87cb266403084b507260a740d98a60853b2a34218843f16262c5414e861507c912d64cc805d151a12d4293843912e512d64cc805d087201845468443096a2cc4599c4cb07852cc6542813714ca06ac54f44b59332005c2e385c502e212d424784a9156e2c7e1c68ad8951b2a345248b1e951b2cc427a8a8d19122ada598ca8d073e32245594b2f8a5a29e258fca8d1912262a546ca8d07320e745248992951b13d458f89b19492265a27ac171095226c223ac5c70b8a0d9c546438187de0e02000c4f5000211d2596c38f043d15b62e285c30ad92cae24a839d19852c9e569859315a915b613c856c9363171c2e2836713612c961d4837096430edc4cf4b1f87362b6258ccb1913262b1c1c88ab296332c644c58395155d2c661c6839b131d2c5654d8393152d2c4e589838f07262aca589cac707322aba588c12b145112d62e385c502e20d9425a848e960312fc2608a5c892712542498abe95fb01844cc4af985aa195a2bbc3ef098e15da57ac27719510a8e17e82a28aa309e42a8453387e2106a264c4c9192d05f61d4802d0a663342018c03102f92bc660f83d1182d2ba65a4838d16952b96598838d165d2b6e58f838d16412b5e1c88be8959b2b345938b51034a2cda566cacd037a06c45e84acd97ca069c6014ac980c20672562c58119b117f619085fc95832d7c2e58b62957331dc2364ab5864a1742058c0b11982056a086c25105920432558c4510ea514ee0cd819908ee14ea513c185030e001c23b86ba86ab09241aa4875861e21d2359c32f144d075e05c81d68a3b14743594aad8606008427982f104090d8e189836289db1654276429f86320a7a3f6c7ef08161fb2109c58107fd083e19b8335114d08361068ba71766083c5d6420d841a084c5fc4aa586320532550c11b19ad21d618c88748e6305fc13e40f785ae03da129c411082a1cc2072c0e504a52a762318461108d2a6623187568f7702cc3dd4a95913a04143e44a91869a0c2221ec467080110d621a843c951b13642474a87854a0ffa541cb49071e2d2a53fc39d182d29ee619839118691a3634684a2833f128c65a819e8303158c0c0404380860de20c0c181096d02ae24781d50155))) (q (ReplayFast.packedGroup 6 0x2adc0168a9f0362299456c84f502e211d42598aed153e017421d83d10b4a19b4643841b07da0e0a016c02909ea00041db8aeb09d22adc24d806115da2b6421d83d10cd619b435486b90b96167c27c84fb08e20ea40ee825d19522742000c003000200b455783b7157900b6000802d0006012c0288ad1152e071402b404b809601465248b20809701840148491000601744c78ad300aa31ec3508ac70b42138425e8b010d7a2b52016c02900060174016804b00c2014202bc52714f9014656984310b8610fc56383e10215012e0018056805b00040168061076e2bfc0288a6d0982012a028ccd905422c0c25e804b80da2b7a016c001076e0724553400189ba000402580510ece0004028805b009612ec014802d00be31ec05f81c915262a6c554866504f627da05fc0290002016c02884bb009600b402f8c7b03922a4c21d8a9a80bf12ec27486b1036a072409a8a54805b00a4248805d130e00b435084e10b56264a016c98b00521244279805d18f61adc016896f03ee18bc65484b3132609744d185ab07a202fc238405180b6012c25d802909d2124402e805f0d421a7c63d86af00a2018409a812f1316268c016821f12de04a44ba41358cd21ad2097c06118f600a4248805d036a2964537802d043e26e44f7812983ee2bd2030c5c50b8604a2028c98300a225ea02fc02909220174270858f0ada017c2ce89a3160a06d41b98a6e80bf163c2b684dd0969016e02584bb00521244001805d155e29f44c7805700b631ec35081b509c229742c783730ada2c9a02dc05d005a271c0fb855119522b4c13b821f13f9015e0e48a96809700a4248800300ba29245578a7d158e012c54b85ab09461a8463d86b7005a19944e389fd03ee09ec6548ad304ba0f4424c404b8052000c02e861500aa2b4c63d85a10d42128a01bc0370a1e110c21c8d23078500060258a490002071c4c54001809600a424884f300ba05f402b81c712de15444d18361097601744c983d10002269c0d78c7912fd015e11684dd0ecd01560018aaf00ba1854569821f026a27f2025c003155e10e4218843f038a06bc0e38a9714ba263c35e8615025e2b545698a2308122b1c1f083f307a22552014c00300ba00a45578acf095e14b453e8529159601544c78037031609740e281af152e297435e861504ee2b54569804b13f901562948acb0a5a071c53e402982e213d40148ae7095e14b423a8a8514ca06b44d84029876e015c2968abb15e612ec2968a49133600a402e85c70b8a05c42c881b514d2136466c85ef094e0a241508a2d15ee015456e83f309d9016626c85ef087210fc201838280af0c1417d805f00ae29440da8a4910bd015e0d781c7149225fa028c30505f6017a017c5cb0e6900b60168b24800700bc030805d0b8a170c0018057156e265c028805900b612cc13d888b140a15c41e98279027217b454f8aef03620a94532405b80b2018402b8ab70006265c017805d0862170c21f83e115da0f4421d89330cce19b43438c870d3a14cc5778a29054a29940d68a850a5a172c573405980c2015c55b802f00ba10c42e1843f0b1e01641f08aed1a8a16941e8859511ae2a7c577827706dd015e001802f06fe171421c843f00ae163c2d0859b00b2268c58281b50d2e29ba02cc4b30539015e25f8003005e017402b898b036a071c52c8a790a4e14b455e8abb09461a7c343869d070a2b0c1528a2080af015c25f8061005e000c2e285c300b2016c094c4b304f609e4445857080b701840178003097e015c02c849500ba016c257852d03f604a44d189751a02087a094c1c700da2a2a02dc02f087e10c41f0800300ba016c09489a3038e2a2a094c1291336071c544405b805e12fc001805b15ee0d444cd405b8006016a094c5c302170f442e5893280b700bc21f843107c201742e1852700b6268c1e880bf1265016e25f805d00b6067c57f405b897e01b202cc767130e14b42c8805900da2aa202cc05d096609ec317888b13ee01644e14057897e0184017800300ba0ac40e481b3038a16ac3b3898b12fe217c02b84b304f618bc445897512de01661e983a91259015e4c582b1086210fc1f089a307a234644988979054a16ea001c02f00c2017401b8057096609ec14e86150312163c02d8059092a000c4fb81b3038a27bc4f9852d0d8607dc5048a0b135e128c01683be80b30174030802f00ae09ec259829d0c2a016c25f858f152601640d981c514b229e43618abd09461a7c343838514420a941c08ac280070174030802f006e015c13d84b3053a34c412e805b0cca199c343866d0c26337c0018ce680b7163c55b8a0507a604ac51483f11a3211bc14d4057805e018402e8431087e0f8402b8ab715da016c5888a9f0b4a127c1f8829b0262281202dc3d1093e0dfc02e84390b8610fc09a8a0508e619b43098c87025e100451483f119fe33842a2895280af00bc02e84bf0926016c55f810b070a28c4097805b005e017425f8493157e042c1c28a31155206cc0e285ab14de2a2c152852d0d862bdc02b8afe82170174339867918f61a8c2398a0d026a2aa40d981c50b5629bc545852d0d862bdc2518afe80b7124c25f802f00ba168402d810b0709016e094805b025628540d98a1c80b700bc02e81f3025e285402d813513d6162c33241f3825e2882094c02f0b42124c25f843f0862) (q (ReplayFast.packedGroup 6 0x1c1205ac241047a1be202ec02502e605dc02e816b026602d202ec17307c20d1c077813301e2049c156805d051a16bc1ef428d804a1d640b981710bc1017623f848d00b908c611883ea85170e44059860684ff0b44424427d840e14b40ff42318122024c37e4223878a05ba10fc3350bfe180a0f2c23106a5078e083839c836317743a341ab88be03fa012c1ab004a0d0c1ed8a62835700940d581e305d605dc0b882d504fe09f409381b102e607842d781a283c706c40d5802506860d041758487091a05dc0b885870e0e1c3411781e305a626320f1c17305a607860f081e3051a2f0a0f1c29305162fd20f0cc2105162f120d8c02506821c7a0d5c02506860d0438c87070e3e1c340b98171045e06440bd8bc8804b06ac01281b10e79009601285c30e8d06c62ec874283570b6401282f306bd00960068175002a05dc00d81ab064a0f840128308835710ec111840d06b21c1c191800d003606c404f81aa836305cc0b881e503c606c20d5c17302e211bc0f0821f03562de2237c17302e22e0c58581a716f510360ba8177081a0c2220dc17302e22932111c02118c6106c11141af979a06bc5f64223844610ee006801500f9088e18f83590dba05c40b981a302ea2b3428f82230db21b6c0bd822f03632c6c10f81b1179110e610f8b3b034e2fd220dc02118c60f6c245841a886f2dec5c181a5170d106e0b9817117be2ff41ac81a5183910360068015003604fc012c09f00490fce190800d02ea05c400d824913110fc6307865f057e0d4a1f7c24f0eb90fae37480950dd90fa615a82bf0e390f9608d83ea8217091408543e1827e170c1988c6287b708f40b98175048208dc37c86f106861a921e8c2b313fd0efe04a80930f9106de66c81b6873f015c5a940a18022001c050439d881e1f9a1cdc055191203da1cbc25105920a021c8c4630f750e3e04886d70c210e1620583c508da33bc1ed428f83a2026c05c8d3282df114c06f816e85170a3c1458bfe851b2f141468bc087070cbc26186b318fa140c14443818196313c0a640ab88c62654236400f801e02aa142c00f05090dfe0078554821f003c0874373801e27c21b8c00f0aad0dbe00785e286d3003c4c24367801e1e7205bc00f016d0d9600786e086c3003c38b4217801e085a1a8c00f18e10c060078514858f003c2fc42af801e3562073c00f01cd0a860078d5a853b003c6ab40eb801e03aa14dc00f19390a6600785d48513003c247401f801e007a110c2cb0d15051626886de8077003c1a381d104a2196434d8145155a00ec00f875b044109ee1c38cf484f30bf4177827c84ef05ec0f44023801e008c0124269922e177c4a642538a52174210dc69101521baa0ddc2c91a5d04261a08108836f0d0c1218c6682130b1c08441a38d8a086c0db81bb0346300210dc21b034a25c2109c3050425087e5e58bd5035a2c7210dcbf50352306a05fc31f017d086611e817b16f5003e007872e8427000410040178486005a0e2c31f0389076e0ed8a2a84132ae40a541f78cfe1a520f9c52f10a5071e21b846c81eb03d423641c585aa0d7a064c33f0191070e229854718bd067e19785090ba1062e1978c2e83130cdc1a9417d82f608ec5ea416f82961a141ed406d80da29ec5a741358cbe07f2097c45b0253142469b41258c4218f40bd81e6821714242a740ff8662055205fc2c71a1101b65418397073a30c2030c24f056e15d414c405d8ade0f7a02dc251058e0d0415340558aca185a028c24318e500de03e8852803b06ec0d18c0c802f0d0c360400f801e005c03e836706ca0074018852f00a200dc0dc8054806f0d941b3801d006211f4242852f00a200dc0928b19002e003c686805b072206b4605405b86ca06b46044055806e00741b3836515ae2faa028c037003a0d9c1b28c250722309a01bc01d07360e541b283670062049458c8017001e14bc61181ad0372301c68f8be68063299c1ca839f073630ea00ec48508fa007401884e700a100c600e848508fa139c02e401d80aa172423e801d001e0d9402d803716aa0174294852f0a46322c04c8b5f16822d840c580ff093613a45918b1703c213ec35685f1006206dc1348b4d0b6a2d8a01bc05506ce0d9423e800f00a214a429780370132062c2da8adb15d201841c681b7167901860db8b3e80a30d9c1b2805100af0e341c98b56806f015402d8057090a11f41b38017001e0d941b485290132173c0c5842b15b60ffc01b85b30d762ba40d28ae480b7157402d40558e82121423e805509ce017420c874480ab1d2403080550e72104402e85290a5e2b045a085b50dce08f411b870900be1c3a02ac06100da01742948ac10b5e0152036c48506ce005c1b282d915422ba435d872115ca0ad40c8871b005a1c3a030c5dd0e55017e190865680bb0d9c1b28a6a80b70d941b48a0e80af094c39b840d0e6501561b383691a1d01465a9804b87322d6a01bc36706d2084a017c2451a5500b618f8af8805312f41cc84950b36340a001c57d07fd00066448003000200a401689b1159500b627a898f0a4600dc5684029800200a4001805d0b8e171421885c3087e05c40168aaf15960d8424d84a90096086403089fd07d22b4c10f83d70cce0144017848e80a312e426584cd09a22b4456a8a5d09d214d40b785e48097000c54b852f038629f2016c00109ea) (ReplayFast.packedGroup 6 0xeb61d1837b0f3e200c4a28847117e0e9611b81748747059c0ef437b82d2077a1b7c32f09110a86197850903d30a840cf41df92ba11940b5879f08ca0dbc1d280a51242177c1b489451006224c4b08497047e0a2431080a90c1a18f433f80d100e60dec0eb81df024e043c3b481e9074623fc279829f05660264473437b86f622fc14f801b09e6026447382b3003223fa1b7c9210bbe11941b4879f06de05aa1cec39d04490dbe0cf85430316116c367836f128a200c4b089550126125c03a862111ce18341e880cd07e623fa0f4c3ad03d20dac0bc804688cb0da43cf89210bbe059464584f308be062c4a28893153a258404a8d4d12aa24dc0fbc44d082a0db423681f7075910ee20b8888886f027400a43f3815200621b4c36912c50dbe4908239117d0da63cf836906de08f4449436f92ba0dbc1f983690f3e08dc45f441b862a05321b4c36912c50ece63b849686df0dbc4ae436992ba17741d9892112ba0fcc0b48369048e0d0c3cf83eb05de200c44980910f860dfa1f9c32106d20fae16c86568787090c1698724876b1eec0faccc10c2107c60f881f506110ece490816702d21e7c4a28847100622fc04980b306fd0e961d2809501261f021d2c88301221fba1d1c33511fd0e0e2e28c8c86c30c841b0437f98a201fa1bdc337117d0d161d2834486eb093c5234373904e291a1b8c24903890dbe2ee892086d317644b042a382e60a8a1b3c45f02510d9617f80df049e05ec15a846485f3273c3494185830a2ed417c436184920dd21adc25909890d4605680990abe0b5c034857d0b710c162be8579003d0ade17786f284df093c15b826e8607142c2eb43018d920fda17dc127035504761c4843c811b027c2be808c81d30f3c08e80e919610b1e11f804c855f151c0b741af8c6206bc152c5dd0bbe25aa0d7c631054a24aa00ec01d035d0a962ec892885470744176825704020e5401e80148543074414ec2450c310a6619d8191046e0852144c4570d1d0a1617a8c64801b00341c1403b801a00ea007c00d001d08c60068284845700341bf410f801a043a114c00d06e5085e0068360840f00341b741b9801a0da20d8c00d06cd02de00680b6835b003410b4173801a0d420b8c00d060103ae00682c681cf003415740b9801a039a04fc00d054101a6006829c80bb003414c401f801a0a2200ac01f001b01740068014804b01a40d681b917390036006802502d20fca03ec22900fa30440d38b6480fb07040d48b36809b0c2c1034049857e295a00dc0970f0a0bfa006c00d048e006a006c00d0492006e02e8015809a1cf2006c24b02d20034125835b06ae0d740b9801502e2006c631807d0091006e125800d0036027c1ae86e502e608c44dc8371034a270a02ec05d0dc901661a5828c809b06c43944027809a14bc1e38467004e0ffc0268cb30172016431b80eb027e11741da40eb848e05aa013c04d048e009c31b83c70b621b1a01bc5b10fa9009e02680eb048a09d42de857907b616fc2b28bb50a5a1474013837f001a00da075c27508ce03ac15285ef0b7903ae1e38cb3158a100202cc51b08ce0bec22183050786169c115852f0b0201642de40b9809a091c31b80b908fe00341bd40b9809a02f405c82470c6e09d4151837f0b8e03ac0b542a3809a02f405c82470c6e0a8a17cc3f500820f9a151c3eb02d5013628d827508ce0be402683c7044a0a8c66c83e9187d0a8e1128581068e32cc11385ef05460bbc181830506c909d61e3846700070e1c001404d817a02e417c86370a36119c0268581076609d407583a3018a05aa1d1c2d902d5013605e80b905f218dc28d83c708ce32cc1ff881f07d2013413a80eb025a106c13a86e305fa0bbc1b2c1d910aa0d941bf84e50b7509d617d83050dc503ae1e38467027e11741f580eb199609d41f183a307fe000c34043b3878e336400186d485f318dc28d81730bf6089417c82fb06860eca1bdc37b093a05aa1d9c3c708ce0ecc223845d02d5106e1a1816a881b253c03b880c87d711740758c5a87d3336454343e584ae34e21f0c57b04b20aaa1edc4e50e750e561228c6086c30b2c1b042dd86760b720f1c33d03c5070e06f81c280af0e5402b42a385ea0a8a1cec0011a3d0bce16883e485270bdc149421385e6084a1bec00114710dc600089b484c30c641304361868e0dc216ec2350ee1010e2568042801f0dbc007425f85ba097a1acc09505bd085e165821686470b5c4d242ad85a22722149c30506c1015607b83f500a90a362e189dc840f0ce44f1862682170cbc085417785660a7a0bac0930515017602e832f02ea05c428482071916153205ac23905150176006801b0146170c02e8177016a0174146816b049602bc0b9817103e50a3602e80b502e605c40d5813310a614ac64541e188c6144207fc31500ed02d602e8131035608c409b813101fe04ac2e180b502ef0c941ab8a4118c502d60b9817702e2092c33880b5170a2df40d4852f172902d61f4871305721c4202ec025016a0174098813703c206ac11841e182e605c421b40ff82ee05c466d405d804a02d402e845f03c1017601280b500ba03fc0f0c23108dd017602e8133024e009405a847f02e600340b8846f0346106c11880ef01e20df40f080950e461c5415f8a1e83c300940b987030df21c0437a86f7057e105c57881e10b5e))))) (q (q (q (ReplayFast.packedGroup 6 0x5e017802b0486013c02f834303a20c8400b83c308ca04b404481b70879005e015802f00be090c1188321075e005c2328cd9078109f66a0893a8413066c62484d10a6100ae01781690642082423281670462176c13e873f01820aac01587f3068a1024200427d876e00bc0b38321041211942ed816904620d543f98345081209f420044098bb224f4464841901e9100649d8079081100ae1908509033e081410182f700560d7a13ec12b026e10d41af8a49088a0bdc13e43558252067c1aa897d094a1002210c093083510264638991120d10061c384e687cb17644a643b78a4600bc190820908ca0eda1e3c41701e90ede2338231078e0edc0958405093210021e3c5db041208c41db8103078304b42028499087909c6109832104e20d7a12cc1270256011c23e402383260964011830880a3090c0e8832100a1013e010804f054713cc43c425984b2065415143738b86116c66540d985fa036414d42ab82ce228a0eac2fd03aa0aac2c1801e823f10dc0a8811f07c9014602884b90401007600e8bdb17f206a46144231805e0c84104837309c61394118835f05ee0bd4073800f0af2123c294861886e700bc10482310b7a16fc36582290afa17f4259800e860b22bc102427b8246068a118c2d9005d086e39f80c11889048e2de81230b7d0826124802e819b110406641e9888202220dbc3c1036d03d623180f5072106061b68832824712cc18240818102019603280fd87121012044c43f0a7e0c2200ac015086e022206ec44f089a22da066c3cd0a7e21ec00f4043860a14f443d402f805e1d84017800308e500be07e8509191605ac06e80fd083e010c017818b011e067c2ac8207001e0e1c487897d015210ac2a185091916048c4888929108a23d408b82310ae613341dd822d019a182c15e84df0be616b2017c04301ba06bc0c58433033e1564047850902de177c103800f005e0e1c4638269101625f411c8497012602a4628416f884a06ba06ec0dd01fa062c22d819f0a8614246458043121e1f8c48f88d5122205bc210806a81bb03f4284832f03d2177c07e818b08b6067c2a185091916010c134880b12b212ec47788c707a2024c3108239016a241c306884f0e1603720afc317062a1f8207ec1af0087000c021406b88a21054104404381ce010c0358917089a03f46a784b5105e186c3078c570d260e4423688ad004e273207ec13f0302057c07e418188ce1604550811b05a20ab40f784a3070e16e42728539001d03f602188d51256247c2a4832d08ce245c226806b11ea093c07e828f048a146c15a8181013a11f4249892f0a61060612281d1062e0e540ff84f302f2058636685cc81fb010c4178d4f115a0e4462b8691139a11b2035c0e70086059403583c71aba1b3c656857306e501ae36788d50fc609fc495891f11ea093c15a875c8087010c212806b02d503a646f8825114213243ec406b80d6010e2ee804311e2039e16b84b080871774021885108c6253c226830b01d2203420680930c1e02d434988c908da009c073895a81d3177402188510bba253c22680fd01d2256c0afc0fb093d03f61858581045215f42bc8909001e0acc27280b7119209144f340e98672118c2ee80e9121203f446481d1048a146c1a380e7044e086c23640fd861603e615f80b681d30c2c19c82b3016e232414780e701560404250840509460e2425440e7882a24f205bc339098d010e2ee894f0d9e232411c8337099623c4021880d061e125c307865f06a60ac42584043815a03f4021857d0301010e07480fd01f202dc0738161008609ea07cc0fd015a0c9c234809d01f2055421684d303020e1c204815f12f9134e28b818180860602265c5dd0d9e232419b8239129e0c2c0b2880d081a024c310860f0c1a197c066835301520acc06e8908898f08e426344c9847205d2263c67b072113163f1892b108a01fa261c171005d0e7663b810482ff18dc0b5402f848a0744193802f04021dbc29880a102fe0e72258c0bb015a12c42be800e896316e42de856309c6003a1bbc7a508321e32118c08f033e062c2ac842d147e003a021c3770962010a091c0dd04620c9c1288349024634e40dc82c90e61130605480a6897f0f1c6ae44bd889e11443f044bb91de25640a5880a80b3074402c44b9807a328a25ac91711aa03fc3f1400388ce062c359819f085a154c001800e80d71b3c233818b0d66067c2168553001e081c2be84e3070e136c204806b024606621b9c91711aa1f8c47a88ad01fe093c15a837286070cbc2ad8302895f0acc1f744a9865a005421b84a8895b0cb421b829b095303b40aa42fb8232044421b82fa81cf039c0dc400d88be15f4006449f893e1272253c7a5082e1e6a251c42d1a59127e62587d48937090411b88ac89330f342694495870e15f420244938a0e08a420183cd02e615c427185b6892300d40d5448f879a150221ac435087906ee08d81ba88fb046423e4437813610da246c50907291216225848484af095c146427b815a06042be851704f506060b9800f09ca0602245c1d1048a07fa243c44b089a20d2242c44d128511fe15e8a4688fb044400a44758f4a17643d34345909e1764428412185360c22073c0b70242039c14d834488e71e0c238c5dd0f4d0eb61b481df064a14240cf83ad072a195c2a8810a88df0924232c341142d) (q (ReplayFast.packedGroup 6 0x105423642cb82d21f4214fc82111920a7c231809913f613cc165429f82d21f3c07087d084f309e42ee88ac84f3079414f807504f10a7e14f841f04f10a7e0f280ad053e208413c8463013213cc3e882cb90b222f445c88b3012e07da14fc1e501c209e619188aa83cb02b40ae88210782079420f88c7082e22f20f2c169063e107c45c814d08c61f4423686930c1e0bfc42c846f04f6229c0dcc33d0347041c055415d918e177c456414d88a2112c3e541178c1e0ea41d3814d05c210a2081c323115903de03a82ca815b02b40f28167115903ce63b8610815b02b40f2816711a90396209829e8177068c68a8102815b079405681670e5a31ac228892901ca000c13d8d55082606bc0ae819f04d2247c2a183c508da1a4c34180bb07b103964948c6b08a221dc30880910c42183c33f8693035e107c134891f082e084421183ab01770db448840ad82ce07946358451028e02b4001832700ea09ec6aa810d123e102c55c84c4815b31ac3c1845110ee039c18c81cf0c220244310860f0c7a1a4c0f3817901ee247c05681df1aaa132a056c2d701ca045c0568351092a21d413a80bb003e073c30880910466081c31084710c7a13cc0f386f302f20bdc13c80f30371135620584130ff50ece205841112150a9627b8470853f102c47041f98826105c3fb41e583f207942ef88c683f307940fc82558bbe23ba0fcc1e5069e1d8412a81e503f2000c13d8461069e059420f83ef04d2294c1d9821083f309540f2834f02ca177c52d841f04720cdc08e83ef03f209a40e78091053d07e64ac880b03f2226a12ac2a503cb09540f284d500ea1dd226ac1e504aa09ec03a84dd08a211841b788e311be102c55c849683cb07943b681e504aa1dd40b28753013213cc3b2801b0f29079612a81e5114205943e8834f06a2077c230841f013213cc42c88b9116622f404881f683cb095426a81e509bb05943ec41e584aa13540f244cb881611b20f2c30f047221a40e7861101221884307860d0c7a197c0f384cb03c913561a78165083e026427984d506a2077c23087ff0fea134c04a81f70fd513560b2809909e6107c11c834f06a2077c230847109a7221c447828903ee21fa238c1cf04351026406889d0c221e9a12ac255064717744644255899a11c420485dd02ca0c9c13d846100060d3c2208451061e04344ad840b15721032086c2d70aca0c8c08685b90b7e0954271858c8813102423844cd8bba23c2204c165069e09d42ee894f012a073c2048239066e1104206829f853e12c4310860d099706f4068440986221022264cd1b16d214c2263cafb0205058e12781910c4e041c0b141b585a204e20d4c1a916522fc40da8bd28353131c0d481c11671131e60981a716cd12ee40c817b104512e622d818a8503073c18c828088ff17ac327847e858b0d3c51b82c511d10106198845f19d201020d6c2d105d206b44de43f1861e0fc20e1ca130d0a070a06ac57302020352207c9ad11d90abe1e2840f055d0e861d083aa860b138c0b98304843b1b8c10e84b589c614c20f6c1cf03d912ce12087e485bb0b7432e8337046a1f9209ac277057e18e409a43f187e2052a138c1d10686092419081290a12067c21982710c31123e24786288963025c4d082fe8933115c04b8261053d095e0e8834704ad0e7e53b8031073d124e04980a906fd079643488a1061a0cdc0f24491845e1bba165c32b0abe026416582510d55123e30786c901611236173826a860f097c4f241ad8a0a13fc075403b835a0c1c01d4469867220ea13ac8770bba2272115c2750455111611e827688831f8c2ee880c823b047443b40238002008a204c30d1139101e41785dd10a100ee165803a8803213c2ef882e87df1f8c2ef880a87872ae417f43c1918e176446443b78f9207843a9431b80fe0bfc44e428185fe025c36b41ed863613dc2e082ff012e186c31086250ca618f40f640b1863a02c403f80db01160a044e98204875b24242ec8906871f226c2ec889c870b23bc2ec88f086e7202c2ec880c86b704ec3118d5086ab1fcc4fd80448557025428641c5864a157c04c8075038a0b5417a86aa8547207417f87b285370a6c04980950f690a6e203874a85130efc3a980970ec9005614d8014848708fc144405388c2090a012c02500a50a8609f89ec852b0cbc246428780ea0a8213dc0030759096e2bd835a8487112c1c2421b86320e3a01dc32700750846228846c836f05743e9418d866e1db2021c5810085057e19585670ba104762ef889a81cf29d44564041831a010401e81aa811300cc248402f88ce0dcc60a40178f8e057c4694003805e0c84001824306860d7c1e18465025a0d0c12181d10642005c04483430486074408e843d036e1352011c1d10045008612d84d4802f00841518aac8007039c001802f0642059c0b4824913b60bd419182f706c20b6400b823104361db43ba877f056a06445fa8ba504223014289852304f5039e0178003025e005c23a4003805e0924190800305a60d7c0b482f701ce14240cf8075011e1dbc2ac820706a9039e00b847501ce000e0178321049211941438129033e000c29b829505ee276214ac35f025a128a143c02f06420924232801702d21dd414382b50efd0a1e3d3877f0f361dd41f78752846309fc2ed41218a7a0482027c5c7052900ae64482870401) (ReplayFast.packedGroup 6 0x1a4c23681a308160f6440b41a387b220520c6c3d9102506061aa818d09da06020c6c3910c52183c274832a829705a405280dd064a0974503800b034606340b3814b0556133411b8b7a829708dc0a5418d80160374192825d140e068c116814b02ce06320a5c391029618ac3fa8651089a078407a87b90f8a16641ba418d845a0d740c641a3859a11940b3822d031a052c3fa81e10f91058e0a58163089a1fd20c6c0a5055613345be82c30f6220e4262881a82c7052c3fa81e101ea104c3e2414b82ea0c9a06ec16902960f04005816710421f4406e827b06c2229c31386290c1e03fc45c40dd82961f441e082d901ba002c12e80a510b205ec6a8809102c6187c1b4864904fe229c21482b50a8611c45be41638296216400580dd1aa2183c349801b1165052e0b3800b02960634124827b06c20b640b48163105608dc0c882b517ea066469a86750142030a0b1c3910c52183c0b187f30fba108447c418d82d2002c0d18233031a0da4052814b05b209fc11881c310560aac0c882b51709070e0f08326834720741c886290c1e2a54193418d8fe60c4c0e7818d0f660aac0928d50831b07d40f087f482970d141c886290c1e052c1c7861102d20dca0a5c321049209ec23281630759020e6a8814b111d006e230841108d9002e005816505f2002c0b387530eda1d843ca8783031a006c0ef827b04fe1d9442081770efd006e3a9801b0f36052c307869315621184265401b8ea61d841b782e90eca13cc3ca801b0f05002e17c85c304ba070c3b08757050204fc04f8d4d0662322c212848308ee1204271879b14be0ddc1a6877f0346077c046846f0016020c51541a384ae102c0d1437785a20abe07585bc854b0a943ca428182d6070e0b482f9038627ec54c8280838705a454c81c305031d4c3cd806b0f19070e17c876d0eae070c13d813d064a116c69b84f3050202943ca87530eca0a243bf831505fe073c30d826306ee272a0e1c169064a13f427d82af08ca09243a981c30f3513f6192812f08b626dc14084fb8f4a01843bf428188ca08b43ca875305021d92157c2af0e9d0be627e84fb0eda1d5c19f8a990ea62ac4281836904f6142c62b864d02b6040417c85070f3610543c642f98a0e11b417c879a8a0f11d413f877f08ce1db42838cb28a07140c208878c8a071db43ab850308e611d45588a9906c21434236450b95621d4c30d850a8a1b1d4c55886930c1e142e144841a8a0f15cc1ba42c98f360b243d3450382c61dfa27ec16708e513ee0b4847280f7117403d44f98816012a27acc5108350d6e0e7835a89db011407a840b0fda07843df44e9862a01dc0fa84e182962202157c793055e1e3a26fc3210492276a26ec24518cd135e18582bf0c090dd615a837483130c2c15f818880730c2c01c44d5811607da11dc23b009205ec172831886cb0c4c1b2432b8296106c4448097127d0b262a482238816088a0afc2c904a20cac0af85670cf9058e15a8162899b05ec40e44c5839e0c621e1c4110785058e19f8162896305ec3d444a7881624d21e1c4510785108e26688d4882f105c3e441b7889a1fcc0db8044839705ec0e542e188960b8218cc3190961039e53980e683e300040f842578672108a0a1c3250cad01561f680548283050c12b405982820162248c14d113d079612e81e480430bf401040e9815a03a2247c32f13b1075617b81d4891b114422687bc88e32da42df446f826606aa21dc09f011a04b424a4429862605ec21440a3891a079a042c0a3010a00ba0e5c23d0586072a214c2b513a9108e19f88ac882f05ec3ec417d857e05f21f1c0f108ba32ac1f185610d1109860e7826085130a243ca41c38512070c3d243d982f612421e3c23d0ea50a7e15e89768213016c084829f0dfd0ede070816a838b02642af85bf0a5607121dac3b50ff907d60fa866e872f292c3bb421781de0ca409f8251068e085c1cb43b582d224721cfc88f0816224a199c33308760e7a1d5c32b074f0b4c32b41f989aa07e440041bb8b0206ea1cfc8910667102c209888c8647104c35f42ab85561eb4409431b923e17744ad42a3889602aa079c3190dae2a9202bc9110bba24f2025c0f3042100c653b839f0062015c02542178ef2085a14fc4d719b9079613d805503ca053405681690f3e2a7442387bb0c52183c0c08611112506063e081e10fdd01560f2829f015a05340c08003054605a402a87650006118c3dd86290c1e0a2418d83b680ab060415180030646015423181e10ea6025c3d3879b09ee0a960fb878c854706040b4841f06a2000c22683b705461d9444d83c7111d0a8e231844d03c20bfc2538ab88303000c0c081690f6621443ab881d04660a920c0c351083e05a4001844d109e0a2415188430c42183c20b867f0d2611b4211818107550a7e14f81e5029a000c0b483278fea118c3ca83b5110d0c8e2318373071e0ed423a42cb92b617644ac429f815a20ea0f2c1df029a02b40f2829f06a2101c001847303c209d214fc35104f3245c2ee894e83cb07940a68269000604740f0872c83cb02b40f285df109d0796056882e829b22840f282d7015a09e418f829f00ea0d841248371000609ec0b482f505ee0ccc54e810d029a232441088a70fa2189c083848e853f0a7c02a88bc853f216414f88210596118c227876d0c06183c34988b305c3))) (q (ReplayFast.packedGroup 6 0x9c02b80610016006418d802b027e06bc12e8165080e118c17086910d2a315c3068047065a01ac13d80b98c4e0072035c1d10a360d1c26e822707060c140ca81730775011e0138473008e09d2030c00b004e006418d802b08e6091413a8165080e118c17086950c1a011e1ac827880571104035846108c60da431b8406804f009c005834302d20fac02382ed05de00ac1b486fb00c1020e048821880c3091c1a1851b043900ae01580270016091c1f582ef02d2011c00c87fd0a362f1c054806100cf118400d84a708d9018634986950c1e183404187c9078e033c3f5402b803205a41648752804f009c13d838f08ea002c123825d02d20dcc048851b0992029410c402780320b2c23a816906e6011c06e838e803b23d42ee89088033018400c800b004e09ec196807b013603ec12281d101e206bc22e825d00ae0f8c015841107920f2c1f38305095234c430c801d032e05ca013c00b00c206bc013806700c209d4239825d030a08f40bd8bdb016f104402b406780c206bc005802700c209d40bd825d030a018400581af08e6015c2088079164614b429781370a3a2f842de82bf056a0f6c07588f480c305a400cc0190616018413d834f0882114423985dd016e1032030c0190bba0d3c204860f0d26110422881af0016015c00d8026803300640238441097a11cc087827a808f002c190824504f6059c1f58465068a11d41b983ad00c2189c4b586290c1e04141f24019803206bc0058047004f009c1b440478032110423982750c22183c34984bd008d006600c83690016019c013837280cf002c1b487f3004e11d41c78d510c42183423a809105be09f200cc4610016091c05287f300320dcc3a987c9101a1fd41f582d9012a0bbc28d81d7018a2f1c03380b9019210443f540c988da2e4c5ba869304ce0c0200cc7f308c2002c123801700320fac177851b178e02a4064841110fe039e11e89808193012c236889d073a221a00cc38f0c22183c349801b04f9005e23087950eca0f0c3c6400b8192005c13d800b02ba040c212836f031a067a005c01704f6118400581250472039c0cf85090316150c645844908b600643ff840b08da1a642fb8188803308e4111894301fe024c0ba860f09ea210c32f80a90072006447e40e78016049400b827b019206b40e1831b0896102c07341c3865a059403d8407011602d20d6c00b024a0324220845104720c2c2ee8279081a024c0ba860f09ea101c32f80a9007200644844125802e09ec0648125033e14240c585431916116c0c0c7e30446247a073c0f501cd05de11b828a824b04940a380c9002e09ec005892b089e05dc18d840b01ea31d20bbc32d028e01ec63a808b09360a2a092c0c9002e09ec0058441097a043e48b80ff016f183c34980478036015a00bc0c90016011c00b8859020602dc539810f0fa2353464588bd117213cc04a812503be09fc1078134824b11840fb88b2821f005c05b800b14e6032442c84511aa2183c32f8039114e040c02381ad04fe22f407cc0dd03bd00e6159803881bb118427c40b7819222b400bc047002e032406e82751a9a002c07c830b090a059440e80b701ea0ac4046839e81f3032406e8275002e011c6a6800b01f221c420a886e81f3244c07a8165101d03760e7800b0466005c02380dd01f20f7c645809f0ab613cc27f84e3021e05946a6883b108602542b4863f0cb6031c419410f8626078405b82b306ee23e207cc0170192039c06e800b062603e2073c165080d03760058017028e032448b81e118e9014e02981de802f002c06480e7002e21dc3e4830b066e114444380ff012605d427a860f103a02a432f835300320acc4364017802e002c06480e7008e097418981cf01ba1f8c3fa844d012a07843d9810f0ffe04943ee82b31352197c31c841703cd049613f8019074602a4230840b038d043e18982e9035a13cc3ee81eb056618e432f89a881bb073c189800b0192039c06e401780160324073825d04ea005c22081cf01bb11446a880910249011e064815d01920474005804704d207840b28400808f002c064811d07de02440e78233062611446a886210c7a079c0bc861b18ae0e4433f860d043613cc13480a509ea0344054807308a206bc2008019008e03744948907066e05da06ec5df11ea09bc48f404788d6170c22d8c7d0b9e0bac17782f11a6634140878127008e0dac1d083dc819303740648181025e0d9c0cf827b031b150c0c641a38492137c17b848e831b1f4411188bc830305a406e80c9014a0c94005825d140e22e414d87d110b2086407f86210c1a08b4068817b06ba052e5be852f03922e02064c0dd064a002c12e80c9049204bc0948367033e123c224854305ee0d7c13d846100060b640b3814b030203fc0fc80f50f65060630d860f18ae1a4c1c8883d08d9052e3fa8223128503260b480a502960d5406e832504ba281c005816705b2068c06482ab030212c43d582b516f9060611b831508361884306863d031a03440c08079102106060e7817b063103260d1814b05b203744fd800b072202cc314860f0192060419381e10f7208dc0c882b50f0d060607f81c28193002c231814b05b203744fd832504ba281c11681810462032403981f28387184427041a3829603740b3835513f60d3c005827f153a06041558c75062a106c310860f0c7a) (q (ReplayFast.packedGroup 6 0x5c00e802b076e000a013c4111269000e00e802b083e00b400b800b04d21134013811d0006067c284818b011e294c2ac8c8b086603d4261814c804f005c00e802b04d2107c0168463012a009c64584f300aa177c4ac81f71275015600e8027191613cc015841f005a005c134809508c6247c0fb8910805700740168463002e002c01d802b050e006c0138c8b1a9a13cc46f88e3012a07dc46d405380161f62015c00b002e00ec00e802d029a00ac0ee842506de09ec029840b11c500ae005814d002e00ec00e802d005602d407480af10d100ee12a88d4803b005c00581af08460e6c18d801d082a015a00ec0170016108c0d78067005a00ec1b481bb003a0cf413c827b04ea025422682d708c6012c23680ab08821a5408080ef0c1a04e4039805e8077019c00b8279089a002c21181af08c6016c02a846d04ea1a441228c57007602e2033c01704f211340058423005a05340f2805b01e9017e11e80d080ab005c0058423035e00b423183ed00b6012c02a844106720ca410b810d003a0c6c08382a280b7005c05b405587da00b400b800b084606bc231804b08820ca410b810d003a0ed40dc402d802e11cc3b0808300ea03dc070841f0eca297c3bf87530f360cf41a881df081600b2015c017001623340f0885a804f33b400bc01700560b4c0e28017004e00ac20f800b00b602b4243816903ca11840a680550eae20f441d87b30276012c1088693103a024c0cf85090492150c05f882b0412210c11b8191078a109c08b8bfc80570314013c01700560b4c0e28026805b118c23680ab0d26041c1cb4027802e00ac20f805b02d20b4c005814d00aa07941928027005a1424124835f05ee08140458176805b01140b18233066603d2013c02b00b60b4c00b8169001605340f2841f064a009c016808f033e14241248559017e0d7c10382f704121dbc106402d8056005c02d81690ea61e54005814d067e01540f284630eca0bfc30d8c570c4e056c080877f05a60c940af8251021100ae00b802b034605a4041800b002e0c9401583eb029a00b442e83a50f6d00b61c886290c1e078430887d28057020c00b800b005a0774138818b04f600ac0a6844901e900b60b4801b0106005c192800b014a1f6430880910c36315c1c8814d048e050c09b8a07047a2dec58581a703822e0c5c68253094a1344273401b801621a200bc34f0016017c18f8017005a016c0f28055015a0d1408683b502d21ecc033883300361a4c307807f10a1019e049883a80b70c7c1d3402d80be005c1a7831f00160b4c32b8055005a04341da814d0722315c348806703c900b601680170016017c18f82d30cae05341c886290d92183c19f805503ca118c1c78249017e0d7c2c483ad02d20bd417b810706e611440588237053e25aa016c0170016017c18f82d30cae05341c8862d0c8a02cc19f805503ca08cc0e781f5042a063c0b48373021a1ffc205802d05321f72016c34100b60354110401780be0c7c1a7800b08ea00b416a81e500aa02b40a68461021a1d5c19f83b5002e1d941b8836104920bd417b877f02d21d4c08386270c52183c36480b10f4d005e02f8475005a07740b48753002e079202fc05f018b059c046c00b1049017e005838505b2020c046886904f6017c0b4814d0fb20e442288c570d22006c46d408d801602340b487d8811b020c00583850c22186c62b8391029a091c1f582ef0a362f1c05480e68107002c3ba40538722315c348846301ea08440db848c8057104c072812f10c9009e1f683228033112c3e887b30fea03d40f0840b04f61f22005c0270032002c0158287010602346a683df191605942a184f308762a74443888f10fe1354029408d801600640158287004e020c3b2848d011a1f2444384970c1e1a4c03580c508c2118c0ef863710390316236817f073d0236143887681070064015802701063534645816509e60234062843b03be033c54e823f01f6040c0fb80ff1065040e11f884301ff0ce409a40fb847e11a409a40cf9226353c1d9846d0d2618e422240c5811a02be1ef85431a9a022c04a80531285023664584f307be150c6a6879b1532014c04582a480a706ac23780db011a014a041c00b004e020c0628045015e03263fa87eb0192006c34a860d06b102be06280830016009c06780af0191033e0058027123e0374064c17f03bd031600580190056009c035c2e90aba1224177806b02d502be06e823b1285020e3a980270f0608ec3ca406b852e02bc148406185a203ac154402b804e0064015811d04f6067c284818b0a86322c22d83ef0302088c2ef8958808f1cb41f7804b08c2118c0ef8637080100ae013872d04d2025418981dd003209740bd823d00560f7c64580410a8613cc13b852d0a5218ec31f863917ba19242fa865f06b203440e4826d12220b8c26b402b804e1cb413483ef0c2208ec310860d06b22442013c00b003209c40b480270f9200ac0058019064a0fac1388027110e05a424680a504ba281c0b3809301fe183c34980471136106443f404796fe11b423184cc804f00ac005801904e205a4052832504ba281c12380268057002c00c827102d20294192825d0286281c16683eb0f2a1d4c3b2802b0f160bfc015861f0c92011c3cc877d08b628f421440478b3e10a43bf402b812e05ec5bf40278432020c04a87f48033) (ReplayFast.packedGroup 6 0x141bd813f1aa618040114007835e00340038131035602241ef8c8b0956000422f800506f604fc042400787be322c255800506f6009c09381ab18ba12746a984e7191606ac62e80270a5a0004020845f0b8600141bd813f0016001c00d806c804f322c27f83df09560cc422f800506f604fc09c80f11aa6008e02e81ef005d0086001887302f6234200ec0030975006e08d83fd07f60fa428d8447077a089200cc00313e900560018873047a1e02003c00d0eb2092c0038b3b14fe002a006c003058a248c16188d08017000c486887d02fa2362003c00318362f745de82c504ca2342000c169000a0dec0b7832d027e0004003800b045209141ca821302a6027404d847d08ce06c41fc88368017001c000800506f60cb4032800b024e044421b8155085a10ac1dc83fe801700141bd806509460132003c00506f605bc0038581000204fc196816514760d3402184e50182127c1bc88a300120ee40184009800624e2003c00102ca28ec002837b02de0cb409f808100ca021c003811b025a049c1a6815508620c2427785b8800f119c196813f0946100c0aa843f079a09fc013400182de0cb4002837b0012160411480070002074412280208003001c002837b02de00242c08165065a04fc1a681a1003a0004096812b022210dc021815509ca10bc00a818310a500060018007001200141bd816f0b0205941a6801d00460684006803b045215e42be857300360ac401b85b3026e16c4331800f00b200040c1884d001600640d485cb00f90006001875f0ae60cb409f80d906f212dc0008309049a2134001800b00320c441a9865d0c9a231452389048033000c00c88c280b3000c45488d1124a20b44798919032202cc2a48ba88037000c0038009000a0dec0b7858102ca0d3400e8023034200ec2bc857d027210f400784e50e4e29244588a348017000c05988c4800f05bc002837b001208a42bc832d000e0744122830513cd001e002837b071200141bd81190012001c09b8cf100e1001e001800902de04fc1968013000a0dec2c08165069a010c2728119000e00ec2c7800b02621c9c331849f06f2006c29384348037000c60d8bbb182e107460c400b9a7e01c2004c00506f605bc19680590012091400d812d022210dc005848b0a0214a40914009800600141bd816f00b2016c01d8165065a0d3402f812d0256049c088843702aa10bc00a80090e4e198c06185b9065a01ec088813f09de13ac0f8825880bf00141bd80590037119c00d405b82360bcc550811300350166002837b023203f2010c3950016080404e81510042044469c4021848a0bd4010401d865a04fc07680e3003a110c0904023865a10b41e784ad03d1007607680e30029006e20181ef09460f3c00e400d82ca00141bd816f08be0bec0068303080a006c0118389009b0a3c25084a88047117c181800d065a0d342338495019a100a00dc40505a20bcc03784d90942047c0ea8d330951006600188eb12060c2c16e40058006001402a8169000600ec025801902ca213448282410099006600180230096006401d81651486252c00d8899047e13dc02c4057862e115427b85e705ce058200cc00300ae012c4b481650006008c3d1845f1486213400c8905058e062c44c401980061e8c00c8899047e322c4a584f300b3025409a401988be0c0c00c405782ca000c01d805712ce249c44c82c1148607f43308635039624e202bc00300460cb40e8896907be142414e40238006008c02a8005800a00ea02ac00311d9014e0018004808f000c00287550f42078c3bd402382ca008c022c0031099008e00188c5004600ec0228317057e011a016c0030059012e0018926808b000c02580450046230c3af8c8b084a22d42798857012a08fc09a404b800601143b5404784720cdc33d866e808b008c01d8003109a0cdc3378c570cba135a01dc0030f4500b60bd886a805718e4183402781ae2a42011c00302d2249a00ec4a90012005200dc32d027e0a3c28d824503a20d1c1c184dd032a008c0b9820080330a3c22f81d1065a04fc1a3814107060a342548171032602f41424017822a3132005c32d086e3182001c0170056006c20f800b000600ec023801901320d4427981df08c2134c023802b00360064016801706a2077c005841f008a032423080dd004e012a00cc01b005a011c00c85df0056002c001803b0696107c00b801d12b20fbc08e80dd048613040ef404782ca000a00cc02b0036002c001803b002e21dc00c80170fc600ac00d841f005a005c1a881df1aaa0ecc02540198056006c00580030076005c00c811c8077067c2848059048a09ca00cc0170056006c20f80030016011c31b8a52800700ac00d841f005a000c00b803b0bbe213c421807501c20d4440e80f90f65002e015801b083e00b4001800b015a079423080530bbe213c421807501c2102c00c804b1039014e00580ad0077000c00b882e803701540b2802d00ae002c00b803b00560154056828700360d2c02988df048602a405381df01ba01ac471405780160154056802b002e00ec143816500a600b400d863700d6077c06e88ce80ab000c046402d8056005c3b0808300ea038404c841f09e61e6c1a881df08c20a24152402b8016005c0018407015a108c0d7847307360c6c0b286cf0c6e110407c8274803b005c134400382ae)))) (q (q (ReplayFast.packedGroup 6 0x24c03b8b830c36154439f8263004a02cc05b4029805208dc016c0e5009a030c2484029846e0162001c00f0016014c00880010032000c116811b03a2123a00cc019013a0c3c035401986160c5403d4003801e002c02980110002000c06c80af00da02ac19a83f109720332001c00f0016014c00880010006037404e806b092e18740894003801e002c00880530002000c1228029003201c2014c0d702320394307865f0311006603b860f0cbe044c0254003801e002c029800300220004284802904060a5400c816d0a7600b460e8c170752016a016c11705b500a60018509065e0284014810b040206640e989c50bc2067c069843880530cbc01e847a803314241018b8702da0b6c5c486b3033e07ec2da85b116e22e345c780291715004602980110092001c00180150032004c0528097005a086468a8b69144e286a024c01b00a600440b48097014a0c94503821900a900461168053008e00440298019000600b4015c02b008100b604080830f92040c2904013815600ac056401180a6011c2e18325048e043c5038a4102ce0d741ab802d0332066c0088013090612040ed402d812e0294116802d16f2064407180d9098a0222016c01d016600b40c88b8516da06f40608d231611011e0b48006805b00b406e4019803201ec18a809c80630194074809b00fa115c130400f801603fc018804906ce0924097805f019e003c053826f022e0172007c12f019e067c284812904920d9c0b3832500ea0b4c0478559008e0d7c3cf82f7001e081c3b7838712f901260458049075605a4169805f014a02440b380b5083e033c22980fd039e039c07f822f03220bfc079861b09e6315c04c862700ba1e7c15e85db1709012604580e7064a03fc05381690626017c0528091140e0ad40bd836516fa033c16c845b00ba174c2a180a319e500c63b080ed01fe0ae407680490062017a024c0e1000d00c60a38031014e01240cf836f0a860f44067404981160cd402480e6806301d4088841f05ae033c07380a501220a0c018836d172100561208014812f0efc0488082812b014c02b4067849e000c3ae4057800e05aa027c2c301e900ae02a8057000e013c11d817b047e00ac320809701dd00ae003802b009e08ec0bd83130c7618e409686490cbe019c04a813504d502560bd81dd014a02540924057800e00ac027823b02f608fc189805701de025c31d86390c92197c09c412d8c72197c31d86490056013c0bd8313025a04e6136813585c607f2096c6390cbe18fc62a80070056013c11d817b062607740528095025a01940c28b7d05a2044c08c412d82f607740c2859f16fd025e003802b009e08ec0bd823f06260774052809504ee079c27982e505ce135c32f864704d60d8c092806708b6025a092c3d707aa2dfc1fa8b96809f001c03d804f0bd218fa027c1dd000e00540108095005601ec22b804f01be0314189827703ce190427982e70162116c189809704da028e2f4864a812f150c2e7404f8626028c0a7402b8056014c0038159000500ae0ee8053000e029400180950936092c02789bf1376025c04e833702d60fcc015409783ba092c05282b1012a086468a8b69098d013e24882bf009d00ae04a81cf00560274035830d08ae0c640de83808057073c04a802b0c12190c15d40918122039c04b805e81230254048806c8247012c19b80368243170400540c384de030a08fc071092e010208cc11901c5047605580df0199046e24d80ed046a03f202dc0af00b61d3406c4119892e036208bc5090d66067c2a9800f040e12d2089c33509650446029808a821f091c01b40a38c42187c31e8649014504361b0804a8007000c393410980062842083c00313d1040e00189c08203000c4ce40ff80061dea07ec0030ed503ee001885681f3000c46140f580062592078c003129103be001880681db000c3c040e98006251a073c0030f21039600188a481c7000c3ed40dd8006232a06cc00311ed035e00188f281ab000c48040d180062412067c0030f2d033600189408193000c41f40c7800623ea062c0031231030e00188ba817f000c4ab40bd80061eba05cc003105102de0018822816b000c3aa40b180062492057c003122902b600188628157000c46e40a780061dca04ec00311a1026e00188e8811b000c475408b80061d8a044c00310d5021e0018896810b000c40c408380062212040c00310e501f6001889480f7000c3ef407180062022037c0030fd101b600187f080d7000c3eb406780061fe2032c0031009017e001875080bb000c3d0405b800622d202cc0030f99013e00188a8809b000c46040438006212a020c003129500fe0018966806f000c462403180061e22017c1710526089a00bc0eb002d009e00189691012241447684af12ad008e0e784988017000c4b44007800e00141bd813f001611743ea804f0455002e01d800300160004011887311a224644868925122a152404a84f707ee1b4406340238006002c0b2800506f6001c00088671486006c11f8023055a00341a9865f0d92000c47689691296255c2a483f6804708fc2728023001a0d4c330860d0006252c1ac893880471604168811b04fe0d1c2dc83e10ae1006e0018898801b000c207400b800a0dec21d8007835e001c002837b08de002c24e803f093d002e1ef8c8b0956001c198845f025a) (q (ReplayFast.packedGroup 5 0x13645ee8bc9036604dc5ea4031802e00ea016c17b0035005e0b3802d049201040b483bf014a08b40878101001e0d7401c8b7d1366052c5838b7f0b5200c4009803d16d602cc05e8085016e005c021403d848e228a01cc247049205a40528041077e003c1ae8afb16d234540148b09161a06cc587402d849201040b4822d021e014c00e833f016600b40d3801b039e05ec10a806b1496190a016c10f0492014c00e80b302d201041df822d01961824307807105fe006a004c399001100a603c800880430e4c004401f871a002200bc13b03d9004e2e4800100260b3c00f850509fe03ac4188a028027004c07b8006802705ac07b801f0a120b4427f85050692045400b83e100d2065468d824b0025007e168802d00421acc01c818b085e18cc00f84e3055d008601e8049009a156c0758021059e16f2010cc8b009200e4026855b003e00b4010804f049600a40ca83b90509013e00f804f069205aa027c0610495013601e82d10b7d01260168049085e13c40ec802104960ba423c802d009210bc27881d905ee0bf4645803b012e1124240803d014a008411680f7021e0b3c0c38167009e01343698127033a0a9a027c05500e2037c27a80b3019101365bb8b73037e2dba024c02d056e31f201ec52f004100e62a9825b085a173a010cc8b01ee00b450180210a61004e052803b002a004a016c5c9000203dc01684e30a4a027c5018021822e00ec00a8b69014a004e04b801316f60b4401082bf170d00b62e4800105a216fc365855b040d00a6271857f0a32065426d4025864a1192008c04f0119003e029803a800700ec0b4800f064209242328167000600fc1f58036801f0c84124846501a20c84124846502ce000c1058053001e14ec0cc80a103fe0bdc26f803e801f0c84124846502ce000c01f8191046e092402982d917ea0ad402a400d80760004029807102ce012c006821f0036003c3678036801f00ec02582390072197c307811e8017163c00180010b92059c0d7400380e2011406881070212163c01d80530002172402a81af0a8a0c742e0803b00160104049810503da189430d861f003613cc1318649064209240e68002801700dc28d803b0082024c31284f309ee006c02883ae800708040bc8cf28003002c007805300220cbc2848001000609240978271156a059c2478209039a0bdc26f835f026604dc0148025007a0c5401680dd015602dc0c8809301662e0c39f8ba2807b038c02c8a4500dd00960148109004a038c035805900ca064419d824f149e2fe42cc847e804b00a4016802501ba036406380b90126037c0598b710e7e2e6a012c191177204740c88a4f0212) (ReplayFast.packedGroup 4 0x24c020400f8246008c003800f097e001400c8013021a001c25f800500e201fc307865f007600540078353057e0152009c123000e003c25f8005003201c401d8015022a004c04680b1004e197c330860f0c1a052406d81b500e60fcc065402789ae00ea011c007001e12fc002801900e200ec00a801302421da40918097004e023404380b101f2008c0784027802a01fc307865f0c4218f422c812300aa012c01b801b06a6097c1ad400782ce003c00380710072000402a8027018a019c06b4027807200042e4800f000e009a01cc00f017e015401c800f000e01c4091803b002a0fc402540398ed200d600780568067006c0bd80548063003c023402f807600c404880a5004100a60048b691a2a2ed46a18b45039230b2010c2d90006003c010800f00062da400484e509c60b645c38169002600a40d28b0b170604c4095814515922dc41a083e104ca00bc055806b09260232010cb8d170e072405d81bf16162bf4004401f846e08f407d4015802a000c11e801a800b00141bd4015812a059c24d81670d9e0052004c009163600a401d400997b600245ec802117ba007c6638bd680130df40048bdd198e2f5c01c83b100c60e2c5ed803b18a614a4019803517be080c5bd8bb70752025c1e982a1019900260318bdb0012342c5eb4039899e))) (q (ReplayFast.packedGroup 3 0x140018053002e32a401880970041001e002800300a6005c264800f010a0074003400980660022005c00b007d000e001800580a600140ab8056800b0044002804501a20594006401180a60152002c0050129003e007803100e1003e009800f0002170401d800300a6005409e8147063a025c052837f00fe008405480b30c36015401b851b178e073400881070016194c12780d480232f1c1778464800300ec0018053002a000401282cd02d203c404383bf014a00bc0088b86802700ec00b800f82ae00d2003c23d001100160b38005035e001c01d845b0316006c20f802a800b059c3b48007097e0014038803b001e) (q (ReplayFast.packedGroup 1 0xc00280170001000e0298055000e00fc00380310016001416680150006014c00b8545005a00a2003c00502ce00140018053002e001c28d801f0012) (ReplayFast.packedGroup 0 0x76))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21410 : (runProg 6 (evenMask 217) (s21410,get4 s21410 0) p21410).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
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
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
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
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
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
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h63 h64 h76 h80 h103 h104 h108 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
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
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s21410 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z5180,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1143,(R Z6208 u108 108),Z1143,Z1143⟩,⟨(R Z2237 u108 108),Z7582,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3382⟩,⟨⟨(R u65 Z221 65),(R Z5474 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1356,(R Z6468 u108 108),Z1356,Z1356⟩,(R u113 Z2511 113),Z3677⟩,⟨⟨Z512,(R Z5699 u112 112),Z512,Z512⟩,⟨(R u93 Z1495 93),Z6694,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u120 Z2764 120),Z4342⟩,⟨⟨Z927,Z5982,Z927,Z927⟩,⟨(R Z1786 u39 39),Z6953,(R Z1786 u39 39),(R Z1786 u39 39)⟩,Z3035,(R (R Z4854 u72 72) u112 112)⟩⟩,⟨⟨⟨Z35,(R (R Z5234 u63 63) u127 127),Z35,Z35⟩,⟨Z1195,Z6256,Z1195,Z1195⟩,⟨(R u45 Z2302 45),Z7641,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3455⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z5520 u63 63) u127 127),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1395,Z6514,Z1395,Z1395⟩,(R u49 Z2532 49),Z3794⟩,⟨⟨Z556,(R (R Z5742 u63 63) u127 127),Z556,Z556⟩,⟨(R u93 Z1528 93),Z6797,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u120 (R u104 Z2869 104) 120),(R (R Z4512 u63 63) u127 127)⟩,⟨⟨Z988,Z6018,Z988,Z988⟩,⟨Z1871,Z7084,Z1871,Z1871⟩,Z3066,(R (R Z4895 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5295,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1218 20),Z6368,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u109 Z2324 109),(R Z7776 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3536⟩,⟨⟨(R Z347 u72 72),(R Z5578 u112 112),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1426,Z6562,Z1426,Z1426⟩,(R u49 Z2579 49),Z3860⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5797 u102 102) u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1580 93),(R Z6822 u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2942,(R (R (R Z4708 u63 63) u112 112) u127 127)⟩,⟨⟨(R u20 Z1005 20),Z6058,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u103 Z2022 103),Z7320,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u45 (R u29 Z3115 29) 45),Z5096⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5437,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1310,(R Z6424 u108 108),Z1310,Z1310⟩,(R u45 Z2383 45),Z3617⟩,⟨⟨(R Z483 u12 12),Z5635,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1472 29),(R Z6644 u108 108),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R Z2649 u56 56),(R (R Z4010 u72 72) u100 100)⟩,⟨⟨(R u80 Z756 80),(R (R Z5861 u63 63) u127 127),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6865 u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2986,(R Z4807 u72 72)⟩,⟨⟨Z1108,(R Z6144 u108 108),Z1108,Z1108⟩,⟨(R Z2183 u108 108),(R Z7515 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u64 (R (R Z3289 u56 56) u63 63) 64),Z5146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5186 u63 63) u112 112) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1147,Z6216,Z1147,Z1147⟩,⟨Z2241,(R Z7590 u108 108),Z2241,Z2241⟩,Z3393⟩,⟨⟨Z244,Z5488,Z244,Z244⟩,⟨Z1360,Z6476,Z1360,Z1360⟩,(R u113 Z2515 113),Z3726⟩,⟨⟨(R Z533 u12 12),(R (R Z5707 u63 63) u127 127),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1499 93),Z6718,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u120 Z2775 120),(R (R Z4368 u63 63) u127 127)⟩,⟨⟨(R Z932 u84 84),Z5990,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u103 Z1809 103),Z6972,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R Z3048 u127 127),(R (R (R Z4863 u72 72) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5253 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1199,Z6272,Z1199,Z1199⟩,⟨(R u45 Z2312 45),(R Z7667 u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3462⟩,⟨⟨Z300,(R Z5537 u112 112),Z300,Z300⟩,⟨Z1408,Z6524,Z1408,Z1408⟩,(R u113 Z2552 113),Z3813⟩,⟨⟨(R u76 Z593 76),(R (R Z5751 u63 63) u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1532 93),Z6803,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u120 (R u104 Z2878 104) 120),(R (R Z4550 u63 63) u127 127)⟩,⟨⟨(R u20 Z993 20),Z6030,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1943,Z7104,Z1943,Z1943⟩,(R u64 Z3071 64),Z5058⟩⟩,⟨⟨⟨Z88,(R Z5304 u112 112),Z88,Z88⟩,⟨(R u120 Z1242 120),Z6386,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2329,Z7844,Z2329,Z2329⟩,Z3566⟩,⟨⟨Z365,(R (R Z5586 u63 63) u127 127),Z365,Z365⟩,⟨(R u76 Z1442 76),Z6578,(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R u49 Z2591 49),Z3874⟩,⟨⟨(R Z692 u16 16),(R (R Z5809 u102 102) u112 112),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1591 93),Z6829,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2965,(R (R Z4732 u63 63) u127 127)⟩,⟨⟨(R u20 Z1009 20),(R Z6074 u108 108),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u109 Z2115 109),Z7489,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3158,(R (R Z5101 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5442 u63 63) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1327,Z6432,Z1327,Z1327⟩,(R u109 Z2421 109),Z3633⟩,⟨⟨Z491,(R Z5644 u112 112),Z491,Z491⟩,⟨(R u29 Z1483 29),Z6658,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2682 49),Z4130⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R (R (R Z5868 u63 63) u112 112) u127 127),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6876,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2991,(R Z4820 u72 72)⟩,⟨⟨Z1118,Z6156,Z1118,Z1118⟩,⟨Z2187,(R Z7524 u108 108),Z2187,Z2187⟩,Z3320,(R (R Z5152 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5212 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1158,Z6238,Z1158,Z1158⟩,⟨Z2247,Z7618,Z2247,Z2247⟩,Z3399⟩,⟨⟨Z261,Z5496,Z261,Z261⟩,⟨Z1374,Z6494,Z1374,Z1374⟩,(R u49 Z2523 49),Z3758⟩,⟨⟨(R u76 Z542 76),(R (R (R Z5716 u63 63) u100 100) u127 127),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1504 29),Z6734,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R (R Z2810 u39 39) u56 56),Z4422⟩,⟨⟨(R u20 Z941 20),(R Z6002 u108 108),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1822,Z6982,Z1822,Z1822⟩,(R u64 Z3053 64),(R (R (R Z4871 u72 72) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5272 u100 100) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1203,Z6284,Z1203,Z1203⟩,⟨(R u109 Z2316 109),Z7688,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3495⟩,⟨⟨Z306,(R (R Z5546 u100 100) u112 112),Z306,Z306⟩,⟨Z1413,(R Z6542 u108 108),Z1413,Z1413⟩,(R u113 Z2556 113),Z3820⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z5771 u100 100),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1536 93),Z6809,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R (R u120 Z2888 120) u128 128),Z4652⟩,⟨⟨(R u20 Z997 20),Z6046,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z7122,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,Z3082,Z5070⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5312 u63 63) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1281 93),Z6404,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u45 Z2333 45),Z3575⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z5603 u112 112),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u76 Z1449 76),Z6588,(R u76 Z1449 76),(R u76 Z1449 76)⟩,(R u113 Z2605 113),Z3878⟩,⟨⟨(R u80 Z708 80),Z5840,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u64 Z1624 64),Z6834,(R u64 Z1624 64),(R u64 Z1624 64)⟩,Z2972,(R (R Z4763 u72 72) u112 112)⟩,⟨⟨(R u93 Z1070 93),Z6080,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2150,Z7496,Z2150,Z2150⟩,(R Z3206 u128 128),(R (R Z5114 u63 63) u127 127)⟩⟩,⟨⟨⟨Z139,Z5457,Z139,Z139⟩,⟨Z1335,Z6444,Z1335,Z1335⟩,(R u49 Z2492 49),Z3642⟩,⟨⟨(R u76 Z498 76),(R (R Z5652 u63 63) u127 127),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u93 Z1487 93),Z6674,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2731,Z4314⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5958,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,Z6905,Z1735,Z1735⟩,Z2997,(R Z4831 u72 72)⟩,⟨⟨Z1122,Z6186,Z1122,Z1122⟩,⟨Z2198,Z7554,Z2198,Z2198⟩,Z3328,(R (R Z5160 u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5217 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1179,Z6248,Z1179,Z1179⟩,⟨Z2259,(R Z7636 u108 108),Z2259,Z2259⟩,Z3427⟩,⟨⟨Z270,(R (R (R Z5502 u63 63) u112 112) u127 127),Z270,Z270⟩,⟨Z1383,(R Z6506 u108 108),Z1383,Z1383⟩,(R u49 Z2527 49),Z3764⟩,⟨⟨(R u76 Z547 76),(R Z5733 u112 112),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1508 29),Z6793,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u120 Z2820 120),(R (R Z4466 u63 63) u127 127)⟩,⟨⟨(R Z983 u84 84),Z6010,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1832,Z7029,Z1832,Z1832⟩,(R u64 Z3058 64),(R Z4886 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5282 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1209,Z6356,Z1209,Z1209⟩,⟨(R u109 Z2320 109),(R Z7734 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3528⟩,⟨⟨(R u103 Z342 103),(R (R (R Z5558 u63 63) u102 102) u127 127),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u20 Z1418 20),Z6550,(R u20 Z1418 20),(R u20 Z1418 20)⟩,Z2575,Z3847⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R (R (R Z5782 u63 63) u100 100) u112 112) u127 127),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1556 29),Z6815,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2927 113),(R (R Z4692 u63 63) u127 127)⟩,⟨⟨(R u20 Z1001 20),Z6052,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z7215,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,(R (R Z3101 u108 108) u128 128),Z5090⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5430 u63 63) u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1293 93),Z6412,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 Z2339 45),Z3595⟩,⟨⟨Z455,(R (R Z5612 u100 100) u112 112),Z455,Z455⟩,⟨(R u76 Z1458 76),(R Z6632 u108 108),(R u76 Z1458 76),(R u76 Z1458 76)⟩,(R u113 Z2617 113),(R Z3990 u72 72)⟩,⟨⟨(R Z745 u16 16),(R (R Z5851 u63 63) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u80 Z1644 80),(R Z6849 u108 108),(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2979,(R Z4799 u72 72)⟩,⟨⟨(R u93 Z1083 93),Z6118,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2157,Z7503,Z2157,Z2157⟩,(R u64 Z3276 64),(R (R Z5126 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5464 u100 100) u102 102),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1348,Z6456,Z1348,Z1348⟩,(R u113 Z2507 113),Z3649⟩,⟨⟨Z502,(R (R (R Z5679 u63 63) u102 102) u127 127),Z502,Z502⟩,⟨(R u93 Z1491 93),Z6682,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R Z2755 u56 56),Z4326⟩,⟨⟨Z883,Z5968,Z883,Z883⟩,⟨(R (R Z1760 u100 100) u102 102),Z6946,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,Z3028,(R Z4843 u72 72)⟩,⟨⟨Z1134,Z6196,Z1134,Z1134⟩,⟨Z2229,(R Z7571 u108 108),Z2229,Z2229⟩,Z3351,(R Z5173 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5182 u63 63) u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1144,Z6210,Z1144,Z1144⟩,⟨(R Z2238 u108 108),Z7583,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3384⟩,⟨⟨(R u65 Z226 65),(R Z5475 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1357,Z6470,Z1357,Z1357⟩,(R u113 Z2512 113),Z3708⟩,⟨⟨Z524,(R Z5700 u112 112),Z524,Z524⟩,⟨(R u93 Z1496 93),Z6696,(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2769,(R Z4350 u112 112)⟩,⟨⟨Z928,Z5984,Z928,Z928⟩,⟨(R Z1788 u39 39),Z6959,(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z3041,(R (R (R Z4858 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5242 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1196,Z6260,Z1196,Z1196⟩,⟨(R u45 Z2303 45),Z7643,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3456⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z5526,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1400,Z6516,Z1400,Z1400⟩,(R u113 Z2549 113),Z3799⟩,⟨⟨Z557,(R Z5744 u112 112),Z557,Z557⟩,⟨(R u93 Z1529 93),(R Z6799 u108 108),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u120 (R u104 Z2872 104) 120),(R Z4518 u102 102)⟩,⟨⟨(R u20 Z990 20),Z6020,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7095,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z3067,(R (R (R (R Z4897 u63 63) u72 72) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5297 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1229,(R Z6374 u108 108),Z1229,Z1229⟩,⟨(R u109 Z2325 109),Z7789,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3538⟩,⟨⟨Z354,(R Z5579 u112 112),Z354,Z354⟩,⟨(R u20 Z1428 20),Z6564,(R u20 Z1428 20),(R u20 Z1428 20)⟩,(R u49 Z2586 49),Z3861⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5801 u63 63) u102 102) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1581 93),Z6823,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2946,(R (R Z4726 u63 63) u127 127)⟩,⟨⟨(R u20 Z1006 20),Z6060,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u103 Z2029 103),Z7332,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u109 (R u93 Z3141 93) 109),(R Z5097 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5438 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1316,Z6426,Z1316,Z1316⟩,(R u45 Z2386 45),Z3619⟩,⟨⟨(R u76 Z486 76),(R (R Z5637 u63 63) u127 127),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u29 Z1473 29),(R Z6648 u108 108),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u120 Z2659 120),(R (R Z4012 u72 72) u100 100)⟩,⟨⟨Z776,(R (R Z5862 u63 63) u127 127),Z776,Z776⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6866 u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2987,(R (R Z4808 u72 72) u112 112)⟩,⟨⟨Z1111,Z6146,Z1111,Z1111⟩,⟨(R Z2184 u108 108),Z7516,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3317,(R (R Z5147 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5191 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1148,Z6220,Z1148,Z1148⟩,⟨Z2243,(R Z7598 u108 108),Z2243,Z2243⟩,Z3394⟩,⟨⟨Z247,(R Z5489 u112 112),Z247,Z247⟩,⟨Z1368,Z6484,Z1368,Z1368⟩,(R u113 Z2517 113),Z3729⟩,⟨⟨(R Z534 u12 12),(R Z5710 u100 100),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1501 29),Z6719,(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2778,Z4395⟩,⟨⟨(R Z933 u84 84),Z5992,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1815 u100 100),(R Z6975 u108 108),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R Z3050 u127 127),(R (R Z4865 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5257 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1200,Z6274,Z1200,Z1200⟩,⟨(R u109 Z2313 109),(R Z7669 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3463⟩,⟨⟨Z302,Z5540,Z302,Z302⟩,⟨Z1409,Z6528,Z1409,Z1409⟩,(R u113 Z2553 113),Z3816⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5752 u63 63) u127 127),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1533 93),Z6806,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u120 Z2879 120),(R (R Z4552 u63 63) u127 127)⟩,⟨⟨(R u20 Z994 20),Z6032,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1946 u40 40),Z7107,(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z3072,Z5061⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5305 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1248 u72 72) u84 84),Z6394,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u45 Z2330 45),Z7846,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3569⟩,⟨⟨(R Z374 u16 16),(R Z5593 u112 112),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1443,Z6580,Z1443,Z1443⟩,(R u113 Z2602 113),Z3875⟩,⟨⟨(R Z694 u16 16),(R (R (R (R Z5810 u63 63) u102 102) u112 112) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1593 93),Z6830,(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2967,(R Z4754 u72 72)⟩,⟨⟨(R u20 Z1015 20),(R Z6075 u108 108),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u109 Z2116 109),Z7490,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u64 Z3169 64),Z5108⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5449 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1328,Z6434,Z1328,Z1328⟩,(R u109 (R u103 Z2423 103) 109),Z3635⟩,⟨⟨Z492,(R Z5645 u112 112),Z492,Z492⟩,⟨(R u93 Z1484 93),Z6660,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2708 113),Z4134⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R Z5872 u63 63) u127 127),(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,⟨Z1712,Z6887,Z1712,Z1712⟩,Z2993,(R (R Z4821 u72 72) u112 112)⟩,⟨⟨Z1119,Z6172,Z1119,Z1119⟩,⟨(R Z2188 u108 108),(R Z7532 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3323,(R (R (R Z5156 u63 63) u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5213 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1167,Z6242,Z1167,Z1167⟩,⟨Z2248,Z7620,Z2248,Z2248⟩,Z3417⟩,⟨⟨Z262,(R (R Z5498 u63 63) u127 127),Z262,Z262⟩,⟨Z1380,Z6496,Z1380,Z1380⟩,(R u49 Z2524 49),Z3759⟩,⟨⟨(R u76 Z543 76),(R Z5718 u102 102),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1505 29),Z6735,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u120 (R u103 Z2816 103) 120),Z4426⟩,⟨⟨Z979,(R Z6004 u108 108),Z979,Z979⟩,⟨Z1826,(R Z6985 u108 108),Z1826,Z1826⟩,Z3054,(R (R Z4873 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5276 u63 63) u100 100) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1204,Z6288,Z1204,Z1204⟩,⟨(R u109 Z2317 109),Z7691,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3496⟩,⟨⟨Z308,(R (R (R Z5550 u63 63) u100 100) u127 127),Z308,Z308⟩,⟨Z1414,(R Z6544 u108 108),Z1414,Z1414⟩,(R u113 Z2557 113),Z3823⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z5772 u100 100),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1553,(R Z6811 u108 108),Z1553,Z1553⟩,Z2893,(R Z4656 u112 112)⟩,⟨⟨(R u20 Z998 20),Z6047,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z7154 u108 108),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,Z3087,(R (R Z5072 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5420,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1286 93),Z6406,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u45 Z2336 45),Z3589⟩,⟨⟨Z406,Z5606,Z406,Z406⟩,⟨(R u76 Z1451 76),Z6592,(R u76 Z1451 76),(R u76 Z1451 76)⟩,(R u113 Z2612 113),Z3879⟩,⟨⟨(R u80 Z712 80),Z5841,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R Z1627 u16 16),Z6839,(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z2973,(R (R (R Z4767 u63 63) u72 72) u127 127)⟩,⟨⟨(R u93 Z1076 93),Z6082,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2151,Z7498,Z2151,Z2151⟩,(R Z3207 u128 128),(R Z5118 u102 102)⟩⟩,⟨⟨⟨Z141,(R Z5459 u112 112),Z141,Z141⟩,⟨Z1342,Z6450,Z1342,Z1342⟩,(R u49 Z2498 49),Z3644⟩,⟨⟨(R u76 Z499 76),(R Z5658 u112 112),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1488 93),Z6676,(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2734,Z4316⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5962,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,Z6906,Z1736,Z1736⟩,Z2999,(R (R Z4833 u72 72) u112 112)⟩,⟨⟨Z1131,Z6188,Z1131,Z1131⟩,⟨Z2199,Z7559,Z2199,Z2199⟩,Z3333,(R Z5163 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5219,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1180,Z6250,Z1180,Z1180⟩,⟨(R Z2266 u12 12),Z7637,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3451⟩,⟨⟨Z281,(R (R Z5507 u63 63) u127 127),Z281,Z281⟩,⟨Z1388,(R Z6508 u108 108),Z1388,Z1388⟩,(R u49 Z2528 49),Z3765⟩,⟨⟨(R u76 Z548 76),Z5735,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1509 29),Z6794,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u120 (R u103 Z2823 103) 120),(R (R Z4468 u63 63) u127 127)⟩,⟨⟨(R Z984 u84 84),Z6012,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1833,Z7041,Z1833,Z1833⟩,Z3060,(R (R (R Z4888 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5284 u63 63) u102 102) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1212 20),Z6358,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u109 Z2321 109),Z7735,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3530⟩,⟨⟨(R u103 Z344 103),(R Z5567 u112 112),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1420,Z6552,Z1420,Z1420⟩,(R u49 Z2576 49),Z3848⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5787 u63 63) u100 100) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1564 29),Z6818,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2928 113),(R (R (R Z4705 u63 63) u112 112) u127 127)⟩,⟨⟨(R u20 Z1002 20),Z6053,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z7227,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,(R Z3102 u108 108),(R Z5092 u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5432,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1304,Z6414,Z1304,Z1304⟩,(R u109 Z2361 109),Z3613⟩,⟨⟨Z459,(R (R (R Z5616 u63 63) u100 100) u127 127),Z459,Z459⟩,⟨(R Z1461 u84 84),(R Z6634 u108 108),(R Z1461 u84 84),(R Z1461 u84 84)⟩,Z2626,(R Z3994 u72 72)⟩,⟨⟨(R Z747 u16 16),(R (R Z5852 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u80 Z1646 80),Z6850,(R u80 Z1646 80),(R u80 Z1646 80)⟩,Z2983,(R Z4802 u72 72)⟩,⟨⟨Z1091,Z6122,Z1091,Z1091⟩,⟨Z2159,(R Z7505 u108 108),Z2159,Z2159⟩,(R u64 Z3277 64),(R Z5133 u112 112)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5466 u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1353,Z6458,Z1353,Z1353⟩,(R u113 Z2508 113),Z3651⟩,⟨⟨Z503,(R Z5688 u112 112),Z503,Z503⟩,⟨(R u93 Z1492 93),Z6684,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R Z2756 u56 56),(R Z4333 u102 102)⟩,⟨⟨(R u20 Z894 20),Z5974,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6947,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z3029,(R (R Z4844 u72 72) u112 112)⟩,⟨⟨Z1138,Z6198,Z1138,Z1138⟩,⟨Z2230,Z7572,Z2230,Z2230⟩,Z3352,Z5175⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5184 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1145,Z6212,Z1145,Z1145⟩,⟨(R Z2239 u108 108),Z7584,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3385⟩,⟨⟨(R u65 Z227 65),(R (R Z5476 u102 102) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1358,Z6472,Z1358,Z1358⟩,(R u113 Z2513 113),Z3715⟩,⟨⟨Z529,(R (R (R Z5701 u63 63) u112 112) u127 127),Z529,Z529⟩,⟨(R u93 Z1497 93),Z6704,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u120 Z2771 120),Z4358⟩,⟨⟨(R Z930 u84 84),Z5986,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1789,Z6960,Z1789,Z1789⟩,(R Z3046 u127 127),(R (R (R Z4859 u72 72) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5246 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1197,(R Z6268 u108 108),Z1197,Z1197⟩,⟨(R u45 Z2304 45),(R Z7645 u108 108),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3458⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z5527 u112 112),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1406,Z6518,Z1406,Z1406⟩,(R u113 Z2550 113),Z3810⟩,⟨⟨Z564,(R Z5745 u112 112),Z564,Z564⟩,⟨(R u93 Z1530 93),Z6800,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u120 Z2873 120),(R Z4534 u112 112)⟩,⟨⟨(R u20 Z991 20),Z6022,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7096,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z3068,(R (R (R Z4902 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5300,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u120 Z1231 120),Z6378,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u109 Z2326 109),(R Z7825 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3540⟩,⟨⟨Z356,(R (R (R Z5580 u63 63) u112 112) u127 127),Z356,Z356⟩,⟨(R u20 Z1431 20),(R Z6574 u108 108),(R u20 Z1431 20),(R u20 Z1431 20)⟩,(R u49 Z2587 49),Z3866⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5806 u63 63) u102 102) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1582 93),Z6826,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2959,(R (R Z4728 u63 63) u127 127)⟩,⟨⟨(R u20 Z1007 20),Z6062,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u45 Z2084 45),Z7341,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u109 (R u93 Z3150 93) 109),Z5099⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5440,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1321,Z6428,Z1321,Z1321⟩,(R u45 Z2395 45),Z3620⟩,⟨⟨(R u76 Z488 76),Z5640,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1474 29),Z6654,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u120 Z2665 120),(R (R (R Z4046 u63 63) u72 72) u127 127)⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z5866 u112 112),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6869,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2988,(R (R (R Z4812 u63 63) u72 72) u127 127)⟩,⟨⟨Z1114,Z6150,Z1114,Z1114⟩,⟨(R Z2185 u108 108),Z7517,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3318,(R Z5150 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5192 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1154,Z6224,Z1154,Z1154⟩,⟨Z2244,(R Z7612 u108 108),Z2244,Z2244⟩,Z3395⟩,⟨⟨Z249,Z5491,Z249,Z249⟩,⟨Z1369,Z6486,Z1369,Z1369⟩,(R u113 Z2519 113),Z3735⟩,⟨⟨(R Z536 u12 12),(R (R Z5712 u100 100) u112 112),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1502 29),Z6720,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R Z2785 u102 102),(R (R Z4418 u63 63) u127 127)⟩,⟨⟨Z934,Z5994,Z934,Z934⟩,⟨Z1820,Z6976,Z1820,Z1820⟩,(R Z3051 u127 127),(R (R (R (R Z4867 u63 63) u72 72) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5263 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1201,Z6276,Z1201,Z1201⟩,⟨(R u109 Z2314 109),Z7675,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3464⟩,⟨⟨Z303,(R (R Z5541 u63 63) u127 127),Z303,Z303⟩,⟨Z1410,Z6534,Z1410,Z1410⟩,(R u113 Z2554 113),Z3817⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z5754 u100 100) u102 102),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1534 93),Z6807,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u120 (R u104 Z2882 104) 120),(R Z4568 u100 100)⟩,⟨⟨(R u20 Z995 20),Z6034,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1947 u40 40),(R Z7111 u108 108),(R Z1947 u40 40),(R Z1947 u40 40)⟩,Z3076,(R Z5064 u102 102)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5306 u63 63) u112 112) u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1254,Z6402,Z1254,Z1254⟩,(R u45 Z2331 45),Z3572⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z5599 u102 102),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R u76 Z1445 76),Z6582,(R u76 Z1445 76),(R u76 Z1445 76)⟩,(R u113 Z2603 113),Z3876⟩,⟨⟨(R Z695 u16 16),(R (R (R Z5815 u63 63) u102 102) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1604 u127 127),(R Z6832 u108 108),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2969,(R (R Z4758 u72 72) u100 100)⟩,⟨⟨Z1042,(R Z6076 u108 108),Z1042,Z1042⟩,⟨(R u109 Z2121 109),(R Z7494 u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3183,(R Z5110 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5453 u63 63) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1329,Z6436,Z1329,Z1329⟩,(R (R Z2457 u16 16) u40 40),Z3637⟩,⟨⟨(R u76 Z496 76),(R (R (R Z5646 u63 63) u112 112) u127 127),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1485 93),Z6664,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2714 113),(R Z4154 u102 102)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5954,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1723,Z6888,Z1723,Z1723⟩,Z2994,(R (R (R Z4825 u63 63) u72 72) u127 127)⟩,⟨⟨Z1120,Z6178,Z1120,Z1120⟩,⟨Z2189,(R Z7546 u108 108),Z2189,Z2189⟩,Z3324,(R Z5158 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5215,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1169,Z6244,Z1169,Z1169⟩,⟨Z2253,Z7625,Z2253,Z2253⟩,Z3418⟩,⟨⟨Z263,(R Z5500 u112 112),Z263,Z263⟩,⟨Z1381,Z6498,Z1381,Z1381⟩,(R u49 Z2525 49),Z3761⟩,⟨⟨(R u76 Z544 76),(R (R Z5720 u102 102) u112 112),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1506 29),Z6736,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u120 Z2817 120),(R Z4434 u102 102)⟩,⟨⟨Z980,Z6006,Z980,Z980⟩,⟨Z1827,Z6986,Z1827,Z1827⟩,Z3055,(R (R (R (R Z4875 u63 63) u72 72) u102 102) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5278 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z1206 20),Z6350,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u109 Z2318 109),Z7699,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3512⟩,⟨⟨(R Z323 u39 39),(R (R Z5554 u102 102) u112 112),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u20 Z1415 20),Z6546,(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u113 Z2558 113),Z3830⟩,⟨⟨(R u76 Z605 76),(R (R (R Z5773 u63 63) u100 100) u127 127),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1554 29),Z6812,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2895 49),Z4668⟩,⟨⟨(R u20 Z999 20),Z6048,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z7165,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,Z3093,Z5088⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5422 u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1287 93),Z6408,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2337 45),Z3591⟩,⟨⟨(R u1 Z408 1),(R (R Z5607 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1452,Z6596,Z1452,Z1452⟩,(R u113 Z2614 113),Z3881⟩,⟨⟨Z722,(R (R Z5842 u63 63) u127 127),Z722,Z722⟩,⟨(R u80 Z1638 80),(R Z6841 u108 108),(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2975,(R (R Z4779 u72 72) u112 112)⟩,⟨⟨(R u93 Z1077 93),Z6090,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2152,Z7501,Z2152,Z2152⟩,(R Z3208 u128 128),Z5120⟩⟩,⟨⟨⟨(R u20 Z151 20),Z5462,(R u20 Z151 20),(R u20 Z151 20)⟩,⟨Z1344,Z6452,Z1344,Z1344⟩,(R u49 Z2505 49),Z3645⟩,⟨⟨(R u76 Z500 76),(R (R Z5662 u63 63) u127 127),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1489 93),Z6678,(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2742,Z4318⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5964,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1737,(R Z6910 u108 108),Z1737,Z1737⟩,Z3009,(R (R (R Z4837 u63 63) u72 72) u127 127)⟩,⟨⟨Z1132,Z6190,Z1132,Z1132⟩,⟨Z2209,Z7567,Z2209,Z2209⟩,Z3337,(R (R (R Z5164 u63 63) u102 102) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5221 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1181,Z6252,Z1181,Z1181⟩,⟨(R Z2268 u12 12),Z7638,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3452⟩,⟨⟨Z290,(R (R Z5508 u63 63) u127 127),Z290,Z290⟩,⟨Z1391,Z6510,Z1391,Z1391⟩,(R u49 Z2529 49),Z3767⟩,⟨⟨Z551,Z5736,Z551,Z551⟩,⟨(R u29 Z1510 29),Z6795,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u103 Z2829 103),Z4470⟩,⟨⟨(R Z985 u84 84),Z6014,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1834,Z7082,Z1834,Z1834⟩,(R u64 Z3063 64),(R Z4891 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5292,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1213 20),Z6362,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u109 Z2322 109),(R Z7748 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3531⟩,⟨⟨(R u103 Z345 103),(R (R Z5571 u63 63) u127 127),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u20 Z1422 20),Z6556,(R u20 Z1422 20),(R u20 Z1422 20)⟩,(R u49 Z2577 49),Z3854⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5788 u63 63) u100 100) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1565 29),Z6819,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2934 113),(R (R (R Z4706 u63 63) u112 112) u127 127)⟩,⟨⟨(R u20 Z1003 20),Z6054,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u103 Z2016 103),Z7232,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R (R Z3103 u108 108) u128 128),(R Z5093 u102 102)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5434 u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1307,Z6416,Z1307,Z1307⟩,(R u109 Z2362 109),Z3614⟩,⟨⟨Z465,(R (R Z5620 u102 102) u112 112),Z465,Z465⟩,⟨(R u29 Z1469 29),(R Z6636 u108 108),(R u29 Z1469 29),(R u29 Z1469 29)⟩,Z2628,(R Z3998 u72 72)⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5856 u63 63) u112 112) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u80 Z1649 80),(R Z6863 u108 108),(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2984,(R (R Z4803 u72 72) u100 100)⟩,⟨⟨Z1095,Z6126,Z1095,Z1095⟩,⟨Z2170,Z7506,Z2170,Z2170⟩,(R u64 Z3280 64),(R (R Z5137 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R Z5468 u100 100) u112 112),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1354,Z6460,Z1354,Z1354⟩,(R u113 Z2509 113),Z3672⟩,⟨⟨Z504,(R (R Z5692 u63 63) u127 127),Z504,Z504⟩,⟨(R u93 Z1493 93),Z6690,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R Z2757 u56 56),(R Z4334 u102 102)⟩,⟨⟨Z908,Z5978,Z908,Z908⟩,⟨(R Z1763 u102 102),Z6948,(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z3033,(R Z4846 u72 72)⟩,⟨⟨Z1140,Z6200,Z1140,Z1140⟩,⟨Z2233,Z7573,Z2233,Z2233⟩,Z3359,Z5176⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5185 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1146,Z6214,Z1146,Z1146⟩,⟨(R Z2240 u108 108),Z7588,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3386⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5480 u63 63) u102 102) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1359,Z6474,Z1359,Z1359⟩,(R u113 Z2514 113),Z3719⟩,⟨⟨Z531,(R (R Z5706 u63 63) u127 127),Z531,Z531⟩,⟨(R u93 Z1498 93),Z6717,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u120 Z2773 120),(R (R Z4366 u63 63) u127 127)⟩,⟨⟨(R Z931 u84 84),Z5988,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u103 Z1808 103),Z6971,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R Z3047 u127 127),(R (R Z4862 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5252,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1198,Z6270,Z1198,Z1198⟩,⟨(R u45 Z2306 45),(R Z7653 u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3460⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R (R Z5531 u63 63) u127 127),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1407,Z6520,Z1407,Z1407⟩,(R u113 Z2551 113),Z3811⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R (R Z5746 u63 63) u112 112) u127 127),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1531 93),Z6801,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u120 (R u104 Z2876 104) 120),(R Z4536 u112 112)⟩,⟨⟨(R u20 Z992 20),Z6024,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1930,(R Z7100 u108 108),Z1930,Z1930⟩,(R u64 Z3069 64),(R (R (R Z4903 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨Z87,(R (R Z5302 u63 63) u127 127),Z87,Z87⟩,⟨(R u120 Z1236 120),Z6382,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u109 Z2328 109),Z7835,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3564⟩,⟨⟨Z359,(R (R Z5585 u63 63) u127 127),Z359,Z359⟩,⟨Z1440,(R Z6576 u108 108),Z1440,Z1440⟩,(R u49 Z2589 49),Z3868⟩,⟨⟨Z671,(R (R Z5808 u102 102) u112 112),Z671,Z671⟩,⟨(R u93 Z1590 93),Z6827,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2962,(R (R Z4730 u63 63) u127 127)⟩,⟨⟨(R u20 Z1008 20),Z6068,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u109 Z2110 109),Z7390,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u109 (R u93 Z3151 93) 109),Z5100⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5441,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1323,Z6430,Z1323,Z1323⟩,(R u109 (R u103 Z2419 103) 109),Z3632⟩,⟨⟨(R u76 Z489 76),(R (R Z5642 u63 63) u127 127),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1477 29),Z6656,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R (R Z2678 u84 84) u100 100),(R (R (R Z4048 u63 63) u72 72) u127 127)⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R (R Z5867 u63 63) u112 112) u127 127),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6871,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2990,(R Z4815 u72 72)⟩,⟨⟨Z1116,Z6154,Z1116,Z1116⟩,⟨(R Z2186 u108 108),Z7522,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3319,(R Z5151 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5211,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1155,Z6226,Z1155,Z1155⟩,⟨Z2245,(R Z7614 u108 108),Z2245,Z2245⟩,Z3397⟩,⟨⟨Z258,(R (R Z5493 u63 63) u127 127),Z258,Z258⟩,⟨Z1370,Z6488,Z1370,Z1370⟩,(R u113 Z2521 113),Z3756⟩,⟨⟨(R u76 Z539 76),(R Z5714 u100 100),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1503 29),Z6725,(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2787,(R (R Z4420 u63 63) u127 127)⟩,⟨⟨Z936,Z5996,Z936,Z936⟩,⟨Z1821,Z6980,Z1821,Z1821⟩,Z3052,(R (R Z4869 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5267 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1202 20),Z6280,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u109 Z2315 109),Z7680,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3491⟩,⟨⟨Z305,(R Z5545 u100 100),Z305,Z305⟩,⟨Z1411,Z6536,Z1411,Z1411⟩,(R u113 Z2555 113),Z3818⟩,⟨⟨(R u76 Z599 76),(R Z5768 u100 100),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1535 93),Z6808,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u120 (R u104 Z2885 104) 120),(R (R (R Z4588 u63 63) u100 100) u127 127)⟩,⟨⟨(R u20 Z996 20),Z6036,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1950 u40 40),Z7112,(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z3080,(R Z5068 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5311 u63 63) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1255 29),Z6403,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2332 45),Z3574⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z5601,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1446,Z6584,Z1446,Z1446⟩,(R u113 Z2604 113),Z3877⟩,⟨⟨Z696,(R (R (R Z5816 u63 63) u102 102) u127 127),Z696,Z696⟩,⟨Z1606,Z6833,Z1606,Z1606⟩,Z2970,(R (R Z4759 u72 72) u102 102)⟩,⟨⟨(R u29 Z1044 29),Z6078,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2122 109),Z7495,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3205 u128 128),Z5113⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5454 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1330,Z6440,Z1330,Z1330⟩,(R u49 Z2490 49),Z3639⟩,⟨⟨(R u76 Z497 76),(R (R Z5651 u63 63) u127 127),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1486 93),Z6668,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2720 113),(R Z4233 u112 112)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5956,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1733,Z6903,Z1733,Z1733⟩,Z2996,(R (R Z4828 u72 72) u100 100)⟩,⟨⟨Z1121,Z6184,Z1121,Z1121⟩,⟨Z2197,Z7552,Z2197,Z2197⟩,Z3326,(R Z5159 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5216,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1175,Z6246,Z1175,Z1175⟩,⟨Z2254,Z7633,Z2254,Z2254⟩,Z3422⟩,⟨⟨Z267,(R Z5501 u112 112),Z267,Z267⟩,⟨Z1382,Z6500,Z1382,Z1382⟩,(R u49 Z2526 49),Z3763⟩,⟨⟨(R u76 Z545 76),(R (R (R Z5724 u63 63) u102 102) u127 127),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1507 29),(R Z6757 u108 108),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u120 (R u103 Z2819 103) 120),Z4444⟩,⟨⟨Z981,Z6008,Z981,Z981⟩,⟨Z1828,(R Z6994 u108 108),Z1828,Z1828⟩,(R u64 Z3057 64),(R (R Z4884 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5280 u102 102) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z1207 20),Z6354,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u109 Z2319 109),Z7725,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3527⟩,⟨⟨(R u103 Z341 103),(R Z5557 u102 102),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1417,Z6548,Z1417,Z1417⟩,Z2574,Z3843⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1555 29),Z6813,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2921 113),(R Z4676 u112 112)⟩,⟨⟨(R u20 Z1000 20),Z6050,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z7203,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,(R (R Z3099 u108 108) u128 128),Z5089⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5426 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1292 93),Z6410,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 Z2338 45),Z3594⟩,⟨⟨(R u65 Z440 65),(R Z5610 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u76 Z1455 76),(R Z6630 u108 108),(R u76 Z1455 76),(R u76 Z1455 76)⟩,(R u113 Z2616 113),Z3890⟩,⟨⟨Z724,(R (R (R Z5846 u63 63) u112 112) u127 127),Z724,Z724⟩,⟨(R u80 Z1640 80),Z6842,(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2976,(R (R (R Z4783 u63 63) u72 72) u127 127)⟩,⟨⟨(R u93 Z1082 93),Z6108,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2156,Z7502,Z2156,Z2156⟩,Z3209,(R Z5122 u112 112)⟩⟩,⟨⟨⟨Z154,(R (R Z5463 u63 63) u127 127),Z154,Z154⟩,⟨Z1347,Z6454,Z1347,Z1347⟩,(R u113 Z2506 113),Z3647⟩,⟨⟨(R u76 Z501 76),(R (R Z5675 u102 102) u112 112),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1490 93),Z6680,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2754,Z4322⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5966,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6911,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,Z3023,(R (R Z4840 u72 72) u102 102)⟩,⟨⟨Z1133,Z6192,Z1133,Z1133⟩,⟨Z2212,Z7568,Z2212,Z2212⟩,Z3339,Z5172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5230 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1193,Z6254,Z1193,Z1193⟩,⟨(R u45 Z2299 45),Z7640,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3454⟩,⟨⟨(R Z294 u72 72),(R Z5516 u112 112),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1394,Z6512,Z1394,Z1394⟩,(R u49 Z2530 49),Z3793⟩,⟨⟨Z554,(R (R Z5737 u63 63) u127 127),Z554,Z554⟩,⟨(R u93 Z1527 93),Z6796,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u120 Z2867 120),(R (R Z4510 u63 63) u127 127)⟩,⟨⟨(R Z986 u84 84),Z6016,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1838,Z7083,Z1838,Z1838⟩,(R u64 Z3064 64),(R (R (R Z4893 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5293 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1215,Z6366,Z1215,Z1215⟩,⟨(R u109 Z2323 109),Z7761,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3533⟩,⟨⟨(R u103 Z346 103),(R (R Z5576 u63 63) u127 127),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u20 Z1424 20),Z6560,(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u49 Z2578 49),Z3855⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5796 u102 102),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1567 29),Z6820,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2939 113),(R (R (R Z4707 u63 63) u112 112) u127 127)⟩,⟨⟨(R u20 Z1004 20),Z6055,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u103 Z2021 103),Z7285,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R (R Z3104 u108 108) u128 128),Z5095⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5436,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1309,(R Z6422 u108 108),Z1309,Z1309⟩,(R u109 Z2365 109),Z3615⟩,⟨⟨Z478,(R (R (R Z5624 u63 63) u102 102) u127 127),Z478,Z478⟩,⟨(R u29 Z1470 29),(R Z6640 u108 108),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u20 Z2648 20),(R (R Z4009 u72 72) u100 100)⟩,⟨⟨(R u80 Z755 80),Z5860,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1654 u128 128),(R Z6864 u108 108),(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2985,(R (R Z4804 u72 72) u102 102)⟩,⟨⟨Z1107,Z6132,Z1107,Z1107⟩,⟨Z2179,Z7507,Z2179,Z2179⟩,(R u64 Z3283 64),(R Z5143 u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z5472 u63 63) u100 100) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1355,(R Z6466 u108 108),Z1355,Z1355⟩,(R u113 Z2510 113),Z3675⟩,⟨⟨Z510,(R (R Z5697 u63 63) u127 127),Z510,Z510⟩,⟨(R u93 Z1494 93),Z6692,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u120 Z2762 120),(R Z4336 u102 102)⟩,⟨⟨Z926,Z5980,Z926,Z926⟩,⟨Z1765,(R Z6952 u108 108),Z1765,Z1765⟩,Z3034,(R (R (R Z4848 u63 63) u72 72) u127 127)⟩,⟨⟨Z1142,(R Z6206 u108 108),Z1142,Z1142⟩,⟨(R Z2236 u108 108),Z7576,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3375,(R (R Z5177 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21410 ok21410)
