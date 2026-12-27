import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s26984 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490077) (lf 90117) (lf 90117)) (node (lf 3557072901) (lf 8855220865286147522584) (lf 3557072901) (lf 3557072901)) (node (lf 4362543153) (lf 792718756500865044) (lf 4362543153) (lf 4362543153)) (node (lf 7852597349) (lf 9445561724836340236336) (lf 7852597349) (lf 7852597349))) (node (node (lf 84122371432581) (lf 3318163) (lf 84122371432581) (lf 84122371432581)) (node (lf 130303739125901) (lf 109962706092076) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147913) (lf 1062957274601717828) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906480301) (lf 140753863966836) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473615) (lf 11544059948) (lf 3288473615) (lf 3288473615)) (node (lf 132503030833297) (lf 8264925065921484406828) (lf 132503030833297) (lf 132503030833297)) (node (lf 12396716465226405969936) (lf 140746616209416) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 16577896691)) (node (node (lf 84023517546404981246148614) (lf 7379400270195359711248) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655833) (lf 8855337980866691924032) (lf 3825655833) (lf 3825655833)) (node (lf 1827027) (lf 8560036937906308562980) (lf 1827027) (lf 1827027)) (lf 115457138711704186634747966))) (node (node (node (lf 1335443) (lf 3391797) (lf 1335443) (lf 1335443)) (node (lf 127005875298439) (lf 94568469331996) (lf 127005875298439) (lf 127005875298439)) (node (lf 565315) (lf 1044920335768289302) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 9445804919216218685488) (lf 7449944167) (lf 7449944167))) (node (node (lf 24740957888523) (lf 3342703) (lf 24740957888523) (lf 24740957888523)) (node (lf 61026184060943) (lf 139649654702126) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679437) (lf 1062977065811017832) (lf 1679437) (lf 1679437)) (lf 17114718439)) (node (node (lf 97316510998665) (lf 16107724912) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339638579221) (lf 7896125292435443646508) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709085524113) (lf 8781478918390379118604) (lf 123709085524113) (lf 123709085524113)) (lf 16443416757)) (node (node (lf 1677893641) (lf 139647641436176) (lf 1677893641) (lf 1677893641)) (node (lf 499763) (lf 9371954907919625748556) (lf 499763) (lf 499763)) (node (lf 1843421) (lf 9445561718239270469668) (lf 1843421) (lf 1843421)) (lf 1729453183866896480))) (node (node (node (lf 10000375941) (lf 3408193) (lf 10000375941) (lf 10000375941)) (node (lf 3825606693) (lf 8264916049926136627228) (lf 3825606693) (lf 3825606693)) (node (lf 8412670172896167502018) (lf 828753601303609382) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781927) (lf 8707800059272789360708) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293082253) (lf 3506559) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781442908838841073806) (lf 131953610063926) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323533) (lf 6494001586253917896712) (lf 130306155323533) (lf 130306155323533)) (lf 62129722499121)) (node (node (lf 1220629) (lf 864790095440904244) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 7527172397661583638574) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470204565) (lf 6789077440436839301140) (lf 134704470204565) (lf 134704470204565)) (lf 140204310323415)) (node (node (lf 1269899) (lf 8264961079325340647440) (lf 1269899) (lf 1269899)) (node (lf 855787295240175770) (lf 1071941932593037320) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 17114587351) (lf 9076843009546522525732) (lf 17114587351) (lf 17114587351)) (lf 17248821441))) (node (node (node (lf 10134560903) (lf 3440973) (lf 10134560903) (lf 10134560903)) (node (lf 15772000427) (lf 7527172387765978988572) (lf 15772000427) (lf 15772000427)) (node (lf 8486466154191170060422) (lf 1044931880975925296) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943819) (lf 135253889826896) (lf 16040943819) (lf 16040943819))) (node (node (lf 1215997189231337478) (lf 10939990040) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 7583703085) (lf 117661435084876) (lf 7583703085) (lf 7583703085)) (node (lf 999913480043151502) (lf 101164197019656) (lf 999913480043151502) (lf 999913480043151502)) (lf 141303419347177)) (node (node (lf 117108257235077) (lf 1080987068958376032) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802102669479) (lf 8855337974269622157364) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108003719927611542) (lf 127553281785876) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 135256306679992)) (node (node (lf 6510092317) (lf 94568200896536) (lf 6510092317) (lf 6510092317)) (node (lf 1548445) (lf 1044920335097200652) (lf 1548445) (lf 1548445)) (node (lf 1892581) (lf 107763280150566) (lf 1892581) (lf 1892581)) (lf 3195149)))) (node (node (node (node (lf 1106053) (lf 3326247) (lf 1106053) (lf 1106053)) (node (lf 125905692565637) (lf 8855256894083166552088) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115691389105) (lf 10403086356) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852564549) (lf 8707746005082144538672) (lf 7852564549) (lf 7852564549))) (node (node (lf 684626317392527492) (lf 3490145) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 130304007577741) (lf 123156845821996) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107132035209) (lf 1044943975603830854) (lf 128107132035209) (lf 128107132035209)) (lf 13503521126143666995246)) (node (node (lf 26939175837705) (lf 12080930868) (lf 26939175837705) (lf 26939175837705)) (node (lf 1080969475564880016) (lf 7822230229749414133804) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14027432137) (lf 6051207673089068548108) (lf 14027432137) (lf 14027432137)) (lf 16309182643)) (node (node (lf 118207768879239) (lf 9371648630159615164432) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362543129) (lf 8855355995265201438784) (lf 4362543129) (lf 4362543129)) (node (lf 1728667) (lf 7305703376888051138596) (lf 1728667) (lf 1728667)) (lf 141304358953199))) (node (node (node (lf 872488965) (lf 3522869) (lf 872488965) (lf 872488965)) (node (lf 1035927981061849222) (lf 105563585773596) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663171) (lf 792723704772952100) (lf 1663171) (lf 1663171)) (node (lf 7986864231) (lf 114361557975096) (lf 7986864231) (lf 7986864231))) (node (node (lf 42334217805837) (lf 3482023) (lf 42334217805837) (lf 42334217805837)) (node (lf 91277957880799342247591950) (lf 112162266251316) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 59928551710733) (lf 6789068426640514777096) (lf 59928551710733) (lf 59928551710733)) (lf 9372026984762366017710)) (node (node (lf 792713258540826760) (lf 878297596391964716) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 64325255864341) (lf 8855392013067104190508) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167571) (lf 8560226075896518934540) (lf 5839167571) (lf 5839167571)) (lf 2023543)) (node (node (lf 84122774184073) (lf 7895981161854204739600) (lf 84122774184073) (lf 84122774184073)) (node (lf 417835) (lf 698139315229851656) (lf 417835) (lf 417835)) (node (lf 14832803997) (lf 108862657576996) (lf 14832803997) (lf 14832803997)) (lf 17249067249))) (node (node (node (lf 13221666949) (lf 3547567) (lf 13221666949) (lf 13221666949)) (node (lf 7046897701) (lf 7379508363183486566428) (lf 7046897701) (lf 7046897701)) (node (lf 8412670172895966150788) (lf 11140382747) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7584161865) (lf 130855037943876) (lf 7584161865) (lf 7584161865))) (node (node (lf 112710479093893) (lf 10939924496) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450033) (lf 116561118134336) (lf 1450033) (lf 1450033)) (node (lf 8707800064226900869260) (lf 8560036922513145774088) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 111225898279995991999184944)) (node (node (lf 46732801155093) (lf 900825489529700416) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 9371954891426951331886) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098995421161226388) (lf 6789140490831622602772) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16577896681)) (node (node (lf 103914386137229) (lf 7822338300747308433424) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094074925) (lf 698136016963354636) (lf 4094074925) (lf 4094074925)) (node (lf 8657838173) (lf 7674638259462424887334) (lf 8657838173) (lf 8657838173)) (lf 3227907))) (node (node (node (lf 11208351879) (lf 3211601) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 8265060165114212745244) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 1153018272033013808) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429734148749317144620) (lf 9445777915210640457808) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9731956871) (lf 1008895936929988632) (lf 9731956871) (lf 9731956871)) (node (lf 4362477585) (lf 117661971955796) (lf 4362477585) (lf 4362477585)) (node (lf 1071978770662473870) (lf 107761266884616) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 141303419347121)) (node (node (lf 117110136348821) (lf 83572547584016) (lf 117110136348821) (lf 117110136348821)) (node (lf 7010591510958326464662) (lf 8265096207105371308084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778323) (lf 6493992586751244533782) (lf 778323) (lf 778323)) (lf 1007731)) (node (node (lf 6510092305) (lf 105563317338136) (lf 6510092305) (lf 6510092305)) (node (lf 8523358271) (lf 1153006726154289164) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 8560226090190170095654) (lf 1925351) (lf 1925351)) (lf 3211535)))) (node (node (node (node (lf 1597573) (lf 3440941) (lf 1597573) (lf 1597573)) (node (lf 1026919682161262724) (lf 8265006119719660945432) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 141300197695665) (lf 738675561106538518) (lf 141300197695665) (lf 141300197695665)) (node (lf 15638241445) (lf 114361021104176) (lf 15638241445) (lf 15638241445))) (node (node (lf 900803498022609028) (lf 3178857) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8707709976289488486564) (lf 100067235512366) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044945627757707400) (lf 1071971070926241872) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16175194343)) (node (node (lf 3288473609) (lf 13422362659) (lf 3288473609) (lf 3288473609)) (node (lf 12282405043) (lf 7379562415175108132908) (lf 12282405043) (lf 12282405043)) (node (lf 15101206729) (lf 7305649320498383061004) (lf 15101206729) (lf 15101206729)) (lf 2007283)) (node (node (lf 963870386017198226) (lf 100065222246416) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 106115288719513) (lf 8855401031261475225664) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321749) (lf 9076590807967389319204) (lf 6510321749) (lf 6510321749)) (lf 1153061708849987774))) (node (node (node (lf 2483134469) (lf 3359035) (lf 2483134469) (lf 2483134469)) (node (lf 2617548809) (lf 117658213859356) (lf 2617548809) (lf 2617548809)) (node (lf 97926090784102505085681668) (lf 891802896575283236) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040927463) (lf 140749837434936) (lf 16040927463) (lf 16040927463))) (node (node (lf 86321394720907) (lf 3187075) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403519221927) (lf 131953475846196) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928551661581) (lf 82472499068936) (lf 59928551661581) (lf 59928551661581)) (lf 70926084202601)) (node (node (lf 936845489248256136) (lf 918841537910636588) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 93091568025198314593337364) (lf 8264952088618760306734) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309215443) (lf 130851279847436) (lf 16309215443) (lf 16309215443)) (lf 16577880247)) (node (node (lf 828746454143238280) (lf 7084333429808762830864) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548459) (lf 792718755695558664) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 114360215797796) (lf 1826911) (lf 1826911)) (lf 2105585))) (node (node (node (lf 2617319431) (lf 3293509) (lf 2617319431) (lf 2617319431)) (node (lf 7046832137) (lf 9371756723147742019612) (lf 7046832137) (lf 7046832137)) (node (lf 14430052551) (lf 1071947981182058534) (lf 14430052551) (lf 14430052551)) (node (lf 16175145189) (lf 114362497499206) (lf 16175145189) (lf 16175145189))) (node (node (lf 7527046280383705464964) (lf 810737552788455440) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695688749) (lf 139650862661696) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040730823) (lf 7231916385199915925512) (lf 16040730823) (lf 16040730823)) (lf 141303419363565)) (node (node (lf 99516071190675) (lf 1080969474624847936) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508519) (lf 7379562419573154644020) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 8707601874500905631764) (lf 65426780905495) (lf 65426780905495)) (lf 16577798329)) (node (node (lf 990895282651873428) (lf 6420169582758764707864) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559213) (lf 738667312957390860) (lf 12953559213) (lf 12953559213)) (node (lf 123709958095056) (lf 9002803832771928522790) (lf 123709958095056) (lf 123709958095056)) (lf 3482023))) (node (node (node (lf 13356032135) (lf 3391829) (lf 13356032135) (lf 13356032135)) (node (lf 59926403915789) (lf 8855401011470265925660) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874309) (lf 12349300792) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507057873069) (lf 130857453863016) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 783705509597364358) (lf 878297595318222876) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 106114751783085) (lf 123159664394326) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535388905489) (lf 9445624753240890982408) (lf 44535388905489) (lf 44535388905489)) (lf 132506789224625)) (node (node (lf 7822230218758660702340) (lf 7822104113566684741648) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651826838) (lf 8265006136212335362102) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680011) (lf 8560027923010472411158) (lf 680011) (lf 680011)) (lf 15906611389)) (node (node (lf 303139) (lf 117657945423896) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 792718756098211854) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 9445777892120896274470) (lf 1990891) (lf 1990891)) (lf 3277077)))) (node (node (node (node (lf 1597575) (lf 3408175) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 8265096191712208519192) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1153027620231151792) (lf 828747553654112278) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443547845) (lf 140749300564016) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476770955) (lf 3309933) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488437388) (lf 116559910174766) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15772262603) (lf 15973179502) (lf 15772262603) (lf 15772262603)) (lf 16175194287)) (node (node (lf 114908697059469) (lf 13691805772) (lf 114908697059469) (lf 114908697059469)) (node (lf 16308953267) (lf 8855301941074556616748) (lf 16308953267) (lf 16308953267)) (node (lf 15101206673) (lf 9445471633052583362572) (lf 15101206673) (lf 15101206673)) (lf 16443662517)) (node (node (lf 1677910037) (lf 116557896908816) (lf 1677910037) (lf 1677910037)) (node (lf 12953526453) (lf 8855355999663247949896) (lf 12953526453) (lf 12953526453)) (node (lf 6241820701) (lf 8560118002699601379364) (lf 6241820701) (lf 6241820701)) (lf 70927023743073))) (node (node (node (lf 9463472261) (lf 3506491) (lf 9463472261) (lf 9463472261)) (node (lf 7046832167) (lf 6715389547731715719196) (lf 7046832167) (lf 7046832167)) (node (lf 117111747322053) (lf 1071946881670430756) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577847527) (lf 7674737355146901635140) (lf 16577847527) (lf 16577847527))) (node (node (lf 112710479093899) (lf 3383707) (lf 112710479093899) (lf 112710479093899)) (node (lf 131404458746023) (lf 112162400469046) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939109294114947084) (lf 90169080578056) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 70926084186217)) (node (node (lf 10134659219) (lf 1080971124496269356) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 7527136368864564609070) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 9445525677347623534606) (lf 64327135043605) (lf 64327135043605)) (lf 16577781975)) (node (node (lf 101165338624136) (lf 8264952072126085890064) (lf 101165338624136) (lf 101165338624136)) (node (lf 1564827) (lf 936833943771676680) (lf 1564827) (lf 1564827)) (node (lf 15101321431) (lf 134151425392676) (lf 15101321431) (lf 15101321431)) (lf 17248952513))) (node (node (node (lf 4764852231) (lf 3260743) (lf 4764852231) (lf 4764852231)) (node (lf 1400875) (lf 7379562406379015110684) (lf 1400875) (lf 1400875)) (node (lf 118210990497927) (lf 882802294390292528) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449976939) (lf 140750776959046) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 1008895936393117712) (lf 1171471) (lf 1171471)) (node (lf 62126769446959) (lf 123158724870216) (lf 62126769446959) (lf 62126769446959)) (node (lf 13624729743) (lf 8560081958509419560968) (lf 13624729743) (lf 13624729743)) (lf 132507192074449)) (node (node (lf 86321931657349) (lf 1080976073842098252) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407855654) (lf 8855301945472603127860) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 8560081965106489327636) (lf 135804116066455) (lf 135804116066455)) (lf 17248886969)) (node (node (lf 4362313753) (lf 7526974227183351070744) (lf 4362313753) (lf 4362313753)) (node (lf 12685058205) (lf 882790748511567884) (lf 12685058205) (lf 12685058205)) (node (lf 140752589652176) (lf 101166210285606) (lf 140752589652176) (lf 140752589652176)) (lf 3211529))) (node (node (node (lf 79791760533807327459983364) (lf 3539285) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90673421184014633310388236) (lf 95669054717996) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128106595147973) (lf 891820488761327684) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175177933) (lf 140753327095916) (lf 16175177933) (lf 16175177933))) (node (node (lf 26939175854093) (lf 954852741669879836) (lf 26939175854093) (lf 26939175854093)) (node (lf 132504104607919) (lf 139653010145376) (lf 132504104607919) (lf 132504104607919)) (node (lf 62128917192777) (lf 127552476479496) (lf 62128917192777) (lf 62128917192777)) (lf 9445818464107209818288)) (node (node (lf 47830433718291) (lf 85771570872336) (lf 47830433718291) (lf 47830433718291)) (node (lf 3825655861) (lf 9371909859828724056118) (lf 3825655861) (lf 3825655861)) (node (lf 1827037) (lf 6494001601647080685604) (lf 1827037) (lf 1827037)) (lf 140753327849660)) (node (node (lf 1400995) (lf 7084324427007554584600) (lf 1400995) (lf 1400995)) (node (lf 17114325175) (lf 1044920335231418382) (lf 17114325175) (lf 17114325175)) (node (lf 1990819) (lf 7674674293757002055728) (lf 1990819) (lf 1990819)) (lf 3375389))))) (node (node (node (node (node (lf 90119) (lf 3277089) (lf 90119) (lf 90119)) (node (lf 6778429477) (lf 9371729699350954491928) (lf 6778429477) (lf 6778429477)) (node (lf 70922862534705) (lf 828747553519894548) (lf 70922862534705) (lf 70922862534705)) (node (lf 7047258181) (lf 7305793455477668479024) (lf 7047258181) (lf 7047258181))) (node (node (lf 110510650499205) (lf 3375457) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318390243469) (lf 112161729380396) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035269) (lf 1071964473856475204) (lf 128107132035269) (lf 128107132035269)) (lf 8855504637150434525356)) (node (node (lf 5435957263) (lf 13087637548) (lf 5435957263) (lf 5435957263)) (node (lf 132504104607889) (lf 7084360466799689891884) (lf 132504104607889) (lf 132504104607889)) (node (lf 12396716473473078755344) (lf 9445777875628221857800) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 16443662515)) (node (node (lf 100615582834835) (lf 7526974222785304559632) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362543157) (lf 9371846814931498893376) (lf 4362543157) (lf 4362543157)) (node (lf 1827019) (lf 9002758795676143108132) (lf 1827019) (lf 1827019)) (lf 115457138711704186634616894))) (node (node (node (lf 1597587) (lf 3424565) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 95667980976156) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 581699) (lf 1071941933532561430) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 107764488110136) (lf 7986815079) (lf 7986815079))) (node (node (lf 24740957921293) (lf 3375473) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026049777679) (lf 100067638165556) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388921925) (lf 1071984265065775208) (lf 44535388921925) (lf 44535388921925)) (lf 140203773452463)) (node (node (lf 114908697043081) (lf 17046986878) (lf 114908697043081) (lf 114908697043081)) (node (lf 29140480991253) (lf 8265060173910305767468) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178546321) (lf 107761535320076) (lf 132505178546321) (lf 132505178546321)) (lf 16443547861)) (node (node (lf 3825410069) (lf 6420241635954756255760) (lf 3825410069) (lf 3825410069)) (node (lf 499755) (lf 9371954912317672259668) (lf 499755) (lf 499755)) (node (lf 15101304989) (lf 7305793448880598712356) (lf 15101304989) (lf 15101304989)) (lf 2105599))) (node (node (node (lf 11074117765) (lf 3473729) (lf 11074117765) (lf 11074117765)) (node (lf 3288637449) (lf 9371720694350722990108) (lf 3288637449) (lf 3288637449)) (node (lf 7822338331541218279556) (lf 882796796832153638) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15503777959) (lf 9445669822222513602628) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479126669) (lf 3539327) (lf 112710479126669) (lf 112710479126669)) (node (lf 8781505959783715651726) (lf 139650191573046) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886822541) (lf 6789149491433807593480) (lf 130305886822541) (lf 130305886822541)) (lf 70926084153425)) (node (node (lf 46731190509587) (lf 1008905283517022260) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857885867424759972) (lf 9371846805035894243374) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364932) (lf 82473304375316) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 140204310192311)) (node (node (lf 1286173) (lf 7527136352371890192400) (lf 1286173) (lf 1286173)) (node (lf 4362575925) (lf 1098963530357309448) (lf 4362575925) (lf 4362575925)) (node (lf 2089183) (lf 9445777891021384646692) (lf 2089183) (lf 2089183)) (lf 3187075))) (node (node (node (lf 11208302727) (lf 3457357) (lf 11208302727) (lf 11208302727)) (node (lf 11745452171) (lf 8265042150715703230492) (lf 11745452171) (lf 11745452171)) (node (lf 1646665) (lf 1062946279485440048) (lf 1646665) (lf 1646665)) (node (lf 1071986469458493610) (lf 140751448047696) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 96216999387275) (lf 13087473688) (lf 96216999387275) (lf 96216999387275)) (node (lf 35737416605713) (lf 123158993305676) (lf 35737416605713) (lf 35737416605713)) (node (lf 1071971074081079438) (lf 8560117987306438590472) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 132507057856721)) (node (node (lf 117110136316053) (lf 1144037461594194016) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669463) (lf 7822338320538517733428) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553853078) (lf 130851816718356) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 140753999036600)) (node (node (lf 4362280977) (lf 95667712540696) (lf 4362280977) (lf 4362280977)) (node (lf 1564735) (lf 1062934733606715404) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 9445615762534310641702) (lf 1925349) (lf 1925349)) (lf 3244301)))) (node (node (node (node (lf 1138821) (lf 3424553) (lf 1138821) (lf 1138821)) (node (lf 810742502000967812) (lf 9371765728147973521432) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 141300197744825) (lf 1044920335634071572) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906709733) (lf 9445615768031868780592) (lf 15906709733) (lf 15906709733))) (node (node (lf 900799099506311300) (lf 3514795) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739076749) (lf 131952938975276) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249747652) (lf 13959913552) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16175194347)) (node (node (lf 3288473613) (lf 12215148598) (lf 3288473613) (lf 3288473613)) (node (lf 1080969475564863632) (lf 8264952087519248678956) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15101206733) (lf 6125057699778824273932) (lf 15101206733) (lf 15101206733)) (lf 1108019665060905138)) (node (node (lf 118209782161559) (lf 94567664025616) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288719541) (lf 9371864829330008408128) (lf 106115288719541) (lf 106115288719541)) (node (lf 1663131) (lf 96768029491236) (lf 1663131) (lf 1663131)) (lf 141304358887615))) (node (node (node (lf 2483101701) (lf 3359031) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 109961632350236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728707) (lf 828752501791981604) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 8560226100085774745656) (lf 7449927751) (lf 7449927751))) (node (node (lf 80999653353768227677749252) (lf 3195253) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91277957943850287122169870) (lf 116560312827956) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928820162629) (lf 81372987424776) (lf 59928820162629) (lf 59928820162629)) (lf 1974385)) (node (node (lf 936828446616682632) (lf 864785697394393132) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64324987297813) (lf 8265105209906579554348) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430150867) (lf 8707800028486463782924) (lf 14430150867) (lf 14430150867)) (lf 69826975031351)) (node (node (lf 101715094462613) (lf 8264916043329066860560) (lf 101715094462613) (lf 101715094462613)) (node (lf 94905178124558540946620442) (lf 698140414741495816) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810637) (lf 8560181053094384680996) (lf 1810637) (lf 1810637)) (lf 17249067201))) (node (node (node (lf 13221798021) (lf 3178821) (lf 13221798021) (lf 13221798021)) (node (lf 7046733833) (lf 7822230220953321111580) (lf 7046733833) (lf 7046733833)) (node (lf 1630279) (lf 11141341222) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040712) (lf 134153572876356) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112711552966797) (lf 13087408144) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719405) (lf 117660629778496) (lf 3288719405) (lf 3288719405)) (node (lf 8707854109071898132620) (lf 9002758780282980319240) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 111225898279995991998988336)) (node (node (lf 46732801187861) (lf 918839888039215168) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 7822239241346715402292) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002017000365523092) (lf 7305649324896429572116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577896633)) (node (node (lf 121506572181645) (lf 8265060158517142978576) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074909) (lf 698139315498287116) (lf 4094074909) (lf 4094074909)) (node (lf 8657838161) (lf 96768163708966) (lf 8657838161) (lf 8657838161)) (lf 3260675))) (node (node (node (lf 13355835527) (lf 3244369) (lf 13355835527) (lf 13355835527)) (node (lf 26941055082509) (lf 8265096193911231774748) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874311) (lf 882806692436803640) (lf 57729796874311) (lf 57729796874311)) (node (lf 110016382146554406048989228) (lf 8781713142954398154832) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11745239183) (lf 10940022812) (lf 11745239183) (lf 11745239183)) (node (lf 7583834161) (lf 123159530176596) (lf 7583834161) (lf 7583834161)) (node (lf 1712209) (lf 9445615746041636225032) (lf 1712209) (lf 1712209)) (lf 132507057660081)) (node (node (lf 6641530511650192507012) (lf 6715299469142098378768) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651925158) (lf 8855392017465150701620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778315) (lf 7231862349700968775702) (lf 778315) (lf 778315)) (lf 17248985325)) (node (node (lf 1297071878934036496) (lf 109961363914776) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 4228309039) (lf 698140415144149006) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 127554489745446) (lf 1990887) (lf 1990887)) (lf 3244303)))) (node (node (node (node (lf 1138823) (lf 3457325) (lf 1138823) (lf 1138823)) (node (lf 8412526040113556504708) (lf 8855301930079440338968) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 869299194305118384) (lf 747682760361295894) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443613413) (lf 8560226095687728234544) (lf 16443613413) (lf 16443613413))) (node (node (lf 1138699) (lf 3211625) (lf 1138699) (lf 1138699)) (node (lf 8707655931444491223180) (lf 105564793733166) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044949476249747592) (lf 1098992668690514000) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 132507192058031)) (node (node (lf 44533509398537) (lf 13423108168) (lf 44533509398537) (lf 44533509398537)) (node (lf 12148170899) (lf 7527136367765052981292) (lf 12148170899) (lf 12148170899)) (node (lf 16174948553) (lf 90169349013516) (lf 16174948553) (lf 16174948553)) (lf 16443662549)) (node (node (lf 963870386017198214) (lf 105562780467216) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12953526455) (lf 9371909865326282195008) (lf 12953526455) (lf 12953526455)) (node (lf 6510321741) (lf 9445525689442251440164) (lf 6510321741) (lf 6510321741)) (lf 1153061708313116862))) (node (node (node (lf 4630618117) (lf 3391803) (lf 4630618117) (lf 4630618117)) (node (lf 7046750245) (lf 123155772080156) (lf 7046750245) (lf 7046750245)) (node (lf 97926681079912863791333380) (lf 11007123492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 9445777902016500924472) (lf 16577798375) (lf 16577798375))) (node (node (lf 95117487743115) (lf 3219847) (lf 95117487743115) (lf 95117487743115)) (node (lf 131404458762415) (lf 139650057355316) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827939109294114947140) (lf 6125057697579801018376) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 62129856913489)) (node (node (lf 936845489248239752) (lf 963877534184423468) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 93091568025198314593222676) (lf 7084369475098456277038) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134419) (lf 9445795892225754628108) (lf 14430134419) (lf 14430134419)) (lf 17114783975)) (node (node (lf 84122707067016) (lf 8264925050528321617936) (lf 84122707067016) (lf 84122707067016)) (node (lf 1548443) (lf 828747552714588168) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 127554355527716) (lf 6510338135) (lf 6510338135)) (lf 2105569))) (node (node (node (lf 4764803079) (lf 3162439) (lf 4764803079) (lf 4764803079)) (node (lf 7046897673) (lf 7527091322972686172188) (lf 7046897673) (lf 7046897673)) (node (lf 15503794375) (lf 1107976778201088038) (lf 15503794375) (lf 15503794375)) (node (lf 15638241481) (lf 8560226107782356140102) (lf 15638241481) (lf 15638241481))) (node (node (lf 7527046286980976582794) (lf 819744752043212816) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4362477615) (lf 112163608428616) (lf 4362477615) (lf 4362477615)) (node (lf 14027382927) (lf 7305703361494888349704) (lf 14027382927) (lf 14027382927)) (lf 132507192107217)) (node (node (lf 117108257235091) (lf 918844280247222307) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424633258023) (lf 7527136372163099492404) (lf 65424633258023) (lf 65424633258023)) (node (lf 12618104422856248672278) (lf 6494001592850987663380) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17248985321)) (node (node (lf 990895282651873420) (lf 6641530511643681980440) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559197) (lf 747682759690207244) (lf 12953559197) (lf 12953559197)) (node (lf 140752589668572) (lf 9445525690541763067942) (lf 140752589668572) (lf 140752589668572)) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 3424597) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59927477723149) (lf 9371909845535072895004) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535120437257) (lf 1044936279022436408) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726093) (lf 134155988795496) (lf 15906726093) (lf 15906726093))) (node (node (lf 1187857) (lf 810737553593761820) (lf 1187857) (lf 1187857)) (node (lf 97318524526737) (lf 131955757547606) (lf 97318524526737) (lf 97318524526737)) (node (lf 62128917192781) (lf 114358336749576) (lf 62128917192781) (lf 62128917192781)) (lf 141303419117745)) (node (node (lf 7822230220957683957892) (lf 8264825971336519286800) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653868811560468630) (lf 9371810780636921724982) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 679963) (lf 8781388851895389683734) (lf 679963) (lf 679963)) (lf 140753864851676)) (node (node (lf 319523) (lf 123155503644696) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 828747553117241358) (lf 12953575599) (lf 12953575599)) (node (lf 1925315) (lf 9445804913718660546598) (lf 1925315) (lf 1925315)) (lf 3162391)))) (node (node (node (node (lf 1204363) (lf 3440943) (lf 1204363) (lf 1204363)) (node (lf 100617059360903) (lf 8855401009271242670104) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620231119024) (lf 882790749182656534) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443547813) (lf 9003056039848619868208) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624254603) (lf 3342701) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 117659421818926) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 16375832692) (lf 13758980235) (lf 13758980235)) (lf 17114718443)) (node (node (lf 97316511015049) (lf 15033720928) (lf 97316511015049) (lf 97316511015049)) (node (lf 8929043885775664726162) (lf 7527172396562072010796) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16174948497) (lf 6789149493632830849036) (lf 16174948497) (lf 16174948497)) (lf 2007269)) (node (node (lf 13745439023113) (lf 117657408552976) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622745) (lf 8855392028460266979400) (lf 12416622745) (lf 12416622745)) (node (lf 6241755165) (lf 8707691955289546227748) (lf 6241755165) (lf 6241755165)) (lf 70927023743041))) (node (node (node (lf 10000343173) (lf 3522875) (lf 10000343173) (lf 10000343173)) (node (lf 3825524745) (lf 7084324429206577840156) (lf 3825524745) (lf 3825524745)) (node (lf 125908377215173) (lf 1107975678689460260) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911047) (lf 108864805060676) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321394720901) (lf 3408255) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403384938639) (lf 116560447045686) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114897932) (lf 8560027915313891016712) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 62129722695761)) (node (node (lf 12013707411) (lf 864786796906020910) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 8265006131814288850990) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544200348022960848916) (lf 127552879132686) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 16577781943)) (node (node (lf 237595) (lf 9371756716550672252944) (lf 237595) (lf 237595)) (node (lf 1466539) (lf 10402988040) (lf 1466539) (lf 1466539)) (node (lf 1843423) (lf 135250937036836) (lf 1843423) (lf 1843423)) (lf 17248821441))) (node (node (node (lf 4764917767) (lf 3342663) (lf 4764917767) (lf 4764917767)) (node (lf 3154485291) (lf 7822284264148849655836) (lf 3154485291) (lf 3154485291)) (node (lf 15503909063) (lf 891809493645049904) (lf 15503909063) (lf 15503909063)) (node (lf 16040960235) (lf 127557308317776) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961448974183116652550) (lf 1080971122617221136) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 62125695688721) (lf 131954818023496) (lf 62125695688721) (lf 62125695688721)) (node (lf 14966907023) (lf 9002803816279254106120) (lf 14966907023) (lf 14966907023)) (lf 132507192074417)) (node (node (lf 99516339658901) (lf 1008922875703066708) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123407855638) (lf 9371810779537410097204) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951430) (lf 8781442893991406600212) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 140753999134952)) (node (node (lf 6509797401) (lf 8264843990133075312664) (lf 6509797401) (lf 6509797401)) (node (lf 1548469) (lf 891797947766325260) (lf 1548469) (lf 1548469)) (node (lf 843877) (lf 8560118003799113007142) (lf 843877) (lf 843877)) (lf 3227913))) (node (node (node (lf 84122371432583) (lf 3424599) (lf 84122371432583) (lf 84122371432583)) (node (lf 90673421238059478307651596) (lf 98967589650476) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 110514274869385) (lf 936856485035114564) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175177901) (lf 134156391448686) (lf 16175177901) (lf 16175177901))) (node (node (lf 44531361898509) (lf 954870333855924252) (lf 44531361898509) (lf 44531361898509)) (node (lf 132503030849681) (lf 139654083887216) (lf 132503030849681) (lf 132503030849681)) (node (lf 62127843385361) (lf 129751499767816) (lf 62127843385361) (lf 62127843385361)) (lf 9445818464106941382832)) (node (node (lf 47832447000599) (lf 6346382602065745772560) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772813337) (lf 9371954895824997842998) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810643) (lf 6789149506826970382372) (lf 1810643) (lf 1810643)) (lf 134156258083004)) (node (node (lf 1466531) (lf 7527046284777389129752) (lf 1466531) (lf 1466531)) (node (lf 17114325167) (lf 1071941932995690510) (lf 17114325167) (lf 17114325167)) (node (lf 8929278100447367282850) (lf 101166881374256) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391773))))) (node (node (node (node (node (lf 155659) (lf 3326245) (lf 155659) (lf 155659)) (node (lf 88255274414894044026257412) (lf 8855247886883911794712) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8657575993) (lf 891797948303196180) (lf 8657575993) (lf 8657575993)) (node (lf 7315693637) (lf 107763951239216) (lf 7315693637) (lf 7315693637))) (node (node (lf 110511187370117) (lf 3408225) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304007577765) (lf 116559775957036) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455598217) (lf 1153029267149291588) (lf 114912455598217) (lf 114912455598217)) (lf 1957999)) (node (node (lf 44533509398543) (lf 11678277678) (lf 44533509398543) (lf 44533509398543)) (node (lf 1080969475564880044) (lf 7379508371979579588652) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12396716473473078722576) (lf 6051171644292049518604) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 16577880275)) (node (node (lf 118207768879251) (lf 8264843985735028801552) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953542169) (lf 7822338327135587500096) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826971) (lf 9445480653445977653284) (lf 1826971) (lf 1826971)) (lf 115457138711704186097745982))) (node (node (node (lf 7158066364012550996100) (lf 3473717) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981531652258) (lf 98966515908636) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1614019) (lf 1107970730551590934) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 9076680890955053170744) (lf 7047274567) (lf 7047274567))) (node (node (lf 42333143965709) (lf 3408241) (lf 42333143965709) (lf 42333143965709)) (node (lf 91276186993368266130636814) (lf 105565196386356) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535388921869) (lf 1071986464089030764) (lf 44535388921869) (lf 44535388921869)) (lf 16040911023)) (node (node (lf 114910844559501) (lf 17047249022) (lf 114910844559501) (lf 114910844559501)) (node (lf 31339638464533) (lf 8855355984270085161004) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353681) (lf 8707745985290935238668) (lf 132506252353681) (lf 132506252353681)) (lf 16443547829)) (node (node (lf 31337759285257) (lf 7527046280379342618640) (lf 31337759285257) (lf 31337759285257)) (node (lf 516147) (lf 9372026971011221946454) (lf 516147) (lf 516147)) (node (lf 14832804045) (lf 107763145932836) (lf 14832804045) (lf 14832804045)) (lf 17249067249))) (node (node (node (lf 13221601413) (lf 3506497) (lf 13221601413) (lf 13221601413)) (node (lf 7046832165) (lf 9371729701549977747484) (lf 7046832165) (lf 7046832165)) (node (lf 8412634141899923931268) (lf 891803996086911014) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266164902) (lf 127556503011396) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552868493) (lf 3211649) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715618958) (lf 109964048269376) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898132676) (lf 7674593206973476683784) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 62129454063665)) (node (node (lf 29139004497941) (lf 864791194952532022) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 8855392014166615818286) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 990909030104334484) (lf 6125057704176870785044) (lf 990909030104334484) (lf 990909030104334484)) (lf 9372058511608756486326)) (node (node (lf 1946329101) (lf 8265006115321614434320) (lf 1946329101) (lf 1946329101)) (node (lf 4362575917) (lf 1107970729612066824) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 9445804912619148918820) (lf 1843297) (lf 1843297)) (lf 3195139))) (node (node (node (lf 13355786375) (lf 3490125) (lf 13355786375) (lf 13355786375)) (node (lf 15772016811) (lf 8855337961075482624028) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453701) (lf 1071953478740197424) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 8707908152260916215888) (lf 1941613) (lf 1941613))) (node (node (lf 9731956875) (lf 819744752580083736) (lf 9731956875) (lf 9731956875)) (node (lf 62126769446957) (lf 131955086458956) (lf 62126769446957) (lf 62126769446957)) (node (lf 1071978771065159822) (lf 9445561702846107680776) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 132507057856689)) (node (node (lf 99516339626117) (lf 1144046259834699888) (lf 99516339626117) (lf 99516339626117)) (node (lf 100617327796375) (lf 8265060178308352278580) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 140747421515796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140753864818872)) (node (node (lf 6509764625) (lf 98966247473176) (lf 6509764625) (lf 6509764625)) (node (lf 4362592311) (lf 1071941932861472780) (lf 4362592311) (lf 4362592311)) (node (lf 1876163) (lf 108862791794726) (lf 1876163) (lf 1876163)) (lf 3260685)))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 1204357) (lf 1204357)) (node (lf 1026919682631049378) (lf 7527136356769936703512) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 141300197744817) (lf 1071941933398343700) (lf 141300197744817) (lf 141300197744817)) (node (lf 16443580645) (lf 108863462883376) (lf 16443580645) (lf 16443580645))) (node (node (lf 900803497552822404) (lf 3539297) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130304812884109) (lf 139649520484396) (lf 130304812884109) (lf 130304812884109)) (node (lf 936859236700815496) (lf 1044949473161969744) (lf 936859236700815496) (lf 936859236700815496)) (lf 132507192090799)) (node (node (lf 5435957261) (lf 12886237248) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 7527091331768779194412) (lf 1466419) (lf 1466419)) (node (lf 16174948557) (lf 6493992581253686394892) (lf 16174948557) (lf 16174948557)) (lf 2007157)) (node (node (lf 819738705199775878) (lf 95667175669776) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101717107974297) (lf 8265096213702441074752) (lf 101717107974297) (lf 101717107974297)) (node (lf 999920077649821850) (lf 8560081973902582349860) (lf 999920077649821850) (lf 999920077649821850)) (lf 1153061708850118878))) (node (node (node (lf 4630585349) (lf 3408183) (lf 4630585349) (lf 4630585349)) (node (lf 3288653861) (lf 112160655638556) (lf 3288653861) (lf 3288653861)) (node (lf 1613893) (lf 828752499644497956) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 127555697705016) (lf 7986798663) (lf 7986798663))) (node (node (lf 81000833945388945089052676) (lf 3252619) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91277957943850287122137102) (lf 117659824472116) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535388872717) (lf 6051207670890045292552) (lf 44535388872717) (lf 44535388872717)) (lf 70926084202605)) (node (node (lf 7674638247921714299016) (lf 918828887084204067) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 93089501971846011145191444) (lf 8855446056262632734764) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309199059) (lf 9445669791436188024844) (lf 16309199059) (lf 16309199059)) (lf 17114783987)) (node (node (lf 101715094462601) (lf 8855211853688846254096) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564861) (lf 738675560167014408) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 8707755005684329529380) (lf 14832738461) (lf 14832738461)) (lf 141304358904001))) (node (node (node (lf 1006706695) (lf 3195205) (lf 1006706695) (lf 1006706695)) (node (lf 3825606665) (lf 8264952078723155656732) (lf 3825606665) (lf 3825606665)) (node (lf 12027736542807803314182) (lf 1044926383417786406) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16175145191) (lf 140750642741316) (lf 16175145191) (lf 16175145191))) (node (node (lf 6346382602072256233604) (lf 774698305241579536) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416622125) (lf 123158187999296) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854107422429315212) (lf 9445480638052814864392) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 111225898279994892218925104)) (node (node (lf 83418980840614172431630340) (lf 954868685058244672) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1499191) (lf 8264961099116549947444) (lf 1499191) (lf 1499191)) (node (lf 1098999269653250196) (lf 90169885884436) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 17249001705)) (node (node (lf 846763051944411276) (lf 8855355968876922372112) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094009373) (lf 698140415009931276) (lf 4094009373) (lf 4094009373)) (node (lf 12987084341976450695248) (lf 8560081975002093977638) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3350935))) (node (node (node (lf 11208417415) (lf 3342673) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416805) (lf 9371900838335818137628) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120453641) (lf 891813891691561016) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175177963) (lf 9445795929609149972560) (lf 16175177963) (lf 16175177963))) (node (node (lf 11745222795) (lf 13087506460) (lf 11745222795) (lf 11745222795)) (node (lf 7583703057) (lf 131955623329876) (lf 7583703057) (lf 7583703057)) (node (lf 53331750395977) (lf 7674737322161552801800) (lf 53331750395977) (lf 53331750395977)) (lf 141303419314385)) (node (node (lf 7822122132367603810436) (lf 7084234350616960499728) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653869361651925142) (lf 8855446060660679245876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007711) (lf 7305649325995941199894) (lf 1007711) (lf 1007711)) (lf 17248919741)) (node (node (lf 1297089471120080912) (lf 112160387203096) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 8523341879) (lf 738675560569667598) (lf 8523341879) (lf 8523341879)) (node (lf 1892547) (lf 130853024677926) (lf 1892547) (lf 1892547)) (lf 3260687)))) (node (node (node (node (lf 1204359) (lf 3506477) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 9371810764144247308312) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595545776) (lf 747680009770287126) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906676933) (lf 127555160834096) (lf 15906676933) (lf 15906676933))) (node (node (lf 1006739467) (lf 3342697) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486540) (lf 109962840309806) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1044949476249731208) (lf 15570526312) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 17114734831)) (node (node (lf 79724190736521) (lf 13422362691) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308936883) (lf 7822284272944942678060) (lf 16308936883) (lf 16308936883)) (node (lf 14027399313) (lf 8560027917512914272268) (lf 14027399313) (lf 14027399313)) (lf 16443662517)) (node (node (lf 963870385950048390) (lf 109960827043856) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12416639129) (lf 8855446067257749012544) (lf 12416639129) (lf 12416639129)) (node (lf 6510321693) (lf 7305739405685070168100) (lf 6510321693) (lf 6510321693)) (lf 1148553160883421374))) (node (node (node (lf 4630683653) (lf 3440955) (lf 4630683653) (lf 4630683653)) (node (lf 3825606695) (lf 131951865233436) (lf 3825606695) (lf 3825606695)) (node (lf 97926681115941660810297348) (lf 1044925283906158628) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 8781713129760258621496) (lf 15638257863) (lf 15638257863))) (node (node (lf 112709673787531) (lf 3416479) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403519221903) (lf 105565330604086) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344237589254090412032012) (lf 6493992579054663139336) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 70926084202545)) (node (node (lf 1204243) (lf 1008900885470511148) (lf 1204243) (lf 1204243)) (node (lf 134702322573461) (lf 8264961095818015064110) (lf 134702322573461) (lf 134702322573461)) (node (lf 8929188018558074372242) (lf 90169483231246) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 17114783959)) (node (node (lf 101165338640532) (lf 8855220860888101011472) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564851) (lf 882790748243132424) (lf 1564851) (lf 1564851)) (node (lf 8523620447) (lf 129753378816036) (lf 8523620447) (lf 8523620447)) (lf 2105537))) (node (node (node (lf 1543626759) (lf 3211591) (lf 1543626759) (lf 1543626759)) (node (lf 10920940896786848202788) (lf 8264961085922410414108) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 13490512007) (lf 1153012774474874918) (lf 13490512007) (lf 13490512007)) (node (lf 16175145161) (lf 127556637229126) (lf 16175145161) (lf 16175145161))) (node (node (lf 7527046286980775231620) (lf 864780748316999696) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719377) (lf 116561655005256) (lf 3288719377) (lf 3288719377)) (node (lf 16040845521) (lf 7674638242969750470664) (lf 16040845521) (lf 16040845521)) (lf 132507192107185)) (node (node (lf 99516339626131) (lf 918844288233209928) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633159703) (lf 7822284277342989189172) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 91269397528596) (lf 135804116164807) (lf 135804116164807)) (lf 17248985273)) (node (node (lf 8117414155484147122316) (lf 7084252369413516525592) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581245) (lf 792718755963994124) (lf 1581245) (lf 1581245)) (node (lf 1153045214564942032) (lf 7231952430489609371686) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3547567))) (node (node (node (lf 1122313) (lf 3473749) (lf 1122313) (lf 1122313)) (node (lf 90671650296583557193433100) (lf 9371954881531346681884) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729259970569) (lf 1071957876786708536) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726061) (lf 140753058660456) (lf 15906726061) (lf 15906726061))) (node (node (lf 9346855575561) (lf 864780749122306076) (lf 9346855575561) (lf 9346855575561)) (node (lf 132503030849709) (lf 139652339056726) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750395921) (lf 8560226073697495678984) (lf 53331750395921) (lf 53331750395921)) (lf 9445818464107210014928)) (node (node (lf 7822230220957885309060) (lf 8855121781696298680336) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515577) (lf 9371846809433940754486) (lf 1515577) (lf 1515577)) (node (lf 1007691) (lf 127553416003606) (lf 1007691) (lf 1007691)) (lf 140753864851644)) (node (node (lf 1351843) (lf 131951596797976) (lf 1351843) (lf 1351843)) (node (lf 17114341567) (lf 882790748645785614) (lf 17114341567) (lf 17114341567)) (node (lf 1925283) (lf 7231952435987167510576) (lf 1925283) (lf 1925283)) (lf 3277079)))) (node (node (node (node (lf 1335435) (lf 3457327) (lf 1335435) (lf 1335435)) (node (lf 127005875364007) (lf 9371909843336049639448) (lf 127005875364007) (lf 127005875364007)) (node (lf 1153027620096901296) (lf 891797948437413910) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15369543845) (lf 9445777897618454413360) (lf 15369543845) (lf 15369543845))) (node (node (lf 7453250302387237781643) (lf 3162479) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 123156980039726) (lf 26941189316623) (lf 26941189316623)) (node (lf 1925323) (lf 16510050422) (lf 1925323) (lf 1925323)) (lf 140203773485231)) (node (node (lf 114908697059465) (lf 15033983072) (lf 114908697059465) (lf 114908697059465)) (node (lf 1482805) (lf 8265042159511796252716) (lf 1482805) (lf 1482805)) (node (lf 114912724066449) (lf 6789194529629104635916) (lf 114912724066449) (lf 114912724066449)) (lf 2007253)) (node (node (lf 1677910025) (lf 123154966773776) (lf 1677910025) (lf 1677910025)) (node (lf 12953526425) (lf 9371954905720602493000) (lf 12953526425) (lf 12953526425)) (node (lf 15101305045) (lf 8781478931584518651940) (lf 15101305045) (lf 15101305045)) (lf 70927023611969))) (node (node (node (lf 11074084997) (lf 3350935) (lf 11074084997) (lf 11074084997)) (node (lf 7046897703) (lf 7527046286976412385308) (lf 7046897703) (lf 7046897703)) (node (lf 125908377247941) (lf 792724804284579878) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 114362363281476) (lf 16040911015) (lf 16040911015))) (node (node (lf 95117487743109) (lf 3441023) (lf 95117487743109) (lf 95117487743109)) (node (lf 7010555477762724118670) (lf 117659958689846) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323589) (lf 9002749773083725561864) (lf 130306155323589) (lf 130306155323589)) (lf 70926084186193)) (node (node (lf 14161191059) (lf 1008901984982138926) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 8855301942174068244526) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262509879316) (lf 130851414065166) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16577650871)) (node (node (lf 1286299) (lf 7084369458605781860368) (lf 1286299) (lf 1286299)) (node (lf 1466523) (lf 1044920334828765192) (lf 1466523) (lf 1466523)) (node (lf 17114603743) (lf 140748495257636) (lf 17114603743) (lf 17114603743)) (lf 17248952545))) (node (node (node (lf 4765048839) (lf 3375437) (lf 4765048839) (lf 4765048839)) (node (lf 11745468587) (lf 8265006121918684200988) (lf 11745468587) (lf 11745468587)) (node (lf 14430036103) (lf 936845489918836784) (lf 14430036103) (lf 14430036103)) (node (lf 15906726091) (lf 129756331606096) (lf 15906726091) (lf 15906726091))) (node (node (lf 1215980696489771014) (lf 1144003925214478352) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 4362477613) (lf 139651399532616) (lf 4362477613) (lf 4362477613)) (node (lf 16040648847) (lf 9445525674049088651272) (lf 16040648847) (lf 16040648847)) (lf 141303419363537)) (node (node (lf 117108525703317) (lf 1080980469741125716) (lf 117108525703317) (lf 117108525703317)) (node (lf 101717107957927) (lf 7527172400960118521908) (lf 101717107957927) (lf 101717107957927)) (node (lf 999917328870719638) (lf 9445525680646158417940) (lf 999917328870719638) (lf 999917328870719638)) (lf 1153056760913526968)) (node (node (lf 4362313745) (lf 8855139800492854706200) (lf 4362313745) (lf 4362313745)) (node (lf 12684992669) (lf 936833944040112140) (lf 12684992669) (lf 12684992669)) (node (lf 843811) (lf 8707691956389057855526) (lf 843811) (lf 843811)) (lf 3326217))) (node (node (node (lf 110510650499207) (lf 3359067) (lf 110510650499207) (lf 110510650499207)) (node (lf 90673421238057828838834188) (lf 100067101294636) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128107132035271) (lf 13154607172) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676941) (lf 135255903092846) (lf 15906676941) (lf 15906676941))) (node (node (lf 1140973577) (lf 1008895937198424092) (lf 1140973577) (lf 1140973577)) (node (lf 106114751766673) (lf 7527055302971760164908) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192721) (lf 130851011411976) (lf 62128917192721) (lf 62128917192721)) (lf 9445818463007429755056)) (node (node (lf 10256632912558071889926) (lf 6715317483540607893520) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4362543159) (lf 7527172407557188288576) (lf 4362543159) (lf 4362543159)) (node (lf 1810635) (lf 7305658340891777351716) (lf 1810635) (lf 1810635)) (lf 2089087)) (node (node (lf 1351717) (lf 8855211858086892765208) (lf 1351717) (lf 1351717)) (node (lf 1144019871287656622) (lf 738675560972320788) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1876069) (lf 8560118009296671146032) (lf 1876069) (lf 1876069)) (lf 3440925))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 9371756720948718764056) (lf 99517413499013) (lf 99517413499013)) (node (lf 96718788228421268288241712) (lf 936833944576983060) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315693605) (lf 8560172052492199690288) (lf 7315693605) (lf 7315693605))) (node (node (lf 110511187435657) (lf 3473761) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915728511117) (lf 117659287601196) (lf 103915728511117) (lf 103915728511117)) (node (lf 128106595131529) (lf 13288824902) (lf 128106595131529) (lf 128106595131529)) (lf 69826572574767)) (node (node (lf 1140957193) (lf 13087653934) (lf 1140957193) (lf 1140957193)) (node (lf 1080961229026328720) (lf 7527082324569524437036) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 101553901350691461164236816) (lf 6051198665889813790732) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 16577880243)) (node (node (lf 100615582834823) (lf 8855139796094808195088) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825639449) (lf 8265060184905422045248) (lf 3825639449) (lf 3825639449)) (node (lf 1728715) (lf 6789194542823244169252) (lf 1728715) (lf 1728715)) (lf 115457101795695841518534718))) (node (node (node (lf 1089541) (lf 3506485) (lf 1089541) (lf 1089541)) (node (lf 1035923583015338118) (lf 100066027552796) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1630403) (lf 747687708499165220) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 108863999754296) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217707533) (lf 3457393) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943850287122169894) (lf 109963242962996) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 42336231399437) (lf 76974940848136) (lf 42336231399437) (lf 42336231399437)) (lf 17114718383)) (node (node (lf 114910844559497) (lf 783720904101576748) (lf 114910844559497) (lf 114910844559497)) (node (lf 64325255864357) (lf 8265096202707324796972) (lf 64325255864357) (lf 64325255864357)) (node (lf 8855446076609772716176) (lf 108861046964236) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 16443416757)) (node (node (lf 3825410057) (lf 7822194185559232315408) (lf 3825410057) (lf 3825410057)) (node (lf 516139) (lf 698134917183275016) (lf 516139) (lf 516139)) (node (lf 1810645) (lf 8560172045895129923620) (lf 1810645) (lf 1810645)) (lf 17249067201))) (node (node (node (lf 11074183301) (lf 3522881) (lf 11074183301) (lf 11074183301)) (node (lf 3825508361) (lf 7084360458003596869660) (lf 3825508361) (lf 3825508361)) (node (lf 8412670170696942895236) (lf 936839992360697894) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 129755526299716) (lf 1908841) (lf 1908841))) (node (node (lf 95118293049477) (lf 878287698908119056) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959233624260750) (lf 112163071557696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8117504253868195217548) (lf 91268592222216) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 70926083956785)) (node (node (lf 46731190542357) (lf 1008906383028650038) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002839869819446395028) (lf 8855401021365870575662) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653364884) (lf 6493992585651732906004) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 17249001717)) (node (node (lf 85837127663780156267462668) (lf 8855301925681393827856) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575901) (lf 1153006725885853704) (lf 4362575901) (lf 4362575901)) (node (lf 6510321745) (lf 6789194543922755797030) (lf 6510321745) (lf 6510321745)) (lf 3219847))) (node (node (node (lf 10134610055) (lf 3178833) (lf 10134610055) (lf 10134610055)) (node (lf 8633859947400709554314) (lf 7822338307344378200092) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259987013) (lf 1107982275759226928) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129722466349) (lf 8781695128555888640080) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96216999387271) (lf 864780748853870616) (lf 96216999387271) (lf 96216999387271)) (node (lf 62125695672337) (lf 139651667968076) (lf 62125695672337) (lf 62125695672337)) (node (lf 1071978771065127054) (lf 7674728314962298044424) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 141303419347153)) (node (node (lf 117108525670533) (lf 5756068777307456864272) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968320663) (lf 8855355988668131672116) (lf 135801968320663) (lf 135801968320663)) (node (lf 761931) (lf 6125057705276382412822) (lf 761931) (lf 761931)) (lf 1040507)) (node (node (lf 6510092313) (lf 100065759117336) (lf 6510092313) (lf 6510092313)) (node (lf 4362592303) (lf 1098963530625744908) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 114360350015526) (lf 1876131) (lf 1876131)) (lf 3162383)))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 1335429) (lf 1335429)) (node (lf 1026915284114751620) (lf 7896071238244798824472) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 141300197728433) (lf 1107970730417373204) (lf 141300197728433) (lf 141300197728433)) (node (lf 15638241477) (lf 8560181059691454447664) (lf 15638241477) (lf 15638241477))) (node (node (lf 900803498022609030) (lf 3162467) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 6936768500368374268044) (lf 98967723868206) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560226109437932765320) (lf 1062963871671484496) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 140203907735783)) (node (node (lf 44533509398541) (lf 13087801408) (lf 44533509398541) (lf 44533509398541)) (node (lf 3691421747) (lf 8264961094718503436332) (lf 3691421747) (lf 3691421747)) (node (lf 14027432081) (lf 6789140486433576091660) (lf 14027432081) (lf 14027432081)) (lf 1675403390463279188)) (node (node (lf 963853893275631750) (lf 98965710602256) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416639157) (lf 8855392024062220468288) (lf 12416639157) (lf 12416639157)) (node (lf 1810525) (lf 9002803831672416895012) (lf 1810525) (lf 1810525)) (lf 1153061708850118846))) (node (node (node (lf 1409392645) (lf 3424567) (lf 1409392645) (lf 1409392645)) (node (lf 3825524773) (lf 116558702215196) (lf 3825524773) (lf 3825524773)) (node (lf 46734412161093) (lf 882795697320525860) (lf 46734412161093) (lf 46734412161093)) (node (lf 6912794663) (lf 130854232637496) (lf 6912794663) (lf 6912794663))) (node (node (lf 81000834017446539126980612) (lf 3449251) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318524477583) (lf 123157382692916) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928820162573) (lf 6789077433839769534472) (lf 59928820162573) (lf 59928820162573)) (lf 62129856946225)) (node (node (lf 936845489248256140) (lf 918828892922937388) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 93091568025198314593337380) (lf 9371954890327439704108) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916691) (lf 127552744914956) (lf 14295916691) (lf 14295916691)) (lf 16577880279)) (node (node (lf 101715094446217) (lf 9371720687753653223440) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548467) (lf 747682759421771784) (lf 1548467) (lf 1548467)) (node (lf 1810589) (lf 9076689887159191650340) (lf 1810589) (lf 1810589)) (lf 141304358772929))) (node (node (node (lf 1543577607) (lf 3227973) (lf 1543577607) (lf 1543577607)) (node (lf 7046897713) (lf 8855247889082935050268) (lf 7046897713) (lf 7046897713)) (node (lf 98531217821732469624815622) (lf 1062940781927301158) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257865) (lf 9445777908613570691140) (lf 15638257865) (lf 15638257865))) (node (node (lf 7526974222789667537028) (lf 783715955024183312) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941189365777) (lf 131954281152576) (lf 26941189365777) (lf 26941189365777)) (node (lf 8707854109071898083468) (lf 6789194527430081380360) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 132507192107241)) (node (node (lf 86321931657363) (lf 1008911880586788928) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772698647) (lf 8855256909476329340980) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 8560027921910960783380) (lf 1761367) (lf 1761367)) (lf 17249001657)) (node (node (lf 990878240020267148) (lf 85772107743256) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559221) (lf 738675560435449868) (lf 12953559221) (lf 12953559221)) (node (lf 1153045214564942032) (lf 8781442903887011250214) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3449251))) (node (node (node (lf 13355901063) (lf 3375445) (lf 13355901063) (lf 13355901063)) (node (lf 59926672416781) (lf 8265105201110486532124) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259986953) (lf 936849887965347896) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057873101) (lf 129757942218856) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 11745222791) (lf 774708756574732316) (lf 11745222791) (lf 11745222791)) (node (lf 62126769446929) (lf 139652204838996) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843418185) (lf 108860778528776) (lf 62127843418185) (lf 62127843418185)) (lf 141303419314353)) (node (node (lf 7822230220957885309074) (lf 7526956208386795044880) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076626847213796245654) (lf 9372026952319524274228) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778267) (lf 90170020102166) (lf 778267) (lf 778267)) (lf 16443613405)) (node (node (lf 1297089473536000016) (lf 116558433779736) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 8523341871) (lf 747682759824424974) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 140748629475366) (lf 1892515) (lf 1892515)) (lf 3326223)))) (node (node (node (node (lf 1335431) (lf 3359023) (lf 1335431) (lf 1335431)) (node (lf 3691372583) (lf 7822338305145354944536) (lf 3691372583) (lf 3691372583)) (node (lf 1153027620231151800) (lf 792718756635082774) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676901) (lf 129754184122416) (lf 15906676901) (lf 15906676901))) (node (node (lf 9597722763) (lf 3178861) (lf 9597722763) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 112161863598126) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679563) (lf 15838961772) (lf 1679563) (lf 1679563)) (lf 140203907735727)) (node (node (lf 97316511015053) (lf 13423370312) (lf 97316511015053) (lf 97316511015053)) (node (lf 12282388627) (lf 8265006130714777223212) (lf 12282388627) (lf 12282388627)) (node (lf 16175079633) (lf 8707601870102859120652) (lf 16175079633) (lf 16175079633)) (lf 16443662549)) (node (node (lf 1253401) (lf 112159850332176) (lf 1253401) (lf 1253401)) (node (lf 106115288703129) (lf 9371954901322555981888) (lf 106115288703129) (lf 106115288703129)) (node (lf 6241820749) (lf 101166076067876) (lf 6241820749) (lf 6241820749)) (lf 2105473))) (node (node (node (lf 4630814725) (lf 3473723) (lf 4630814725) (lf 4630814725)) (node (lf 3288653833) (lf 139648446742556) (lf 3288653833) (lf 3288653833)) (node (lf 97926681115943859833552900) (lf 1062939682415673380) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 9445804923614265196600) (lf 15638257831) (lf 15638257831))) (node (node (lf 95118293049483) (lf 3359103) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403384971431) (lf 109963377180726) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827885064449117683724) (lf 6789140484234552836104) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 62129856716849)) (node (node (lf 1543675923) (lf 1080958479508570156) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447589) (lf 7379562416274619760686) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 8560027918612425900046) (lf 1744981) (lf 1744981)) (lf 17114783927)) (node (node (lf 101165338640520) (lf 7084360451406527102992) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564843) (lf 891797947497889800) (lf 1564843) (lf 1564843)) (node (lf 8523604055) (lf 130852890460196) (lf 8523604055) (lf 8523604055)) (lf 17248952545))) (node (node (node (lf 2617368583) (lf 3227975) (lf 2617368583) (lf 2617368583)) (node (lf 10920940896786848202760) (lf 9371765730346996776988) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 127008023060679) (lf 828759098861748272) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080992019110461640) (lf 130855172161606) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7527046286980976582788) (lf 918841536031588368) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 7583703087) (lf 117661166649416) (lf 7583703087) (lf 7583703087)) (node (lf 16040730767) (lf 96766150443016) (lf 16040730767) (lf 16040730767)) (lf 141303419363561)) (node (node (lf 117108525670547) (lf 1008918479804039244) (lf 117108525670547) (lf 117108525670547)) (node (lf 93694038668630720082395158) (lf 8265006135112823734324) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804653068487) (lf 6789194534027151147028) (lf 135804653068487) (lf 135804653068487)) (lf 16443580601)) (node (node (lf 1946361873) (lf 7379400274593406222360) (lf 1946361873) (lf 1946361873)) (node (lf 12685058221) (lf 828747552983023628) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668560) (lf 7674674288259443916838) (lf 140752589668560) (lf 140752589668560)) (lf 3178761))) (node (node (node (lf 1677860873) (lf 3490133) (lf 1677860873) (lf 1677860873)) (node (lf 90673421238059478307651620) (lf 9372026939125384740892) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729796874249) (lf 1107986673805738040) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175177957) (lf 130857722298476) (lf 16175177957) (lf 16175177957))) (node (node (lf 1140973581) (lf 878307490923020316) (lf 1140973581) (lf 1140973581)) (node (lf 106114751783057) (lf 131956428636256) (lf 106114751783057) (lf 106114751783057)) (node (lf 62127843418129) (lf 9445669789237164769288) (lf 62127843418129) (lf 62127843418129)) (lf 8892402629997261095088)) (node (node (lf 1237015) (lf 9371630615761105649680) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 8265060179407863906358) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608356753915930) (lf 140747555733526) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 140753864720572)) (node (node (lf 1368227) (lf 139648178307096) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 10403037198) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 7305739412282139934768) (lf 1990851) (lf 1990851)) (lf 3326231)))) (node (node (node (node (lf 1597579) (lf 3375413) (lf 1597579) (lf 1597579)) (node (lf 127005338427527) (lf 9372026936926361485336) (lf 127005338427527) (lf 127005338427527)) (node (lf 1597507) (lf 10403102742) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 9445795912016963928112) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 61026184060967) (lf 131953073193006) (lf 61026184060967) (lf 61026184060967)) (node (lf 1663115) (lf 17181139072) (lf 1663115) (lf 1663115)) (lf 16040943791)) (node (node (lf 114910844559503) (lf 16107462768) (lf 114910844559503) (lf 114910844559503)) (node (lf 31339638579237) (lf 8855337969871575646252) (lf 31339638579237) (lf 31339638579237)) (node (lf 132505178579089) (lf 96766418878476) (lf 132505178579089) (lf 132505178579089)) (lf 2007221)) (node (node (lf 3825410071) (lf 131951059927056) (lf 3825410071) (lf 3825410071)) (node (lf 864792845495992472) (lf 8265096220299510841420) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101305037) (lf 9076626836764408348708) (lf 15101305037) (lf 15101305037)) (lf 70926084087873))) (node (node (node (lf 13221568645) (lf 3375425) (lf 13221568645) (lf 13221568645)) (node (lf 7046750217) (lf 7822194192156302082076) (lf 7046750217) (lf 7046750217)) (node (lf 117111747289221) (lf 792724802137096230) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781959) (lf 8560226106682844512324) (lf 16577781959) (lf 16577781959))) (node (node (lf 112709673787525) (lf 3473791) (lf 112709673787525) (lf 112709673787525)) (node (lf 8781505959783715651750) (lf 123157516910646) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724033677) (lf 9445471630853560107016) (lf 114912724033677) (lf 114912724033677)) (lf 70926084186161)) (node (node (lf 7748434236364146507923) (lf 819754099167117364) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 9371810776238875213870) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726246480931749908) (lf 6051207677487115059220) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 140204310421719)) (node (node (lf 1269907) (lf 7527091316375616405520) (lf 1269907) (lf 1269907)) (node (lf 1400987) (lf 1062934733338279944) (lf 1400987) (lf 1400987)) (node (lf 1827031) (lf 8781695104366632828964) (lf 1827031) (lf 1827031)) (lf 17248952513))) (node (node (node (lf 9597689991) (lf 3391821) (lf 9597689991) (lf 9597689991)) (node (lf 11611234443) (lf 8855301932278463594524) (lf 11611234443) (lf 11611234443)) (node (lf 15503777927) (lf 11812429872) (lf 15503777927) (lf 15503777927)) (node (lf 15906726059) (lf 130855843250256) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961448974183116652550) (lf 734172511369134104) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3288702993) (lf 116561923440716) (lf 3288702993) (lf 3288702993)) (node (lf 1071978771065159878) (lf 7674674271766769500168) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 141303419363505)) (node (node (lf 99516071190661) (lf 1080987066810892384) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107859607) (lf 8265042163909842763828) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951382) (lf 101165002326036) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 140753999134904)) (node (node (lf 6509797393) (lf 9371648634557661675544) (lf 6509797393) (lf 6509797393)) (node (lf 1548461) (lf 10403020812) (lf 1548461) (lf 1548461)) (node (lf 106994141370981130044981282) (lf 9445561719338782097446) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178765))) (node (node (node (lf 110511187370119) (lf 3391835) (lf 110511187370119) (lf 110511187370119)) (node (lf 90673421238059478307602444) (lf 105564659515436) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912455614601) (lf 1044942876092203076) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676909) (lf 140753461313646) (lf 15906676909) (lf 15906676909))) (node (node (lf 26939175854089) (lf 1080971123422527516) (lf 26939175854089) (lf 26939175854089)) (node (lf 132504104607917) (lf 7822203208151649861676) (lf 132504104607917) (lf 132504104607917)) (node (lf 12396644407632368042000) (lf 134149546344456) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1990771)) (node (node (lf 10256777027746147745798) (lf 7084252365015470014480) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 35737953558553) (lf 7822320312737077985344) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810587) (lf 91270471270436) (lf 1810587) (lf 1810587)) (lf 70927023792239)) (node (node (lf 3557138469) (lf 9371720692151699734552) (lf 3557138469) (lf 3557138469)) (node (lf 1581121) (lf 747682760227078164) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 9002839867066505691184) (lf 7315726437) (lf 7315726437)) (lf 3473693))))))
set_option maxRecDepth 524288 in
private def p26984 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4ba7b2c0950fd53a762bc857d09c120e630a8f6490030fdc74e42b990020eac44588388453018c0fb8f090c7a0adc15c82289f37018c7a74809907a20227ccc09501b908a6114835d07811fae42b88ad0fd603727cbc1c501593e5624b84ca9f27215c7a280e080b704dc02d4edf8b823b7a764c06301190d9e0fb83671d913e462c385649d8f0d7c0368ec69f1f07dc1b0864104493d3e0fb8f4e90e322d44384f8d8a7210d621084349f1718942264eb983ee3ae27c4c0ed00493ae61af8eb89e9f19047a74f878d4e3b7a7bcc1af1ef1136e26d858c9f0b109c037855908c119be39e8f7c89cf1b6c32b4447892e16320b3c4250c1e00fc22384450b4a07dc1138229011a022c32b816709ce19bc3af85470dc2161c29784cb016a0092337c7530e2617ec346866f0df1139e1b381b489c7138c2c184e6916300340c747e791621f9a7b6c26f0c0a12c47b64f8381d6023a418c8b910620eaa3fbc83d0fed3e06305865b0d9e1a0a7bfc5db08993df60fb8eb8900f201c06f4f7b8e7a0dba2a6c1a9011915262a4857b0a993de601d808c82cf10943078445088e054c0128263016a038c0b34f77884a111a7bac44d1ee7037c7b8cf4510ad3d562d481ce909b2134459805d1ea91fce45887f29ecb10940228f649edf125c2724f6d8cb219aa7b5c2af1da93da62f68f678bde00927b2c4c308893d8e31586889ec318ac2264f5f8b420d2a7aec72d0bf53d6e23c86569eb307dc1144f579e0e01e27aac8550f153d4e00d80d49ea3196c3414f4f86c208a27a6c49d0cc53c1e783884c9e9707240b94f418c6e3b62780c2b11da917c62f886a890b30a2426180d08ac7109c23d8f008ac315842c08562830314ac2af405b8842016c23385511e9221640c0488f884a223a42ccf4110b13d263168551089d0dc631f806508c10dbe1b783b506e13d1e01c81151e3d201e4038f45915a1faa7a1c00d001206327a0c89f0fe90d2e28c8ef4868f0d2c1d783469e7f16fc228855a9e7b16e42e84eb980e23ae279dc15d0b52151a79cc5171e6f16ec2ea4f358b861a543c64ec187f63b020c9c57907f21e420c8c193002a064276bc7371dad3cce0fa804304153cc624b84e09e5f16742e848139152204a796c61d0425033632d86a8812f025c0664f2b87ee0da2794c5e10bc61aa2793c7c10bad3c763cc89f69d270aac3b38e92901f3c744074f25827205c2791c09701e13c862df858c9e3f025c0684f1d916a22ea773c9f503ca2bda424c5790afa137a2eccee91dcd175e2ec85790bad20ee46183ab109220ea78dc35b117a20be457882e9e33109430c84490b5215047434ee793e6075c51941e383c63b9c0f489e89dcf27cc0f1c1e503c62b320e9c1bd03a5275677381e903ca077c4ea4f179e2e078c0ee89ce9e2f27a40eb8a289e2b07040de80ce9e2714b438548ab916622aa788c1f904be00923c5c62f089b108c22642b385661e2c3544f0f8b0a1382786c31107813c2e0fb863d0bf53c2631e8063044d3c1e45987d89e0b214c4334f0384ba0af2439c8af10e53c0601f84468e0b17ec382858c9dff0f9c2034433884210ca429c8b110a53bf62bf858b098d35060d0819d034e350277dc05f00ca138277cc4210c0611c42194ef7892e131a77ac5bb0ba13bce393877681af04e40b640d381a6002c06b4eed8b821d0c3c847178e461c5c2fd45bd87ea16f43d787910c720f542d087790cb605d225dc5bd1dd912de25b856709753bc62c885cc9ddf169c38e877a9ddb1ebc775c3f50f253ba60f281df139d3b9e77389db03ba2842773c1d703c62972772c5ab0ef1107624e85c30d361e4c1db866282eb1ddc3bc87010c2617ea0b7c16f001a05d220dc1f5007a186c19d8210812310741d6841a811f0244004808e8f8f012422147c5800e1f1c3e24ee38e5a1e442c0870a9dc33a2c4414ead85e23ab276fc3fb0f293b7630784409db7184432b4ed983ee0d7c1144ed787f21e3a76ac1f70c6e089a769c31907813b4621281f500960092767c5a50b192276458889c97f72fec2c648818c3a012c222485191022142402c13b07811f363e68804813b070404e4ecd89a613441614ecb80360652764c64104513b1e09c818c9d8b0f740e84167893602720abc16702ae00920b0c15302c200920e8c5a903a13b0e2d285449d6b06f475a4ec18b861a9c3c9422b83ee190c1154ebf87a6106275ec84f0fc722b43f14eb387aa1062414c1bd1d651fc644f87f08fab1f544144ebb9166213275cc64304513ade13b888510f722d440747cf8f9e21ea45bc1bd116d3ad62d68eb387a6074a758c5ab0999032e2d680ca916f16bc45b4eaf909a22cc44948b787c2074a451c8a30d95229e12e82be914722dc45c88a28fa31f444534ead87a2104a755c3971d113aa61dd82c69d4f07e40fd83c09d4b097414a4ea387be1a043bd47fb916a1fea750c841104322d44104e9f885210ac2c645538a52154a74ec3111d3709741eb83c09d3328ac4f58aa71d2f0f640ad8e869d2b07744ca488f8c32111a423c8c3080e1f0e3ea88468bbf1f0c44785de9d273a3c3c24e91830e06da747c8bf103b22a440e48179172205a746c52b0a8d3a2e45c88b69d130f3c20940cb837a032c1ee81d28fa71f4c40041d1837a05740e84e87837a0742742c663077e1632741c49d09bd) (q (ReplayFast.packedGroup 6 0x12846b780550886362c09788391afe36d414e86c10a06172c3ac8dbc8a07038428187ef10d9110e6d88f0506510dc6682803f00ca02320b3cdb11a0a06a402d81671b2e22b46d88f490651059e1b8836f1ade35fc6cb834f033e279a086c3d31d0d016e69a805b1b7e059c08681a91f6201ec09084430c6e3d641ca8da91ade365c6c5840115ae2b142a880911f571d346dd4443821a059c6df8fb1024203cc6d480591afe0d766c5878b053a3e4a02dcd351f5606a40b38dbf00c63ec408681211f663e6c0d781f70072065c27188b90c7a3d641a6835d1ade04fc2218da91a9a36cc6dd805b1b493ece6cb88b31b653eae69a8167021a3eac7d84fa59f4a36ca7d8cdb1020626526dfc065111221fc0868dbf1f5704846d98d7f1f4b08e46c54f019ae2359c11c8d689b7f0194450c0390115059e6d88d0502ce34d23fbc0630115059e3fb88a1035e059a488c1f70049059e08680391b620ca430784451b2e138c798863109ce16140b388ac91431fdc0868039035236c40da83290c1e3ddc22285a511721d5c2a347f7821a20e401c81a91b6201941b8887f111236fc230861f0fee06bc44787608fef065c3fb489f913e36646bd82391b0d1fde6a68d6f1afe04dc6d980551b6a36ec6db86bb0cb20d54151868902fa1fdc45040ad815a34523f5c7eb08991c4e06e89111e8a1f22086cd351b6204347d58d950e263414271899500f604bc7808d7f00ae3e927d7c0630c193eb641b884e9f571c4c0d48db1021a35bc02a8da51b66344c7d3cf9900663e9c68a40ad9d7a02b2682c80700ca21fc6d284711b651c4e3898d3482cf018c0b347139a0a183c3898db1021a365427184e7025e2652682cd051b620434389899500f604bc2718fab0c1a35fa7d5c0571b6204347d2cda91f471e2c42b8f451f3134fe68481c51a7d3e667cc8d129f3f222c0974f7f8c2a3e52447c541111d34160d4806506e236fc23085e1007e111424b84e50b0200fc7bb84450b4a34147bc8f6d8e3a151a6cac06510fd1c4e7b6806300ca005c01f8d950c1e3ddc22285a5084a3dfc27186310cae1b3c26585870cc217ec3898547035e22b46cb4f7f9eda01947a48d949edb3db401f812f01153db66ca887f1e93183c782c4e709c536566d88d9500ca0ca26cacdb11b2a0ca26e0c49b0139368e618858c9b2b00fc0d4846106e222242f08f771a0a3de46bf8d4d1eaa0e546b78d9506aa36ea6caca27038a344a682c1b50a821d824c0c4ad086522c67bf8432835322c46ca80611a0a21fc0d4803b007226046d84d9580c2341443f81a9007e201c6d84d059a0a22c603088b1035122d645a8d949afb36ac6be82391b1134166d18db10352003401f80391a0a00ec4c0c081021a3a740e789811a2607146a64da3835200340308da29a0b01846828da39112063c0d687f18fe2365a682cd051b5611c46d14da79b4e1e2a6dfc63b08c1369e7828504835306a40308fa31b2d34de36286b71b7d34562568ef89a0b11ac2328da69493185422248b98b02161c27048b59b12093c6d548b3849e362a457c0b100490436081810d1a090ca66d4846b1b6506a60308db10116023407981a9065204bc45681f706ce2224271863d044e3d6414d86990306110c4038d351b52362c6dd80590c5a113442b8f4501be024c01285e50cae093c6d944439d3a109401280b5093e111422184e10c3216042a348ad9afe08d46c5489f913e08f41278d7891533bd42dd8fa0913f363411a8d808653018419488891117138c306c2b106a318f4113432980c2022c090808d03520dd46d8835109c63a740e787f109ce183c3068347100e35346898db9038a0ca452448079b5211946d247f19afe08f46d9435181e6112c230887f0c3e18ec1a8823d1afd0d4669b8d811a2a0d446df8057012a0a8c4038218800f1fc400348898c86118243fc63508c10d466c08dab06a23e146e0487d80723e9243bc05f1f3d139e31884e68b7b1abc7b644bb88463d22159c6df056510c62de84ba840b07c410241c78376071a210c421086110de2108436843307cc10c444f8846113a3c0c7670f011e1e3b387868f071d9c3c147858ece1e12435c88b111121964458876907b222c43247ef907a1fba3eec83d0fb9218e4548862904722bc411480b915e202a41ac8b510691f2e45a87ca90bf22d442f4577917215da415c8b91055200e44f8802906f22b443547e191661f822bbc87d0aed20d643f8576875720d41d54833906e0eaa3e5c8330755001e3e580068f931f240034f55837a3d527b0c0591ec10dc621383709e5b07d47964f0983ee3c223c5c05d0f151f1e21287c69d5b0fcc7564edd884a3b7276cc06d1db13b6e31b8eda827f06fc09f426783f2099a113c1f7044d08960fb8224839b06f40e641cf837a073a0eac1bd03a9084e0fa8212842307d4108420d83ea0832107c1f5041d088e0fb8222888710942214449884a1122230c42708c10c6e0fd831a8a6b10ac29a420b83ea082a222c42508891106212844086cf01b41b34f878b863e1a7c2c63f1f093d060368f409ed701a47b54eed87f23bb2115c0710455220621288809d4716ac7514fa9804a17b41134fa78fce212a7d2c12101113e8e0d6808c8533018c0fb82af044d0a4e14983b105313e862be84e48feb1fd444f87ec9f3f046c0444f9d81d6) (ReplayFast.packedGroup 6 0x2a46b5c14b038d359e43187fe9a97186c1064d3f8182074a68ac5470a86344e0248a4887170fc41c58e889a23011c1054d0b8c220832684c20d0416178400482269a0f0fc41c884169a0b18444c0c03d041d245645a84810316023245ac4811b2922ce3078f5a839701040b981bd03961632456c13b0635213627b884c91531b6432b44358a7210d215dc0690575222e418880d04f5213642684328c3b18744454859808e2162381c703063522560208f4a9127187402586c09123011c30d833f0421223e30e804b0891222e0258f7689b7012444744d989b2136a436c8370fb52166308885586720842404c4830cad126624c86628fe318d432b47ef824a1bc418546c380e21b0a3f5c47908891f9e32182268fcb186c10847df8af2157a3e4c1631d191db60c2813e8e2700f403186c283d7184410740ab8a563c82018c09504d600c402a81c501561f7c3f287e71006036c16981ea8d8718dc30886c19eb2089c1088801041d1aee3f187c88d67122437886568cbf18741074623807a082a310c5bf1edd15060328481011513fe01f84870115133e0ad83d90b5a3a1a264c4c90afa133a1a8c64301d6089a15dc2bb06a1110e38885fa86cb0e442094001800234d21aec0950c5a3dd215bc3c10502197c35d4229806612b40564219902620ca056c50110d2219c75d88531161024e02c8f6105423dca02dc2650bf5015e2c0858709c900066d8810300ae024c7cd800100b2018c02d8463015a18dc7a08dbb044e35bc14d8218815b015c0008063015a016a10cc0e11ee212ea082c5850b161382056c0591b62118c6d98625089a215c41b80ad1b7a1b0c27f40ad9b62189402c844d10a6224410c8db50896222c6c586c50c9618043b58db8812736c408180011b62112c02b806300b6118c04986371b2e089c08280ad1b16100427182291b7a175c04886c70d322e52114c637044e0adc7ac83f7053630cc02c874d1b7618b422688571e8a20dc07085051ade1b041b286b31b6902b622580ac820b015c03180930c6e089c14d805b000201646d884631f26172c6de8059089a18b47d540939b6600040498056815b018c44540938896018c6cb888b116500162a084488003016c056862106ba110c6188db10d8a180c082805700c6118c3898f9b1b5e188c325889311223aec3f387f302ce344401c84e30c7a3c241148f5905360d341af8d6d00aa036c0498001000a3be40be84a1095606646d68d4b051a072406a47138c8e0b2445a46bb8132099a221cdb100ae016c32186c50c0604140318463049e365c75c8f9b1ade089c6dd829b0c460384221864a8d671db41e040e180aa03821aec05b1b621884081835c8c4336a42408db286bb016c05680571b62188403184631b16183443e8db706ba344a310c05b015a015c031862111163622310c05b010e015c03184631b62190c6c582270c1a22a43108dbd0b962672310c0630c1a36dc14d86b30c42180c325889311223aec44e81670d12344c32c8db505121ba43da830a86bb1acc06ec167095a037202bc0571a690ca63028095006609bc0578ebd0865015e6bf832900b236c402b810300b6118c1ae43299afe016c19480571f49189e11c8db28bc712ac77c44ff8b9614120d4cef901bb3eb428040ad9b5211ec6d240579a6a35fc0d485e300b6118c6d8878b10ae20dc7a288550fc23aec02b86270e26040c05681211f3102b608187eb002600247cc80ad01ba13fc00085cb0d7636f23f5c87d0112344c01d80351a991c4e231878b10ae20dc7a288551d76015c043808502063e6406e8093000202b435d84ff0b9636f235dc6ef0d7612ac0568db501260a2406f829b060d1aee21986090ea636e201ac035020602542568f968c4f121c6d245e380b606a4194c4811b5106a669a81a900b636c42458463007e35fc6d98da90652015c3c5810310ae214c7a28891043236d47cc812110b2024c06e45038b421dca10cc5ff0d76192a0d4cd7f1a6a016c23d80651b62015c3f88db31b4a180c0d4887d1a2603ec7d341a988c6021c0d681af0206353401a8d6f00ae0e544c8821706aa03846dd87e90e963aec7c68db882f30fcc20b40ad894212ac06882891b69016e056806300b6023c046803911123e7a0b3c0331a2902b669a8d7f015a016c0d4816702f235bc3c5885b101218bc02c89eb0bfa0d342818218886b182421a40ad815a36546d441799afe06a402d8167015a36546d480591b62023c09080f30c5e1e2c42a885710b63aec7a2880902f227ac271863109ce1b6c2f185fd069a086414d86a90b861cdc1fc87910eb20dba2fecad702f62ada0bccd09012a037c1518d7309ce17f43078d6b00662602056cd350352059c05681791e02016c04780f31afa35fc02a835c8a070a746c5417980b6023c09080f3015a059c0bc80551b52140c6c08d0b0c4a02543f5450380b6059c056808f01e605e40908da900aa3e8a0bcc05b011e048407980ad02ce06a46b68d671a1201647b2878a815b059c02d81a91b620194047808d01e6009c01f8039007602b402a89eb15ae24540bc8713012a066468340ad9ae235ac6848d3f012a12b405644438fde22521b8c03f0c1e1112194c6270c5e36aa0b3c05b1b620ca40b38d348653341401f8ec882cf016c0b38db103520dc4194808f01e6341401f860f088a))) (q (q (ReplayFast.packedGroup 6 0x9fc432cfdb066515ce7fa8add0ece3fb456a85931e0220643ea8ac507aa14fc54087b51d122adc1f6882713d60e74048841705920fcc54a825b0ae616bc51581df132a0c0c56d82170d0e0a9a2b9c53f15021f5456283d50f6a164c7f68ad51fea2b743b38e89156e0fb441389eb073a105c1f98a9504b63fac3bc87770cca1c3438f8879154e2034408830f106221cc0dd857314563a1c0a0853c904f1f5456283d50f6a3a2455b853f1502076c0f28a2b132a16bc7438d890eee050454a870d0e3e096c553830f06f6207e198881f104e20c443285730a793fd67f68ad50a7e2a047f587d5158a0f541fa87a70832105c1ba8e89073a0e6455b89eb154e0c3c0ed81e5029207fc5158995065a16bc6c48303104a1de454a8adb102619947b24fed8faa2b141ea853f1fee28ac0e889eb03ca26541ea8ff51fda2a527fac5a707aa2a0414d8ff49fef169c29f8a810faa2b141ea81df132a3fbc7facff11fe71c743bb4ff1952a1e5c3dc87a715b62b7433384f305a21a1c2da8dbf11453fbe1ea8fed8f6a3622780c7d5158a1ed47804f6584b60b4413d4f0190421f5456283d50a7e2a047b286650cce1de43ba8adb0b4216bc3868ad91456077c0ed899513d60c0c78080909ecb21ec3fd853f15023fac3ea8ac507aa21e47b287770b4216bc2d38ad914562b540ed8d6d13d60e5c5534f658a7e2a043ea8ac507aa21ec7f5887910421c3478089eb1eca16842d78ad903b628aa7b2c53f15023fac3ea8ac507aa3d9474a8ad89fd7027c0548fc5916e28aa74ac70d104221ec3ea8ac50a7e2a0443c83751e0227ac0ed8a2b1d0e050419e8e95154d3c061ba8d07072e2adc553830f03fe0cba43cc091082e0b241f9887904f53a567e2833105920c3c20c83f1156d1f563ea89951d2a07a47804fe987c21de27f3c7b30ba53eee2d18fba9fcb125c26243a5878a3f144208407074e0e947eec27b06623f6e41188109f8b21ec4108fda8fab3d7c56c81e114561f5429f8fdd1f8a2b547f0c3e103a13f165408ad915b63f1456b879f05ca28ac0cb8917122616bc1f088b71d323a1c06180b101760c740ff814f15a600941058fe109e601ec6d881b7024a364c7f1c45d0e9e15827e2c79f0b6614a47e24fe1922e244c0c48025016222da7eec53f15023f747f08a9507ce096c16687d5032e3d7c56c81e11d320c74515853f150207fc7f187970b960f8445b8f331b621de43758d8a9fc707fc1c183c5080e210443d8275013e22da7f0cf5f15b2078451588b70faa065c7af8ad903c23f7474c82fb063a28ac29f8a810176082c16e8fdf83fe362a7eecf5f15b207842d78a2a9fb3146c34c80eb09c93f162c88a2b032e0f1448b89130b5e0f8445b8e991d0e027c06180b1017605040a78ad3004a3f1456d82e50cce13cc2e68885111a21ec43887c304fe09ec29e83a7064e101a7e2c591122e244c3d887770ef21c3438d87110cda14f42fd8871110a17342758ef981d21a4422f84e290f3096c54a47d58a7e0ffc77c89eb03ce2b647e289eb0b460f847ec88b701863a1c54083c50f662b4c0a0809f15021ddc3bc86650e1a36ac38f871d15ae2a9c56a85290b2e14f443a887910261f547edc27b07520cc27ecc385154e1ecc7ebc71f0eed3f563098f509f8b0ffc77c89eb03ce2b642d1853f15020b947dd8ada9f4f127c7e24f6184363caa784c3e90f051ef61c18efe8a7f14fc3de8ad91e123d7c74a4f098f7a3c0656c8dad14551ef629f81e103d228ac7d189948a2f1ef428b85d69b5b168c3d98f608a7f2b147808a2b0a7e2b640ed81df13d626543dbc2fd0f5f0e747d3436587e20d9229fc7af15ba3c045158ac507a21eec3db85a11afa2b6c3bc8a951b7e1a1c3408ad30b361eec2d087770e1a1d9c0dd871f1d1236ac38e8aa7156e2b5c56a83cb0b6e14a4395814b0f0e22ec3fd8871106a071c253853e8f5f3c045158ac507a20fd47848ad91b5a1ebc17e8417132a075c1ce89ea9e132b141fa8f0114560f440ef899505fa3c22780cac50b5e3c027e9c7bf1e913c067e889eb07a234fc4ca81e51eca2b62452c8a30d9615ac78088a49fa31ed47e7c3d11f563e4a7e3c0bd1f8d3f3612e82f301d61a9c1fd82c29f970e0c17584069f931a1c3c24fc7816600927e2c0e501393f0e30a8f769f830cc43ea88789f7f0f7c3d985a10eed3e363d98f8c8f6f16843db4fbd8c7a08927ddc5bb0a2e174209fc52f027d3ee61188dcc8f6f1edc7a545258f6e14942eb4fb78182073414a828f02b23ed630b82109f67168c7b04fb187ea0f443d384191f5722dc2d782890ef13e9e3da80909afb0f441788d7c9f4b14ac2ae4fa3818222da7cfc45b0bf53e6e10b83589f330bfc7cbc7bf1f270e7404847c18f823e362d08f609ee7058c1a24f718d0e228a7b2c7c11ec316ec2e94f5b8b7614642d085d49e9719ec3bc4f4987320242790c3f51e131eac20c48a391461e12782c5bb0b461f042e94f0190be12e277cca2b158a07644f54ec9861e085c419881d054d36563b3872b061e3652744c3f11d113af61f883d51d130e4c20b4dbf87de2a526ddcac51b730f546c44daf876e0a426d6c3f50f5e10620b4c1691d0d359e0548d669b5716e42e94d9590761e1a6c4c2f71afb0fcc20c4d738e561e0a6b8c30f1061359e2178d6d1ace12da6b6c3c90b2e) (ReplayFast.packedGroup 6 0x7dc4818024854330dc49781bf0382249c1508911194a0a7c627893783ee3ea2488c927125e162c0df8585038212bc2588be3126e324426f829f084e24446234be38b1606fc2c281c117f607dc012842709d124de0df81c101e2146c28a8c63004a179c49b844517c5318e212893917c71abc64142a1924e06fc0e08be317ca1abc14f82a117a62f240fb80f1004a109449c851b191d30de61b904d17c531665df86bf07660efc14a858b037e0ee42bf81c109961334212802503ee0afc4048bfb124e30dc8288be2986f09ac1378c3697f72fec150829d18a12fee2c585850afe16245f7829f17f520260e08808977f1afc1d983bf052a162c0df83b90afe07046318bd518ca30a462c827109961334212802503ee0afc61e892705462fc4404c50f01e11afe1d983bf052a162c0df857f03821afc6318bd5177e30a462c84cb099a109401281f7187a17bc2f3823318c21b644044c59985209c40df81c1125e12bc2588c5d18b2109401281f70bce30f42228485209f08c45d84bbf87660efc14a8ca08d7f0ecc1df829507721afc5df9053057a413a828cbd317922f3c14e826d124d413e35f858b037e15fc0e0905104de249c16b8ca11902415401289370db2132c82750558b16161421389390db21382650c1bf03823282829cbbf07660efc14a86bf0b1615fc26b84cb209e41465e9822d04722f3c0f58be0a09f06fc0e0826f125e323c2578ed1188e08b46d84ca1841e07d42f28024925f06fc0e0892f12620092647cc8f095e12ac5ec4c8f97ba12c463d4c85990a08b41218bae990b309c11b8bac990332041228239184d320661a822d18992efe1d983bf052a1afc0df81c1189e2efc01281f519012efe1d983bf052a1afc6278bbf190308b461b4bbf8bca083a494c11d01e11afe2c581bf0afe07040fb8025084a179426686bf17c624a41078c369253109464085e50c7a09ac49884ad191e091465086d90486195c2448bbe8d7f15fc2c58425099a24a41368931190a1afc5f4c24517c11afe2bf858b084a13341368931190a2f642558bdd07661b6449c86bf209e2fa2642c26d084a0ecc2bf84b1095e31ec1228c7f0db224e435f8c85209f1d4c3bd49298bca1094494826f126212c41078c2e9253083c5e74927837e07044948927004941361368bce9de7169c1ed8ef2a09707a4729504986760832823c6150c26150a822c7b107c216bc81887790e221c92330c6610b19410e0fc81f70579410645b8041201140fe0f081e712cd0cfe19f901ea07b098c16147258cee19b42fd47198e321c942fd503b8b6616d45c943a38c32136c7bb80c903a909fe2c385830abd09e613f83a304f13e462df8f9109d140e62868f6ea06f16d456850359326394e0ef8a2899eb38fc67a84691ca5393e3698f5099d711cc2388d0288ef390c67584771c9d40ce074845d09c540c61f08776a05f14a429e4fe98b5e3fa2816c0e7026140262d79008a0571cdc1fc90298b861e42813c15b068d40961d683b1202d403e1e282cd201d408e2d783e10f621dda810c5af07c21ec43bc501f8c36084a80ec5af1d2d406e2df845d0ab9128e2b884a30a7540661fd82c58e6a17043c842c1858a0edc1604f558b7e06142af415d82ba3d5256ac3d915a9405e075869905f60b0a80ac7a920271cd479a4f878e6a3e1a808c2cb201f096c13d500d831206da805c0c3116d40261f08e86a00f027c489500387c2400c45b500585ba244a801c4c11dc9400606181ce9fff19041124ffd8596244a7fdc6651f893fe60488ff787e60c1a7fac39d1fe31ed420b4fed87920b840ff827e9fd7205c406453f873a14fa7e2c3d50ef13c060ff832c9d6b0f3c1cb84169d3301a41114e9585a2096c33380a904f536fe12d8217054d36ee7be84e29b57208c1974cad87ea1e9c20b4add893e027256dc3f305ee104a56ac15b03992ade27988a2954f185c10745f18bd617c2456c2d11ee11c1e38388ac950320c4406827694571c7c1a149958732105a489c3c9061e0de40ff832d1fb609fa413c61704191f5639b87908f77085c152478787a63a222fec7ab1d8115ce25c856b0b9914fe1e9841680ef14fc5408077079a28ac1e48aa70b5e1f545628e990f0e2b642b985fd15a60e641ea809108260fcc7f8478787aa1eec7eb45fd8a7e2a0403b83cd14560f2455385af0faa2b141ea8e990ae60794569899505ee3fc47eb40778faa2b143da80768ae71f5456281db03ca28ac4ca843181863ad203bc07715b215cc3ea8ac507aa3b94339867d0b561ddc48b89130a7e1c7474487110e3e2b5455b85fb154e164418785fd15ba1d9c1f68827086227ac54a839d02f117f65538e8915020fd439984170f220e742e0820d13d606440ff85fd1add10c629f8a8104b601dc56c85730faa2b141ea8ee50cf22b6c33285ab0eee1d9c2da87990d0e1e1445d8e950f96027c0dd8fc480ef15cc3ea8ac507aa3b9433c8adb0b561ddc33e86650a7e2a0448b891308622b7403b8a951b7e096c7808e891b561c7c55b8ad7154e16dc3958d950f0e06ec45d8a2b10f63ad404f8f6480ef2b141ea8dbb07e6105c1ea87771b5626541ea8a811d121c7c1ce8aa7041a27ac0c8808f03fe17f403b8cac8ae71f545628ad30ae61f0456c4787952a36fc78087869e730fcc17c84189e031a1c79c8ada90f3)) (q (ReplayFast.packedGroup 6 0x1ad221ac4351811120e03a8403053e0d7462f83bf0772120c25e8689057e2f943ab86b58486093461546898382145407844bd890611f42c2835d0b1613a2241c0750dc6182c34185e90cad100e305857f0b1212f42418d131eda110214fc35d00ea317c5da8bc10dc6182c1df83b90afe16243448be5175e0afc14f8403209221645e18ba90a9614e457f82e11689100e3718be5175e0a7c201876b1819100e5d983b307722f1c20a86b508062cf2606c3b3077a342c650804706892f961d983bd0c6e342c6508f590e3e011c1c783448d132eb41d9857f04822ecc2efc7590eae1dda1aec0750da60d742ef860b0d12393a35fcc8708d231f2015c02b00522f3a344c6310d7d177e03a835d17ce317c2ef8bbc867f011c19f45df8cb608dc121824d189a30d463981f70c7a185c65085df002217ea1aec07517ce0efc1d9828f06ba1b4c30b8c0d038206fc76884d1092201da1aecbbb17ce01d436983b3077e0a3c30b8c0d189e134403a86d30cb6317c2c283b906ba1e44126868886bb18c435484d705362f945ef8c87193a2fdc029835c98b302547ba4c4f876615fc61bc74d0e921dda606c1c1037e3b4423184d1181e30345de4c0f88c6303c2348c0d1911303e2318c7f181b18c432b4be798be09445dd4113822604245ee4be581fe04245e440f98b16161426f4093812a03e40494be380b23dd2227c053089d2efe0df81bd008e05b2584c65b1e152bf61af81951d72156a51ec24b185124b61df83b91d99249e103828e913b014c028804f18b630f475c8c1690ab094c1258c5710aa30a244cc4bd0889225e6148233187921460df81c11ed11afe28486568c0f162c2c286310c6a137a2dec61b209101d662f8075192d133608784ad134900c6085819900610a861c78f5880eb0a841d983bf052a01d42bf803f0076162c2668bdf04de16f4258892f181116f601f8c7c80eb01d45dd4329812a03e4057407580ea16f41288be10c622f841d983bf052a08dc121824d17a62f3c5eb8f590c220e3c10640758b7a0a8430380750d7e0ca412884d717f10ca6128832918fe012c37fc24318690ca6084846906511afe2688251191101d62c5857f0996181c084826f00ea0ecc1df82950d7e04cc4d246bf895e094464646078486181a344c75918e119ae643846d1915181e3038075190a0ecc1df82950afe1844126866b20921dea335c2371881181e12685bd0c62042415083b3077e0a540df81c10576089c7ac8c331da2342c303868d1db60e3c2318bf318d60ca625883288c0f00441d983bd008e18446858f0b0bbe1c541a245df877a16247a789268b7b0a84007801107660efc14a858b0b0a0ee42bf83bd0b123a1430382bf0cd6090c128824d0d1216f461c8ca30bbe31d2344c3bd0b122f3c5f08bd70bbf184431b8f4f147916f62bf858b054216142c48e85077e0ee430382bf0cd6090c128824d0d1213341618027001e00441d98295021216f42ef84b10d7d177e13780eb134916f62ef8c7f0c0a16f425884691132214421945df8c56108c13786590c6e22746158c6b0c2218142de84b10bf6225c49686ff0bbd227631b83bd0b123d047a7889d0c2228f62fd8927a0921c2a44ec585089616242b28c2f182230ec258855116411a260078011077a16240258c35113a30aa335c3bf0772181c15f857f0b0a162c2c48e850542003c00883bd0cd61a242168929048a09045de8bb3113b18dc3078f4f0bf61d5c38546898cd62e9c13783b3077e0a5415083b90c0e0b0c49386af0cb20a6c2c5857f099a2ed42de84b1112e227407589a51ec62bf2335c3bf0772181c16180eb054200fc1d983bf052a249c63e83bf0772181c150803d186e15fc2c5803f099a00ec3578659057e0a6c01383b3052a16142c4866b179e16f42588897134a227408786891b6218ac7668da28cd71abc1d9857f077a162412282410cd612c45f08bcb17ae1d5c5f38547069214e41958b088cd7181432c81bd147a19ac44b88991136227442887cd0d1210dc102861f0c52052c7ac8c0306c2303a493c58b037a15fc5f28bc104de00fc01d84cd19063034258892695fb0efc1dc8ba7176e043c7668bb8925324a4025803f175924a65da803d185d24461af8f428d7f31e42698c8e834b06fc0cb81a5033630ac608835f0319181e35f8607122224a24fdc04917f924a65d68c8504a2089c31b8c349223181c35f8c850486091411386371779181e35f8607179e09141168be11daa2f4a481c1c11251181e2bf858b054200fc26683b3077e0a5435f8911186e00fc3578607185e12c457e8b25053e0b5461389031349181e01f8245045a181c2588c7f1daa310a303c22d0c0e00ec3578659004e06f457e8a3d0cd62c9416a889b134a1f340408903040a27ec0a28bfe922330e4122822d122124be0de89268d7f0a841d983bf052a162c0df81bd0afe07047688047099a1afc6418be5181a12c41378927838a28f2488cc511daa328a35fc57f0b1607040df8ed1099a0a8401e802707660efc14a86bf174e08dc5e982270c6e09445f046bf8d5e09bc35f84b10c0a16f457e8b2511320a7c16a8851134a10cc4818baf08e6146c6234903844e18dc28d86f68d7f2ed411b8c43044e18dc1288c7e85430ecc1df829519421afc1d983bf052a06fc1dc81c1177e316461b82a1057e) (ReplayFast.packedGroup 6 0x14c22682370486093442d8bd3179e2f5c3ee88591e8201e45e5819b1799013e00184a118be2f9c0498109014201d42c583bf037e0ecc2c281c1174e12b45da8ed1051e0142001c07518be2f9c04981090142162c0df85850afe07040278ba7176e043c0568bad1da2131c5da803308ca03e47c0826909c2000c3638bc70ed62f0c30484331096214c3c582bb175d000e23280330a0208a443480030fc202ba056cc5f009e2e9c0878109176e2f9c04980a1077e0ecc2c2858903fa09ac1478241190a2ecc31b82271e823d3c5d58565178a15444d480eb0259013e04981090cd6317c049811317ce042405081bf0382013c5ed8053046e090c5e98bcf1da2100c2418bd90d5602b2027cc5f0486013c0148c5f0126044c5f381090142162c1df81bf076616142bf85890382050c1478da300a6093464286b503e207dc7a08f4f10b630442b28c3b0fba154403c89331642069401289fb1df9050e62f809302262f9c08480a1028600a411b824d188a31b431b8f591e8221641a68c1d02fa30120a1c09318be044c5f381090142050c42b8837046e0934210435199060d445fa44218a021b1c2c5858509be138415d8c410eb231520a1c093009e317c089824d02850d4615d8c428287050c11b8c4b00a63d3c1a84403891a3b6a1a8c44d0c5a32720a1c053038206fc768802918d608dc62081430fb221a403c8351109e1f8c1948bf30576100c63a4351832e07040df8ed118d610cc21085db0a6e113c5df854f1806063c0cd8c1882873aec458404f98be024c03a8be702120284135804f0fae214c1a8814303e1100e35b850083e3162c2c2857f0b12368c615805303e23d047a78c11097630ea1a8c24d18bd07c63c58c26828709a42c581bf0b0a15fc0e08ed1098e01467c084de809f317c0498be7021202840a1805300a2013c6228c1d1e82268a0a1cc5f04d600a4049811317ce04240508079046e09340a18c45186231b47a08859183a066c602414398be0b84126823704d6024c0898be70212028403a81bf038214044338853089a187c3158143084a3b446138c3906ba30aa0a1cc5f17ce024c08480a100ea162c2bf84c7091a2e643678c988143162c0df81bd0afe07045f08bbd191a3224014811308da108c02981f106a209ac61a81f51da2131c2478c7f14c2254c4aa80a1004a011c60581430fb201e411b824d032e066c62684bd18e5050e75d87c5028610821a8cbe1177a3234644811303e2014c23680290b1606fc0de857f0382090c61a81f51da2131c2478c7f14c22c6c4aa8025008e081c6058b5d028a052c03c8f07084107c60df81c1095a100c63f410997ce317c0df81c106a22ef42018c5f17ce024c1a88c8d03e2328c35b8bbd02262f840e081bf084e04240fb8025004e31fc23984ad048630d40238c0b0fe61b4461047f39d721a22368c04f033621b20bec04f026e066c03c87d70fe605f20f8cc5f01262f9c1a88bbd022632345f081c1037e109c08481f7004a162c0de857f03e2131c63f84ad048630d40238c0b057604b40e289828d771c443bb41f180ea196c5f3835117c207040df8427021207dc01286430126317c1df83b30afe18547688f0b051e30d40f8826b0d761a0c3688175077a162440446bb8092302c5de811317c2009c0de84a1087e13740968bf9134e25ec466804d012a0ca40a186ba86a3042403a83511167182c213865b1e160ef42c48f7d0e622026388870a86bb07dc14f43518212024c62f858b077e16141dc857f0b120d7426388091d721f9c7a782c30abe21fc1a88bbb0226322c63e8bdf193212b4459486d8a0221b403c48b38d6e19544e6480986ba20240498bbb18fa11cc645480998be202403b858b012615fc1ae84c70212317c5d38bb917822ed408786b7095a19544e683510259134e39e836c885b1d442af435d98be024c03a810907660efc0e081bf1da20a3c1ae81c1037e3b441218c3286bb16142c5847909ca22240e081bf084e07dc012842d0c862e9c5dc8bc11252043c13587e71efa22cc07586e1202a1cf45e389af0efe2f12084c10917750a7e30583bd0b12196c2fd87570ea21c2a084cc5f046e312a049cc5f17ce0a7c5de8093077e0d741dc84d3058608dc3f38c4c81272f9c14f8bbd18be2f841ae83bf037e0ee40e08c8901260afc2018ca3191218ac5de8109005231fc2348053089a093442d8c730fba01e40cb81a1033a302c7638c208d13093463944bd92223082049cbe7053e2ef41ae8ca317c2317c25e8c7f08d2024c5fc868900ed12f662f81bf0382100e76886fe853f2eec14f835d0b161614201863509d1100e14f835d00ea1b8c3058b3d08fa195a14fc1c1037e0ecc1df829f051e3b4426986bf09a607040df83b3077e0a7c1478ed109060d7462f83b900ee1a2415f8637097a100c029804f183a3b644d1c24d18d9100e63e863708061f6475d8c9b086a2164404c24d18e112f631b8f59037e16141dc83bd0b121d5c3a4889106da156c0dc818e890700a40168bd88807044403c824d033a307c76c8c70853f01d462f8403053e04441ae807509061424371860b077e0ee425e82bf0c6e195a25ec35d00ea120c3718c5f15fe202425e89a305c226d259ec58b0b0a13a257fc483101204a225eced517f5120e1d9857f09061ddc3ac848300ea100c14f8c5f181a)))) (q (q (q (ReplayFast.packedGroup 6 0x312c000822d18bd02be2c581bf0b0a07040fb80ae8c13162c2c28efa8bb7320444b8c608a9714042c585850c2e134c107828b1df6000a280c0ad0a96048c093800300fa018c03285010c2e084419c85da8a030ecc2bf85df0a0114863ac87768a03320403b8c61187a140423385208bb7152c09181270006018c08e85da8c0f07144e745db87720efc15e81bd1896302462f8bf717be0a740e2819913a1152e04780890912018c625853709a6325411c8c5e8a6f30cc1198c948a4332241198c308a0330bc1198c7e89a70a1455344cd89b61dea25ec469089912ee09188a0890b06fc0e081f700e20092241c58b0b0a070407882b509bd113e2138f0e88970abc034860d089501460df81c100a110ce7d684328897162c2c2826b09bd059e3258eaf02cd06a61198bac825b06f40d481bd02591086634823718a9100e632823718a10d96630846f18b50d76056806501f10d4623a8c7c857706fc0e080770106021c01282a1837a0a7e14f88f511be079c47e429f921a0764470426b80e21f9a0f8c813108506a64bc81e1133906960d28c3d04a231320d2c237047e31820a6cb4317060b4c61e821716e9050e1268c408223005c00c8631053d001e003814c8217196c31e83b9077a182c1ae8f0b0e620db2049c60b0cad01d6001807517aa041c07b8bb100be2fc203ac111021604045d3805f1791000e03a8003005602b4049412da06a2712087c07701f331f464a8467190d03762f285e7004902b630a803f090a2262049c09318be043c00180dd007600f407c80930056317c1228bcf17fa04b41d983bf000600f41478c5f0216071403b8083015904b6640812d125a1f9a056c02b18be01d41d981bd077202b44bd86e705ba10644bf40dd8126000c62f81bf038200942f280dd0112232c17481a9121d037607c8c5f038206fc01282390bca109c42880930056000c03a83bf07660ee408e81a50286148c2908087051e084406e81f10826238c0ec81db159907c619c81f1038a2f7a0f8c2a117fd069611c824f10a2023403b812d042207c42338c43034a31aa0f8cc45034a31b2096c245025a119c61841a990a20ecc1dc8eab06ca08447ac8c80834b0e347ac41438be61794291851d0d05043e0fa81f7190103e60498c9481bb0efc0df81bd0772070430b803d0422214401288ff05ae0bac47888f7057a0e2c7ac40ad8006317c1df81bf076606f40e08987118e0b84012897b007a0a3a049c02b000601d42c583bf0b0a0ee430586e30912195c31886370c6a0afc48184e8809f1ed420c402b80ea013c0158093015a03e464640ad8006013c049802b0c7a317c03a8f59015a185c01e8211049e0e3c63740ad812602b462f40938006013c0fb8113028606a4049846b08e231e2049c1a90286013c015863d044e0a6c62f8093021e1a1400181f70226085406e8c7906a2189402c8c5881bb07040df804f03ee03740128c5f00560aec049810f0b1615fc0018113098e12b409788d681bb317c0a186c500ea013c00181f7022600ac07c8093021e03740d241a998be050c03a804f000607dc089802b01f20aec04981bf0382109c012803d007606940b3884f0fc609145f6803517f9069601e812c828701d4027858b0afe000c0fb8113098e00ac07c82bb18be024c1df81bf0766070463f84ad020a109c012803d00760a3c61a8c0b04d624ba07cc2bb0b16161407c4093809e00ac03a858b0b0a0aec0498be101f322cc270409398be013c01582bb000607dc2c581bf0b0a0704049803d015f009421384e0812709145e7402b8126000c02781f718be06fc0e0802b191a03e42138025007a02b61228db08057000c02781f70b1606fc2c281c1005600f4056402b98be000c02780930056162c2bf81f70226131c1df83b307720a3c07c87e7058602bc09680eb099904b663f8245185d02b6012842709bd00ae13480a1005602b2050c03d194100ae0fb8113014200ac2388be104d630d2015c1f7022602840df81c1005604b42138025004e02bc087826b095a30d469b81a8815f2fa45e740938b16000c02783bf0b0a0ee431b82271eb20b0c04984de815b2f741358db0814302845ec409387720ef445a84811f060e540c584d2809f000c62f8075077e0ecc1dc857f009e024c14780ad015e0afc07c8c810c16181c45a84810cae3cf43708419028605f616e8a788287162c2bf893b166e2cec08984ed098e2ce2057cc5f012602ba096c58b0b0a15fc2c48bdb04d6368a056c09318be3204056807518be000c04983b3077e0a3c64086070c160ee407c848105a60b2c32b86e1083229fa089c1bf0382109401f802482131e8c3bb40af990202b603a83b3077e024c14780030c16181c7c086cf1dfa121c32b40a184d630ba049c04f038206fc768858b0afe131c0018bdf038206fc0fa803d004a3b4463e84ad123101460fa803d0049013e6238bdd0006317c0df81bd0afe16240e08239045a08d46468db118de07d4768803d10b2106c0128c7b180e324c2a58539038a23ea015c44b01f1000e04980031772042462f858b0b0a137c27082370576311a001c07518be2f9c04981090142182c2c583bf037e0ecc2c281c10006128402781130056137c27086cf1f020a3c7688c0f057601442568237188501465ed8bd30c5e0142015c1bf038200ac768848280a3) (ReplayFast.packedGroup 6 0xac04787590afe0ecc3bb40a1815a0ecc2bf84d3008e037429080a081bb182c142871f041902b60568c990c6e1834158801900da042c11240ad8b0a1a1406e80ad0b1603d423e84e481eb02b42c585850d0a13a2050c02b07660ef40478345050a342a026cc97005601345dd8c95047e312a026cc970202185c14280a12092134c0258047004e010c0158103015a2eec60f8bf7009a325463e8bdf1812326c1a880f503363d5c21a41018202043a056c44b00d202b2087c02b177504060808c94820706fc2c2858900da0d9c57e4101849630ca056c11f015902860158bbb192a094c638408f81422eb45d7822f1765014604780511779028605082470476309a050cc41046230aa047c08f189a08c461a408f847e092c613405183522eba015c0510056023c050807701ba07dc03181131f5e03e421387e71efa181c24282af007618ac0c581b481bb1b9431b8092811f312c028808f059208bc14c40a1811e01442a580a1189608bc61940a1811e16142bf80a1084e11fc24285d10076020c042850103463022050c0511f5e018c23180a1020216142bf812701b9028601580511f5e018c0508101967a02b60e082af01e1028603183b315b6020c4288226811f00ac638405180560efc1dc80a100be018c15e805100f6023c62b8bf31882040414e898c811f0284028807b00560ef41dc810f00c60da402f80090766104c04780ad00ea040c080842d18b902b64c9837d13210146050806500be162c2c2805109d1023e5f7823517e1014615083b900560ecc20981bd1e2e0284369812d00a218c4049405185420ee401583b3082602840de8f17025a023c28c8077015a0194031810f057601440cf89f3139e07844f4412d80fa144409642bb98e631b42338c6a8543182405041238c2e0a2c10740a1877200ac1d984130b0a15fc0018039014202340448463024603762e8853705750286001803901ba214405083b900560ecc209858b037e16140e0835d004a07dc15085da86bb000c1dc802b0766104c2c58585084e0d8c465835d024613821b1c1bd09ad043e0df81c100c2000c01c80a10bbe176c0fb8367022600942138629021e0d8c216848a8c53109c03081bf0b0a16242ad818e821f021c08745df80c2000c01c858b037e16142ef818d011a022448a848906ba13822efc061000600e406e8851077200ac1d984130b161614150c2a10116195c25d835d0d9e139229bc1bd0907243c47681e112390a860df85850afe070424480870ba2120c48d891d00490a6662f854b186501466098235045e305c2a58c10805716142c4802b035a0a6402881f71e9e044c2af82a10a6e2224087453783ee06fc0de81c1010e021442880251eb20e4446584d7921e07744764483837a412c096442d89823c52150c637015f0e547ac4051805606b42c28589015e014421688b480a30a64057842700a20a82057c299037e0704057835d0bbe135c0568ed10906176a26bc299015e0d742ef8363038203c41df83b90916135c15f854b05410d8e0458077007e03e21aec1150236000a057c2990056162c2c280af09c2182c1df83b909121b8c25d8657000618c41ce8127058e0c22057c299005602bc04282a109a6028400140af805606b42c285890aba0a640df81c100ee03e40568ed1015e000214cc02b00fe01dc02f806505320d7408242998b0a162c314402b8b161614015829906c6017c031806500c2304c60b82390c950d8e14c802b037e000c01c808d10a202843358c1f031e06341b185368cd7176c76c8c11182e091461040a18516028214cc54b18660a64015858b0b0a017c031806500c2304c119864b984218a608884e8853300ac2ef82990c52192c1af80ae8c57162c2c2862a8c9716142c48c210466304c7a7855e8c57023c09384e48c5306fc2c28589031a30841198c131e9e3df42b2429990fa06fc0c78c21179a08cc60981f71f5e3d3c0898c23184a306c3148607183a0a64233822305360abc3158bea8c0f3ebc2c585850fce2224157847f09c90a660fb811318363ebc60e846700ee181c14c822717d60a6c315c09501ee2f8a303c58b0b0a0704428821d010603c427445df876615fc2ef454b807a134a29bc5850b1212042ad444f9e2e25a2015c02b089e002401c80030b0a15fc29b854b0dd6049c18584110ba5152e2c2857f0ba114de0048039000600ec01f858b0afe152c0478077024e131c29b862b0c0e301a317c6e50c161a0a303c199037a181c5ee462b93e613b44f6461f8dca182c3f8454b8076020c30f444f8056002401c8003007616142bf844f0a9610442e9861f8a6e14022a5c03b037a3c5c4b4853783323022280c1bd0bb225a223dc71f0691113e01580090072000c01d803d024e020c08d82fd05e60c04227850102ee0ee41de874b0e3e11ec1cf450182ee0ecc1dc857f077a0d243bb839f0e9e11ee1b986430209113e015803d0012089c04982a18a6e312a015c501005621dc2a5808d10fa022430f847b038206fc2bf844f004a1614150444f8b16113a06ec1bf03820372150c5d1054111ee2c5858506060bf4208862b1dfa11ec270462b876615fc34186130eed187e0df81c10be617d4012454b80ca00ac43b8501020902be64a8233189500ae28086090a9614040bb85850b120234044802b022a02bc2ed84810aba)) (q (ReplayFast.packedGroup 6 0x16fc3f045378a6e2c5c1738b94934f05ec57849a39b760b024c1c4391d8522c632688b092f71a7c35285fa92c30b7c1768b2c913b2274161495f8b5604261ed871f021125562d5867902450cf619e835c92a71c7c3d1835c926714cc2c6492f89ca138c24e8f9e8fab0fe43ea492d8e3e0d72494c3430c2e183248ac571096500be1f78817005d1eb61fa87ac9223096c13a40979f2a13140228096920719543b248fb87de1a1c15548f784d6138a478c3eb07de2dea466c2491b99231e28986e69167330c659824919911eb63d686c4867b0cf480448b18c821d72456c4f705b60fbc34388a491131a6c44448a185d20bb45ca4893912636347dc8cd89127224c11f824b1af122763528f59057922660c38f60912f1c7c751489599ba374c1188d92912732d41198cc091131a8438c487f87ae1c7c1098285068521f605b809c90db114c27148698c9a1d8a38ac5310e5e1c54314485b88ce33b242ccccd19ba08e4681485786220da242ac42f1c792136044884d00760732428ce8b0575213601c8088907301840c647db8fb6333226fc5bf09bd04b62e181a9025a1e4a41bcddf199a091c6c2480987ea105a3f9cfbd1ffe1e3a3f8c0631eb11fae2db84468fd316dc57847dd9f7a1f723f3c5ad1f291f8645c855c84573ffc115822300da15823eec22b1d32138a3edccbf0466340a3ecc5850f211f5e3a187948d171c7c81144f189e21a2a3e2c3db0f621afa3c5c3c7078a290239dc67b0f62084a398c5bf00e11c0e3908163068d1bfe3d18ec08dcf195424941938f461cdc0c987768da309947a644df89be1572367c45109191b1e74f81748a431c9c29046c58d2a19c235fc6791dc91ade22884e28d6b062422c85608d4710bc25b468d86fa251a345c42f107a12da017c02f054d1a263cb8737205119c62e187928cd714ac79d465f81de3e22325c1bf06263a6a103c20702be0d1a31ec8130ffd059679180091e3d05560aa8165004918ae2f385e507760ec413183450686011c0a880248c530c54385460d86860d14023820e8c13257c4b085fa8c0f1cd476f44df8b0e137a2eec2bf0bba0b0a02dcea700b60f022efc04303d517760348f588bb7074c74380411e3d174621284270915159e02284488ac7018c11145518f2e3b0229bc2ef05c62cb2290c4390a91140635185fa89f714b42a144e18f523b020b4c3d902d1135e0b1854889a71cc439d85fa897b1a2c34885fa894716fc272448588a2158223fc68d0d2617ea23ec3ef115911e627d884c8453119411442998f360a6206fc48901bd112e2b384a285631864158444787de3f22157c497055d10d62d9855282030d94080442d8a663d52211c3d51fe910860f4903e88070f7c7d542bb87da0aea109c3db042506a62e181a8834b167c0d2410b80ca042a1d1c3d519590dc61ee8d3e82d316a40b4433587a60742089c6170225043e19a810e800b18640024365884e12121b1c04b0cbd0d762d7903080e301c4444435380963cb21a8c1bd07c21dec33e86730b1a14c42fd433b910220e4147432983a6410406842bb8b6e35ca158c4410b5a0e8a157cf7f098d0576061815c805f3a2c3c287810ade0d4c4184007812a00bc00342a185fa106214ec7b91d650a661f4868705b2228a109c71f0ee906a635087330f19069624b850b0995066e39a875e829b1cd43c641438b5a074a09dc6811dc904b634d85fa824714347ca411f8e663d72089c0430516084a088c04103923d4c44a410f82761c0a085c47f097500160248004820722d42df84810c1e158c1b885a50a56111a080c60f08f21fac0388f7710fe03fe2d284970155037e31b87f70a3e195a056c0630c82224a03cc5091e6101d60f089ce809b16141dc83bd0b121c2c3b587908057325c026802b021e069403c80dd000601c4015810f00f2037400181a500d201d203cc079147a318203cc2510dfd01d6087858b0b0a13a432d802b077a16240d2863d015a3b6403a8251048632245fc8c21186a108c02980ff0c2e03740018be10032002401480951e1608441078339067609a4605870b033604dc7c7829b01be1fa47a287e10f8a215c3ed83290bba12f403c84a118fe118c4404075805602b41b28c1718b6318444e824b0c4a30a4226861701ba216c001807517aa1f74004802900f221540cd8c00815b02b4129825118ad02b63448c6080570ecc2bf8c37020202b406e80030012182c108802b1776040c633824d046e31dc62981110c6e0e3c0854101805602b406e8bbb000601b40808111000601bc2c5858500ce13a2081cc1f02060ef41dc863706e616143188795015a182c06e8003001208440158bbb0c6e040419d88590c62100c1df83b9057e18d42bf85890c9e1d641cc85471f86108435f877f0299040e05680dd000600240f5860b042200640158bbb03ea16141dc83bd0b12157c081875902220cec3c8870b0bf619c4049838f0216100c210877f022601ac625823706aa316c2a88b788227000c039c45500e5042e1df83b900d20b0c11241038c1602b406e80030012084400c802b177607d41df83b9077a16241b6810100d20894161865b0bf61c5438541018202050c61e4101846e08ec62b40f588aa123206ec043024502b60878c330486317a050cc85187a413c614404d992e00ac02680ad0142023c3ab80ad0142) (ReplayFast.packedGroup 6 0x367a243c3e915f10a862218bb9075a1e42083c107155d06461fa82a0820f121c2e18eeb0d361a841fa8791020e06f41e98ea71035041e24383f5020e0a840c847058cce244a0c8c4871d82170c77583f50f0e1fcc57b8685058a108c0c8870512c228cc5448a9d157e0f2c17083eb042e305443c42a187a20a8243fc2cb11211e1e8158487955e2be443f83d30082121c5f1899c890f1e1c57b887f07a62fbc2188d8911e22a24170848697f70d747ea8fe89143184c341448795122a7455f8ae303fe0f24450825b0cce121a5fbc87b04ed2fbe3c38af710fe01045f789c097cb0fb417083c90ece2f925f7c04113560b845fb47878f0e21fa5f1c0c105fa073475f83b7051e276e14a80471f6921fe43f8aae91430b843438dbe9123096c153487f95f221fc7c9889107a22bdc43f8ebd114235f454e868705ae085c5de816f13b62fba450cebd157d224643f8f9315ee21fc1ea8beb177a05bc4ed8a8903fe0b846a3487f820e3af416482fd05ee2bdc4788af914662a741e5876712c21a1c43cca8917c62afa2ccc363104e122679984c8890f3fac13b44798afe3fec01543099b0e34446ab420388b61592100c3d51a0d041e4ce804190fe0104083901d03c5010643f804110f20fe459c80f307f60c241d688a1020e06a411281e315ee2abc1ae8fe9201222441008757035e224a100cdc71b0e16641188203040237f46678093090e12042448df51bee11e46fc4bd3861e2f5243cc10707c2010408381bd1d4e170c3c988790f21269e7998d11039922b67ed832c90ff01041fa810707a606f475385c30f223bac43cc69b0d42206e0de881a8e0b1c1455f481b8b5e1b1a404c4450a911f961e988088e0b269c4f946bd818e05640e6410783ba041c02083f507a2105c1ce85d88b3308cc11f8d87199e00f43f282110c2e1dd21b9ce9f0e09063e0fd8021002e063c1b9453786360f021d2c67f03971c6c3ba410797a6077207ec3ad0eed03de0ff833280832be40e5810701ee0f841ae8fe92082402445b81d10cca053c04f80410276100c05b8f1915ee0bbc3cd8e0b123624745758ae3004a10bc2cb8077115a01fc54e8cdd0cbe03f469c404181ee22dc04f8107201205047f4866506ba1c3480e81cb008214dc57b879b15122abc1c183a486df043c1fe83c084af1ce42b0422184420dba067c3cb019d072e0208acc820f01040f140f780820772067c5991ad501061ea8af710f2341c5e98d7d11e23f3c6be8a9d05b61a1c1ea8d07157e03cc1ce842301220ed443f8aaf042e0de41878041019e0a240e5810701ee0aa440d880b105e095c7cd86470e521d8a0e5cd1b1f7a3482067ce351f7a3772020c39d08460ed4048887f076e0f545de8d7d0276341c3328fc50eea15ec2bc857d0082072c6ef86bd0d72033a0e5c2230ac601b40d840cf9bae376c2938489037101064488297039601040674bd390f2298443c839d01e60c1c0484961837628ca43ccaf707aa03cc5e988791afa17641ae8fe9080622dc19e828b08322a741f882db177a1d5c5e7801504462134449487992c22bdc5e983750bb20d747f49009116e0cf438686650282027c5448aaf03fe21e25e9c3d50122105c1f883f3153a176455f835d1fd2100c80488b70e1a19945448141013e2f4c38f8aae97a70c3c1e48f65102227cc4118bd297f3169c2a14bf79fd2402445b86650282401a43cc3c910f12fd67ed827897bb16b40ac8bdc83bb2b340ee8a32908f211c15d4bf39f7a377a5d3c25b174d20c60c4805f036d08660dd88310432071a5f8c23f1ba52fbe6ad8fbd1aa52866410832c93b72f0450c89da978305145e04bed9fee105a5f5cd4b104e1dd25f4c73d031d2f9e1ea841587e210525f2c68717c7096c7644be187aa2ef25efc3c306612f7606481ce97b71cbc298855a97b305241984bd7829240ba5eac25b07921f2a51ec5bf147a128a5e9c37b06612f3e804904102e104ee1ef813a8d770f7c35d4bcd87be0f025e5c7a317791a261fc868886b70dec1ad4bc987d635c25dbc30f176d06063a181808e131c24299831a978f19ec5968774978b0504196432f861e0cba5e1c5791f41033e00d80ce877b0ef47894bc1829229aa5dfc73d0ec510563da839308292ef62d38ff2970705ec5c1436d862e0db25ddc3e507d22dea5dccbab023d2ede6d583aa975716ac5d54bb58e3a1d7a5d9c6650d912ec6332870d0ef52ebe10e82c6975b1e9435f83ad0d892eae33e871b0ee51f5e1fc87d6888716ac77287770ce619f422140978b5619e424b8096864b1c743b243218e3a1dca10cc3250642086413a4831879220c250cc1450296286259ac823075523c64788b3507da2d22191c32304e92ea61fc87370f5640a25d3c3eb0d0e16dc6ca48318ff21ffc4188813172b0ea418f827497070fb43958f1b05752de610d82bc855b0c5c1e042a9855a0e9c1544b758e7a062c7bd826b0ac12d161258e3296871ff4411832c967b0be41f9841496732ce45a6838316e12ce61bc837d16ad2cde1bc8dde965b0a5414880430fc92c86188871f13f52bfe1ed8fd68683010c020834095fb0fcc17c829c954f0f6c1cc8ff094c30fcc211469d878a09da280c69d0a0128f627484510a4d27ee1ed89290ef527461a2804706852736009800901a126d64948774935308f466647e188a2))) (q (q (ReplayFast.packedGroup 6 0x33320e4cd011c9a11cc73141018e9a18cc0888321000604dc6808e59020208ec6f741b5845e32fa09bc4630cae02b42228d0108da143473140ad9a0211a47264003822218cc190874d015a000c03286b30bbd019672684651cc5000e088863308c6195c19087510e921d340018e59084e019445a8f850a82042c046872f0e7a1cd42ab81210a4a06d40488137097a15541ae8c08826f048404887f1022a1be481c8461058224bc2c5809b07fa3a9c0e4828d180d000e3a68e590a82044431984630cae019428d88b50e6a1cf439784270ea21d243a681370006139c07584dd01220ff437c85030e491556346894e8a0715543b88ea689cf04dc31984630cae146c09741378c66118c32b851b0c3e139c08d8bc30ee5001e09b800681bf08bc6e940ad88c6037c190874d015a36f428181210bbd140e3fb8283845e37ba056cc9f015a0a0c28140df88c604442228f770b4a18cc32b83210e9a037c30586e51f29182e3a683210bbf386464f8235048237bc3898dbc81bf1acc06f85039c3208d46f743218ea21d34718428385060d8a102c2830bbd00de01b8204822304445328c6b0c1e182c32886110ca61d443a4874d1fd2084c19083a517561dcc2d0850305d628fc5258b030fde0e0c58247ef949a2d9405484ef085e199c6928e410fde3822581c2eb09f21e7c73c8e631c3236f463182710fde149c0938ca694970bac5818a4b16c62da405484ef0cce1e7c6998e6d0fde387a581c38303fe366c6d086670f3e2e7a51fcb03147e07845934b0396062c8c58f8b06960710bc581838316161e7c7264b03885e388a281c50316062c54589842f1c96388c1938da48a07140c5aa8b8503fe199c6da450385c2140c3338b53170e07fc6de8d8b0f320c147608b8a8a07391c2178b5303fe36d2088ca6518d6182c30886530e921d342818fe904260c841d28775175629645a88b7f16222df40a581ff0152199c6a881111a2d140e3a687490ea2194c308860b14ca140c1c18b1f1b2e07fc1d287730b422c7258fc3830f3e38c2582c1ff1b2d140e582879f0426140c5af4b0584260e945d58b0516ba199c73c4a6598d6183c30586510c22194c3a887490e9a299258cce591f0a3df46bb834f1bdd29967f4821306420e943ba8bab0ee616845328b8916b22c645c08b8f085e07fc6d24a65964a29945b08b9b163e2e641c1814b03fe02a46a481111a1d2c96592838306fa2db45a78b6b0e6e3934594c79d16dd2c967118d9716d607fc594842f16492dae5b5842f16cd31ae30587490e9a3182634c22f1989319e2348da498cb077c51a466f8cde01c2631cdbd048e38c2630c3d50ee92e0e1878b8298bf144477a4c5d86220e347b94c5b8f6a3f12611c71f18453166172840685431e8c1504c5787aa1ee435f4c5586ee101a5f0c7b517c1314e1fd878e98a31664627c1ff1b61313633c8c298f620c82391c67d0e461dea41dc76704b620ec223446188c2138a290cc2908ea11bc701416382c614821d2c3df07491b4634f86d0877f0efc015866507660a521a8c5af06a1312e1f58ec8988f0f747db4b3387da2cca608cc0d1821311647681db11c5310e51b81db13ed31064f381db144d30f60f388e0898b125c2624c3b944e0aec51b4c39956a0aec5684c0998122432381c39b0e0530de009800901a90c4e0a88312986b33541188dc89867243c0f088ec986316d42d98af4985f18642244bb98b6a26822aec5bf0ab9159e2c08bb888c3128c23044c38986159a615c3670ab530a670384691c1d09361268e1519ae094c6fd49c999d2272467c4c2799b233442338cd2984b161c2be854698470f6c3bd4c21876a0eb41a14c1f803600340684c1d845a090c6624c1783ea305a60dc5af0ef51916229864485170a2c8134c1982aa3a1a3e3c7c71c8a11a472a4c1783f20a425fec7c719d227262338cee8f8f11bc23a8e3a85d3164c2c88b8481e32ff417480f08883199401543138a660c4a128c5930b222722127c88108821f1c30c8346849b0944126824f19f1094667082511c5930562d785da94cf16542c9859114cd304e2e285d912d2076c4bc471987b61c643bd4c119b16372c1188cd6898b16ac2624c0f8cee19e42244c0d981a331c1168cb8981b090c11b8d7e86930ed41a440a5814a28824c0c0bf004913662d280ff1dee1364230843f0a5e3d9a3b6c61713010c4e189876c81e3262c16e8bfc8017002c00480f0981705440ca4c0983c223aa603c08101aa04ba602cac703c228b203ac07513d2076c514407583ce01d22b3c6150acd30060be8c0092db029c0518a2c916725b46038c050466092c4594c0792da094c11e88b2980b32dc11f8d7a92db25b4602822f048e22ca602cddb0462338a4b6cd991b0208ec65d485790ae25b4119824b198d25b665c823f1afd215e6d98cf9046237aa210c5c5084227544bf81db12d91556035863f000611842aa84d880d3019c03488569807412c4c981e112f1050e061814298032a4c1658a7e97ff385c68f82711b152ff653f82df13250d661f2835897df0fac7cd4be38b8a078c4b481e7132505f6169817c9773161c27448f19b62396c1198de6912316a41b84879802a00240b9480f9eca203c223481b8b4e170c20e87730ef21c5c1d686a10f250c862d38320854306a42e182a10ce610723c3cd9d0efe) (ReplayFast.packedGroup 6 0xcb2283c71f0c1912ee3418fe8896316b480044ad8e3e11ae1ed834488d3363c6c182371979119e04385150919119604381b8885306f42d78e9e883f390c2588d2c86d30fc41b4441b89fa235a137c8ed0fca24920dac5b50369089e77085cc83e7148c29040f9800e03e403b41c98b463f9a08ec59f0a163bd207cc5a118bd02be122822d1bd501761f98f0280770c0c7cb403786060242018cc451239001e23185ed0bca00440188211041e001c39d8656800f00ec0188011003217b42f28427084a03e436080071c8a08e46f04007806e004400c846301161094057846b023a12ec01885e50bda109c07c86c100760234108831d032e107c2338deb1a5e34ec0f9805d046a38b40d6841b067235d47398d610a72001a057c011006200642f285ed084a109c07c86c10076395411c8de48077004400c8463006e022c21384250076089c71d8e0d1caa049c2388e50807700442f28031041e006401b8463011617b421384250cae0c04706851b007500c6008801908c600dc04585ed0bca109c21280311c76072472a8657015e3834377812702421b9472c85251ca2349c26485cb095a255a057c463084e00c46d48011003200dc04685ed084e006411682411bca02bc71341c9884e00c46d484251c76004400c803708c6022c2388e51024e091470640318022006423180370116109401881c9044f11ac0938e1508ce38120e4c031002200642318037011617b42f28429084a195c11381c908c617942f686570022006401b808b084a12ec09385070a3e0a4c68f8e050c0a385a113c4630bca17b432b80310022006401b808b044e12ec093850717fd089e01b84630bda00642148425039300ec08d86db08c100ee70884651c0900c623185ed0bca072401885070bc500c601b80110032118c045842508d6047425d82c901e602342f685e91b6634bc11682411bd638b47ac8227035a0e4414d8031186600ea0e4c2c9003200dc2318429084a11a423584bb052607242f48e451cde34bc2588eb11261072621384250aaa119c0e4826f1c8d15566d9826d1cdd11a623484630bca15542f1c011003200dc231808d0bda109c21285e308ca201c307822d072a3d646f045e38bda00646d8822d0482379c0578e2888d310942f485e30c1611a416486f90eb2183c2328db1048238a2307cda50482388a234c4630bc6004400c8469006d182e16480110032118c01b808b084a1bdc7228db31cde12ec28f826d052634bc302c4b11261178e21285e9059200dc23185ed0bca006432b846b0bc612ec14945e988ce09146d245e39b6639bc738826d0d5e24e2235c46b1c7a119c72d446b88d6119472245df9cbe119472444698a36022a01bc4630bda179421384250bbe00dc3e386570de211a42f482430bc517a62ef8425084e00dc3e384630bca17b432b86ed0a0e004410982108bc700dc213842518ce36a2234c037084e109470284691c1900de2ef85e3006e1bb42f446038b82163201bc5e30d56177c2f28023002210942f08ce90bd21b8c37886d92042084c67d8cd719fa08440b986050cb232e4655826d0cd2226c3e6803704820cac670875719fd178638e85e08bd3109c21289c88bc710942138bfd19f2118c2f285ed0cad1786212842b17f1177e21384250bbe33a4677846519e5177e21384250bbe11b42398e3a8bbf109c2128e3d08d239422ecc427084a195404384908a43195424544d988ea216a09bc3cf026d10de043848c88331ff4439853a88030f3c20c42298bc217a434141ef87a63ce20f6c521184d07163938c5c81b7109c30e84d9110100d629c8035095a1f8c427843681030914040409589da3012040c063049237e2031ce2b0482384a01dc1971a7602546ba805501b61fb440181ed03de07142008d61035e38b2018c0631a7600c4046803b04520eb40e640319a5e385456a80810bb2311c1058db3048238b47bc81ad1ac200c46ba45d9876209740e689a7035e36cc1208e2c8453018c6978d3b1c2a00f401d8db31ac207341208031076238b46ba835f1139059e16b8f7081f71894301816680b3016407d82288ba301647c5458b8caa17422abc77f0d5a25922aac631115115362ec8c131339078e5f181e3133910864ea842112e627140ec89848a0f1b8c32b402d805a178a281c1171e3d139e60181dd1339126603a89f308672b34190c1d914650a3639c855a84cb12ac30284330a0d072669384671a4506d63ce8f08826f1efc1cc8b3c82230f4c0e641018c621b5c32b40ad87a20bfc20c4061892e3b3a005c06100761532001c46302221d24319874d0cae000c0088009001e002c024803f020219bc1138f59015a134c37186d904ca12643318c251db904063a683210006002c01f875100960192056cd011cb211b47314065906e08ec0da400b8006003c00881110c66118c32b83210ea21d243a680ad039200ec01e8101116a19bc397873d0aae12f449785fb00ca046c37286d1001501961a3854900ca139c2318e811aca36f458c83270a722d2a080c0651cb102b600181110c66118c32b83210e9a1bc4056803d1b7a090470c40ad822218cc23186570de21d34056828c8007044431984630cae1d34001810103921bc409b828d851a39643378def046e3862273cde3046a382a146c1110c66195c37883210e9a33c466e82350cde)) (q (ReplayFast.packedGroup 6 0x397c18086ab01e632643778f6b00a639fc6f6806b0b9600a423184731c92039406d86ac804f199472f82fb06021aac079802d1ce21bbc0138cfd00a609ac6f68231047636dc7178d0b0b7a0cdc3ba40279cbe0c04079805f004d00b672f80110bfe36dc1b18e49005a33f4090803d1a62083c10580590066186c72b8e7b04d600d46f68d63047a0ce4717402d88e208fc0168ded109609ac42985d11cad040e73b8e5f1c9212ac7388471059234f408d811719fa125469884c9047e094c58d8b4116fa0aa413983e7103a210c20340118466092c6f68cfd04d6004202fc6ef0de239fc2e58e5e80a71bbc73f86ab05f6172c72b805308da14146d388671bda214c31b8ed5044a1134004862d03d639f46db8361048e38ba014cf6b022e37b4698802904ca1ac2013c6ab09d6009c271811b00bd009e3728e770dde326427581031c9212ac13882fb023609ac2eb80271bd909c664c81031a0a36dc73b8541007234c426485e880bf13ac2718e5700be3dac27f8ded0bbe369a013c6e51cee13ac5e184e30d5609c467e86b3046236dc1b181eb1c92009c13242719cee326427581031a0a39247f28db709562c8c4e58271024234c2359c4730d6339241b186ad846236da325c2fb058117ce3a983428bdb105c54445e984e226922f2cbd51081177634c86f8868311e41e04069800e0fdc12e83111002192c0e083bf068200940348b788b17116c7c8457788362a222abc007016a260205dc007017622ba29bcd41195206646574467800e185c5844429980a2b8a20dca2103c229fa20bca2103b62782108c71f204d03e61e18fca800f03e448e821108ce001c20d439190e6218215ac25d05e60b0a137c4f904cf089c2234211800e03e420b891c8023046c2714007800e03e448e82111889001e00887b7000d08460038fa30023232c07c891d00221aca011c7b50275007e16d83ef1ee1004607c891d0a6e03e448e8267000e032c15a80110aae03e448e8429042209bc492890712421e6416d83ef0d0e228c33285af18b500662da84468023001c15a85ed00220fcc178825d07221772008c0230032004400f89368aaf0fcc17888a68a0f0bfc7c94211800e0bfc3df85e5002202441cc82110cf61c4a0f9c0c1051d00c63d38eea800f07cc003803089ab0bdc5f344378f6a084a0f9c5f30bca07cc2d785e901f2001c48e84310d6510ae3ed8231049637c2213c253049232fa120c89f084e0904122822d1bb5109e2bb822f1199107e3df86550ec503465f68090800f109c20f80070022007c45b85af01a2130462d4427883e03e426a442587de20ea20fc0070f5e049409385e507aa22dc1ce8423076a06e4283842a84db03ac1604007884e1094003826d086e107c136848f88460e743da8ff884db03e448e86b304da03e448e84311889104e1f982f90825107e62b826d800e179400887e304da083c6d8426d8aae17cc2f2858b0d061f8c15a8011003e1ed47f4841f01aa09b47358e651a561ac44ac8939015223fa136c7b50be617942c586830fc6107c21284270aae123c13686b9124109b615a8e6704da1ab449c426d8022007c138826d1a52384c09080d08aaf03e448e87e30b16099c2128427091a34146d885f30bca1a0c15a87b518c2107c3a48e5d1cbe155c730441f8022109400f8fe91cda035420f87c71a591f96333847c8fc71094213848d01f2247415a84e31e8e1f8c2c5826e8fc70ad42138849084a123407c891d010e20a462247c784e224c22f0cdb1183a30d215ac2b501f224722eccd7b1b0e08dc65b45779b8e08cc6fe444b889615da15ac7c7056a176462242b58bb20ad401185e10f9b1a2c5e745d9856a1764003439187223ab23e3c2b50a6e07cc20d4037872e00da3b8c17103a91c866c98dc304723612389c3d11b5e02b236dc2df03fe343236cc7a71d6519be04381308bef33ac23b44d58a6e2472214c5b512490ad62fb82b509aa10a220dc66f121d0ad62f985ed08361aa42fb80070db2128407c891d084e1094246848b0e2619bc359890f084e007c1f983d3073a104c75682b51d3a0ca236cc0f9123a109c21286d9091a122c36d8713810e105c1e98adb0eb2362236dc0f9123a19bc3598a61121d1b66284891880bb0bc402e46d787a61b463da8e888bef03e448e80070bee14da137c26f11b613d44ac4007800e01da2fbc425084e14542468087006303e401845378da223b220dc0f904ce2472137c4f30835099e1378267082f238c0f3890e84cf09bc01187ab07ea2ea436b85f30bee007c7608c45037a0f4c75f841705fa0e6413385368daf09bc359c8e303ca232a137c4670cde09bc359890e88cf001c03b8427084a119a359c3f50d65120e1fa842284df1df42e284830f560e7413786d183be232a360c7a3205511be2378ce68d671eac29f46af90c6221a346c1ff000119be0f488ca8103148c04382fb0261018e04080628cd319e47f441f38f723fa433d8c570b5e0f8400f8329000e245c213842503e5196638f87b506b9135e39084d68977050c7d184ba8ca7030409746318c921b32312c67b2041187e33c90208c1716bc1f08fe90d7e182a30ec3df0cf61dd2308c3df1e95183e0ff82dd1b0d182e33d83288c0b0c0c7e945e98d06316a215c0230022109421581730e3a2fe22f1c7b90aab19ec7e24521966a) (ReplayFast.packedGroup 6 0x152a0e2c3db038918e62d5872284330f3410c402f8ece00ba31bc3c9174d001e1ec800687430e845ca41dda0960772316c395177d03fe28780ff020a07040df845d0aae009421f8efc8c4f125c28784a28c370f541fa803089931c7433540318f4e1324018461987ea1eac16244d78e060d8c26b418f83f607dc0c7460985922404220c59f07be1104304459f87be167a304c1f903f612ec5e641f387ba07ca2f4c1fb03ea28aa25dc3ad068217a425d8f8d053e17bc2f3847903462ef432b84bb0682173c0fb81fb03ea021c44a8609028e1c7c1cd8342828f003c01081468c132534175895c834707dc0d186091ba608cc70e4609845a09146f845e9875a173c2fa85e70bd217ec2d78fa302861a0c3aa877a8bff3e3414f45fb868217e67c681a68bd30d042e781f703ea09043a98f8d0812069a2d1c1f703ea17641168243198510262d78fa30b450d063da83d503f207ec1a0891f0b9e36e41fa8479124617d42f783f50d5207dc0fa89050d0e0b5c6e28df31c4208bc2048e3688f3247c23c85c50f2e17a42fc85fb07c2069a2fdc79708f217142fd85f98bea179c0fc81fb07aa0e8c1fa846307821d2c3ec45e988f21e6449144798bd21e5c2e785f50bde07dc0fd85f91f1a253c1ea8db91d1212ec49e894712c20b5c23c82171d4e0fd44b186a90d0e373c17e8409126a0d845f289428bf31e5c2e785f50bde179c2fc8f5b0c1117a63cb85e907fe17fc2a081a68bff0ffc1d685fb8976069a0a3c173028d12ee2e785f50bce12ea2f4c7971eb6173e46482db85b63e3407985ce8bbf0ddc1878bde8b3f19ec60b455583ee07e42cf42db9f1a03cc00e82db0bbe1ee462b83d50b5e155419442db9f1a17a42a0891b07e60fd41f185af1246241448f85b50d0e1e6427e82db069a228a2f4cf8d0bbf246c0ef88ea8bab16d400f457d8afa25041be893e889b114422645d18da61bac16045cf921a23240f4891a852f103414b85191f46069a14bc2970bea17bc159840d17863e8c6048ef5123516f61ca8b74852f10341d6811703f207d414b8fa318121dac7df891a8b3f0fec2cf418f831e0e541b544418882305a2d1c5f50bce0d741f087b10ef6050c341459f8d2e0afa29bc5b50f0912f63b3825b0d0e00ba0e7c5af039d11a61b48469075a07ec0fa83991455037e0fb81f51b26037c700446986d20fcc1f889011212242c482839f83ee07d4165821703fe35e215cc2b91ad90da60fc81fb07aa0f042bf802b069b199462d4089801e005c0468523011106660cc8cb4846f32fc11b8d84834311a40d08dd10462336a11cc6271afd07660fb81f51a8e351411c8d4e834707dc0fa8720833f1d341b54199847635e20c6cccf0462371a0a3c1470372066447041479f1a07640a3819f069a0e7c0c688e0833f068c0ed819f0726251a0d1c8e911ca07841c988e6828f3e340ec88df028e068a0ecc39d034f302448d41a3995607dc0fa8d4d046235520d0c243045a332a0cfc19f03ce076c47a419f91fa07644a7419d8b3e12f20ccc19919c2068c6554199834e06846af418d8332005c010819f072606320ccc199033a06846a1419999560664658419f802e00841b4818d1a8214dc0cf8cb08b0714942f785e703ee003c0fa8583010e195c12081271e4e25444a486490b760474797894b088a2534277842f1c7d160e0dc834b001e00842ce85a302e5142e2f785e703ee07d41208d871b8e195c1188087199d0da60fb8017004207ec1f8850b03ee07ec1b4435b8e560d6a198c70d066113462688560828f051c0a488f28afb0de41c189448a97062c7bd45118b7614442e7454183f607e40de83e10781142e5f4836a86b70c3c1ad45058e661cb402f8c28863319b418c87930af2160c3bc83b10cc50c661d683b70ef215f4331428f87ee097416181bd07ba0f0418b8319051e02dc06380248a071c9c3e440798b7e114403c4501896a15c429d44ff8a1e3e52272c2cd1dfd134e2dc8fe6899300cc3c844bd8b76142c2ea44b38e821cfc01644678e6a1c44236847e851f097414742b584ba0ad4179828f857a3a94233828e81db097405b80ed15b912ae21784b288ff17043c644738b5e3fa41ae8351114111b6350869b005901fe042807f0049118e3bb85790afe1e44753811e889b22e479f44438e7a062c2b0436187b61c7c4da435187be1aec1d287790cea00b2019c6390ef2196c01943398cb618ec0164337977a30a41d783ad1dc61e3c347805e809f0f5402742a98306061c2ab42a18b86127434d84e484e7011426184490c321dea003c007183109c6003871882ab001c0aa4265800e0a82125c007103508f60038442841f001c4bd41eb800e14020bac0071111058600384bc825b001c0964157800e197a02dc00700b5047e003811e829b001c1a84103800e11fa07dc00709a50376003816081b7001c822405f800e1c9202cc00702ad014e0038fc6807b001c7884035800e1c5a019c00702e900b600385fa804b001c01240278512140a008c30105f6004409386f10de633f4738824b047e094c6db8ded1c5e3e3c2de875a80230bec18086ab1cbe009c73b86e51ce200446db83630a9603747248cfd1a6211c411f8ded04d603ec72b40298b820532013c0270cca0c0c17d83011a7a00a473886f50f2e00446db8363020500a608b811b19fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1440fb81f5003a09040fd850b0ea60e0c1a18908801f01441dc8147001e022402881f703ea0074120800b0bde179c0fc80171282160c3a9894f0042021c080865712921b843768291125607fc6d884ed1296125c23081150245008602881f703ea02840c681a11d4e15f419383f7004206620a3c00f00a207dc0fa801d0482002c0fd85f2826719547bb400f875a01441b4808903ee07d400e8241001607ec3a6836b00a207dc0fa801d0482002c2f785e70f62195c043800e81bf067c2be408987b2102200ec39b0039008608e893b0596182200ec08900160074304811d05c21ec44a8401d80161d6400e894100161d54010805103ee07d44498445035a037c195874f072a35e46b48d9106aa251206fc05103ee07d46c78dd10466386a044c00b08160da2010c00b00a207dc0fa81af00410076005805103ee07d400e80218eb2224a00ec1af20120ffc2fc400b803a002c08e84408017002c23c401d803a002c20683f8803b002c1a0800b05b6235423c800b00a217bc2f381f703ea068c32b8087045a2252007c051031a16742be400b804201442cf84690112002c00b801d001e023406f85e71eee253449581fb031e25040ff894905b623540fb81f51b1635fc6d28235085e365c0b6894a81bf179c007871d189a2022010c00b05b601442cf846901122354495801d010e195409988e7128207fc0ec8149028a25342d188f480170b6c028859f08d2022446a801d001e00840058087026605ac2d18170801701442cf8469011224ac00e81f7001e005c0fd81f5011a3de4005818f128207fc06f82cb12763cac2be8d9681bf01440fa8d8a8113014408e808901be10146fd408980a2167c7c6801d011206bc804814682db16ac33c851f0dfa1d5c3b9414780a211a40d3408980a2047400e800f002e023409986550112068a08ec2dd0c11022600b800f011a19540448f8d023a051c474411d8b9604720a3cf8d00a2167c23481470b460a7a0a3c943001e00840b8895b02921112099c00f004207ec0fa868b02d9047602881f703ea384c6d882331b91007600e80510b3e11a47c6834a803b01442cf84691f1a0074495893504860784477401d83ee01440fa8237112a167c23482db03f6007446a88d90f3a23742aa811d031e233c469839f11a100760fa81f700a208dc449859f08d207ec0c78243003a1b8c6148146803b0144121801d0265090e0fa81f700a208dc44988950b3e11a41ae8fe90eae1b8c0c685e10b9610144a7401d801e07d40fb8051046e224c32a85e708ea3ddc2cf801d01aa16ac33c851f1fc908de0fb81f5181908b60fb8237045a090c666423783ee07d411b447580a2167c007801d189a168c06a444580a207dc0fa8d471aa608cc6ac444180a23862215c3ef1d250d2e1a5890c881b014425d854082db0f6c779816d08f5102616d88d487f3014422084690bfd04761fc811c87b301441dcc44108d10d8637786e51fd1051e0a3894d11f207844ad434b987a246a159c3d90285067612d88fa831f0e6c1b0411d9dda1cdc0c7408f877216143c940518696003c08e808f181e01443cb85e70cf2111428885cf0606168c0d3411d8b9e0674143834b060604720cec34b011e179c0078c290891023e2e7834b0a36023c26280510f2e023c1a585cf1fd20c04007801d01aa1b4a047c0510b9e023c28d8478811f173c35c85cf011e0acc1a5830303390d2e23c8050833b173c06180510f2e0672159c5cf024217d40fb81f50c5e215a047c08f0b9e17d42f385d90d050a5e23b85f71cd211d467b411d823a069a143c50f01861f9a047c5ab1ded014621583410bae1ecc2e78051024215fa028c5d70856173c2f785e703ee07d402885190a2a195c45984110812069a028c5d70856014414388b680a310ac2eb80510b9e023c07582971d4e103c2fc42978b9e1034378408f8856175c14386e880a307dc0fa808f0eb20142143c5cf03ee003c0fa801d0bf622cc2088703034e16ec14b811d01aa0a1c26c834a852f173c08b85f50bde003c00e829705663dbc06a47038b9e10263aa84088bf7173c3a984090bf51bc614b83048dd304ac2e746b985fa3e8c2fc406580ca377c6d0823119c9175e21585cf0d72049c09085d7068215fa35cc1f703ea069437486f11b0a08ec35c8da08de31ba40fa81f7034a08c412386b91bbd1ba60fa81f7034a333465f822f19ca1ae63ab835d0bf610ae2e787b10d721b4c090842b1fd11b4e45b86b98d721ec42e78303033b06740d346b9803a173c180800f01aa176618185170aff22dc0d3442b83ee07d437486e5034b10ac3ed8d85047e370a091c1a5024616b40d344d98afe3a9a0c6c1f703ea176426c818c8d6700d4359404786c6011c2a4428d8a5616fc22d828c8d6716a402c8e8c8d633df461546ad8f6a0f5411e466b8b561dea331cfbd1ffe1e3232fcc1f179d0ebe2d3871d0f6230a433b866d0eee1d6c1d7864d1e2600b2030c52d00c1168e38e9022877f0f8460d42ad87ee0bcc82182ac857b05040e3406380c636c2156c3f704ba0af410d83df077e014c0df82ac877f0f7c1fb825d077e0ad676982b48a0b0e6c25641818b82060219bc7a30a0a1c7419b44d98592168a238c47109b117a61bd8b828303062c0c0459d87b617a200cc799003114462ce851086331e9418c454b872a) (q (ReplayFast.packedGroup 6 0x16d451184fd003e19943da84371a0e28941158a27042e2cda019c45900662f8c261c2f107e6013a22cc4590c4a11a41ee81d10196265c4cf899909e616bc80488b7000a053c05b800f0986130435a873902d5130e2e284c300ed1166019846708b112ee22e856088b307a43128acf09fa0f740e88ac908d2032c80488b7000a053c05b800f098a1ad423d807f08b212ea262cac70b8a2b14261c52710a9130600786b50e9e11ea25ac4ed1de1100e34b86068503061400740338502196414083dd096a16fc3da8be10b5e402445b8bcf08063fa41ae83a501221aec0b580151e4614cc09c874b0066162a25acfd1050111ee007807f20190a065f184b509820a043ce847b134113065f1847b0c4a2f8c25a83dd03a2032c5dc8999132e26844c6899f09e60a26144801889771d4424844b583d20a065f1828115a211ee2349009116e053c05b800f0312058639a81610ac10a061ee8469037a1df423d85af201222dc0a780b7001e062422e856108861ce438383fd02d60f043a38281077d11ee2348e9706262b542bd80b7001e062480d42ed803213cc11342899dc23bc2089c5af06360a244148e9705da3f1408983d51a0e41043d7839d0846100c1f9847b18ae00d437586d50dca08b44e6822310da12ce04588b288f70a2418d82ed087f1ebc201839d07aa0342176c7b506350a262d7831b0512315c2f1826485130c6c32c8be1179e16bc62d88290512307c26087b5133610fc79b804085130c6c1ea87b51d1216bc4148c5b0cb2044c8048be1002a0d744cd8d7d051202443ab884d05da088c4494015802a00240b8405b8b5e016a23cd01f02260efa18dcf8d063511de1ef8bbc8633199c25b423d8f620f7c33d823d0c39072e34a86c51e6a06a418c83ad0e5a022401681ca88e70e9404443fb8d5e12da132c5a304c90f6638880de86370c6c578432390f60f0c1f3825b06462f52063c0c7001d0c6e4cd81e915950a2e2398b910f322e4a08ac5af02b61c7c1cd8c230516073a080c5c307b1016e23c83fb07c206f44a987a3022a0d747f487110e3608a4080805b1dae043c18d8c1f039d04561f087a306ba2eac08a871108ed04f61f08bcb027911e63d183a502d61aec23bc1010e66314a1dcc7a3077111d633f8675002d11ce3cf879d174911b6320874485db0b541768b4688d71efc29f446987ba1af2233c39d1d59118e343842a88270e74209425384a626a2222c49f10f911061878bee804b0094743443f83ca27c2206c3f50f562652205c66512251026054900e880b0fd436c43f98b5e178a19ec7b9067a024206ec5c301b90f663d183a501bb1e4439680dc877306a40b540478416352c02343af83fa1a72019c033031a156a1cfc71504261c7c1cd802d07231ce43af41098212084c1ed871f0af615e433b866d08c602241da870b0f1a1a3c01643738e721cbc00b436b813e199427f43698a1e3dba1aac66518510d463da810681fb1e9407e86c4814314c4314408f8f26023c1d680a10b1a19743bc434b8cfe1dea147c5a5051d0cde75085de864f187c32a8513000a122a0b0c7a300523fa431d83e10f4600a408a80350cb60582158c3e1066e0ac419381ce851b062445b80b98172032400740bb817622da0d6c789006504f62e185af037a1e8c1ae8fe903521c4438d813c81570f8477785a9037a14ac005828d0156411c39781ac86830e6c1a34045808a3c620d9c15b06262b5405d818900f606ca19cc25b08550cde02484db1f860efa195c7b1006a1ce4434432789860efa0c3c5af030d0bd61808652833f03ac07f41878b86067a0c1c183030e02ea16dc7a3008109ce1f08bca8063170c018400587c216bc13981cf009200142248615077d09061c78240855314ec0a081ce853f12d41c8853a839316e40e4428f892e02ac29581c1037e0a3c0c4845d1f490a3e028800f087e1512138c6f90e220162132c8b7183e1f3209ec157035e163429a813d2011092e017880c8487021c095423987b61c7c0c940af815e08e211dce331a0608ec6f84241862211aa11ec25d05ea2cb2005c28d0b7e16a40de852b0ab61174055849d093e002a11bc14f0175025604a8076846b0f1462c422d87c23052107c6650f2e3fa20fdc67b0df100c61fa83d50b5600c20fcc39917c205ba0fbc1f719c208c46cb41f7845e08ec65c41f59afe091c6ec41eb876a3aa20eccfa3201608a47f441af8c2606b632e80168017002c35941a780161ab20d1c00b075d068600583368063002c018419f8016186a07fc00b01fd01fe005807e8333002c154418d80160ce20bac00b08d905b600584b28067002c019416b80160d420b0c00b08e5055e005846682ab002c1474069801601a205dc00b017505360058556800f002c0034147801609c2096c00b06e5048e0058154823f002c132411d8016092a08ac00b0479040e005820e8203002c0f540fb801605d206fc00b02c10376005812c81b7002c0ab40a180161b1a044c00b023d017e005814c80b3002c0814053801603ea028c00b01b900d600580da805b002c02f402580160162010c00b00a500760058034802f002c016400f804a002e0058f8d07b20d2a005c017001e0f6c005400f801e0474028801d1bf5002e00b83ad001e0ffc02881f703ea0074120800b03f6037a00bc5cf00161ec4005800f023a) (ReplayFast.packedGroup 6 0x3041798ea5039e19940a0853a8b9f22144108ab50d5600cc2d1868b204629fc5648aa50e1a0dec2f0457d85f603ac2e74541807e13b42be8ac48073079c01c85d50b26023456784f30a82074e81b85cc8073079c01c411987c216bc17d80350f621a4c326821d05821bec08c81d2896f2f140e74039910a217c2f985d5007e00e4279873d1f4622dc53f809f0cce12dc0058ac9085e03ac2f380768073175401f8039159d0ad61fb81bd07ba097406082b48beb0bec01a87b10d26193428d86fa8be7175403a45f18be21e743cf8afa8be32b3c3cc8ad08bdf0e3c034408d807e00e617d80eb0d32146c098812f0b7240cc01c808c8bcf145422645e1861e0f245ec45b981d616e22efca350bb31e6451b45d784b2405a2eacfef007d173e28d89a28aff03ac34c89a2855b03ac156457d81d61a642dc457383b628da06bc12f026200e406a403f807e186406b456593da076c51645578cce144e27981f3102a3d92104c3eb041113864cb81e513d9082610b887e81af082406b89ec841300fc06b81db041228b206bc0d713c600fc06b81db0412288a16bc5c51dce267a0f9c59310d620f42b940d781ae082401f40d783e600fc27089f701ae1e644fa40d789c2273c27089f7182617144fa84f300321a1c45f87d109ca17b417e87b517c2035c0b789ef13ca052c16b8d5c89c3076c2c98a35146e13cc00c87990b6a089a0f9c03f03e610043dc81ae8803278c0ed8a2283e717140f9801f04ca15320f9c03f0f7e13840f9840104120c0c3df83d517d617142f682cb1fbe2792200c03f0f7e0c0c04883d509c207cc5f58be103b608240fc8a21144a28bc16581ff0292351a1ecc2d11225035e57f85790af60e6438a871f17c20f5417e857d08021ce41da875d01ae18d42b241fb8a36037c37c41f38606146c0fd411187a603040f989db022107ee30e83a507b207ea270c71f0e2a10dc1cc8fd3005a1b9439c875c899b0fbc3b38bd2891707fc6a3429597c2299a052c0a701490a4e28a87e084c30ed449440178e22005a104c7b5035d00f60108475052a0a4c130803d0412005a0c8c7a7032111e657284f915a500fe289803f03ce27b2239c0490999031e01e80c6807f128401f418d8be206321afc35f045511260218478881b1e8c239405b89c2016a1cfc7b1073d0676168819c851b061414641f9873a07e21b9c7990aad08ce1f6823284230e6c108423d8e7608f20e5c7a5039504263d1810886cb0f3c206435b86ca1b0a119c17b06b501a61eb8068839b168c3e641578f46055a01fc513039a13ac27684f303c2079c4fa87b1007e06bc4eb403f88a2195424583730afe112430a803f118e1ec43b986fd10ee08ca295c3e707d22a82289c0750b0a144a293c7670a4d144e0e6843b958e13cc56743738a5616fc22885130caa3cfc5ed848b08760dcc06f8e8282af1c6c0ab41fb8f6207ea2dcc5150d6d167e3d180288b17164c2c88a168ab70b344fe452784b60ae2272c6670a4d07360e681e717c601d44f689e31f46278427289f70b6a156c4fa85858f6206ba2adc667053113963d181ae84070f1427241cd97c601d45498ac70406156a091c3dd01820c040e6812f01ca03a4091455b9f4606bc53f87a30f6240dc2ad8ad08407080c03a453b922a14ea101c797035f16fc05585af201241047f4835d15fe05c479286130e2214cc2a2849d035e0dcc1014105820a1ce4226455b8fca2b3a15cc3cd03760c3c15c452785a21b2a0c6cf290319146632f88b687a31d3c2af42ff815a0edc17f83d1178d13462de822a86bf09ac7c7835f0ac10416228810509a10cee440833b0521134622885bf0d6e08cc45c858485e3109c68141558ac2156c7a1852b0a4d0176178805d04360552129c18b04a5133652484cc851f16fc14742538b7e1f5c3a184d08467114474e40af815e362c6e582331c2908fe01f876484631dd428c875e807f122c01f849283ef07dc66f82311bad07de1238c6883eb162c0fb81f4807f00fc617423b8476094c672823f1bbd08be6d8859f049208bc6f4459f9c5608cc6eb45899c5208bc6f343c18b120f022cec1bf100916367e18ef68b1707dc66345858cc21aa22c1cf2300ce12ea1e0c7090781031e00780c70139111612f84448a07169c28140d78e3e035a2bfc48b007e124a23dc313073611ea1a2c4751845035e1a289d101ad15f623a821289bf114426f455d87d20f94561455789fa17522aac5950b22296a2a2c1bf12650d2e1ef871b069515063d18eec8a7f0f7400780c702b20752288c4fd09ea2e220b5c5af0e7214440b544718af61f7a129c253047511be67a847108de38e229ac3e907de2cca293c57b0a661dc212bc45b04ad144639787470a21146639784748a2311d41df450b8ace1572140c1890501031e05b80c689b70c5c5e644d98b22164c56f41678e960d72019c625159d007e2e2803309ce007c0b386190b8a153427389a10f323e644cf4285872e2a9c38f84370f5e0a1461044c5842e0d5a0b3c5c50066139c30c816688b32fcc71b4167803e26845dc85c50066139c2a68f99133e0f441ce8ead131a0fbc3da813b1a0e265c115899109e6085c0b38ddf0cca0de421b898e803f1714019854d09ce077c00f8f99146a1e6430c8a36803f171401984e70a9a077c1e88619073a3e6451b8ead146a))) (q (q (ReplayFast.packedGroup 6 0x11d2132c25d07ee136a0c9c193002a001c0f38187158d00560038ae7000e00540f38ac6802b0054003800b02222b84132879915c909962da80070aca2ae415d85e902f61cac45e8aa90f9e05a42a98ade802b001c5738007032609943ce87970b5e1844270829d002a2b1a132c00715ce064c3458264853b1384563830306790996005800715c2079c00384e1158e2aa418185e9053a0fc455c4261937e028c58641d384261c7c1ed873b0732098455341938aca001e0f38006815b26243cc8986800f02b400387970b26002c0e9819307c23fa41ae870d0c26061c5f1900915963e8c0a08a7f0d06196c4a98bbd1dae2a945648ab507922f5c1bd830f1f8108ce1e98d888327074c0568075000e1e5c00585c503b615340198405146a36e417e8a230bda199c0c98365144e0994512419387aa1f540c98ed70af21c6c7a88fc483a702b400384b706e208cc2f880070f2e3fa433283e103a636e480488b7151a2bec5508141013e196474482d11566244c2244233800e02b425b85f1000e002c1db85930f321e5c1ae870d07c219645f08ab115da2f5c437882b1d1208cc2244371815a12dc00384d50b5e0dc40e944d58b5e1e641b882d6898b29cc3cc8a70896f001c05685730f32129e0ed8a3488932b043cc8ac2876f2bcc3cc8af4815b072c056426582f604620d2c2cb1221046612d830f079207fc0d282cb17ee20b2056c3b70d1602b41db82650b26002c5f18acb15a229fc55290212046168c45b83c90cca1c34564809f17ae21bc43a882b102608cc55a811920222a4a132c00704ca181400ac3d30f2e3a240f78303134e2f8401a90090c9a005411180ae88770e1c6a443b7815a0edc03a443787b61c7c1098415871e0c4449443b7800e1e5c2e283d503b617b42a68afd14460c0c30282cb17d63f7c512419184c210da056c0070f2e171433d83df1fd21cec2a68075015a0c041db8bc681fb0f842d787a50d2a03f428d87791e6a1c0401686330c7e1bec2718117822e22da003c1e703ca064400384a700ea254c0c884a700ea002c56585b3000e164c20a843b0b9a22144388448894f001c1b2800b000e129c2d9818703b6164c2e289790bda28941e483d50f4e10146c482c90606288c51a825b09e6199c0ff8eb70b99129e0c3803288930f843d18bbd06ba1c342c244158396001a0c8c19100ea3e8c4c94191800e3ec40ed819112f106961f581a488071d6442b41918322001a1c0c2f30bdd001e0f3800686db098c06042a9813e129c154405d87520cb2003c00700ba07944c941719e4a0db40b842418e3e090202ec00700ba074e0f289a0834b0e04262405d800e06940f2805d04ca16d44cf898b09e6199c23e81d313190176005811307f2410480483d30b6a164c4cf84f30b9a220c74582bb003226444c683f104ba01742ce80da856b0f4c20a41a5800e304a088c3d50da1001e0038111034a2b440058fef1862164c57d84f30b9a221443d8aa11f462a3445b866704b60b4404f827b0792196455941a5800e002c0d282b50b6a164c56784f31596173455a885111050ad60d28111000e16d42c98acf09e6173444188851d1621ec4108019152603ac15a8a7f0cce16bc1f08245154a0c4438f8c23071e24a2122c3c905c20e1c0ff8fed04ee027c1d484b6834b044400382450b6a164c005840309e611242e688831d1600640d244498016100c2248fef1535112627985b50b26099a201cac115e60aec39585e902f622f455887cf02d210d457642458dae04420d2c2bb1fde2a42088c573001630c4003803300ea164c0ed8a3509e617344418e8b0806006426a8a228067076c51840278ba21b747f44007801604441228acb2076009c17d81a509d613b403b80eb0d3200cc32a807d026204bc5e186f714fe1db400080b1000e07fc55241a595a2164c2e688831d1616e2013c0330baa146c3d880350d16408445b9041089219343488027024223dc0d245d58a361ec401a864d0b9f1a4437d40338d5600ca1c9c6d50dbe3fa2122c07502230c0c1c983d30f7e3f4c75f83b70222269c01a864d1c3236f41228e7487270c0c0ed800b0f7e3f4c0488393146228dc51285e9144d16e615d8119156916165528bd7159101f6074807c88070aec51343fb8cee19b4029400b801627b40f385cf00162b1a18cc7b515fd073e0e7879f0f3228520e7ca1f0f3a284a01fc9fd0f3227fa005c03f0016073c4f483190f3a1e7c1fd4319839e0c645f143fb93ee100c4fa43198632002c0e789e9007e27dc2da83e90b0a27d42798075116e3e8c04f89e10cce0b9445186850b7227ac05589ef085e0fec25a41cf807e0fcc00585d5003e25a40ef81cf139d173e01f83f30baa007c0e78c128527145414986cf027220e22c2c58500e901f603e81308afb052c780454193421e744c9453b93421e644cf4519935e1e644d643199f0e00fa005c00b003e00fc5f18c1303a70fcc0e7cbe1154e1462060c3f71e1902364be80a71471002e01f800b0f2e406400585d5011a17c201cc6990af9002e0f385d5007e002c01c8acf1f0e13cc2c981d28073002c2ea8593007e100c81b85410b99002e01c85d5156a17cc01f8883110a3a2c42f88710b9e3e1c56784f30b2600fc568903707da1e0c3c287290d0a16e40058ac5159210bc06088b714fe027c18c40c187c2) (ReplayFast.packedGroup 6 0x16fc0b883110e3e0e3c4fd4171916e027c82090090e7a065c5e78aaf1e4a14cc1c283d1031e05c41fb8a9c818307ec24383e1037a0b9433383c507fe128401588b715f22bc404f879b0b6e203c1c48407108221ec410824504f6096406041fb87fe1284015813d0865030654e80c1155d063e1e2836480d30f844d340598f620e94016c61d0e2207ea013c02b089e01a401387b105f62abc1cd871f0426063c33b83b507760c54016805911620afa013ca89043e01a40158027057a0ddc55f42bd957e0c3c1e181ff04aa1ec45759025177909566b6814b1685087e227802b00d228cc073c5af07c23a1c45b8035046e1a4c073821f0c95009e0158069089e060c55780270aee0e0c17d8027072a1ec4047818304aa2bac16e81ff02960c2214cc51b0bb909565208a6b149a07fc16e83831b0e34441b18d4b1aae37d429c8dfe804f0bec2d783e11d0e22dc11b807b01ce086c09880270c9501a60348a9c844335b40a587fd10463c020d4cb010b5e0f8474388b7203a40840a0809f166219948024069889e00ac0e5806903522be41108b0f16160f6c3d8839b0e3e0e7c5de890316562c9c58e824f0e5610bc1be8b0f042e0952110c44f005601a40d48221078e166c0dd81cb15f21d9c1f382cd04b602a43d88aaf0736084c332827b1116205418687d3057a12b2110c22103962be41258a4d07b61ec41cd871f073e085c5de890314de29ac531824f0e5610bc1be82559c4a3ffc6ea422194aa40745a641a9889e00ac0d4824b0aed0866187876718960eac3bf882f17dd06a603483e70056072c166825b0646166c05482210ece06a410c884104062afc18782170531088605481bb04b60b341e183e700561aac5bd830f06ee08843d088c51156095415c888b06aa2e8a12ac0a904b61da410b81ff04ea204440a880b10461f4c12a832f1ada1804387422184b60b341e18203108221ec110432381ee28ca14cc25b059a0f9c40c882d054e1dfc1ac40f787860c742d783e11d0e22dc8118141013e1c3459c820f01ed092e28d85af07c23a1c45b80351df208da107c25b059a20944108813108209ec107820280d3113c01581cb00d2092c3d88437155d092e1258a8885231ec4047424b878e166c1f382cd04b602a457c8767043206a442082030f2e023c5758d6d0ffe204c110c1ff04e906a616683c703761fec19181c680d3113c0158a8900d228cc80e8aae80d301a451941838f6210da021c5af07c23a1c45b8183046e1ec47f4866d0cee00d41ca8042811f0e5461483fb176901a62d783e11d0e22dc11b8183013e05041e187b11fd20d74332870d201e204441180f70cee19b41ba80350087014c110403d8f4a146c2e18f3500ae2f0c271863f011d00ae0158ae2805f03a4007402b80562b32010c0b300420a0403d81b6805706a42278af7005600bc179803d06ea0ee41c18069155d00f6179879b1f460fa451982eb078e101c41f884110860ab40758e8b0ff61f4455f82bb15e207141568abf05762bc407582f304ba0f7c3c08729085a092c3328eef05223a945758043013e02cc0678281007a2aba125c6c90d961924275844d15b1071634282c11efa159c2df86b10a1505de28a866e805f00ac7d1802f14660e0c1e3859b03761e6c3b38a9d07722abc2de8241038a2bc40a08aeb0fd616dc29488bb0ff620d40e384a509520a62017c2eb0f363e8c1f48a33078e101c41f882b1d160f7c3be8a9d0d0e111c3f587810b622bc439485bd157e0ff410b802f04b20ea41ab817704ae11c42af8531068a0f02015c02b15ed02ee1f4884680570fa43cd824b05d602ec3c58341080e0dd41dc8a890cce03e40158475155d0d063c582eb108221ec3fd8a891466199c054859b1fda09e40e38aaf03fa050438f834081770bac45b9009203a027c0a080bb167210745448705155d11d61ed871f0622030430688990c551076587841d03e208d220ecb0f169a10263338fec817740240a780bb00f60b1445b424b883a1024125441d8f360fa445b901d013e2a745448aaf078a199c07c81f1202110360c581b684971e6c3c58a9d151228cc55f82d90d0e092a204c79b0f160fa454e8a8914660b64343866704b602a4204880f101a16dc40b8af1054e08542a5424b84b6092c204c667081100f638a83df04ae00f423a901b0af6308a118c3df046106a60d48acc87730df455f4391824a36c218fc3c310f61f2c18f869c835306a400b8af884630e4411840178f46005a03ec51500f906a657b81a90dfe2be2162c395030606da0d4caf9058a0f1c2cd81c30376113c2bb8a9d01520b9433385c307ce403c40a87d3107a071c3d186c1157e0ee45758ef303522aba1dcc1410296090c5578ad907361192162ca33089e04f453a8b49165e22dc8048fe1000a199c04f82371746403c03d8815107a090c5ce825f8a2a03d2121c4ef0d4506a6187857704b60c1433181ff042e30fc540415782a2057c00740fb8a2a090a050c69b01f605d40b680a08203097c7d34029858a1cd40148157075a1d6c7c08774802f0e941ef81a902020ee41da840d083a005c3ba440d8af619d423a876f081a1c2a25bcb1701522972227c9f30f8211264f98f5f1b5a113a1b2c3651ec90ede7af89f286e30dc42ad8a1286e30b6416889f886cb07c4101433d9432210214ec76b09f6)) (q (ReplayFast.packedGroup 6 0x133c601404987360c4c287871f0b56013407480e502ae0534007834700963bda010c3150b8a1c7c18480750626140c1cd82c715922ad41f5804908520c5c5688019048a230453f886b040e008481b84b5020211ec03b43178f46066a024c31512be40dc024431597c64074601416d879a199c054851280930134024889701b22b441688a7f0d0e0ce2026c5bf0b5601340b64309a03a0acc00542d185a20b641668a8a85a32b3c1688a7e857b2a3c157c2af057a0a1410942c78e3e0f6c1cd831108861cf42a589d106860d6c3b042bf9446077c4c642bd9526078480e8a22855f2a3c15789e3056f02ac0c942af93c60aae0c985c517c60aa6159849885430f6c35f4299940a001c5b3429396b21e645ad423b8f322942032c0651a1608ea13ec799048b0b44122427193f20fbc5098371048908863cb822084db1e7c59442458b6a1a1c3338ab6844316ac57f420f8a46124a104c30f07d6148209fc199027e05320fdc51f0b3102266c98d0b0c46342470e8bf110b100be2878fa7005e04aa006c5e50405002600680090329010e3d482a101123cd2016c1ff151100ae54481ff155d009e013802b05fa00b47a487b5005500b6013802b05fa1ed41d283510cf600b2015c02b008610ca015c027005606a618080598cf60162015c02700e2009c1db87b7005501c6062868103f5010e7d1802780e2010c3e2804300e21ec40e98027032e01c402180378d161262013c07100861ec41db80370d1610a403880430f620edc01b8027159900f634a803c8267148c098410f821e0ada073c2fb0d3209b2021c071041e00ec02180e70c3e15da073c20f00e200ec0218b17032e009c591404380e2010c06f80e681ef3a3c10440df8cf21ec42d587730e2231345d5851f12aa3f9406f80bf02661bd2073c20f00e200ec5ab8197004e2d92021c04300e2083c6268fe100762b3410782a900e1010e03887b1041e00ec13880430b56187c33c82590ee61c340738b39007614d43b38a9d12c20f2412d8abf03fe2eda073c0430b5601c43d886790ee61c4435f83b1175609c4107803b159a0e5428f824503fe0e0c6d080df1e9a014c3c34043879201c4107803b008603dc5c68b8716e20c3c0738a5d16720882073c20f00e200ec5b880e705262a7207bc043041e01c401d8197004e2ddc214820f00e200ec07380f70351010e1e480710f62083c01d804305562e345c38a5d096e35b43ff881303fe069459d82fb07ee09f4332829884fb0f242eb827c8557083c0388043055300ec0cb8027085109c60388271175a2be2138c071039609c2149c0712042402445b86650282027c7fe4271841e01c401d8197172e009c5d0424586a612220a9c0e3207904fe18b8153027d083e10782710bd9083e5578071041e0c0c1388be102de113c1ea87b91e722a745f582cb048909c6107807104871ee4181809106ba00d43ab8242841f126403885f5041d09663d882fb0b5619e428f8bab04e21dca122cbc10915083e1078b1716ae07fc59d82cb14220e1c12d80710792408481185a30cca1c345c6827702922192107c49900e2408c80488b708921c340a0809f153a2a24557838903fe0f1410783328487146c2e7421f9e66188c09441fb8b5613fa038c1fb00e2084e1cc819187aa2a9c38f819083f70d4403841af899a22ea0d6c06f1815067e1ca840c831b0c140974147879a3a52038c071159902ae2d5831880e32bdc03880ab07fe15da00ec50f003901c603880ab06410286043851d025501c605081fb07fe00ac055878b15f2121c0388abf031a2abc3cd85ab05ca143c07583b9046a02ec4218af10fa2188403c86850d3e1a9456c81470c922eca0c6c79b14660b941bb830f046a02ec4208af11042067c2be8aea80e307ec57c848713e602841ff802b015628cc2d5878b00e22abc1c68b2080e31e6c172838303fe03e441f88411d1621ec410818d04b20ea41968141029601c45758685051e1fa43c2407181d6143c1fb862709c60e54163846500e1063634e836b04e902860fd80ab01420b943c58af9153a2afc3cd84bd107e0ee42038eff07d22d22050c18d03f60ffc01585ab01562a740d68aaf071a0c4405085bd15e102861ed825b15f21e6c17287eb117621ec05041ad953a096c57c879b090e25841ff802b05ca1e2c0d68af1035e20fc07c41af953a2be4343879b090e3a2c40b8785055616c406c816d892e05b20d6c25b0f361d9c17285b70fd6109445d88c310f61f0c203831f06d60e820c6c3ff015612620b6c5450b7e143c3138f31031a11740d740a198461c7c33283af068501261ed85c10b56125c287804d0a8a0394074814d001e3e5426382af009219cc02580a102da11fc3ca876b069101362e085ab092e143c7b78f310a8a0a8422e814d09960abc0ba816d0a620134301401d8c72170c2d58f6f05421a840d68175003a0ef403040c18b8603ac06041fb87fe047c01541af829a3e52055c3e1028602ac57140c18d4e0da2055caf715120ffc250802b064207ec0608bbb05ca199c1e283ff094200ac0cb9009116e2afc57c809f06fe1e6c203818f0176210454e8af101d6217c43880ab000a2bac0d7829315b106be2cb824302e215c4154417189de12aa060c0c107fe1284219802a818316bc0fd866707fe1284015819701822be43cd81af0156) (ReplayFast.packedGroup 6 0xc140984079823e038a01bc31f0092058c06085c50aee0c7c17283c50012021407183230b9a13ac27c80770b3201e41c181ff009a365c01b839500dd058e0048085017702ec06080e2812b0fa407c40818596096c0d28277013e12bc09586231b6100f61e48c0514ce28a419c80a91ada1ffc3fd8813110a00f419185cd03fe069404a80811525055e5148339063e02a46b686670ffe204c7f64151807a002404285c50aee0f2460281e10646054451182cd04b60e0c0ff82031082211443d886b034a09dc25785cc82a30c8c17d8133012a173417d80e307d20c8c4418e8b0f0a1a1428d89a301ae0fdc0a94133810e04ca094c3e7010a22343e1823506ee1b04037411d9f0e0132084c50f01bb002405f40cf9452033c19c40bf810a1714628857681770fa444680b58f8603e2042caa503c22892041c7a30e3a047406e86150a9101ce1e1803786ee02ea004c0090b2a16442c9803700e6020c0b482b313de07944cc4083806e171424c831d01560f3c1888c1280e7064c4ec8169142d00de004858f1d2e16442ca84d7145d00260c8800917c600240c885c5006e0024039800b032606442e289f513e227b424c84f30b6617344418e8b04c6254c0b24073801206442e282a880db02fc28e80830255002680e800880cf13b423c4009801208e40394009801204240394009832201cc18e806d004216cc15785c50aee0c7c168800900ee13e4033895f1809019e2e688870fa2221443d825b02da199c2728a290d0a1a741cd871f0f4619c40fe8c20801301cc4af8315010e0e6c0db831d00da00842a781b902a20654033819100120c14094407383220c7403680210b660abc071807300ee09bc18f818303220c7403680210b66038c157807300ee09bc18f832d118221ac2e687c5012901ce0c880e3010a060c1c68315010e0c7403682af07de064401085b30b8a15dc12d831f05a2111c3438245085622fc60280d9103a028415380b5033208540d8807302ad021618a80850a46021c18e806d0042153c1cd86e7037206b40db408583220c740368021065a22fc40e88bd0f9e22ec43d80e300de1cac15783ef0b8a15dc12d8315063e0b44343819d048a0a9c06c8c050142058c2d5809f0672308c21a8665069e063c13d83cd145101be55a81e1144d01b637f81c103220c541cd806d063e01bc199839f009901be17d80870a4640b418c406d8322135c19c83230b8a15dc170806d00ee13e43248ef1110e0f6c38f87d10d9a1994333866b180901b60c883150b8a15dc26b839b010e06e40db8085013a14740ab806d00de07d41b1848c810b021460240e386422b42042c66709e60e6c04381b7010a0b8419185cd1106221c74587d10e3e0cb4366804d0c8e0a043b080e30ab20d9c11381f4867328bc0f08ac8866701dc191832d118221ac2e684eb09f20c7c17d857e865b30e40f08c3a864716d481b832183c228da18cc2fb010e148c0dc831902610c7e51a80d583c22b3a004c009186e3b2c06a404d809a2b2a18cc0e302ad0c5680e8314862f2b1c0f4899682bf07a44c5408582be02140dc43158322300a110cad103d226820c8c31d032202ac1e7822106230e6456d422183220882184c99103ca279a178ca2103be262a0c8c397032109060b6821083830e6c1ed81c104810b663988fd8858f1bac3798fe8856f02944b68a82848f091c1788ce4848f091c5a28da0848f091c2138dc283830c4444c815703820db2113c4910926223c25f8226855728743ce8a0e851327dc3ce89e884c71c7c1df83db0829036e24b80db08b616fc08184e8813b098c071849b016a027203cc0eb00f10a1e284849284e3125424983631efa100a118c493092a3df41b18c1084530bcc12e83d7124d089e1318dc081570af40558221040f0e643da82068443196460941cf8b6613f411387ea8157088405541238a36048a055c5c517c60aa403a868b12a63e8c0e780ab07ce27b44fa89f7048a2782110c2b70555084e5048799141505964f382bb13ed02ae5068271142900ce01989f08043008405581158f72074a055c16500420af457980ab15c204541098285150d084e109901d02da28c2109c7970f323ad41fa8af48423288451b8a3507de0912103c09105fa084a097c131025e01ec0a641d598ae002a0b2c02102ca0e5c3da871f0462084a07bc3ef01ee14da0d9c4f9146e28bc2da8288833731944cf4165804202ac005415b894e27d2010c02100962b2c0f0868b1461045600389f08097012c010839f0015041612d82cb0f7503362d6828701861632025c7c5004101262ca8591145d0086010804b00922bca025c79f15960126110800b07361e5c2f8871f033500860108af300420124565804b203a01360f08a308097064c4f8404980420af456582d906360f6c38f889712be19ac5438c3115ea199412d83c50d0e11f4407842b09f2027c024807501b203ec56b402180420134567800b009606cc0f4899e809b008456780490097078451a40498566012a010c2bd00420124005839b0b8a1c7c2818317019a078460284e7145e28dc02685b5003201dc460886b096903361cd871f062e0f6c0d98115042216bc0ad83bf0c2e0754114868302ca033424e8a3c8043008415e404d88a214540828087091a03a4072888f02ae0d1a024c5c500960124154404b97c6)))) (q (q (q (ReplayFast.packedGroup 6 0xe0c203884110f6208402e8274811322dc04f900903d2062c0d5899106560f941bb899f0cce13cc11a81f31089020e00481e9131d00de0009009116e08dc03d806701623f84036800d001200da03cc59309da10bc03c88850b9a15ac2b4829e80f3217c4388500806f410414088b7013e40240a0800507c216bc0b081b701060e542ae8375078a00dc03b808915760b744898bb100f102262178fe31c99020e804814f20821ad42608166806f0f145598aab0b6a0b74203883f108a3a2c43581b5096a00da036c00d062e00340048aa90002019c80488b7028208dc03d818900d901e619b807880db0f140db8375072a2ae416e81ff061e0cf403c406780da019a03cc3e518a901b609e800080cf07a4036806706362664294800d062e08841288c310002402445b8141013e01e44cf9021006a408c332864d0e1a14f4437887510e23a2c40988850d2206d415d900f096a1ca44c8898d00ee0874322407989e601842e6406d9fc20002033c06d00cd010e021811d10ad01b6125800080cf00047f0800d09b200046188009000a402445b823700f601b42e684eb01ea019c03b406d911a1f0c0368aef15560254576406d91063a2c80488b7046e01ec00284d900da2bec57982bb058a2b02036d009116e08dc03d806d09d613e407a807680db221443d9009116e027c0a0806115c21024556406185ca22343e188870fa22214438887b078a14a429e870d077e199413d86cd04f20e9c1248234805f12142b082b108ba02e4758400d801a00bc0af8a7e80af0de419740378e521ad403b402f805e187c000402f800200dc0048069159e00344c982e7005e2a9201bc00d03d200244c7800100d207a44cf82e5005f0c2c7ef400d8002050c1d884b1029e2f74061815d0a1e3e9c017807f0199000660180790a360004075806d006e003400485c50aee02145498061034206ec81b805701c5018660281cb0152033c3fd88850ffa21cc3fc8e8b0672052c12d8595037640dc07184b50ece0fbc03b82b90f0a2ad43428061009a14a422585cc80db01e4000806d01be01e600080d9001a00dc18f8c0301d62a4c16885c50aee096c03c80e501d200240428083180a054456480510021020e00080d9001a0c7c60180eb15260b442e2857704b6047c03cd03708c62b42036c50d012d01860c584de808719541268395046100de514800d83c2003200ecab11566006415e400d980628840008009144a00340758a2307ce096c166800101b200240ff8383040620fc3d8881701120a94082811b042a01bc1ca8064801b00345168a3514420024512800101b200740758a2307ce1b040378377046a20fc40b8104803b084400e400d801a300a00ec0eb1445003606f800d023e0c8a006c5c50aee0c7c172800101b203ac511825b08c6047c51b4001980600040068043006e17142bb8009010a007481b800d000228a45688a930376015e1f781a30f621ca40478783035e01ba00ec00d00020074021c51b0d2a2f0c02b87a90086194482386f480ab07fc528401d801a146c01b852b003a00242e28577010a078460283c502fa288c1c181ff080e07c40404037801a0bec00e813305f6146c073869901ae138c009849f0c86118200ec001189a0032008cbcb075a020a006c00d159e29fc0048aa51452000401b8a9302da30142d280110b86143c7b7801d076601840ba843d0cfa3f92008cacf145205b460283cb0b2a06ec071832304de109403b830f010e10e428e80a100222ad201bc00d14522b3c53f8009154a00dc602866709e602a401ec1f3102a3fb201bc00d159e000401b809d010e10e428e80a1091a115401e4037801201dc27c8036807b0534297898308aa0142008c48d08aa04fa006c001001217142bb808503c20c7c0088c05007a288c108805507ce15b42b785b3009a0604037830f06ee003202ac4f30cce164c17285cd110e22343e887c30d9a080c32383750f460c9201ecc0509e6002404285c50aee00f403b80fb0a2a3ccc627403d8b8a15dc602866705ca0154026803d1f0e0c8a01ecc0509e6164c01e4055980a13cc2e285770cce164c2d9803d8b9a221c3e88630802300442e38108806f143c05f4011863e004406081e1063e0044511800101fe01342d9826f00f1004600480850b8a15dc000801100ee021c21c851d014212540988205070607fc6de87591b2d0046008828f0099004627c85b301761732000c001001202142e2857700da00dc01e4001801202142e2857700da00dc28f81fb03fe36f40008d35152630046c586df02c60042000cd350a3e03cc0cb829b05f604c40978001026a06142a78d6f01c201543fa817e80db002404281650672052c01b8acf0b8a15dc0ab8c050a1e03742cc84f903fe36f403b8d4d010e01b40b98139036e1d641ca827082cb00dc51441519ada18f40a341298706183a08ec2fb04d500de01b804902a200dc6028339009217142bb83c503c20024042831f0cce13cc08e8a230422096c1f385570252027c2e6818d0ad615b42b785b30a2a013403b825302e201bc6b8885c823b0c7c27981650b9a16cc08e832282cb0024042888d0f861bfc04a80e2806f078400480850b8a15dc01b851f03f60b740ff8dbd1a6a362c36f82fb0022288c0b1c2a311ee35fa01bc11f063e078401b8a23036603062878077010e) (ReplayFast.packedGroup 6 0xbf417b83030012016403089ed13ea01d44f04061807a0194012805105ee016418182fd13da273c4f189f513c205445f089ee80a3009403382f3001201840288065007a27b44fa89e113ca01d627981ff00e322dc034839080cf0184028803d00ca01644f689e913c627d41e1806680c300f4032802505f60164180800900a227b44f489e113c60f0c0ff804b108221ec28d81170101009601e800b00ca009403f806100e20f4c4f689f10b6601f403a8d8913ea13cc2e688831d160ad44f382bb0f5627da03ec03d00ca002c4f885b313da01fc4f185d513ea13cc2e68883030e3a2c00c89f680e3018401e8065004a01fc00589ed13e227bc4e785b300e227d427985cd110622142028e8b0ff627dc15d844713ce278c1c582ad13ca35b44f04071807a0194012806115fa273c4f7806d00b205bc0a587b91ac9018601e8065004a01fc00585c513da27c424c89e913de16cc038807513ea13cc2e688b720123e8c04f814100c2278203ac03d00ca01d44f28123001101d601e806500160c74075851b02620bd44f0821f0d1901c601e806513d227b402c89e3078617544fa8067916e3e8c04f855713c100965f0807500ce00f400580650b8a27b44f889f5093227a42d984f300e222444f082e50cce05a44f285a907d201cc45189e701d61a141fb815305860b041d8821b004901d65f0803d00ca278c03389f513da171424c89e911220f9c4f0827d00e309cc4fb406797c2168c028405980da2792028c075007b00043db80038002005c000808f000601c45634003811e40dc000803d06022b3c1798a9315a2111c460886b0006165427985cc807b000402c803d00b203ac0bb808f00022b1c02c8fcd206e2b445628051159212d44418e8b055a2ad461c83ed00fa2b2a028c00100b203ac033825d07be023438e84770b4e3bbc19d805101060a7422f86a50acd01660008071011e2a4c56380010006165400b8ad1206e01641768ace811f0784001408d87be1c7419d8548811314d459f83eb16e5020e2d3854708e6150a025c3c305a61ef2001c00303520002001c0010f6e000a01ec0c50a1e0222001c0011f46000c00b8000800728a401e8c05063e28dc1f48003009628c40418a23003202d4461408387d2000407c883f1d160ab403ec0eb00020bcc0e28536809713cc1918a370b26012c1338a228097000427983230b2617344418e8b055a0cb2001c00100ce0c7c01e8c05144a0f5c0468a3100960c4c179825d0106003c14082eb00f601f422e8077067607b40018560811b13cc1918a370b2600042e688831d160cb42238381144500f600084a1019600f2044c2f31f39020e05e822880ff162c2274079837e0992036c31d0155008618e8020802b065c00a40078942001a033c0b3020101960cb819280c7168c193403d800201c4602401d80fe3a44007400180022f8400e803d001229ec000839d0f7e018c1e981ef1d1229e453e89a7042e0de46ef8563044a19341234063800200ec178403d807a00745458001001229ec1ce83d50f6a1b441d18adb14fa2a3453c8379042e1a1c22c4043893e28f200ec01d0002010c03180378f723fa462b839d083e195401a8f930c7e1bac11f401d803a018c00087b5208222dc15887af1fd200dc30f83610dd62734045829700ed00de00087b507a600da031c043003a000462b80d307aa1efc1ce800900ba1b445f581ff1b4234641bc806301520982031c08d14a501764c781df1449012668886230371010e00e803d891e000201bc39d01a1007600e800107aa00241ce87b515b62fac71884d1050636f200ec00100760024000801d006e010c01e88b7013e40240a085af07aa1ebc3688c5b0592102c560403d916e027c01e4043830e0f541ce86d115b6010a01bc00107aa0074004804900020e741d1800107aa0074004839d08461b4456d83e3006e01745178aed02da2a6202ec05d146a2bec5608527153d017633384f30482288c6b38a9480932894558816d073a2b6c15e401d800200ec00e80010dae000480488b7046e01ec00483d3073a1ed456d81d9044a019201bc39d08ca021c43c81b70272065200ec001007600041ea80090f6a2fac1ce83a307aa2b6c3688049003a010c01b804908460f8c1ce83a307aa2b6c36887b5034e16ac3bb870d00ba13e403b80870c9e114c143405d879228d454f8ac115da2bec12d830f02960de43b3881e80872acc15e8ab115461a1c07b401d986217344418e8b003a313c2878037945a2b845738ae515722a5c0dd86368003000401b8a7e801b021c32a820f0a46010a002cac900f22b12000c00d000a000445b809f201205047f0800900d2019c01b8aa5159201e403b805d006a0cac39c84570356158202ec99309ea22dc04f900902822b3c173805d0e0a2ad202ec395033e110c240810b0616018a006c001000a00240338037001a0c6a01ec66709e600f2006c5b3116e027c80481411fc2164c5528993159213d429485cd110a21ec438853d0e1a0efc81186651fda2b3a002c001201222dc11b809f028200347f0800500ce00dc02e8ac880cf00dc0068ac680af0f240ff8056806f00dc0af8001006e00345418fe1201222dc54280050282027c11b805d80f201dc03d825e806f019c03680370106000480488b70282027c044816104420fa41e280f103fe)) (q (ReplayFast.packedGroup 6 0x4c02289dd0f32277a031c04d0026011400680ad03b6004c022800d12ea1e644bb404d802600343cb843f009a077c00980450bbd01360098045008f003429d4029802601140068518802700343cb80290036004c014831d001a1e5c3348fe90c16402445b80350c4a08b433280990282027c02681e9008e1a4c078807507ee2eba026c00d002601142a0404780520114009800d006a193445b90090f2e182c04c8fe90cda0d7438d83e1037a1e5c024836e802700a400687970026006e00d860a802700a41e9879703de0c7400681d11a0e3e4c1ce8f99134e182c820803706c2004c0458223116500a60068c0300520c74006879705fe0bc2014c00d0b8a153401481df001a018c13480d307aa0c743cb8d07073a2fac15b804c80530f240228063002a0034014896f12ce04445f0896b008e25c2014c26907aa018c00687971a0e2f84014406398ae01660068c0280a7014c01a405581461b6a029c45300c501360338a2706f2343a00dc01b039901261ca80530ec5011601c800d027a300a01cc017007100ee2118c1280731e5c760800d039600ce1ea83071e4100a64cc898b1322265c036897880430de42204011931a07a4549400d80221e5c0248091002200cc01d800b0862011401c8029001a0bdc010807e80930044019803b00161e5c1cc83d5027616ac5f587770eae01240578db906bd012601c8045005200441cc80330076002c218807b05ee016201dc033002200343cb8f93073a0bf417b802109a200ea022c0110f2e36e41ea8033008a002c2d58777063a04ec5d5820d08622f8401c80290b9601343ab835f009202ba026c31d02b61e644fb81db00a901263ab835f10ae049c4784045802200cc3cb8f931b720f54683822b073a0bf418e803b8092172c0fa81270b1236c201cc011006600ec0ea4033802200343cb85cb040e00cc5d5813b041a143c6d88aad03fe2a1a019c0330052003400a8039143a1e6450d40398f2e003400880290066172c08882071b722f847c9839d05fa00e42628ae1150e2af4574806d155900e60ec88b700e20894092812103ed00ce0148011001a00ec62b801513e100a60088619001a00a40c380328053120c008c0110be200e408f8797002e00a201cc011001a0a2c09e804c8023011412c87970022002c01c862d0a96062c221873d0caa09fc16c4045808a004406f800a808b01bc3ce81cb002216f40718797008901be0d48797039600442de8045001a00840428a9314fe1e5c0e580110b7a0114044822b156a0f2412d80e30596085c1bc8c49043101b61e4804783fe01f2022c1bd07c20d747f488b720120ff4087401181be072c00680150556092c026400d8f2e00446dc800d0f32011402380e2801b0114006804701aa29dc3ce8a5e808f1544008c04700de01b40068045002201fe02c807b8476293a008c01107aa1e5c744807a80ab05bc4ef8a6d00aa052421d407b80de0044023807b0f3201143cb807f03b601bc0238f1d00f501fe1ea89df148a295c032817b02763b945218665023101ee022800d00de056a023c68900f601bc036804500b2011c4e9405983b6016203dc06f008a10043cb801107ea1fcc022806f080a0bf4620801100de01141ea879700da2fac20b821703fe35fa037c0110f2e0804037807b0f32004403f8207156501fe00887971f260bf41ce806f00f61e64022831d07aa2f845f58aa10f3228dc5618aef151a06ec1e583790296096c0ff8c2d041101ee3cb801104020044006807b040e2ac203dc0110f2e3e4c17e82c900de0034022842307c62a7c51a81bb07962bec5458ac104b60de410c406f89060042023c11f00c90046023800d008a00443cf831e802301143cb801100de1e6481580e280df003402280d514bd00462e585c9001a01142f8806f1526005c1f58a2903760c7c2e2841b079a096c08f84290152051c333881510261f4c41e81c7097205042ba80111066033c186850501090036006803b00f604dc036407b8352003457e851b0f2e0114006803b18ae01941ea8beb00f501f6187837904a901ee2e58417189e016203bc05903fe2782033c1ff1441003602285c5093200343cb82a11de60e6c38f8903049e01140e580e30f3a17142e5842900ee2b24217851b1c790036006879d03960114071400d801a011e2e28045093100363cb800d0b4e184414880670a4619540438493008e3df442b4067801a1e5c2d386110a9e072c14881a3189a30a438e8d150a5a11b4023866d0b0219dc5de83b30b0e04b432685cb0a3623c2006c0df00ce148c32a8087092a223c0d4800c80cf019c0d480450aaa17145648529010a15dc03b8ac7029610bc20c8d6c80cf172c02287970a3606a452c80671b620d4c79986231a16209c095846f09ba1bd2033ca3b03fe291a022c79700ce16bc7f4866500fa01fc21881871f4620a40868015013e0504022806d0222084c03d87991406281c1ec89fe80f701b414c89fd1ffa2802003c0151e3a001a022c7971fd20d7403e807f08623e8c2d7810d067e20a41f0804503b2019c6838237044a0e747c9807b024a03d404988b280ff01f409e85f080fb090c07e87970cd20054125828880eb2a9453f89131569001e4fa800715c9019e3cb8ec10f2e08cc2fa85f080ab0154521406181be0092028d00b004b019401e802500a2) (ReplayFast.packedGroup 6 0x16bc269899c800b005400381130b5e134c0024015800e044c0e48001001e001c08985af07c2402426488b7013e005400f8487004201043cb801d06522a2457c8aeb15ee005c571804309ee199c2cb86851149008619580350356095a00fc59f02c21e8c146901317f500560009009029e22dc0038113045a187c05c804110621d3c00a401d851a13242d685bf092e095c2a2805f0e8e1dac01740198136128a009c0010055003e003811302d6001c089801308d203b421682810976003a009c007022605ac00381130026160c45b4013800e044c23483dd088a0a042b0827f08e23a1c22e8012802b06240358560802705640a780c6800f40740038fb30f66001e004801314c2001a009c001000a006400980150022007430f902320421c343328a89157e2b8c078802d014e2fd402b401d800200440208797002e01cc55f40158002004c0028019000e08f400880410f2e2bdc55f82ef00e5004e0028395002601a400e8001002a2a22009c013000d00763d89023204200d438d866d0c9a012200cc001000e016c57c4015861604a2009c5af0061001e6d68007203a00260008aae800f00247dd8001153a001c7dd8008800f000400480070022187c2d190210c4a2b8c57586651512029c8078053102a13c456c401180022672004c0091b5a00360008a9c801336b40008007001216dc57b879b001a111a004c00115f20b6c4ce4007800e00241e987b91a0e22dc62b83f9139a088c45b8c5707f2273418e904104160cd41ce87af006e0d84259400b8f6a000a004c0071e0a001c000831d06a1001e6d6800580022b32001c107000300140f081e70002273c0038051000200140f381e912d100060028001000e00f41ff8c02800300140f48007007a000400f899b00123b1400189a107fe032c18b82510b66002c4cf84f30b9a220c74582bb00662642006c8c30f86012a004c00503d2001c01e8001003e266c2d983ff00061714273801113423b140658251062e00244cf800b800a001c01e800107fe171431284e68013001c1764005800a001c004800b00c20014004800b038600342e28fef093100360028009000e002c01281db0386000c2e2849913c627dc0ad811100461a1c0318c408017070c6094009800a0024003803d0002070c2e284e7050a0172004c0070002002c2338008801700140048007007a00040e182bf1f32000c0ef8007007a2684000801f1336070c0cd8019117a20bc08889910e560082004c005000e00f40e18c02800b002c00280091dd2001400380011f32002c002904b001303cc01480090f72006a004c0f3001900160058045000a002477480f30336004c15f83f30075004e07980070002007c5188023052a073a004c005001601140238007002a00248048141116e027c2d781e501e60b5c4f2801305ce044462d840b13cd005626185af01e6079416b89e3069a0dca002c00b01e6011460180f317c640240a088b7013e410407985b5000e0004762814f0196007c05b851102260ba40038003158e00142e688831d1630e41ca801c8017002c00a8007007e315c3dc8065004a259c2838000807f002c01f8015800e00540268015001b001c0068be280170114005805912f23fbc0228111000e00f4012815b14461a1c513802300c703dc20b4059808a002c01fc0070b8a25fc01e849880170164023801505ae018c4cd801f0222019c0038009007e002a033c007001240240a088b7013e00542da898f131a25a4184898b00320dec18783c9101e22ec332882106620efa031c047002a001c03180cb00120444003898f12d217a4184406380ca25a202cc01517c600544e385b5000e000476280cb003e09444e1811309e617344418e8b00320aec4d88033137901361fc87b90002006a022c003146e011402681e50006011c4fb404d80062b42022c007008a000c4d04047800e3f440004045807a000c00a8c42807f16fc24b83d30b5a069c3da8bab0a8a17ac39c845b01b603240aa40398f62006a019c5af000e0004018c34b01da16bc12e83dd037a0fdc03c8ed3179a14fc081821b01de07aa014c007001b18940004003827a003400385c50932000c273401785c60bbc5454015800e0142009c00700022782005c0070016007c000400d8bfa001c00687a70f5a004c032813b0065004e0098017000e002400089e48027004c0c380150906273a00ac01317c2070c18e87a707aa0fd401d83a3080a108c08889e313de07e417e8c410fe6052c10b807717d63512009c03100c900360188024800f1e5c0038013001a011400a892d04da0a4a00ac01300b1003600681e9002a0034009868b1ca500560e58013000e2acc3ce8aa4801b072c009800d002a1a2c60140158026001c00689b70f3a26ea009c0130cb200a401c8015001a077c2ec819a805300e400a804680270054009800715621e6455940138026001c0ef8187144900563cb81d30f5a315c00a800713ca1e5c17f8013000e315c55484f507aa104c1ce8797005228942358f931fd201a41f883610dd61f74117402983be004e003800d131d001e0228007002617c2003c00700c6011400a802303ca00a2003c063009a004c0228797007e04ec0034063863a018c134806917c20134006879703fe172c45b8bcf1b62400c60f403f8026011401f406380c60794031804d03be))) (q (q (ReplayFast.packedGroup 4 0x5c00e8115002e00a462b83d50f72010c015800b01a600845f5837903fe0e746874023802e003400e8017002a139a006c02f032e003400b8023084100ce00b80388047005c0cb8038803f02940108022801b00bc3dc802f18ae0f5400b81971e72012c0e9800d008600fc014800b0056008400f830f06f60514023400d83a6065c02583d51e72315c0eb8025006e00240188033001a096c16780a707923fa41ae9009061e0dec332870d02823f72025c01707f21532024c0f3000a077201dc0f3203a139a010c021007602a400f4021814e028c010403d85920b5402a803c8007003417c804b0092103c001404980920fcc7f8404b8f6a0f3c0bc804985f210441cc800280831ed4020401b8f720e7400d8525002d002e0158043001600fc1f988b7013e40240a085af18b61ed402786651afa0b244898028801722dc04f9009028216bc021802b061e0de402380290bc6002a023c3c904b60b2c0ff88ad04e90006000844e80830004020404580022582021c001138100fe00089b2807b0004580403b8002272a01bc001146500ce0008ae28063000455f402f80022bda016c001161500ae00089b8805300044d5402780022c3a012c0011511008e0008b2280430004534401f8002261200ec00112e5005e0008026802b001400080070226) (ReplayFast.packedGroup 3 0xe28b8111002e1ec400180350c9a00cc003862d0635000e00b84e680030034000800b005e007c0018f99005e002c00f800301e6003c0ee40038092000c01080f30f720f540028beb01a600740048027005a28841bc839d082600f468e40098042000c002801d01e6034c3dc83d517d60b7c0098d0c800b1ee400d8090800703cc00180070b5e0f8400288290bb60ca416383930032044a001c02101e6034c00e804905921ee41ea800317d60094022801317a200dc12d83cd0062002413a8bc91019008608a803a803f002c079802f18ae0014017800b18ae077200ec0f3003d002e006802f002e007401187b90a0e)) (q (ReplayFast.packedGroup 1 0xc00240018b760002003c7b3000100162e9800080071684000c00500020104079801100060772002c0170021000e00a81e28003000c35585170001) (ReplayFast.packedGroup 0 0x70002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26984 : (runProg 6 (evenMask 217) (s26984,get4 s26984 0) p26984).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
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
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 43] [12] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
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
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h44 h79 h80 h103 h108 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s26984 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3456,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z897 20),Z4975,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u16 Z1623 16),Z6186,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2524 49),Z7642,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z178,Z3756,Z178,Z178⟩,⟨Z1131,(R (R Z5212 u15 15) u79 79),Z1131,Z1131⟩,⟨Z1854,Z6550,Z1854,Z1854⟩,⟨(R u126 Z2780 126),(R (R Z7831 u44 44) u108 108),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u16 Z361 16),(R (R Z4194 u15 15) u79 79),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1243,Z5426,Z1243,Z1243⟩,⟨(R Z2053 u39 39),(R (R Z6868 u44 44) u108 108),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u113 Z2921 113)⟩,⟨⟨Z536,Z4758,Z536,Z536⟩,⟨(R u20 Z1421 20),Z5713,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2318 109),Z7495,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3233⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3564,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,(R (R Z5058 u15 15) u79 79),Z982,Z982⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6270,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2576 49),Z7684,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z255,Z3825,Z255,Z255⟩,⟨Z1158,(R (R Z5234 u15 15) u79 79),Z1158,Z1158⟩,⟨Z1924,Z6654,Z1924,Z1924⟩,(R u103 Z2830 103)⟩,⟨⟨Z391,(R (R Z4240 u15 15) u79 79),Z391,Z391⟩,⟨Z1310,Z5475,Z1310,Z1310⟩,⟨Z2074,Z6988,Z2074,Z2074⟩,(R u124 Z2988 124)⟩,⟨⟨(R u16 Z576 16),(R (R Z4783 u15 15) u79 79),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1469 29),Z5810,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7521,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,(R (R Z3285 u60 60) u62 62)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1000 20),Z5097,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1759,Z6406,Z1759,Z1759⟩,⟨(R u113 Z2616 113),Z7743,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z287,Z3885,Z287,Z287⟩,⟨Z1197,(R (R Z5254 u15 15) u79 79),Z1197,Z1197⟩,⟨Z1966,Z6806,Z1966,Z1966⟩,Z2856⟩,⟨⟨Z459,Z4426,Z459,Z459⟩,⟨Z1354,Z5542,Z1354,Z1354⟩,⟨Z2182,Z7177,Z2182,Z2182⟩,Z3042⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4844,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6014,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2420 109),Z7555,(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R u124 Z3309 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3674,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1077 93),Z5148,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1815,Z6470,Z1815,Z1815⟩,⟨(R u113 Z2719 113),(R (R Z7801 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),(R (R Z4054 u15 15) u79 79),(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨(R u20 Z1214 20),(R (R Z5279 u15 15) u79 79),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u103 Z2025 103),(R (R Z6832 u44 44) u108 108),(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z2877⟩,⟨⟨Z500,Z4696,Z500,Z500⟩,⟨Z1395,Z5613,Z1395,Z1395⟩,⟨(R Z2239 u108 108),(R (R Z7272 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨(R u16 Z793 16),(R (R Z4922 u15 15) u79 79),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6078,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2506 113),(R (R Z7590 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3506,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z928,Z4998,Z928,Z928⟩,⟨Z1637,(R (R Z6206 u44 44) u108 108),Z1637,Z1637⟩,⟨(R u49 Z2530 49),Z7647,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3762,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1137,(R (R Z5217 u15 15) u79 79),Z1137,Z1137⟩,⟨Z1863,Z6578,Z1863,Z1863⟩,(R Z2810 u39 39)⟩,⟨⟨Z365,(R (R Z4202 u15 15) u79 79),Z365,Z365⟩,⟨(R Z1252 u84 84),Z5436,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u103 Z2057 103),Z6918,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u113 Z2939 113)⟩,⟨⟨Z547,Z4767,Z547,Z547⟩,⟨(R u20 Z1430 20),Z5721,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2324 109),Z7503,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3242⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3570,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z986 u84 84),(R (R Z5062 u15 15) u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6354,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2586 49),(R (R Z7705 u44 44) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z267,Z3830,Z267,Z267⟩,⟨Z1171,(R (R Z5238 u15 15) u79 79),Z1171,Z1171⟩,⟨Z1934,Z6753,Z1934,Z1934⟩,Z2835⟩,⟨⟨(R Z400 u80 80),Z4316,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1323,Z5490,Z1323,Z1323⟩,⟨(R u45 Z2084 45),Z7010,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2999⟩,⟨⟨Z593,Z4807,Z593,Z593⟩,⟨(R u29 Z1477 29),Z5962,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2362 109),(R (R Z7532 u44 44) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u124 Z3295 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1004 20),Z5117,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1763,(R (R Z6421 u44 44) u108 108),Z1763,Z1763⟩,⟨(R u20 Z2647 20),(R (R Z7750 u44 44) u108 108),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z291,(R (R Z3982 u15 15) u79 79),Z291,Z291⟩,⟨Z1201,(R (R Z5261 u15 15) u79 79),Z1201,Z1201⟩,⟨Z1973,Z6812,Z1973,Z1973⟩,Z2862⟩,⟨⟨Z475,Z4514,Z475,Z475⟩,⟨Z1358,Z5580,Z1358,Z1358⟩,⟨(R Z2186 u108 108),Z7204,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u124 Z3080 124)⟩,⟨⟨Z714,Z4869,Z714,Z714⟩,⟨(R u29 Z1505 29),Z6030,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u16 Z2451 16),Z7570,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3690,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,Z5160,Z1095,Z1095⟩,⟨Z1822,Z6490,Z1822,Z1822⟩,⟨(R Z2756 u62 62),Z7807,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u103 Z333 103),Z4102,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u20 Z1218 20),(R (R Z5292 u15 15) u79 79),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u103 Z2029 103),(R (R Z6841 u44 44) u108 108),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2881⟩,⟨⟨Z504,(R (R Z4734 u15 15) u79 79),Z504,Z504⟩,⟨Z1407,Z5633,Z1407,Z1407⟩,⟨(R u45 Z2302 45),Z7308,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u16 Z797 16),(R (R Z4926 u15 15) u79 79),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u29 Z1557 29),Z6098,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2511 113),Z7606,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3530,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z933 u84 84),Z5007,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1650,Z6238,Z1650,Z1650⟩,⟨(R u113 Z2552 113),(R (R Z7660 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3793,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1143,(R (R Z5223 u15 15) u79 79),Z1143,Z1143⟩,⟨(R Z1868 u108 108),Z6614,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u103 Z2819 103)⟩,⟨⟨(R u16 Z370 16),(R (R Z4213 u15 15) u79 79),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u93 Z1281 93),Z5454,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2061 103),Z6950,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u126 (R u124 Z2973 124) 126)⟩,⟨⟨(R Z561 u79 79),(R (R Z4772 u15 15) u79 79),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1445,Z5739,Z1445,Z1445⟩,⟨(R u45 Z2330 45),Z7510,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z992 20),(R (R Z5067 u15 15) u79 79),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1734,Z6366,Z1734,Z1734⟩,⟨(R u113 Z2602 113),(R (R Z7717 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z275,Z3866,Z275,Z275⟩,⟨Z1181,(R (R Z5243 u15 15) u79 79),Z1181,Z1181⟩,⟨Z1943,(R (R Z6772 u44 44) u108 108),Z1943,Z1943⟩,Z2845⟩,⟨⟨(R Z404 u80 80),Z4336,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1330,Z5516,Z1330,Z1330⟩,⟨(R u109 Z2121 109),(R (R Z7018 u44 44) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3029 124)⟩,⟨⟨(R Z612 u80 80),Z4815,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1486 93),Z5982,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,(R (R Z7539 u44 44) u108 108),Z2382,Z2382⟩,(R u126 (R u124 Z3301 124) 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z1008 20),Z5126,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u103 Z1796 103),Z6434,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 Z2665 124),(R (R Z7769 u44 44) u108 108),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z296,Z3998,Z296,Z296⟩,⟨Z1205,(R (R Z5267 u15 15) u79 79),Z1205,Z1205⟩,⟨(R u103 Z2009 103),Z6819,(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2868⟩,⟨⟨Z488,Z4538,Z488,Z488⟩,⟨Z1369,Z5598,Z1369,Z1369⟩,⟨Z2209,Z7210,Z2209,Z2209⟩,(R u124 Z3087 124)⟩,⟨⟨(R Z720 u80 80),Z4907,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1528 93),Z6047,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7575,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1114,Z5179,Z1114,Z1114⟩,⟨Z1830,(R (R Z6506 u44 44) u108 108),Z1830,Z1830⟩,⟨Z2764,(R (R Z7819 u44 44) u108 108),Z2764,Z2764⟩⟩,⟨⟨(R Z347 u79 79),Z4136,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1229,(R (R Z5298 u15 15) u79 79),Z1229,Z1229⟩,⟨Z2043,Z6855,Z2043,Z2043⟩,Z2885⟩,⟨⟨Z509,Z4744,Z509,Z509⟩,⟨Z1411,Z5658,Z1411,Z1411⟩,⟨(R u45 Z2306 45),Z7314,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4931 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),Z6122,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2515 113),Z7622,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3538,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z962,Z5037,Z962,Z962⟩,⟨(R Z1656 u80 80),Z6250,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2556 113),(R (R Z7672 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3816,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1147,(R (R Z5228 u15 15) u79 79),Z1147,Z1147⟩,⟨(R u109 Z1905 109),(R (R Z6638 u44 44) u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u103 Z2823 103)⟩,⟨⟨Z383,(R (R Z4220 u15 15) u79 79),Z383,Z383⟩,⟨(R u93 Z1293 93),Z5460,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2065 103),Z6958,(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u126 Z2979 126)⟩,⟨⟨(R u16 Z566 16),(R (R Z4777 u15 15) u79 79),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u124 Z1452 124),Z5757,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2336 45),Z7516,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3272⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3595,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z996 20),Z5090,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1749,Z6386,Z1749,Z1749⟩,⟨(R u113 Z2612 113),Z7733,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z282,Z3881,Z282,Z282⟩,⟨Z1192,(R (R Z5249 u15 15) u79 79),Z1192,Z1192⟩,⟨Z1948,(R (R Z6799 u44 44) u108 108),Z1948,Z1948⟩,Z2851⟩,⟨⟨(R u65 Z434 65),Z4356,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1347,Z5533,Z1347,Z1347⟩,⟨Z2156,Z7117,Z2156,Z2156⟩,(R u124 Z3033 124)⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4833,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1491 93),Z5998,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2409 109),(R (R Z7549 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u126 Z3305 126)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3647,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1042,Z5138,Z1042,Z1042⟩,⟨Z1800,Z6454,Z1800,Z1800⟩,⟨(R u49 Z2682 49),(R (R Z7781 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z300,Z4030,Z300,Z300⟩,⟨Z1210,(R (R Z5272 u15 15) u79 79),Z1210,Z1210⟩,⟨(R u103 Z2016 103),Z6823,(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2872⟩,⟨⟨Z496,Z4608,Z496,Z496⟩,⟨Z1382,Z5604,Z1382,Z1382⟩,⟨Z2235,Z7232,Z2235,Z2235⟩,(R u124 Z3096 124)⟩,⟨⟨(R u16 Z789 16),Z4912,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1532 93),Z6062,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7581 u44 44) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3352⟩⟩,⟨⟨⟨Z163,Z3715,Z163,Z163⟩,⟨Z1118,(R (R Z5208 u15 15) u79 79),Z1118,Z1118⟩,⟨Z1847,Z6534,Z1847,Z1847⟩,⟨(R u126 Z2774 126),(R (R Z7826 u44 44) u108 108),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z356,Z4162,Z356,Z356⟩,⟨Z1236,(R (R Z5306 u15 15) u79 79),Z1236,Z1236⟩,⟨Z2047,(R (R Z6863 u44 44) u108 108),Z2047,Z2047⟩,Z2890⟩,⟨⟨Z516,(R (R Z4751 u15 15) u79 79),Z516,Z516⟩,⟨(R u20 Z1415 20),Z5697,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2313 109),Z7489,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4955,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1592 93),Z6146,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2519 113),Z7635,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3472,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z898 20),Z4978,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨Z1624,Z6190,Z1624,Z1624⟩,⟨(R u49 Z2525 49),Z7643,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z180,Z3758,Z180,Z180⟩,⟨Z1133,(R (R Z5213 u15 15) u79 79),Z1133,Z1133⟩,⟨Z1856,Z6554,Z1856,Z1856⟩,Z2783⟩,⟨⟨(R u16 Z362 16),(R (R Z4196 u15 15) u79 79),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1247,Z5432,Z1247,Z1247⟩,⟨(R Z2054 u39 39),Z6873,(R Z2054 u39 39),(R Z2054 u39 39)⟩,(R u113 Z2928 113)⟩,⟨⟨Z541,Z4759,Z541,Z541⟩,⟨(R u20 Z1424 20),Z5716,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2319 109),Z7498,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3234⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z983 u84 84),(R (R Z5059 u15 15) u79 79),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6278,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2577 49),(R (R Z7690 u44 44) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z261,Z3826,Z261,Z261⟩,⟨Z1167,(R (R Z5235 u15 15) u79 79),Z1167,Z1167⟩,⟨Z1925,Z6658,Z1925,Z1925⟩,Z2831⟩,⟨⟨Z392,(R (R Z4250 u15 15) u79 79),Z392,Z392⟩,⟨Z1315,Z5476,Z1315,Z1315⟩,⟨Z2075,(R (R Z6994 u44 44) u108 108),Z2075,Z2075⟩,(R u126 Z2989 126)⟩,⟨⟨(R u16 Z577 16),Z4799,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1470 29),Z5846,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2359 109),Z7522,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u126 (R u124 Z3291 124) 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3617,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1001 20),Z5101,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1760,Z6410,Z1760,Z1760⟩,⟨(R u113 Z2617 113),Z7747,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z288,Z3886,Z288,Z288⟩,⟨Z1198,(R (R Z5257 u15 15) u79 79),Z1198,Z1198⟩,⟨Z1969,Z6807,Z1969,Z1969⟩,Z2857⟩,⟨⟨Z466,Z4450,Z466,Z466⟩,⟨Z1355,Z5550,Z1355,Z1355⟩,⟨(R Z2183 u108 108),(R (R Z7181 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3044⟩,⟨⟨Z671,Z4850,Z671,Z671⟩,⟨(R u29 Z1501 29),Z6018,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7556,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3675,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1082 93),Z5152,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1818,Z6474,Z1818,Z1818⟩,⟨(R Z2731 u125 125),(R (R Z7802 u44 44) u108 108),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z329,(R (R Z4056 u15 15) u79 79),Z329,Z329⟩,⟨Z1215,(R (R Z5280 u15 15) u79 79),Z1215,Z1215⟩,⟨(R u103 Z2026 103),Z6833,(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z2878⟩,⟨⟨Z501,Z4706,Z501,Z501⟩,⟨Z1396,Z5618,Z1396,Z1396⟩,⟨(R Z2240 u108 108),(R (R Z7274 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨(R u16 Z794 16),(R (R Z4923 u15 15) u79 79),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1553,Z6082,Z1553,Z1553⟩,⟨(R u113 Z2507 113),Z7596,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3510,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z930 u84 84),Z5001,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1639,Z6210,Z1639,Z1639⟩,⟨(R u113 Z2549 113),Z7651,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3763,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1140,(R (R Z5218 u15 15) u79 79),Z1140,Z1140⟩,⟨(R Z1865 u108 108),(R (R Z6602 u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u103 Z2816 103)⟩,⟨⟨(R u16 Z367 16),(R (R Z4206 u15 15) u79 79),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R Z1253 u84 84),Z5438,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u103 Z2058 103),Z6946,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R Z2942 u125 125)⟩,⟨⟨Z548,(R (R Z4769 u15 15) u79 79),Z548,Z548⟩,⟨Z1440,Z5724,Z1440,Z1440⟩,⟨(R u109 Z2326 109),(R (R Z7505 u44 44) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3246⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z988,(R (R Z5063 u15 15) u79 79),Z988,Z988⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6358,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),Z7706,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z268,Z3843,Z268,Z268⟩,⟨Z1172,(R (R Z5240 u15 15) u79 79),Z1172,Z1172⟩,⟨Z1936,(R (R Z6757 u44 44) u108 108),Z1936,Z1936⟩,Z2840⟩,⟨⟨(R Z401 u80 80),Z4326,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1327,Z5494,Z1327,Z1327⟩,⟨(R u109 Z2110 109),Z7011,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3018⟩,⟨⟨Z594,Z4808,Z594,Z594⟩,⟨(R u29 Z1483 29),Z5966,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z7533,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,(R u124 Z3297 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1005 20),Z5120,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1765,(R (R Z6422 u44 44) u108 108),Z1765,Z1765⟩,⟨(R Z2649 u60 60),(R (R Z7751 u44 44) u108 108),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z293,(R (R Z3984 u15 15) u79 79),Z293,Z293⟩,⟨(R u20 Z1202 20),(R (R Z5262 u15 15) u79 79),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1974,Z6815,Z1974,Z1974⟩,Z2864⟩,⟨⟨Z478,Z4518,Z478,Z478⟩,⟨Z1359,Z5591,Z1359,Z1359⟩,⟨Z2187,Z7206,Z2187,Z2187⟩,(R u124 Z3082 124)⟩,⟨⟨Z715,Z4871,Z715,Z715⟩,⟨(R u29 Z1506 29),Z6034,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u16 Z2455 16),(R (R Z7571 u44 44) u108 108),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3691,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1107,Z5173,Z1107,Z1107⟩,⟨Z1824,Z6494,Z1824,Z1824⟩,⟨Z2757,Z7808,Z2757,Z2757⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4122 u15 15) u79 79),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u20 Z1219 20),(R (R Z5293 u15 15) u79 79),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2030,Z6847,Z2030,Z2030⟩,Z2882⟩,⟨⟨Z506,Z4739,Z506,Z506⟩,⟨Z1408,Z5634,Z1408,Z1408⟩,⟨(R u45 Z2303 45),Z7310,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u16 (R Z798 u15 15) 16),(R (R Z4927 u15 15) u79 79),(R u16 (R Z798 u15 15) 16),(R u16 (R Z798 u15 15) 16)⟩,⟨(R u29 Z1564 29),Z6106,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),(R (R Z7612 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3531,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z934,Z5008,Z934,Z934⟩,⟨(R Z1653 u80 80),Z6242,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2553 113),Z7661,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z194,Z3794,Z194,Z194⟩,⟨Z1144,(R (R Z5224 u15 15) u79 79),Z1144,Z1144⟩,⟨(R Z1869 u108 108),Z6618,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2820⟩,⟨⟨Z372,(R (R Z4214 u15 15) u79 79),Z372,Z372⟩,⟨(R u93 Z1286 93),Z5455,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2062 103),(R (R Z6952 u44 44) u108 108),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u124 Z2975 124)⟩,⟨⟨(R Z563 u79 79),(R (R Z4773 u15 15) u79 79),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u124 Z1446 124),Z5742,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2331 45),Z7511,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z993 20),(R (R Z5068 u15 15) u79 79),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1735,(R (R Z6374 u44 44) u108 108),Z1735,Z1735⟩,⟨(R u113 Z2603 113),Z7722,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z276,Z3868,Z276,Z276⟩,⟨Z1183,(R (R Z5246 u15 15) u79 79),Z1183,Z1183⟩,⟨Z1945,Z6793,Z1945,Z1945⟩,Z2846⟩,⟨⟨(R Z405 u80 80),Z4348,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1333,Z5521,Z1333,Z1333⟩,⟨(R u109 Z2122 109),Z7030,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3030 124)⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4821,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1487 93),Z5986,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),(R (R Z7546 u44 44) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u126 (R u124 Z3302 124) 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1009 20),Z5129,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u103 Z1797 103),Z6442,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u124 Z2668 124),Z7770,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z297,Z4002,Z297,Z297⟩,⟨(R u20 Z1206 20),(R (R Z5268 u15 15) u79 79),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u103 Z2010 103),Z6820,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2869⟩,⟨⟨Z489,Z4553,Z489,Z489⟩,⟨Z1375,Z5599,Z1375,Z1375⟩,⟨(R Z2212 u44 44),Z7215,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u124 Z3089 124)⟩,⟨⟨(R Z721 u80 80),Z4908,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1529 93),Z6050,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7577,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3337⟩⟩,⟨⟨⟨Z139,Z3710,Z139,Z139⟩,⟨Z1115,Z5182,Z1115,Z1115⟩,⟨Z1831,Z6510,Z1831,Z1831⟩,⟨(R u126 Z2768 126),(R (R Z7820 u44 44) u108 108),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z353,Z4138,Z353,Z353⟩,⟨Z1230,(R (R Z5299 u15 15) u79 79),Z1230,Z1230⟩,⟨Z2044,(R (R Z6856 u44 44) u108 108),Z2044,Z2044⟩,Z2886⟩,⟨⟨Z510,Z4746,Z510,Z510⟩,⟨Z1412,Z5662,Z1412,Z1412⟩,⟨(R u45 Z2308 45),Z7316,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4932 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),Z6126,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2516 113),Z7629,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3539,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z979,Z5043,Z979,Z979⟩,⟨(R Z1657 u80 80),Z6254,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2557 113),Z7675,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3817,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1148,(R (R Z5229 u15 15) u79 79),Z1148,Z1148⟩,⟨(R u109 Z1906 109),(R (R Z6642 u44 44) u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u103 Z2827 103)⟩,⟨⟨Z385,(R (R Z4234 u15 15) u79 79),Z385,Z385⟩,⟨Z1304,Z5464,Z1304,Z1304⟩,⟨(R u103 Z2066 103),Z6960,(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u126 (R u124 Z2983 124) 126)⟩,⟨⟨Z567,(R (R Z4778 u15 15) u79 79),Z567,Z567⟩,⟨(R u124 Z1455 124),Z5770,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2338 45),Z7517,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3273⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3596,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z997 20),Z5091,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1752,Z6394,Z1752,Z1752⟩,⟨(R u113 Z2613 113),(R (R Z7734 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z284,Z3882,Z284,Z284⟩,⟨Z1193,(R (R Z5251 u15 15) u79 79),Z1193,Z1193⟩,⟨Z1950,Z6800,Z1950,Z1950⟩,Z2852⟩,⟨⟨(R u65 Z440 65),Z4378,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1348,Z5537,Z1348,Z1348⟩,⟨(R Z2158 u44 44),(R (R Z7152 u44 44) u108 108),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u124 Z3034 124)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4837,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1493 93),(R (R Z6002 u44 44) u108 108),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7550 u44 44) u108 108),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3651,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1044 29),Z5141,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1808 103),Z6458,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2708 113),(R (R Z7797 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z321 u15 15),Z4036,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1211,(R (R Z5273 u15 15) u79 79),Z1211,Z1211⟩,⟨(R u103 Z2021 103),Z6826,(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2873⟩,⟨⟨Z497,Z4654,Z497,Z497⟩,⟨Z1383,Z5607,Z1383,Z1383⟩,⟨(R Z2236 u108 108),Z7234,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨(R u16 Z790 16),Z4916,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6066,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u49 Z2490 49),Z7582,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3353⟩⟩,⟨⟨⟨Z172,Z3719,Z172,Z172⟩,⟨Z1119,(R (R Z5209 u15 15) u79 79),Z1119,Z1119⟩,⟨Z1848,Z6538,Z1848,Z1848⟩,⟨(R u126 Z2775 126),(R (R Z7827 u44 44) u108 108),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z357,Z4164,Z357,Z357⟩,⟨Z1237,(R (R Z5309 u15 15) u79 79),Z1237,Z1237⟩,⟨Z2049,(R (R Z6864 u44 44) u108 108),Z2049,Z2049⟩,Z2891⟩,⟨⟨Z522,Z4753,Z522,Z522⟩,⟨Z1416,Z5701,Z1416,Z1416⟩,⟨(R u109 Z2314 109),Z7490,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4957,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1594 93),Z6154,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2521 113),(R (R Z7636 u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3496,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z908,Z4987,Z908,Z908⟩,⟨(R u16 Z1625 16),Z6198,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2528 49),(R (R Z7645 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z182,Z3759,Z182,Z182⟩,⟨Z1134,(R (R Z5215 u15 15) u79 79),Z1134,Z1134⟩,⟨Z1857,Z6566,Z1857,Z1857⟩,Z2787⟩,⟨⟨Z363,(R (R Z4198 u15 15) u79 79),Z363,Z363⟩,⟨(R Z1249 u84 84),Z5433,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R Z2055 u39 39),Z6887,(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u113 Z2933 113)⟩,⟨⟨Z542,Z4763,Z542,Z542⟩,⟨Z1425,Z5718,Z1425,Z1425⟩,⟨(R u109 Z2321 109),Z7500,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3235⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3568,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z984 u84 84),(R (R Z5060 u15 15) u79 79),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6286,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),Z7695,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z262,Z3827,Z262,Z262⟩,⟨Z1169,(R (R Z5236 u15 15) u79 79),Z1169,Z1169⟩,⟨Z1928,Z6674,Z1928,Z1928⟩,(R u103 Z2832 103)⟩,⟨⟨Z395,(R (R Z4252 u15 15) u79 79),Z395,Z395⟩,⟨Z1321,Z5477,Z1321,Z1321⟩,⟨Z2076,Z6996,Z2076,Z2076⟩,(R u126 Z2990 126)⟩,⟨⟨Z579,Z4804,Z579,Z579⟩,⟨(R u29 Z1473 29),Z5859,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2360 109),(R (R Z7524 u44 44) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u126 Z3292 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1002 20),Z5114,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1761,Z6414,Z1761,Z1761⟩,⟨Z2626,(R (R Z7748 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨Z289,Z3888,Z289,Z289⟩,⟨Z1199,(R (R Z5258 u15 15) u79 79),Z1199,Z1199⟩,⟨Z1971,Z6810,Z1971,Z1971⟩,Z2859⟩,⟨⟨Z471,Z4470,Z471,Z471⟩,⟨Z1356,Z5568,Z1356,Z1356⟩,⟨(R Z2184 u108 108),Z7202,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3051⟩,⟨⟨(R u16 Z682 16),Z4854,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1502 29),Z6022,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,Z7563,Z2435,Z2435⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3677,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1083 93),Z5153,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1819,Z6478,Z1819,Z1819⟩,⟨Z2734,Z7803,Z2734,Z2734⟩⟩,⟨⟨(R u103 Z330 103),Z4074,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1216,(R (R Z5281 u15 15) u79 79),Z1216,Z1216⟩,⟨(R u103 Z2027 103),Z6838,(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2879⟩,⟨⟨Z502,Z4720,Z502,Z502⟩,⟨Z1400,Z5620,Z1400,Z1400⟩,⟨Z2241,(R (R Z7277 u44 44) u108 108),Z2241,Z2241⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨(R u16 Z795 16),(R (R Z4924 u15 15) u79 79),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u29 Z1554 29),Z6086,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2509 113),(R (R Z7598 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z931 u84 84),Z5003,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1641,Z6218,Z1641,Z1641⟩,⟨(R u113 Z2550 113),(R (R Z7653 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3764,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1141,(R (R Z5221 u15 15) u79 79),Z1141,Z1141⟩,⟨(R Z1866 u108 108),Z6606,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2817⟩,⟨⟨(R u16 Z368 16),(R (R Z4210 u15 15) u79 79),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1254,Z5445,Z1254,Z1254⟩,⟨(R u103 Z2059 103),Z6947,(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z2946⟩,⟨⟨(R Z559 u79 79),(R (R Z4770 u15 15) u79 79),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1442,Z5733,Z1442,Z1442⟩,⟨(R (R u109 Z2328 109) u125 125),Z7506,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3574,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z990 20),(R (R Z5064 u15 15) u79 79),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1712,Z6359,Z1712,Z1712⟩,⟨(R u49 Z2589 49),(R (R Z7712 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z269,Z3854,Z269,Z269⟩,⟨Z1173,(R (R Z5241 u15 15) u79 79),Z1173,Z1173⟩,⟨Z1937,Z6765,Z1937,Z1937⟩,Z2842⟩,⟨⟨Z402,Z4333,Z402,Z402⟩,⟨Z1328,Z5499,Z1328,Z1328⟩,⟨(R u109 Z2115 109),Z7015,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z3026 124)⟩,⟨⟨Z599,Z4809,Z599,Z599⟩,⟨(R u93 Z1484 93),Z5974,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2364 109),Z7534,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3299⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z1006 20),Z5122,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1788 u39 39),Z6426,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u124 Z2659 124),(R (R Z7753 u44 44) u108 108),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z294,Z3991,Z294,Z294⟩,⟨Z1203,(R (R Z5263 u15 15) u79 79),Z1203,Z1203⟩,⟨Z1975,Z6817,Z1975,Z1975⟩,Z2866⟩,⟨⟨Z483,Z4526,Z483,Z483⟩,⟨Z1360,Z5593,Z1360,Z1360⟩,⟨(R Z2188 u108 108),(R (R Z7208 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u124 Z3083 124)⟩,⟨⟨(R Z718 u80 80),Z4872,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1508 29),Z6038,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2456 u44 44),Z7572,(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3696,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1108,Z5177,Z1108,Z1108⟩,⟨Z1825,Z6498,Z1825,Z1825⟩,⟨(R u126 Z2762 126),Z7811,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4124 u15 15) u79 79),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u20 Z1220 20),(R (R Z5294 u15 15) u79 79),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2041,Z6848,Z2041,Z2041⟩,Z2883⟩,⟨⟨Z507,Z4740,Z507,Z507⟩,⟨Z1409,Z5643,Z1409,Z1409⟩,⟨(R u45 Z2304 45),Z7311,(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u16 (R Z799 u15 15) 16),(R (R Z4928 u15 15) u79 79),(R u16 (R Z799 u15 15) 16),(R u16 (R Z799 u15 15) 16)⟩,⟨(R u29 Z1566 29),Z6114,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2513 113),(R (R Z7614 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3533,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z936,Z5011,Z936,Z936⟩,⟨Z1654,Z6243,Z1654,Z1654⟩,⟨(R u113 Z2554 113),(R (R Z7667 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3800,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1145,(R (R Z5225 u15 15) u79 79),Z1145,Z1145⟩,⟨(R Z1870 u108 108),(R (R Z6630 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u103 Z2821 103)⟩,⟨⟨Z380,(R (R Z4215 u15 15) u79 79),Z380,Z380⟩,⟨(R u93 Z1287 93),Z5457,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2063 103),Z6953,(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R u124 Z2976 124)⟩,⟨⟨(R Z564 u79 79),(R (R Z4774 u15 15) u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u124 Z1449 124),Z5743,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2333 45),Z7513,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3593,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z994 20),(R (R Z5069 u15 15) u79 79),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1736,Z6378,Z1736,Z1736⟩,⟨(R u113 Z2604 113),Z7723,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z277,Z3875,Z277,Z277⟩,⟨Z1184,(R (R Z5247 u15 15) u79 79),Z1184,Z1184⟩,⟨Z1946,Z6794,Z1946,Z1946⟩,Z2849⟩,⟨⟨Z406,Z4350,Z406,Z406⟩,⟨Z1343,Z5527,Z1343,Z1343⟩,⟨Z2133,(R (R Z7088 u44 44) u108 108),Z2133,Z2133⟩,(R u124 Z3031 124)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4822,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1489 93),Z5990,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2385 45),(R (R Z7547 u44 44) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u126 (R u124 Z3303 124) 126)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3644,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1011 20),Z5133,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R u103 Z1798 103),Z6446,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u124 Z2671 124),(R (R Z7776 u44 44) u108 108),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z298,Z4006,Z298,Z298⟩,⟨(R u20 Z1207 20),(R (R Z5270 u15 15) u79 79),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u103 Z2011 103),Z6821,(R u103 Z2011 103),(R u103 Z2011 103)⟩,Z2870⟩,⟨⟨Z491,Z4556,Z491,Z491⟩,⟨Z1380,Z5601,Z1380,Z1380⟩,⟨Z2229,(R (R Z7220 u44 44) u108 108),Z2229,Z2229⟩,(R u124 Z3091 124)⟩,⟨⟨Z722,Z4910,Z722,Z722⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6054,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2485 u80 80),Z7578,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3339⟩⟩,⟨⟨⟨Z141,Z3712,Z141,Z141⟩,⟨Z1116,Z5186,Z1116,Z1116⟩,⟨Z1834,Z6518,Z1834,Z1834⟩,⟨(R u126 Z2769 126),(R (R Z7822 u44 44) u108 108),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z354,Z4146,Z354,Z354⟩,⟨Z1231,(R (R Z5302 u15 15) u79 79),Z1231,Z1231⟩,⟨Z2045,Z6857,Z2045,Z2045⟩,Z2887⟩,⟨⟨Z511,Z4747,Z511,Z511⟩,⟨Z1413,Z5671,Z1413,Z1413⟩,⟨(R u45 Z2309 45),(R (R Z7377 u44 44) u108 108),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4933 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1583 93),Z6130,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2517 113),Z7633,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3540,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z980,Z5046,Z980,Z980⟩,⟨(R Z1658 u80 80),Z6258,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2558 113),Z7677,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z244,Z3818,Z244,Z244⟩,⟨Z1154,(R (R Z5230 u15 15) u79 79),Z1154,Z1154⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6646 u44 44) u108 108),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2828⟩,⟨⟨Z386,(R (R Z4236 u15 15) u79 79),Z386,Z386⟩,⟨Z1307,Z5468,Z1307,Z1307⟩,⟨Z2069,Z6971,Z2069,Z2069⟩,(R u126 (R u124 Z2984 124) 126)⟩,⟨⟨(R u16 Z570 16),(R (R Z4779 u15 15) u79 79),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u124 Z1458 124),Z5782,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2356 109),Z7518,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3274⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z998 20),Z5093,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1755,Z6402,Z1755,Z1755⟩,⟨(R u113 Z2614 113),(R (R Z7741 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z285,Z3883,Z285,Z285⟩,⟨Z1195,(R (R Z5252 u15 15) u79 79),Z1195,Z1195⟩,⟨Z1962,Z6803,Z1962,Z1962⟩,Z2854⟩,⟨⟨(R u65 Z441 65),Z4402,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1349,Z5538,Z1349,Z1349⟩,⟨(R Z2159 u44 44),(R (R Z7154 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u124 Z3035 124)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4838,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1494 93),Z6006,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2411 109),(R (R Z7551 u44 44) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R u124 Z3307 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3671,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1070 93),Z5143,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1809 103),Z6462,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2713 113),(R (R Z7798 u44 44) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z4046,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨(R u20 Z1212 20),(R (R Z5276 u15 15) u79 79),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u103 Z2022 103),Z6828,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2874⟩,⟨⟨Z498,Z4658,Z498,Z498⟩,⟨Z1388,Z5608,Z1388,Z1388⟩,⟨(R Z2237 u108 108),Z7237,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u124 Z3100 124)⟩,⟨⟨(R u16 Z791 16),Z4917,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1534 93),Z6070,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2498 49),Z7583,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3359⟩⟩,⟨⟨⟨Z174,Z3733,Z174,Z174⟩,⟨Z1120,(R (R Z5210 u15 15) u79 79),Z1120,Z1120⟩,⟨Z1850,(R (R Z6542 u44 44) u108 108),Z1850,Z1850⟩,⟨(R u126 Z2777 126),(R (R Z7828 u44 44) u108 108),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u16 Z358 16),Z4170,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1241,Z5422,Z1241,Z1241⟩,⟨Z2050,(R (R Z6865 u44 44) u108 108),Z2050,Z2050⟩,Z2892⟩,⟨⟨(R Z533 u15 15),Z4756,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u20 Z1418 20),Z5708,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2315 109),Z7492,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3211⟩,⟨⟨Z883,Z4962,Z883,Z883⟩,⟨(R Z1604 u79 79),Z6178,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2522,Z7637,Z2522,Z2522⟩,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3501,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z926,Z4990,Z926,Z926⟩,⟨Z1628,Z6202,Z1628,Z1628⟩,⟨(R u49 Z2529 49),Z7646,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z185,Z3761,Z185,Z185⟩,⟨Z1135,(R (R Z5216 u15 15) u79 79),Z1135,Z1135⟩,⟨Z1860,(R (R Z6574 u44 44) u108 108),Z1860,Z1860⟩,Z2796⟩,⟨⟨(R u16 Z364 16),(R (R Z4200 u15 15) u79 79),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1250 u84 84),Z5434,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z2056,Z6903,Z2056,Z2056⟩,(R u113 Z2934 113)⟩,⟨⟨Z546,Z4764,Z546,Z546⟩,⟨(R u20 Z1427 20),Z5720,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2322 109),Z7501,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3237⟩⟩,⟨⟨⟨Z35,Z3569,Z35,Z35⟩,⟨(R Z985 u84 84),(R (R Z5061 u15 15) u79 79),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6350,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),(R (R Z7698 u44 44) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z263,Z3829,Z263,Z263⟩,⟨Z1170,(R (R Z5237 u15 15) u79 79),Z1170,Z1170⟩,⟨Z1931,(R (R Z6724 u44 44) u108 108),Z1931,Z1931⟩,(R u103 Z2833 103)⟩,⟨⟨Z398,Z4314,Z398,Z398⟩,⟨Z1322,Z5489,Z1322,Z1322⟩,⟨Z2082,(R (R Z7002 u44 44) u108 108),Z2082,Z2082⟩,(R u126 Z2991 126)⟩,⟨⟨(R u16 Z582 16),Z4806,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1474 29),Z5954,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7525,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,(R u126 Z3294 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1003 20),Z5116,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1762,Z6418,Z1762,Z1762⟩,⟨Z2628,(R (R Z7749 u44 44) u108 108),Z2628,Z2628⟩⟩,⟨⟨Z290,Z3980,Z290,Z290⟩,⟨Z1200,(R (R Z5259 u15 15) u79 79),Z1200,Z1200⟩,⟨Z1972,(R (R Z6811 u44 44) u108 108),Z1972,Z1972⟩,Z2860⟩,⟨⟨Z472,Z4494,Z472,Z472⟩,⟨Z1357,Z5573,Z1357,Z1357⟩,⟨(R Z2185 u108 108),Z7203,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u124 Z3079 124)⟩,⟨⟨Z696,Z4855,Z696,Z696⟩,⟨(R u29 Z1503 29),Z6026,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u16 Z2450 16),Z7567,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3689,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1091,Z5158,Z1091,Z1091⟩,⟨Z1821,Z6486,Z1821,Z1821⟩,⟨Z2750,Z7804,Z2750,Z2750⟩⟩,⟨⟨Z332,Z4078,Z332,Z332⟩,⟨Z1217,(R (R Z5284 u15 15) u79 79),Z1217,Z1217⟩,⟨(R u103 Z2028 103),Z6840,(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z2880⟩,⟨⟨Z503,Z4733,Z503,Z503⟩,⟨Z1406,Z5621,Z1406,Z1406⟩,⟨(R u45 Z2299 45),Z7307,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u16 Z796 16),(R (R Z4925 u15 15) u79 79),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1555 29),Z6090,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),(R (R Z7605 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z932 u84 84),Z5006,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1647,Z6226,Z1647,Z1647⟩,⟨(R u113 Z2551 113),Z7654,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3765,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1142,(R (R Z5222 u15 15) u79 79),Z1142,Z1142⟩,⟨Z1867,Z6610,Z1867,Z1867⟩,Z2818⟩,⟨⟨Z369,(R (R Z4212 u15 15) u79 79),Z369,Z369⟩,⟨(R u29 Z1255 29),Z5449,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2060 103),Z6948,(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R (R Z2967 u60 60) u62 62)⟩,⟨⟨(R Z560 u79 79),(R (R Z4771 u15 15) u79 79),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u124 Z1443 124),Z5734,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2329,Z7509,Z2329,Z2329⟩,(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z991 20),(R (R Z5066 u15 15) u79 79),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1723,Z6362,Z1723,Z1723⟩,⟨(R u49 Z2591 49),(R (R Z7714 u44 44) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z270,Z3861,Z270,Z270⟩,⟨Z1180,(R (R Z5242 u15 15) u79 79),Z1180,Z1180⟩,⟨Z1940,Z6768,Z1940,Z1940⟩,Z2844⟩,⟨⟨(R Z403 u80 80),Z4334,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1329,Z5502,Z1329,Z1329⟩,⟨(R u109 Z2116 109),(R (R Z7016 u44 44) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3028 124)⟩,⟨⟨Z605,Z4812,Z605,Z605⟩,⟨(R u93 Z1485 93),Z5978,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z7537,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3635,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z1007 20),Z5123,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1789,Z6430,Z1789,Z1789⟩,⟨(R u124 Z2662 124),Z7758,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z295,Z3994,Z295,Z295⟩,⟨Z1204,(R (R Z5264 u15 15) u79 79),Z1204,Z1204⟩,⟨Z1976,Z6818,Z1976,Z1976⟩,Z2867⟩,⟨⟨Z486,Z4534,Z486,Z486⟩,⟨Z1368,Z5594,Z1368,Z1368⟩,⟨Z2189,Z7209,Z2189,Z2189⟩,(R u124 Z3085 124)⟩,⟨⟨(R Z719 u80 80),(R (R Z4904 u15 15) u79 79),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1527 93),Z6046,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2482 u108 108),Z7574,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3707,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1111,Z5178,Z1111,Z1111⟩,⟨Z1828,Z6502,Z1828,Z1828⟩,⟨Z2763,(R (R Z7818 u44 44) u108 108),Z2763,Z2763⟩⟩,⟨⟨(R u103 Z345 103),Z4130,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1221,(R (R Z5297 u15 15) u79 79),Z1221,Z1221⟩,⟨Z2042,(R (R Z6849 u44 44) u108 108),Z2042,Z2042⟩,Z2884⟩,⟨⟨Z508,Z4742,Z508,Z508⟩,⟨Z1410,Z5649,Z1410,Z1410⟩,⟨(R u45 Z2305 45),(R (R Z7313 u44 44) u108 108),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u16 (R Z802 u15 15) 16),(R (R Z4930 u15 15) u79 79),(R u16 (R Z802 u15 15) 16),(R u16 (R Z802 u15 15) 16)⟩,⟨(R u29 Z1568 29),Z6118,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),(R (R Z7617 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3536,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z941 20),Z5022,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1655 u80 80),Z6246,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2555 113),(R (R Z7668 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3810,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1146,(R (R Z5226 u15 15) u79 79),Z1146,Z1146⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6634 u44 44) u108 108),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2822⟩,⟨⟨Z382,(R (R Z4216 u15 15) u79 79),Z382,Z382⟩,⟨(R u93 Z1292 93),Z5459,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2064 103),Z6954,(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u126 Z2978 126)⟩,⟨⟨Z565,(R (R Z4775 u15 15) u79 79),Z565,Z565⟩,⟨Z1451,Z5746,Z1451,Z1451⟩,⟨(R u45 Z2334 45),(R (R Z7515 u44 44) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3594,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z995 20),(R (R Z5072 u15 15) u79 79),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1737,Z6382,Z1737,Z1737⟩,⟨(R u113 Z2605 113),Z7729,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z281,Z3880,Z281,Z281⟩,⟨Z1187,(R (R Z5248 u15 15) u79 79),Z1187,Z1187⟩,⟨Z1947,Z6795,Z1947,Z1947⟩,Z2850⟩,⟨⟨(R u1 Z408 1),Z4354,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1344,Z5532,Z1344,Z1344⟩,⟨Z2136,Z7089,Z2136,Z2136⟩,(R u124 Z3032 124)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4827,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1490 93),Z5994,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2394 45),(R (R Z7548 u44 44) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3645,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z1014 20),Z5137,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1799,Z6450,Z1799,Z1799⟩,⟨(R Z2677 u84 84),(R (R Z7778 u44 44) u108 108),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z299,Z4016,Z299,Z299⟩,⟨(R u20 Z1208 20),(R (R Z5271 u15 15) u79 79),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u103 Z2013 103),(R (R Z6822 u44 44) u108 108),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2871⟩,⟨⟨Z492,Z4604,Z492,Z492⟩,⟨Z1381,Z5603,Z1381,Z1381⟩,⟨Z2232,Z7227,Z2232,Z2232⟩,(R u124 Z3093 124)⟩,⟨⟨(R u16 Z788 16),Z4911,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u93 Z1531 93),Z6058,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7580,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3351⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3713,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1117,Z5189,Z1117,Z1117⟩,⟨Z1837,Z6526,Z1837,Z1837⟩,⟨(R u126 Z2771 126),(R (R Z7823 u44 44) u108 108),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u16 Z355 16),Z4148,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1235,(R (R Z5303 u15 15) u79 79),Z1235,Z1235⟩,⟨Z2046,Z6862,Z2046,Z2046⟩,Z2889⟩,⟨⟨Z512,Z4750,Z512,Z512⟩,⟨Z1414,Z5675,Z1414,Z1414⟩,⟨(R u45 Z2312 45),(R (R Z7382 u44 44) u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4936 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),(R (R Z6142 u44 44) u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2518 113),Z7634,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3563,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z981,Z5053,Z981,Z981⟩,⟨Z1659,(R (R Z6266 u44 44) u108 108),Z1659,Z1659⟩,⟨Z2575,Z7681,Z2575,Z2575⟩⟩,⟨⟨Z247,Z3823,Z247,Z247⟩,⟨Z1155,(R (R Z5231 u15 15) u79 79),Z1155,Z1155⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6650 u44 44) u108 108),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u103 Z2829 103)⟩,⟨⟨Z389,(R (R Z4238 u15 15) u79 79),Z389,Z389⟩,⟨Z1309,Z5469,Z1309,Z1309⟩,⟨Z2072,(R (R Z6975 u44 44) u108 108),Z2072,Z2072⟩,(R u126 (R u124 Z2985 124) 126)⟩,⟨⟨(R u16 Z571 16),(R (R Z4780 u15 15) u79 79),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R Z1460 u84 84),Z5797,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2357 109),Z7520,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3284⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z999 20),Z5095,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1756,Z6403,Z1756,Z1756⟩,⟨(R u113 Z2615 113),Z7742,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z286,Z3884,Z286,Z286⟩,⟨Z1196,(R (R Z5253 u15 15) u79 79),Z1196,Z1196⟩,⟨Z1963,Z6805,Z1963,Z1963⟩,Z2855⟩,⟨⟨Z455,Z4422,Z455,Z455⟩,⟨Z1353,Z5541,Z1353,Z1353⟩,⟨Z2161,Z7174,Z2161,Z2161⟩,Z3037⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4840,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),Z6010,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7553,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R u124 Z3308 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1076 93),Z5144,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1810 103),(R (R Z6466 u44 44) u108 108),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2714 113),(R (R Z7799 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4050,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u20 Z1213 20),(R (R Z5278 u15 15) u79 79),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u103 Z2024 103),Z6831,(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z2875⟩,⟨⟨Z499,Z4694,Z499,Z499⟩,⟨Z1394,Z5612,Z1394,Z1394⟩,⟨(R Z2238 u108 108),(R (R Z7241 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨(R u16 Z792 16),Z4920,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z6074 u44 44) u108 108),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u49 Z2505 49),Z7587,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3372⟩⟩,⟨⟨⟨Z176,Z3735,Z176,Z176⟩,⟨Z1121,(R (R Z5211 u15 15) u79 79),Z1121,Z1121⟩,⟨Z1851,Z6546,Z1851,Z1851⟩,⟨(R u126 Z2778 126),(R (R Z7829 u44 44) u108 108),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z359,Z4176,Z359,Z359⟩,⟨Z1242,Z5424,Z1242,Z1242⟩,⟨(R Z2052 u39 39),(R (R Z6866 u44 44) u108 108),(R Z2052 u39 39),(R Z2052 u39 39)⟩,Z2893⟩,⟨⟨(R Z534 u15 15),Z4757,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1419,Z5710,Z1419,Z1419⟩,⟨(R u109 Z2317 109),(R (R Z7494 u44 44) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3216⟩,⟨⟨(R u20 Z894 20),Z4965,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1606,Z6182,Z1606,Z1606⟩,⟨(R u49 Z2523 49),Z7640,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3455⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26984 ok26984)
