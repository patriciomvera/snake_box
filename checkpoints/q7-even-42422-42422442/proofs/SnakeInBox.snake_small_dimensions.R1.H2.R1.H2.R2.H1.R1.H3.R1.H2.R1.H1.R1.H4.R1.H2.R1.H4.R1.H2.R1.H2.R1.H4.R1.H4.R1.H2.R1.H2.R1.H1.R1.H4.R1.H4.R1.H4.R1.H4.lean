import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
private def s35910 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3522863) (lf 9076861011850404134926) (lf 155653)) (node (lf 1351717) (lf 1008905279020490804) (lf 1351717) (lf 1351717)) (node (lf 59928820162629) (lf 1008905279020367912) (lf 59928820162629) (lf 59928820162629)) (node (lf 7047274567) (lf 1130511270958104632) (lf 7047274567) (lf 7047274567))) (node (node (lf 9740061028098481635332) (lf 3318163) (lf 9002893895968383074326) (lf 9740061028098481635332)) (node (lf 16308953267) (lf 8264843990133075312664) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632852) (lf 963886874261880878) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153052362330144976) (lf 1153059507275825232) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 117108525670547) (lf 819744752580083736) (lf 7674674288259443916838) (lf 117108525670547)) (node (lf 3825541145) (lf 9371954879332323426328) (lf 3825541145) (lf 3825541145)) (node (lf 761931) (lf 1130481580922486792) (lf 761931) (lf 761931)) (node (lf 17248985321) (lf 7674593206973476683784) (lf 17248985321) (lf 17248985321))) (node (node (lf 3825410057) (lf 918841536971112478) (lf 7969885260326791331908) (lf 3825410057)) (node (lf 139650796011678) (lf 9371954881531346681884) (lf 139650796011678) (lf 139650796011678)) (node (lf 1144037465621446814) (lf 1130522263658627092) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 2105569) (lf 9002758782482003574796) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1335435) (lf 3391803) (lf 7231952420594004721684) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 963882481382768716) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306960629957) (lf 1144052852273938472) (lf 130306960629957) (lf 130306960629957)) (node (lf 15503777959) (lf 891820483057057819) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887797121270128132100) (lf 3195245) (lf 8560036937906308562980) (lf 9887797121270128132100)) (node (lf 93091568025198314593222676) (lf 819738698689347608) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002017000365523092) (lf 7896125296833490157620) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13724936101522781798452) (lf 1071986464089030764) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7822230220957683957892) (lf 1135014318682636312) (lf 8707800042780114944038) (lf 7822230220957683957892)) (node (lf 352283) (lf 954848888546983964) (lf 352283) (lf 352283)) (node (lf 1827019) (lf 972852292208517128) (lf 1827019) (lf 1827019)) (node (lf 1024123) (lf 7674728314962298044424) (lf 1024123) (lf 1024123))) (node (node (lf 972878684850667668) (lf 10939105320) (lf 9445795923012080205892) (lf 972878684850667668)) (node (lf 46734412128261) (lf 954849988058644510) (lf 46734412128261) (lf 46734412128261)) (node (lf 1153045214564942032) (lf 1130531059885998102) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244301) (lf 8781587004781436207116) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074084997) (lf 3375437) (lf 8707754996888236507156) (lf 11074084997)) (node (lf 57727112224777) (lf 1008922871206674499) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449698319) (lf 963870381587218476) (lf 7449698319) (lf 7449698319)) (node (lf 59930162339885) (lf 1130534361507938372) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 9597722761) (lf 3391869) (lf 7969876235535350530084) (lf 9597722761)) (node (lf 31339772698647) (lf 819738698689396760) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 9371864823832450269238) (lf 119311441649815) (lf 119311441649815)) (node (lf 9298262528114529304756) (lf 6051171642093026263048) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 100615985504407) (lf 819740898585133084) (lf 9445795906519405789222) (lf 100615985504407)) (node (lf 2056363) (lf 918820090991198236) (lf 2056363) (lf 2056363)) (node (lf 6241820701) (lf 747674506507804684) (lf 6241820701) (lf 6241820701)) (node (lf 9445872513900345131196) (lf 8560262102494514708488) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 846763051944411276) (lf 100066497314860) (lf 8560262142076933308496) (lf 846763051944411276)) (node (lf 1035945575395639430) (lf 7896017198347805163550) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990887) (lf 1130517866685792292) (lf 1990887) (lf 1990887)) (node (lf 3522845) (lf 7674584203072756809742) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764852231) (lf 3490133) (lf 7305649325995941199894) (lf 4764852231)) (node (lf 11068532865973856010252) (lf 1135030264486920288) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1728595) (lf 954862082686615598) (lf 1728595) (lf 1728595)) (node (lf 17114718443) (lf 1130534361642156102) (lf 17114718443) (lf 17114718443))) (node (node (lf 12013723795) (lf 734172511369134104) (lf 9445669804630327558180) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 8264961083723387158552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348761) (lf 9298122895628379537484) (lf 53332287348761) (lf 53332287348761)) (node (lf 140204310421719) (lf 9445399573259522048008) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1253401) (lf 1134996726765027356) (lf 9445624779629170049080) (lf 1253401)) (node (lf 16980091037) (lf 8264961085922410414108) (lf 16980091037) (lf 16980091037)) (node (lf 6510338135) (lf 1130517865209397262) (lf 6510338135) (lf 6510338135)) (node (lf 9408965512754617893054) (lf 6789068428839538032652) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 253981) (lf 112155286855726) (lf 9076861052532334362712) (lf 253981)) (node (lf 7046995977) (lf 9298113863140357341214) (lf 7046995977) (lf 7046995977)) (node (lf 7315693605) (lf 1130511269750145062) (lf 7315693605) (lf 7315693605)) (node (lf 3260711) (lf 8707691943194918322190) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548883) (lf 3473717) (lf 7305586274501646270484) (lf 548883)) (node (lf 125906229436549) (lf 918834384642531382) (lf 125906229436549) (lf 125906229436549)) (node (lf 100344827939109294114947140) (lf 954863182198259752) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7986798663) (lf 936849887965347896) (lf 7986798663) (lf 7986798663))) (node (node (lf 1006739467) (lf 3473761) (lf 9445624760937472376854) (lf 1006739467)) (node (lf 31339638579237) (lf 711652306961285144) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470319253) (lf 1008923970718318638) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443662547) (lf 1130533263338471512) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108525703317) (lf 918841536568459288) (lf 8781478932684030279718) (lf 117108525703317)) (node (lf 12416639129) (lf 711654506118758428) (lf 12416639129) (lf 12416639129)) (node (lf 778315) (lf 1130485978969063432) (lf 778315) (lf 778315)) (node (lf 16443580601) (lf 8781397851398063046664) (lf 16443580601) (lf 16443580601))) (node (node (lf 84122774184073) (lf 963857187447529502) (lf 9076689904751377694788) (lf 84122774184073)) (node (lf 1441222253663977528) (lf 810734797835272222) (lf 1441222253663977528) (lf 1441222253663977528)) (node (lf 6510321745) (lf 1071938082556829716) (lf 6510321745) (lf 6510321745)) (node (lf 3260675) (lf 9445561705045130936332) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 8707691946493453205524) (lf 7158066364012550996100)) (node (lf 126456052375714) (lf 1008918473160097859) (lf 126456052375714) (lf 126456052375714)) (node (lf 8117504253868195217548) (lf 116553870065708) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1908965) (lf 936856480001851419) (lf 1908965) (lf 1908965))) (node (node (lf 10537246853) (lf 3178869) (lf 7231952429390097743908) (lf 10537246853)) (node (lf 101716973625493) (lf 1008889885857480728) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254295) (lf 8265096207105371308084) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662517) (lf 1130538762238869612) (lf 16443662517) (lf 16443662517))) (node (node (lf 47830836387863) (lf 734173611149213724) (lf 8560262118987189125158) (lf 47830836387863)) (node (lf 1548467) (lf 1144000075715117084) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 1130531058946473992) (lf 2056403) (lf 2056403)) (node (lf 2072827) (lf 8781532959386884407304) (lf 2072827) (lf 2072827))) (node (node (lf 1269787) (lf 100066497314856) (lf 8707800060372300988486) (lf 1269787)) (node (lf 1026937276964839618) (lf 1144001175226777630) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 942181) (lf 747687700647411739) (lf 942181) (lf 942181)) (node (lf 3178773) (lf 8707908114877520871436) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221601413) (lf 3490125) (lf 8560226080294565445652) (lf 13221601413)) (node (lf 10920940896786378440712) (lf 1144030862041055299) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12322920488879407054862) (lf 1135019264605519916) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16980484331) (lf 1153029265336860699) (lf 16980484331) (lf 16980484331))) (node (node (lf 14026924169) (lf 3506557) (lf 7969885242734605287460) (lf 14026924169)) (node (lf 65424633258007) (lf 1008889885857529880) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116066455) (lf 9371900852629469298742) (lf 135804116066455) (lf 135804116066455)) (node (lf 13798732086116386390102) (lf 8707502788712033533960) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 118209782161559) (lf 918841536836894748) (lf 7305793459875714990136) (lf 118209782161559)) (node (lf 499765) (lf 1134992876326207516) (lf 499765) (lf 499765)) (node (lf 15101305045) (lf 972862741059141644) (lf 15101305045) (lf 15101305045)) (node (lf 2089087) (lf 9445705818034183798792) (lf 2089087) (lf 2089087))) (node (node (lf 8117414155484147122316) (lf 116553870237740) (lf 8707908152260916215888) (lf 8117414155484147122316)) (node (lf 4765294601) (lf 7527091324072197799966) (lf 4765294601) (lf 4765294601)) (node (lf 1925315) (lf 1062939679260966939) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 8781388847497343172622) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3424599) (lf 7231871356900223533078) (lf 9597689991)) (node (lf 11142112669538808283150) (lf 1144052854756982908) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14295916691) (lf 1144013269854748718) (lf 14295916691) (lf 14295916691)) (node (lf 1958125) (lf 1153030364848504859) (lf 1958125) (lf 1958125))) (node (node (lf 29138736029715) (lf 711652308504789016) (lf 9002983975657512042532) (lf 29138736029715)) (node (lf 9076653869361651826838) (lf 7896125281440327368728) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288921) (lf 8265105231896812109908) (lf 6510288921) (lf 6510288921)) (node (lf 140204310192311) (lf 6125057697579801018376) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 48929945346069) (lf 1144000075715338268) (lf 8781623057767711047736) (lf 48929945346069)) (node (lf 516143) (lf 7896125283639350624284) (lf 516143) (lf 516143)) (node (lf 778327) (lf 1071941932995690510) (lf 778327) (lf 778327)) (node (lf 8658083937) (lf 7231862344203410636812) (lf 8658083937) (lf 8658083937))) (node (node (lf 6509797401) (lf 123156241842222) (lf 8781713156148537688168) (lf 6509797401)) (node (lf 7047159817) (lf 9371909846634584522782) (lf 7047159817) (lf 7047159817)) (node (lf 15638241477) (lf 972868789379727398) (lf 15638241477) (lf 15638241477)) (node (lf 3457321) (lf 8560181040999756775438) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 7305649324896429572116) (lf 1204357)) (node (lf 1026919682161262724) (lf 1008906383028650038) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 100344827939107644646129676) (lf 1144014369366392872) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577798375) (lf 1044936279022436408) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476787339) (lf 3195235) (lf 8560262110191096102934) (lf 11476787339)) (node (lf 64324987412501) (lf 7526983234382605828120) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704738771093) (lf 1144037459110920238) (lf 134704738771093) (lf 134704738771093)) (node (lf 9224480056519836713138) (lf 1062977065811017832) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516339626117) (lf 963859940656201752) (lf 7305793449980110340134) (lf 99516339626117)) (node (lf 499755) (lf 7822131141761518780444) (lf 499755) (lf 499755)) (node (lf 614427) (lf 1130494775062216712) (lf 614427) (lf 614427)) (node (lf 17248755897) (lf 7305739390291907379208) (lf 17248755897) (lf 17248755897))) (node (node (lf 119307280507017) (lf 1008895937332641822) (lf 9445669822222513602628) (lf 119307280507017)) (node (lf 680003) (lf 963857187447570462) (lf 680003) (lf 680003)) (node (lf 106390194929471084095537232) (lf 1130504671606538262) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3482023) (lf 8707745985290935238668) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 7674728321559367811092) (lf 2483101701)) (node (lf 31338833174565) (lf 1144026466477916236) (lf 31338833174565) (lf 31338833174565)) (node (lf 8707854109071898083468) (lf 918833285130780716) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726091) (lf 972885277557686299) (lf 15906726091) (lf 15906726091))) (node (node (lf 918820095354028164) (lf 3211639) (lf 8560118002699601379364) (lf 918820095354028164)) (node (lf 9002857885867424759972) (lf 819738698689380376) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103366625961301253300994070) (lf 9371909858729212428340) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980549845) (lf 1130538762775740532) (lf 16980549845) (lf 16980549845))) (node (node (lf 84022336846697872777953286) (lf 107212853018652) (lf 9445705834526858215462) (lf 84022336846697872777953286)) (node (lf 1564851) (lf 918820090991181852) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 1130534357481406472) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072701) (lf 8560181037701221892104) (lf 2072701) (lf 2072701))) (node (node (lf 1286299) (lf 123156241842216) (lf 8781623065464292442182) (lf 1286299)) (node (lf 8412670172895966150788) (lf 954849988058660894) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 942147) (lf 828752495148040219) (lf 942147) (lf 942147)) (node (lf 3211543) (lf 6051198666989325418510) (lf 3211543) (lf 3211543)))) (node (node (node (lf 7231862348606289805445) (lf 3440975) (lf 8707908119275567382548) (lf 7231862348606289805445)) (node (lf 7181017131) (lf 1008923977362178134) (lf 7181017131) (lf 7181017131)) (node (lf 663629) (lf 1144030862041055276) (lf 663629) (lf 663629)) (node (lf 16980484301) (lf 972886377069330459) (lf 16980484301) (lf 16980484301))) (node (node (lf 1712269) (lf 3408255) (lf 9002902910864219226148) (lf 1712269)) (node (lf 93696104730989123407855638) (lf 7527082313574408159256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076770979996205891734) (lf 9298167919530025418806) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577880279) (lf 6124985639985762959368) (lf 16577880279) (lf 16577880279))) (node (node (lf 118208171532423) (lf 963856087935901724) (lf 9002893914660080746552) (lf 118208171532423)) (node (lf 4094074925) (lf 7822230220953321111580) (lf 4094074925) (lf 4094074925)) (node (lf 14832804045) (lf 1152998479011733516) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711704186634616894) (lf 9445777875628221857800) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 86441664369572064459407374) (lf 123156241842220) (lf 8781713142954398154832) (lf 86441664369572064459407374)) (node (lf 7047159879) (lf 9371765731446508404766) (lf 7047159879) (lf 7047159879)) (node (lf 1597603) (lf 1130537657895387172) (lf 1597603) (lf 1597603)) (node (lf 3293473) (lf 7305658328797149446158) (lf 3293473) (lf 3293473)))) (node (node (node (lf 10134610055) (lf 3293529) (lf 7305739397988488773654) (lf 10134610055)) (node (lf 11142328850567594819598) (lf 702645107438092312) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8929188018558074372242) (lf 1008906378532012078) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1958097) (lf 1044949473161969744) (lf 1958097) (lf 1958097))) (node (node (lf 46732801155093) (lf 83567380365336) (lf 9003056033251550101540) (lf 46732801155093)) (node (lf 31339772813353) (lf 7896161310237346398232) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101272279) (lf 9372081013107238862932) (lf 15101272279) (lf 15101272279)) (node (lf 16577896665) (lf 7674584199774221926408) (lf 16577896665) (lf 16577896665))) (node (node (lf 31337759301641) (lf 86865915248670) (lf 9445777902016500924472) (lf 31337759301641)) (node (lf 4228309023) (lf 7896161312436369653788) (lf 4228309023) (lf 4228309023)) (node (lf 778271) (lf 738671711003901972) (lf 778271) (lf 778271)) (node (lf 17249067261) (lf 8560027917512914272268) (lf 17249067261) (lf 17249067261))) (node (node (lf 303139) (lf 138546787147822) (lf 9076897092324469669996) (lf 303139)) (node (lf 630859) (lf 98959536521256) (lf 630859) (lf 630859)) (node (lf 15906676901) (lf 1062940778772611099) (lf 15906676901) (lf 15906676901)) (node (lf 3457325) (lf 8560226076996030562318) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204359) (lf 3522871) (lf 6789149498030877360148) (lf 1204359)) (node (lf 30239724199943) (lf 1135007169977540662) (lf 30239724199943) (lf 30239724199943)) (node (lf 130305886871693) (lf 1008922871206674472) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911047) (lf 1071957876786708536) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217674763) (lf 3211625) (lf 6789149506826970382372) (lf 42334217674763)) (node (lf 64324987297813) (lf 9297870665461944008728) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406084) (lf 8264961099116549947444) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 64329148440629) (lf 1130537662458789992) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 6641530511650192507012) (lf 1008889885857701912) (lf 7674737338654227218470) (lf 6641530511650192507012)) (node (lf 516123) (lf 9371657643955939688476) (lf 516123) (lf 516123)) (node (lf 1810635) (lf 1130511267736879112) (lf 1810635) (lf 1810635)) (node (lf 1153056760913395896) (lf 8707691939896383438856) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 119309428007061) (lf 1134993975838007326) (lf 9445705851019532632132) (lf 119309428007061)) (node (lf 1728707) (lf 86864505962526) (lf 1728707) (lf 1728707)) (node (lf 141302345474265) (lf 1130512368188047382) (lf 141302345474265) (lf 141302345474265)) (node (lf 3211529) (lf 9445624755439914237964) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 9002893894868871446548) (lf 4630618117)) (node (lf 57728185999399) (lf 963886879429279828) (lf 57728185999399) (lf 57728185999399)) (node (lf 5436399631) (lf 1135006070465789996) (lf 5436399631) (lf 5436399631)) (node (lf 9224444023324234301610) (lf 1130531062973005892) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961448981879698046982) (lf 3449251) (lf 9076626836764408348708) (lf 9961448981879698046982)) (node (lf 9002857885867424645268) (lf 1008889885857513496) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038389123694614) (lf 7822338321638029361206) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443416757) (lf 6051162634893771505672) (lf 16443416757) (lf 16443416757))) (node (node (lf 87421443301523) (lf 85766403637276) (lf 9445777892120896274470) (lf 87421443301523)) (node (lf 1466539) (lf 1134992876326191132) (lf 1466539) (lf 1466539)) (node (lf 8389402717) (lf 1130538755527983112) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792889672121417788) (lf 7969930263337716285448) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1286173) (lf 139648916504616) (lf 9076861042636729712710) (lf 1286173)) (node (lf 126458200121538) (lf 1144001175226794014) (lf 126458200121538) (lf 126458200121538)) (node (lf 1990885) (lf 891802890870751259) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 6125057700878335901710) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617319431) (lf 3375445) (lf 9445795896623801139220) (lf 2617319431)) (node (lf 11068316684945203691532) (lf 1144031961552699459) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15101206733) (lf 1144037459110920236) (lf 15101206733) (lf 15101206733)) (node (lf 8523735147) (lf 1130531063107223622) (lf 8523735147) (lf 8523735147))) (node (node (lf 1543675923) (lf 3539327) (lf 8707800041680603316260) (lf 1543675923)) (node (lf 135802102669479) (lf 9297969744653746339864) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348821) (lf 8265096220299510841420) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783927) (lf 7674512142180183867400) (lf 17114783927) (lf 17114783927))) (node (node (lf 7896026205551489900690) (lf 1008892084880695324) (lf 8560181064089500958776) (lf 7896026205551489900690)) (node (lf 8389107757) (lf 9371756723147742019612) (lf 8389107757) (lf 8389107757)) (node (lf 14832738461) (lf 882783600545136654) (lf 14832738461) (lf 14832738461)) (node (lf 9445881521099734106334) (lf 9445795890026731372552) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 999903581552459926) (lf 139648916504620) (lf 9445831958406169002064) (lf 999903581552459926)) (node (lf 7047094341) (lf 9298077834343338311710) (lf 7047094341) (lf 7047094341)) (node (lf 7852597349) (lf 1153059504323035172) (lf 7852597349) (lf 7852597349)) (node (lf 3260709) (lf 9445480641351349747726) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355901063) (lf 3440987) (lf 7305793441184017317910) (lf 13355901063)) (node (lf 12282405043) (lf 6715317487938654404632) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610133) (lf 963882476215304238) (lf 64327403610133) (lf 64327403610133)) (node (lf 1941713) (lf 1130534362313244752) (lf 1941713) (lf 1941713))) (node (node (lf 86321931657363) (lf 107212584632344) (lf 9445795905419894161444) (lf 86321931657363)) (node (lf 31339772715033) (lf 8265105198911463276568) (lf 31339772715033) (lf 31339772715033)) (node (lf 14564368537) (lf 9372081019704308629600) (lf 14564368537) (lf 14564368537)) (node (lf 17249001657) (lf 8781388844198808289288) (lf 17249001657) (lf 17249001657))) (node (node (lf 3825410069) (lf 810734798842003486) (lf 9076870042139403075640) (lf 3825410069)) (node (lf 8523341855) (lf 8265105201110486532124) (lf 8523341855) (lf 8523341855)) (node (lf 15101321375) (lf 891797948303196180) (lf 15101321375) (lf 15101321375)) (node (lf 17249067233) (lf 7231871351402665394188) (lf 17249067233) (lf 17249067233))) (node (node (lf 1351843) (lf 918833285130903604) (lf 1351843) (lf 1351843)) (node (lf 1679437) (lf 123151745138728) (lf 1679437) (lf 1679437)) (node (lf 9003074085041038983332) (lf 1153012772662894630) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408175) (lf 8781623034677966864398) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 548871) (lf 3375413) (lf 9445795893325266255886) (lf 548871)) (node (lf 29140078370853) (lf 1008913530995081268) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388872717) (lf 1135006070465789992) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047274535) (lf 891813885987192859) (lf 7047274535) (lf 7047274535))) (node (node (lf 10268778631) (lf 3375457) (lf 7674737329858134196246) (lf 10268778631)) (node (lf 16308920467) (lf 9297861658262689251352) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726246480931749908) (lf 1008922871206674478) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1990771) (lf 1044953871208480856) (lf 1990771) (lf 1990771))) (node (node (lf 117110136283283) (lf 819738699561877528) (lf 7969822193439333613606) (lf 117110136283283)) (node (lf 11511025036863824265240) (lf 9372080980121890029592) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1007709) (lf 698139315229851656) (lf 1007709) (lf 1007709)) (node (lf 17248985305) (lf 7969741112153366380552) (lf 17248985305) (lf 17248985305))) (node (node (lf 5972893705) (lf 954852741804097566) (lf 8560181070686570725444) (lf 5972893705)) (node (lf 516153) (lf 9372080982320913285148) (lf 516153) (lf 516153)) (node (lf 1843297) (lf 1044920335634071572) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 9445480640251838119948) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3440955) (lf 7305739396888977145876) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 963882476215304259) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121509793800333) (lf 98959536537644) (lf 121509793800333) (lf 121509793800333)) (node (lf 1908841) (lf 891820488761327684) (lf 1908841) (lf 1908841))) (node (node (lf 10537246859) (lf 3244397) (lf 8707610890496253411364) (lf 10537246859)) (node (lf 134702322573461) (lf 918817891967893528) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834291348) (lf 8265060178308352278580) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 13724904574675183108148) (lf 1099008061853302892) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7822230220957885309060) (lf 1144003925751349272) (lf 8781587019075087368230) (lf 7822230220957885309060)) (node (lf 1007659) (lf 963856087935942684) (lf 1007659) (lf 1007659)) (node (lf 2056415) (lf 972862740790706184) (lf 2056415) (lf 2056415)) (node (lf 1040507) (lf 7969876220142187741192) (lf 1040507) (lf 1040507))) (node (node (lf 7969822186296669536392) (lf 13086588968) (lf 9076897070334237114436) (lf 7969822186296669536392)) (node (lf 97926681115943859833552900) (lf 963857187447603230) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214564909264) (lf 1062934734277804054) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3260685) (lf 9445669791436188024844) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221568645) (lf 3391821) (lf 8781541973183208931348) (lf 13221568645)) (node (lf 57728185999369) (lf 1008922877850550356) (lf 57728185999369) (lf 57728185999369)) (node (lf 7449665551) (lf 1008906378532012076) (lf 7449665551) (lf 7449665551)) (node (lf 68726792233005) (lf 1130537660042870852) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1171597) (lf 3416479) (lf 8560172045895129923620) (lf 1171597)) (node (lf 65424767508519) (lf 918817891967942680) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415255) (lf 7896161326730020814902) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 6124958618387998687240) (lf 2023543) (lf 2023543))) (node (node (lf 118208171548823) (lf 878301993364799516) (lf 9076870032243798425638) (lf 118208171548823)) (node (lf 2056347) (lf 954848888547033116) (lf 2056347) (lf 2056347)) (node (lf 8389369933) (lf 882790748511567884) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345000124) (lf 8707836055084459556872) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 990878240020267148) (lf 112161125400620) (lf 8707836094666878156880) (lf 990878240020267148)) (node (lf 5436399685) (lf 8264952079822667284510) (lf 5436399685) (lf 5436399685)) (node (lf 1892547) (lf 1130522264732368932) (lf 1892547) (lf 1892547)) (node (lf 3359007) (lf 7969732108252646506510) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617434119) (lf 3539285) (lf 7674584207470803320854) (lf 2617434119)) (node (lf 25841409253391) (lf 1144037461594194016) (lf 25841409253391) (lf 25841409253391)) (node (lf 5839167571) (lf 963869282075574318) (lf 5839167571) (lf 5839167571)) (node (lf 17114718439) (lf 1130537660177088582) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161207443) (lf 702645109250031640) (lf 8560262117887677497380) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 9297978751853001097240) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288981) (lf 9298167931624653324364) (lf 6510288981) (lf 6510288981)) (node (lf 140204310421687) (lf 6789077433839769534472) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1677910037) (lf 1134992876326379548) (lf 8560226100085774745656) (lf 1677910037)) (node (lf 138551150149788) (lf 9297978754052024352796) (lf 138551150149788) (lf 138551150149788)) (node (lf 794719) (lf 1044920335231418382) (lf 794719) (lf 794719)) (node (lf 2105473) (lf 6789077436038792790028) (lf 2105473) (lf 2105473))) (node (node (lf 253977) (lf 116553870237742) (lf 9003083083436616695896) (lf 253977)) (node (lf 7047159889) (lf 9371900839435329765406) (lf 7047159889) (lf 7047159889)) (node (lf 7852564549) (lf 1130512369261789222) (lf 7852564549) (lf 7852564549)) (node (lf 3309863) (lf 7674728318260832927758) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506485) (lf 7969669061156398088212) (lf 77978150488493595035746308)) (node (lf 98967120789636) (lf 918841538581725238) (lf 98967120789636) (lf 98967120789636)) (node (lf 100344237589254090412032012) (lf 963870381587218472) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7986798631) (lf 1130517868027969592) (lf 7986798631) (lf 7986798631))) (node (node (lf 9597722763) (lf 3490145) (lf 7969930271034297679894) (lf 9597722763)) (node (lf 31339638579221) (lf 711652307095502872) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510599237829) (lf 1135024762163740718) (lf 121510599237829) (lf 121510599237829)) (node (lf 16443662515) (lf 1130537661385048152) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516071190661) (lf 954852741401444376) (lf 9002839861568947552294) (lf 99516071190661)) (node (lf 12416622745) (lf 6641539521041959993372) (lf 12416622745) (lf 12416622745)) (node (lf 778267) (lf 738675560167014408) (lf 778267) (lf 778267)) (node (lf 16443449529) (lf 9002758780282980319240) (lf 16443449529) (lf 16443449529))) (node (node (lf 101715094462613) (lf 963859941058854942) (lf 9445624786226239815748) (lf 101715094462613)) (node (lf 565315) (lf 819741997224230942) (lf 565315) (lf 565315)) (node (lf 6510288977) (lf 1130537656821645332) (lf 6510288977) (lf 6510288977)) (node (lf 3293443) (lf 7305793435686459179020) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3350935) (lf 9002839851673342902292) (lf 1089541)) (node (lf 126455045701766) (lf 1008918479804039244) (lf 126455045701766) (lf 126455045701766)) (node (lf 8707800064226900869260) (lf 117653515911212) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976939) (lf 936856485035114564) (lf 7449976939) (lf 7449976939))) (node (node (lf 13758472325) (lf 3195253) (lf 7305739405685070168100) (lf 13758472325)) (node (lf 134702591025317) (lf 1143997876691861528) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426781003847) (lf 9371900851529957670964) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664576213) (lf 1153059509154873452) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 47832447000599) (lf 711654507528044572) (lf 8707836071577133973542) (lf 47832447000599)) (node (lf 1548459) (lf 85764994334748) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 1062934733338279944) (lf 1728667) (lf 1728667)) (node (lf 2089211) (lf 9445615746041636225032) (lf 2089211) (lf 2089211))) (node (node (lf 237595) (lf 112161125400616) (lf 9445669823322025230406) (lf 237595)) (node (lf 954875284410613892) (lf 810734797835321374) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 827427) (lf 747687708499165220) (lf 827427) (lf 827427)) (node (lf 3195157) (lf 8781713105571002810380) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074183301) (lf 3539277) (lf 9002947938064399990804) (lf 11074183301)) (node (lf 10920940896786378424328) (lf 1144030866671910996) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 12322920488879407022094) (lf 1144026463994478636) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 15906726093) (lf 1153059506470518852) (lf 15906726093) (lf 15906726093))) (node (node (lf 1712271) (lf 3539325) (lf 8560181053094384680996) (lf 1712271)) (node (lf 65424633159703) (lf 1134990677302951960) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571270) (lf 8265105215404137693238) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13798732086116386390070) (lf 9445372551661757775880) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 100615985488019) (lf 954852741669879836) (lf 7674728341350577111096) (lf 100615985488019)) (node (lf 499757) (lf 1144000075715166236) (lf 499757) (lf 499757)) (node (lf 15101305037) (lf 1130522263121756172) (lf 15101305037) (lf 15101305037)) (node (lf 70927023792239) (lf 8707908112678497615880) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 1302559) (lf 117653515894819) (lf 8781695128555888640080) (lf 1302559)) (node (lf 5973352519) (lf 7822239229252087496734) (lf 5973352519) (lf 5973352519)) (node (lf 1925283) (lf 1062939682415673380) (lf 1925283) (lf 1925283)) (node (lf 3211553) (lf 9002749776382260445198) (lf 3211553) (lf 3211553)))) (node (node (node (lf 10134560903) (lf 3473751) (lf 7969741119849947774998) (lf 10134560903)) (node (lf 11142328850567594852390) (lf 1144052852273938499) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16309215443) (lf 918834384642424878) (lf 16309215443) (lf 16309215443)) (node (lf 1958121) (lf 1153059506604736582) (lf 1958121) (lf 1958121))) (node (node (lf 29139004497941) (lf 878288798956634136) (lf 9445705833427346587684) (lf 29139004497941)) (node (lf 9076653868811560468630) (lf 8265060162915189489688) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691792317210438565912) (lf 9298122900026426048596) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 9372058511608756486326) (lf 6789140484234552836104) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1677910025) (lf 1144021518205829148) (lf 9002983986652628320312) (lf 1677910025)) (node (lf 516127) (lf 8265060165114212745244) (lf 516127) (lf 516127)) (node (lf 8523604055) (lf 1130534357884059662) (lf 8523604055) (lf 8523604055)) (node (lf 8658067553) (lf 7305649320498383061004) (lf 8658067553) (lf 8658067553))) (node (node (lf 794653) (lf 123151745310766) (lf 9076861061328427384936) (lf 794653)) (node (lf 12101532535098593296452) (lf 9298167906335885885470) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 15638241445) (lf 1130522264866586662) (lf 15638241445) (lf 15638241445)) (node (lf 3375405) (lf 8707754993589701623822) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 7674584206371291693076) (lf 1335429)) (node (lf 1026919682161262724) (lf 1008906378532118582) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 100344827939109294114897932) (lf 1008918473160097832) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638257863) (lf 1130531062167699512) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624270987) (lf 3309923) (lf 8781623039076013375510) (lf 13624270987)) (node (lf 31339638464533) (lf 7822131139562495524888) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206597) (lf 1144052852273938478) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007157) (lf 1130533264412213352) (lf 2007157) (lf 2007157))) (node (node (lf 117108525670533) (lf 963853888912908312) (lf 7674728331454972461094) (lf 117108525670533)) (node (lf 499739) (lf 7895918118056491204636) (lf 499739) (lf 499739)) (node (lf 104576584825608356753915930) (lf 828747552714588168) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 15638143161) (lf 7674674271766769500168) (lf 15638143161) (lf 15638143161))) (node (node (lf 119309428007063) (lf 1008893184392585246) (lf 8560262135479863541828) (lf 119309428007063)) (node (lf 1614019) (lf 1008893184392364062) (lf 1614019) (lf 1614019)) (node (lf 123710025179345) (lf 882790749182656534) (lf 123710025179345) (lf 123710025179345)) (node (lf 3514795) (lf 7969885229540465754124) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 3473729) (lf 7969876226739257507860) (lf 4630585349)) (node (lf 22542605918217) (lf 1144026463994478659) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449747531) (lf 954862082686615596) (lf 7449747531) (lf 7449747531)) (node (lf 15906726059) (lf 972885282054144068) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 3252619) (lf 8707691955289546227748) (lf 1171471)) (node (lf 9002857885867424759956) (lf 918817891967926296) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 9298167918430513791028) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549813) (lf 1153055653616320539) (lf 16980549813) (lf 16980549813))) (node (node (lf 84023517438318590189256710) (lf 89620667007004) (lf 8707908129171172032550) (lf 84023517438318590189256710)) (node (lf 1564843) (lf 954848888547016732) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 1098963530357309448) (lf 1810525) (lf 1810525)) (node (lf 70926889558125) (lf 8707754990291166740488) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1302683) (lf 123158389325864) (lf 9445705852119044259910) (lf 1302683)) (node (lf 1630279) (lf 963857187447619614) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 828752501791981604) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277079) (lf 6051207674188580175886) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1105927) (lf 3457359) (lf 9003056024455457079316) (lf 1105927)) (node (lf 128654337392778) (lf 1135024762163740739) (lf 128654337392778) (lf 128654337392778)) (node (lf 6510223437) (lf 1008923970718318636) (lf 6510223437) (lf 6510223437)) (node (lf 139104127590605) (lf 972886381565771846) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1712265) (lf 3441023) (lf 9445624768634053771300) (lf 1712265)) (node (lf 93696104703966975552176150) (lf 7822230218754297856024) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061472918) (lf 9371954895824997842998) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880247) (lf 6789068426640514777096) (lf 16577880247) (lf 16577880247))) (node (node (lf 118209782210711) (lf 963859940924637212) (lf 9076680890955053170744) (lf 118209782210711)) (node (lf 4094074909) (lf 7896017197248293535772) (lf 4094074909) (lf 4094074909)) (node (lf 16980353237) (lf 1153059502712422412) (lf 16980353237) (lf 16980353237)) (node (lf 115457138711704186097745982) (lf 8781713103371979554824) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 105014031999119) (lf 123151745310764) (lf 9076861048134287851600) (lf 105014031999119)) (node (lf 5973270537) (lf 7822338308443889827870) (lf 5973270537) (lf 5973270537)) (node (lf 8929278100447367282850) (lf 1107975676205760539) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178789) (lf 7674593210272011567118) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208351879) (lf 3342681) (lf 7674674279463350894614) (lf 11208351879)) (node (lf 91277957943849737030778894) (lf 702645107706527768) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1744981) (lf 1135007169977434158) (lf 1744981) (lf 1744981)) (node (lf 1941737) (lf 1130531063778312272) (lf 1941737) (lf 1941737))) (node (node (lf 46732801187861) (lf 107212584615960) (lf 9445777891021384646692) (lf 46732801187861)) (node (lf 31339772813337) (lf 8265096191712208519192) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564384921) (lf 9298167937122211463254) (lf 14564384921) (lf 14564384921)) (node (lf 16577896633) (lf 7969732104954111623176) (lf 16577896633) (lf 16577896633))) (node (node (lf 48929945346057) (lf 107212987269150) (lf 8781713129760258621496) (lf 48929945346057)) (node (lf 8523341879) (lf 8265096193911231774748) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 1130493676355878932) (lf 8523603999) (lf 8523603999)) (node (lf 141304359002337) (lf 9002749775282748817420) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 319523) (lf 139648916504622) (lf 9445831973799331790956) (lf 319523)) (node (lf 15772262603) (lf 112155286667304) (lf 15772262603) (lf 15772262603)) (node (lf 16443547845) (lf 1062940781927301158) (lf 16443547845) (lf 16443547845)) (node (lf 3506477) (lf 8707800029585975410702) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1335431) (lf 3178809) (lf 7969741118750436147220) (lf 1335431)) (node (lf 56628540203047) (lf 1144014369366499382) (lf 56628540203047) (lf 56628540203047)) (node (lf 121510062301381) (lf 1008923970718318632) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911015) (lf 1130537659237564472) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217674757) (lf 3260777) (lf 7305658340891777351716) (lf 42334217674757)) (node (lf 93089501971846011145191444) (lf 9371657641756916432920) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8117540287063797563540) (lf 9297978767246163886132) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727329300533) (lf 1130538761970434152) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 7822122132367603810436) (lf 1008913529116033048) (lf 8707755006783841157158) (lf 7822122132367603810436)) (node (lf 417835) (lf 85764994301980) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 1130512367248523272) (lf 2056413) (lf 2056413)) (node (lf 1108019664322756792) (lf 9002839845076273135624) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 119309428007049) (lf 1135014319085289502) (lf 8707908145663846449220) (lf 119309428007049)) (node (lf 1613893) (lf 810734797835304990) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005191888) (lf 1130517865746268182) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3227913) (lf 7969930265536739541004) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483200005) (lf 3227973) (lf 7674737328758622568468) (lf 2483200005)) (node (lf 57727112241161) (lf 963886874261880899) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449747471) (lf 1144013269854748716) (lf 7449747471) (lf 7449747471)) (node (lf 1941613) (lf 1062957274601717828) (lf 1941613) (lf 1941613))) (node (node (lf 10671480971) (lf 3187075) (lf 9445561718239270469668) (lf 10671480971)) (node (lf 1499191) (lf 1134990677302935576) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 7896125297933001785398) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664461525) (lf 6789032397843495747592) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 100615582834835) (lf 107212853067804) (lf 8781713119864653971494) (lf 100615582834835)) (node (lf 1466523) (lf 1144000075715149852) (lf 1466523) (lf 1466523)) (node (lf 6510321693) (lf 1153006725885853704) (lf 6510321693) (lf 6510321693)) (node (lf 114852565098911132447113276) (lf 8560226073697495678984) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1946329101) (lf 10939121708) (lf 9445795924111591833670) (lf 1946329101)) (node (lf 117661100425350) (lf 6715425577628246376478) (lf 117661100425350) (lf 117661100425350)) (node (lf 1876163) (lf 891802896575283236) (lf 1876163) (lf 1876163)) (node (lf 3440925) (lf 6789140487533087719438) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764803079) (lf 3391829) (lf 9445831925420820168724) (lf 4764803079)) (node (lf 11068532865973856059428) (lf 1144031966183538774) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15101206733) (lf 1144052852273938476) (lf 15101206733) (lf 15101206733)) (node (lf 69826438291503) (lf 1062958374113345606) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10134659219) (lf 3178881) (lf 8781587017975575740452) (lf 10134659219)) (node (lf 135802102669463) (lf 9371756720948718764056) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401685) (lf 9298113888429124780108) (lf 5973401685) (lf 5973401685)) (node (lf 16577781975) (lf 7969660047360073564168) (lf 16577781975) (lf 16577781975))) (node (node (lf 7896026202252887867526) (lf 1008895937198424092) (lf 8707755016679445807160) (lf 7896026202252887867526)) (node (lf 8389107741) (lf 7527091322972686172188) (lf 8389107741) (lf 8389107741)) (node (lf 16980353181) (lf 1130511268139532302) (lf 16980353181) (lf 16980353181)) (node (lf 9445881521099734106302) (lf 9445804897225986129928) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 999903581552459918) (lf 139646432993324) (lf 8707908156658962727000) (lf 999903581552459918)) (node (lf 5436383241) (lf 9371864810638310735902) (lf 5436383241) (lf 5436383241)) (node (lf 7047258181) (lf 828753601303609382) (lf 7047258181) (lf 7047258181)) (node (lf 3309861) (lf 7305739393590442262542) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13356032135) (lf 3473755) (lf 7674728322658879438870) (lf 13356032135)) (node (lf 12148170899) (lf 7526974227183351070744) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 1008918473160097838) (lf 64327135043605) (lf 64327135043605)) (node (lf 2105577) (lf 1130537660848177232) (lf 2105577) (lf 2105577))) (node (node (lf 99516071190675) (lf 810737553325326360) (lf 9445804912619148918820) (lf 99516071190675)) (node (lf 3825639465) (lf 9298122867041077215256) (lf 3825639465) (lf 3825639465)) (node (lf 15101272217) (lf 698134917183275016) (lf 15101272217) (lf 15101272217)) (node (lf 16577798361) (lf 9002749773083725561864) (lf 16577798361) (lf 16577798361))) (node (node (lf 5972893717) (lf 878300893987373086) (lf 9445804923614265196600) (lf 5972893717)) (node (lf 12819292319) (lf 9298122869240100470812) (lf 12819292319) (lf 12819292319)) (node (lf 17114587351) (lf 1130512368053829652) (lf 17114587351) (lf 17114587351)) (node (lf 2105597) (lf 7305658327697637818380) (lf 2105597) (lf 2105597))) (node (node (lf 1368227) (lf 954862087988478004) (lf 1368227) (lf 1368227)) (node (lf 44535388921925) (lf 138546786975784) (lf 44535388921925) (lf 44535388921925)) (node (lf 1892455) (lf 1153059504457252902) (lf 1892455) (lf 1892455)) (node (lf 3440943) (lf 8707908115977032499214) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 155659) (lf 3391797) (lf 9445804900524521013262) (lf 155659)) (node (lf 88255274378863047984037892) (lf 1144013269854871604) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 59928820162573) (lf 1144013269854748712) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986864231) (lf 891813891691561016) (lf 7986864231) (lf 7986864231))) (node (node (lf 10268778629) (lf 3408225) (lf 7969885235038023893014) (lf 10268778629)) (node (lf 8929043885775664726162) (lf 9371648634557661675544) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400518164) (lf 1135023662652096558) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986913395) (lf 1130531064315183192) (lf 7986913395) (lf 7986913395))) (node (node (lf 86321931657349) (lf 918823944382414872) (lf 8560118003799113007142) (lf 86321931657349)) (node (lf 101717107974297) (lf 711654505716105244) (lf 101717107974297) (lf 101717107974297)) (node (lf 761883) (lf 1130484879457419272) (lf 761883) (lf 761883)) (node (lf 17248985273) (lf 8560036922513145774088) (lf 17248985273) (lf 17248985273))) (node (node (lf 5973155865) (lf 954849988058832926) (lf 8707755023276515573828) (lf 5973155865)) (node (lf 1056831) (lf 86864371712030) (lf 1056831) (lf 1056831)) (node (lf 6510338137) (lf 1130531059751780372) (lf 6510338137) (lf 6510338137)) (node (lf 3195139) (lf 7231952416195958210572) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3473723) (lf 7969822183543728963604) (lf 1335443)) (node (lf 127005875298439) (lf 963882483530252364) (lf 127005875298439) (lf 127005875298439)) (node (lf 130305886822541) (lf 100059182383148) (lf 130305886822541) (lf 130305886822541)) (node (lf 1621353597059760168) (lf 891820486613844036) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 13758472331) (lf 3285391) (lf 9002758795676143108132) (lf 13758472331)) (node (lf 103916265447589) (lf 954846689523728408) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 9298077846437966217268) (lf 1761367) (lf 1761367)) (node (lf 16980549875) (lf 1130537662727225452) (lf 16980549875) (lf 16980549875))) (node (node (lf 1237015) (lf 1143997876692082712) (lf 9002947947960004640806) (lf 1237015)) (node (lf 94905178124558540946620442) (lf 1008892084880736284) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826971) (lf 1130522262853320712) (lf 1826971) (lf 1826971)) (node (lf 1007731) (lf 8560172030501967134728) (lf 1007731) (lf 1007731))) (node (node (lf 972878684850667656) (lf 10939121704) (lf 7969930297422576746566) (lf 972878684850667656)) (node (lf 125908377247941) (lf 1008893184392396830) (lf 125908377247941) (lf 125908377247941)) (node (lf 1153045214430691536) (lf 1130538756467507222) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3326221) (lf 8707836057283482812428) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000375941) (lf 3440973) (lf 9002902902068126203924) (lf 10000375941)) (node (lf 10920724715757726105608) (lf 1135023662652096579) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12322920488879407054918) (lf 1144014369366392876) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 13429788191944845590604) (lf 1107993270875504708) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 14026924173) (lf 3441021) (lf 8707745998485074772004) (lf 14026924173)) (node (lf 65424767508503) (lf 954846689523777560) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164807) (lf 8265096208204882935862) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975260759) (lf 6789041405042750504968) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 100615582834823) (lf 918823944650850332) (lf 9445804913718660546598) (lf 100615582834823)) (node (lf 9224227824150015983770) (lf 963856087935991836) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241755165) (lf 1130512367516958732) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513899808129212) (lf 8781623031379431981064) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 990895282651873428) (lf 112155286855724) (lf 8781623070961850581072) (lf 990895282651873428)) (node (lf 5973270597) (lf 9297969747952281223198) (lf 5973270597) (lf 5973270597)) (node (lf 1892515) (lf 1044925283906158628) (lf 1892515) (lf 1892515)) (node (lf 3408159) (lf 8560027918612425900046) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764917767) (lf 3359063) (lf 8560027923010472411158) (lf 4764917767)) (node (lf 61026049810471) (lf 1144037459110920259) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430150867) (lf 1008905279020367918) (lf 14430150867) (lf 14430150867)) (node (lf 139654017663206) (lf 1107994367903711259) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7748434236364146507923) (lf 878287699444989976) (lf 8707836070477622345764) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 9371765728147973521432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332377) (lf 9371954907919625748556) (lf 53332287332377) (lf 53332287332377)) (node (lf 140204310323415) (lf 7969669054559328321544) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 13745439023113) (lf 1135014318951071772) (lf 8707800052675719594040) (lf 13745439023113)) (node (lf 1564735) (lf 9371765730346996776988) (lf 1564735) (lf 1564735)) (node (lf 8523620447) (lf 1130531059349127182) (lf 8523620447) (lf 8523620447)) (node (lf 70927023841377) (lf 6125057699778824273932) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 794655) (lf 117660831105070) (lf 9445804941206451241048) (lf 794655)) (node (lf 5973352457) (lf 8265105202209998159902) (lf 5973352457) (lf 5973352457)) (node (lf 7852564517) (lf 936839992360697894) (lf 7852564517) (lf 7852564517)) (node (lf 3326247) (lf 7674737325460087685134) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1106053) (lf 3522869) (lf 6125057704176870785044) (lf 1106053)) (node (lf 125356406513826) (lf 954863182198366262) (lf 125356406513826) (lf 125356406513826)) (node (lf 100344827885064449117683724) (lf 1008906378532012072) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 6912794663) (lf 972878684984377400) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476770955) (lf 3514795) (lf 8560226081394077073430) (lf 11476770955)) (node (lf 29140480991253) (lf 6641539518842936737816) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771141) (lf 1144031961552699438) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880275) (lf 1130538760896692312) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108257235077) (lf 954846689523949592) (lf 9076626837863919976486) (lf 117108257235077)) (node (lf 101717040857240) (lf 6715326497336932417564) (lf 101717040857240) (lf 101717040857240)) (node (lf 680011) (lf 1130493675550572552) (lf 680011) (lf 680011)) (node (lf 17248887001) (lf 9445480638052814864392) (lf 17248887001) (lf 17248887001))) (node (node (lf 119307280507029) (lf 963857187447791646) (lf 7969930296323065118788) (lf 119307280507029)) (node (lf 581699) (lf 918821190502776862) (lf 581699) (lf 581699)) (node (lf 8657838169) (lf 1153059503249293332) (lf 8657838169) (lf 8657838169)) (node (lf 3326211) (lf 7969876222341210996748) (lf 3326211) (lf 3326211)))) (node (node (node (lf 872488965) (lf 3375425) (lf 9445561709443177447444) (lf 872488965)) (node (lf 1035927981061849222) (lf 1135019264605519939) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854109071898132620) (lf 123151745138732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 109412288176133265261412394) (lf 936856482887630916) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13758603405) (lf 3277173) (lf 7674674287159932289060) (lf 13758603405)) (node (lf 134702591025301) (lf 83565971079192) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426780905495) (lf 8265105214304626065460) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576181) (lf 1130537662861443182) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 30238650327059) (lf 878288799225069596) (lf 8781623047872106397734) (lf 30238650327059)) (node (lf 1548443) (lf 810733698323677212) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 1130533257969762312) (lf 2056395) (lf 2056395)) (node (lf 2056435) (lf 7674737322161552801800) (lf 2056435) (lf 2056435))) (node (node (lf 253979) (lf 112163272884264) (lf 8560262136579375169606) (lf 253979)) (node (lf 1026932878448541828) (lf 819741997224280094) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 942183) (lf 747687706351681572) (lf 942183) (lf 942183)) (node (lf 3277077) (lf 9076861010750892507148) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221666949) (lf 3359055) (lf 8781623037976501747732) (lf 13221666949)) (node (lf 3154485291) (lf 1008923975214694486) (lf 3154485291) (lf 3154485291)) (node (lf 12322920488879004368910) (lf 963886874261880876) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16980484325) (lf 936857584546742342) (lf 16980484325) (lf 16980484325))) (node (node (lf 1155209) (lf 3359103) (lf 8707755005684329529380) (lf 1155209)) (node (lf 93694038668630720082395158) (lf 1143997876691910680) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8191327264458147414166) (lf 9298122883533751631926) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13798700558169410289718) (lf 5534689829625983565832) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118208171532435) (lf 954848888547205148) (lf 8560172056890246201400) (lf 118208171532435)) (node (lf 499741) (lf 6715425576528734748700) (lf 499741) (lf 499741)) (node (lf 16980386013) (lf 1044920335097200652) (lf 16980386013) (lf 16980386013)) (node (lf 115457138711704186634747998) (lf 8781695088973470040072) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 2080563215) (lf 117658683621420) (lf 9003056057440805912656) (lf 2080563215)) (node (lf 7047094343) (lf 8264961087021922041886) (lf 7047094343) (lf 7047094343)) (node (lf 1990851) (lf 1062939680268189732) (lf 1990851) (lf 1990851)) (node (lf 3244321) (lf 9445471634152094990350) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11208302727) (lf 3490135) (lf 8707610882799672016918) (lf 11208302727)) (node (lf 11142328842320922066958) (lf 1144052856904466556) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14430134419) (lf 954863182198259758) (lf 14430134419) (lf 14430134419)) (node (lf 17248936145) (lf 972891879123910736) (lf 17248936145) (lf 17248936145))) (node (node (lf 46731190542357) (lf 89620398538776) (lf 8707908128071660404772) (lf 46731190542357)) (node (lf 1515577) (lf 9298077831044803428376) (lf 1515577) (lf 1515577)) (node (lf 14564384981) (lf 9298167936022699835476) (lf 14564384981) (lf 14564384981)) (node (lf 17249001717) (lf 7231862342004387381256) (lf 17249001717) (lf 17249001717))) (node (node (lf 3825410071) (lf 89620801191966) (lf 9445705844422462865464) (lf 3825410071)) (node (lf 1040447) (lf 9298077833243826683932) (lf 1040447) (lf 1040447)) (node (lf 6376054815) (lf 1153059502846640142) (lf 6376054815) (lf 6376054815)) (node (lf 1729453183866994784) (lf 7674584201973245181964) (lf 1729453183866994784) (lf 1729453183866994784))) (node (node (lf 794649) (lf 123158389325870) (lf 9076870070726705397868) (lf 794649)) (node (lf 12101460473105837752328) (lf 9371954882630858309662) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 16443613413) (lf 1044926383417786406) (lf 16443613413) (lf 16443613413)) (node (lf 3391789) (lf 9445624756539425865742) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597573) (lf 3473719) (lf 7969732111551181389844) (lf 1597573)) (node (lf 1368103) (lf 1008913531129298998) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 1144026463994478632) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257831) (lf 1062950674377408539) (lf 15638257831) (lf 15638257831))) (node (node (lf 7453250302387237781643) (lf 3342691) (lf 9445705825730765193238) (lf 7453250302387237781643)) (node (lf 64325255864357) (lf 7895918115857467949080) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007206549) (lf 7527091336166825705524) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727329415253) (lf 1071984265065775208) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 117110136348821) (lf 963877532842246168) (lf 8707745999584586399782) (lf 117110136348821)) (node (lf 516147) (lf 8264852999531353325596) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 1130504670667014152) (lf 1827037) (lf 1827037)) (node (lf 1153056760913527000) (lf 7969822176946659196936) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 101715094446217) (lf 1008913529518686238) (lf 8707836088069808390212) (lf 101715094446217)) (node (lf 1630403) (lf 1134993975837786142) (lf 1630403) (lf 1630403)) (node (lf 141302345490649) (lf 882787998591647766) (lf 141302345490649) (lf 141302345490649)) (node (lf 3547567) (lf 8560181039900245147660) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3506497) (lf 8560172037099036901396) (lf 1409392645)) (node (lf 57727112241189) (lf 1144026468625399884) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436432399) (lf 963869282075574316) (lf 5436432399) (lf 5436432399)) (node (lf 16040943819) (lf 1130522266879852612) (lf 16040943819) (lf 16040943819))) (node (node (lf 25840603750411) (lf 3277175) (lf 8781478931584518651940) (lf 25840603750411)) (node (lf 9002839869819446395028) (lf 954846689523761176) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511405016791359471638) (lf 9371954894725486215220) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16443547861) (lf 1153059509691744372) (lf 16443547861) (lf 16443547861))) (node (node (lf 84023517546404981246148614) (lf 85766403620892) (lf 9003056034351061729318) (lf 84023517546404981246148614)) (node (lf 1564827) (lf 963856087935975452) (lf 1564827) (lf 1564827)) (node (lf 6510321749) (lf 1130537656016338952) (lf 6510321749) (lf 6510321749)) (node (lf 114852675792889672658419772) (lf 8781541966586139164680) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1269907) (lf 138549404860456) (lf 8707908146763358076998) (lf 1269907)) (node (lf 712775) (lf 1008893184392413214) (lf 712775) (lf 712775)) (node (lf 1892581) (lf 1130504672546062372) (lf 1892581) (lf 1892581)) (node (lf 3326231) (lf 6789077437138304417806) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1006706695) (lf 3490127) (lf 9003074038853966594068) (lf 1006706695)) (node (lf 59926403964941) (lf 1135024766928781398) (lf 59926403964941) (lf 59926403964941)) (node (lf 794705) (lf 1144031961552699436) (lf 794705) (lf 794705)) (node (lf 1135037413930598604) (lf 1130522267014070342) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 114358739894408) (lf 3473791) (lf 7969930278730879074340) (lf 114358739894408)) (node (lf 93696104730989123407757334) (lf 7896017195049270280216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798001593970114710) (lf 9372080996614564446262) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783975) (lf 7231790284410349322248) (lf 17114783975) (lf 17114783975))) (node (node (lf 6715326495144419672198) (lf 963856087936163868) (lf 9445615772429915291704) (lf 6715326495144419672198)) (node (lf 8389107765) (lf 8264952078723155656732) (lf 8389107765) (lf 8389107765)) (node (lf 14832803997) (lf 828747553117241358) (lf 14832803997) (lf 14832803997)) (node (lf 115457101795695841518534718) (lf 9003074032256896827400) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 855771350710796430) (lf 123158389325868) (lf 9445795929609149972560) (lf 855771350710796430)) (node (lf 7047012361) (lf 7896125284738862252062) (lf 7047012361) (lf 7047012361)) (node (lf 1876069) (lf 1130538757407031332) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 8707610878401625505806) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355835527) (lf 3359067) (lf 8560117995003019984918) (lf 13355835527)) (node (lf 1466419) (lf 702645107840745496) (lf 1466419) (lf 1466419)) (node (lf 64327403610181) (lf 1144014369366392878) (lf 64327403610181) (lf 64327403610181)) (node (lf 17248919761) (lf 1062963871671484496) (lf 17248919761) (lf 17248919761))) (node (node (lf 83418980732527781374738436) (lf 89620398587928) (lf 8781713118765142343716) (lf 83418980732527781374738436)) (node (lf 3825655849) (lf 9298113859841822457880) (lf 3825655849) (lf 3825655849)) (node (lf 15101272277) (lf 9371954913417183887446) (lf 15101272277) (lf 15101272277)) (node (lf 17249001705) (lf 8560027915313891016712) (lf 17249001705) (lf 17249001705))) (node (node (lf 48932092846103) (lf 89620801241118) (lf 9076861034940148318264) (lf 48932092846103)) (node (lf 4228243487) (lf 9298113862040845713436) (lf 4228243487) (lf 4228243487)) (node (lf 15101321431) (lf 828743699054944276) (lf 15101321431) (lf 15101321431)) (node (lf 2105599) (lf 9445471633052583362572) (lf 2105599) (lf 2105599))) (node (node (lf 352291) (lf 139646432993326) (lf 9445840980998586548332) (lf 352291)) (node (lf 13758980235) (lf 123151745122344) (lf 13758980235) (lf 13758980235)) (node (lf 16443547813) (lf 1062940779779817510) (lf 16443547813) (lf 16443547813)) (node (lf 3522861) (lf 9445669792535699652622) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1597575) (lf 3211577) (lf 8560036929110215540756) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 954875276826345539) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130306155323589) (lf 1135030259721961512) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577781959) (lf 1130538758749208632) (lf 16577781959) (lf 16577781959))) (node (node (lf 42334217805837) (lf 3342697) (lf 7674593222366639472676) (lf 42334217805837)) (node (lf 93091568025198314593337380) (lf 83565971046424) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834406036) (lf 9371765743541136310324) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329169461) (lf 1153049058358591592) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7822230220957885309074) (lf 1134996726496591896) (lf 9445624769733565399078) (lf 7822230220957885309074)) (node (lf 417819) (lf 810733698323644444) (lf 417819) (lf 417819)) (node (lf 1810587) (lf 936833943771676680) (lf 1810587) (lf 1810587)) (node (lf 1153056760108089528) (lf 9445561702846107680776) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 828746454143238280) (lf 1144001175226966046) (lf 9445777908613570691140) (lf 828746454143238280)) (node (lf 5704884293) (lf 819741997224263710) (lf 5704884293) (lf 5704884293)) (node (lf 1013431976714764496) (lf 972862741730230294) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3293449) (lf 8560226075896518934540) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3424585) (lf 7969885233938512265236) (lf 4630683653)) (node (lf 31338833158153) (lf 963886881576763476) (lf 31338833158153) (lf 31338833158153)) (node (lf 7449698375) (lf 918834384642424876) (lf 7449698375) (lf 7449698375)) (node (lf 68726792478797) (lf 1130533261996294212) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10671480967) (lf 3219847) (lf 7305793448880598712356) (lf 10671480967)) (node (lf 31339772796967) (lf 1143997876691894296) (lf 31339772796967) (lf 31339772796967)) (node (lf 122610110881991) (lf 8265060179407863906358) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664461493) (lf 7674476113383164837896) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118207768879251) (lf 810737553593761820) (lf 9003074048749571244070) (lf 118207768879251)) (node (lf 2056371) (lf 810733698323693596) (lf 2056371) (lf 2056371)) (node (lf 6241820749) (lf 1153059502443986952) (lf 6241820749) (lf 6241820749)) (node (lf 139104664527037) (lf 8707800026287440527368) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85837127663780156267462668) (lf 4496670764) (lf 9445804931310846591046) (lf 85837127663780156267462668)) (node (lf 126457193447558) (lf 7527082316872943042590) (lf 126457193447558) (lf 126457193447558)) (node (lf 1876131) (lf 1130512369127571492) (lf 1876131) (lf 1876131)) (node (lf 3473693) (lf 7231862345302922264590) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1543626759) (lf 3424597) (lf 6789140491931134230550) (lf 1543626759)) (node (lf 11068532857727317475340) (lf 1135030262339436640) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1712333) (lf 819754091852234798) (lf 1712333) (lf 1712333)) (node (lf 7449927727) (lf 1130533262130511942) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013707411) (lf 3211649) (lf 9002947946860493013028) (lf 12013707411)) (node (lf 135801968418967) (lf 7527091320773662916632) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106603545) (lf 9371900864724097204300) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577781943) (lf 8559955857719852957704) (lf 16577781943) (lf 16577781943))) (node (node (lf 7896026205551489900678) (lf 1008892084880957468) (lf 9002902921859335503928) (lf 7896026205551489900678)) (node (lf 12685058205) (lf 7822239228152575868956) (lf 12685058205) (lf 12685058205)) (node (lf 9298167940976408625308) (lf 891797947900542990) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9445881521099733975230) (lf 9445831918823750402056) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8191210140077751713934) (lf 98966985670702) (lf 8781695132953935151192) (lf 8191210140077751713934)) (node (lf 7047159877) (lf 7896161313535881281566) (lf 7047159877) (lf 7047159877)) (node (lf 7047258149) (lf 1130504672680280102) (lf 7047258149) (lf 7047258149)) (node (lf 3162407) (lf 7674674275065304383502) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122313) (lf 3490139) (lf 7969876227838769135638) (lf 1122313)) (node (lf 16308936883) (lf 7822122132363240767512) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632900) (lf 1135019264605519918) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1908945) (lf 1153035862406725659) (lf 1908945) (lf 1908945))) (node (node (lf 117108257235091) (lf 810731500307120152) (lf 7231952430489609371686) (lf 117108257235091)) (node (lf 3825639449) (lf 9371909843336049639448) (lf 3825639449) (lf 3825639449)) (node (lf 1008925627905638552) (lf 1130480481410842632) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 16577798329) (lf 9445471630853560107016) (lf 16577798329) (lf 16577798329))) (node (node (lf 31337759285257) (lf 918823944785068062) (lf 9076897063737167347768) (lf 31337759285257)) (node (lf 17114325175) (lf 9371909845535072895004) (lf 17114325175) (lf 17114325175)) (node (lf 14967038111) (lf 936833944576983060) (lf 14967038111) (lf 14967038111)) (node (lf 17249050849) (lf 7674593209172499939340) (lf 17249050849) (lf 17249050849))) (node (node (lf 1400995) (lf 963869282075697204) (lf 1400995) (lf 1400995)) (node (lf 59928820162635) (lf 819754091852234792) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449944167) (lf 882806692436803640) (lf 7449944167) (lf 7449944167)) (node (lf 3457327) (lf 9445777878926756741134) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 286739) (lf 3424565) (lf 6789077440436839301140) (lf 286739)) (node (lf 88255274414891845003001860) (lf 918834390481076278) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 59928551661581) (lf 918834384642424872) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449927719) (lf 1130512370469748792) (lf 7449927719) (lf 7449927719))) (node (node (lf 83572078723204) (lf 3440993) (lf 8560181045397803286550) (lf 83572078723204)) (node (lf 1482805) (lf 711652306692849688) (lf 1482805) (lf 1482805)) (node (lf 134704470319301) (lf 1144030862041055278) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896691) (lf 1062968269717995608) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516339658901) (lf 918817891968114712) (lf 8707691956389057855526) (lf 99516339658901)) (node (lf 12416639157) (lf 711654505984540700) (lf 12416639157) (lf 12416639157)) (node (lf 778323) (lf 698140414741495816) (lf 778323) (lf 778323)) (node (lf 16443580633) (lf 8707610875103090622472) (lf 16443580633) (lf 16443580633))) (node (node (lf 48932092846089) (lf 954870333990141982) (lf 9002902928456405270596) (lf 48932092846089)) (node (lf 1056825) (lf 86864505929758) (lf 1056825) (lf 1056825)) (node (lf 8657838175) (lf 1062934734143586324) (lf 8657838175) (lf 8657838175)) (node (lf 3219847) (lf 8781478918390379118604) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 3506491) (lf 8560117993903508357140) (lf 1597587)) (node (lf 100066766635142) (lf 1008918477656555596) (lf 100066766635142) (lf 100066766635142)) (node (lf 8707854109071898132676) (lf 112155286683692) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1908967) (lf 1130512371275055172) (lf 1908967) (lf 1908967))) (node (node (lf 112710479093899) (lf 3482023) (lf 9445480653445977653284) (lf 112710479093899)) (node (lf 103916265447573) (lf 963853888912687128) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254343) (lf 9371864822732938641460) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662549) (lf 1108015261108060268) (lf 16443662549) (lf 16443662549))) (node (node (lf 30238650343447) (lf 1144021517937393688) (lf 9445669805729839185958) (lf 30238650343447)) (node (lf 1564861) (lf 1134992876326158364) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 1044920334828765192) (lf 1728715) (lf 1728715)) (node (lf 1007723) (lf 8707745983091911983112) (lf 1007723) (lf 1007723))) (node (node (lf 972878684850651272) (lf 98966985670696) (lf 8560226107782356140102) (lf 972878684850651272)) (node (lf 117111747289221) (lf 1134993975837818910) (lf 117111747289221) (lf 117111747289221)) (node (lf 843877) (lf 1153059503383511062) (lf 843877) (lf 843877)) (node (lf 3162383) (lf 8781623033578455236620) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074117765) (lf 3457357) (lf 9445624759837960749076) (lf 11074117765)) (node (lf 10920940896786378440740) (lf 1135023667417153620) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 12322848423588385046542) (lf 1008918473160097836) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 13429720636300764741676) (lf 1130538759554515012) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1171593) (lf 3473789) (lf 7674737337554715590692) (lf 1171593)) (node (lf 65424633258023) (lf 963853888912736280) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804653068487) (lf 9298113876334496874550) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975031351) (lf 8559928836122088685576) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118207768879239) (lf 918820090991370268) (lf 9445831935316424818726) (lf 118207768879239)) (node (lf 1548349) (lf 1008892084880785436) (lf 1548349) (lf 1548349)) (node (lf 8389369885) (lf 936833944040112140) (lf 8389369885) (lf 8389369885)) (node (lf 9335178535360133824700) (lf 9002983960264349253640) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 990895282651873420) (lf 112163272884268) (lf 9445705857616602398800) (lf 990895282651873420)) (node (lf 7047012421) (lf 9371756724247253647390) (lf 7047012421) (lf 7047012421)) (node (lf 1990891) (lf 1130531060825522212) (lf 1990891) (lf 1990891)) (node (lf 3473695) (lf 8707601871202370748430) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3408215) (lf 6789149499130388987926) (lf 4765048839)) (node (lf 61026049777679) (lf 1144037463741677664) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309199059) (lf 1135006070465789998) (lf 16309199059) (lf 16309199059)) (node (lf 16040960233) (lf 1130538759688732742) (lf 16040960233) (lf 16040960233))) (node (node (lf 1220629) (lf 734173610880778264) (lf 8781623046772594769956) (lf 1220629)) (node (lf 9076626847213796245654) (lf 7822338305145354944536) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385241) (lf 9372081008709192351820) (lf 5973385241) (lf 5973385241)) (node (lf 140204310323383) (lf 9445408580458776805384) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 31337759301653) (lf 1144003926019784732) (lf 9445669815625443835960) (lf 31337759301653)) (node (lf 516151) (lf 7822338307344378200092) (lf 516151) (lf 516151)) (node (lf 6510338079) (lf 1062934733740933134) (lf 6510338079) (lf 6510338079)) (node (lf 8658083965) (lf 6789140486433576091660) (lf 8658083965) (lf 8658083965))) (node (node (lf 237593) (lf 123151745138723) (lf 9445831962804215513176) (lf 237593)) (node (lf 7047094281) (lf 9298122870339612098590) (lf 7047094281) (lf 7047094281)) (node (lf 16443580645) (lf 1130517866820010022) (lf 16443580645) (lf 16443580645)) (node (lf 3424553) (lf 7969885230639977381902) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 6789140490831622602772) (lf 1138821)) (node (lf 125355399856260) (lf 954870335600754742) (lf 125355399856260) (lf 125355399856260)) (node (lf 100344827939109294114947084) (lf 1135007169977434152) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040927463) (lf 1130522266074546232) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624254603) (lf 3539297) (lf 9445669796933746163734) (lf 13624254603)) (node (lf 64324987412517) (lf 6715326495137909162008) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311307415701) (lf 1135030259721961518) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880243) (lf 1153059507812696152) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136316053) (lf 954870333587488792) (lf 9445561719338782097446) (lf 117110136316053)) (node (lf 499763) (lf 7526983236581629083676) (lf 499763) (lf 499763)) (node (lf 679963) (lf 747682759421771784) (lf 679963) (lf 679963)) (node (lf 17248886969) (lf 7231952413996934955016) (lf 17248886969) (lf 17248886969))) (node (node (lf 101715094462601) (lf 963877533244899358) (lf 8560226106682844512324) (lf 101715094462601)) (node (lf 614467) (lf 954849988058611742) (lf 614467) (lf 614467)) (node (lf 8657838161) (lf 1130494776001740822) (lf 8657838161) (lf 8657838161)) (node (lf 3449251) (lf 8560172032700990390284) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 7305793440084505690132) (lf 1409359877)) (node (lf 1035927981061849222) (lf 1135019269370642508) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854107422429315212) (lf 139646432821292) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960235) (lf 1130517868833275972) (lf 16040960235) (lf 16040960235))) (node (node (lf 112710479093893) (lf 3162487) (lf 7969822192339821985828) (lf 112710479093893)) (node (lf 6936804533563976614036) (lf 810731499300421656) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151174) (lf 9298122882434240004148) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549861) (lf 1153059509289091182) (lf 16980549861) (lf 16980549861))) (node (node (lf 47832447049751) (lf 89620666974236) (lf 9002983976757023670310) (lf 47832447049751)) (node (lf 2056381) (lf 819740897712635932) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 1071941932593037320) (lf 1663131) (lf 1663131)) (node (lf 2056427) (lf 7969885227341442498568) (lf 2056427) (lf 2056427))) (node (node (lf 221203) (lf 116559171977256) (lf 8707836089169320017990) (lf 221203)) (node (lf 1026937276495052932) (lf 918821190502826014) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 843843) (lf 1130494776941264932) (lf 843843) (lf 843843)) (node (lf 3162391) (lf 9445804899425009385484) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221798021) (lf 3408207) (lf 9445705824631253565460) (lf 13221798021)) (node (lf 3020251147) (lf 1008923970718318659) (lf 3020251147) (lf 3020251147)) (node (lf 1712209) (lf 1008922871206674476) (lf 1712209) (lf 1712209)) (node (lf 15906676941) (lf 1130517868967493702) (lf 15906676941) (lf 15906676941))) (node (node (lf 14026907785) (lf 3383707) (lf 8781541981979301953572) (lf 14026907785)) (node (lf 93696104730989123407855654) (lf 6715425574329711493144) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571222) (lf 9371909859828724056118) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783987) (lf 6051198663690790535176) (lf 17114783987) (lf 17114783987))) (node (node (lf 100615985488007) (lf 954870333855924252) (lf 8707746009480191049784) (lf 100615985488007)) (node (lf 1024061) (lf 7527082315773431414812) (lf 1024061) (lf 1024061)) (node (lf 15101304989) (lf 1062934733606715404) (lf 15101304989) (lf 15101304989)) (node (lf 115457138711704186634747966) (lf 9003056017858387312648) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 34636696838159) (lf 117653516083244) (lf 9445777915210640457808) (lf 34636696838159)) (node (lf 5436399625) (lf 9297978755151535980574) (lf 5436399625) (lf 5436399625)) (node (lf 1990819) (lf 1071946878649925659) (lf 1990819) (lf 1990819)) (node (lf 3277089) (lf 6789149494732342476814) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13355786375) (lf 3539287) (lf 7231952421693516349462) (lf 13355786375)) (node (lf 11142328850567594852366) (lf 5829873772398985314328) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16309182611) (lf 963870381587218478) (lf 16309182611) (lf 16309182611)) (node (lf 2105583) (lf 1130522267685158992) (lf 2105583) (lf 2105583))) (node (node (lf 29138736029701) (lf 89620398571544) (lf 8781695104366632828964) (lf 29138736029701)) (node (lf 3825655861) (lf 9371864807339775852568) (lf 3825655861) (lf 3825655861)) (node (lf 119311441764505) (lf 9371954912317672259668) (lf 119311441764505) (lf 119311441764505)) (node (lf 16577896681) (lf 7305649318299359805448) (lf 16577896681) (lf 16577896681))) (node (node (lf 5972893719) (lf 89620801224734) (lf 8707908139066776682552) (lf 5972893719)) (node (lf 4228309039) (lf 9371864809538799108124) (lf 4228309039) (lf 4228309039)) (node (lf 1040479) (lf 738671705165357076) (lf 1040479) (lf 1040479)) (node (lf 17249067261) (lf 7969732107153134878732) (lf 17249067261) (lf 17249067261))) (node (node (lf 1297089471254331416) (lf 138549404860462) (lf 9445804952201567518828) (lf 1297089471254331416)) (node (lf 12101532530699875680264) (lf 9372080983420424912926) (lf 12101532530699875680264) (lf 12101532530699875680264)) (node (lf 15906676933) (lf 1130531060959739942) (lf 15906676933) (lf 15906676933)) (node (lf 3440941) (lf 7969930266636251168782) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 8560027921910960783380) (lf 1138823)) (node (lf 30239724216359) (lf 1135007172595253302) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713566560397) (lf 963886874261880872) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577847527) (lf 1062950677531951160) (lf 16577847527) (lf 16577847527))) (node (node (lf 1155085) (lf 3178857) (lf 9076861016248450646038) (lf 1155085)) (node (lf 64325255864341) (lf 8264852997332330070040) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 7896026217641687826484) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329415221) (lf 1130534363923857512) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 117110136283269) (lf 1008895936929988632) (lf 9445615762534310641702) (lf 117110136283269)) (node (lf 516139) (lf 9297870667660967264284) (lf 516139) (lf 516139)) (node (lf 1810643) (lf 882790748243132424) (lf 1810643) (lf 1810643)) (node (lf 1153056760913526968) (lf 8560117987306438590472) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 119307280490633) (lf 1134996726899245086) (lf 8781623064364780814404) (lf 119307280490633)) (node (lf 1663171) (lf 1144001175226744862) (lf 1663171) (lf 1663171)) (node (lf 123709890961617) (lf 1130511268676403222) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178761) (lf 8707754992490189996044) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 8707745989688981749780) (lf 2483134469)) (node (lf 31338833174537) (lf 963886874261880867) (lf 31338833174537) (lf 31338833174537)) (node (lf 7449747527) (lf 1008905279020367916) (lf 7449747527) (lf 7449747527)) (node (lf 16040943787) (lf 1044942876092203076) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154370575) (lf 3342711) (lf 9002839860469435924516) (lf 3154370575)) (node (lf 9002857884217955877012) (lf 963853888912719896) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215052822) (lf 9372080995515052818484) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443547829) (lf 1153059509825962102) (lf 16443547829) (lf 16443547829))) (node (node (lf 84023517546408279848181766) (lf 89620667023388) (lf 9076843010646034153510) (lf 84023517546408279848181766)) (node (lf 2056383) (lf 1008892084880769052) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 1107970729612066824) (lf 6510321741) (lf 6510321741)) (node (lf 114852675792889672658288700) (lf 9445624753240890982408) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269899) (lf 138551552344104) (lf 9445777909713082318918) (lf 1269899)) (node (lf 127008023044231) (lf 1134993975837835294) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925349) (lf 882795697320525860) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 8707538820807587446798) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1543577607) (lf 3539279) (lf 9076861015148939018260) (lf 1543577607)) (node (lf 59926403915789) (lf 1144031961552699427) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510223437) (lf 1135030259721961516) (lf 6510223437) (lf 6510223437)) (node (lf 1957999) (lf 1044943975603830854) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 3506559) (lf 8560226089090658467876) (lf 1204243)) (node (lf 101717107859607) (lf 8264952076524132401176) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 7896161338824648720460) (lf 1777753) (lf 1777753)) (node (lf 17114783959) (lf 7305577260705321746440) (lf 17114783959) (lf 17114783959))) (node (node (lf 7895918115861830975622) (lf 963877533110681628) (lf 7674737348549831868472) (lf 7895918115861830975622)) (node (lf 4094009373) (lf 9297969746852769595420) (lf 4094009373) (lf 4094009373)) (node (lf 16980353229) (lf 882790748645785614) (lf 16980353229) (lf 16980353229)) (node (lf 140204310257855) (lf 9076861008551869251592) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 999886538786652302) (lf 138549404860460) (lf 9445804936808404729936) (lf 999886538786652302)) (node (lf 5973352517) (lf 8265060166213724373022) (lf 5973352517) (lf 5973352517)) (node (lf 7315726437) (lf 1153011673151266852) (lf 7315726437) (lf 7315726437)) (node (lf 3227941) (lf 8781397854696597929998) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208417415) (lf 3391835) (lf 8781478923887937257494) (lf 11208417415)) (node (lf 3691421747) (lf 6641530511643681980440) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 954875276826345518) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105581) (lf 1071971070926241872) (lf 2105581) (lf 2105581))) (node (node (lf 83418980840614172431630340) (lf 83567380381720) (lf 9076861023945032040484) (lf 83418980840614172431630340)) (node (lf 3825655833) (lf 9371900836136794882072) (lf 3825655833) (lf 3825655833)) (node (lf 123709622493337) (lf 9372081014206750490710) (lf 123709622493337) (lf 123709622493337)) (node (lf 17249001689) (lf 8707601867903835865096) (lf 17249001689) (lf 17249001689))) (node (node (lf 1677893641) (lf 810737553727979550) (lf 9445795916415010439224) (lf 1677893641)) (node (lf 8523341871) (lf 9371900838335818137628) (lf 8523341871) (lf 8523341871)) (node (lf 17114603743) (lf 1130504671472320532) (lf 17114603743) (lf 17114603743)) (node (lf 17249067233) (lf 6789149493632830849036) (lf 17249067233) (lf 17249067233))) (node (node (lf 417827) (lf 819754099167117364) (lf 9445840985396633059444) (lf 417827)) (node (lf 1053954476615417994) (lf 138546786959400) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15369543845) (lf 1130538757541249062) (lf 15369543845) (lf 15369543845)) (node (lf 3359023) (lf 8560262105793049591822) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 8707610881700160389140) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 954875284275494988) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724033677) (lf 1144037459110920232) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577781927) (lf 1153059505665212472) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887797112474035109892) (lf 3391851) (lf 7969741127546529169444) (lf 9887797112474035109892)) (node (lf 93091568025198314593337364) (lf 810731499300388888) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9002984002601856041108) (lf 7822338320538517733428) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13724936101522781798484) (lf 1153059508886437992) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 7822230218758660702340) (lf 1134990677303123992) (lf 8560226090190170095654) (lf 7822230218758660702340)) (node (lf 1007667) (lf 819740897712603164) (lf 1007667) (lf 1007667)) (node (lf 1827027) (lf 1130517864806744072) (lf 1827027) (lf 1827027)) (node (lf 1153055660596461752) (lf 7305793433487435923464) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 972861642219094152) (lf 1144021518340046878) (lf 9076861041537218084932) (lf 972861642219094152)) (node (lf 55531042086981) (lf 918821190502809630) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214564942040) (lf 1130522263792844822) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195149) (lf 8707800028486463782924) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000343173) (lf 3457353) (lf 8560181044298291658772) (lf 10000343173)) (node (lf 57728185999397) (lf 1008922875703066708) (lf 57728185999397) (lf 57728185999397)) (node (lf 5033746447) (lf 954863182198259756) (lf 5033746447) (lf 5033746447)) (node (lf 59930564993069) (lf 1071964473856475204) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 86871016292486) (lf 3375485) (lf 7674728330355460833316) (lf 86871016292486)) (node (lf 31339772796951) (lf 810731499300438040) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804250415303) (lf 9298077847537477845046) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664330421) (lf 8559919828922833928200) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 87421443301511) (lf 819744752848519196) (lf 9076861025044543668262) (lf 87421443301511)) (node (lf 1400987) (lf 819740897712652316) (lf 1400987) (lf 1400987)) (node (lf 8389369941) (lf 738675560435449868) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513900345131228) (lf 9445669789237164769288) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121506572181645) (lf 98960543219756) (lf 9445831952908610863174) (lf 121506572181645)) (node (lf 1035945575395639430) (lf 7822230222052832739358) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925351) (lf 936838892849070116) (lf 1925351) (lf 1925351)) (node (lf 3490077) (lf 7305649321597894688782) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617368583) (lf 3473749) (lf 7231862349700968775702) (lf 2617368583)) (node (lf 11068532865973856059404) (lf 1135030259721961539) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1843409) (lf 918833285130780718) (lf 1843409) (lf 1843409)) (node (lf 8523735087) (lf 1071965573368102982) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161191059) (lf 3309953) (lf 9076734923155465437220) (lf 14161191059)) (node (lf 135801968320663) (lf 7896026202248525037592) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288983) (lf 8265105227498765598796) (lf 6510288983) (lf 6510288983)) (node (lf 16577650871) (lf 9002677715489687502856) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026205551422750854) (lf 1008913529384468508) (lf 9076689898154307928120) (lf 7896026205551422750854)) (node (lf 16980091061) (lf 7896026204447548293148) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 936833944174329870) (lf 1826911) (lf 1826911)) (node (lf 9445881521099197104318) (lf 7674485122781442850828) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 2080612377) (lf 112161125400622) (lf 8781713147352444665944) (lf 2080612377)) (node (lf 5973254153) (lf 8265096195010743402526) (lf 5973254153) (lf 5973254153)) (node (lf 7852630117) (lf 882796790993436699) (lf 7852630117) (lf 7852630117)) (node (lf 3211559) (lf 8560117990604973473806) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2751668233) (lf 3539291) (lf 8560172038198548529174) (lf 2751668233)) (node (lf 12282388627) (lf 7895909108658213191704) (lf 12282388627) (lf 12282388627)) (node (lf 102762089264516544363790356) (lf 1144026463994478638) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2105553) (lf 1153035864219058256) (lf 2105553) (lf 2105553))) (node (node (lf 99516339626131) (lf 878300893584719896) (lf 7305739406784581795878) (lf 99516339626131)) (node (lf 31339638497305) (lf 9298167903037351002136) (lf 31339638497305) (lf 31339638497305)) (node (lf 778333) (lf 698136016694919176) (lf 778333) (lf 778333)) (node (lf 16577667257) (lf 6789149491433807593480) (lf 16577667257) (lf 16577667257))) (node (node (lf 48932092846101) (lf 918821190502998046) (lf 7674737355146901635140) (lf 48932092846101)) (node (lf 17114325151) (lf 9298167905236374257692) (lf 17114325151) (lf 17114325151)) (node (lf 17114587295) (lf 1130517865612050452) (lf 17114587295) (lf 17114587295)) (node (lf 17249050849) (lf 8707610877302113878028) (lf 17249050849) (lf 17249050849))) (node (node (lf 1466531) (lf 1008905283517022260) (lf 1466531) (lf 1466531)) (node (lf 44535388921869) (lf 918833285130780712) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986815079) (lf 882806690289319992) (lf 7986815079) (lf 7986815079)) (node (lf 3506479) (lf 8781713106670514438158) (lf 3506479) (lf 3506479)))))))
set_option maxRecDepth 524288 in
private def p35910 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19ac94d46cba15a431c86b86fb0e0e4cd4778933120264cec85f870721ba0a5c86386fb21be1824938909d05861bec86f870721ba1a1499c88a9117622bc3659314a677010c2f4929d09f2021a99cc5e308f61a8a99ad0dd21be42b486b805b079242fc997901302fa0a5c99b933521394cde11b82c3251e4ab299ad27121ad1e9e45d87a6a667007c05f5331832e4c7a997c5e925fd4cb63bc85770b414bfe24792fe903f233c40f8324a657184c1dc532981b205a423b803d01ed4c36986929d217d4c9e16092fca64b07ec9205323a55a1a1436693090fc94c8636f82e689470624043449f893e145c251531f807e021a98ec16320254c6e1c983aea63305e480947af8aaa070a2d5c8bb0f5d169e2d585a7262f0b04110442387260124211530d891e124498690be8d971c3437d870721c2437c86e874b0d0a1b2a98ac66b21b54ab60f992ac89930b0c16084c921bd191e3158646a627184c93b53118b8617140144423884a0eb220bc423082e14c2249c3950c22124a987c09104a54c362f190dca6171b3c2e95309905622da983c8bd112216ca982c8bb115d22ae0fd822a8d4322ac3505303870e4382980c1f300b24ab630592ac845b0b6411652ff87264bfa264c4c920c54bfe02683aea5fb07cc3068220a5f7185492952f986fe4bde2bf81d8a5c74b8c3f252f585820a5c94792dea5e7003400e85f3091a0eba978c521084d4bbe30b86eb0b8e199294dc44321b5134e1ca929a89a3134428f84d2a5db01ec92b52eb88ca133a974c6870be6174a973c5f3091a4a72909c39324254b9616592dea5c720ac44e86248f3b22043ce43bf832201ac04342e98c3a01bc1df42e785ce0cc4174413380ba073409952e180ba0224005529183e24a4296fc1f325b14b76008800d02a94b6e0068156a5b3180c0318220a5af0e541dc52d583e603640b382c1044204d4969c7e125a322943d942b980ea0ef215ac2b906520ad2920c07b24814b3e0a1857d099d4b36084855509394b2e25f83b8a59316cc3648891117a22c2963c34f06920d2c61c52c5a58a1dac3b48c20a58b30743b38c1e82bb146c28a837d0eb905660ae801902b14b0e36c9274a58307e4023820aa57f007c053921ca57b1dfc2d052bb918e1fc645387f08feb20e43fa52b9849a09ba109c5f70425076e19683270af2076a95bca8d05de2a3a917c0db02ad48261378723241108160f8803704ae08122d2c1b3245e14c22d1c5a50a2a168a414c8d9064a20e441452b585a24ace46988139172204a958c3930be60ec42aa849723f1071e0d881c688cf119c34852af917a22aa956c2c304414aae00d85d2a5530e4c1d6800f07ed22b645288aca54f07ec30d85d2a54b186c036822aa5470f9c1e68d1a9b17386c1498d8aa54311f494fc8c510bb22e442e529d87264a6e02183aea533174c396868d0a614a5e1b48388a52b0d3c39ac7210e69401e0bb816b0302401a344c72d0d114a4e3d087d68d131a2429852918526177401d8206a51f0c0c946c7dd1176206a35fc6bf0e854a2e06d811aa5130fc429b840aa42b15fc1bf875e8dd30dec90a46bb8e5615ec374875c8d571aec35585d2a50f0d6432187388827222c446883483b306cc0ec440d881a140420952858a6a138c2c852838a3a14540ed47458aae1d12091c7290e861d1434385ed0ba5047608e801102454a0602683aa8f0f002c3c2c7870f0949fe31a83f6878301e41e0527d8e561b3c3ae851f0d2149ee466888287830e54264861d078149e62f483a8a4ef0e5492f527586fa1d6a249c4bf077d121e24384930a6149ce30a822ca4e307ec30a822aa4df0a041a2526d8aa210b2935c04d023d49a63ea881c8ec31cac3b05263872a498a6b5c39303f2013c01444218bde10841d847ab917a1eaa6b4cd6b1ad214c2933c7d5113149962fb804f07591f5645e87d4a4c713041dd52618c26496292fc4c1077d49760148095836e025292dc395077549661ca83bca4af0e5492b5207888e1e443e34853a40e214a117c72b045e186c30f8760a4af18841de52558c3e08b2929c1fb045d213642688cf1105494608981010051043607e810d005107162aa81c4a49f154424d524d872a0f02925c3950c420f02924c559038d1e8645987a0a48f1fac922c8cf10991eb645287ac914722cc451480d8a9610a23cac7951019490e3948744a48318841164865919e21923c8c79110a51fb646187eca47f219446788bea47b48ec25c486d911a21b23c7c78f10d148ee436888d102d48e60d8855b24711d6e395875aa4730d840e35237900e22e44625235919a22fa919c1fd03fe0d1290bc721242d48661b392188f73230c3dc5231a4420e22917c0e303b148b6417880591862012915c397073214c2914c4630901489e23184b2a44b0e5430c922380f20ef2910c8c1105d487e1ae810723f148760e381c306ba047a90dc26f06360b4290cc27705a1485e2a38736a42b06cc0a081d8a42717cc1d7521191761f72907c8d9241b0e2441bc795106d482e13788018f2a2002904d2030ea5481e45388d4a40b09bc901c8d50ffb229c3fe47f7919e1fda900c0db005147fe0d981daa3fb119424e48c1918623023e1c8cf0f851f2644687c8919b233c46651fb919a233c41647938f261efa0e2c1b1021207128fcc1b103890cfe31c833f0a61) (ReplayFast.packedGroup 6 0x1f94415889d0b5101961dc8001031e01ac09b4005817600a2000c3b90002418c0028065218e188403688aa800b0ee400081fb054e01b41154001a0c64274000800521aa05bc831909d026600023c2c513064a209c43e416980c607cc0b492d325b104ce00290d507721e140ca90131f82036403182a71b7e0ee403781330f6622943f087dd00c60a9c1dc806f000e180c0f9822304ce436a3eec2cb21be1ec630e92588f0b018c00290d5054e0ee40378137800e021c02183dd217d00161dc8063054e01bc00283b926064c72002c3b9000a3f0209ac395094a0eea002c3b900c60a9c1d790df059607cc1dc819b054e01bc9818087019a404c01580431eda036485f81cd071604c497087850f6100061dc9063213a018c153806f072a001c30190ad04720b0496f87df0fca1f743f088bd105622ec452879f10e6206c3d990dd21aa05d41ee8303217e0a1c0218dbf25aa04dc09a901301ae000400281e503c213ac23983ab09a604841fc85bd013e00a40538f6c9b7f0e546df83b8a1bb418c84e90dd2159436e35090daa1bb0b0400382390c06437497192de9b7f129425482e921bd1a8630c9258875f0e5425f82e8854f001c86392bf0d42058486383b9000e36fc1d783c7217e0e4c0219309010e0334831801902c6404c247926b0756046c1539248884717bc21143af8d42431c00390ad078e42fc98c83b900860e4c8568161091e0ebc1d585bd0bde4c3487052238086021a3dfc7bf064a209e4468826a1c305b483150dd8772001c2ec85db21ba4b9c85f50d990561f92350c007218e1a8495f50d78472435a3dac51709951a8691190c70772065c00383c7217e0e4c2479281253a16f42f7930d20c6436497390dd25961804987909d262642b438886ff21c2437c39984ad05961a143da86cd01ae22c493588bd050e1a82989c0070c020f1c85f8393091e4a041dc929d0b7a17bc987909d032e4c3483192cb04724b8c86b530d807e01ac986530f877249560cb803f24a94c3606d928b005202b42ac83f508594b2e1dc80070baa176c986525f8376027a911d0c724460f4400352238772435400390c7078e42fc97390dd24be4b2c84e90130c024c2483180d924461ed634284ad05961ed27e0c0c71f814c2602183bea597001c86392bf0772497c03690c7000e066c1e38087008642fa92fd0c724be4b2a97ac06d044f07ec11352cb800e4afe1e890d4a4bf42b48098007218e18041dc83c7217e4b9c86e925f0322418c06c92bf21be4b2c84e92e584724bd2965d24107714afe34282c5095a1ed609a86cd26121ed292fd013215a0ee400390c7078e42fc97390dd052e0ad402183931b7e03347b681bb14ee1ebc0e18559075549560368086a48301b4778c61f11550ee60038ef1077208ec84e81fb248201ec115c6210455490600390c707aa3bc2434c1fb10d122d62ac92be90d30b6430f8228801307ec00443b99de2001c1f083d507d242fc86390d507260ee4029805900ae4274831862124bd0ee6778800707c242fc1c983e921aa0f548638869091e01341d785d50b6a17cc86e83b9094a12fc26090df20c617fc920889b8d0a1b3445a88a511361892434cef1000e0f8485f83e921aa0f54863925509820e4c43452559de2404c017800707d243541ea90c720c603640b29255094a12fc86f9241026a1ecc45287e125be4bb484e5255800e3bc41f490d507aa431c1f090bf2596437c987807b213a4954972530f800e3bc41ea90c707c242fc1c983baa5970e4c30e92caa4ab1f7445d8797010116a645b86cd0b52189242dc8c310b5490615d82cb264a4272911c6ff21bd08860f98220a1af07cc3019316912318cc98742df80ee07ec16f9254898b07ec262486980f20eea365c51310d222e443c44c585ae4902116c08f0a6105ce03a924c8013187c11640078d96435c30983952446131486b870921ba1bf486f86851122182c38990d50d96018c25482cb0d9a22dc41587b502d2404c0038ef100de4c0a003c4c521ae1bf486f88910596182c031870921ba1a1438990d509521b3445b882b0f6a05cc09a80090cd619cc86d90d90bbe001a0b4c0d902d204d2981c195263d4a6e3f285b310562252939c0792625488e91190629123435c3658613072a224484e4dc180c64b52457c5510939131e30983bd872a0ef2262c6cb21ae184c1ca84c5077b01bc1de44c5915e427485686cb072a435c7788059046e49cc006807920c60b0426290df0c16131c86a84a907be4a6c96a90bf21ba404c2f48497075d131e3869302898b49cc00d800d1de2435c3658613072a37046df86fb21aa0f7c85f85e9075e0eb42a89315098a131c368853107e6174a98ac6cb072a4cac86b529b846e01643059322a4e71b2c93090d6915f435c36588a98c260e54448c07b0779001e302862b0d9a22c445b88bd105622443da85b3000e04d2365c6cb115e3bc486380691f8222a486b48af8d96014c006801d218e435c1e983c921aa42fc38986fb0e0e17a499783af215a437c86e9013056a13e4276817d052e22bc56a909d095a01dc83148af82fa0a5c99b48a1917a2282365d0c721ae1b2c389870f0dfa435487090df07a60f142538ef1217e010c043818f0612418c26885a30b1a332c52682cb24e64272365d0c721ae1b2c86a83d31de2031c7e090c71153)) (q (ReplayFast.packedGroup 6 0x17dc10750df81a6031c80091d321c2437a8fac041041543868709214912b19f48e9403d807a0e2c06c8895265143868fa90e123c147d690b9057243247ac38691f50e260e1c8ba5219879a0f648dc919f00de010c9739309010e47c484b816103364b948ba5217a43246e4037803f242e47840cb8086a433031c80080d30872474a90bd0e1242b034c8e950e187c647ac06390010872131c8dc50dfa27e1f8421d91eca1af1ecc867c7d5113218923d6c7ad0fb142fe083835d0ab247e2218c6030476087a215c42b0a3210c2002c0db000a48ba856c37b05c904c606c8167026142761a2808d8c660232832c7f11041125e24b83b0a0bf18dc046c08d03f93f2e01e80890806497a7dfc54d0b513ef619581c69f67018c86b4fb186fe36fe2bf91fe9173040c0724061891e4c6a005c0611b7e002c000905f0e260184000800b1b7e22e47d9905f20c63ef49978fb125ce3f2c7df8fbb056a059c14b83b515a9417e856909d00de488a030c06120be41860369270a0bf0184036924b0016000491190129ed70c9c175489d808617a41d64061a19e432c00088b9001636fc7b590bf00c2404c22a8439019a2274021871109ea4a741d585ef0a9610b4808c5210b41227680984fd091e1ebc44e901102c62a027b5d05f1ed608e48324f6b80c20b04030816d039a2a847b58a86a0bf426c1e690a09b7f432c6df400b819a002a7b5c37b03a91e8e13d80e48f0f1c2424e400b82c222e4000800b0f0e065c3d147cf8ab2070a3d1c7a3213a418c7de47a3a196417c21c90bd1ed6404401c84030112073404f87a30f9e11540f7505fa0c20f0c82f478780161e1c00045278936149c21450d58a4216723c3c8a500de1e1c86a90c107b2438a867c00120c619ac86748b383ae147c45950dd875a0eac2f9849ca1b715e40eb50119ed606ec80850cf887610e486750d1892e484a865c06f24b5418e03787868017020c00548b383aa075c19883330a42039492e41dd8afe0772005c00b2676002c3c38dbe801722e400088b300de01b400590ac9167058445c800111663f1483190ad1f66065c0cd92e724963ec47dd8fcb25ca3ee2459c8b90002496c00588a720ca0f3445950658872432a7b6c3f50129018683283cd20c1002e448819b217e065c0b08f6d071a0f3403090651ee2428480b82c101b20734044803503e604c4968800a9edb05848308891219642fc84d819725ce404497290d091733db4000806b0f0e22e27decfbf07863ef27b6cf6d00860004035925b2027404c86583d9217943561f183d72185432621c90aaa18f186492650bfa1620f3485550ad9f8a0f347df509d9f8a0f647de50639f860f8c7e246878e3e1a1c38e5013879a0f0c8614fc98bde0eb27e0c2530ba53db6035925b077e36fe0008891117319ac45c48cf814600a2461c57923fd22f62a7835d038d22ee2a781c2917322e421c84371f9122e67df88b38876433a448c89121920f3487148a78c3622aa452c8a521920f0c86048a587ae0f2c85e489f8bae189244ed017079a404244ac7ad0015224e54b81e1150122461f183cb21951e1e309924c816b02d43c3488d83624872445c059266d08be0fd822e867f1cbc19f4065872601922d3c0630b4d22061c992e890ff019c993487d8e424a1a35fc7290d7d21ee22992888e771c8439d420783e2081a0dec1ab03790e8e1c583a290730bbc90c41d1835a0742111c1f3044508760f9821c843f07cc10f474f8e461d3a3aac7230ea91d4639187508e9b1c8c3a647378e421cda39cc7210e711d4e3918752903320e440c47c190721f02412c88d10492186446888a90ab22344304849911a2152415c88d10911e36415878c8f4b20ac3d2478b91021e2a438c88110e11f4644087d0908f229c423483f914e20fa3f4c8a70fd120f645c883c900f22e440347e791721f9a316c8c30c59208e46188228f13230c3c448439186210a439c8cf10e5203e467880e8f9f22943e747cd91661f323cfc8bd0f3d1e0e45d87828c5b227c31645b3912a16ca43cc8930b65144e43f851290ef21e4289487590f6144a439c8750a25209643e8512904721dc289432590460c92410c82506491e26410832480171e2400547838f06002a3c5c78b00151e363c6800a8f5f06c43d748278c324b5a3f2c06725f90ba61ca82e885730e5415c421383f2084a3f0c1fb2549119e3968466840b178410247dd872e49fa3a2c7290e891ece11f92908ebf0e4c940475d80f2498a210c39308411d661c992788d2301e493b40e5836a0392129c72d0d2107f60fe82528e8f1cac3ac47438e561d723a0c72b0ebd08a60fd822887ef0e5c1fb41c1836207020e1c1b1038507260d881c8842307e4108420d83f20832107c1f9041d0eae1c983aa87630e4c1d846398e5e18e239fc7290e851aee39487408b531ca439f428583fe0a12238c39908e1082e0fc820a83af06cc0eb41dd836607720eac1b303a91326394874687770d6c90b43ad87260eb21d4c39307510ee60fe8890854f01cc938422b86fa1aea09bc72b242904ce1c9926480cb107c1d640018772000486382a700c23f02003c139005100061dc800100d6495c1ca83b9000201ac1dd84c121aa001c03290ac800f0ee484e800700be3f02003d09d072a0ee4000806b077613240038239094a0f0486f8603255a) (ReplayFast.packedGroup 6 0x4fbe4698750a7db041c9f453eb815a48e23b9c54d0aee1dcc2d053e986c247e29f3c0b727cb197c13753e3815a070a9f0c76726e1481632f92050ea94f7e3fb8268a7bb187c11453db80e6089a9ecc24d016e09ba9ebc3c124960b8a9cad39511894f561bc85730ea54f4e144881ea7a3201c14e53cf820e07029e6c5f1041d4b6613792d908914f2e1ab92e90d3a1f0446593b2a79309342d5468d8d1a11c289fc68f227d4f1e40f87eb04b54f1605b8268a78701dc11342f186a209dc178820305364ea413053c18be208329dfc6d90e854d561b881ad064a208440987fd26a94ef63e487fea777085c13453b988b2152c99653b78fee09ba9dac5f50be213223a2c6510e89143e14f88031016207c42a850f09014ece32185430e754ec61b09242a75f15dc3bb859ea75b150c43e53ab86c207129cec34b273a20bc1c48317062a097c14f93a9900e1fba9cec7ed100a4e7291bc69d246d4e9e1c48315053d4e961a5825ea747039c23f53a187e2103a9cfc4fb0b454e7612f831b053d4e6e3be9318a733153c9cbc7770aee117c2d0539590ba12023c5c78b10f14e4e1b68750a7230bec94b538f89ea4da29c6c45b25514e2e46b938990c24e1e2298590a70b0d5434e8736a7074b4c2595381818e02529bfc4fb26d14df613c82b2a6f71484216537981ce0a829bbc5ef26354dd63ca8862a6e70d3c9188736a6e30e249108738a6df48ec168536da5a210229b5c2d125661d429b4c78126954d9e1f88408a6cb043c24e523786aa48dc39b53638be60eb29b0c61b04514d7e9228448a6bb11a4072535b90c61e541505359837a1f0443153578efe4d2a9aac2cd039a09a29a0c57126814d4e3798742a6a318ec39c534f820e0aca9a6c217059d4d2e22f85a2a6930fc422450d5a1aa10b29a3c0e705694d163fe8814a68723244308590a68302dc0e8533f8af21ba299ed2bb04b54cee13b82172673208499bc7fd04d520a639186c704ee20a299ac61d25ad4cce2b783f1264d4cae32f8752a40f15c409783b5240e074291bd237053d4c9e3a9885308914c8e08a91f8a63f197c98686c725a61d5298ec82b11ad4c66359873e88c311844115317904a235a98ac85d08f9103604e840ca62715d4278859ea61f1ac439f482990521d52986c56f076a1b1c26d8463095d4b563638750881b0e7497492d508194bf61da8feaa5d30d4429e809d25c303cc0de52df89ea15242cf52d99002215a96ac8470f794b4e43688d6a5a320ac46452cb8bea08327fbcff7039a4242954c3f70a614a3e0268fc8a4f3012c105526b8d860b92934c5eb041948be106820b0b6a003445552018a9e071a8f8c07924b547b60c4922ea3d717ac8f0c041041d474e8ba829524d146e60389200a33f183410f513f81ba0a1287bc0712666057a86fc7890ff209ba84bc0750d41415e3c8887490ff21fc160928e9eaf01cc45345ab903e1fac12f4131808e083a05ac7970b5648443cc81f324ca0b0406c85af043a02d40984415a0ae474c20a90df1eae19ac1f391eaa0af19c420a441b8bee106a800c04b24f13eb600682109d530d14345c68b05091f763ce80808f5b219c257463780920eaa2eac5f7009e0ec225ec08f0fb912ee0fe834489170d14218c63703f9106e027931a882b1eb48f584bd212e105487b85dd0915105686f8f57097a425c02b85d51f5a1eb48f583e723a60f548dc83e923c20f848cf802d24d63aa475385f70266013c20a841b263612ec247905702ca020492d8797242210c225ec7ad23d6437c7ab83d523720fa43ae91e0891717547d690df1eae00b49358057091605ac040448ba1be3d5c3d691eb07c2467c1f491e107aa46e41f391d30baa3eb4016926b1d523a9c3cc87970faa48441038431097a122c25d841524b216d42df92a88917106c24583a90ebe17cc82b829923e110c63d691eb23da437c7ab807b00ea10c225ed0df1eae1eb48f583d524b646e2218d13f0862400225dc4bd097614c22eac7ad23d649ac86f8f5707ce0f541f483e123a646e48f0919f0092107c9528133075617542da85f321ee11cc247869123e200c482b90970532059406c80f781ee081a218c26708614afe2f492a4a1a3013486852a580920192948c4632513103c93fc84710e949e62f582a9042145d614a9290912b01e493047ada1be3d5c33e91d30f5a0f948f047ada4d649fc33e92891f5a437c7ab927921ee00b43d6932f20ae22548ba829302fa0204383879923e21f54948c5e5040d4a268e990df1eae0f6c8cf528187e618e293cc5eb23da083c006928124f244fa943c27905c94a062f5820f0096013c940889522e94a068f6860720ae467c93f8fad0f5a49ac86f8f5705da05f494087972422499484b867d23a610ac21b840323722a8c93981a6a503437c7ab802d010149fe33e927ea4d349a418147ada1be3d5c02c8055227e0a9c80040f78f5a03da93fd1d323da10ec0619000a4f30a9c800844324c246e2935d0df1eae49ac8f5823b07aa44fc97691b8a4d7437c7ab889522ea08dc89f927100f649e244ac89524d549e633e91b9079e474a44ad0df1eae0f9444a527780ee49c2935c71323c1499603182c10441498e240925f90ba21da92ec5f50421492628a84cea44716d492c521d827a039290cc06b031e021a90bc5eb041d4856414874ea1c3))) (q (q (ReplayFast.packedGroup 6 0xf1c6fe421d83c207944af41b7925a07ac4ca41659b8a08c46f6412d825a08fc11c8daa825b36cc11a8dda81ef34fc72b40b580824f32032c0cd03bd00ce05a8e750066003410e8e3b036e37cc0328d6700ea01a40388e5b1a56368c1ea83d31d223a1c95f85e9265e4bcc6a7931b1b0e3a8c19f802d08e603640b28dcb0466179414c80f680cb06dc6f9821d1c7600cc029800d016a39d40328da300d601e46958e5b07aa0f4c7488e87257e4cbc9798d4f005a0cfc389812c867f4cbc2f4832d06761e9a05cc7130565019610e8e3b0066003405a8e7501720cfc6958031005a372c6a785f700c90cfe05a80d31ce902e605a8e750172034c69540b9836e02d473a80b90cfa350a05cc1b71be600cc02980b51cea03446a7816b011202043cb80b904ce19c475041b7806602d473a807b00da396c69583d5036d087619f8d2b07c20874748433f806602d473a806f1cb60f1c0dbc67d1d2100ce19f8d4f043a3a4405a8e75036a06dc06980cb1a56359c019808900aa0f541f083e91cb638ec7438d6b1b9617741208d47009a361c0bb81bb01021e643cf87d5013e081c1fc82991d4617cca27433f816a034473a421d816a19f473a412d9b9608cc6c38e1702fa02043cc87970faa48448ba92ad1d461bc475340b59afa359c6ae8d69025a353c02480b500de351a05ace3f1c2e35a41c9812d1a9e012419f8e331be634ac7158d7d1ace01542978dcb00620f9c1f2821d1d223a1c6d185e900c205c46c380b5010138fe69583e707ca3a443898e869c6706d40db81fb00f600a26b4ce3b025a353c0668d689c5714bc6e58233048237cc4548e90867f396c19f8d7d825a030c6a7452f825a353c227852e8f4f1c4c15982108a5f011c29781b10a3a06dc05890e1084d0cfe21c8d66825b04b4695833f07ce3a4219fcd7d1c7617a41c9812d1a56113c297851d012e10b4292833b0a560f3c1f287a7075a1d6472d8e87067e00340098613092612347e04d7d825a35a61ed8d2a825b04b40638d66825b04b4695843b08723a8472d86190779357621c8e5a8f4f113c297851d085a0f3c1f383db07ca396c7488e3b1d0e17a41d68759001a13b4863421d879e0f9c1f28e5b1d2249cc743412d80fa02cc04b844f01a902e60f987a72422087c10e80b90b5e04b43c14d47a62249626a1cdf304763a4269dc00d017d345e68b8d269a6706dc0d98d3a83bf06dc0d981df1a6634ee03980be9a67147429286790cee077c2d08673018e34cc0d881b31a76351c7388e7f1aba38ac2c68e6d1a2e350c03a8d69009a35f40dd81e5160935a61c981b5036e00a49889377289a50726a1c3d51c9934ee29781b10a3a0f9c6a68e9d1bda163c71582331b8a17c4107804f009610a471b8d83080606ec5b54d338a3a14942d081b10a5634746938d3b1a1e33ec2c78d691c5608d468585f10556083c6a18d33009e5104681847b094206ec5b94e2b836206cc6f2cb2503c22e4a6b4cd271a3a0f8c6914d5f846a00026aece71047637921adc54706b61ce20efc67903bd355e1f083e91c65077e334867301aa355c7388d5f1cee077c6f281fb00da4bb4a298e4d078e38aa0efc26708863934037943d0002496411a81df2621355e06a86690ce6355c6b4806f1cbe358c1e68d5c9ad3010c98892591cbe35a26abce3f0876358c1ec8d569c7f3a541ec8e3ea83b06c40d9941d11c207b44ad541d83ce5072a2dc7f11065397e21d84391cbd35a629785250a3a14ac6af8d69086e3572729c6d70995388e711945b078e0f747294e239c4638dc1e88e32a8b7516c72b54498bde010ca24545b878a3a0aa2cc3cd07b2388aa1ec0412879515e184814928ab1b7c172541181e250420efc1b1036602145c38b1b03be2a72a29c1b5036e0e4c0218028a8a31dbc39f4d3f878638da019c1b5036e34fc6b58032a5271a941294d43836a06c402582a903320462019c02d0066350a050d293014134fe018802d1a7d345e68b83e107ce38aa68bcd1d07b2345aa27c48d07515136277924c8b8f171c32a544b8c5e4a9aa24c41d0759511e0f08990a62306d40db9310a88b16fc32a544385862ff2a20d441009e010c68554419a2e01046db543f897e0b92a1ec1b5036e083c0fc85bb005150ee3aa82c704d51afe2a9835f0d7d0aae155820ca873192c32785d2a86f1dec1b0855b281e490c35286bca86b48e402293e8a86705340a88028a8630e4c1cb8426a74314dc9d046bd8c9a19242e946ad8d5a1af42e9542f86f615f40a981d8a85b48e42ad836123f201141d892b10c9a1322a15c37b02820752a14c57d0286075aa13c447284b1e4443554238afa050c0ec542186ee197c904431186f6053c0ea42618ca210ba12ec261062209729f9c4ef27e5507e8c78f3b0792469aa0ec8e703ca245aa0dc3db07b23d42a0cd1911e560f9c8ce54178aaa1df4358940ea82b0d7404b9200a8271684290842d085201349bb54118a7e1a7439d929f2815503e1b0873ea81b13c49b4540b88c6137424053b18ab64ec29f4c55b27d1502608382b4a80f0d2c9fd54058ab60d843bd873ea8073bdc876823b214550062ad83610ef6490a9f6c55b27d94ffe36b857b0e854ff608487aea79f0d749e7487d8a6e4d0c43e53fb849a097a9fcc09701a94fde3288426a7eb118c43953f38212126a9f8c54f243d) (ReplayFast.packedGroup 6 0x15bc99341238e52144c09b857f0c2e048a6b5c46b0da21aa46b5534f89e61342995c3c71e594ca613c82e0a647076403891fea62322fc15ec8cd12a1098e15e8262a1c343847864ec59d823b1411f8ec6a617387c74f823f1bb101ce30f807311554b962388530a42b203c3db426386de0b0c1319214a5ab443c786823d214d4afe13c86d905c54aae32b8740a4af01ac0ad524ba6c24f743ad52278db2144a90dc91b060226ca90bc4dd244d481e3fb880f23db09ac3a582cea39b1b7c0a982e4a33f20b44668e4ca24b4f74992822700ee1342870cefd046a3d42856c12b0d8e077a0a8c15103ad423e134831b05993f067e0830105ee30327e0cae105ea2aa2117c57f06fe08ba753cf5705c5396e72d8cd09d4715fc09b851303b247fc32b86c3024a02cc90d4ea1869e1cda74ec6b328093a561af86b3067619346b44e9186be3a1e3bd87449d070d341a58b369cff192c9404e778d7239d608782b49ce31dbc36c815d0e7d39b631d825e83ef04dc33081f6824748ac0914e5f816609a272dcc1d042e323a72bc6570d861d82726c56f265539160348071033d38fe0c981d89c770fc471bc3b5035138ce10082b49c5707fc6ab4e2385ea284270cc8c126a1385e28a937a858f0b1c1354007827e001a708c24d04b51b9e12686e69b7f0dfc0598dbe9c1b1adc15a4e098eea4b0a702c4db244d37f609c935c9be713bc23292cc84cb0c6c13282ce9bdb449c84782c122cd37a605981dc9bb72d1c6e5c2171649371603b88aa9b7715fc3744db7a7be20b26d9c0ff022200a26d5c463092d368e1b4836b176908be11780731b7d367657c812f152d364e19c832b0561361e07d80289b0707642d2815a9afb2b846658129179935ae13e82529ad30ac4159804b041d359e4e889d50ba5358e13e86a924f935762a1854716d5355e13d80289aab285417a89b29a9f1adc38b46e7a76e1eda371c6e70dc535361b583671799352e02392169a930da41b38c709a8f44946af91cc9a8701241d84d3f803e056a69bc09103f91d862bf837f0ec11b8e37185d2931315544c44d338cae04da697c7f1280d0a8e1ae82a28dbb043c24f46d38da61b742e94d2b90561fca693c2792159348e1ae91f89a3b0dc490348b5801e22d2295c5610a5503662f280d89a2f0d54a084d1388ca4fca687c453274109862ab82609a170d749a7462d8e4e18b2683c16725c90de62b9837892a30dcc4a8433b86be0cea02ec1ed00b9019e033919e855717d41554d038a7e4e1267fc06b23d933ee1ac93b285471554991416585460592096c5f30259295e02790e0946f156ca0749cb80f6492a109c04f042513de2bc84f70b3d26268fc81c7011649421bcc3790ea125462b592d48f531b4c36e94388f4f15dc1be87428f3302b49fe47978db20b923c1c775026d1d3e6a58d490a610b1e46687530e9e142c163881e8d170d740e2452b89b2489a289c57f06fe1d0a24bc3f10a7a144a20ec6b926c90cfe0a0837b05c10cee35986ba863f1b5c38c42d58ab2071a169c6d5261507de1bf857f026e1d0c331930a83bb0dfc0ee41f58bda512a0efc2d5062a0b4a0e7c31f063a21d20d4c56908c6509c258416581ba1a2a096c04d092d03de03580db0312056a06cc299040d019600e92aa80bb06c40d9803d83d607945374033883a04ca015c0472799002601986730066077c032833f04024f3402780090056510469383dd1a4500ae0158d5707be38da015ce83047637a2004c033067e17c4106828701ee0aac0ef93cd009e012c24f800d008e08040328525066a14ac0968d330012229c3b084cf0056017401e8d571ac501766c983df1b3900f601e8d571d0500f601e84a907be391201ec1a9036206cc01e81f503ee272c4a8898914ae0d5c0e78723278d00f601e8d571b0500f601e8d571a9900f602a8089007a355c71b402b8a4a14ac267802b2882348c6818cfb1a0e33fc69b838b265211dc06c808900ba12a43d48a370f0504b60da85250a5606cc03b82df05ae1314265815e81ef01940b2812d01ee1e62096cd13025a349a0b2c065279a19e40b2800d114e34cc3cb41df80ca0cb419d81df0f4e17c49e6804b041a0acc38381651a66342a0b2c1651a4e343c11c8d129a1719e43d393cd001a077c03288a70ce61e5e3cb8d171a1638241218e709a2f38641218e949a1710ec6b182431aa91e9e0ef80650f4e344c09686731a4d1e9e0ef87a70ce61e623d3c0650ce603da0efc7a7279a011c0ef47a78e260cfa297c0bf01a90cfe33c8065067e34cc06a8065084614ba3cbcd1d19fe10ec697433f8f2e0cfc693452f8a5e345a3cfc70b0e221cfa297c52f04820f846db452f8f2e38dc97683c91cae09046dd416582ca14ba3ccce11048236ca07bc24301ed1e5e3cb8ded046637123cbc23b048236aa297ce110476376a19fcd0f046a342a0b2c243046e37b2096c23f0486342a07bcd27047a3712032c0b5067e04b40fd806d28a619cc032862101ed019605a8065025a01b4339816503f6514c19f92530a5e03de33c80f7047e516400040f781ee39c2297c06d066a0cec3cb924a82cb07ec036945324ae388a096c33f016a0194096867302c90cfe032852f0ce6384403681fb28a637f419a833b067e0f74992924b1c1a1e5e260943e8a5f019405a812d0ce6384219fce111c0a)) (q (ReplayFast.packedGroup 6 0x89c2da8fac82470d8409148b5860e4afa1b8c1b1116907461b881d09bfb03f46fe4d5d8a72357227bc3771c9911be2a484f681b300ec06c4283850611baaa5c03100014cee1b7933a90530dcc414400580e200129ebc07927ad55261b6836906ce31d2aa3d51b29f2551679183d91e81550e15890d1055d55061ac8736aa7f07b4473553d89be138c675553b89e6493273bc30b1ced005e00b800d016128f626f84e3147954e626f84e31471487607d921c8acf15942b3856117d154de2f983b0aa6b01e492655338c42174a6a1c049075910962128d42aa633c3c1e38f10a29b45341e49158aa5f138c4d7552d905e0e22a95c5b5249954a619883270561549e08381a6aa47548c8e055258ab6132213dc46904f5548e79c83e12319548608d82b4aa3f137c5ee551baa36464c1e491acaa3b546c79183c71e5d546e1ea83e123014876236921caa334eb45a453dba7b63bc4943551782660ea43af85f3056954562f385eb05615436a8683aaaa27544c57a84e119d5544e27284d915f5544629d85370a6a2d9aa87c5370a6a287aa86c35d022201240e0550b8aae109a2e3c5b90b8d54261ae8e2b05660ac40fc8db2aa0f0eb400985d2917302ac014427b84f622e2a82c5bd0b96195290ec27b243951162da9444aa0714e429d853716d954063b0837f07820762a7fc1e503d62c12a7ec1e503d624a2a7dc5390a7614d45ba4d87808a361aa7cd1a523820f5479c54f788ae25f2a7ac1e503d62c3a01ec1ed007944a62f783a89a8717bc6a150a1869a0d2c1a78b389dd34284a799129046a090477454f3a142090c11c8ee8a2533bac11d9098a14342848948231047a3ba2894d10504663c5a850d0b1214208dc77a50e3a1c644a411a82411e0544a6779823b213d438e8718f41046644a24ebc34b069e275aa78c45710f953be1ae81b11aaf48cc6ab834485ab02b416a54ed91824eb2167c367059d53ae4c08973275a266a9a6c36f269953a629c85370a6a336aa73c561095d34fe00b8d3ea8f30064006812083a315b409781d08d4f1a9ca3c50658aa6419285cd0b50e9642e2a72c36d06d62fb2a71c24d04d5538652b93c129bf4b0421554dd8aa61aac39f54db859609aaa6cc2770f1136769609279038135f66ce8d7c9a271554689546581c20d126ced4651b39122e00f827f091551eea3d8c0d05de3002a6bc555093552161bf81b10e560d8491981229fbf04140e042dd86fe489c9ff815a81c30b740704ec59d8a090ca424fcf9f763f7c1208ec48d1f3f3c7dd82351fbd140e35786ba81c30384347828486a709dc1a981ab049a0dbc13790df0ff21fec28187b90fda204c0de825905260b42a2fc203183d4ace1b986c728be4acc9a654d5844a0b9a970c3530a824b8297ac22725ea01dc0ce54d3835606b458a54d184063bf2a67c5530931533646884631045532e059942aa33f467c1c440af8ab20414057520fa41e2542a64c34f05de340c910d221252d5236097948a851706aca46828b0379531e1b9945ea98b201414d54a781d6529aa61d2cb27821aeaa60c097247152fe1a4829e815f02bc0e154bd98ca0bbc63854bb869e1ce294cc61d253152e6078940a8f1309341a88788a96f0d5439d54b5a7d250d408f54b38fda1e24147825aa96300441d54051874e0142975c6d725d552be17982d08a1709bc96c87f90a161e22a56c27727a152ae13b829ca9531d9c5f5446f88de094a95ac37328be1b1c09592b4a8bf15aca2f51fd81ce47f2a53c0f116e5529627986df0e395186a308a5ca8ff51fc659530f8aa64c3aa51c12b29154bae27692eaa94319442d4549f824a1b0c41c549d86ce0db466953d1a7a20c92329c5570ca552063589480a93718ec34984c88ca7194ca4cc6af0b51525e30985d2a92b118c23f50658d6216a2145c2930516419412c548d86a25232a49c80706490a361468258a92313e424c51fd8d2647f2a47c775244d52363db87bd103e1fc418d828904b1522e1b986c7256a2542039d42b028201cc19f427185021a9c233426d84e20c5c13654898dbe052499092ed269d521e31d842aa90b08f47e254838cd604daa40c4f90e3151fe3b38cb4a8fb025c215547b85ea0bec64c54798d6a174a98cc35f263151de1a5825aa8eb177410354738566012c1584117874e045c9275471a8960104157546f820e04c49e7546d84723c329a3c693268d51ae1cd8410a8d3295c21554678ece3162a32c12b024e2f92a31c76714cd51863b38a62a8970abca25820ea8bf1b1c3aa414f829e052c01454518aae10c61af86b328a102460488430a8bb1d9c5f641238ab606c49d881230c5e04daa2cc6b30ede28da969d2d3095d514e2368530a39b0dec8e6544f944e28ac014544d836248ac2ac8a2aa7e71ae42aa93f28263512c09882aea77f0df49df544b855e17d4159544186f60b8aa1ec3f125b1509e1ac825f25774aec39d541d99c61d9c67254118d6628daa07c0e727d14fce08a91fca40b0ac42f88d688f1715bc90242c78a1a102210dc3770fee0b1a10cc21b04321e2a9e6ce3304b14ede1268258a3fb13b48fe4e3381ce38ca9d9c4490a1a12ca9d0c6571c113c163b38c9080e701cc1724effa77a09a2774ceff1dd208fc78253858cc61d6a73fc6611cfd4dee0d3819d09e6057a9b2c57f24554d461198f7ca64f) (q (ReplayFast.packedGroup 6 0xece72a8e85079a16b2111c0330a5a146c05a80d3019a10b40998135826a088c72a83c31cdd088e1eb83c51c9d04d67138e2f079638d2019c3410a5a146c19e852903f20e5409a80330446010403783b3016a034c06680c7085a02540998029153e12fe1df933101c90ede973860a8767178c1d940338066178c09a83b394ae38e2019c13507ce0fa401983b30476295c9768de08767295c71a83b31c860edc6f0932500f6272c15d86a1094a12fc7208e470bfa226a1dbc60300b2189444b921104420aec3ae8f5d1b2e0b2c72343b3872a0ecc397872d03f217d438591c70ba637047008de10bf63612019c1350bae00cc71786791c7900ce109841b0d7200ca111c13514ae346209ac3950e5e14b439683430a460cdc28d872b067a07e41c581350bb60f842f891c72532174c2fd86190c56014c03c807500de0edc68482eb1a02344469c8d310596099c0f98c6f18ea088c32c86c5253518ae09a83e103f217c48e383dd07b2478468881f30e5a1cbc1ca85d30c3234c4291851b0a5a0d0c94c8d391a3e34942fd85db07160cdc19e875d24b6342417584a505962a8411c8d150e1634d434286cd11624c1c31586791a592a863958c110e9619fc69e460ba662066c15945f1826a0f641ee83e107360cdc19e85f50be2347c54f8e7b008201bc04383bf2662066c6cd8d7f23b2382c6838de68be317d42f885b50bb60e2c19b833d0572488c029807900f601bc6848d111a4a34b469a8d010c0619c4698862b04ce182c69c86ff05c23d72305c1f30d0a0b2c2d990d9044504d62f181351a5201bc91185e3026a478469445e383f217ac7cc413587be0f6c1c58e731d0a04d438586ff1d323a6c2f186850eba368402b8aa1264a37bc0f982cb0c1619c474b8c0900ea496c252870b1d32178c1c586850cfe19e474f8e930e9618ac9644c099aca37bc0f9872b1d2e099c1118c750fbe19649834aa18dfe0cdc19e92ed05d504d63ae8e13066e0cf46d0817123b237bc170823705823d7474d860b026a08dc3948c0f1542222c27c82871812497434e8e989ebb1cb4395861d1eb94766992943f1395471e397872d072a54ca8ddcd1f07c63492752c3e11c5d00ce2eb85d91d4a00cc73d504f8cfe39ca7ccc72f0e5a0e54a4b40db81b606340ad4dc18e5e14b41a185230a36391c7138395253136169719300826b00340258d85026a37027aec4bf0dd53d261ea83e11c4d3c3674283d51a493b9e72583c91a79364616182cb1b213b861608da4953f2a7c71a83d91cdd388e70783d11c0d37b626790ca953f0f741f18e2e912700f444988a983c6079c58a481d903a0f341ec8e26903b393c1e38e2e9037206c1e383d11c69206e72a83dd1c4d1f66a248ea48deb1cbc39681f9072617dc2e946079cba512472745ad9d12512473745a79cb238e41e48d2889471da49c9430386be15349cd41a380d600fc251417d85820c0c40d817d2422169a0bec81d10364abc90885ac80c7095c13389ba809f1844031800d11561bd437d916d00c6181c02680430dde1bf4027800d0c221a0c33e817d056a05fc1d983c1249a068c36f8a9f1542554caad83e51eba0a5477e417f82fe1f648d983cf238d1f661e983e5235505fe7a48f3f07963cda0bec17d1e9205fc770417d830e05f48274683a5aa08dc1188efc8c0f018c00686110df61bd433e925902eb388c8d5918b07ae46ca031c6f50df61a0c031867d02ea3cac7a483d71e7d05d60ba83e507be46420bad19907b6471a031c6f50df61bbc8b686830fb2018c7a491e7236622a41e09131212a08dc0b882c114ae43ac01891d280c71bd437d916d0d061f6403183e5030e45b437e86ef0dea19f48d591d9078222a452b8ded224e552c000823723a5018e8b686ef0dea3d7479b88a907823c34773817500c60b043358f5b14ae181c77e829504620c0c94682208fb31f641e583d30cfa3cfa3eccf49079e55a2341c6fb0dea1a0c3ec867d1c47388c8cc83c3238d388e1d983cb2ac922b6056842a8fb31a0c37d86f50fb2462c8d983d70cfa55923ecc61107791a8e71189b08d0718a498d83ad0aa25564066845d0d0619ccab646838dea1bbc8df86290c220eb422e931b072645b48f5956f0d0608c4920911c8d070a542f28f99006e154423991750fb222b43518683237639dc043801b00ca50e41f9842ca377269c5f8943904ae46ea4d4c9a905de269aab7c4c721a5556637d86f52ab219f48e3866b086e4792ab4c67d238d55661e5867d0dea031c3358ff524c3110c8eb516d8c521bf437d86f522da556493083ad2ad23c742639161079611748b3556987ca55a2930d16d001a010c78e83d324c24582ab6c6290c2210b499a926107e61b44032556b8d9612e2ab4c67d22cd556637e86f522aa1bec8b686112ab1559e8ab83c5229555968c883c5235516b635185ad24c9558e1ce847eaac30ed48a4555fa2ca0e1c8ea555d86fe0762aadd1b307824c9484a82c1226155661e283df1e3a0ef48b05557a2a24554399914e9e0308c47805555aaaa3bdc78c82311e0d5556aaa823d046e428aaaad0b30466441a24cc5510931554e00091d9052a459aaa8d17721f208c48a0554f8efa28daa51c277294555363288fcea72b0bbc1c452bf84060002832c77b0b513f3e3bd90649f5b340c34e93949d8b3b147e74e4d8452) (ReplayFast.packedGroup 6 0x16e1bf9422805f05d426b80e70b7617341c984f309f229445218463005e0c2402d93e9019e2984515853f073a1e6c50186c10d3a454423e838710ba2314750479b89f2290c0678a2b073a4fa453083090b9216ec1c982791a46342c28a8e790caa1c0c9df94632341016e017830902ea13e4521801d12be06dc079837b2856050450193db265100be0ba84f9148613cc52880e70b76173450a802f140603cc4af93e914c21b0402d839d1456033e2ac93e280b71a7427c839507263f2c8c381930dfe420425691a2805f28540ba84f3072a009c00e83930616033c0c8815f039600bc4af81bb1aaa3f5c02d8f851e1e45241e780d12295016e0ba84f9148613cc528839508f60ed48ae870722b100be185816101ce17242dd8395072606e49f490bf1f2607bc5308a2b0caa27543e686430f363c9c8c2914f00b600bc17a8080819f0c2c50a817509f2290c07385c90b8616ec00e83931aaa494c067895f27d242fc5308a2b0caa27541ce8643229d033e073819d02ea13cc5288395072606ec067956102ea13e452184f314a20e5423d83b522ba43fc37882cb22bd033e1ca839320de41c47b183c3019e41ca7f2c6b306be0aca3cbc27906fa1e5a7ebd53107aa0f848a44fd3876a29427e5c5bb0b9a0e4c14382ef0d3a1b048a84f9381ce4fa40ba84f9148616ec1ca85cd073a11ec51590bf14061b041778f1b079245727a4c3552462340a791c7290362156c9154e93a322101c7d14e7994c2190c4ea4e538ac653c2723cd9703ce23aa50fca1f01da2422720c2b703320ac2717c671026d22d61be88b49bcb15942514de1a4f616426e0c39707264fda48ac91503ce255a6cbc1e303c22392452c54d0e520e5c1cc88a49b0b361422184371fa5361689184391fad356e0d8854f0c5522960d98d5a8c231b0438f460b828613320bac8a50c2205d4305867b1b2d184630583d707ba0f140ba83950cf619fc8d341758c22034c3058d8507ba0e541e283d7234e0e4c0ba8dc1070e455a6c2c395072605d43058d971b820e1c6c24dc1802a0074308860b072a0e4c90c93030e121bf4268849f0b462a826cbc3950726365c8c183e322fd365e1e883cb231d36161ca83932ace0f2c8a44d619f621baa6adc5790a6134c648a81e3131d182e00a85bb041e18441ca83930c16460469891ad0cf6034c066867323664da48d28f930856163c2018a2a9a630e543058393230218441ec80d32349182e30883930c16034c6ad460b8c220e4c30588a5018e0334335867326d210ac69889d5138e115c6c248a581a61842305c61101a618441c988a5019a19ac3398d6104ae182a6c2c4431fdd35867cd83c31f1922961ca8393114a00026adcd5b231a0f1c8e04d5b879a0f0c8c94d31a38a0f0c8cb4d01879240f263ad51b07a60fa41ef9182981f0f141e88f2498131ac41c98399299d2a8651e8a5109b6290a362c57b0d8918461c98aa118120f4c1e2861107a219f47924c0995421844604839507260fa41ef867d230530261ca83931542184478f83dd0cfa3cc2550caa118120e4c1ca867d2a3530261ca83932a3a3d0433e8aa1872a0e4c5508f231e5e0f0c79c4aa1872a0e4c55083cf07b64602550c395072646341e491a48deb0e541c986f49287250c2e185bb072a007400a81ed11ca508c4ab8c0915420c2c498925304220ed48d9911d21a61c4c11a91b698130bd44984aa1872a0ed48b048b189e64b3a41dc54b286118463088395072620ea44dc3e1265520ee3d08f1f07963c823d0c3d7078a3cb2308c3df0c211bd68b09155078e45c2366c77505b91b161ca83991ca51a162cc8595245519663e084968c571cac2bb922a8c230e541c983e507a645fa305c3952386477c21b91ae8bef07840f38a86874711ec7e584030f4220ec1d1403b8076474a2f8c4f9093d17ae22b94f48bc7178c2f585f107c6421c0e68fe88be342140e68fe68bd70f2c1e68ff68bc7178c0e68ff11fde0f447f245e3a11a420c1e8908a8bb715242ce45a7a9fe379210ec991016e27a20dbc21d036d12fe19381c0883b10f443941358ce23aba064c6711c8102e611b93008067032405c8133006604d41dbc3b7079e0f2471743b79a3e0f0c68c41358cfa04d2019c0c9017204cc01981351a36389c1ed867d1c9d02e609a83b70dea184430a8213050e106c06480330a460cdc19e852901724004087932f05c6132c20e84bf1a720f4c74644bf897e349468a8d11094e06141618ade897f0f4c7078deb0302222a20ecd1b1cce39546f18e070306222a1dbc135076e14b428d86791a9610ba1dbc52d0a3610a4015842681730cbc28d833d0a521ae405c849c826b04d4064803314ae169a09ac0330192295c7a48d1b078e3462098d2a31a3e0f5472740c9819201a401980d3026a295c098866b076e0f0c6b084431cf10ede6ad84431c8104c640e8130826b034c01991e10bd617dc40e8e5881930104019808701920e4c2dd821101a60cbc19e8135103a182c38382239cb204c671c83c31ce503260208087068214b4197833d04460324098841d076e084a098c52d0682010411180c9010e00cc197833d026a4cc40cd84bf0262082a25fc52d06824e0411140c9819e032404a422380820cf429481f9005212fc111441d8082021c019851b0a5204d4109841d083516b61f183cb1cb1))))) (q (q (q (ReplayFast.packedGroup 6 0x266a426c847111105560aa884c91d70b74aae41558eea0552426c775004e007447593bf02b60794aae884c92bf080c00548eb8afe23aa48dc3b5088923ae0f2884c91cb025c687484d83da23aa3e6c76b1d411c0642685908dbb07b40f588e4873f0fc405b8d1c858f0dfc9ff42618ca24ec2103c5390a6e28ba017c261140600bc103891b03ce3a744af420784c2280c4f6802e831b1b0c1bd8141250d00be38082c704c2280c017839314c20d3c103895f0a8e079c48d826514a20e845218463073e063439b88c510ba120426b817487431ae427c86dc873f29841a7820712be151c16383870e6e231442e870103ce246c1328a51005e11cc2318aa10901081e530834f0e020b1c1308a03005e0a8c521853f040e246c1cf838705ee1cdc50a88c5285e2174a058a50873f09845018a610546290c29f818d058e3c8c9b9418d8e0209845018763031a518a103c70104c2280c90f85150dd228549e78097002a009c011801d217e513c185810702c20a8c52181b914c2072c163802f0b9216ec1c981ef13aa39e432a87cb19f640a481b87d5118e0bd41cf83a10fe2081c12e4701858e0984501802f0b9216ec013801d002a008c0db89950f9a0d740f182d51236513c9e7921f020e0c2c73c865520aa40a41c390590e023e4a163c2c714c2098450189b313db4fb44af834d005e009c00e801500463704a27854513aa02749ac89ec93670b1c53086931236079ca02895e8f9b098450181b7132a4fb43e642c784c2280c01785c90b761cc41638763070e518c399818d036e265478d81e312360c2c0838655205106360178395004e00741c9857f06fe144c0ec82dd02ea0c2c0c686fb03223d52163c2c70d26299c4d98a2a94cf0b1c4ea8543275a231442e89ed82ea135c01784f909e6290c528839d292926ce1308a03217e06dc4af854713aa05d41a7802f0b76005410789b31c820c9c6aa8739117e23244668793037a025c1c9845d085627b433b866909ee04dc5334d55872e0e4c31d845d084e10ac06192829367151c0d5834f0e420984501802f04ea09e450a8d5506ce0e24416882f103e1ee446081bd04aa1ce2163c015004e008c00e891b03ce257c1308a0306ba0b54a2782a3148614fc4d98731005e17242dd89d50caa39e49d688c5118e2174423839507260e74273919b08fe46141e682c69f2700540138023003a513c01785c90b760e541c981bf0caa39e48289041078e40da4d9c9b31e36257c0db81e7123605d41308a03005e0e54132830b0df61c3452883b522c2411c6aa818d1a4d26ce3988027003a0054011944f1cf200540138023003a513c2a1834f005e17242e185bb0b9a1ce446487931366257c7c981bc936700540138023003a513c2a1834f0e72232c41b87311e460e2490d817504c2280c01785c90b76041c32a870d20b11f360f1891a84c3098453087cd12be079c48d89b30d3a3f2a4d9c7cd12be079c48d89b31f97290c7b0c4f902e926ce3e68261050e00bc2dd8395004e00542e6839308e61b040908175208a40e47e5902b0e260f1c82947cd84c22984143802f0b9216ec013801d002a173401187cd14861b0434e89b3023e033c32a944f1cf241524d9c26114c21f34521869d0a7e00bc013801d002a008c0ba84d709e62944231848110ba231478d94b71cf2513a3e6c7cd0f36246a3e6c9d50aaa06c41308a6103c626543e68a6728c626cc27b89ec9367098453088d111824eb478d8a2a8f9b1cac9b2479b821213e43e64315862a3d22130c26124724fa41b082870b76009c00e80150726008c3cd81c5148602b44ea8211289e05d40cc89b3073a0bec10190a88f370d8401394b50deb1dec987460b872a0e4c1f8839d0a7a11fc710925e84c3257c0db81e7123609941308a5084cb0e541cc84f30afa182a130c1b712be079c48d82870dea3f2c3cd8349005e09840de87b7101e3d8450a827704ca1dbc2bf837f0a26527c0ec4265942a203c46681ab14ce1c8c1b694c70d8e207c13289ec9ec30c24a1581411ec203040ce4fcb85f626ca130c09712be17242e185bb004e007400a85cd00460984a278f93813a359a130c397072609827c2c6bf023212826e0c45d0aae37020aad3ff06fe05527b1cfd7229a3c5a0aac395004e00741cc8775045615ec36b815509a93d567eb90269e470da44f64f1b872e0e4c2ac845d1e2302b42144d0b8b023c8a3cdc393073215142a08a2b148613e492746f5804e00541c98399024204643588553292100be017891b0dea079c4af46f5805e246c07385c90b760e4c0bb93e90dea290c0788a031a46145428d8559289a1e6c68586551cf23c9c23d8f549a17039c017891b0dea290c0788a031a46146c28a944d0ab24fa40bd817902ee17242dd86551cf21e6c7a1870b1e311e6e68586f581ce4fa4530802f123605e43cd8623072a0e4c1cc87cd0aaa1ebc250870b0e063f5c0f186f5018226547d894628f371e6c017801d002a021a685c0e7005e246c52180f114060d7406681c08f3726cc3cd81748f9b0e4c1cc94d683930d840e4479b8f9a00bc48d879b1a1601fc389870707263c6c7888f0e8f371f341c9879b1e4a342c78b870b1e9e3c4623d8a4309da3f4a685c02f02f2246a3e6c02f12360e540ba87cd00fe3cc23e6c02f072a1c4c3cd921b1e211e6e017807f1235) (ReplayFast.packedGroup 6 0x158426c8123133e1da40db84550c5506de017801d024612946858174803b05d419680151e360e541c981230ac6099400e858d132a1da49f48a5b149628d40738463073a0ed4712860a803b005409182650ac605d41968f1b2a1e007452d8a2508a628f42c88883119a13dc4f2401d802a09940ba832d147a05d41968f1b2a1e048c2b184550b222214441801d149628d4231839507260e741da8e210ba100760db856302ea0cb478d950f072a0e4c39184a312a21b0c00e8a0f1416118c1f88823073a0ed4710401d802a170c00e8309028222ac17341b791ae218400a82650ac605d41968f1b2a1e115451e859082eb0054060802f036e07ac13282070ac6255c4b5817509be11543b484f912ca164444188cd129d10769d193e8876f217442243998d265012196c79b002903162b5872308c614d42c88883119a21943a8874d095e0c6420e40c1a6fe0052013c8cd09ed008e31d9400802b00540178123004607b44934023804e008c0628a2f002a00bc78d94e902ea1154060832d0246135c2b28591110623340f688f8865b048c0138995145e1da44b54023802a00bc0918175065a1d8c4ca849100450cb600a802f024605d4276897b018a0e642488f1b06590e660ba84ed018a0054017812312f63c6c3bd832d83da05d426b890908ae26da062c0150dba00ba060c015005e06e436e402382461d8c1cc8994802b05d4011839509e213d419688a5128600542e680c10b32152c2cb88ff0b76287c06285c90ece0edc22891aa8b93079c49045bb872a079c1db890908a240ea1dbc3b51229031649380ed1495030600a85cd02ea008c19689430af206cc27883952456245419b88c3076a35ec73080c11a8a06ec4b5865f127500561968579036605d427a8027002a153c446922b066e230c060c0c501820eda196c17509ea17242dd8027002a0e4c49681b10a9e22340568a030caa266c19688f303c6261c4c0868512e523ce0ba83931212243c4798685873a190c71e868523410cb60ba84f5125a280c4cd8d5b0659266e4cd81e312410cb63b3832c948715dc3a34a03804e28ba1dbc39507260eda4e3c765275926de48488f310fa24824d9d0e10466090489c497b8aca158452d494f92d613dc49d48f9924e13dc47c49499e7e08cc89348ffa6d2165c2a7854b129e252241dc3cd07ce3c7a1dbc3b71c9e346c1ed8e268b9b4da4013801509f613d408d4397a46a4eb2011ca03005e008c2a7839708be16563c085a0872f280c01785791486008c6ad832d140600bc011854f26d213d42e685951a46039c2c9855f10761c8452184d70cae1d9c1b6875311a2230447f890f08c60ed43058397121123fe501802f0af24da42c9883b0e62008c0f1839729d51736501802f0af215d45218d308b2b280c017857926d2165441d8a430046356c26b89b30b9a04a44bd45cd8e6216ec2e686c1072a249c48788ff0ece0ed434e91be9367280c01785751486009c00e857902ae4da42ca883b0046356c1ca89b3124e1d9c1da90889367280c01785791076008c6ad936909ae078c4bdc99f130e25ec3b389a38a7e118c0788fac9077290c0118a03005e4da401384f5145e280c01787811486248441d857903c6266a41dca03005e008c2a785a11406117c01740238046280c01784590cd220ea4a7d369072a0e4c27884f512ae253c1ce8931876a11448bf432d924e078c4cf402393662944501802f0ef216ec00e80150726008c334866b114e0cb410780b1126226dc4d1840508023e3c7bc82351ed1268e00a85bb041e0074453866b072a0e4c4e389a3202526b6063800a93470e541c98257134608d47bc83c31ef5268e1ca83931f1e0f0c7ca4931802a16ec1078395072624c44d189ad23360f0c8da49ad872a0e4c11a91150786446a4d1c3950726404a498c015004602c41ca8393135a24c44d1809d1f523e441e38f9694a3280c017845f0b76007400a80230ee619a433588a7041e02c40008a51224247247cf8235135a24c404e89a294a300542dd820f00020e4c4db8a4704ae271c2039113046a463a523cf7d046a3e724dbc9ad136e190c4d14a4394064dfc0174a2f9d3a52d2515c4f302e928568b1914b078e455a4f6cf2b13da3cda501c123136717242e18664932b1da43b58a6c872f0e5c1c989b28c57265429c8591110a23040f294ea865b1534315832d248527b61e38f50892328dc24893e8925b365c723892c8c57153431549d5a83650624d9c5591e2126560f2899a92cb14ec29a894e928704dc37b87608e1b0f5479046c58e1a1bec28941238246081c36e4399804e00541c983990aa61ac47c24207840e1b1427c8c088d8b081c6e086c50246160c51e81b703d615fc1bf8fb103b2255c4a789490166049422a8e3a8ba30e541c983f1073a389443942078d8a3d8451e8123040e07ac4b2420782461dd42c1876b036e07ac1bf9227128505561da839d2315048e3ba85d1072a3c6c0aa879b0d8a28f44ca857f024604dc289955d1f62195c09280b3040e26cc3b591b3009e06444ea4207840e27b43b583b514a927b651e856308aa0ed42c88a2511060fc49af49d5872a0e4c4d9876b231646dc1f08f36936728bc52a8a4708a60fc40d446c589e61b124cac5630f363c6c1ca8393147a07944c0898f130e0ed4231839d231638943b5860b281e)) (q (ReplayFast.packedGroup 6 0x413a02bc1fb238e384c6d0817100ae00cc6e38031047a17cc74c91750fba1f6a112c1fb1a52088c1e089cb238e130474283df1c7217cc38d42238cfe02e2033c0530cfe19bc063806680cb014c33f805300ca08943888e730a5a146c74283d707ca16b471c82231a510d0e1a183e707b234621a1cea51a3d089602982250a4614a437c871102d22a7c737804307a248646f68e4e844b014c296851b079a0f8c3888169153e3954111c04300de4c0c33b807b819a01ea10fc789105d05a68dd83e707d239ba09ad4ed105d036640e8222817304c47398d29079e396203dc42d00f502066f78de3079a379a03dc51b0a524372033ce971ce610ec6b240658e1e014e0328e6b00a6392c03383c51d1d019e03380811d3d014e0338e9f00a61c4c74780671d3e17a403d84a300ca39ac029851b0a520f4c69e80430f0e4c6a03dc0671d3e019473580530a4614a437e871300f6132c74780b907a60f1469e821f1c9502e66d38eb7066e0cf42cb8dfb05d60b2c605407b8dfa1c4c75b84a71d1d019e0328e6b00f6019473580c701a61242032c0331bb2019405c8e9f046a019a05cc0650946363402980331bb20cbc28d833d0a52184c3848eb5056e0a6405c8e4b094211ec4fd86291f3102e600a8d8d0066376475a8299067a0cbc15b872f0e5a146c29485e90e26174c747849d08f227ea032c05300ca3a3c05c87131d3d02e602980651d1e04d46c680d90faa226405c8eb70bfe00cc6ec85dd0c4904d60198dd90bba05a40328e8f0a5a146c97f848f0bde1d7c75583f9044a354c2168257040a1f5c4518647026908960b480651d1e123c3af92ff0b6a107c74083e70449061e2f991c681b300cc6ec80d90e163ad20b4ce4b02d23a7c1f083d91a7a034c740416980ca3a3c040c71300a5019605c85230a52135c0328e4b0102133c1ee83df1d3e418c69e408180ca020444a8e9e80cb02e402980650c42184c74f816907d2087c69e41699d6e3a7c6fd84d71b4e12a41658169030e1c5210fc0432431019605c8eb700ca3a7c2ff84d700a6148c29483e907c634f4740806f0d42512415c924d1d5e3aac6b684cf113e131444b8dfb2422099c02f821e80cb1cbc39685e900ca496205cc05301723a7c37f8e8f0c3a1ec4397872d00de019469e85e907be392a05cc61d017208961de8d3c8173014c37f822480cf4bb46fd4053875e34f403380531d3e02e41ea8e6b1eba08961f48e8e8173014c74f83af1a7a02e497683d51cd502e60298eb70e2e3a7c70f80331bb20ebc69e8dfb01721f7c1f087d51c961ecc0c3d0d11b19014e029804f0e320ebc69e80531d1e179c0c38f9907a639aa0c3c04f1d6e0ebc69e8e1f00a63a3c0c380331bb207ec6fd888b05260f7c6c690d11c95014e213806700a6387c0198dd9075e34f411e80310e0e3ad48ba87d3242202e497d8dfa80cf0d0c03382251cd6272c3108337067a51541e086910e390d0e03381fb044a39ac8e3862100a60ebc69e8337067a17a472583df1d1e124c34882e4844b005403381fb0e5e1cb41128e9f0c2a12b42e94225875e01ee1ea8d3c80cf0aec70f80331bb20ebc69e823d00620cdc19e8dfb05c60b841e0807a80a7387c0198dd9075e34f411e8031066e0cf402982bb0686019c6fd82e100f201ee73587e50fbe1f548ba83d31d6a3a3c377859928ea3a7a033c053075e34f4397872d00f60894735806500ce12b61d785e91dcd0d0e19b833d05c601dc17240539c3e00cc6ec83af1a7a08f4291852900a601ec03b8e6b1b4e0d0c75b84d5058a12b4605434380f639ac69e872f0e5a187c032862900cf0f5474f4053802a006c397852d0686148c28d80531d6e019c7358f5d25323a3c314871f0be63a7c040c3dd1c95019e6fd860d00a63adc70f80331bb20ebc69e823d00621cb439583d31d1e1bc475a91750fa6484403392651b4e01c42618d6d0dd6099c30b8eae80a737ec0298e1f006637641d78d3d047a00c495687df0faa45d475a808100f2169473540819c3e00cc6ec83af1a7a08f40188dfb00a64ab43f1879d1b4e05c404045a59a7a0f4c77392f31d1d16660198dd9052a1bc475a4597802a07ec397872d07a20f1474f8e4b0c2a17a42e943af81a60eba213c6fb1d6d0ebe7408e1f0066376429683370a360cf42cb8dfb046216642d28e4b07ae0f0c7478e6b24e60ebc3398da705ca3adc7558427058a100460345a59d021664296851b113a19cc066842c8b333a7c1e683e307b239ac7478e4b075e4b9c38b45979d020cdc19e87e10b2e3a7c1e683e307b239ac7478e4b261247622cbceaf1d020a9c21d8d6c894700cc6ec84a31c3e4c2c11e82311a7a41846fd44a3802a00cc6ec872f0e5a128c69e824104663a7c6fd81fb0c2a174c2f4867d1c960f6c74044a3a60601bc06980691cd6124674084391ad9037e06f85a5064e47e219cc33906560aba1cac01d166e07845d24393a0260002196c20304b9029600a80a51171099600a80a9119d081e8038ed302c63b8a0dbca8703c229c20bac175036e30642708c16836f139426e8c1a82eb2a9455484d9154d048e00892da818303040918f9b08023e32091c405080e4632060d1c31f4a100c8ca402fa9ea2f5c0f08b6a803b07940f58b06802b0304017801d03ca048c4c78a2b0029048e01781e502ea0cb400e89871e36) (q (ReplayFast.packedGroup 6 0x49f43ad866300ad0aae231856109610aa62a5845b0b410a9609d814501490a5e024842507620a4e2f984c8811f18c404783f6802b00548dc4225802a541a111c0152a11081600a8e2a83ef00546ab41f5802a53ba0d1c01529b9061e00a8d8682db00546d9414f802a1a9a098c015029d001e00a8006821b00540fb40d9802a1b8a064c0151311028600a82d2811300543d44081802a07d203dc0150da5019e00a943280cb00540864059802a50da02bc0150d79015600a943880a700543564041802a4942002c015000900ee00a88b2807300543554037802a174a014c015005100c692c85bf07ed00b601880d30cfa032c22f867f0cf203447a291dd1ff2477c7d38055005a00dc1f0919714ae439c12b820517ea1f6c0f687dc806f4774120823b0486439c896916910d20aac38a4031a38a00c48ef86730cee477401b806500cd00de00a91e5238a00dc7a280cd018e168c7fc858f13620e1c8b4803915520214041818f032a424c45981cd172500e60f181e717262c9409b9239258900de8ee83e7238900c68e28041016600e401b91dd00763d1402c90e70062015c7d384050112014a02bc03723ba471402080b300763d1402b80390cf60f6c8cb85e90c26479402485a326360eb4aa692d7258a01b62bd86d70e8d016652b83db232d00de0208039238a0164202808907b2465c52b90e7006e014e12b80a1040901068e28ff9018e3d1402083e723b901060638f45238a015c30982b8807318ec8e280b30072477433d91e500763d1402b92ed225a08cc11b90e722d2295c6a59269055640041529197018210ac8f1904d093e1aec399847b19b500ee8e284c7007500e68e280650bae439c52b919700a63d1406680411f4e083c1058439007217d48d891e325da0e8c896904d04720aa48b44053847644b4976805280cf439c52b83d9232d01968e28235048244b47a292ed018e00ea02ccfa7019a0f9c7a24057879e46c201dc03b1ff2014e21c91b0807710dc21d8fe68067014c033806500ae01b433f803b0eba1c0c01d8337067a0b847ae807b00b237746fb8de71b1e0f9c1628d1100de00ca02cc03b066e0cf41708f5d00f602041a1806f006636447708e1c806700cc19e832f05620cdc1708bfd26620162040c033067a0cbc158833705c23d7404080c91b222ff402c848f0ebe0b5408e40c980660cf419782b11c3a369406482c102da2b3a040c081033a4bfc2da84f325ad03260198e1d1baa0a54758408180de13e4a9d85b509a500ee03d862300660cdc19e80810262036402192e70dee0b8c1df80c902c2065c14b83cd1c0e399c6bd8e631b7a364401d40c98dee04c431180d925ce00cc19e832f056204c431180d90086146c04380cd0032071c08c829700b20f345fe8d911ccd01b6029806500ae019c976862300da19fc098406d866e0cf403680c92612034c06c417d88c605c629f8fac82d31594a7840c99de20b941134069804e22fa033c06700ae05f4029806500ae019c0648069006617640b48dc3047e4bb43118e550c023c341d990cf1caa188c78680331b8614b4291851b0a520814066874e82d3032401983e907a20f8c9768dbd1a36393c11f94491cba19b473085fd113e22643ea8205019a3512064d2ed1c4501a60fd80691c1e388c70d83dd238e17cc700406982d201a40fd817107a20f8c1ee80c9030e068c11191c70c0e206a111c5f30bda38f20d1ce7b0fb2390a064c3dd07c60f440fd81a3238e03242f98e7b0ce23ab2064c0c9153d068e00a872f0e5a206c7318e610be64a9a0c3c17107a200cc2fe92ed1036398c6de90d1047e35ec44f92670f6505c6745817102fb4bb440d4171802a00cc6e1823f0bba07ec397872d0be643442e98d810bf6435a0b4c1fb07d20f541f08e8b1caa061c71a406983f6349469a83d107ba346c0c38d1880cf015c032805300660cbc19e807b00d205a40b8817d00ce088c6868d251a6a0f7468c85f321a219d495282af1a0a34b40d18cfc844700cc296832f0a46146c19e852907d20f846e18e8b1c6a17cc8688675254a0abc6c08e890e9e068e149825717e105f670783e91a2905c668883e91bd5019e019833d065e1a4c158807b066e019c6868d25052a0f440b88d1b07820b8468482c117f9019e019833d065e1a4c158807b07d20f546e18e55006208948ba80670fa60f049088fb31b3d01a6029867f0cee0194034805680f700cc03d82231b6901ee019823f047236ba034c015068214b428d8a9f008601ec0d190d100d2021c06380cd012a10b41d583ad0b7a0432034c0330a4614a40378069099a05f4005407b808614b428d807a852f39ec7058d9b1a0e35fa111c23f046a37720bec5230a52133419b833d05c200cc19782b11c4608fc111817d1bd639546cf816d10fd05f61e881851cc6378c6cc817d0582136c64b4223844a0f44111405780a619ec02b42259c1e0a5474542239cc60a547034067867a0cdc1718e0f1bd6019c74641719a7200cc6868d15066e0cf468882e300cf08c4a214059806601646da8dd1052e35ca02ccd8b052a0a646bb40578066371c0328e1300a6019c694823d0062015c6f78059044605c474d92ad0fbe1f548ba8e99209e0f943818e8482e337bc0198dc70062384c11e83c11b4205c416086ed23a63a6202bcd29044a088c02b8e3907b6) (ReplayFast.packedGroup 6 0x53f44ad45ff92c2252c29f85bd0b9e17fc360830b0c0e1d8c3b5895b09f615dc305c71d0cd61d1a303c5fb127e0d9c4b093730bf624fc300c2f5125d17fe2fd893f06ce25842ff82ed061603ac4ad876b26e517fe4b085ff0ec61dac38c84fb12b517fe2fd893f06ce25840fd93730bfe1dd48a345ff85861dd48fb45fb83f607fc184833f12524dfc0f2895a8beb23bc0f389328b87060c2e145e7923a07b452e45dd93d2009c53145c98a721f3214cc1b3053111c62b28752865f1dac3b48a6885331cac1bf92328393156c0e441858f1205ee46884f682f31efc97440ed81d607ec0fc817b01da05e40d387070b323ba40c0c1eb136105e6075818111c216643838178830306140fd81f91dd21c1c0bc829881db05ec19780eb0e161c240c080ed03060a660f58916830b26c40f488ec81db03ac0bd832f0e161c240c088e112b603b42728185125d06060fd81f9030224bc871895b0bba53f20c0c0f308e105ee075818102f60cbc14c84710b87245c0f588e088e311c42d6d4fd288e256a238c5ad0bce061426b84d9033e050c2e4418583f607e40c28ecf1da23b6c11a85c2830b07ec0fc8471201a405411d818488e308cc12084708bcf07ac49745c983d6254a2d6c5c50b7a004c00d931b0b5a067c0a1924d149a136c8198d011db516b62e585c500361bfc388953b09e6144c526866513d216b453142998b8a16f4009801b03f20a6448b895b034e0674a9d931b0b9207844c8814114220bbc81083c920450a660f588e10b32069c0ce84f3024a179a0bdc18101d605ec14c81a7033a13cc092832f01e6256c2cc85e792a653f40a086c5127e259c17782770ed2522a197c0eb0b250a660c0817b01d60cbc14c8593927a07ac4ff42998b7a07ec00981f901e6256ca7e85dd0532164c23d85e7263643022f3c5c50b7a004c00d81f92a7613cc4a9931b076a42f22c9c1fb03f243a477d90a50e2608ec87842998532164a2eec4d709b2067c0a189528b27164c1208233226a1c4c89745939e8e3c2c38982351e9d05ee0bd88fa865f269c079892e830707b40f3895a830303b407581fb03f2179c0c082ff065e40648068ed10482060c238d01d0e26406a197c5bd002607e41978ecf1da608d476e871326363b6c76a84751dbd0cbe0c182330476403c80a81858e26405a0c0c9b103d224ba0bdc0f311c105e60bc817b03060614769417983023c540bc8eda830306040bb902482df05bc197816b02ee402a197c16f1db6058c772416f82f6060c0b78ecc823307ec00d802503fe055ca20815a81d74dfc07585cb002600942e780210bba04640d8854f03c64da427a84f1023e11c48fc832f0b26265c06785fe8b27004c012937f26d213d408f84f10bea17ec2c989768bf7153c8fc832f0b9e009423881b10b96008406785fb0bff15e495445fb930625f44c586431a2d17d64b785938f0215e42c94317918e232c3f88837274a0c5c1c441198bba4dfc07585c50b7a004c00d80250b9e04642f385e926d2117c27a84f10d8249340f385bd00264c6c4a580f10d3a411481c83c32095175e3bb85d68bd3079c4b045e783ce24f22eec78126fe03ac48e85dd0b2615dc4918767271e23bc48e88fb0b7a004c01285cf0d82047c48580cf0d3a2414a82864323e5164e2a7931303624dfc00980250b9e4b7c2cf85a1023e11c42c9832f23f117769bf80eb123a23ec2de8013004a173c08c88e103c2239c2bc85d725be248c360890b0ece03cc34e905a8baf006c012857911d5174e2a590d48ba3121c94b45cd8eee0b1a2ddc6c70a5103ae2e285bd0026006c01285cf0efa4da427d84f509e211c498d924d01d616ec48888fb0026009408f854d0e5252d447080f3076a35e48178593073a168448285210ca2542a2ddd36909f613d427880eb0036171492685bd00264c6c2e7802508e2047c2a687290ba201f4a5a80ed0b7617346bc85928ba316f4009931b004a047ca5a85d101db03b4078893c8ba3006c2e2924d002617440438ed68b27172c01085928ba3006c00985d1010e3b522e8c01b0b8a4934009839d0ba2116c04385ba8ba30ed451045938b264e322e6c3d5079240d40c087132041172676b8ed51d9e0f1c76e87130e0e3b4c14a8ede8b871c4c76e45bb8b76170c81d83db205d170e1e483cf206116ee76b8ed507863b62075d36909ea173c01284f108e213ec3be854d0e5203ac4c181b30af214c42e58021098a0fda075ca3913f6242c00d85c5249a004c012811f039604a40ab94b5129603ac1da90088b5b0ed432f90428293052499045a589961334361812526d516660fd81f91dd224ba2cbc57b25d514b6009802503fe07e415882af0d72046a294c277295d148e36a86cf00ae3f3a28ec6490a3a1d0428a852124860cac31c451d864e0ccc92185190c71036606c92748a370eb4286cc752a8e1e846078f1e89ab0e840998e7689931c8429f8822898f102c286847e898b15e415444ad8a7a0e7420844a980d24eb2251c0691a05128605d801489271b94370803689230c2c0d04487804e20b223cc57b0e8d109e57a876715ed022e39f85150a3a1d0c91980a0808b022c0228014883f47fc1e2c327038d02d652b80b508550ece36c87a6875f01d492d43a38c5e186401b43438d120d0624386c0867b10ac109800085a74c3c7e78329064e)))) (q (q (ReplayFast.packedGroup 6 0x117c2e585c50a9e4cb433286810026006c01080eb0e0e1c4c1114299a69620a403181fb03f20a6447d867d08ba438c2c6888a8533018c197882903f607e409b829925f219ac3668ee921c60c2c0c5858d06c6033c44548fb80c620a400d8021017e1f9406a85ad015a0794445ca5d1116274247cc1e503c6245a414c0130036021c9bf8063018e0cbc7d887e50036004c04380cd01a618ec2de85ad27fa4c6c215882910360794445c643144d1f964cb876b1321182e2e585c50026006c3f286650af61b5c92c808709e64d3c90c860a8fcb004c00d806d010e4dfc197406383f607e403187e50ce219ac3ed80c7111600047e688f90872434a47cc5c500364962445c1f903f61f6c063888b11d623cc21c9127046a473a479cffd046a3f62475d1b7046a44723f2c7e501a6031c8eb90050872222c8de406383f623ac06980c7019a23cc47c8ff51f46018c89348f9818e10ec21b888b1fd923ce0fc800108763f32475c1f903f61f6c341867d0b8a006c92c871302fd239e1ae82d491c347548f7843b2005233e0fd81f90002233c12b8f5f1f42099c7be48cfa3a244841338ff291730d8435548b3840623ea452c5e901d64fc408c48a386163a5244fc3350a4a1d0244dc9b10ed226e244ccf8922ce10148bb4897a83227548e783e11e7d22564b681e5136122360f2953e911717141de46838d06443c85d82331e3921fe0fd81f9228243e41198f58905329740f28996903b25d40f289e88fb308c489c4317a2e2443c11a90ba826b025c3bd89d70f02206c09a899712fa1f643218316826b0dac0f28389144e04d452e481b92de07944e847e583f607e48a290fb04663d6a3f1c359275a190c99e47df80023dd420290f88fbb07ec0fc86770ce61f6e4d990e1214e08ec87947d992fa4eb44b747d785ea0c04480432f865e5182366c01b004a1b323eac5392686340a2e9c4590ba619dc2d147d3918a232c4038837274d16562bc84590b291f3652b804b093d1efe9b093dd0e8d1ece3be8fbe8f63118c82b44678aa61ac43bd8fcf0c9a192439f87150652189c23380368f531c64027871e8f4f0d84a9247a183ae07541e2c51507891e76008800d02b51e6e58b8d03162117de07381bc836f06dc0f185f716091e5e33192c28a471dd427c8e0906121b643308663029e1c62169c76f0a461ac4169478b88ba22b2155c4d905551e1e1ec889a8c1b18344d4474f85e6528a28ec7710a390526184814888330c1c3cb43b38eee0eca047c419011d1d361b78ea28e370d44a59428b86ae0a2a131c26704c508660f982188def0dcc90346e5a646360a10dc7230435122e0da848a8dc715ac41446e186ee1e2a36ec57f2a011b4e151950c8d830bb4a7946bd86125292086c77502191ab614082528d571dbc98746a78d625012350c7710e89128697b84a11f611a6e73b8a5707411a4649b81eb023227a208dd37f02351a2608d937f0b591a163639142830306044974121873621ea08dc11b024119d649781e711d919b649781e112d903b6009802501d917761a681eb0712177441646478bd216b2090c92903c62382076c12101d918be1778277297d18ae27b89e88c4b19cc33d93b08c3f07ec0fc8ebd26a20002306c2fb05ea27da2fac36d06d227ca2f4c30301d5175e18494888b671d944a8459d8d361a5c2d9452d8eea144a170c1fb03fe0c2419f4119a81a0462157c7790a25046e0f381e111cd046608c80eb26fe1ddc2bb8013004a07fc0fc92df26d2046c1708743064e0adc38582ae85c31bfc37882b482334dfc08c85e9123904663c085f50ece03ac17082ed26fe14b419381550b9617140f381e10bae239c08c859d08be013ca8286018cca1a022fad37f02aa079c491459988b6174a170d37f01d605542e281fb003600942e781ff0b321bac183852d064e0b840ab80eb0b961714009802103ce17d4491859d0cca241405888f50cbe02747c3459981d605541a6859903ce248c480891d12221d9c4a888f50bff236441b92968baf079c0f088e70af207622ccc1fb060e046417341558b3225842e188e102aa1e0426285d682ab23840aa85d783c624a20aac9450f02172c2e285bd0036173c2bc85d726d24b7c4b3822509e2252c3b38953249a05522fdc3b5231516762bc8013004a07e422d854b098a167438884f50e0654822ccc9610b321dac9bf895a8b3317fc2fd893f12c2180449f85c50b9e4dfc4ad892f05ea45b42cc80c729fa50a46b046018c02252c185861f1279181ea1186ea8c031b0c1b3834f03f239dc075893d12b60bbc13b876b071220b4466880f1bca0b444b381250dae254c09792f9125117fe2fd893f0bfe25840fc8e7701d6256c3b5834f06ce24f41778389105e24bc13b89610e4207ec0fc8937042e24cc1018da90f1117fe2ff89670c0e25843b385fb127e252c29f869306ce18049b9460792c217fc4b38767129617ec49f81f90c1a187c49e830b2a521c6427d860712b5187e1b3861385de3d22306c9610bfe259c3b3894b0bf624fc1b3860d05da0c2c7a4893c8c1b17fc4b3894b0bf624fc4b0860d01d624f44ad82ef0d3a45f436384e312a613cc8b5460d8c1a1e044ad460d92c217fc4b3876703f254a44a585fb127e181ea7e84e32846254c3638455018917fe4b0894b0bfe1a4c34e893d06161dd4289871909f6) (ReplayFast.packedGroup 6 0x85c342411b8b8a07ec009801b03f2046c09a86770cf219cc3348137043a0624063821b065e49640439429001623cc475843924c1086e0c480cd2472031c08d8135043a19e433b81ff03f2170ca1488a30016080c2c94189823604d410e86770cd204dc33985c503f6173c0fc87dd1dd2062419792390b860b84185821b261e1ac427c83270c0e1c5210ec6790cee172c2de84c50af216842a68654831304d433c86770236004c0108189098a15e42d0854f016106260fc81350ce607ec77487dd023619dc33481370cf21714009801b00420cbc32880b1280a0d849588224826b046c03081351f62031c2d681838cf6520a09ac189026a01842e585c503f619940c1913a83130184069867d0b59060e09a80610b8a07ec00d9121086e496488d4135823601842e585c5003604d4059862b01a63ec4332818323a2110c92c91a88307018409a80b30c56034c2e585c502363ec433280cd0c3e10ec11882351f5645cc8f4867b11c2163c0aa93b10bd20ec44ad809d144d04d608d80610b9617140fc8189026a034c06380cd1fe63f1c7d89239040608c411a86651fc23fec33d88e10bd2163c0c185f5122d04d603085ad0cf619f49d8887f0bd204d42e1858f13d20b8410b8a10831301840fd81f9031255542d6867b0cfa19ac43f813702a9062603085cb0b8a07e406980c71f8e3ec411882350cca3f847fd867b11c2055619787130b45046e03085c5003607e401080bf0532174c08d80d30c8e05547f98fc7046a3fec33d866b11c23ffc3058437249a3faa0aac11b0532062406681e503c208740aa80eb855a03aa323c11b019a174c14c81890036008405f806103f607e48518fd5040602dc34882ad13b9046e2e980610b5a19f408d462b80c216b4335867d026a187c1198ec908763d4a30fc1f91f8e10ec87a45ad83f607e42ee411b8ba6062400d8021017e01840fc811b0b5a3f1c0f2821c8b5b01842e981350312046c47c81f903f6555410185ad0cf621fc2c785f5861627fa09ac1fb03f2448400082331e79046e00d8021017e035408d80ad026a1d8c36685a2826b07e403081fb2aaa0bb409a887e8ba70a6400d8021017e172c2de86790caa174c06a80ad0d11179e11a85e68ba703342de85cb0532195400d8689019e0b541ae85f52662174a2fac18903ca006c01080bf03f223e410e89ff032a0bec1018fba85330a6432345e784663d3479d843b1d8d1776a0185ad8b5a44cc1198f4a8b5b090411a8f06876319cc33d85570e1216a214cc361280a17140fd8013003607e491c93eb019a034431292b11dd20896385822483131a2414c862503110a6634489750696018414c82a306ba0ab44c182d5012e25f49fd83f10fe620ac256429992ee0bec14c42ada79e0d74900862a853325d4126834b00c225dc10194770fda03ac41787e5252d0626344834b12ea01840fd81f9280a48e49f48693012e033407393fb0d823ba43f782ad100e25dc10182a080c301843bd80610c764ec40c485e91f9e0cec10dc0ed129607ac51f418980c217a4030821b0ef6062210dc061019a48e44f481eb126d062603080cd2472031c069863b03f206244e885ad0b860ceca14895f13fd062603080cd2472031c069863b0312033406380d304360a6446781eb12650a6622981eb1289086e2e585c50cca3ec42d641898aae385c921832723fe16b2031c58b00010186030867b0ec607ec0fc8063019a1b043c080c313ae1774056888b03ca062410d89bb10364a5c7d8882d119a0ec210dc9d70532190c4be89df1f6250ac94b824d1462086c503429993ae265c4f78fb128564a5c1268a69142e086e416865f0435062644581ed0bce23bc321890480c7018c4eb80610cfe19bc3b187810532031c2ee81890c563ec48ff85f50c3e0dec46c87d7241918ae44688f913210626063863b0b7a004c9fe931b0856222c0f2818912de2074a7b88ce831347fc0eb8327031207022eec1550b861a442d681eb28560da47d886a30bb90a6603080630f02275c33d867f0ec607ec00d81f900421b0406a80b3017e0a640aa85c30d2207ac3748369252e2744508882d049a085c9ef429980360084030867f01aa02fc3b181f90cf607ec77486c100c61e044eb87750e2217d48718389105a233430f93fd0532067c06781432a72222a30fc61f0c5607b427b88f48c3f298c0f68922876326ec27b89d88533018433d81fb03f2006c010867f01aa02fc77485c50b7a004c9fe818b03b20c9c16a83b1044b4964286406380c21e0431d80610cfe089470b888b00c607940f581ed02aa0a64063861f132e190c4be461f8a2a071c1ae81c303f215f43d0800b031222ca14cc63b00c219fc70b888b0cf607ec0fc8ee90e22438c2c5800104ae187a112c0610cf619fc3b185cb0b8a16f40fd801b0b9e07e406686c11dd20a6405681350afa493438882250a190a660aa81190d2216b41b4857f0bb9018e33f85cb0b8a16f42e780631c2e02b40aa811903d6359a031c9bb0cf619fc33785cb0b8a16f40fd85cf03f2270c031896f0afe15e44ec8d670cbe114c8918d5f2395018e0e587811035018641480630c7607ec0fc829911fe0cbc4848061111607943b587e51202179a030c5bd002611744568061019d24260fd81f90b5a170c480c37f0afe1b1471f8ee891ff18ec47dc1190d9b)) (q (ReplayFast.packedGroup 6 0x21de0f68a64907f039c0674829804e07b43ba8a64903b058c23f481b86f60c1c94347e58eea1f7609b86570a261b0c1c8838d071e15a4257886b0f2236fc2264045a5f248e49f480451f611f5e52f93eb14511eb612692d88f370e441c787230ad621ca365c391071a1b2a36ec40b076e11fa2e1c5c310e90fce1f980368d470e2c1c7854326da4eb2303c391071a181a342cfb1212e1b72336c0bb0082033a2cad4250899009e9bf85950cda009c34287d6804f174c336802703ce251a2edc4f50bb51a160f386a28b2b009c483854b0cda238c2ca81e111d119b6013839103721a1448380cf27d60b54073891f06ba23f49b484d709ea24340b887670cd91a169c780270d221a140f1897e8d0b153c22f80ad019e1e04a09463185aa13341ae89fc8c570124909461f8ef24b5c99a86848c171c8c1c8838f0c1513361c583911a061a7495042b9a59e133436d82b8804f009c9b444b58ae221ca013c027096a187c4ce81e30c61187e25a80270c3e1a444b4461f804e18ac25ac577003613ec9cc84f10c3e1c842a184b51226079c4aa44b58eee15dc9df939909e2135c1c8838d0f361f5c15786c30dfe4cd425a88e3035615a4365c3b10f5912d63cd87d7055e1b0c1c8838d071e079c4a082f7025615a470186cb09691a163318a428ceb0c9c3a0466d924a4e64471402789e213d433a80270cda1e040f386851299009e33a84fb004e1a463c08684804f14f439180271226238c2b581ab07620084468861f11ee1d9c27b402783ce008430f89390ece009c0f388bf275a24d233ac4f509f6135c33a86910f361f5e47481e712551e6e0f086a383c6238a348c53d0e460e441c7869110b2217c432883f0d4606b4366c57310e51a8e1c58391071a23a44c6856b096205ac22883ec8d23153c29e838b072211f423f869301ce553c691869111d203c44bc46918e460e441c781ad0ae6078c439891f11e222fc3b393ac8ceb19d44c24689a4624eb2342c45f0b9d19d60f1866d89f62432323c3b708f918c627d89248c5713ec0f389248c3f258c0f3891e8c1b09e48e6460b89ee15bc98b46078762219c25845f5a75a190c2f4c8c7108e10422f3c86710b611fa2e9c54b0b29173e2bc854f0b41172e31d87a68b8b288c9f589548b871e4422245bda4fe102a2d6c391071a1b1c25c459392d21e645194523a62a21da262c35f0d6639c2250d1711ea208dc89c43c9894246741e491b689430f841ea918a89271e6c585446786de4eea1d8c38f0722208a1d1c65f264d0cfe0c38fbd01290cbe07c818685c304c40ec40df8362037c29842d38c761d8c9d8421da4ea0872156d13105964252152c2a51e2a08cc85742a5846208dc7794299a13e08f4881426584ee48da112c777148508763b0847902b1086e2f68631006d004e009846683ff004c16941fb8026148a0fcc01309410116009804481b3004c06c41db80260a920d1c013074506260098492830f004c13240a58026029200ac0130029060600981a282db004c0c34155802605b20a7c013029d04c60098130800f004c003410d80260432064c0130191028600980a08113004c044407b802601ea033c01300cd0196009806480b3004c02c40578026015a02ac01300a9014e00980528083004c02040058026001201dc013007504d600988808073004c01c4037802600da014c0130051046e1be82288233080c22a800081db07040e1832701d714540ec40618aae5282012c377241100862bc801b8a9a117c95e40138b96171403089a50026031c066801b1362060444a81ed0f423ec4476866513724ff40c8865f2a5e00b200dc013019a031c030801b03b6436c90081190cea06449ab401b8026033403080eb0cd9004e030801b112a006c01286690cee01844d281371372226c27b91fb0025006e01286790c7601844d283691342093400d8021043a02fc4b680d5016e025ca0387eb0fee09bc336865f0a9e4cb44dc40258b96171408d86650ce200943b98155265900962e585c502361994337865700c226941b489a1049a006c01281ff136204d47d892f9016609bc3fe883300261dac4da8fcf05ba228c9d880ed135d04d603088948237018408d889508be04d42d185e911f5046e08d845f0af204d42d085e902ab153c08c413588be01844d28369134209343b187790efe26e44da81190cbe13dc46888d511821ff49d6826f135602cc05680d4823701844d2811b0ec6004c41688cd09ee1dd44dc401380c226c44d289a1069607ec00981ff252e06040f682ed11da0cfc306835d020e512a08dc061134a26840fc81371372226c32f90fb23de095c0c08faf015a4ec44d58643136901862e585c50b7a07ec00d85cf03f20084030811b026a031c06580bf031255542d6867b0cd621fc09b815513b217a43b48d668313006c0108135017e031c08d85cb0b8a16f42e786770cd21f7410e81371ace1da44ec41358036004c08d89bb026a25bc05b81fb00c2171492c821b0312021c452881a84373f547e886790cd236120c4c18903f218ac11d82330ce63f120c4c06103f607e47648ec11d8619e433986690bcd04d608d89bb00c2172c2e281fb0026006c0fc8fb10cca276432f8135010e23bc03f8f531e123be433c86730bcd04d608d89bb1f62276432f85cb0b8a19940fd85cf285650a44e089cd0dd6) (q (ReplayFast.packedGroup 6 0x17d209dc13b028a061a2fac5f513311d3e6fe87e5000e0752189c06f0c0e1d3c18993e9286a03e427f87950f36261402288291492283439186c70ed21b2a3cdd3e92472039c04b838b07220e3423f885910be219442394e70f3621ec4bf479ba7d203e491c8097286a0e2c02288290f361b1c43d8a088f370e2c43d8a328f2b4fa407c80e7286a009c1c58391071a29044c9847f008a20a442c8a65142621942b586c7095d13fe013887f148214f45144313804e1e5429984ff0a0a53a490f831314bd1e56013838b07220e343eb80e7020a03e43ca899914be29143f2882908fe3ec450c885914d6219436394e68f2b1f5c07c810501ce0e2c1c887210f3611fc42c886310ca1e543ee80270bea221c51447dd820e03e408280e7004e1f744c98a0110521a743178a128fbb041c07c810501ce0e3415581250fba22363f287a08f37009c52089850fca20a47d88a0d0f36292436386ca8faf009c1c8838d0fae29045228985143a15842fa80ed024a1dac4e484b1247e4eb23ebc0270fae297c51488871117009c1c58391279e280434e89d308fa4a7c67d4887804e0e2c1c7809713a6219e32189eb082234aca0347d78716219c4cc8a2d110e025c05480a3000e4be44f88a6b0fae222a443c38d071e070c0e080ed0a2a0c9c09291ff0166114c0d448678ac20e441c685f5279e221c43384b1024a03b44bc876b0a45221e1c5839110b6230423e869d13f2221c4df45f58e42158404b80a90146220400392f90bea28cc4e289e10ed61b2c126865f0d8e0094a658a088beb0e2c2fa89bd13b61dac445c87b263a13da2fac38b071e17d2443c76b275922061c5838f12e225fc2fac76b0be921fe29a853714391d3e037860703ca1d3c2b681ad004e0e2c1c8838d071e297c5208a2924724fa4a16853d065e039c23f885910ca21cc2588e25039a01d46ac474f8ada06b4013838b07220e3c390887f243e4f3c299809710e621040f289d30e9e28a243fc56d035a0794189c02714820c4c500460780de009c2ac8799015a487c0e39239019e02bc194832701f2134c303899314be15a45208a01035a0c4a303c0e703ca181c3eec76b0fb9134e0e383270fca075420f813f09a6001a3f2c0bd0fc920a6a1583110fcb02ec01447dd872226140b889788c0f1584073838b07220e344cc8a4503f214d423f8a6b0fae216439186cb10ca1b0c36384b11432049418482e4814f04240e280af27fa0ca40538dfd000e00a419384f91c8a0752291c53f09990c4e390838b07220e3c29f869d0a450b462c78e288447001c97c406f804e01bc48c88e3044614d429c890d0d4e247a111c027123215842528391071a181c36194e7105224943f2891f0ed60e3c1c888670e42208c0d688e906fe15fc18e8313063221bc40c88c10d8621fc09293230446243415188fd10721f7448142238e6e1a4c09286c3099a23f436c89031a7e1e7416882ed04451f964148925004e24641c683910c0e1b0ca73878f110e15841b088810fca1642440c361004e24641c683910c0e1b0ca73886710b60e2c3b18a370d2611f4987890c9053009c48c838d0722181c36194e70f1e234c6f24607804e24641c8838d0c0e539c3c788d3105237944924829804e24641c683910c0e539c4338561071e20a448f8721104606b4732868511d1181e303891f1102222c49288298ede20a2445c02712321584391877b06c2156c1c58391071e4ec451b930f0d26243423e8859038e21cc2128e489103181c48f802712321d8c4148769124920a60138919290a20723f2c0271232114c35089068c0f009c48c876b0e4212943f289251102240c414812502b20dfc30348298e42009c48c856107220e3443f84b1025e20a2440c7e5124a1c84013891906fa181c40e812525f2249243fc391071e219c41181ad10534be44744607804e24642b08391071a0e3c258860710d606b43c888e90afe1d848ff8657016611323f2c02712320e2c1c8838d0d8e240c3f2890d099a23f41ae830710520494155886710b611fc23e80e70d264df2414c279004e2464172837b103b079447447e5804e24642b081e511d21f76013891911e20cfc23394f1120d0cfe188837b0aaa07548ff814b0a42061c19f866c862302f418847018e021112365c56107220e34a7386cb0f1e0c649f747d78ed61da4535479b948a1d94524406f83da01ba3a7c643082105ae2338fb080df01bc013895d148205ac53287e50b5919b602087ae82d7009c0b585ad83c6264a0b5c02702d61a9c52f42f38ad60dcc363812b0b5a0bcc13b936e82d7009c1518a010aaa05ac3b3874f14260dec06781130202119c0ea91ff062204c4269c521067d119e05e866c852f0934233416b804e28a401382a314020d544e9836d0ece0bf4344406f804e1f74037895d02d6009c2698a29052e297c3698a011a2e179e32189d289a7009c14b8a5f05aa0d743b389a314010a5e1b0855b08e648e416a829682d7009c037895d0fba11cc252816b09a614f429f87d682d7009c1c5816a80df1f7423984a5004e0e2c3cd806f02d713f4718406f8fba1e6c23984a5004e0e3427e8e5100de348429a838b07220e340b581770bce0aaa3cdc53509a715ac391838b07221e6a037c06f2a56134a3cdc79b0c0e216440e47dd83c6009c3ee81ed13251f7601388290fba) (ReplayFast.packedGroup 6 0xcdc0f284d38f32134a2c9c3370b1a079429190bf0bd2340c2c98a048bd30c644c2459389b2340c4fe805b12f1148e519897f143a016c26c8a22866f162c2c685850a721c841c58391071e029c2c9833710e621042058097279e148c68189be866f16342c580a7035a0cdc4e489db12e2136402d89ce83f30dfc0fc45938a72029c390838b07220e3c45f88c710e6211c205809713b6164c3ba8e488b274f3c0d6852312e213641bf942313fa1dd4086869d0be63aca291d3fd13910b0e1c583910d3a340c94f848280df000c03782c2866f07149fe833712e1134e50e897f096b07149fe833786520c9c05480a30e9d0b0e26f82c28633033c056855906310b0e1618a23015a0cdc0f2898c866f15643e781ed12260c6605780f909a50b0e2c58765014e273a116c98d09b22612037c06f0eca159429c872107220e3c11681c527fa37cc1938347012e1a4ca118737117e21cc0d680ad110108b600184e3045909ce083921d279e061c0a38083033d08b603780030eca0e3c2c5836d03ca2614116942880df000c274806e845b02cc1d189e282d315f423285550362075c8ff841f00ce0cdc1164081849a0092037c765000601bc483808111e2029e32186a2810301bc229890680df162c3b2881d06da0b54193838f0afa47fc47b80b30745000e03782730006164c04080a703da0c6416188f10632033c16189070eca05a2161c5e903ca033c29c8765096a0b0c0e044b5819e0d7425a89790a4626122f4c143284650a40768331064e17a218cc7650aca1c8c0738853009a218c3d185230d421c0442c8319035a23343a98877020e03e43cd897890ef197c47b48638aaa0404084886290a7039c42987a30aaa344c080811310c7079447485b18afa1f940eb85b1083d214e29c86a1109b216c44287dd88aa16423d1c90d03ca041407c89850f371f94a1440a78eca15940538a2308a621f44e740a7814e07b448940a783ca263485f89fd0a46029c51d45c5909a1642040c0810b2617140f6891e8b8b0204001859304e617149f587690aca1c8c1c58391071e1e8c3cd85370b22220c44288731086102431d93b10f4e04b43818e308f47114c3cdc1ed120d17169f482728103164c139806f03ca1e6c52993ab0b8a020451d479b8c0e26649d593eb130a25fc040c4570101181e0a1942328520cc419385e701da17a68fc80a90a2e03943f245e7820a03e43f24593800609cc0378027149e1e6c48c80270c0e297c3b38593145217d42f3888b27fa29022f3c027012e179c2f44607804e0e2c1c8838f27d248e49d593eb01ce025c5208a2909fe11fc42f88470c0d1e6e01387a314be1e6c4f587d7869e1d9c2e847a3804e48e4a1a81e31326028c2be80670186075a3cdc02705ee078c509942f13251e5601382fd05de24643748a128e030e441c7853f24be1a861c583910a7e11fa318d3b10e061e9a2d8c0a300cd12d62aa853903860b0e04b8880844312d445f400384e601bc0018221058616be52986d7004e297c3ba8513099b07944cc42c3804e1c841618a4f0922264c26685f5076306b4013838d071e1dd403689eb0cae15c405b83b1109e11322c9c0270f3242fc520852314010b0e3908391071a0e3c29c876b03ca0b0c2c9898d0eea4be428981370782195c2b184531cd2170a2c9c38d071e1dd403686570ac6114c38042c383ca1dac29c82c3092225fc266c4cd064e0b52266c77527fd124636b852c8587288c4c6816b0c6228ea110c06f04e6000c5358a59044228cc0138a650a721dac0f2899d0b2629242668a050586050c27981070921164ea178a1b13ea0d3c0138a650ed64fcc50289db05de107691093ac844301bc0138a6504e6000c53583f90442164c161c1ed1249088652482210d3a281485f82c312490536236814d01fe1e8a161c02710ed0886524802714ca14e41c5839108fa217446285c880071dec3ca93b10006194451940038f2a000c1308a2280070d849878a372762156c00186a12859020629b838b071e0204a60840a81030e2c1c8884510ba1072001c6a50bda16c41c580030b5e0e3436b806d034602043339189230244448c186c90f3e22dc8a490d9058608e4110479587f2009c1c58391071e5004353940500b21dec31d84ff0d261e5423e885f108e10242298a4f0d9629923caca3b14921b2e331806c84e701bc013895d12aa09cc3b1876912d21b5c28981e5125509ce013895d04e60794495806f12aa0c86013895d0aca0e341c781ed11c624e4a1480b30627197c27b8853089909ce4b482731256009c0f2895c84e701bc4aa802712ba07b402d88e2828b158c223406f804e05144ae81e5028a24ac139806f028a24ac1398969004e25743b487fd11aa13dc49c4273804e05144ae856107220e341c792f91f62049405984b110d61e4422a844680df05144958795004e257403789690e461da41b686cb06261b0c4a0814106120b9c10a892b128250ac05989390cbe182c19082728f2b0514013895d0a6a253429b89470a7255344b14607804610422f4c38b071e17a4a5d43138ad60e441c686c725a625420a2c60700de009c18993ab038a4ff419483270152028c3a781450bea28b429b8a5e8beb009c29c85431451051604b802707160e441c7814514be28a44c989d30e4206b42b6864310e62104208414583ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8261048e0c81171dbc0454321864e4ffa013c2172231000e00181eb004d0c4e126933a8073154c01c85a883bb49341e0807503b90bce38b86290d5a00da138c14f0e2e18a4138803685871b649df851f0586057496186630cc2015ca4c803685870a04949422d89e635ac19d86b30616015c36d871881171ca4218833b06be1acc28b85150c9a192404580a10662094c3a3866300ad074e00981a38c9a1924089c6db0da200da013c003004e08b451481130a82151c520954d14bd044e013811303a6000c0d18a6506da1c8c0d58391071e209446b87530cbe27aa116c0270006074c1c783910346299439181ab0a8a21cc3db88bf022621041168a5f275a274a116c0030a8a009c1c5838f0ef608b2089c1d3004e068c5328723000606ac1c58391071e1d8c3b38a5f022628a42a288730f6e2104116c22d14020cec31d89d3013a1042116c02713a6000c2a2802707160e3c04e92e908222904110c63b1f9d044e01381a314ca1d9c52f876303a61c8c00181ab07220e3caa685570ca2290498c85a90a82280434988730225074e01381a30ade2992089c8590225068e0138221149e068c52f800303a6078409289930afe0dfc8ff80b30ede15a41c8838d071e144c09b86c30cae165425c4221804e068c52f876f004e000c36b851303c2264a0e9c003004e078497c8992837f198428e41a38eea009c0df837f0afe1d0c3a086c30dae195c0d18a4e837f009c4c981e10005068e00185470e4206ac1c8838d071e15a443a81a30f2204946f4844c8347000c2a3872103560e441c6838f2ad5044e001838b072203cc241406f861209e41ae946e8007009c03781131482068c52784db0005068e03780270346074c48c41a3845a1d8c013806f022629040d18a5f0a7e1c840df8993035a0e441c782c31402088468142c3804e01bc4ae800309ae09ca116c02700de044c52081a314be14fc39081bf13260b0c48c8321004e01bc0898a410346297c29f81bf132606b400184d707220e3c2b9822d099222fc468834f0ece340c39b837914021a4c361830b0e310b0e037802703a706fc2d641a380de009c4ae93eb004e01bc0df8993035a044c520895d00060e2c1c8838d071e28a427f942d0586293c26e856d12320bcc53294590ede280451b93b103a61a9435788731c4a068c9618a13025e0bbc6ca8dff03164fa2179c02700de044c52081bf132613fc514895d045a1dec0e942c38ef6044c27f806f004e28a40df8993148225740e9822d14ca1b2c02c422d835a0e441c787230d99074e9d8863b146e1a4c1c58391071e210442c84110906025c07381c8837f009c0378113148225740df923914be14fc1a781d303861f3c0e0851514520c9c1ae91ff13a6280405986430d3a1e5439d88bf0fee27ac1b487d7049a3d241378a650ec634ca0e9c02700de25740df923914be044c520800301ce08b4193833306fe071c53285150a320cdc3b38a01020e044448c831309ba074c527809500cd08b6073802700de044c520895d037e48e452f853f045a0b0c500835d01fe04440e385150fca47fa116c02700de25740df923914be044c520800305e6136c52741bf804e01bc0898a41000606fc2738918837f009c037895d045a06fc073811314820e2c1c8921f14020edc3748a130762297c29f869d09064dd431743b1804e01bc4ae822d037e487c50083b70dd2284c13b879501ce025c089804514ca0ec401386e914260c4c09281432916293a189c31303ad0ede013806f12ba08b40df921f1402039c04b8113148215f42bf8a4f14ca0cdc52f83b1062650ac509895111a220141ccc3990c5d0ec6013806f148225741c58391071e1d8c51b93b10d2618ec3288a2909fe10441db8482866f14fc3b382c2845b009c037895d045a033c514422d80de009c4ae93e914be025c0898a4113a614fc013838b071e219a089c02700de25741c5838f0aaa08b452f81130386033c4e98097145217d443343138ade009c1c6838f01660c4c4f54113804e01bc089836913d5045609881d4822701bc013895d0212246408a8a4f022616b2190c3b114c9044e013806f12ba044c08085550b610bce01387630ece0b1c532411580de009c4ae81151402042448c81130202078c4c9832114ca0bcc50987e5067d0c862b48775004e0e441c68513244e1b0c509812b247a14a2116c02700de1a9c4ae416ba45a18ba037c0030b1a01ba053ca571dd101be0378003014e25a40f2892b064205aa053c0a700de000c0f2892b00b605ae26f8954814f01bc0f688e280df029c037800302d6291427284d9123e294c30384cc82d705ac053800327d650b443f9239012e1da42b2838b0b1608b43bd8e48845b1c8c1c58391071e21cc3058841081627820b5c0a7000605ac2718a4882d7000c03780a702d60cdc11684d38ede01b430c8058845b1dbca4281e504590cde3b793b107160e3491c84250b1a462a0b5ca6b148a13642d740a780de000c35384cd014e294c27084b5123d029e274891f038a0c9ca11406f800601bc19b80a703da249448684d91226124440e40a78b1a162c274892503ca23a40b588f1014e241a19bc06f0a721c840018391071e161419b8593117e21cc0d684d30a46138c2f444d38a720e3c1c88721000616140378593117e21cc0d6833708e6134a2c9c59308e6) (ReplayFast.packedGroup 6 0x240608887e491db14e4a5d40538ee206fc02985b50cc60362380c7751201186e4a8812b11d9167605992d88917030c8ff4419a58622d430d841883030364331848b0302015c2ce905f0e0207f2480c27906fa1b6470483070cc2198c13884fd11490cfe09586c7242d032602c85bf06c21ca41bd81b127d2037437a404186220cfc05d80c90cda010419480a9030e04c49ae450f849a143a47fc40708fd23f617f900e91f7229c77448f986be1acc19d830704f2481247bc2031c2123d634e94b891e7030c91c48f1aa322caa2e5c6930b96343a387cb07275a2c5a166c36f05990866388870f21c5077e10c81de91df1dd49df48eb91d630aa17cc349040651dc18d829a859b0be416648ed8d8e4e0a15ec2bd110523ae9d68c8a91d34e2c4a848e38cd219bc9d848e188a60842467c453018b1b1c06248bb92a213dc59f48b79f9e004c459c64d0c9201ea452c71d05ca49dc17148a386da0d9c660489b8ed21dac62d487190e218ba235c46b252522563b58b8291170e749b348878ed21dac5f74881965e4eb45b1487f86de085ca71487b816e009243cc0b30c3921c6438880890ef09dc9aa43b7a75a190c04e83b690e3211c68744c189824c82433c3770e46536230dc61b1b89218e5f893ad1805214e1ce8af6904b0d2c1a78c488b5f0bb42d7438f85ea0e3a1c6c01107190b5e16b91248fb3114c3ec47658ee21d92116c77b04591d4e26e89a28b770dcc2dd459786d6165a365c7750d950b0e3b882c28e9b0dfc3a643438be60d0a131c72304c5031626c80c48b7704ac2dd46f58d4e28ba376c0b3004918c61b4836718d518661b4836b175d16c61b4836d06d62ee22d2c36906da31fa236c26b07ef10ec134405386be014c39f4121812e04821c8c53b0a6e2d020e9c1250831037e3ba822a80bb14dc29a8ae6806313b40e98fce804707940f6839100622a44545802315321dac02e8a9b09ee234446093ad151101763ba822b09962a4c3b5836900ba2a3495b8f4880bb1dd4365806d0cc21b5c6b5805d006e0bb43148d4e80bb1dac20e8a88804707940f683f724722a6c04b8a890ed213dc12688d10fda008c9d24031872201740f6857d285e037c23684912a9216c45658acd1582158c0338abf05de09dc7a48ac508ca1554276814d0b4a02f405d8033006116c624881ed0722037c236942f0b622bbc56e806709ee2b4446c82ef106e133c55945b1892207b41c880df08da50bc03385b100ce50bc30c872d09ee234446093ad15620bbc5574619869e107494b8487157916c65718ad91606134617783490ba111b63b187690ed60b1c58140df8afa1ca406f439183da07ac2c1889314f629d41c88a830ed6124454284f711a223049d68a72872307b40f58583112650bc53c83690afa29ec1fb8a850ed20e4427b80b311b247fc0eb883706620c9c37a846d14e6133e1a5929688db0bb4177875314ed10761a7841c82d300fc06a414d8aaa15f40b480a9083d0256126943c80cf15f40a680950152028c3f2806703ad02562be814d0222223403387e50129037e2ad9239286a072405185b100ce037c236808f0c621e9c37684ce86af09ac9b3882b0ffd05e61ab81ab04ee05e21fbc7290ede15ec03682c7007a156c91c93e9286a12f41fb86188423378427b411186ba04440e041c98afa1ca49d8855b247250d404780df0b6102568ff8333012a107a025cd6b0d6e00da023c2110096011c0e442d7a5da21a416b84d0903b198401b47d98ac64d223cdc51525e11e369ee822725e61c5a152c001054a3c4c1199100854b08f478042998f1a0a9414c4317862e1e6c11c823f214d128625085af1e3a08ec88747a380021e8c11f8231223d1e8e8b1823522011e6e3ec90f28f2b14e429b8aec8c231a1c308478d854a3c0a1eec3e907ba3c823b2c6cb037e00da3a9c6b31fca51cc94544798d6e18a438f4189831211e22cbc36d06ce2f42223c56307e2114c22344cb89da11942bd86d70b2e1dd423c9225099518d633f8e2e8573050c2be82b887ef06d4a294043808601340cf40938c6a024c1fb460d860e183239dc73b1a251d3e28b92488c7318e401b473ba6c637ca37cc6c30dc116be2d784a085671bb437c82b28e1b507c3c3870d22fd1cb63968ae505de2b6a396c2f705fa3272018c0310a610f261e489ec812b146404a471988d6094a380c00f023e0722351c1470d451b6e29c853719cd1b3629a853717a51ab634e8bd2859b085c16646ab88ae4a12351c13d00511a862b184530fa9134e36b84d3269d18761bb83908b8b171468744bb8032003408f40dd803e037425d428d8fda0d241b4824d051a1e2230cc36128b21aac08f460b88b2385a2fac53f0a86335a205c39d081513fe1b684fe8a3b0da428e433982160ce22b6c8710ad917a636183528b5f090ca3645ad968a2d7c10b8b228b3b1cb4937459586da0dac5f445858b0a000a2c9c4f716f9000e001859c8433000c10c458580061e322b6c00310f114a600193068a4f18dc3af88ba8a47230439094bb252a141438d451d86ce31ba27fc369191913a632b8782899b0c048cf44b984f201ca241c4fb275d10c632f80808823190c9d683b7a5a2343a1d8c0b328410e4632f845326650e3e40787f706ce085c847438d830e3f7a1c5c551014a0e9c29341dd8c3a077219bc0b32851)) (q (ReplayFast.packedGroup 6 0xec6374942b0abe0ec20d0c4f927fa042409d81a088eb0bec7a4442797260bd45e6442181a20002205c08300510ebe0f08b7e86a7093434a42af90720d4c409865710621d043b184ce81f703ec0858028839b0ca417540db9e4a08f486140bf87e221d404cc8470959007e04c845f039a007c2bc802115862bb43c0936909e2176c2e78ae914f60ed405f83870ece2bbc1578fb125f20ecc36281dd0dfe02f406d879d22b2455c81183ab07b2030c0dd8f8a817f13c45748569076a15e42ed8ae708c6135c05f8aef09ee234446988c10f1e340c98684b1095e2b4456e81250d86206a05fc5790bb613c43c082af25f20ecc36281dd0f3a46dc8d583ab07b2462a00fca9103c229ec9cc8aef1566153c9b484f115d20ed41d783870ece2bb41b086f50f3e2b0c00f8019016e02fc92d8fda875f0ac456141cd8132117c0e6857900421a443c093690bb613c42d08533075e0e1c210842708ea102c56544758e421d9c5428abd15fa06ac321809d07e211443bf440b96062a0c57d87230ade197c0d583f1081510869b484f10af2117c2ed82af1f624be41d986c50d0a1bfc3ce83ab018e3d8a1d7c45f039a1a449b485790f02168429984f10bb6008423a83af155a2b2c32193ad25a2222a1d7c3f1075e1c842108a73157a2ad455b81ab09ee15bca66447588be1e049b484f1039a15e42ed8fb125f20ecc362879d0756031c44b44218c864eb445f88c7119a1fc427b9407013a2a121d7c36921422c0c5418abb0ade197c27b81ab049a009446a88d901661ff441b88c304d6133c1bd826315c5077e321871b275907369b484f109ea07340ef83af10f611d42b7836d0e4611441f8865f123e29bc54a8a9303561514205c7b101ad0ebe22883f126d213d4278845f272e0ecc3b984750a66108420587210c860ebc5378a95152606ac04e877f8ad24a421d7c1e1016e347453f41cda6d213d4278845f0f02153c9cc85a10abe149c48e8385070e0734391876707e2114442981ad0efe247c565854f09ea117c1b083af1589247e32f80b70f591dfe3bf8aba90a72a645498361075f0e743cf914a839b2a6c57e8853076a11448bf91f1075e073248ed39926d213d43c0845f123a247c2289191073a2b1248fc36d09ea0fc4228865f23224c9c1ce80b71525247642984512321077e0ef8a8891172b14228888a839b41ec0e68fe2923721543f94919a6224eb243dc5e515351d3632193ad013a1c6e69788c68d2b1f8c9e988be8c5b4a5c41687f7101e1d322f4c56927e917960f08a8488eb2a2c0f08a7488432a3c0f08a7888172a640f08a82871f14f41f8845108150ac62b9824d0cbe21ea107d40728b6133a0efc1e114e5035e2b483f108a2246a04cc20f15fe2bac55c82b11592190c1a7854301322c043b384aa813309341b48643069e150c7d892f9016602f405d812507e21dd409b85130cae1b0c13787f90ff61fb4460862d1026501c12d94bb19f6025c04e809b01320e1c2f28a810cda523c16e8af315c2035c34a81de85632bac1078aff15722a5c1b585e90ec61d9c580865915c20e1c4498643069e1c84564824d1552085c9aa827504ee2b5c158865726c221fc3ff83f10ae202dc424844d0cd219ac8998fd5018e0f5478342b185462bcc1ae8ac9152e0dac32c8ae11552085c1268643069e01b46be8159071e1fac45f940704b633ec04b82010d2604440e382b10a2a1d1c3df86ff20da41ac210847520d10e3e05b838e8cb306b432187210cb208ac3fc8ac90e0223041268ad70e3633ea2f4c20f15fe2bac55c85e9041e2bfc5758ab90c86150c1a78739119620dc54b836b071222fc3fb8fc10cb33824564865727b117a658084a9159112ae0348738841f24641c383850ec62bac107891e888b06ac97484630cb1083e55c834b1592093448e8a810356151404e844515c217a4580872309562b5c1af86bf0d660cec579863b0c9a501c2d587f304ea1e4c0de80e7056e083c52b8aa90056003410b82271ef211ec7c044ab813a06ac13b8179095616aa2f4c08b1f624be409b851315ae02cc09286570bd1111655c809d058623e4a178b0115ae2be432f856f088a1edc3f592e9280e12ae1108af2888b0fc41618b010e4615140d588cd248a21cc3aa84ab08a2111248ecab924724fa49d88a371d3a025c073863b123a4ea4a03491f92320e1c3b18ab9112648e49f493b1146e025c073863b1d3a247440487f1280e2b2248ecad70d262ae41a582a104062aa20c4c6570311246655c8aeb15921dec48e8ae112322c0427b865f11aa1ff443f8aa8923309340458ad705de133c416882f0fee203c3f68918923b2ae4126836906960b0c47c8b0115ae1c8c2b784f70cbe23640128837016e4a5c54b80c91502151404e828a92331d3444993b1122f48e431d80972749245632f82772565244e00781fc922329c417d8a76921f29e417a8a708eff1dfca0b8a3700364d5c9f48ab50d2615d426b80e70a7a0fc455b846324c524361ae8d2301fe242e0c381c6921321b43ff490788a234723b0d4c5105d0f7e1778a78844b463c8e083df1e75060636b822480a74ec4326855b037e0d840d8872b06fa014c0c042b38ed632920fac35d0e560dfc2bf92f926463ec469f879d040a07d40aa8091026e0acc3b04905825604a45e44903a5f20c447d8814b030e) (q (ReplayFast.packedGroup 6 0xa442a98fcf261e13e435893c1064e12747b9851f091506be32f86e281eb02740d5824d06920da43988cd304ee0bbc07a876d11ba4abc0d781790b56088467741af813a09343928c1f042e080c12c87ef0fe61f9c4038793048e52ac97485d90d3d03d61268349099e20bc3f68322813709341a4836907321c8c25384030ec617445b08959162a09dc1778dcb0dee1fac40181ef0f961eac30487890a2206bc36494ab04b20a6c12d8693013618ec31f84050d76190407a85a9064e1a6428a852923fe196c059850a8d93080c5924609849a0da43fc881123d917461a482870ab60d848fc9239280a039c04b869328f60b4c3bf457385a618ba201c24d06920da42018b61162a0bbc6e584cf0bb620b45bc87f71cbe50a2201c2870805129e1cc82870e52072c1c083fb0362156c1b091f924725004a0280f9011a3aa21fdc723049a0d245b0827705de0fea201c55b06c247e491c9401280a039c04b863b0d2651ec9ce43fb9b964d521ccc3491702334c2ad836123f248e417780e7012e0e64169c24d101220143f8882f04be0b4c26742af803e026415783fb080630dc24bc77b11f1100e0d58369049a100c39181e10ef623e41fe8bc319521ba4a17942b0abe32b405984630cbe482c24b444d87622f0a201ccb504f20c140f085d117d90fee1b483fb18b207845d286e9285e50ac2af8c530166197c2018c4f0ef60ff2201c3f10e4615140d580f308c617a441187b710b2234442792e10eaa11242268403094e11fa1fdc34d0a8a06ac1b4824d013a07841fd872305160a343fc882f099e1d8c18483fd0ae64ba43db87bd103e1fc413a825904062e4c2e8c37b00e515ce5ef942b01664f92146c34d03561ee414681bc87f7093404e834d0ef60ff467792e90f7a1fc4191d45f04b10abe00f8099064615cc12682af07f62e045aa8b1504f20c140a0942b06f60b9405986f887f7156c9f68361286a47e41fd8bc28ae72cdc5d2855b06c250d48fc83fb81f220a2157c369013209341578b81162a1ba4a15855f01660fc432f86c88647007c04c83fb06460ffe59b93ed186d0c8e00f83ff17022d5419188f887ff156c9f6836123f248e465a813b065e0c8c2b943fb86920fec62c8b370ab60d848fc923902760cbc5fa82fb07fe15ce9d886490c9a062602c830903110ffe3b185d087f70abc2eb8b8106460ac41fe838707f50ff61848fcf116652021fdc28717020c8c5bc8b2504060c242b98723049a0d240d6836916e614f4231860907f619c432f90b487f700041ff82591ece1fac43983fd07f642cc21290a887ff0ffc2584609861249e452b91f5298649a40ce8329064e4f5c7b144b18002101485943ff8c764f0412d93c700021fc41ff81ce86471d8c15842af8bae156c1b091f924720cbc041813b012e039c9d583490ef64ec451b863b0d26501c3f7880710ba0abc1508203183214f460d84630902135c25842af8c9a19241768059031301eca6a4099858602646168831069606245a38c710ee207845da92f90a260494361881b03fe320a0c4cc710ee2156c9d593ed06c247e451b9239190652f463280e70d26025c13b818881330b0c6a487710132310c1578b3703c22e9402d8fb125f2144c09b8c5301660494361865707e215a40ff8c4f08c618242a281ab1072204440a88230ffa0c8c1374609811630da157c7710ab64eac9f6836123f228dc91c8c4f186e039c3498097069209dc1778189853e2024423838e813302641618d49049a0624157860903c21dc40458bc300b63ec409b83f1195a02cc32b85690d93114496c460981162d52157c24d06961dc4304809d070e07840ff86c9055e2f7c97487bd0fe20964373c20317251b265e68cc51f6204dc97480b30cae1b9a157c57f1f624be41bf85130166049436182ae8c131dc45b08609162a3ec497c8513026e197605981250d86195c41c9345257118265b082ef04ee09341a587490e621db446d83f10ae202dc9828dcb04d24d543fd87ff0e4a204c3e48849059e0744364865d0c1211320c4cd49037e1dc42ad804527da0d849d891f9146e48e431d864d01ce1a4c04b947b280e1fac3f787c30fee201c4298bc3193202dc0e892b9031232b2429c34b0eff18bc1508203181902663b882c301321dfc5da8c71185a011497c8513168e049436181ff1906206c418c08b18c9206e41c921525d11dfe0458771058602643bf8e8310362f0c64c947b0c59206e3b882c301321dfc741881b174a1ec4621481b9036151404e8831105e51ec2674831835609343dc87ed037a096414682031aa2030c7d88b9290372c545b087b185de18b23bfc55b008a4fb41b093b123f228dc91c8ba5179a2f0c31d80e70d26025c177939c81330b0c04c877f03c22d1a3bfcc2d0ee2156c9f68361276247e451b81c7297a3194107c63b01ce1a4c04b939c81330b0c04c820f01161dce0f08b54841f0b0c6a480991d0606b40e58771050e07841ca8b61049a0bbc13b9297105a207c2d38217040637e47268dd681331dc491c93e927564fb49d88a37012e039c31d869328f602641078c3681334e746218c4f0c5e0fc404c88088e370d3c17785232a591bb69fe8cd88d8b1ba4a15855f0dd91a561018ca288c31fe423088b08967136c43684b2861f523418785db86da483a25cc37b097112c6184813b0349) (ReplayFast.packedGroup 6 0xfee3bd85d90b7e155c9f586510b521a4c2e8947b06da1c8c1fd863f29a60d4412681e10b4e2f3410194ac87f72c541fd8b468ba316fc3bd86510e8a0c9c19493eb0bb2047c22e848b28ae0c242e886090c7f07845da460988ba122c2d3820305f60c740f08bdf01e6197c80790b528f219ac47d45d186122c545a386c9164a093417d80b70cbe1b847dd90b50d863a9a2dfc6090b7d068e08f85d10345182608f817902c2026401745d98bb24fac2fb81bf8aae1dec32885a90d4a1d141938653037e02849c280368bef2fb40f08b808bb316ec16185bf823e058404c8c7b0ba200ba2ddc11f02c214a604c8ce48917084ca6f40fd84fe03f49ae431da3ea26b2123c327026b385c21581350e8507261238c7a823f047c294811f0392122c56b41c98392047c18e829f04ee0bbc2dd81e70b7e00c40ff8b7917024ad432f8b468b7f2d1c5b985bb294e04743bd82ef06ce0d4412685bf17020c348168d7501ea2c922dfc77b09221e0c2898fb125f22de432b86c3016604942b492b91212485a2ddc77b04ee0d9c1a8801f1502155c32886532a9a06ac2d4810d15e62b243498b0101e60934317872329250a7e57081e716c100e63b881bf0a2604dc30b80388393047c44941138c92193402b811308d5047e18e877b27d65014353801f0d26047c61b8c43188e313c1a482fd04ee03c429e829f10162154a5c8c53039208760f18ba4823f501434994010c764fac00f86a70ef60c7408f804503924fa491c80e7012e08746328ca3195232b4a03853d1236502a10ec35105fa08742df862f10060b4c40785bb191116fe6388cc5197a332ca03853d123652e210ec351192215cc669411fa8021924353940506c206c418e8729043a0e049f4816501ba0d14489811e843b501402c94010c9217b43bd80a10d96198c10e8d7d11e619e4186947b20e641dc21d8fb48aa7078c5e1454588a22daa268c1e3003d0c76268831d0a532ae424ec1e7166d0c762688893285e0b0c3bd8529093a079c5a38b5517022c945bc856f04060c745b585570ca61944aa6820d0b5204745b994a709ba403c3859014863b0b0c5c0865f16aa2c941018723049a0ddc741831d1f9e18eca3b924701ad0c761f88b55164a080c126811d16e6529c29e846309ba0c7414d8785100636246b787f7258247d495c80b30ce2035218ec4630a7a0fc418e81cf0bd21fc442c825911fe096a294ce830ef6007c56b8ac916022a045548af90aae194c328845d2a9a0ddc39181ab05f6080c32f85a9041a000457986930a8203cc285c2a110061fdc2f48435257113469f5940501924fa491c801f0d26039c04b81e317262ed45d28bc30602080c1a582d30541129e17e8c00893f02dc5fc449d85fa122e0f38b5488c30ed46294445814a097a029c77100a510be1bb93e68807197c43f43ff849a2e4c6008399035a02dc1a890de8733300413b8c0c869b32446698217183d04561bd8114866f4cdc46a43238ade197c39188cd0fee50ec40f42b984ea49aa157c213278210ba146c389252e0db4648425f885610b41d383f5005109760e893bd2571062617b85da808f0d842ad93b5008d02fe15c9428813751e41134099803e026404d8c91185a1c8c0c48c710ef6068c5a381ab0a8a02741238c65067608b435f863b191202fc641424798e230b40d18b47069609dc17782470062320c97480f30f76201c14d820317f1091e6388c2d03462d1c6488723191215ac2228c831f9e1ac431d83f109f230b45a3809d0a8a31c45fc820305e2097407387f3093e20aca3541a3985a156c1b091f924724fb4a0080e7012e319431d82f117f1062600f8189092e31920c4c723185a1dec1fe8c8302f22d1c0f08bb50dd250bc2af8445191105e62ad836123f248e402c813b065e16d42df81888137007c04c82af013605e40d18c43186e0d7c3bd830b045a4c3c6298c4f2a2e1b1c1ce824705ea2fd2123cc43051a085c5fa41a3803e0abc04d81a3069a15140d5809902f21c8c1b4824d013a1dec123830b067618ec12f85ab0fe609d43c985f71fc9091e04c81790346091c2a281ab06d207845e18337064632b219bc24d0e4650a405983f10ade197c37092b90d861182191cc010cbe0a4643f9203298d091e04e854503561c8c64c835f0ef60cec116930f0c76332c66280bf8ad6118c05f41a387fe068c04c8179048e2d541af877b061608b46e5930f16f22dcca8b86c7073a0a3417a8b24851b454c145d3dd21f9091e91c93ed012e500431d8c01280e197c3f582218fee21fa0d1cb6127da32620bccc59196a0d7c9f68b81013a1dec19d930f0c7633bca0387f310560e3a04dc2af003e026404d808d98b2310c0468b3705de09dc2688179189e00c4629865f25662fd20bccc4303c22e943bd82ef04ee03cc5fa8179100618bc349822118a613cca118143064e1cfc35d81a30e9d088632f92b282f3085c3fb880f269a1d2c363826d066e314a07ac2770e464cec192874b10264d32046cc4305de09dc62c87290362156c1b091f924725004a02808d02ca2fd41a2865f07024acc3038c5281370d241578369003e0264126809b0356151404e81e101ea1c8c146828b105e133c3b1822104ee05e42d586090c76085c7e78c18844302742a281ab050e2f34606820304b21fac3f9881f0f264ba40de8cc501ce)))) (q (q (ReplayFast.packedGroup 6 0x2faa1b2c55303c606563738ba4825b3cf48e483e923850016096866b24d219ec33e8005032a189c704806d28f608a496b83fb075e031c00583fd04060d921fec1c906ae3f721fdcc131726303460d849f07e2241a1d7c2a52aaa0bac1ab82571eee08cc75d435788a2311a175ceeb079e42aa096c005032a0234096867f0ce2032c06982eb0426083410585b5001a4964704947b1ec50c5e1ea90aa85d73824036947b06e63ba497693dd1ec61e3438e4289811a2f5c0ae84d0825b0bac0028195025a031c04687750d02195c33187e1062e30745fa8c0118262e4c5fc872106aa190c0d6836b093e093486f8fe105123f1a18bc08d062e0d5c6598c37194631945e18643070e02dc7f0435785f61e8c34781c904060ef48644343a1920002096c005032a02343ba868101aa3d5c7748c1d17ea304c32184512abd001609680050ce2382219ac24d0fc50bae10591f5039b003c006852e838732cc61b8ca3083a31920aecce3005e18647a486ec800b04b41be83090eea1b64704801f0456057400287e11152070c0e38cff039905ce10181c8800b03547ab88a90386071c19482eb024600120afc001280610147b28f7104763ae2096c30d02be19ac3318671025a020c8fa80c70336063c92c829f0bc62e943738bc2825b023406a812d0416003c69d412d8126198c32b87750e5605cc27993ff0dae15ec2658327066a1c5409690970a1904b61a1812d038215720b9c0b321ee05cc1ab8365994611441cf435786ae311c671831397ae20946098c7b197a1c840d6831286af0d5c19f8b9317f235342b8824d08a250f21abcba51886314c230812f08a2420a19fc20308a200020afc1950eea0c34176808d00da06bc227867d0196034c1cf833f0402082c93c8011001a057c0cf84f90dfe0fec3ad90a129a60e54017836506ae0ebc32181e117d50d5e1ab8b7e875f07842068bde86af1c845a38b6116e6093413b869d27a10cfe036837306ae4bb411482270f7e492c2da800d0a2a0c9c1d681c7072a00bc101833f218a43b41e390cc86e730745fa8c131726303460d83730c86127c09791f11f6d0e7e6518c65178632641cf8cac86e730745fa8c131726306c321849f25f90d5e1ab806d27fa0fec87183730406500c1d7864319b2136c66f43af97d6323c72d80b71f710dce62984db189d0d5e1ca802f0406500c19fc643075e2faa0d7c7750d021c2437e86270c521d6c3a383310666147c29082530c71065604681af288a19a433b833f032a0584704830c867f046c434875a832b007c33b86730cf219a49e081af067e06541ab81c30382145433a433f811a19a433b801f00da06bc18486730cf2511406a8373067e0fee37f8199097e1d6a1b9d3c106af169c1ca802f08a200045238203013a2d5219fd0f705224a3c0cf429f91220002148d2d70a1906be04694450cd219cc33b93c1035e007c704806d1f8208a40ac8d7d20ce417483a823503c62e4a0e4cba5016e30b20d7c08d278219cc33c9445035e07ec11493fd0522169a0d7c1c9011a19a4a228e0904520a7c193808d038215740d7429f811a51143348e09045219dc0e487410a2a06be04693c10ce619e40e181af05231e8c228802e8393023433b8669113e19cca22872b039204241b181fb09f21c7438f8687227e12540a78489043618cc2988757068907269e0808d288a0a443ad81c90bda1bc430841c9811a382438f947b045235340e44291a78251141b2837d023651ec0e4871f0bda18420e4c0e709ae065c7748c1d17ea30046098bf918320e64390869d06b2150c28741af983a2fd46008c13164a4f2c60c416d81863ec20b2c4f719a50396a14921d0fc9026600385170a2a07640eb8331017a1f940b680e4811b0234748809902ca023474e849c82cb02640468e9d02ca079c5b541658132079c0b241a38ad60cfa0b2c1650132068c1b9877b011a4c64299833b0c760d7c9878e9d16e62d1c1268ddb073a151432f8356834705840468e9d092e0a7a04cc1650ef602341af930f092e007c11681a306e615bc04c8cd919be4c7c63d41a3813232f20b2c08d01163a745c081e7011a022c294411f82ca427204dc24d122d023608f877b013630dc0d193eb0e8a06fc6168329064e0e5415c808c8347047c04d81610132311a04dc77b023e026c0d193eb0e8a06fc5aa8c6506520c9c65a8c010cbe07845e19423057232b41488c988347047c0b080991945026e3bd811f02c20d4404d93ab006207fcaa683fd0b760724126809916d6337c65e81ab035d03ce1a8824d035d026e3bd811f07f6068c2ab93eb0ca211743a281bf0b520ca419386930916508c15c947b06a2352404d87230a1631c45a38c8317f2322413b81ab0a8203cc101829b0002200c46685e90866531a285c72306a209342df81ab0a1609dc19293d1100e080c31780f31831142e0d5872306a233146068ccb0a8203cc101865f0a1600022dfcb61164a24545bc409b86a2334c6488cef1702307c1a68277049a06ac079820327a235c404d8dac85730c2403941a3823e0fec1a8816101320ae465e81a316d606ac2df85bb03920d9c1778351049a219c417929701ea304a2dfc3670ef61e0c2898fb125f2197463d42b9823e058404c8179061250ac0a0837b1b762dac63d85a5016616ec0d5824d0cbe1b8439182b921bd) (ReplayFast.packedGroup 6 0x4b1c1c488330fd247d403e820304960914301808d05da02e41018001071220bc40287ed0612007c02f83e301d21c448728f6f080a1252074c7df0929017e0f982030c7619dc17c825b1f9a03bc074831b04a2093c1d7805f0b0a0a72060c08d05da070c05c94e5258e0e2441987e9105e230441688cd00fa0c341968203048a396c9d6815c80130bb4002808d001219f433d92690182070c05c94e5258e0e244168833119a1fa40cc92690c460bb43898627045204f44a48203185a310c10b824907ca44c209ec0011dfa0f9487540c185da0a92004c00501820b6c09e800883330c2400f807f29a20cb209ec08d05da02e410a808d0612007c17681c329ca4b1c1c4882d106623343f4832d040601fc122400985b60304976800904524d8411385b5001a04f433f83ad079104f634087110a350306004800505b6030409e8213041a082c2da85b7001a07c404682ed01720c2400f86010e2201fc0cc8460827b030404682ed05b602e40e18009000a07f4148867f0612007c04681c329ca4b1c1c4882d105e2334460832d011a080c000813d0626338a09ed3ad0929030616d8009000a023409e8213041a082c2da800d018207c633f92590791030610592cb2582084c17681c3112e1c443e681990182338c4518f4919b104f604682ed05b602e4004800503fa19fc04682ed03fa1c14186816103860864148808d0386165c9638389105a233409e81f10bc208cc1018195051e315c6238c4318b24f541bc948d1e9218f434b86050ada13aa09ec00107ca04f2196cc2d09ee3162189c40506250b6e1768005054b02341388309003e0a1600783ae84e351fc9628597258e08d413887210ece0a92138ccf917d6323c1388cd08317093407a4009800a023433b8679288a002414292ed115600340c58fc9112d062e9e0808d258a51fc184818b003d0a16004808d278219e433b82ed000a07f49628309003e51fc1428235040601fc0008ef507c60f648718eed09da44a2142c08d000a0bb433b93c103fa51fc0048309003e4b1433c9445046a062c101807f249a000477a800d07b23f24776418b846a080c03f80011dea0f34777413d87c63bd2021c3291ed5003e0f1945c801302342e393c1288a19e433b863b05da00141c0830d045207f496280090086062c0c990e3001e04f41428199084617bc1d480d50f5e19541dc83630e5e0d12007c08d001d010e046800505da19dc9e09445045207f4962830d0cf20b6c27990e30332010c7e442db811a001417686772782511411481fd061a19e400742a5996a32445f68cd3069a093443b4271849a06b407a4235a8ce315a10dd3fb065a31920fec7db017330745fa8c13083a2fe2007c5810b8e511437593c10c764b1400492d7001e13e4894870d07260d5c101947e801f02e438a850d0bda086c1a04005800a038400741ef82e604ec6e285b5041904b6048946481c3031c7d8400f800a060c09f852d0c6a05b497c812d05be02340f7823501c20b7c2bf837f03661cac04680a71dd2083410592790b6e003c0fe834506c61ebc1e0850d1ec6130ca3d86e909f907be0b98c1d17ea2fe43908359049a0da43ba8491244e1e0ca3d83990cae077470a916522b610e486f413f8cd219dc09b412d800a4be429680e105be18d41bf81cb03661cac3a4808d05b61bfc186877509221e0c37e86d50de6058409f924d0cc219a47d88d37068a0d8c0dc812d0a1a084c0f78235983a2fd43218c1283df1f6c0f787d111be1db4399829f046708cc11a82411e1508ce89a82331e9d04b6138812d182509c62ee840d04260662121c24304e208fc118913284e343b411c90a2848745bc8598235220d05ce24481730472090c7834173a26608dc7a5413b827605cc11e823f1e9505ce78c824122dd04ee85990ed04863bda00bcee91d8a4bb40b98342800b005c00292c1019a0344061808d0eea04ec339866b0c4e3824036947b04520dcc15292d707fa114434a82ea82771dd400b8005258203340688097011a0d9434086610cc60e7c36c82710e2e04ec97688a7001a54dc7b18387112d04ee36c8775011a3ba41738c1d17ea304c5c9836b0b4e04ec0f18658873f195c9b08ee9183a2fd45c98bf906d61c841ff43658c7619a4a228e0904523ba460e8bf518022e4c5fc836b07321c841aa81ad27910c4e1a882030c86323c267945b276d0a46a018203032a315c623854306aa0dac9b84017800a4b0406680d1011a005c00f830d1c1219ac33483af092a0d9400082910c860872148d0ed07ce3bda00bc775000a033406880c3011a0c2400b81af0cae19ac3318291188e338c1898ca285230a441eb84510e1a4b5c27981992a450a46148830926c24b0436b86f30dfe4b5c1b9817f053e11441cf8d4704061ccc62b429185220f5c09684f325ae127a1ebc049075a18dc2f984f90e290a4637f812d88a204b200bc08d000a034406683090eea18ec3348673288a005c6238ce319462f5c4128c1318f6186465e8721035a080c112c24d04ee4f1a0ccc19907ba08920ccc3d707c60f94792401780da12743a3875b0a2a0c9c00b81c523f210940cc8290802f005c9268423093f1144386449d8dfe108c148449583c62f5a244d16f1e3208ec88343d19e7653e41e88f2c88c3551479c440d9e86476c11d912a87f70c0425343af83c6)) (q (ReplayFast.packedGroup 6 0x2e466886690c9e0362060c00502361d8c060813b02e60da40c7821c82e7078c5da413b800a046c3b181730017002c5da411b88ba4be4070852d027e060c0f7886909161772060c763000a1174060836902e6122c0c78ab902363824184866b04861f8409d411b9886085c0cc81af0d02441c313811b249506663359361039217740638fd4831f001422e848b06aa1c84101824d1b92000485993c704ee063c115831d035e19ac10c418f800a117424590b3061a02e45e641738ec60014334864f0c960574050875b064e0b541ca415d800a193c334864b01b20da4101824d02ba0b5419380a10eb505761aa872129a64f1c13b8bcd03c22d82060c00508ba30b45648bb50406002c24580b88017192c00540b988ba000485981af0cd6198c10c80c7077a066c0c785e2801719a432780a10eb60c9c0f082d5168d0026291882e800b001400480b9001619ec335817302ba030461b8c2d18b20bec32f917a82e7001400480b9001649a433e808d28fe08d419f941c817302345fa92c518022fe460f80b905fa0934a3d83b1003d002e002808d0016030462b8c37185a31641aa815f85f603a6243828c818300240e58005011a03046328cb503860934a3d83fb089a007a060c08d000a0bec1a8828d105e2304060882d119a057c1a8808d05f60a3441788c101d203020aec08d05da4b1c146882d119a0cb4176808d258e0a3441788c1105a2334060815d02bf13dc672415d905e2304074c82d119a02349d684f719f1030664793ad18f5002e002808d28fe0bec0468005283a51fc11a83510ec60574005821327824b0410692cb041647d491785b50e2e00340b9864319f2323c12681fd0dbe07c2005c15d011a0014a0e947f046a0d4410180091b6203043218cf9191e0ddc12680f519a203a406380d3001503060ae808d000a507411a947f0406002485986690cf251140cc80c103e6007a060c009000a0234a1580c7018105760468005283a51fc11a83510012057410993c125820834965820b24f247d491785b50b6e00340af864319f2323c12681fd0612007c332865f24b201fc79a8f4d078e3ca20fecc8f06ee334472d80f51a82101c6ef415f811a5074a3f82350406057c184801f24b201fc7998f4b078e3c9a0afc08d28fe0c3406d949d1be237d47bf901f222a44f4077809d08f61d9c5bf93fd19d90576046941d046a080c0fe864319f2323c0ae830902be007c33880d30cbe01fc77c415d991e093467c837706a2080c668815d01ea21a49b08dd30e96373a0fec1fd011a08d4101822502be034c103415f83fa023411a820302be031c005d42f001508961018dcd1b9252740c580ef10d24d8420a874b21e9081e77b90ed0bba0f5497690cc82bf080c046876300021a0432b82070612007c10c837b040600041a8808d283a190c2028cf9191e4edc1bb87eb03ce1fdc5bf94e325720854059831102be07540a58186843317749768f57219a10e47e34207a6c217740aec35104065274a0e80db0c8636a40ae8cf883fb023411a82030c7619a4a2281990612007c046941d03e70d4404681f319f2323c391824d04b61fd40f3942f16fe15bc67980410cbe33b46e78daa83e71d9c0f38b81008250bc6778d1719e90666114818b86a2080ca4e80db1b5a36a4077876702bb323c0c58cd081df0d44648822519a5036e1a687671cb50026002808d01b619ec3399269001230745fa92c51802304c5c98bf906d602e43908355275a190c0d6824d117e4f4c87c400981b649a433586730cf619f4004808d01de05741fd81f3003e08c411e8199019a227404192712aa2449c88b8f830802095c62341998d063cfc7ad82a708763b2a0aec1c322ee42ec8b38203188e226420086291a864552077c0db24d219cc33e8009000a0234a3f823500be080c17d800101de0334063800b1ece175c2588495003d03be77582eb00fe0f6c1f292ed003e42a414c84f90eb1036e04680ef01b630745fa8c0118262e4c5fc836b03fa02e206dc0db02ba0bec61b415d81b603bc00282fb18ca2f0c1588cb481b7036c06980cd23ea03bc0048005011a070ca7292c7071220b4466815d21763d9c33b84b10511036e0778009011a06641fd801f01b630745fa8c0118262e4c5fc836b03fb1c841aa93ad035a0d4a06dc1f3040208fc11e86c11ea24bb433b813b0cfe08f411f8f311ea2080479d83c30796036c7a0870309f23d3c31b82951d7e095c61b41f385f632cc61b8ca3066a31920ccc0ef0012001404681c3017253949638389105a23340ae81990cfe128491790ba8333002400280ef011a070c05c94e5258e0e2441688cd02ba04f4109820d041649e42da8199011a02e400681f3003e01fc7898f1707b23c3a0f9c5d703e349347b14199801a00449bd801f25ba081a0aec203065904f677492ed21760004855866f086e42d2077c009000a02343b192c528fe08d4101805f05f603bc8fa80c701a6002c0008fbb0dbe432438e92ed098103be046800528fe4b1411a8203001203a4109820d041616d400692591ec503a677490b11dd64bb418b40c1a8fe4b1411a82030ec6175c03e82132782082c340800d218e3d8a03ed0b11dd60f9c000405fa8f609c2004c2ed000a023416d94e5258e0e2441688cd065a001400480cd018e034c16d80c1011a0bb40e180b929ca) (q (ReplayFast.packedGroup 6 0xd6c128824f006a000c3d2809e802f0bec005800f011a4b1c146882d119a0cb417d800b29ca003c7a4808d258e0a34416800508ba080c00b848b000202243fb88cd049a059410b83f710fd0226146882f100a32445da8c71190609dc18794ab0aa2017e14d91fd1911005e7a4800b011a4b1c146882f1182001431d86772782148c1ad90bb049a2d1c18687991905003e17d800b011a1d8c11a805f0406003c5f580890cd6005c35e81e315fd005e002845d011a002c02f8cf9002e122c18e818f00fb0c2403e4089800a1174046800b00be33e400b848b00021d8c340828515fe175c184831d1dd60bac85c83e525da1bec14c40178cd24f0404490b90612063a007c08d001608d4101805f0ec60bec3b380a1002e1af4007401785f60234005805f046a080c3b38bed002e1d8c002845d01421a0432b8c91049a5394963831d015608547ab826b0ff21fb49fc93b681570bec046800b046a080c050805f0ece2fb400b800508ba122c18e8ee90612003e0078b008143001422e808d0016017c3b38bed002e122c0008627050a2c042eb8309063a42cc77582eb0e660f6c1f292ed249a42dc85492f30531005e005800508ba19cc9e081e31602175c184831d00f9002e002845d011a002c6598c0101424be40b680e10a5a04fc0c1811b002e0b7c215848b0e66029c37980c081431dd4002800b18ca2f0c05b8c3708ba02ac050813b049a0da4600947b1932133c10b8db6814330dc632824d06d2028460040ab80162f0c61b8c65049a0da4600800508ba0284055813b91de385c0568772815700140058c0118ca0da461b824d17860284a3d8c99015604ec32b887f0ffe078405b87c916aa074416a8321195904ee6328c011932085c61b808d1966001422e8681035e01b43138cad045204bc883910120ce1ccc12b953522163ddc87f8707019a0f3c1e58f02815731946008c99042e001422e8369186e09345e1808d1966028424580ab0cc2198c9b090a303c21ccc5aa90a5015a091c16a40ab8d0206bc3138229213102863348e0900da32646568217016e3bfc0e8400b800a028400581728143002c5fc808d183a1c845fa80ab000a2e4c0d680a1027602e61b4947b0732087c26740a18016001433b80a0801702ac002800b002f117497c80e10a5a04fc0c182df09161dd43ed400b8eea001422e800b011a005c64792c718ae080c17d80ab099e20bc3f693b7012e385c47780b8802f1dd400b40d9885649b41d283f2802f002c17d80ab000a036400b8c2d174a0da40f18f4915720e543cc8c4e802f08ac1be800508ba122c17d808d258e080c85d831d002e133c41787ed276e025c70b87430e820b6433587da802f0bec5da81e3002e2b2206cc00b05f602ac0028d491e9202e41018195189e078c55c8799072902e6002845d091642ec18681af0cd6198c9b087db077a066c14f400b85f6023496380ab000a18ec33486770c9e192c06c8d49071220bc3f6800b18ae23dc647400b85f602ac04692c7000a193c33b86690c9603646a48389105e230431d8f4906b6002c0ae8ba5189e2cdc0f187991571002e33b800a815700143b180ab02e6028405c813b28f505ce22e92f902da14b409f948f09220434092842b0d86303460d83a5107215a460c881708c612ca05cc0ab011a30745fc83690e422fd412683510ec600145c981ad014204ec1cc80b9064a1ccc2d38807107e52fa09dc45d11de385c05685a6817300143b180ab011a30740508b93035a2fe41b4872117ea09341a8845d073216ac2d3809705aa385c1ff832725550286334864f0c9602843ad832705aa169a055c2fb000a117405c863b091602340558c57040604ec97c80e10a5a060c16f83c11dd21bfc14f413b811a02ac62b8203017218ec3b1874917d604ec0b9818f875e2bfa0b9c08d000a117462b820304560c74245801788ba23bc7048309002d04ee002808d191e0da462b92c707f2396c668876d04ee06b412688dd114202dc13487f9100a1e24a5587270bbe1912055c00508ba02e431d848b0ec61ccc055837f25f205b4070852d030604dc16f86170cc204d4060c2331df643c411d90a4815702e43998721011a4b1c002845d0c76122c3b180ab018205cc0f38b370276063a0ccce1711dd030631d845d185a2ed410180c103ce31c45a3813b91de02b470b40ab81721ccc390863b0ec6001422e813b02e62ae40c78e0911de1b6418481fb0cc2198c28f8e170f360bcc0559212831f310c10b818f0cae072413687f9100a18bc07380cf0729063e22e81af0d02189c11483952216033c86888ac82e70da404692c7000a080c126817306fa1cac22e808d1c1223bc2928e17015a417c1b194d3068a09d49e84173849a080c1b4808d258e001422e848b02e62f3410b827727a236c46d49361035d05ce002845d091600041268369011a4b1c0d693d104ee05cc03681af0d020c7485b8eeb0e0e0f94857417386d2195c05b92b903c21fe45b0880526f2033a09dc08d258e001422e863b091630b45648bb504060304638822b1c1223bc184831d002f19ac70b80c3002d03061b581ad0c7609dc9e881e104aa2d1c16a80ad064e3d9c70b93531ee502e617d800502361d8c04680c117d6315c64792c70406093412d87ef100e078c0f08aff16fe0b54067832b01ce49e473f829b04ee) (ReplayFast.packedGroup 6 0x3a40f580fb0616239c5a28b4b0ed204b4469878f01b2239c59f869b261a2d0a07dc37f0afe03ea0c7c8e7004a07ac0c5c1ed14e9040e0c584e109ca3202071c27b0206038c457418d8ed21dac649418b958a136456340d986f609e41828072804b009404580d882cb240c0fa40d98afe0dfc07d81650ed60364011948f03ea07b40bfc1eb150503660b2876b0ec6117409b86630a260dfc2c1810d0922358c314864f03ba05b407080d92a2613f422a94f882cb15fc1bf816501f73ec497c9323017603ec003810d061608220b2c16503da008ca4781f503d629ec5418a73121e10720b2c58302c905ee0a5827a82cb117408684910eea16e42da864f0a2607740b680e101b213f40bf402582ca00920b9c34b276d05960b293ed06be05cc3b187690d7e1d14a8881eb16de2ddc116833b06162df431d951708ae0e741f893670cf2210471682d10bd105ce0b293ed02e63a440f58b6f0ef60cec185869b16ee545c22b839d0cf246420b9c77b0d664c6418585330ef6057c26b87a882cb05943b4817282cb05940b9c1eb03da3a74542416583d6125c7488e9d03da008c5398a7914fe0d2c0608a7082bf15940af84f6823722ec2c9402583da07ac01287690ed6225404c8b02804b07ac08d8099004a2e0c59d869b16ee02640f580e916fa13642b0830b0a722ca40a684b916c90536126836905ea085c267882d106a1fdc430846d0b21009608d81eb004a053404c80e9166a1a6c59984d9061614e42b2812d02bf235c43087dc82bb164c1cb8b68829b07ac08d802501324284074824d0a72159404c81eb06d21a6c27b865f11aa235c36287fd10c209ac2d6814d09b21f720a6cb5d01822c82096cde5031a22ea012c099167200942b28b6d2a0603a434d8b7b029a2dd2012c24d069615941b4831901d21a6c5bd8b7529f6136427b865f11a6235446b88d90d8a00943c787fd10c220dc5b1826b0b224a5c16084390555046e0f581ed02362af45818a8500ce0a8c4738afd15ee036c577411b83d607b42b2811b0a7204b453980670546239c55b8ab51566053626c88e0827b1e3c295412d8a7215940f6834b049a04b4011813d054613dc32f88d111a6235c46c802511821e3c4308837275a4a5c5748ae705da1364231859108720aac2578125058a1b0c6938adc827b07ac0f684a914f504b6473834b0a7215940f581ed09ee235c46c8861106e4a5c0968a7f0277137c3ee412d8c1a243a08dc5651506019c1ae82a305aa53a4a8988e115d903a627980e881eb08844164099a43e4f3c05480a3013103a6072810b01d103be22e946881d303940a18085033d036e26c8e5281830bd42ed40b99676254459740ab8aae4c62050c487099d027e83b936120cd02260d9872b06fe04dc2898fb1025a4be203ec05501b1017e1ba9340806b076c07e80a4802b1174a70400fa576096a005d2c1055d001600093c10679000e046800b0006300465a947f186e4b1c632824d000a003c0e5844d15ae0c04074400f8006002c65a808d28fe30dc63282b1178500160018c65011a4b1c005947f196a51ec074400380160234963800317ea08d4616815f18b1000e04692c7001600540018cf9183a057c6474003802a0234963800f0016001422e800317f2307c1b4824d006a05ec46085231a0618ec60c808900822aa40f38b24806b0da4390800528f6303405c8f490bb606ac60c8c1b164a005e233814c80070234963800508ba0bec101828d105a20bc46687f70fda2304681800306d209349db825b012e18ec19e84f708ba10ac70b8cef24da0e9c1fa846d069a0dec1704003811a4b1c17d828d105e230468188050406001422e83f913ce3244641836d0aa2000c00b8c710112010456481e7168d005e13b85db00be52aa001c2030c7619a433986772782000c87d85fd21e5005604692c7001e002c002845d258a00d404f801701122bfc00a81e716fd00561bd8014802f023467c8017049a0da410182fb19a201f413b80f510060a6c0d580e7019e2dfa04fc08d19f2005c126836904060bec963800508ba18ec33486732782096c3f587f700fa50bc18e865f29c643bc11d8ef880fb33e400b80db19a209dc37b40358016003c002845d0ece00d403e837b01122c040f38b81002b02b402088ad019e385c1b8804d03b200548ff40898dd250ac0618e1680fb001422e803509161d9c390808d0016005c1268369258a080c17d92c7001e334c13b807d0e664f440d58db117020c64186407d84060bec11290b2806b1d9c046800b002e0934962820305f64b1c007800508ba18ec33993c104b600043f587f7006a50bc67a831d00fa2c040f38d171702010467740358ece1c840468017049a0da410182fb01b603bc0c5826925da10e46dc40179e0a323a007c00b011a003c5fa8bf9183e4b141588b92801f0234963800b05f6003c146882d119a005c67c84f7191d005e00582fb011a4b1c007828d105a233419682fb001653940078f49011a4b1c146882d119a001400b808903c600d415885f70f3233ba044c4f717d900d627b8b00802f005c17d800b29ca003c04692c7051a20bc41688cd000a11741fc89e719222ed41bc93d50c0a000c31d848b040600d42eb81e3159100d617d800508ba0c740f18ac9061242ec33d813c8007230440287ed05f6148c17c821b0e6a))))) (q (q (q (ReplayFast.packedGroup 6 0x51bc19882050e86020c02793350791040e083835d09ae0c2c137952681df03bc06d806f217e4fb40f281f30ace09c43ee40ef81b601bc85f82a303ca2ea45ce8ba1173e15940f98ba3057a1aaa06dc1e5050e160c1ca80ab0ac20a6414d80db098a0a241ac8e5329ea11541da85911106221443288c10e72550431d869301de0a440e982aa81df0c140878e7501de076c10f803481b70a6c0f2828701560a642b08583072a036c126829506de0a14a28845d05121c841ac830b0d361dd414894ff08aa085c2c88e7d22ce220c40f82bf02050a1614d81e5050e02ac14c85610b060e54142808b05110a6e0f2828701560a6406d815f05190a6626c869b05210a560f58b0c852307ac588428f8aca0a360f58b18851307ac58b41f79106221446688c112a207da142d4f50bd621f213dc8610d5509cea2d817284e3220c44288cd118209c49d68bc917aa25445ed4271979e2fbc4a88be684df020c1029470845b1234116426d91022d6a12ac76b15f509463b58a98849f1da457e424b8ed22a6a124ca9309b22a52121c76b04850876314821c83ef2b7455893ad15c5024604881f6848f1da444a42438ed233c211ec7690ed62c0a119c53b0a6e29ea116ca57091e0ad2115c3cf23590896a8a8d68822f119408b419581560744003819482ab05540e0419583ca07b401e82a30ac22a4c26c81951536160c0d782250f2a2a6454884530ed608420cac583035e089454c8a910ed6070c5478a87032a2a22112ce9d0079061e90e8107279e028c05481870d46087e041819c843b189c3358673250200da103c62700a902ae0e88007040e02ac0f2821d03d62c4c74e93cf17ce2e8c04b876b03bd08760f68a948157001c055820703ca2f5210cc1ed15d1081e05581d1000e008c279822d0096081c3b4888703e6078444a4207840e0794011822d03e6160c2eb81eb003a2c5c586841d05ea169a103c02303e653d20fac24d277502ae0f28007040e1d8c05581f50ed62f9a0fac7630156221c2c181f5035d081e0038219040d086e0f58b128433001c0e8858311ce06bc27985d7009600742c181eb16322c3427b865f11aa1ff443f85a6809735ac3ba86d70d9601b4330804b006e18a438a42098eea07d2103c1eb11ce2c4a0fec53b0a6a2c420f7c5390a6a2f820e8c0db000e07945d540db83a2001c0f281ef03d61dac584868b217e07cc5d88b99175e036c5d941f586161b2c0fa806d03f3198402541f589e60c7a0f9c4f304e507be0f28bb703d607ba0f8c53b0a6a2d0a0f7d3ed1611074600381ed0393079454541c38eea08ac38041af91ce224a0cdc8792851063e1bd82b882030104233810103aa495c06a4179876a469209ec68324d21282081c4630ac21fdc432887304d210fc15540c589be1642003c007004a040c09e8c5f018a31a41bf857f00b64be49918c63027207ac59e8045030e319c61193fd0ed6394c26c8c60818b1da40128007027a317c08181eb167a181c6318c2308a6063c63386a702f231840628c5c831f1da400380251ca6271c26c88bf18c2233402085b318b904f6012800702060c640f58b3c8207001c01281ed157d026e06781f9009a04fc3c54007804a040c04d8dbb045e4be40928fb10166016c1b481eb0316001c3b1876b026e144c32b86c3031e04f40228c390ac6114c04a413d96a62d5c3ec81ff10a204f45a8418f856601145a7400783d6063c22985630a6e4be47d880bb000e0214059805b021a1e0c3ba86290cae1f6442788570f22230441b88890b22066c02292c710c616bc94b419b89be2d4a0cac2f50839063e0c58dbb169e32543ba804517fe4b1c17a862c83170c643ba81bf02cb0d8c044409b82ca009404d87690ed6329c65b81eb16b2500491c863b1876025c09ad4071a56343a04dc165020600940f5818f0316158c04d8b59194e32c49d581790a6e32ac61d8c9d09b20534602409b8ac613dc32f88d111aa235c3f6885b0ffa21840ca85370c3a114c05985912856026c5968c3527561364619409b826a026ca004195969e32849d593e9280a327c07386930a6a1364914418f8316063c0c58563194e32c465b84531876137c43e418f89ee23543c887fd11a2230432f818f1862035c61a418fa58e0934362818f275a218c65780c11935063e64a887f17fd062e303942916b221e45a741658206009418c81650ed207ac5ac416582060c6401281eb165a2d6412684f70cbe235436287fd026b2d3443f8b1c825b02f405d8dfd00ca0e2c3f24103804a040c096802303da2b4456a85610f06195c22983f106d23ec455780b30f5904b60818025025a160c22e837f0f0604343ba948f02ca198c33086290c9e05b4186813509fa1c7a0b2c45d021a18a435a864f074a122c2fc412d8922040e01281eb0206008c0f68adb14ee2b4456a8769025a2b6435380c915a6233c567412d8ed213dc46888c1275a2aba081c1eb004a040c3b4876b16b24fac65b410383d6009408193eb03da29da081c36903da2b6c53b8ad9015a156427b865f155e234446a824d11821ff413788ed016618ec22e8e17083d0096012812d031e040c04c839101b2135407d81eb168a2d0459f8b431696158426c876911d1040e0c781eb020605940c5410383da29d45618acd05461da40818e9d155a394c565418f81d2008a096c025031e) (ReplayFast.packedGroup 6 0x7ac5a2405180a2016c012800b02360c640f58561094a14e408188d710c204ea028c1eb004a016c005811b0a720c64031403583d62d2a005c5510dd250ac18881410a4202ec01a80fd001600a4032808500a1046e18c805b09f2001c08d845d214204b40af81eb16f504b6a119429066204b20afc15f03d605145b1415f83d62e0a08dd54d00b502fe23280be820b137c0af40a58692051202dc105014a046c18c8dbb00b6011400381db189a320466b8ceb19860bbc20e41db89be07c4052811b008a36ec082800725f204e47d887e506fe15fc991838d068e076c10787750f62394c61f41f1814a046c6dd8319020a001c97c81391f621f941bf857f26460e341a381db03e232e2107c1f1198d076e052811b06fe15fc99192f902723ec43f2838d068e001c022831929d204146dd8c2918ee3214636864305de074e1b39370820b029408d804500b636ec18c800703a6076c1bf857f26464be409c8fb10fca0e341a38105010a158c1078d03119620dc10f81a709ae063a10fc2ed252d083e66681f185de1dd431641db8a6a31bc63c8c8b18560bbc13288eb07e2114c32186a108ee4db20e9c1d309b21584052811b25f23ec40038535063204940598dbb008a065422a85350b221f544478c49197e043e41b810e83a71584052811b25f23ec40038535063204940598dbb008a065463586310c2631f20b8c0e702e1046e0528073000e181c1a4811b03a631446268145187d074e03980070632181c0e98cc31902335c17781f1083a33aa0e9c073000e0c640e981db041e332465c84a9198d083e1a482ef028a33c420e8cdc83b70934039800706924fa491c80e7012e066c0ed8cc883a70d24643814518d9046e0528007069201cc303811b03a631546158c4109ee0bbc2ff41d38a6a01cc0038563063213640e9820f0a6a087c27b821111a2114c4608d031891087e62d86a11895083e18c856300e6087c00393e92472039c04b820e843f31144708c3c841f0d241078c4b01822fca107c4530b22221440288430b9618ba0e9cc2f184e233c612411b814a01cc00386070236074c0f8820f199e128c666420f85de5324267848719ed07c61268073000e0d2430393e92472039c04b819b199e076e27b88d10fda39b4a0041d380e65524003860718de0bbc0e98f491915074e303807318de0bbc9f49239280a083ca00411b80e6001c2b1831909b2118c08d81d303e214d410f84531ca6076a10fccc1094632fa0f8c4d90a6a0d2417781452992133c67393891069076e1088cd483a714d49f4923901ce025ca0294010d2618ec240891b280d066e126834905de0b4c267862f105e1a4c3f68e6d0f4d046e03980070ac60c6408d84d92a92066c6358e5318e5066e1778349028a3d24649411b88c6136429a93e9280a039c349884d090101ce374831106f60c2428a8073065209fc4854103823622ec5a240f386d20db45a540ef86f6040a052c1eb01e603bc0038dbb014a2d9c5998b4316ba0d44177841d0c5a1dc45ba40f383d603bc003805b1b760294a8880f3168a2d7c59a835105de5324316877116f503ce2b18dbb25f204947d880b301e6065626c845307e21644441924510ca112472b852a81e7001c1a48b4116b60bbca64862d0ee22db2077c1eb01de02945b38b77032a03cc5b84195a85202cc30e8b4281e702945b3951101e5051617785da81e7114c26f856504222d0a077c1eb014a5444077942b285e02cc0798b7d16d218745a240f3a85602cc374855f09b203cc0ca814503b6114c5a0414589b216444418211248a2d041da844681e72dbc22983f10b22220c92283b5028903be052951103a6001c07784e301e5050e598819b166903ce2b180f316b6238459f40f38ac606541b6814301e5065659888e1165503ce0ca80f28287158c416882f119a23043a884710cbe050c5a040f386da16444418885111e233446088370ea203cc10881438d8623c45a28143269e13cc3bd9325055903be2b1800709c603ba0e9c00709b2158407788bb11ae236443088370b2206542298b30832b114c079c35116822d6c177929681df2dbc59d8b6516960bbc22980ef099d029601280a50a7614d42c48b330a7614d45a894fb01e606fc5bb40f38a6a14ec280836d03a62d740798b71032a50a20e9c5012856065605983a303e103ce28280f303e105f61b187750111040e0a081a500e6021413f8828814b07ac05240db89b205f2052c0a5000e040c374942f1b76157c0ca80db1666076c5bb40db9b76074c0ed84a301b5076e12683b083a70da45c18f4905f62ca20cacb4916862d1426c818f88aa1f52081c0a5000e00940c58063020613dc46c818f106e2ccc0878b5c831f234446c88c1106e340c06d8b63021f0bbc2674103804a062caa4800716922d0c3098b3e814b07ac0df80a481df104c2c840a581de1ba4188845d0ca2385c052827f031d03beaa48063000e0d240778b3f163e0bec8cf40ef800e0d24328855704ee0bbc1c4882d105e2334402847101de0a74349906481df197c59582031635018e003856316ca2d2c59d845d004a0054594814d0406018a012c025009f0a1c0ca4025850e001c0128533243e14d429d81e50d362c42012c287032a009402740db83d62ce2027c0db06ba487c9e790bf0a2a02a4051810301de0c2c3ba81f30da6)) (q (ReplayFast.packedGroup 6 0x5345f0816b083a2ec20b5c2fb171d05360168145028614dc002800b004a138c09693fd110a223c4608837029a05ac2678bb682d70bec5ca415f85f60bbc5c54049978a4eb432188c71192211c430815f00922efa0afc4570a6e0e743558509081105160f2802d27d248e41978083011e028c9d58143000a002c012814482bb14dc22b839d09c6057444285910a12141c36e415d9086216c2634145a86a1a8c91c809727d2039ca1683610ab613cc26981a50612165c17684f3069605740af8b8f17960bc4a4d814482bf0e74271877b233105761a58bc7177e15941c4827b1069050e0a18005005a0094005808f03ca0574024c1091a261ebc024873a82bb2f645de8bd3029a23144038b8d0d3a0d2c10182fb062a0a720a1c1e5000a002c0128bbd005a023c9f4923901ce0cbc0418147028505160b5815e82870d2c27981a505da0c245c68bc9040609dc3b0815e811f0794016814302121ebc04b80250016023c0a2815d11720504208834b179e2edc1b382ef071220bc3f6813d02e5057645c8bc5275a231c4238643021223943d74145800a002c0128bbd005a050c08487af0282025c5e482ef028a2ebc13984ce828707942b18025001600140a1802d011e1b340ae8be7029a23244308bd50d562f720aecbd50ede48e49d8809708a60fc431d840f10961fd4a038bb28287023c0a1800500161b340ae84df0016009422b856110fa16445e28883111e491441b8179179e382432b80d682f30d2c0afc367272905760a18561000a002c366802d0ede48e49d880970c76115426f85c482871584002800b0d9a00b40128bbd17a6118c26c8143031e2f620a2c2031719050e9f4876f2472039c9d88a37012e18ec349848110be1fc4a038bae811f00b4002800b004a079404781090f5e025c9d58141028610441a58bbd17aa2f6c0a28bc882870d2c5f78be7178a05145e7414186120682047c08f000a002c01281e50ace050444288c1028605369d685c90d5a2ef20a1c6cd0ace2f645f78be717c213644708bb682831b3422a92852a3e164209ecbc504062e52047c00b005a160c02cd3e901f248e42ad87290362500402c8581011e170497240af8d3a340c94f8484800b00b416a832b068e0c9c06780f901ce02bc9f580ad0f32002c01281e5027a11740a080b3000a2e6c5d38ba1170a1a7468182fb0fa5001600581e503de05740a185630009050e0f2800b004a2efc0a18b8e800b0794002869d1a061f4c45f838305de0bec0af87f702fa2e2a002c1e5004a07445c48369000a162c0a68bbb02f222fc3fb817da7424ae20bcc8ed0c760662002c025171200140bc859109b21dd49ff8bc082f309341b48883111e1fdc41b82690462133a0aec1e5001600945e28b950287080c22a8004827b079416a832b068e033c07c80af27d602b43cc800b004a11740a080b30b6204f45cd8ba7174211d45c2413d8b62158c09e814302ba232c41b83890862057e0e882fb170d05762188bb11a0607420a1cbc717c611d45cb41419eda102c06a413d97de10c45db4105a392463c2038f9c805b07ac0f2800b160e00945858105161e2c241b4802c8207137c729402d849a00b4059800b004a53fc10182fb0fc6133c144882d0ef61fdc13481f5018e085414a8309027900b60818105005a002c0128583072a02fc0f281eb29ea2c241b4824d03ca07fc0fd8289052a04ee321871a8237046c5ac4103820a002c08181e503d653d41468b0900d21c3a081c00b020a00b40f281eb29ea0a3c081828d1612238426f803101f9046e1018b28821f11540bc41038a7614dc587402d8016079414884e3001600b4a7a81e503fa160c1ca834b03d60094087402d8016079414884e3004a002c05f8583072a046c081801529fe080c8758fc30cde10ec016411b820a544426b800b004a160c1ca80bf03ca07aca7a8351021f043c584811b025b158c9c3411b83d6079405f8885111e230441b8493252e0bbc1618294821f002ca7a81eb03ca0a3414788e11611041622a800b004a040e22e80bf0b060e54a7092bf29fd03f60f2821a817f07940f58b0a80c713e40848555259a126c35a8d4280b7137c1084013896a004a005c00b00b612d4012801383fe05f2005c10301fa004c005805b017e12d427c8063197631041db8b5e820707ac00980fd0016016c39884b509f2018c5b2826d117e233445d40fd80b602fc005801301fa12d40f58b3502ba2d1207ec0130016016c25a834f000e051417781eb16762dbc20e8b4a817f13bc05f401383d603f402d801309f2018c25a8b5f00622d8a07ec00b002603f40f5805b09f212d40318b3f16b614dc08240fd8026016c27c84b500c607ac5b240138016004c07e810f03d6016c25a81430205043e0f5801301fa001c02d82ef0142040e27c84b5017e2d1207ec05b002607ac27c84b5017e2df2009c007014a016c25a801300a307ac59d401380b612d402881eb000e09dc27c84b517060bbc267882d101e004c361934d1651014602881eb16550146028800701df0d440a24063861203ba028c05b19264eac01a400b804a016c005831909f2014405f806303d62d7a031c0630632009402d80070016046c390805109f202fc03280fd03d62cd207ec27706ee03f40d5818481fb040c08788d880cb07ac5be406380b613e405f80510632) (q (ReplayFast.packedGroup 6 0x4fa404b80e70ae501f60f280290ec64ec4a4282610c7628dc349800ba472025c9f682c3001607445de81351735002e9f480e72472025c03e800b175a0bc45c3407d973e21c45ce400b82be0d249f480e72472025c169862f00160a82031c1371f62195c2ce40298052018c039c1ed0479018e039845d0632018a039c02900e602640624073805201cc25a80c480e700a43b4876b19ce090c1ce8463196e137c0c68561094a160c44d807d076a034403980c583ca221a039c07319aa0bbc06280db0f42179c07640dba3e246040c99148818b01cc099875f01da4b148f893c30406085c84d407d91361da43b58ce704860e7465b84570db6160c03e80970c6e38a471683f10b7901f696282030002084c91791f5278249a4082911304763c82014c02908ba02b43b180c505aa0ca4193832b015239fc0a7927d00f903162528583018a13f4014804f08ba1d8c16a80cf064e12ec054924d021d0316014809b08ba018e85f801500c502a636a9384805300a405481ed03ca0942054c7630189018e3b5858f03ca000409e8ba68053036c3b180ef038a13e40a0810927fa1a2c0318327014602a4960851f08d21d0c92580290106069c37e876b0b1a07948718b9481df1dac22a80db094a1d8c1c2838703ca2edc1da80ef179e0c24704879725ae19c48ab40ef974e2f645f0839d08c60ed4252953d08aa093406b80ef012e0e3c422884b107a1fd41f583ed02e609045ca40ef8cae4f3c5e2827701ba1b0c3ad83c50e8d0376a73886b10de1e4440c844704ce0b3a06bc463076a158406b885110ae1e3c40082ab29b612ba06dc76b0ac212943b1878325f2144c25a8fb10cae049436180b32a7a11541da84b7284a112a062c78325f2144c7d88657024a1b0c05984550ac203144358791076a112a062c4df0ac20ed425b406380c64ff205ec11b167500f6002803c814b0b5419380cf015a040201fc1ed007d016e9f58038807f00fc01c80050b06001c0d781e5151900fe143803908ba001401f81bf0eea029404d805b002a00140f28119150d02960b2803c807f00e4052845d000a00fc0e480bd03ca2a6a05ec00503ca02ae5438041890e05f201fc03905aa0cac19380cf01ce02b42b084a5000a010406d80ab1eda075406a80f7007e04c2055c0b308ce2ad4562843115ed01069f580cf015a2c0c55d8acb01de10c402080b306e205a408a40a5800a0a1c01c845d033e005408c81b480bb079454c405b83ca2a2201cc1e50071011e91c8047084100e601c8005004607b4012818500b602f402e8a91152609240968a8a80bb0094002802303da3ec497c80450c6a14b405981250d86029402e8ae915ce2bb4295923f1a0501760f68563034a0172052c5830b1605d417d948f0eea0c348b3405d804607b42b1805d032a2bea02dc00503da061401c802300b601740528a9104922a2c54d856711c1029600281ed00ba008c2c180a50156037408180c52a2605d426c82fb083a2ad2081cafb15e213fc23a8aa681bb2b9c57685a508ea2a8a062c561000a07b402e81a511c22c0a055cac5159a2a74565836d05f61a749b940a5800a07b402e80250046160c312923927d250d402388f3012e028c06680e709760454113830d1dd2158c0cd8175153a0844555405b800a07b40c2803900b62a445448a8715160bec20e86a71531016e00280410d4e040c2b0805b0b16031202dc00503da01043538103014a016c07740a595de029456e405b88a615840f680ab0b2221f40fb8abc807300140f68023007206840a2803d033e06d40c2813b049a080c3f1817f00b61dc409f816d0c6a063c8ea87df14ae3a4a02dc00501b900e600281ed028a00f40c2813b033e09340da82030fc605fc02d813f007106d60f58a7080b700140f6818f00b503760f680230332158406e818f0b22223c41b81b4825b0014350812d1532223c029883715124adc26741b5804a07ac1a48911150a0db41c44195832a2bd2077c0ef1605069622987d510fa2ad20cdc1ed08a62b0c56e819b156506860cc84d903d629f20cfc1eb14e506660f58a7e828b07ac53d40bd800a07b40c28023117202f45488a8915162a6420e82fb150d02f62aa872b25f201047d8857f06fe34fc05e86e50cda12f43c1413b83d629d2077cabb01de2b8a081c02303da2b1c55b8afb028a13fc56f824d027503160f680c515de2af40818b02818b07b405581f70189063e0f5845314f5061602780071519016e0f5800501ba008c0f68a8514fe29d42b2805a82fb0d249c841799c322342087c4df021d05ae2a8825e82bb1544222414d8ad6186a0a3c53f04c904b629b812c828b008c10c41438766070a090c53f11e9017602e801e81bb07b411940af8da211aa055c795003d023e14380aa809306d406e402d83ca0a22005c203171500160f280490016023c5d3802d004a2e6c0028b9f015e20bc42188c11a0617245d0869302121ebc09085f0815f0124005802517360d245c282fb252e2e62047c02d009200140058b9f27564fa491c8ba101ce025c0ae404983ca0094005802d000a023c0a18145009213cc29b834b029a003404181470e760eac0cf81a501ce0bb4184820b015e2f845e5864303a502be29b839d09c64304057813c829b023c279802d029a02a4051832f0d4603340cf414d828a00b40a1800b27fa) (ReplayFast.packedGroup 6 0x109a00fc001003d06960008d7c83430004a72419f8002534a0cdc001293906660008fc0832b000472d4193800235220c7c001199506360008a968317000455c4185800230b20bfc001176905f60008ac882eb000464741738002338a0b4c00116fd05960008ce882bf0004638415380022d820a7c0011979051e0008cd0828b000466941418002336209fc00117bd04f60008af28277000466241398002320a09ac00119d904ce0008cee82630004629412d80022f9208fc00116f1046e0008cde823300046794115800233d2089c0011629043e0008bd6821300045e6410580022be2081c00115c104060008b0081fb000454040f980022bfa07bc001188503be0008c5681db00045d240eb8002311a06fc001189d03760008aa881b7000460d40d780022fe2065c00117e903260008b92818b000460640bf8002307205ec001166d02be0008b80815700045b540a580022dca04ac001183d024e0008c18811f0004592408b8002304a03ec00118f501d60008b4680e70004644406580022faa031c00117d901860008ce480bb000467c405b80023242028c00118b1013e8188047a0920f1c81d4045a79a06f201fc47f268e11f201cc54d0efa166a001c001000500d632880610f3618ac70b402580020092016c00104690096a548bec80471d9c2ed4017876a136c8d940138ece2462005c001181a307c48c8c12800f4c4439b40058ece077a000c00103d607b40028013000e29d424381eb000e07b400281e514de00b453f8a75004a29dca1780350002133c0cf4007800a07b40f281850016000401c8005007e001c01180010072156405680130aca00b400281ed158a2bc455a857d002d001e009800503da0004681869d117e2314466880709ee001a01fc001002600140f681e501562a2a005c00100721564056800b00261594016800503da017457d8abb0afa2b2c00bc41f016610c2009c02d000200e400281ed03ca07ac0098a8515362bf400588e7019e005ca178b0315b6039c57b8ae50e5a051a01ec63b095500960008024806b0bf41ef40318f3e0b9a016c001007d008e00b845d014900763ba8418802707b40098001003a001401f8491033100160008004803b004c000803c8027000401c809b000200e416a832703da0794002803f0eea4ffc54a400b8002016a003c001007e00e409d8ac7019e50bc073862f158100060058001011e001c3b4803500262b6c0f48b58802700d43b487630002023c00980070046002c2c1804500621d1403092cb005a0c340f5801c808b08f40f38246806b002c3b18013000e008c1308072805b224c19486df02a64734021870b05ad001e3b4800b0026175c279802d000e07941464007a24a00b43b48001011e001ca118327006a1da402887690ec6018ca61804503d62ca2022c2030ed216340f5909f042e2d92016c7630c0e031439481b10c0e0d8451b93b124724fa41c0811e802700040058769002607945f440138002002c3b481ed049e004c023806480271dac3b48cf6801700043b1800b002600b40f681e50332011454a401380161d8c2c1801300460b1c9ff832700530b544494013801600040f682548017002c0038001011e1d8c009802d03ca2f02009c00b0002023c0f2804e801700043b18013001600a407e802d8d964ffc1988327015e044c28187648053002c009876b0059002e0098763005228dc9d882610d2618ec0f2800a8053004c000802901be1dac0f28be68053004c2c68001011e1d8c3b581e5176e2f3c5f384f30d964ffc1148327172a085c6ce8ba70406427a009c001011e1cac3b181b3058e062ca47857f0a2604dc7d8801325f21b0c32b80b30126049409c868d0a6207ac2c3858f0052156c5a28b3516d2147404a402980521dac66640298ed620e467088150f221f6200ec11d150a2ddc59480bd01e223f200ac37504b900063b480010052007414381e5000e0a32000c01d002a01f47e7864d03d619e401487690b1e02f41068000802b1da403e801d005212943b1858d0b1e07b40f281eb070e0a345428015076a117433c8b3b02362dbc5bb839d00ea1754a6192cb01b60c9c07585a880eb2dbc5bb839d011614542d492430d5e0c9c1d480752179022e59486e916962d9410b808b0196075a045d1f12786426a00acb3b0236022c00a800081172cec08d80010baa530c8fa9269064e1c3403ad25b23e201d40ea407d803a00a4031c1eb048d014e100841b290e096a027c00700a500760f2804f037e00a40ff95110586022c3b185830b1a163c0f58387070a018c017801d017e0a4414a8b09049a09dc231839d076a035c32b80dd0d861d6c3a383270a2a490c39f863b0d26191c9b340638ac2001c97c81251f6202cc09b86570a261b0c03e8839165e2d6c59f824d07e2018a03ec815102e1e4443693b280b30774289404f80521d8c3b581e5009e0a22029c76b1789013e003828702c900a60f280290ec6098402781ed276218ec51b869300b2092c0c2876915de03240298ae480b3013c01484a50b064eac02c8047a7d203e4a1a800710521da43b18a3704c24ec431d869324724fa4073809727da011c6258c1505e23302023c053182231141018457008d014e9f480e72472025c438404f83ca00a43b1948500fa07b40278053146e1a4c5468a8915162a3c95b83492472)))) (q (q (ReplayFast.packedGroup 6 0x50c03681090cae11441ce936701920884420404b82fe077c9d6841d012e22fc17b81c7119a042428a88ef012101260468065069e00040bf8893033e011c076824d0412018c048856f0cbe235446c84310ffa20dc1359297042a098c0a48108808f0824012404380ea02bc00b81c3036100e6278804a806b4dfc00f403188ba10ac1d2810c80431cc4018805d26fe1cc4018805d0ef6117c2d1873100620174181830d0e6200c402e84f508be00e401083030a9a00d43bd804724863a1c39f81e5003e1c1c3788a4307024f04024804f02b2010c97690cb1dd101263bd8731006201742a692430c920c0c394811d00921bd2027c73100ba00849f481b6808f1cc4018805d09ea117c01c8021060600d43bd8361008e1a0432891290e7a007c38b93dd2782013c77481b6809f04740ac82e90085011e398803100ba0ca431387070df61ecc02b82530a3e006a018c77b02221934324807b011a153408c937f023600c431387070e26015c39f8281064e0b8c172807702ad00c6088808d017e194408d912908be4dfc01c811901de023422f8111017e194408d91290a9a1934324807b00624bb4023925503d1011e088808d08be1934324807b0a9a046c01892ed017e1944894937f003e010e07f8163008e013a018c0430061046e9ab808c823300840464111806a1dec046820d08be1ecc92186810e121c1c3778329064e229201ac08d0ce21dec2d180350cce1c1c3d94035806a19a43d94047808e40fc1e19034808f0f3402340ff83de423483d83c72105011e1ec902e806b1dec3388303007213d4357854d0cd2490c47188270042011c06685a103d200d41d4404789f613d408e88270e161bc40e681e901de10ac3f08043003e049c02340ef824607c205fc4f5116d02ee0d081e301da019408783590d1102e60f180c8812305fc27b806280d70ddc19b875480cf054c10b807480470d7403381b300461cac97c8fb106fe01c43c1879d1a7e0242011c34f11ce008c0a780f7028a066c2a186430ece06649b84023869e066403388e7054606e405c80bb00d6008c030406b80ce239c15181b9017202ec1ae8731017e1d9c01681330c86137407781c1022203fc3f2888d02b601dc03580d5258a19e433e84fd081903be04b81b90172150c0cd87670e6200b432182a302660d7439080ef0fde1fcc3f887e710ba20ac4638cfb0d26046408d8275028e039c0bb82b704024b140d78244828f0a8c0998463037202e426e95628237208428884ac8233093402d40efa80e016a05fc54303364dc42ed864300a102ee08d81310bea04541a782f70336190c9f04071a5f201c47d8405d811a02ec07c800300ba42fc0b98147017e065417a90bf020e0c2c0e492f50da643f202ec1db01f605d40a3805d0cbe03a408c94c711aa1ff4077887f017d02ee04681e300ca05840fd80830232051c17b8003032a0d741518135034601742bf837f1f6205b499180bb02a9068e0d1923b215907ee0f1806503f6058404141fb80ce000a0fbc1f703fa07ec0ff8f2e808f011c50a420f88b610ac2478598824f07bc228812683df07bc1ec83cd20f1049e0938905197508362a6808c82af1c64141815683cb0ea4894829282cf1ed42cf404783ca011c818816720f5011e1e383d9008e059c841420b86da0da402d41c3838605a205cc0b901f900261b4824d0012133a01cc57509e200e20ffc1fd079a3d020fec1f703f60f8c1e58f3083f70f9c1f2822a83ef0f44a7c83e907a6469a0fac1e7162107c63ae83bf03d1073627a929d039a4c6a0f4c1e90e1a1e1c41d41efa11a421c1e1907e824f24140938bd483db079c04741eb842a085c45a810883d31c340f483db07863cc20f4cf25079e460a0c8c519202105363bb939e826f07840f640bda7e202e6473801e810705a40f380f88077020c0428191032e0334063803a81133ec405d82230216000a00bc01726d202f200bc0bd011202f4278800701722ccc00b8763017a2cd43a981ea817313d405e4017817a005c044c4fb14e5005e05e81ed160e15e422f801b0b4215242788b33000e0a1c0f68b0701122cd2003c0bd0f0202f45968303167242840f68b070af24b7c5998137000e2cd4278934b0179001e597853f002e2cec3b380b9000e234c3c781a303de29ca09bc0bd03da2c1c2bc92df165a0c0c99f860d0299005e00b80bd0ef207b458380bd0b9a15e496f81e8802f07b458380170ec6144c36181370cae02f42378b3306fe15e40ec812523fe02cca118b3509f6120c2d1854b089e2cc41f88569089221443c78e04802f07b458380bd0af20dfc9919423166a13ec3bb846f026e2ccc863801683df02f427d86930d3a2cb418587a883db02f40f1937f14e507ae3be8b38829b2ce405e8579166a2ccc53984dd0f02118c2e98b31073a02240f48b3b0ece0534597830706f609e4a8b81d927ae17ea0f4cb33017a174c598839d0f022cd4913805925f21e7422f83ab1261022659c8b2d06c61d4c0448767167500fe100803e83cb42348b1816720910776363865f0dc20c6c95a41db80ca075e0f0816883ab0bd40a941d3800207461a7937083930e6c04683a1073a04d20e2c14f05ea022a0e1c767015d06fe36786a91ac609f438b8327044906d605981b18ade10c2000c0011b4506be000834c811b000404641a78002) (ReplayFast.packedGroup 6 0xa60118019011a04d40498133027a0d3c1b68301071220b446684f70271008e185869b030e03a4015400d801e000c00680290046036401680a503ce04f2016c08d2142036400e820b005a03f403a808f099a02ba016c17b011a428406c801d011a020c0f383110a8e05f4080801f09ee11740bc815c8053000c151806f01fe00b2006c00f000601741a780290546037c09c813b0126059417a85db083a04cc0a08775001a026c016402980ba0d3c0078003004600a434d80fb0276024c0b280c1026500a6001800f0046064c02e834f03320e2441687f7005204f406f81390276024c0b2818910fe13a40994029801e01741a7819303320e2441688cd00521dd4023815f006313dc0a24029805200c2023c04701b6176c04a404783260e2441687f7008e04c40398403022900c608181e702a500a6007805d069e064c0cc8389105e230401480cb01ae036c047841d0bb60d6c04580950c7605b40184029801e01741a781990052011c08281e7023d011e2ed810d015d00de3ba80298c6a012a011c02b0d36224a007c0030ec6003c011869b01f60034014802b814a078409f4029870e000c011869b061600aca8b8a5700061d8c0078023001a0c2c06480fb0d3600a422e804700aa39fc01b85b50d6e11e411482b5032e029c2d340378616032401b806d06620c9c02b40558666364c03686b700aa00dc3308680808f0c2c314821d06724c6a015c00f0006008c18580c90ec6011c22e802b0cd6081c10e879b00f500ae007845d00321d8c01586810856209c06681e88057117400180f90052003c01180fb004a14fc18580c90ec618ec33480550daa1d1c38b85150a421a4c2148097019a00aca1380ab1dd2093406b40478046000c07c8029001e03ec0128763001a0c2c046802f0c86011c2d3806703c207ac0bf400d86160d7485f921f020e4f3c369800d0a2a512c06880cd01460cc4102819d2a4e1d0c03c86fb03d1009618580cb030a03dc076821705ea078400b90bf020e1b4c07592f5073a43f2011c02901f2000c02c80250316079c0f18017004603b202cc00f003200a43b18003013e038431a81830a5a016402581f703d2024c37f822c813f01dc016c02d027901de00182a3112500b60f1813e804b003c00c802908e6009431a80d308ba19f427e81a502b2007c0b784e70ebe424483e83e11dc90096014800f0ec6009406281030096078c0844025805203e4001802501ba079c05c8023011d009600180f90052003c29f80190e421d8c0258025005a05f2012c1a5004a063408284630029012e00c80e1030614b4117805903ee07a437f80a6802b15a40d6805f016e046c00a402d83c605fa012c1e30096224a007c02901f2000c0468767001e040408881c300460092007c08d258a00a407c8767028a0bd40d7802d0232000c185800f00c2190c023c473073a545c87e914f288a08a2007c00f0d86000c185808d258a00a407c8767028a0bd402d802d049a06bc08c853f04160d3c390876308ba42fc0e181ab008e0454231811d04d601dc3fc809f10b64f0c88091090cd61c5c38e91050d26135c1ec847c808f023400190bf008d003e001830b011a003c0c3804781d2011c0f081c2801f000c185808d258a00a407c8767028a0bd401681af0232082c08a800f08ba42fc0e1812303560472091c1af02464424977910c82474f749b09178801f000c185808d258a00a407c8767028a0bd402d802d049a06bc08c853f08e61d8c0308643073a545c145800e823b15a423182f500b6093409184c90ff20a5c23684430239048e219843d023b4404976915682371f143e388230ffa110414b400f882a19cca22871704521a4c8869137047e003a08cc08d01f2000c3b3813305461a6c08681c28053000c08c806f01fe0d740148003023203fc037808d0ec6106400f802583c6009208cc119011a000c3b184190386078401241198006036404687630832070c07c81118ece04360f3810081f3000c046805d01f2036404180ff86f60c44486851503b247fc0a580c3120103e604680650006017407f806f03c603e207fc08d03b503263ba81be8153006430f406d8eea02a2006c00d0719006e00d808c80730dbc191400f86b2003a00cc039030213c43bb86d726260064912874e8073000c01c806d06161dd424893ff064e0322077c1e1009103260248029017f078c00f406d8eea01b2043c10903c2054a036d3ff064e0cc40368d6b0dae021c38b86cb03f1021e3079515103900662ba81668023004400c80868157188430a81e880f70ccc3a0407785960b2499c405794ae550a003d0a1038605a405580af000e023c6ae836d0c860c049b8404f82fe0084032834f252e20bc3f6830b0002093420e869b021e04fc473845d0a7e044c0e993730d26011404b825700a642ea022c7ed0f720112025c17f049a0a8c09f8763070e5044032853f009642fc9e7830b021e025c3698643284e0e74349955700565022025c76328220194012838702fe04b4151813f08c60d740c680290286137408781a502b2190c06481eb0096157c1f88109054604fca0880650a7e05fc1ae80c903d6012c28a81c7012e501c3f587f1101e073c166404b8f7e41b4833906b0cd21bfc3a34049809203b40468065054604fc29f81f3031a239c087835d02fe190c0258763004a)) (q (ReplayFast.packedGroup 6 0x79c00840178ba60002008c00100221a4400b40118002174c00087810002117c008939f003d004600085790022030c8ff837b21b6117c2e78161002634fc3ce80b08027503400040118022000422f85a309ae15e42d085490a66173c00d801d01aa02cc009942f06f64cfc0ec801f024a00a407980250602008c58d402581e60092014cb7716de2df41f884511c6d00960118b491682190c3b381d08047197c0d892b90ece1fec5b68b2716ea2dec41e845100fe0e741da83ec80270004008845f01aa02cc2d184d70af216842a485cf003600749bf940d003e008c0098b3f16ca2d8c3b381b08027004c5bb8b6f16fa0fc422883b5025606a2009c02516922d040098b44804b06c40ee876716f5008e18082f7163d0046000845f0b4615e4063803b21b647fc008837b281a495a00ec01d000218d40a6401d80021a1497c80e10c6a01c49dc93970ef2060c2a482dd296207a2005c54b0b4206442d18e17101a01340054009801200049dc801e801300740808009153615e4154801e803b1e04080400980122af200cc5a1012e182a004c5e500121d8c080801f08b2072c05685a30322003a004cacd15560084581836b03c22a14080801f015a02f43e78adb05f600247a4863b041e2bda00ac1d10a7e078c001400f8a96116c406842d0bde0732006c35904060bfc078869d26b60482005c4f526ed001e126805f277a10ba001cba1000e2f8c0108be10ece000c5df8b8f00822ec2001c00b17a6239c0018b108017001c5f1802117c21d9c9d688bf119a13dc5d84007827e4e649bf81f51525000e09f81e726fe2a4a000c0f900060004003806f01b2002c00a800d0c8600ba006c0010006001c06c830500de003429f800b002a003ca5d88c5005e21742eb839d003201d408f824d08c6136c01f87e28033078404e81df02fd001e00a801f0002003c0018287011a050c00c80ff03ce001a00cc0b9060202ea005c001002a000c005801f03ce005c0f180ff01d9002e03780328003000400c81a70032017400a800f000606640e2809901d203ec00e800b05ea057c3a681528017002c06d401d81ee0bd40654019800201741a7800d0a7e005400781930712074441688cd0032008c32180cb030a00dc00e4023801e0054000805d00320d3c0c98389105a2334045807d006e008a00cc10f01da10740bf40018032000400a800f000601740e58025033207140ef81e1012e4f3c0ea85a6804b01741ac824d06ea107494b808b029e20b410b87f72789000600c81cb002a0034007805d01ae000403e815f0a7e0bd432181d08033005400680190005007627b80508033072c01280be802b023400a8003003200a400e80648053036402e401d811a00540018019217e075a00cc0150006239c0468082802b000c007800d002a00641a7853f0052224c01680dd031603f400e8101006200ac04b80690e6e1a4c01c88d909ed00e612688370f821fd494b81bd04b20bb47194031802a000c007800d003200a4016889301ba0074080834f0a7e00f2015c0150006117400c8029005a224c70b802a805b224c1a7800f000607b418081e7252e20b400e88cd005900ae007800301ba062c00e8101014206641bd81b523fd00760a18036803305f40f388e700e900561a7800f000642fc00a80d700ea006406c815f03260bd41c4882d01d203ec466807312a2016a00cc1e102fd005601580e7000642fc1a7845d001a14fc390800f011a0da400c84630ad200c40cf83950b4e00540f0801d00c6024432f8044803b00743ba81a7009d005608980b70086007400a80868063039c85f834f01b2022401c8047002e019c0a980af049a00c2023d0bf0072118c1b4853f0356011c02881af028a0c2c17a811d01ea133a023c1ab0ad20da439080c109ee197c07b804591a2234c46a88d901021ee44608823107a1ff441b8435037a0d6c21f94e3252e025c31d8239046e10ac1cd83ee8073032c04780c5012a09340d581b10bb6098c0184019800600ac08590bf001e011408580390032036408f81e1025901162d380e501b500e6085834f003204c40c7811f049a0bd40d581e1099e04b441680890072045200cc08d01ca012407780b70032010a00ac12f002900c62b4865f0d8e01aa015c003001e003429f845d069e00ac239804700620364182801d049a42fc046804503c202dc0214045a17e044c048804511a100c612690bf069e11740a9830b03c2011408488d101f600c2023c02b001a003c001836f217e0d3c22e853f008e023c17a81d126e6133c185863b0d2620bc15a87ed0402295ca3e93b6808f093485f834f08ba14fc2398047061603ec02288d1105e4a5c17a84f7012901163f688c107761a4c15a8045012e014a023c53f06160dbc15d824d069e07842d392f5034e085c80c9373099e06ec3498045105d00ae00190bf006600ac07b403381b20e52015c003001a0da4065830b08ba14fc00782bb05ea085c97a81d126e64064887863b08f619ec01580a721f900ae00684730006033405a80850856484c15a402991ce000a011c4f700c100360068019001e000c0118029054601dc306820b033201741a78019071220b441788cd005601d4016c4f7015d00ae306805d0056079c00f402b91820d6c31d857d0366119427686b901c6045c24c845d00661f9420b815102d5) (q (ReplayFast.packedGroup 4 0x16004801100020084007800d060200145ca8b2717ee2fec0949399000d001600481e30012003418082fd001e00043c08011160a2e145c38b892732002c45e8b97171a025c002400d8012005c0f1800f00021e0422f8011001a2c1458483b50fae2c642bb93b911de02a458787bf161a1144013400d8012005c0f1801100024e3c001878108be153c9cc800b0a4e16842d8855f001a1d9c3eb80151732190c5d7400d80024e6429f84630e42117c0048011172e2ea45ed800d07e20e743218451178e38a4a0a9288802f003c00087810042117c0048011002e153c9cc800b0b424e3c2af852703c62edc5f78bd900060ed4391865f07e214f41ce845108c638a42e1401783c62c5a007c1e70011001e0038c208013000400e84fb001e008400c801d09ae005c00084f109ea00245658ac5158e07842318a75017a033c0b88abe8013003c0048019002e00043c0801b0017116c06780ad0015003e004802100320074000801708b600443b1876703c22a0c0c880ad001d0066004801100321d9c0108a9880330044545865f150e0db4544834b0002005c22d854b09ee010446888d511b22a343f688c10ffa20dc05e8e9129c60e245378a9904620d6c9db87810c76006200ed3690001006e05b81b1026d005e01a80008023000400b937f003e) (ReplayFast.packedGroup 2 0x938f000e004c00280110016000c0108be7001a2fa43b38008801b4e6400040098026001400880090b2a00341808b90801b004c002801117460d2c1c4882f11823d249d68bc111ce2f52005c1e30011001e0088013000a00240f181e71625)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35910 : (runProg 6 (evenMask 217) (s35910,get4 s35910 0) p35910).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [12] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 54] [12] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [12] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [12] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [12] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [12] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [12] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [60] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 34] [12] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [12] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h32 h36 h39 h72 h80 h88 h103 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u100 := (R u36 Z1818 36)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35910 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3543,Z7165,(R u1 Z5 1)⟩,⟨Z883,Z4451,Z883,Z883⟩,⟨Z1936,(R Z5347 u84 84),Z1936,Z1936⟩,⟨(R u49 Z2578 49),Z6496,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z162 u8 8),Z3756,Z7359,(R Z162 u8 8)⟩,⟨(R u93 Z1293 93),Z4916,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2159,(R Z5566 u87 87),Z2159,Z2159⟩,⟨(R u120 Z2887 120),Z6628,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z492,Z4074,Z7580,Z492⟩,⟨(R u32 Z1430 32),Z5050,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u45 Z2299 45),Z5960,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3089 124),Z6810,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u16 Z582 16),Z4220,Z7734,(R u16 Z582 16)⟩,⟨(R (R Z1604 u87 87) u96 96),Z5186,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R Z2433 u103 103),Z6208,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u124 (R u120 Z3307 120) 124),Z6968,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,Z7238,(R u65 Z29 65)⟩,⟨Z960,Z4598,Z960,Z960⟩,⟨Z1967,(R Z5417 u84 84),Z1967,Z1967⟩,⟨(R u113 Z2617 113),Z6533,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3811,Z7495,(R Z270 u8 8)⟩,⟨Z1333,(R Z4940 u84 84),Z1333,Z1333⟩,⟨Z2187,Z5619,Z2187,Z2187⟩,⟨(R Z2968 u60 60),Z6674,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z510,Z4116,Z7607,Z510⟩,⟨(R u29 Z1480 29),(R Z5081 u84 84),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2319 109),Z6001,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6840,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4254 u84 84) u86 86),Z7762,(R Z614 u80 80)⟩,⟨Z1730,(R Z5215 u86 86),Z1730,Z1730⟩,⟨(R Z2485 u80 80),Z6272,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3375,Z7012,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3671,Z7260,(R u65 Z64 65)⟩,⟨Z1005,Z4655,Z1005,Z1005⟩,⟨(R u39 Z1993 39),(R Z5448 u86 86),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2753,Z6556,Z2753,Z2753⟩⟩,⟨⟨(R u72 Z380 72),Z3874,Z7524,(R u72 Z380 72)⟩,⟨Z1368,(R Z4967 u87 87),Z1368,Z1368⟩,⟨Z2224,Z5679,Z2224,Z2224⟩,⟨Z2997,Z6734,Z2997,Z2997⟩⟩,⟨⟨Z544,Z4143,Z7626,Z544⟩,⟨(R u93 Z1497 93),(R Z5106 u87 87),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2336 45),Z6049,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3206,Z6863,Z3206,Z3206⟩⟩,⟨⟨(R Z718 u80 80),(R Z4322 u86 86),Z7797,(R Z718 u80 80)⟩,⟨(R Z1817 u103 103),Z5241,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2512 113),Z6372,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3458,Z7087,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3713,Z7311,(R u1 Z101 1)⟩,⟨(R Z1121 u24 24),Z4704,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2083,(R Z5514 u87 87),Z2083,Z2083⟩,⟨(R u120 Z2815 120),Z6588,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4050,Z7545,(R u65 Z446 65)⟩,⟨Z1407,Z4997,Z1407,Z1407⟩,⟨Z2249,Z5805,Z2249,Z2249⟩,⟨Z3037,Z6763,Z3037,Z3037⟩⟩,⟨⟨Z565,Z4182,Z7704,Z565⟩,⟨(R u93 Z1536 93),Z5133,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2383 45),Z6140,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3263,Z6906,Z3263,Z3263⟩⟩,⟨⟨(R u32 (R u16 Z780 16) 32),(R Z4387 u87 87),Z7825,(R u32 (R u16 Z780 16) 32)⟩,⟨(R u36 Z1834 36),Z5296,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2529 49),Z6412,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3503,Z7123,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3568,Z7179,(R u1 Z16 1)⟩,⟨Z929,Z4479,Z929,Z929⟩,⟨Z1945,(R Z5356 u84 84),Z1945,Z1945⟩,⟨(R u49 Z2589 49),Z6502,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3761,Z7369,(R u1 Z195 1)⟩,⟨Z1309,(R Z4922 u86 86),Z1309,Z1309⟩,⟨Z2172,(R Z5572 u87 87),Z2172,Z2172⟩,⟨(R u113 Z2927 113),Z6636,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z498,Z4088,Z7584,Z498⟩,⟨(R u124 Z1449 124),(R Z5059 u87 87),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2303 45),Z5968,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3093 124),Z6814,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z593,Z4229,Z7739,Z593⟩,⟨(R u32 (R Z1628 u24 24) 32),(R Z5195 u84 84),(R u32 (R Z1628 u24 24) 32),(R u32 (R Z1628 u24 24) 32)⟩,⟨(R u16 Z2450 16),Z6217,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3323,Z6991,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,Z7243,(R u65 Z34 65)⟩,⟨(R (R Z984 u84 84) u87 87),Z4603,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1972,(R (R Z5424 u86 86) u87 87),Z1972,Z1972⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6537,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R u72 Z284 72),Z3842,Z7512,(R u72 Z284 72)⟩,⟨Z1347,(R Z4947 u84 84),Z1347,Z1347⟩,⟨Z2199,Z5633,Z2199,Z2199⟩,⟨(R u124 Z2976 124),Z6684,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z519,Z4122,Z7612,Z519⟩,⟨(R u93 Z1485 93),(R Z5087 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),Z6008,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6844,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z618,(R Z4266 u84 84),Z7771,Z618⟩,⟨(R Z1759 u100 100),(R Z5221 u86 86),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2492 49),Z6349,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3412,Z7022,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3677,Z7266,(R u65 Z68 65)⟩,⟨(R Z1014 u24 24),Z4671,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u39 Z2001 39),(R Z5479 u86 86),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 Z2762 120),Z6565,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u72 Z386 72),Z3878,Z7532,(R u72 Z386 72)⟩,⟨Z1376,(R Z4974 u87 87),Z1376,Z1376⟩,⟨Z2235,Z5692,Z2235,Z2235⟩,⟨(R Z3020 u60 60),Z6743,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z548,Z4156,Z7688,Z548⟩,⟨(R u32 (R u29 Z1501 29) 32),(R Z5113 u87 87),(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨(R u109 Z2356 109),Z6074,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3211,Z6868,Z3211,Z3211⟩⟩,⟨⟨Z722,(R Z4343 u86 86),Z7803,Z722⟩,⟨(R u36 Z1822 36),Z5249,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2516 113),Z6381,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3465,Z7091,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,Z7322,(R u65 Z115 65)⟩,⟨(R Z1169 u24 24),Z4730,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2116 109),(R Z5520 u87 87),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6597,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z462,Z4055,Z7549,Z462⟩,⟨Z1411,Z5023,Z1411,Z1411⟩,⟨(R u36 Z2260 36),Z5838,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3044,Z6793,Z3044,Z3044⟩⟩,⟨⟨Z569,Z4187,Z7714,Z569⟩,⟨(R u32 (R u29 Z1555 29) 32),Z5159,(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6154,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨(R u32 Z3274 32),Z6949,(R u32 Z3274 32),(R u32 Z3274 32)⟩⟩,⟨⟨(R u16 Z790 16),(R Z4402 u87 87),Z7833,(R u16 Z790 16)⟩,⟨(R u36 Z1838 36),Z5302,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2551 113),Z6422,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3512,Z7139,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,Z7206,(R u65 Z21 65)⟩,⟨(R Z933 u84 84),Z4494,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1949,(R Z5362 u84 84),Z1949,Z1949⟩,⟨(R u113 Z2603 113),Z6510,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3767,Z7377,(R u65 Z232 65)⟩,⟨Z1317,Z4928,Z1317,Z1317⟩,⟨Z2178,(R Z5580 u87 87),Z2178,Z2178⟩,⟨Z2942,Z6654,Z2942,Z2942⟩⟩,⟨⟨Z502,Z4098,Z7588,Z502⟩,⟨(R u29 Z1470 29),Z5066,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2310 45),Z5980,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3097 124),Z6830,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z600,Z4234,Z7747,Z600⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5202 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2456,Z6252,Z2456,Z2456⟩,⟨Z3335,Z6996,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,Z7249,(R u1 Z38 1)⟩,⟨Z991,Z4618,Z991,Z991⟩,⟨Z1976,(R Z5434 u86 86),Z1976,Z1976⟩,⟨(R u113 Z2713 113),Z6541,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3852,Z7516,(R Z298 u86 86)⟩,⟨Z1355,(R Z4954 u86 86),Z1355,Z1355⟩,⟨Z2211,Z5642,Z2211,Z2211⟩,⟨(R u124 Z2984 124),Z6704,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z533,(R Z4128 u84 84),Z7617,Z533⟩,⟨(R u93 Z1489 93),(R Z5093 u86 86),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),Z6016,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3158,Z6850,Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4294 u84 84),Z7778,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1763,(R Z5228 u87 87),Z1763,Z1763⟩,⟨(R u49 Z2502 49),Z6357,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3424,Z7039,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z87,Z3683,Z7278,Z87⟩,⟨(R u29 Z1051 29),Z4676,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u39 (R u36 Z2031 36) 39),(R Z5493 u86 86),(R u39 (R u36 Z2031 36) 39),(R u39 (R u36 Z2031 36) 39)⟩,⟨(R u120 Z2774 120),Z6573,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3882,Z7536,(R u88 (R u72 Z395 72) 88)⟩,⟨Z1383,Z4982,Z1383,Z1383⟩,⟨Z2239,Z5700,Z2239,Z2239⟩,⟨(R u124 Z3028 124),Z6751,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z556,Z4165,Z7694,Z556⟩,⟨(R u29 Z1505 29),Z5120,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2360 109),Z6099,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3234,Z6873,Z3234,Z3234⟩⟩,⟨⟨Z750,(R Z4350 u86 86),Z7808,Z750⟩,⟨(R u36 Z1826 36),Z5257,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2520 113),Z6392,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3473,Z7098,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3730,Z7344,(R u65 Z125 65)⟩,⟨(R Z1173 u24 24),(R Z4905 u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2133,(R Z5527 u87 87),Z2133,Z2133⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6606,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z475,(R Z4063 u86 86),Z7554,Z475⟩,⟨Z1415,Z5036,Z1415,Z1415⟩,⟨(R u124 Z2274 124),Z5852,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3081 124),Z6798,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z573,(R Z4195 u86 86),Z7722,Z573⟩,⟨(R u29 Z1565 29),Z5172,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6179,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨(R u120 Z3292 120),Z6953,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4415 u87 87),Z7846,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5314 u84 84) u86 86),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2555 113),Z6429,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3531,Z7146,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3579,Z7216,(R u65 Z25 65)⟩,⟨Z953,Z4507,Z953,Z953⟩,⟨Z1960,(R Z5398 u84 84),Z1960,Z1960⟩,⟨(R u113 Z2613 113),Z6518,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z257,Z3794,Z7490,Z257⟩,⟨Z1327,Z4935,Z1327,Z1327⟩,⟨Z2183,Z5593,Z2183,Z2183⟩,⟨Z2956,Z6664,Z2956,Z2956⟩⟩,⟨⟨Z506,Z4103,Z7597,Z506⟩,⟨(R u29 Z1475 29),Z5072,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2315 109),Z5992,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3101 124),Z6834,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z607,Z4247,Z7753,Z607⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5208 u86 86) u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2473,Z6260,Z2473,Z2473⟩,⟨Z3352,Z7008,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,Z7254,(R u1 Z42 1)⟩,⟨Z998,Z4650,Z998,Z998⟩,⟨(R u39 Z1984 39),(R Z5441 u86 86),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2731,Z6548,Z2731,Z2731⟩⟩,⟨⟨(R Z321 u8 8),Z3861,Z7520,(R Z321 u8 8)⟩,⟨Z1359,(R Z4961 u86 86),Z1359,Z1359⟩,⟨Z2215,Z5673,Z2215,Z2215⟩,⟨(R u124 Z2988 124),Z6717,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z539,(R Z4135 u87 87),Z7622,Z539⟩,⟨(R u93 Z1493 93),(R Z5100 u86 86),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2332 45),Z6024,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3182,Z6856,Z3182,Z3182⟩⟩,⟨⟨Z671,(R Z4310 u84 84),Z7789,Z671⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5234 u87 87),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2508 113),Z6365,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3452,Z7082,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3707,Z7286,(R u1 Z91 1)⟩,⟨(R Z1116 u24 24),Z4691,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u120 Z2070 120),(R Z5502 u86 86),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u39 Z2801 39),Z6580,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u1 Z408 1),Z3886,Z7541,(R u1 Z408 1)⟩,⟨Z1395,Z4989,Z1395,Z1395⟩,⟨Z2243,Z5797,Z2243,Z2243⟩,⟨(R u124 Z3032 124),Z6756,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z561,Z4169,Z7699,Z561⟩,⟨(R u29 Z1509 29),Z5126,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2364 109),Z6131,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3258,Z6877,Z3258,Z3258⟩⟩,⟨⟨(R Z773 u80 80),(R Z4366 u86 86),Z7816,(R Z773 u80 80)⟩,⟨(R u36 Z1830 36),Z5283,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2524 49),Z6400,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3493,Z7106,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3737,Z7353,(R u65 Z129 65)⟩,⟨(R u93 Z1281 93),Z4909,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2152,(R Z5553 u87 87),Z2152,Z2152⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6616,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z486,(R Z4068 u87 87),Z7560,Z486⟩,⟨Z1421,Z5042,Z1421,Z1421⟩,⟨(R u124 Z2284 124),Z5868,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u124 Z3085 124),Z6802,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u16 Z577 16),Z4203,Z7728,(R u16 Z577 16)⟩,⟨(R u29 Z1569 29),Z5178,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2412 109),Z6198,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u120 Z3298 120),Z6961,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4435,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1924,(R (R Z5335 u84 84) u87 87),Z1924,Z1924⟩,⟨Z2574,Z6447,Z2574,Z2574⟩,⟨Z3538,Z7154,Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3563,Z7166,(R u1 Z11 1)⟩,⟨Z894,Z4452,Z894,Z894⟩,⟨Z1937,(R Z5350 u84 84),Z1937,Z1937⟩,⟨(R u49 Z2579 49),Z6497,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z172 72),Z3758,Z7362,(R u72 Z172 72)⟩,⟨(R u93 Z1299 93),Z4919,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2161,(R Z5567 u87 87),Z2161,Z2161⟩,⟨Z2893,Z6630,Z2893,Z2893⟩⟩,⟨⟨Z495,Z4075,Z7581,Z495⟩,⟨(R Z1437 u60 60),Z5056,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2300 45),Z5962,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3090 124),Z6811,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u16 Z583 16),Z4226,Z7735,(R u16 Z583 16)⟩,⟨(R u32 (R u16 Z1612 16) 32),Z5192,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2435,Z6210,Z2435,Z2435⟩,⟨Z3317,Z6970,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,Z7239,(R u65 Z30 65)⟩,⟨Z962,Z4599,Z962,Z962⟩,⟨Z1968,(R (R Z5418 u86 86) u87 87),Z1968,Z1968⟩,⟨Z2628,Z6534,Z2628,Z2628⟩⟩,⟨⟨(R u72 Z275 72),Z3813,Z7496,(R u72 Z275 72)⟩,⟨Z1343,(R Z4943 u84 84),Z1343,Z1343⟩,⟨Z2188,Z5620,Z2188,Z2188⟩,⟨(R Z2970 u60 60),Z6678,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z511,Z4118,Z7608,Z511⟩,⟨(R u29 Z1481 29),(R Z5082 u84 84),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2320 109),Z6002,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6841,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z615,(R (R Z4256 u84 84) u86 86),Z7766,Z615⟩,⟨Z1737,(R Z5216 u86 86),Z1737,Z1737⟩,⟨(R Z2486 u80 80),Z6274,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3376,Z7015,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3672,Z7261,(R u65 Z65 65)⟩,⟨Z1009,Z4656,Z1009,Z1009⟩,⟨(R u39 Z1996 39),(R Z5449 u86 86),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2754,Z6560,Z2754,Z2754⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3875,Z7525,(R u88 (R u72 Z382 72) 88)⟩,⟨Z1369,(R Z4970 u87 87),Z1369,Z1369⟩,⟨Z2225,Z5687,Z2225,Z2225⟩,⟨Z2999,Z6735,Z2999,Z2999⟩⟩,⟨⟨Z545,Z4144,Z7628,Z545⟩,⟨(R u93 Z1498 93),(R Z5108 u87 87),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2337 45),Z6062,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3207,Z6864,Z3207,Z3207⟩⟩,⟨⟨(R Z719 u80 80),(R Z4334 u86 86),Z7798,(R Z719 u80 80)⟩,⟨(R u36 Z1819 36),Z5242,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2513 113),Z6376,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3460,Z7088,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3715,Z7312,(R u1 Z102 1)⟩,⟨Z1160,Z4706,Z1160,Z1160⟩,⟨(R u45 Z2084 45),(R Z5515 u87 87),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2818 120),Z6592,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4051,Z7546,(R u65 Z447 65)⟩,⟨Z1408,Z5000,Z1408,Z1408⟩,⟨(R u36 Z2253 36),Z5809,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3038,Z6768,Z3038,Z3038⟩⟩,⟨⟨(R u16 Z566 16),Z4183,Z7706,(R u16 Z566 16)⟩,⟨(R (R Z1552 u86 86) u96 96),Z5136,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6146,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3264,Z6921,Z3264,Z3264⟩⟩,⟨⟨(R u32 (R u16 Z783 16) 32),(R Z4395 u87 87),Z7827,(R u32 (R u16 Z783 16) 32)⟩,⟨(R u36 Z1835 36),Z5297,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u49 Z2530 49),Z6416,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3505,Z7129,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3569,Z7181,(R u1 Z18 1)⟩,⟨(R (R Z930 u84 84) u86 86),Z4480,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1946,(R Z5357 u84 84),Z1946,Z1946⟩,⟨(R u49 Z2590 49),Z6504,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3762,Z7370,(R u65 Z221 65)⟩,⟨Z1310,(R Z4923 u87 87),Z1310,Z1310⟩,⟨Z2173,(R Z5575 u87 87),Z2173,Z2173⟩,⟨(R u113 Z2928 113),Z6644,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z499,Z4094,Z7585,Z499⟩,⟨(R u124 Z1455 124),Z5060,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2305 45),Z5974,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3094 124),Z6815,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z594,Z4230,Z7740,Z594⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5196 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u16 Z2453 16),Z6224,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3325,Z6992,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3613,Z7245,Z35⟩,⟨(R (R Z985 u84 84) u87 87),Z4604,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1973,(R (R Z5425 u86 86) u87 87),Z1973,Z1973⟩,⟨(R u49 Z2682 49),Z6538,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3843,Z7513,(R u72 Z286 72)⟩,⟨Z1348,(R Z4951 u84 84),Z1348,Z1348⟩,⟨Z2203,Z5637,Z2203,Z2203⟩,⟨Z2978,Z6688,Z2978,Z2978⟩⟩,⟨⟨Z522,Z4123,Z7613,Z522⟩,⟨(R u93 Z1486 93),(R (R Z5088 u86 86) u87 87),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),Z6010,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6847,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4278 u84 84),Z7775,(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1760 u100 100),(R Z5222 u87 87),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2494 49),Z6350,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3413,Z7027,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3679,Z7269,(R u65 Z69 65)⟩,⟨(R Z1015 u24 24),Z4672,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u39 Z2002 39),(R Z5480 u86 86),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u120 Z2763 120),Z6568,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3879,Z7533,(R u88 (R u72 Z389 72) 88)⟩,⟨Z1380,(R Z4977 u87 87),Z1380,Z1380⟩,⟨Z2236,Z5693,Z2236,Z2236⟩,⟨(R Z3021 u60 60),Z6747,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z550,Z4162,Z7689,Z550⟩,⟨(R u32 (R u29 Z1502 29) 32),(R Z5114 u87 87),(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,⟨(R u109 Z2357 109),Z6076,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3216,Z6869,Z3216,Z3216⟩⟩,⟨⟨Z724,(R Z4345 u86 86),Z7804,Z724⟩,⟨(R u36 Z1823 36),Z5251,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2517 113),Z6382,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3470,Z7092,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3721,Z7325,(R u65 Z116 65)⟩,⟨(R Z1170 u24 24),Z4731,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z2121 109),(R Z5523 u87 87),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6600,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z471,Z4056,Z7551,Z471⟩,⟨Z1412,Z5024,Z1412,Z1412⟩,⟨(R Z2265 u60 60),Z5841,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3051,Z6795,Z3051,Z3051⟩⟩,⟨⟨(R u16 Z570 16),Z4188,Z7715,(R u16 Z570 16)⟩,⟨(R u32 (R u29 Z1556 29) 32),Z5160,(R u32 (R u29 Z1556 29) 32),(R u32 (R u29 Z1556 29) 32)⟩,⟨(R u45 Z2394 45),Z6156,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u32 Z3280 32),Z6950,(R u32 Z3280 32),(R u32 Z3280 32)⟩⟩,⟨⟨(R u32 (R u16 Z793 16) 32),(R Z4403 u87 87),Z7835,(R u32 (R u16 Z793 16) 32)⟩,⟨(R u36 Z1839 36),Z5305,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u113 Z2552 113),Z6424,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3527,Z7140,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,Z7207,(R u65 Z22 65)⟩,⟨(R Z934 u86 86),Z4495,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1950,(R Z5385 u84 84),Z1950,Z1950⟩,⟨(R u113 Z2604 113),Z6512,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3773,Z7379,(R u65 Z233 65)⟩,⟨Z1321,Z4930,Z1321,Z1321⟩,⟨Z2179,(R Z5586 u87 87),Z2179,Z2179⟩,⟨Z2946,Z6656,Z2946,Z2946⟩⟩,⟨⟨Z503,Z4099,Z7589,Z503⟩,⟨(R u29 Z1471 29),Z5067,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2312 45),Z5986,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3098 124),Z6831,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z601,Z4235,Z7748,Z601⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5203 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2466,Z6254,Z2466,Z2466⟩,⟨Z3337,Z7002,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,Z7250,(R u1 Z39 1)⟩,⟨Z992,Z4619,Z992,Z992⟩,⟨(R u39 Z1980 39),(R Z5436 u86 86),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u113 Z2714 113),Z6542,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z300,Z3854,Z7517,Z300⟩,⟨Z1356,(R Z4957 u86 86),Z1356,Z1356⟩,⟨Z2212,Z5645,Z2212,Z2212⟩,⟨(R u124 Z2985 124),Z6705,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z534,(R Z4130 u86 86),Z7618,Z534⟩,⟨(R u93 Z1490 93),(R Z5095 u86 86),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,Z6018,Z2329,Z2329⟩,⟨Z3169,Z6851,Z3169,Z3169⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4296 u84 84),Z7781,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1765,(R Z5229 u87 87),Z1765,Z1765⟩,⟨(R u49 Z2505 49),Z6358,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3427,Z7054,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z88,Z3684,Z7280,Z88⟩,⟨(R (R Z1091 u86 86) u87 87),Z4687,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u39 Z2032 39),(R Z5494 u86 86),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2777,Z6574,Z2777,Z2777⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3883,Z7538,(R u88 (R u72 Z398 72) 88)⟩,⟨Z1384,Z4984,Z1384,Z1384⟩,⟨Z2240,Z5701,Z2240,Z2240⟩,⟨(R u124 Z3029 124),Z6753,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z557,Z4166,Z7695,Z557⟩,⟨(R u29 Z1506 29),Z5121,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2361 109),Z6100,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3235,Z6874,Z3235,Z3235⟩⟩,⟨⟨Z767,(R Z4351 u86 86),Z7810,Z767⟩,⟨(R u36 Z1827 36),Z5278,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2521 113),Z6393,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3488,Z7099,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3732,Z7345,(R u65 Z126 65)⟩,⟨Z1174,(R Z4906 u86 86),Z1174,Z1174⟩,⟨Z2136,(R Z5530 u87 87),Z2136,Z2136⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6608,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z478,(R Z4064 u86 86),Z7556,Z478⟩,⟨Z1416,Z5037,Z1416,Z1416⟩,⟨(R u124 Z2278 124),Z5855,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3082 124),Z6799,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z574,(R Z4196 u86 86),Z7723,Z574⟩,⟨(R u29 Z1566 29),Z5173,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2398 45),Z6180,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3293,Z6956,Z3293,Z3293⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4418 u87 87),Z7847,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1905 109),(R (R Z5318 u84 84) u86 86),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2556 113),Z6430,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3533,Z7147,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3581,Z7220,(R u65 Z26 65)⟩,⟨Z954,Z4511,Z954,Z954⟩,⟨Z1961,(R Z5403 u84 84),Z1961,Z1961⟩,⟨(R u113 Z2614 113),Z6524,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z266,Z3797,Z7492,Z266⟩,⟨Z1328,Z4936,Z1328,Z1328⟩,⟨Z2184,Z5596,Z2184,Z2184⟩,⟨Z2964,Z6668,Z2964,Z2964⟩⟩,⟨⟨Z507,Z4104,Z7600,Z507⟩,⟨(R u29 Z1477 29),(R (R Z5074 u84 84) u87 87),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),Z5996,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3102 124),Z6836,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z611,Z4248,Z7754,Z611⟩,⟨Z1712,(R Z5209 u86 86),Z1712,Z1712⟩,⟨Z2482,Z6264,Z2482,Z2482⟩,⟨Z3353,Z7009,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,Z7257,(R u1 Z43 1)⟩,⟨Z999,Z4651,Z999,Z999⟩,⟨(R u39 Z1987 39),(R Z5442 u86 86),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2734,Z6550,Z2734,Z2734⟩⟩,⟨⟨(R u72 Z328 72),Z3866,Z7521,(R u72 Z328 72)⟩,⟨Z1360,(R Z4964 u86 86),Z1360,Z1360⟩,⟨Z2217,Z5674,Z2217,Z2217⟩,⟨Z2989,Z6720,Z2989,Z2989⟩⟩,⟨⟨Z541,(R Z4136 u87 87),Z7623,Z541⟩,⟨(R u93 Z1494 93),(R Z5101 u86 86),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2333 45),Z6026,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3183,Z6857,Z3183,Z3183⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4314 u86 86) u87 87),Z7790,(R u16 Z682 16)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5235,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2509 113),Z6366,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3454,Z7084,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3708,Z7291,(R u1 Z92 1)⟩,⟨(R Z1117 u24 24),Z4692,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u72 Z2071 72),(R Z5508 u86 86),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2805,Z6582,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z434 65),Z3887,Z7542,(R u65 Z434 65)⟩,⟨Z1396,Z4990,Z1396,Z1396⟩,⟨(R u36 Z2244 36),Z5800,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u124 Z3033 124),Z6757,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z562,Z4170,Z7700,Z562⟩,⟨(R u29 Z1510 29),Z5129,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2365 109),Z6132,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3259,Z6880,Z3259,Z3259⟩⟩,⟨⟨(R Z774 u80 80),(R Z4367 u86 86),Z7818,(R Z774 u80 80)⟩,⟨(R u36 Z1831 36),Z5284,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2525 49),Z6406,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3495,Z7119,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3738,Z7354,(R u65 Z130 65)⟩,⟨(R u93 Z1286 93),Z4912,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,(R Z5554 u87 87),Z2156,Z2156⟩,⟨(R u120 (R u88 Z2884 88) 120),Z6620,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z488,Z4070,Z7563,Z488⟩,⟨(R u32 Z1424 32),Z5045,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u124 Z2287 124),Z5954,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3086 124),Z6803,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u16 Z578 16),Z4204,Z7729,(R u16 Z578 16)⟩,⟨(R u93 Z1591 93),Z5181,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2420 109),Z6200,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u124 (R u120 Z3301 120) 124),Z6962,(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4442,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1925,(R (R Z5338 u84 84) u87 87),Z1925,Z1925⟩,⟨Z2575,Z6448,Z2575,Z2575⟩,⟨Z3539,Z7158,Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3564,Z7169,(R u1 Z12 1)⟩,⟨Z906,Z4467,Z906,Z906⟩,⟨Z1940,(R Z5351 u84 84),Z1940,Z1940⟩,⟨(R u49 Z2586 49),Z6498,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u72 Z178 72),Z3759,Z7363,(R u72 Z178 72)⟩,⟨Z1304,Z4920,Z1304,Z1304⟩,⟨Z2162,(R Z5570 u87 87),Z2162,Z2162⟩,⟨(R u49 Z2895 49),Z6632,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z496,Z4086,Z7582,Z496⟩,⟨Z1442,(R Z5057 u84 84),Z1442,Z1442⟩,⟨(R u45 Z2301 45),Z5964,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3091 124),Z6812,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u16 Z584 16),Z4227,Z7736,(R u16 Z584 16)⟩,⟨(R u32 (R u16 Z1616 16) 32),(R (R Z5193 u84 84) u86 86),(R u32 (R u16 Z1616 16) 32),(R u32 (R u16 Z1616 16) 32)⟩,⟨(R u16 Z2442 16),Z6212,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3319,Z6982,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,Z7241,(R u65 Z31 65)⟩,⟨Z982,Z4600,Z982,Z982⟩,⟨Z1969,(R (R Z5419 u86 86) u87 87),Z1969,Z1969⟩,⟨(R (R Z2650 u56 56) u60 60),Z6535,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u72 Z277 72),Z3823,Z7498,(R u72 Z277 72)⟩,⟨Z1344,(R Z4945 u84 84),Z1344,Z1344⟩,⟨Z2189,Z5623,Z2189,Z2189⟩,⟨(R u124 Z2973 124),Z6680,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z512,Z4119,Z7609,Z512⟩,⟨(R u29 Z1483 29),(R Z5083 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2321 109),Z6004,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6842,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4258 u84 84) u87 87),Z7769,(R Z616 u80 80)⟩,⟨Z1755,(R Z5217 u86 86),Z1755,Z1755⟩,⟨(R Z2487 u80 80),Z6288,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3380,Z7017,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3674,Z7262,(R u65 Z66 65)⟩,⟨(R Z1010 u24 24),Z4667,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u39 Z1998 39),(R Z5453 u86 86),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R Z2755 u56 56),Z6562,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u72 Z383 72),Z3876,Z7526,(R u72 Z383 72)⟩,⟨Z1370,(R Z4972 u87 87),Z1370,Z1370⟩,⟨Z2229,Z5688,Z2229,Z2229⟩,⟨Z3011,Z6737,Z3011,Z3011⟩⟩,⟨⟨Z546,Z4154,Z7629,Z546⟩,⟨(R u93 Z1499 93),(R Z5109 u87 87),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2338 45),Z6068,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3208,Z6865,Z3208,Z3208⟩⟩,⟨⟨(R Z720 u80 80),(R Z4335 u86 86),Z7799,(R Z720 u80 80)⟩,⟨(R u36 Z1820 36),Z5245,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2514 113),Z6378,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3462,Z7089,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3716,Z7314,(R u1 Z103 1)⟩,⟨Z1161,Z4707,Z1161,Z1161⟩,⟨(R u109 Z2110 109),(R Z5516 u87 87),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2839 u87 87) u103 103),Z6593,(R (R Z2839 u87 87) u103 103),(R (R Z2839 u87 87) u103 103)⟩⟩,⟨⟨Z455,Z4052,Z7547,Z455⟩,⟨Z1409,Z5001,Z1409,Z1409⟩,⟨Z2255,Z5810,Z2255,Z2255⟩,⟨Z3042,Z6772,Z3042,Z3042⟩⟩,⟨⟨Z567,Z4184,Z7707,Z567⟩,⟨Z1553,Z5137,Z1553,Z1553⟩,⟨(R u45 Z2385 45),Z6148,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3267,Z6946,Z3267,Z3267⟩⟩,⟨⟨(R u32 (R u16 Z787 16) 32),(R Z4400 u87 87),Z7829,(R u32 (R u16 Z787 16) 32)⟩,⟨(R u36 Z1836 36),Z5298,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u49 Z2531 49),Z6418,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3506,Z7137,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3570,Z7202,(R u65 Z19 65)⟩,⟨(R (R Z931 u84 84) u86 86),Z4487,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1947,(R Z5358 u84 84),Z1947,Z1947⟩,⟨(R u49 Z2591 49),Z6506,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3763,Z7371,(R u65 Z226 65)⟩,⟨Z1315,Z4924,Z1315,Z1315⟩,⟨Z2176,(R Z5576 u87 87),Z2176,Z2176⟩,⟨(R u113 Z2933 113),Z6648,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z500,Z4095,Z7586,Z500⟩,⟨(R (R Z1460 u84 84) u96 96),Z5061,(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨(R u45 Z2306 45),Z5976,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3095 124),Z6817,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z595,Z4231,Z7741,Z595⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5199 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u16 Z2454 16),Z6232,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3327,Z6994,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,Z7247,(R u1 Z36 1)⟩,⟨(R Z986 u84 84),Z4615,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1974,(R (R Z5426 u86 86) u87 87),Z1974,Z1974⟩,⟨Z2705,Z6539,Z2705,Z2705⟩⟩,⟨⟨(R u72 Z288 72),Z3847,Z7514,(R u72 Z288 72)⟩,⟨Z1349,(R (R Z4952 u86 86) u87 87),Z1349,Z1349⟩,⟨Z2209,Z5638,Z2209,Z2209⟩,⟨Z2979,Z6692,Z2979,Z2979⟩⟩,⟨⟨Z524,Z4124,Z7614,Z524⟩,⟨(R u93 Z1487 93),(R Z5089 u86 86),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),Z6012,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6848,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4280 u84 84),Z7776,(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1761 u100 100),(R Z5223 u87 87),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2496 49),Z6351,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3417,Z7029,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,Z7274,(R u65 Z70 65)⟩,⟨(R u29 Z1044 29),Z4674,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z2003 39),(R Z5488 u86 86),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u120 Z2771 120),Z6570,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3880,Z7534,(R u88 (R u72 Z391 72) 88)⟩,⟨Z1381,(R Z4978 u87 87),Z1381,Z1381⟩,⟨Z2237,Z5696,Z2237,Z2237⟩,⟨(R Z3023 u60 60),Z6748,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z551,Z4163,Z7691,Z551⟩,⟨(R u32 (R u29 Z1503 29) 32),Z5115,(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,⟨(R u109 Z2358 109),Z6078,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3232,Z6870,Z3232,Z3232⟩⟩,⟨⟨(R u16 Z729 16),(R Z4346 u86 86),Z7805,(R u16 Z729 16)⟩,⟨(R u36 Z1824 36),Z5253,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2518 113),Z6383,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3471,Z7094,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3722,Z7327,(R u65 Z117 65)⟩,⟨(R Z1171 u24 24),Z4732,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z2122 109),(R Z5525 u87 87),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2874 120),Z6602,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z472,(R Z4058 u84 84),Z7552,Z472⟩,⟨Z1413,Z5027,Z1413,Z1413⟩,⟨(R u124 Z2271 124),Z5845,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3079 124),Z6796,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4190 u84 84),Z7717,(R u16 Z571 16)⟩,⟨(R u32 (R u29 Z1557 29) 32),Z5163,(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,⟨(R u45 Z2395 45),Z6168,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R Z3285 u56 56) u60 60),Z6951,(R (R Z3285 u56 56) u60 60),(R (R Z3285 u56 56) u60 60)⟩⟩,⟨⟨(R u32 (R u16 Z796 16) 32),(R Z4404 u87 87),Z7844,(R u32 (R u16 Z796 16) 32)⟩,⟨(R u36 Z1840 36),Z5306,(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R u113 Z2553 113),Z6426,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3528,Z7144,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3577,Z7208,(R u65 Z23 65)⟩,⟨Z936,Z4496,Z936,Z936⟩,⟨Z1951,(R Z5389 u84 84),Z1951,Z1951⟩,⟨(R u113 Z2605 113),Z6513,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z244,Z3774,Z7382,Z244⟩,⟨Z1322,Z4931,Z1322,Z1322⟩,⟨Z2181,Z5589,Z2181,Z2181⟩,⟨Z2952,Z6658,Z2952,Z2952⟩⟩,⟨⟨Z504,Z4100,Z7592,Z504⟩,⟨(R u29 Z1473 29),Z5068,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),Z5988,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3099 124),Z6832,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z605,Z4236,Z7749,Z605⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5206 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2467,Z6255,Z2467,Z2467⟩,⟨Z3339,Z7003,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,Z7251,(R u1 Z40 1)⟩,⟨Z993,Z4620,Z993,Z993⟩,⟨(R u39 Z1981 39),(R Z5437 u86 86),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u113 Z2719 113),Z6544,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z314,Z3855,Z7518,Z314⟩,⟨Z1357,(R Z4959 u86 86),Z1357,Z1357⟩,⟨Z2213,Z5646,Z2213,Z2213⟩,⟨(R u124 Z2986 124),Z6708,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z536,(R Z4131 u86 86),Z7620,Z536⟩,⟨(R u93 Z1491 93),(R Z5096 u86 86),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),Z6020,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3180,Z6852,Z3180,Z3180⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4306 u84 84),Z7782,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u39 (R u36 Z1770 36) 39),(R Z5230 u87 87),(R u39 (R u36 Z1770 36) 39),(R u39 (R u36 Z1770 36) 39)⟩,⟨(R u113 Z2506 113),Z6360,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3430,Z7057,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3686,Z7284,(R u1 Z89 1)⟩,⟨Z1105,Z4688,Z1105,Z1105⟩,⟨(R u39 (R u36 Z2035 36) 39),(R Z5498 u86 86),(R u39 (R u36 Z2035 36) 39),(R u39 (R u36 Z2035 36) 39)⟩,⟨(R Z2785 u86 86),Z6576,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3884,Z7539,(R (R u72 Z401 72) u80 80)⟩,⟨Z1385,Z4985,Z1385,Z1385⟩,⟨Z2241,Z5707,Z2241,Z2241⟩,⟨(R u124 Z3030 124),Z6754,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z559,Z4167,Z7696,Z559⟩,⟨(R u29 Z1507 29),Z5122,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2362 109),Z6126,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3237,Z6875,Z3237,Z3237⟩⟩,⟨⟨(R Z771 u80 80),(R Z4352 u86 86),Z7811,(R Z771 u80 80)⟩,⟨(R u36 Z1828 36),Z5279,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2522,Z6396,Z2522,Z2522⟩,⟨Z3489,Z7102,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,Z7347,(R u65 Z127 65)⟩,⟨Z1254,(R Z4907 u87 87),Z1254,Z1254⟩,⟨Z2150,(R Z5531 u87 87),Z2150,Z2150⟩,⟨(R u120 Z2880 120),Z6610,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z481,(R Z4066 u87 87),Z7557,Z481⟩,⟨(R u32 Z1418 32),Z5040,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u124 Z2280 124),Z5856,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3083 124),Z6800,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z575,(R Z4198 u87 87),Z7725,Z575⟩,⟨(R u29 Z1567 29),Z5176,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2409 109),Z6189,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u124 (R u120 Z3295 120) 124),Z6958,(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4419 u87 87),Z7848,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1906 109),(R (R Z5322 u84 84) u86 86),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2557 113),Z6431,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3534,Z7151,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3582,Z7221,(R u65 Z27 65)⟩,⟨Z957,Z4595,Z957,Z957⟩,⟨Z1962,(R Z5410 u84 84),Z1962,Z1962⟩,⟨(R u113 Z2615 113),Z6528,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z267,Z3800,Z7493,Z267⟩,⟨Z1329,(R (R Z4938 u84 84) u87 87),Z1329,Z1329⟩,⟨Z2185,Z5597,Z2185,Z2185⟩,⟨Z2965,Z6670,Z2965,Z2965⟩⟩,⟨⟨Z508,Z4114,Z7604,Z508⟩,⟨(R u29 Z1478 29),(R Z5075 u84 84),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2317 109),Z5998,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3103 124),Z6838,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4251,Z7758,(R Z612 u80 80)⟩,⟨(R u36 Z1723 36),(R Z5210 u86 86),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2483 u80 80),Z6266,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3357,Z7010,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3654,Z7258,(R u1 Z44 1)⟩,⟨Z1003,Z4652,Z1003,Z1003⟩,⟨(R u39 Z1989 39),(R Z5445 u86 86),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2742,Z6552,Z2742,Z2742⟩⟩,⟨⟨(R u72 Z331 72),Z3868,Z7522,(R u72 Z331 72)⟩,⟨Z1362,(R Z4965 u86 86),Z1362,Z1362⟩,⟨Z2220,Z5675,Z2220,Z2220⟩,⟨Z2990,Z6723,Z2990,Z2990⟩⟩,⟨⟨Z542,Z4138,Z7624,Z542⟩,⟨(R u93 Z1495 93),(R Z5102 u87 87),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),Z6028,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3202,Z6858,Z3202,Z3202⟩⟩,⟨⟨Z696,(R (R Z4315 u86 86) u87 87),Z7793,Z696⟩,⟨(R (R Z1814 u100 100) u103 103),Z5238,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2510 113),Z6368,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3455,Z7085,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3710,Z7309,(R u1 Z99 1)⟩,⟨(R Z1118 u24 24),Z4702,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u120 (R u72 Z2072 72) 120),(R Z5509 u87 87),(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨(R u39 Z2806 39),Z6584,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨(R u65 Z440 65),Z3888,Z7543,(R u65 Z440 65)⟩,⟨Z1402,Z4993,Z1402,Z1402⟩,⟨Z2246,Z5801,Z2246,Z2246⟩,⟨(R u124 Z3034 124),Z6758,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z563,Z4171,Z7702,Z563⟩,⟨(R u93 Z1532 93),Z5131,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2381,Z6134,Z2381,Z2381⟩,⟨Z3260,Z6882,Z3260,Z3260⟩⟩,⟨⟨Z776,(R Z4370 u87 87),Z7819,Z776⟩,⟨(R u36 Z1832 36),Z5292,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u49 Z2526 49),Z6408,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3498,Z7120,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z141,Z3739,Z7355,Z141⟩,⟨(R u93 Z1287 93),Z4914,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2157,(R Z5557 u87 87),Z2157,Z2157⟩,⟨(R u120 (R u88 Z2885 88) 120),Z6625,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z489,Z4071,Z7578,Z489⟩,⟨(R u32 Z1425 32),Z5046,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2290 u100 100),Z5956,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u124 Z3087 124),Z6805,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z579,Z4218,Z7730,Z579⟩,⟨(R u93 Z1592 93),Z5182,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2421 109),Z6202,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u124 Z3302 124),Z6963,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4447,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1927,(R Z5340 u84 84),Z1927,Z1927⟩,⟨(R u49 Z2576 49),Z6494,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3540,Z7162,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3566,Z7177,(R u1 Z15 1)⟩,⟨Z907,Z4478,Z907,Z907⟩,⟨Z1943,(R Z5354 u84 84),Z1943,Z1943⟩,⟨(R u49 Z2588 49),Z6500,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3760,Z7364,(R (R Z191 u84 84) u100 100)⟩,⟨Z1307,(R Z4921 u84 84),Z1307,Z1307⟩,⟨Z2170,(R Z5571 u87 87),Z2170,Z2170⟩,⟨(R u113 Z2921 113),Z6634,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z497,Z4087,Z7583,Z497⟩,⟨(R u124 Z1443 124),(R Z5058 u86 86),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2302 45),Z5966,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3092 124),Z6813,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z585,Z4228,Z7738,Z585⟩,⟨(R u32 (R u16 Z1625 16) 32),(R (R Z5194 u84 84) u87 87),(R u32 (R u16 Z1625 16) 32),(R u32 (R u16 Z1625 16) 32)⟩,⟨(R u16 Z2445 16),Z6214,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3320,Z6988,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,Z7242,(R u65 Z32 65)⟩,⟨(R (R Z983 u84 84) u87 87),Z4602,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1971,(R (R Z5422 u86 86) u87 87),Z1971,Z1971⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6536,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z282,Z3830,Z7500,Z282⟩,⟨Z1345,(R Z4946 u84 84),Z1345,Z1345⟩,⟨Z2197,Z5624,Z2197,Z2197⟩,⟨(R u124 Z2975 124),Z6682,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z518,Z4120,Z7611,Z518⟩,⟨(R u93 Z1484 93),(R Z5086 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),Z6006,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6843,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4262 u84 84),Z7770,(R Z617 u80 80)⟩,⟨Z1756,(R Z5220 u86 86),Z1756,Z1756⟩,⟨(R u49 Z2490 49),Z6292,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3382,Z7018,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3675,Z7264,(R u65 Z67 65)⟩,⟨(R Z1011 u24 24),Z4668,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u39 Z1999 39),(R Z5476 u86 86),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R Z2757 u56 56),Z6564,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3877,Z7531,(R u88 (R u72 Z385 72) 88)⟩,⟨Z1375,(R Z4973 u87 87),Z1375,Z1375⟩,⟨Z2232,Z5691,Z2232,Z2232⟩,⟨Z3018,Z6742,Z3018,Z3018⟩⟩,⟨⟨Z547,Z4155,Z7631,Z547⟩,⟨Z1500,(R Z5110 u87 87),Z1500,Z1500⟩,⟨(R u45 Z2339 45),Z6070,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3209,Z6866,Z3209,Z3209⟩⟩,⟨⟨(R Z721 u80 80),(R Z4336 u86 86),Z7802,(R Z721 u80 80)⟩,⟨(R u36 Z1821 36),Z5246,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2515 113),Z6380,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3464,Z7090,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3718,Z7321,(R u1 Z104 1)⟩,⟨Z1167,Z4708,Z1167,Z1167⟩,⟨(R u109 Z2115 109),(R Z5519 u87 87),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2867 120),Z6596,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z459,Z4054,Z7548,Z459⟩,⟨Z1410,Z5022,Z1410,Z1410⟩,⟨(R u36 Z2257 36),Z5816,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3043,Z6778,Z3043,Z3043⟩⟩,⟨⟨Z568,Z4186,Z7711,Z568⟩,⟨(R u32 (R u29 Z1554 29) 32),Z5158,(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨(R u45 Z2386 45),Z6150,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u32 Z3268 32),Z6948,(R u32 Z3268 32),(R u32 Z3268 32)⟩⟩,⟨⟨(R u32 (R u16 Z789 16) 32),(R Z4401 u87 87),Z7831,(R u32 (R u16 Z789 16) 32)⟩,⟨(R u36 Z1837 36),Z5301,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2550 113),Z6420,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3510,Z7138,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,Z7204,(R u65 Z20 65)⟩,⟨(R (R Z932 u84 84) u86 86),Z4488,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1948,(R Z5361 u84 84),Z1948,Z1948⟩,⟨(R u113 Z2602 113),Z6508,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3764,Z7376,(R u65 Z227 65)⟩,⟨Z1316,Z4925,Z1316,Z1316⟩,⟨Z2177,(R Z5579 u87 87),Z2177,Z2177⟩,⟨(R u113 Z2934 113),Z6652,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z501,Z4096,Z7587,Z501⟩,⟨(R u29 Z1469 29),Z5064,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2308 45),Z5978,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3096 124),Z6829,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z599,Z4232,Z7742,Z599⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5201 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u16 Z2455 16),Z6244,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3333,Z6995,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,Z7248,(R u1 Z37 1)⟩,⟨(R Z988 u87 87),Z4616,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1975,(R (R Z5430 u86 86) u87 87),Z1975,Z1975⟩,⟨(R u113 Z2708 113),Z6540,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z291,Z3850,Z7515,Z291⟩,⟨Z1354,(R Z4953 u86 86),Z1354,Z1354⟩,⟨Z2210,Z5641,Z2210,Z2210⟩,⟨(R u124 Z2983 124),Z6700,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z531,(R Z4126 u84 84),Z7615,Z531⟩,⟨(R u93 Z1488 93),(R Z5090 u86 86),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),Z6014,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6849,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4286 u84 84),Z7777,(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1762 u100 100),(R Z5226 u87 87),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2497 49),Z6352,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3422,Z7033,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3682,Z7277,(R u65 Z71 65)⟩,⟨(R u29 Z1050 29),Z4675,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2030,(R Z5489 u86 86),Z2030,Z2030⟩,⟨(R u120 Z2772 120),Z6572,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u72 Z392 72),Z3881,Z7535,(R u72 Z392 72)⟩,⟨Z1382,Z4979,Z1382,Z1382⟩,⟨Z2238,Z5697,Z2238,Z2238⟩,⟨(R u124 Z3026 124),Z6750,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z555,Z4164,Z7692,Z555⟩,⟨(R u32 (R u29 Z1504 29) 32),Z5118,(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩,⟨(R u109 Z2359 109),Z6082,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3233,Z6871,Z3233,Z3233⟩⟩,⟨⟨Z741,(R Z4347 u86 86),Z7807,Z741⟩,⟨(R u36 Z1825 36),Z5256,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2519 113),Z6385,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3472,Z7096,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3724,Z7343,(R u65 Z118 65)⟩,⟨(R Z1172 u24 24),Z4904,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2128 109),(R Z5526 u87 87),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 (R u88 Z2875 88) 120),Z6604,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z473,(R Z4062 u86 86),Z7553,Z473⟩,⟨(R u32 Z1414 32),Z5028,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2272,Z5846,Z2272,Z2272⟩,⟨(R u124 Z3080 124),Z6797,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u16 Z572 16),(R Z4194 u86 86),Z7718,(R u16 Z572 16)⟩,⟨(R u29 Z1564 29),Z5164,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6177,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨(R u124 Z3291 124),Z6952,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z4414 u87 87),Z7845,(R u16 (R Z799 u8 8) 16)⟩,⟨(R u36 Z1841 36),Z5312,(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨(R u113 Z2554 113),Z6428,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3530,Z7145,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,Z7209,(R u65 Z24 65)⟩,⟨Z941,Z4506,Z941,Z941⟩,⟨Z1957,(R Z5397 u84 84),Z1957,Z1957⟩,⟨(R u113 Z2612 113),Z6514,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z247,Z3793,Z7390,Z247⟩,⟨Z1323,Z4932,Z1323,Z1323⟩,⟨Z2182,Z5592,Z2182,Z2182⟩,⟨Z2953,Z6660,Z2953,Z2953⟩⟩,⟨⟨Z505,Z4102,Z7596,Z505⟩,⟨(R u29 Z1474 29),Z5071,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2314 109),Z5990,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3100 124),Z6833,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z606,Z4246,Z7750,Z606⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5207 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2472,Z6256,Z2472,Z2472⟩,⟨Z3351,Z7004,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,Z7252,(R u1 Z41 1)⟩,⟨Z997,Z4649,Z997,Z997⟩,⟨(R u39 Z1983 39),(R Z5438 u86 86),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2720 113),Z6546,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3857,Z7519,(R u39 Z320 39)⟩,⟨Z1358,(R Z4960 u86 86),Z1358,Z1358⟩,⟨Z2214,Z5652,Z2214,Z2214⟩,⟨(R u124 Z2987 124),Z6712,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z537,(R Z4134 u87 87),Z7621,Z537⟩,⟨(R u93 Z1492 93),(R Z5097 u86 86),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),Z6022,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3181,Z6855,Z3181,Z3181⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4308 u84 84),Z7786,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1811,(R Z5233 u87 87),Z1811,Z1811⟩,⟨(R u113 Z2507 113),Z6362,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3451,Z7063,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3688,Z7285,(R u1 Z90 1)⟩,⟨Z1114,Z4689,Z1114,Z1114⟩,⟨(R u36 Z2041 36),(R Z5501 u86 86),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2787,Z6578,Z2787,Z2787⟩⟩,⟨⟨Z406,Z3885,Z7540,Z406⟩,⟨Z1394,Z4986,Z1394,Z1394⟩,⟨Z2242,Z5796,Z2242,Z2242⟩,⟨(R u124 Z3031 124),Z6755,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z560,Z4168,Z7697,Z560⟩,⟨(R u29 Z1508 29),Z5125,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2363 109),Z6130,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3256,Z6876,Z3256,Z3256⟩⟩,⟨⟨(R Z772 u80 80),(R Z4362 u86 86),Z7814,(R Z772 u80 80)⟩,⟨(R u36 Z1829 36),Z5280,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u49 Z2523 49),Z6399,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3491,Z7103,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,Z7349,(R u65 Z128 65)⟩,⟨(R u29 Z1255 29),Z4908,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2151,(R Z5552 u87 87),Z2151,Z2151⟩,⟨(R u120 (R u88 Z2881 88) 120),Z6614,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z483,(R Z4067 u87 87),Z7559,Z483⟩,⟨(R u32 Z1419 32),Z5041,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2281,Z5862,Z2281,Z2281⟩,⟨(R u124 Z3084 124),Z6801,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u16 Z576 16),Z4202,Z7726,(R u16 Z576 16)⟩,⟨(R u29 Z1568 29),Z5177,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2411 109),Z6192,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u124 Z3296 124),Z6960,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4422,Z7852,(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1920 u103 103),(R (R Z5325 u84 84) u86 86),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2558 113),Z6444,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3536,Z7152,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,Z7222,(R u65 Z28 65)⟩,⟨Z959,Z4596,Z959,Z959⟩,⟨Z1963,(R Z5411 u84 84),Z1963,Z1963⟩,⟨(R u113 Z2616 113),Z6532,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3803,Z7494,(R Z269 u8 8)⟩,⟨Z1330,(R Z4939 u84 84),Z1330,Z1330⟩,⟨Z2186,Z5618,Z2186,Z2186⟩,⟨(R Z2967 u60 60),Z6672,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z509,Z4115,Z7606,Z509⟩,⟨(R u29 Z1479 29),(R Z5076 u84 84),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2318 109),Z6000,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3104 124),Z6839,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R Z613 u80 80),Z4252,Z7761,(R Z613 u80 80)⟩,⟨Z1729,(R Z5213 u86 86),Z1729,Z1729⟩,⟨(R Z2484 u80 80),Z6268,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3373,Z7011,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3656,Z7259,(R u65 Z63 65)⟩,⟨Z1004,Z4654,Z1004,Z1004⟩,⟨(R u39 Z1990 39),(R Z5447 u86 86),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2744,Z6554,Z2744,Z2744⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z3873,Z7523,(R (R Z352 u87 87) u103 103)⟩,⟨Z1363,(R Z4966 u87 87),Z1363,Z1363⟩,⟨Z2223,Z5678,Z2223,Z2223⟩,⟨Z2991,Z6725,Z2991,Z2991⟩⟩,⟨⟨Z543,Z4142,Z7625,Z543⟩,⟨(R u93 Z1496 93),(R Z5103 u87 87),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2335 45),Z6046,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3205,Z6862,Z3205,Z3205⟩⟩,⟨⟨Z715,(R Z4319 u86 86),Z7795,Z715⟩,⟨(R Z1815 u100 100),Z5240,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2511 113),Z6370,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3456,Z7086,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3712,Z7310,(R u1 Z100 1)⟩,⟨(R Z1119 u24 24),Z4703,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u120 (R u72 Z2076 72) 120),(R Z5512 u87 87),(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨(R u39 Z2807 39),Z6586,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u65 Z441 65),Z3891,Z7544,(R u65 Z441 65)⟩,⟨Z1406,Z4996,Z1406,Z1406⟩,⟨(R u36 Z2247 36),Z5802,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u124 Z3035 124),Z6761,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z564,Z4172,Z7703,Z564⟩,⟨(R u93 Z1533 93),Z5132,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2382,Z6138,Z2382,Z2382⟩,⟨Z3261,Z6893,Z3261,Z3261⟩⟩,⟨⟨(R u16 Z778 16),(R Z4386 u87 87),Z7823,(R u16 Z778 16)⟩,⟨(R u36 Z1833 36),Z5293,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u49 Z2527 49),Z6409,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3500,Z7122,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3741,Z7356,(R u36 Z161 36)⟩,⟨(R u93 Z1292 93),Z4915,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2158,(R Z5558 u87 87),Z2158,Z2158⟩,⟨(R u120 (R u88 Z2886 88) 120),Z6626,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z491,Z4072,Z7579,Z491⟩,⟨Z1427,Z5049,Z1427,Z1427⟩,⟨(R u45 Z2297 45),Z5958,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3088 124),Z6807,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z581,Z4219,Z7733,Z581⟩,⟨(R u93 Z1595 93),Z5185,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2424 109),Z6204,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u120 Z3304 120),Z6966,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4450,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1928,(R Z5343 u84 84),Z1928,Z1928⟩,⟨(R u49 Z2577 49),Z6495,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3542,Z7163,Z3542,Z3542⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35910 ok35910)
