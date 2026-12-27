import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s40737 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577847487) (lf 8781587005880947834894) (lf 57349)) (node (lf 7896026205551489900678) (lf 864783491928686632) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802102669463) (lf 6641539521041959993372) (lf 135802102669463) (lf 135802102669463)) (node (lf 1008921229187940496) (lf 698140415144149006) (lf 1008921229187940496) (lf 1008921229187940496))) (node (node (lf 1122313) (lf 3326245) (lf 107763280150566) (lf 1122313)) (node (lf 88253503491431971867082756) (lf 864791188510081078) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1466539) (lf 7527046288075924013086) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 1071946881670430756) (lf 6510321693) (lf 6510321693))) (node (node (lf 112709673787525) (lf 3539297) (lf 8707755005684329529380) (lf 112709673787525)) (node (lf 128104447402121) (lf 6420178585559972954128) (lf 128104447402121) (lf 128104447402121)) (node (lf 125907840311429) (lf 6715398563727063498796) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676933) (lf 17181638779) (lf 15906676933) (lf 15906676933))) (node (node (lf 14161191059) (lf 819738699561877528) (lf 8707800060372300988486) (lf 14161191059)) (node (lf 4362444841) (lf 6420169582758764707864) (lf 4362444841) (lf 4362444841)) (node (lf 1679563) (lf 7527172400960118521908) (lf 1679563) (lf 1679563)) (node (lf 1958119) (lf 7674737322161552801800) (lf 1958119) (lf 1958119)))) (node (node (node (lf 1335435) (lf 3293443) (lf 7674593213570546450452) (lf 1335435)) (node (lf 119309428007063) (lf 819749693805658147) (lf 119309428007063) (lf 119309428007063)) (node (lf 3825655861) (lf 6641602571436743295004) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 828747553519894548) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 110511187370119) (lf 3522871) (lf 135252279214136) (lf 110511187370119)) (node (lf 8412490009117514285188) (lf 963875879145439267) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12685058205) (lf 8264961087021922041886) (lf 12685058205) (lf 12685058205)) (node (lf 193520556818524) (lf 1071957876786708536) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 25840603766799) (lf 3424633) (lf 8781532975879558823974) (lf 25840603766799)) (node (lf 11745452171) (lf 756683907872915472) (lf 11745452171) (lf 11745452171)) (node (lf 13490512007) (lf 819749695819005996) (lf 13490512007) (lf 13490512007)) (node (lf 16040927463) (lf 972855593964519432) (lf 16040927463) (lf 16040927463))) (node (node (lf 83418980840614172431630340) (lf 774708756574732316) (lf 1098997070293794896) (lf 83418980840614172431630340)) (node (lf 12148170899) (lf 711652309645639704) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114897932) (lf 8265042170506912530496) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16443662547) (lf 1071975467697684488) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 9463472261) (lf 3244301) (lf 108861718052886) (lf 9463472261)) (node (lf 1269899) (lf 1008900885470511148) (lf 1269899) (lf 1269899)) (node (lf 3825541145) (lf 7379508363183486566428) (lf 3825541145) (lf 3825541145)) (node (lf 1108004270019068102) (lf 936833944711200790) (lf 1108004270019068102) (lf 1108004270019068102))) (node (node (lf 7379454317793767399558) (lf 3162439) (lf 135253218738246) (lf 7379454317793767399558)) (node (lf 127005875298439) (lf 117653516222531) (lf 127005875298439) (lf 127005875298439)) (node (lf 12819292335) (lf 7084324435803647606824) (lf 12819292335) (lf 12819292335)) (node (lf 843811) (lf 140750642962500) (lf 843811) (lf 843811))) (node (node (lf 11745222795) (lf 774698303698001936) (lf 1153029269094957112) (lf 11745222795)) (node (lf 1062944631225090188) (lf 7527055287578597376016) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 57729796874249) (lf 6715425586424339398702) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608430249) (lf 114358336749576) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 17044108140563) (lf 963856087936163868) (lf 17044108140563) (lf 17044108140563)) (node (lf 101716973740197) (lf 7527046284777389129752) (lf 101716973740197) (lf 101716973740197)) (node (lf 16040730827) (lf 738675560167014408) (lf 16040730827) (lf 16040730827)) (node (lf 7986798679) (lf 14496661516) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 2617368583) (lf 3424537) (lf 8707800033984021921814) (lf 2617368583)) (node (lf 10551960982613777399830) (lf 963865983540813870) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516157) (lf 7896125283639350624284) (lf 516157) (lf 516157)) (node (lf 761931) (lf 1769627) (lf 761931) (lf 761931))) (node (node (lf 42333143965709) (lf 3539285) (lf 17181769832) (lf 42333143965709)) (node (lf 57727112241161) (lf 7895891089861657165840) (lf 57727112241161) (lf 57727112241161)) (node (lf 614467) (lf 7084369471799921393704) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 140750776918086) (lf 1990819) (lf 1990819))) (node (node (lf 5435957257) (lf 918841536031588368) (lf 1153030369411907652) (lf 5435957257)) (node (lf 855780147877691534) (lf 7527136352371890192400) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 128107668906181) (lf 7527172397661583638574) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693645) (lf 6789149491433807593480) (lf 7315693645) (lf 7315693645))) (node (node (lf 100615985504407) (lf 900809546275553310) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857885867424645268) (lf 7084369463003828371480) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5436448841) (lf 698140415009931276) (lf 5436448841) (lf 5436448841)) (node (lf 206716105719864) (lf 14496677902) (lf 206716105719864) (lf 206716105719864))))) (node (node (node (node (lf 548883) (lf 17181819070) (lf 90169885884436) (lf 548883)) (node (lf 31337759301653) (lf 918841537642201128) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015642742935) (lf 7526983236581629083676) (lf 105015642742935) (lf 105015642742935)) (node (lf 16309215443) (lf 828747553117241358) (lf 16309215443) (lf 16309215443))) (node (node (lf 40133852274697) (lf 3309863) (lf 130853024677926) (lf 40133852274697)) (node (lf 88255274414894044026257412) (lf 1008906378532118582) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1548349) (lf 6641611579735509680158) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 891803996086911014) (lf 15101305037) (lf 15101305037))) (node (node (lf 95118293049477) (lf 3195245) (lf 1044953871812460580) (lf 95118293049477)) (node (lf 128105521160329) (lf 7379409277394614468624) (lf 128105521160329) (lf 128105521160329)) (node (lf 1026930679425286276) (lf 783720898799976492) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15369543845) (lf 1108013062084804712) (lf 15369543845) (lf 15369543845))) (node (node (lf 1220629) (lf 900809545872900120) (lf 1062968272603676742) (lf 1220629)) (node (lf 532525) (lf 7379400274593406222360) (lf 532525) (lf 532525)) (node (lf 1663115) (lf 7527136373262611120182) (lf 1663115) (lf 1663115)) (node (lf 7449976937) (lf 8781541966586139164680) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 1153030366190682132) (lf 7158066364012550996100)) (node (lf 119309428007049) (lf 864785690951942188) (lf 119309428007049) (lf 119309428007049)) (node (lf 31339772715033) (lf 7527046286976412385308) (lf 31339772715033) (lf 31339772715033)) (node (lf 12618104419007622332438) (lf 118757658886164) (lf 12618104419007622332438) (lf 12618104419007622332438))) (node (node (lf 110510650499205) (lf 3350935) (lf 14497120324) (lf 110510650499205)) (node (lf 30239724216359) (lf 1008913531800387648) (lf 30239724216359) (lf 30239724216359)) (node (lf 1548445) (lf 7896071241543333707806) (lf 1548445) (lf 1548445)) (node (lf 123709890961617) (lf 118760409694235) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 9961448974183116652550) (lf 3219847) (lf 8707755006783841157158) (lf 9961448974183116652550)) (node (lf 3020201997) (lf 6641602564839673528336) (lf 3020201997) (lf 3020201997)) (node (lf 14430036103) (lf 7527136367765052981292) (lf 14430036103) (lf 14430036103)) (node (lf 16577847527) (lf 6124985639985762959368) (lf 16577847527) (lf 16577847527))) (node (node (lf 99516339626131) (lf 783712101566103580) (lf 9003074071839315427408) (lf 99516339626131)) (node (lf 16308920467) (lf 6420223625954293252120) (lf 16308920467) (lf 16308920467)) (node (lf 130305886871749) (lf 963875879145603136) (lf 130305886871749) (lf 130305886871749)) (node (lf 16309182643) (lf 9003083039456151584776) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 10000375941) (lf 3244303) (lf 129752439291926) (lf 10000375941)) (node (lf 10478164998020038606868) (lf 810743594935025710) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 101717107974297) (lf 7527091322972686172188) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108003719927611542) (lf 140747555692566) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 9597722763) (lf 3293511) (lf 129756331606096) (lf 9597722763)) (node (lf 8486322021408760414342) (lf 1008923977362178134) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1564847) (lf 7895981175048344272936) (lf 1564847) (lf 1564847)) (node (lf 1925349) (lf 118760544624710) (lf 1925349) (lf 1925349))) (node (node (lf 11745353871) (lf 783715955024183312) (lf 9076734934150581715000) (lf 11745353871)) (node (lf 1433647) (lf 6715425569931664982032) (lf 1433647) (lf 1433647)) (node (lf 119310502125765) (lf 7896017207143898185774) (lf 119310502125765) (lf 119310502125765)) (node (lf 1049465172316979368) (lf 134149546344456) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 47830433718279) (lf 878294296917508126) (lf 47830433718279) (lf 47830433718279)) (node (lf 134702322573461) (lf 6641611576436974796824) (lf 134702322573461) (lf 134702322573461)) (node (lf 16040730767) (lf 891797947497889800) (lf 16040730767) (lf 16040730767)) (node (lf 16577880279) (lf 17181016076) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4765048839) (lf 3473693) (lf 1153049058022850582) (lf 4765048839)) (node (lf 87421510402190) (lf 1008913530592428078) (lf 87421510402190) (lf 87421510402190)) (node (lf 516147) (lf 6346436652957855711262) (lf 516147) (lf 516147)) (node (lf 680011) (lf 15838699628) (lf 680011) (lf 680011))) (node (node (lf 42334217674757) (lf 3490135) (lf 17181818990) (lf 42334217674757)) (node (lf 31338833158153) (lf 6346382602065745772560) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663171) (lf 864783493069537320) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 1062963871671484496) (lf 7047258181) (lf 7047258181))) (node (node (lf 114908697059465) (lf 963877532305375248) (lf 9002947964452679057476) (lf 114908697059465)) (node (lf 1071961176664227982) (lf 7527172381168909221904) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311039013001) (lf 8265060175009817395246) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906726061) (lf 972868788104249352) (lf 15906726061) (lf 15906726061))) (node (node (lf 118209782161559) (lf 918841536971112478) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424767508503) (lf 7379562404179991855128) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510223433) (lf 747682759690207244) (lf 6510223433) (lf 6510223433)) (node (lf 17248985325) (lf 135249460641806) (lf 17248985325) (lf 17248985325))))) (node (node (node (node (lf 1204357) (lf 17248821441) (lf 108861583835156) (lf 1204357)) (node (lf 1261038683667218452) (lf 1008898681950724136) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 9076653869361651925158) (lf 6346436651858344083484) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 118757658837006) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 79791760605864921497911300) (lf 3391797) (lf 107764488110136) (lf 79791760605864921497911300)) (node (lf 99517145063557) (lf 900827140743299136) (lf 99517145063557) (lf 99517145063557)) (node (lf 4094074925) (lf 783713202218582046) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 1062940781927301158) (lf 14832738461) (lf 14832738461))) (node (node (lf 6346382602072256233604) (lf 3457393) (lf 972878685722312742) (lf 6346382602072256233604)) (node (lf 8560118005452542083208) (lf 8264852992934283558928) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 47833655336967) (lf 7084360466799689891884) (lf 47833655336967) (lf 47833655336967)) (node (lf 7986815079) (lf 1099009161364930670) (lf 7986815079) (lf 7986815079))) (node (node (lf 46732801122323) (lf 83568521404440) (lf 1153049061244076102) (lf 46732801122323)) (node (lf 335889) (lf 8264843990133075312664) (lf 335889) (lf 335889)) (node (lf 59928820162629) (lf 8265042165009354391606) (lf 59928820162629) (lf 59928820162629)) (node (lf 909393) (lf 972891877848776712) (lf 909393) (lf 909393)))) (node (node (node (lf 2483101701) (lf 3178761) (lf 140751985082388) (lf 2483101701)) (node (lf 7969822186296669536392) (lf 900827139401121836) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737953542169) (lf 6641611578635998052380) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311441748119) (lf 140747420688404) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 92919001391241) (lf 3506497) (lf 134153572876356) (lf 92919001391241)) (node (lf 100617059377319) (lf 963880284506996808) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362592287) (lf 918821191039942686) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214430691536) (lf 1044942873944719428) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 87420906365063) (lf 684626312694005776) (lf 8781587019075087368230) (lf 87420906365063)) (node (lf 95119232770189) (lf 7527046280379342618640) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259987013) (lf 7527172396562072010796) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 8781316786604770230280) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516339626117) (lf 819740898585133084) (lf 1099008065946943596) (lf 99516339626117)) (node (lf 33538930286613) (lf 7379454317788934766616) (lf 33538930286613) (lf 33538930286613)) (node (lf 130306155323533) (lf 963882476215369804) (lf 130306155323533) (lf 130306155323533)) (node (lf 7852564533) (lf 1153002877862707212) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 13221666949) (lf 3293461) (lf 17181098006) (lf 13221666949)) (node (lf 121506572181645) (lf 864786790463569966) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288703145) (lf 864776895999770652) (lf 106115288703145) (lf 106115288703145)) (node (lf 123709622395033) (lf 11141079078) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 13624270987) (lf 3375437) (lf 17181573200) (lf 13624270987)) (node (lf 31338833174565) (lf 6346364587667236257808) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115624304824) (lf 7084333443002902364200) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925351) (lf 1062958374113345606) (lf 1925351) (lf 1925351))) (node (node (lf 1140973581) (lf 864770297587589136) (lf 1108004267937939512) (lf 1140973581)) (node (lf 7449468943) (lf 810727103401459728) (lf 7449468943) (lf 7449468943)) (node (lf 128107132035271) (lf 819750795330633774) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925227) (lf 6789140484234552836104) (lf 1925227) (lf 1925227))) (node (node (lf 47830836371463) (lf 878297595452440606) (lf 47830836371463) (lf 47830836371463)) (node (lf 134702591025317) (lf 783709903683698712) (lf 134702591025317) (lf 134702591025317)) (node (lf 16040648847) (lf 1044920334828765192) (lf 16040648847) (lf 16040648847)) (node (lf 16577650871) (lf 82472901722126) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13355786375) (lf 3440927) (lf 108862657576996) (lf 13355786375)) (node (lf 319523) (lf 900818886352986164) (lf 319523) (lf 319523)) (node (lf 94905178124558540946620442) (lf 7084306415907579953182) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810587) (lf 2097307) (lf 1810587) (lf 1810587))) (node (node (lf 86321394720907) (lf 3440987) (lf 7231871364596804927524) (lf 86321394720907)) (node (lf 7046897705) (lf 7084252365015470014480) (lf 7046897705) (lf 7046897705)) (node (lf 55531042086981) (lf 7896107275837910876200) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564549) (lf 140751448268880) (lf 7852564549) (lf 7852564549))) (node (node (lf 936828446616682632) (lf 711652308504789016) (lf 1098997069488488516) (lf 936828446616682632)) (node (lf 3154485265) (lf 918813494458548240) (lf 3154485265) (lf 3154485265)) (node (lf 7969930299079227113608) (lf 7379517383576880857140) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906480301) (lf 7674674271766769500168) (lf 15906480301) (lf 15906480301))) (node (node (lf 100615985488007) (lf 1008893184392585246) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104703966975552176150) (lf 8265006119719660945432) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101206733) (lf 936833944040112140) (lf 15101206733) (lf 15101206733)) (node (lf 140753864851676) (lf 7305658328797149446158) (lf 140753864851676) (lf 140753864851676))))) (node (node (node (node (lf 1204359) (lf 3195139) (lf 129752305074196) (lf 1204359)) (node (lf 101715094462613) (lf 783720897659125804) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653868811560468630) (lf 7527028272577902870556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544308434414017740820) (lf 1098963530759962638) (lf 12544308434414017740820) (lf 12544308434414017740820))) (node (node (lf 84122371432583) (lf 3359031) (lf 127555697705016) (lf 84122371432583)) (node (lf 125905692565637) (lf 918841539252813888) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953559213) (lf 7527082316872943042590) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 891813891691561016) (lf 6376054815) (lf 6376054815))) (node (node (lf 7527046286980775231620) (lf 3277175) (lf 7674728331454972461094) (lf 7527046286980775231620)) (node (lf 7181033515) (lf 6715371526736136437776) (lf 7181033515) (lf 7181033515)) (node (lf 98531217821732469624815622) (lf 7896017206044386557996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927719) (lf 5534662808028219293704) (lf 7449927719) (lf 7449927719))) (node (node (lf 29139004465157) (lf 711654507528044572) (lf 1153055658313941062) (lf 29139004465157)) (node (lf 3691421747) (lf 6715326495137909162008) (lf 3691421747) (lf 3691421747)) (node (lf 100344237589254090412032012) (lf 8265105215404137693238) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1657385143260479568) (lf 9076734907762302648328) (lf 1657385143260479568) (lf 1657385143260479568)))) (node (node (node (lf 4630618117) (lf 3293449) (lf 90170020102166) (lf 4630618117)) (node (lf 253979) (lf 94563637682220) (lf 253979) (lf 253979)) (node (lf 3825639449) (lf 783712102706954268) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164807) (lf 747682760361295894) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 6198790635083801870468) (lf 3195205) (lf 14497136710) (lf 6198790635083801870468)) (node (lf 127005875314855) (lf 963882476215304259) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953575607) (lf 8265105202209998159902) (lf 12953575607) (lf 12953575607)) (node (lf 140752589619408) (lf 1098986069473263684) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 10671497359) (lf 711647910458277904) (lf 8781713119864653971494) (lf 10671497359)) (node (lf 130303739076749) (lf 6641611572038928285712) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259986953) (lf 7896125292435443646508) (lf 57729259986953) (lf 57729259986953)) (node (lf 860261) (lf 91268592222216) (lf 860261) (lf 860261))) (node (node (lf 810731505810817156) (lf 900827138327379996) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64324987297813) (lf 6420241640352802766872) (lf 64324987297813) (lf 64324987297813)) (node (lf 8117504253868195217548) (lf 698136016694919176) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443547829) (lf 91268860657676) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1543577607) (lf 3293463) (lf 9076536757075279380502) (lf 1543577607)) (node (lf 8117414155484147122316) (lf 900827139535339566) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 864792845495992488) (lf 900805693018800156) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1008925627905540248) (lf 13154345028) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 24740957888523) (lf 3539277) (lf 16376332404) (lf 24740957888523)) (node (lf 2751782921) (lf 7084234350616960499728) (lf 2751782921) (lf 2751782921)) (node (lf 140750441922744) (lf 8264925063722461151272) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990891) (lf 1098987168984891462) (lf 1990891) (lf 1990891))) (node (node (lf 5435957263) (lf 900809545336029200) (lf 9003074058645175894072) (lf 5435957263)) (node (lf 131403384971407) (lf 7527091316375616405520) (lf 131403384971407) (lf 131403384971407)) (node (lf 128106595147913) (lf 7527136368864564609070) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 8707601867903835865096) (lf 16040943787) (lf 16040943787))) (node (node (lf 87421443301523) (lf 864777994168983582) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857885867424759972) (lf 7084360455804573614104) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 130855843971214) (lf 1107970729612066824) (lf 130855843971214) (lf 130855843971214)) (node (lf 7986815033) (lf 91268994875406) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 11208417415) (lf 3195173) (lf 134151425392676) (lf 11208417415)) (node (lf 1466531) (lf 963869282075697204) (lf 1466531) (lf 1466531)) (node (lf 1548443) (lf 6641602572536254922782) (lf 1548443) (lf 1548443)) (node (lf 120960373571738) (lf 891802896575283236) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 112710479093899) (lf 3440993) (lf 972878685588095012) (lf 112710479093899)) (node (lf 92919941079177) (lf 7895909104260166680592) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681115941660810297348) (lf 8265060171711282511912) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 130856380227694) (lf 16443580645) (lf 16443580645))) (node (node (lf 1204243) (lf 878296495538143256) (lf 1153051260133146692) (lf 1204243)) (node (lf 385065) (lf 8265105194513416765456) (lf 385065) (lf 385065)) (node (lf 8560262142083443753096) (lf 7527136372163099492404) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1648378493627318318) (lf 7674728314962298044424) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 6715326495144419672198) (lf 783718705078321192) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802102669491) (lf 8265105198911463276568) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101206673) (lf 1071941932861472780) (lf 15101206673) (lf 15101206673)) (node (lf 134156258083004) (lf 8707754993589701623822) (lf 134156258083004) (lf 134156258083004)))))) (node (node (node (node (node (lf 90117) (lf 17181884654) (lf 1153035863346249742) (lf 90117)) (node (lf 7896026205551422750854) (lf 900812295390167080) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 100617327796375) (lf 6715326497336932417564) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728595) (lf 10403037198) (lf 1728595) (lf 1728595))) (node (node (lf 40133852209159) (lf 3162407) (lf 114360350015526) (lf 40133852209159)) (node (lf 88255274414894044227608610) (lf 900819991971561526) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1466523) (lf 774706002963824670) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 1107975678689460260) (lf 6241820749) (lf 6241820749))) (node (node (lf 95118293082253) (lf 3309923) (lf 8781541981979301953572) (lf 95118293082253)) (node (lf 101716168319113) (lf 6641539514444890226704) (lf 101716168319113) (lf 101716168319113)) (node (lf 1026932878649893058) (lf 7084333445201925619756) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15906676901) (lf 1062977065811017832) (lf 15906676901) (lf 15906676901))) (node (node (lf 12013723795) (lf 878301993096364056) (lf 9076734941847163109446) (lf 12013723795)) (node (lf 3020234769) (lf 6641530511643681980440) (lf 3020234769) (lf 3020234769)) (node (lf 15772262603) (lf 7896125296833490157620) (lf 15772262603) (lf 15772262603)) (node (lf 16040911023) (lf 972886380290555912) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1597579) (lf 3318163) (lf 7674728321559367811092) (lf 1597579)) (node (lf 101715094446217) (lf 878301994438541356) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953558569) (lf 6715389547731715719196) (lf 35737953558569) (lf 35737953558569)) (node (lf 12618104422856248672326) (lf 882790749048438804) (lf 12618104422856248672326) (lf 12618104422856248672326))) (node (node (lf 110512261111943) (lf 3211577) (lf 17181376568) (lf 110512261111943)) (node (lf 8412526037914533249156) (lf 963875879145463872) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1548469) (lf 7379562407478526738462) (lf 1548469) (lf 1548469)) (node (lf 1585320401457348688) (lf 891820488761327684) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 25840603750411) (lf 3449251) (lf 9076680881059448520742) (lf 25840603750411)) (node (lf 15772016811) (lf 7895963147455695224848) (lf 15772016811) (lf 15772016811)) (node (lf 127008023060679) (lf 7896026213243641315372) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577798375) (lf 9002650693891923230728) (lf 16577798375) (lf 16577798375))) (node (node (lf 83418980840616371454885892) (lf 774704902311346204) (lf 1108004269548552272) (lf 83418980840616371454885892)) (node (lf 16308936883) (lf 7895918115857467949080) (lf 16308936883) (lf 16308936883)) (node (lf 114912724082885) (lf 918839882737614912) (lf 114912724082885) (lf 114912724082885)) (node (lf 16443662515) (lf 140751984984072) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 10000343173) (lf 3293453) (lf 114359276273686) (lf 10000343173)) (node (lf 1286173) (lf 1008900880973979692) (lf 1286173) (lf 1286173)) (node (lf 94298575369917379513745432) (lf 7527082315773431414812) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 972895731106496662) (lf 118757658902550) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 7379454317793767399556) (lf 3211591) (lf 17181491270) (lf 7379454317793767399556)) (node (lf 6715398561535624495238) (lf 123151745450051) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12819292319) (lf 7379472340983537303592) (lf 12819292319) (lf 12819292319)) (node (lf 942147) (lf 140750642700356) (lf 942147) (lf 942147))) (node (node (lf 96217938911367) (lf 774708755769425936) (lf 972886383511781432) (lf 96217938911367)) (node (lf 1062952877763674252) (lf 783705505637187600) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12101532530700077023300) (lf 7084360467899201519662) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 128108474212521) (lf 14496628744) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 47830433718291) (lf 1008892084880957468) (lf 47830433718291) (lf 47830433718291)) (node (lf 101716973740181) (lf 774702704428941336) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027415695) (lf 747682759421771784) (lf 14027415695) (lf 14027415695)) (node (lf 7986798647) (lf 127552744914956) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 4764852231) (lf 3375389) (lf 9002947939163911618582) (lf 4764852231)) (node (lf 10551960982613777399822) (lf 963877534318641198) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 499763) (lf 8265060165114212745244) (lf 499763) (lf 499763)) (node (lf 778323) (lf 1769595) (lf 778323) (lf 778323))) (node (node (lf 42334217707533) (lf 3359063) (lf 135255768875116) (lf 42334217707533)) (node (lf 3825541157) (lf 8264825971336519286800) (lf 3825541157) (lf 3825541157)) (node (lf 680003) (lf 7379517376979811090472) (lf 680003) (lf 680003)) (node (lf 1597603) (lf 118761215713360) (lf 1597603) (lf 1597603))) (node (node (lf 10035389073414974177288) (lf 79170474893328) (lf 972891881875308612) (lf 10035389073414974177288)) (node (lf 1071961176664260774) (lf 864770298930003984) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119310502109321) (lf 8265042160611307880494) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315497005) (lf 7231871349203642138632) (lf 7315497005) (lf 7315497005))) (node (node (lf 118208171548823) (lf 900806791725080606) (lf 118208171548823) (lf 118208171548823)) (node (lf 1499191) (lf 7527091320773662916632) (lf 1499191) (lf 1499191)) (node (lf 6510223437) (lf 10403020812) (lf 6510223437) (lf 6510223437)) (node (lf 206715971502136) (lf 127552879132686) (lf 206715971502136) (lf 206715971502136))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16510730430) (lf 91269397528596) (lf 77978150488493595035746308)) (node (lf 31337759301641) (lf 92369916166184) (lf 31337759301641) (lf 31337759301641)) (node (lf 135802505322663) (lf 711654508668895260) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430134419) (lf 882790748645785614) (lf 14430134419) (lf 14430134419))) (node (node (lf 40134926016521) (lf 3326247) (lf 134151559610406) (lf 40134926016521)) (node (lf 99517413531813) (lf 1008913531129298998) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362575925) (lf 6715398556030482104350) (lf 4362575925) (lf 4362575925)) (node (lf 1843421) (lf 936839992360697894) (lf 1843421) (lf 1843421))) (node (node (lf 112710479093893) (lf 3244397) (lf 8781695104366632828964) (lf 112710479093893)) (node (lf 828755251310133384) (lf 7526983229984559317008) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1026932878448541828) (lf 7895990184446622285868) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074085041038983332) (lf 140753058881640) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 15944596496403) (lf 900827138058944536) (lf 1071975471858434118) (lf 15944596496403)) (node (lf 368657) (lf 7526974227183351070744) (lf 368657) (lf 368657)) (node (lf 1679437) (lf 864791189650931766) (lf 1679437) (lf 1679437)) (node (lf 909421) (lf 9002902895471056437256) (lf 909421) (lf 909421)))) (node (node (node (lf 1089541) (lf 3482023) (lf 8707800032884510294036) (lf 1089541)) (node (lf 828746454143238280) (lf 878307491996762156) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825655849) (lf 774704903452196892) (lf 3825655849) (lf 3825655849)) (node (lf 12618104422856248573974) (lf 1044920335634071572) (lf 12618104422856248573974) (lf 12618104422856248573974))) (node (node (lf 92919001325701) (lf 3375425) (lf 127556503011396) (lf 92919001325701)) (node (lf 88858040197222780681601030) (lf 918844280247222307) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1564735) (lf 8265006123018195828766) (lf 1564735) (lf 1564735)) (node (lf 141302345474265) (lf 118760410406980) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 87420906365067) (lf 3416479) (lf 8781541983078813581350) (lf 87420906365067)) (node (lf 7315234853) (lf 6715389541134645952528) (lf 7315234853) (lf 7315234853)) (node (lf 8486466154191170060422) (lf 864785692092792876) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 7305577260705321746440) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321931657349) (lf 878297595318222876) (lf 1153055658985029712) (lf 86321931657349)) (node (lf 8929043885775664726162) (lf 6641584554839210524696) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886871693) (lf 1008911876090396736) (lf 130305886871693) (lf 130305886871693)) (node (lf 1108019665060905138) (lf 9076870015751124008968) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 11074117765) (lf 3293455) (lf 130851950936086) (lf 11074117765)) (node (lf 10478164998020038606860) (lf 819750794189783086) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115288719529) (lf 8264961085922410414108) (lf 106115288719529) (lf 106115288719529)) (node (lf 123709622509769) (lf 11007123492) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 11476770955) (lf 3342663) (lf 130855843250256) (lf 11476770955)) (node (lf 8486322024707295297670) (lf 5756068777307456864272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1564831) (lf 8264916056523206393896) (lf 1564831) (lf 1564831)) (node (lf 1990885) (lf 118760544362566) (lf 1990885) (lf 1990885))) (node (node (lf 6420178585566483398790) (lf 783705504496336912) (lf 1153035866164822072) (lf 6420178585566483398790)) (node (lf 3154468879) (lf 7084360451406527102992) (lf 3154468879) (lf 3154468879)) (node (lf 128106595147973) (lf 8264952088618760306734) (lf 128106595147973) (lf 128106595147973)) (node (lf 1049465172316979368) (lf 135249057988616) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 47832447000599) (lf 774706001822973982) (lf 47832447000599) (lf 47832447000599)) (node (lf 103916265447589) (lf 6715398552731947221016) (lf 103916265447589) (lf 103916265447589)) (node (lf 16040681671) (lf 936833943771676680) (lf 16040681671) (lf 16040681671)) (node (lf 16577880247) (lf 7674584201973245181964) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 9597689991) (lf 3522845) (lf 91270471270436) (lf 9597689991)) (node (lf 104464276209814) (lf 819754092724666420) (lf 104464276209814) (lf 104464276209814)) (node (lf 516123) (lf 6420223629252828135454) (lf 516123) (lf 516123)) (node (lf 104576584825608356753915930) (lf 15973179502) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 42334217805837) (lf 3539287) (lf 135256305746036) (lf 42334217805837)) (node (lf 57728185999397) (lf 6420169578360718196752) (lf 57728185999397) (lf 57728185999397)) (node (lf 1728707) (lf 7896071247040891846696) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 1071971070926241872) (lf 7047258149) (lf 7047258149))) (node (node (lf 114908697043081) (lf 1008885487811190800) (lf 9076734940747651481668) (lf 114908697043081)) (node (lf 8781505959233624260750) (lf 900799095949033488) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107132035209) (lf 1008901980485746734) (lf 128107132035209) (lf 128107132035209)) (node (lf 130307900154029) (lf 8560036922513145774088) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 100615985488019) (lf 86867056287774) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424633159703) (lf 7527136356769936703512) (lf 65424633159703) (lf 65424633159703)) (node (lf 5436416017) (lf 828747552983023628) (lf 5436416017) (lf 5436416017)) (node (lf 17248985309) (lf 17181032462) (lf 17248985309) (lf 17248985309))))) (node (node (node (node (lf 1335429) (lf 17248821441) (lf 114359142055956) (lf 1335429)) (node (lf 1261038683667218440) (lf 1008913530189774888) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 9076653869361651925142) (lf 6420223628153316507676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544308438262509879364) (lf 1044920335231418382) (lf 12544308438262509879364) (lf 12544308438262509879364))) (node (node (lf 79791760605869319544422404) (lf 3424565) (lf 108863999754296) (lf 79791760605869319544422404)) (node (lf 125906229469349) (lf 918839882200645667) (lf 125906229469349) (lf 125906229469349)) (node (lf 4094074909) (lf 7895990176750040891422) (lf 4094074909) (lf 4094074909)) (node (lf 1810589) (lf 1071947981182058534) (lf 1810589) (lf 1810589))) (node (node (lf 7526974222789667537028) (lf 3482023) (lf 8560118003799113007142) (lf 7526974222789667537028)) (node (lf 1044936279962468488) (lf 6346436645261274316816) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12027736550504451858498) (lf 7379508371979579588652) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047274567) (lf 76974940848136) (lf 7047274567) (lf 7047274567))) (node (node (lf 29139004497941) (lf 963853888912908312) (lf 9003074066341757288518) (lf 29139004497941)) (node (lf 532497) (lf 6346391613663047041048) (lf 532497) (lf 532497)) (node (lf 44535388872717) (lf 918834385179476022) (lf 44535388872717) (lf 44535388872717)) (node (lf 893033) (lf 8560226073697495678984) (lf 893033) (lf 893033)))) (node (node (node (lf 4630585349) (lf 3211529) (lf 8707908119275567382548) (lf 4630585349)) (node (lf 972878684850667656) (lf 918828892922937388) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362543157) (lf 6715398554930970476572) (lf 4362543157) (lf 4362543157)) (node (lf 135804250415303) (lf 140747421474836) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 110511187435657) (lf 3522881) (lf 135253084520516) (lf 110511187435657)) (node (lf 96218610196615) (lf 1008916280780783688) (lf 96218610196615) (lf 96218610196615)) (node (lf 4228309039) (lf 7896125284738862252062) (lf 4228309039) (lf 4228309039)) (node (lf 123709823844560) (lf 1062957274601717828) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 96216999387271) (lf 878285499884830736) (lf 1153035864956862502) (lf 96216999387271)) (node (lf 130303739125925) (lf 774698306382430224) (lf 130303739125925) (lf 130303739125925)) (node (lf 40136939708425) (lf 900814489111822380) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 6124994647185017716744) (lf 15503777959) (lf 15503777959))) (node (node (lf 6641530511650192507012) (lf 864776894657355804) (lf 140753864687732) (lf 6641530511650192507012)) (node (lf 31339638464533) (lf 7527028270378879615000) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306960629957) (lf 1008918473160163404) (lf 130306960629957) (lf 130306960629957)) (node (lf 7852433461) (lf 82472767504396) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 13221798021) (lf 3162391) (lf 6125057705276382412822) (lf 13221798021)) (node (lf 990878240020267148) (lf 878307492130979886) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115288703129) (lf 7896071240443822080028) (lf 106115288703129) (lf 106115288703129)) (node (lf 123159866687688) (lf 12349300792) (lf 123159866687688) (lf 123159866687688))) (node (node (lf 7453250302387237781643) (lf 3391821) (lf 15571026024) (lf 7453250302387237781643)) (node (lf 22542605918217) (lf 6420151563962208682000) (lf 22542605918217) (lf 22542605918217)) (node (lf 1153027620231151800) (lf 7379481348182792060968) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 1071965573368102982) (lf 1990887) (lf 1990887))) (node (node (lf 44531361898509) (lf 864780748316999696) (lf 140751985377336) (lf 44531361898509)) (node (lf 61026049777679) (lf 8264952072126085890064) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455614601) (lf 7896026214343152943150) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976939) (lf 7305649318299359805448) (lf 7449976939) (lf 7449976939))) (node (node (lf 47832447049751) (lf 810734798842003486) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702591025301) (lf 7895990173451506008088) (lf 134702591025301) (lf 134702591025301)) (node (lf 130855844004038) (lf 1062934733338279944) (lf 130855844004038) (lf 130855844004038)) (node (lf 1112522164304265398) (lf 7231799294908138962958) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 10134610055) (lf 3490079) (lf 114360215797796) (lf 10134610055)) (node (lf 1351843) (lf 900827139937992756) (lf 1351843) (lf 1351843)) (node (lf 1564861) (lf 7379454321087469649950) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 747687708499165220) (lf 1728715) (lf 1728715))) (node (node (lf 95117487743115) (lf 3318163) (lf 7305658340891777351716) (lf 95117487743115)) (node (lf 7046766601) (lf 7379400270195359711248) (lf 7046766601) (lf 7046766601)) (node (lf 46734412128261) (lf 8265042157312772997160) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564517) (lf 127557845606504) (lf 7852564517) (lf 7852564517))) (node (node (lf 114358941237388) (lf 878288798956634136) (lf 140751985475652) (lf 114358941237388)) (node (lf 385069) (lf 7896125277042280857616) (lf 385069) (lf 385069)) (node (lf 8560226109437932765320) (lf 7527091336166825705524) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1067481769849749676) (lf 972878683709046792) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118208171532423) (lf 1008913529518686238) (lf 118208171532423) (lf 118208171532423)) (node (lf 93696104730989123407757334) (lf 7896125281440327368728) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14027432081) (lf 118757658820620) (lf 14027432081) (lf 14027432081)) (node (lf 140753864851644) (lf 7674593210272011567118) (lf 140753864851644) (lf 140753864851644))))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 134150351650836) (lf 1335431)) (node (lf 119307280507029) (lf 878297596391964716) (lf 119307280507029) (lf 119307280507029)) (node (lf 1515577) (lf 756690504942682140) (lf 1515577) (lf 1515577)) (node (lf 102762974726246480931749908) (lf 10403086356) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 92918464454791) (lf 3408183) (lf 129754720993336) (lf 92918464454791)) (node (lf 125906229436549) (lf 105558753935395) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953559197) (lf 8264952079822667284510) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 936849887965347896) (lf 1843297) (lf 1843297))) (node (node (lf 7527046286980976582788) (lf 3309943) (lf 972885282792177702) (lf 7527046286980976582788)) (node (lf 11745468587) (lf 7084306408210998558736) (lf 11745468587) (lf 11745468587)) (node (lf 12027736550504384708614) (lf 8264952087519248678956) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986798663) (lf 78074452492296) (lf 7986798663) (lf 7986798663))) (node (node (lf 46731190509573) (lf 878288799225069596) (lf 1044953874765250640) (lf 46731190509573)) (node (lf 3691405331) (lf 7084261376612771282968) (lf 3691405331) (lf 3691405331)) (node (lf 100344827885064449117683724) (lf 7527172407557188288576) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1990771) (lf 1153035862943596552) (lf 1990771) (lf 1990771)))) (node (node (node (lf 2483200005) (lf 3326217) (lf 91269531746326) (lf 2483200005)) (node (lf 1286299) (lf 107213927120940) (lf 1286299) (lf 1286299)) (node (lf 35737953443865) (lf 7895990175650529263644) (lf 35737953443865) (lf 35737953443865)) (node (lf 118211661586583) (lf 828747553654112278) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 7379382255801213173892) (lf 3227973) (lf 127556637229126) (lf 7379382255801213173892)) (node (lf 127004935774343) (lf 1008918477656555596) (lf 127004935774343) (lf 127004935774343)) (node (lf 12953575599) (lf 6420241649148895789096) (lf 12953575599) (lf 12953575599)) (node (lf 843877) (lf 1107993270875504708) (lf 843877) (lf 843877))) (node (node (lf 11745239183) (lf 878288798419763216) (lf 972885284000137272) (lf 11745239183)) (node (lf 130304812884109) (lf 6715398548333900709904) (lf 130304812884109) (lf 130304812884109)) (node (lf 57729796874309) (lf 8265060173910305767468) (lf 57729796874309) (lf 57729796874309)) (node (lf 860233) (lf 101164197019656) (lf 860233) (lf 860233))) (node (node (lf 810733704834072708) (lf 918841536836894748) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93089501971846011145191444) (lf 6641602569237720039448) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707854109071898132620) (lf 698139315229851656) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 134706416615604) (lf 101164465455116) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 2617319431) (lf 3326231) (lf 7674593214670058078230) (lf 2617319431)) (node (lf 1302559) (lf 918829992434565166) (lf 1302559) (lf 1302559)) (node (lf 864792845495992472) (lf 7896107269240841109532) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123159866572952) (lf 13288824902) (lf 123159866572952) (lf 123159866572952))) (node (node (lf 42333143932939) (lf 3375445) (lf 16510550134) (lf 42333143932939)) (node (lf 7046766631) (lf 7379382255796850196496) (lf 7046766631) (lf 7046766631)) (node (lf 140750441906360) (lf 7084360464600666636328) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925315) (lf 1107994370387132486) (lf 1925315) (lf 1925315))) (node (node (lf 1140957193) (lf 900827137522073616) (lf 7674737355146901635140) (lf 1140957193)) (node (lf 105015105872015) (lf 819734302656217104) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311039013061) (lf 864786791604420654) (lf 119311039013061) (lf 119311039013061)) (node (lf 1071986469458493610) (lf 8781388844198808289288) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 100615582834835) (lf 864780749256523806) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857885867424759956) (lf 7527082313574408159256) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 130855441318030) (lf 140747891343368) (lf 130855441318030) (lf 130855441318030)) (node (lf 7852597305) (lf 101164599672846) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 13355901063) (lf 3227941) (lf 135250937036836) (lf 13355901063)) (node (lf 1351717) (lf 1008905279020490804) (lf 1351717) (lf 1351717)) (node (lf 1564851) (lf 6715389548831227346974) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 118758262923300) (lf 1810525) (lf 1810525))) (node (node (lf 112711552835723) (lf 3473761) (lf 8560118002699601379364) (lf 112711552835723)) (node (lf 128104447402149) (lf 8264843985735028801552) (lf 128104447402149) (lf 128104447402149)) (node (lf 97926681115943859833552900) (lf 1008898681950863400) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 134154915111028) (lf 15638241477) (lf 15638241477))) (node (node (lf 1543675923) (lf 783709901133471768) (lf 1153052359644790852) (lf 1543675923)) (node (lf 4362461201) (lf 5829873772398985314328) (lf 4362461201) (lf 4362461201)) (node (lf 1663051) (lf 864790090139303988) (lf 1663051) (lf 1663051)) (node (lf 1958123) (lf 972885280778911752) (lf 1958123) (lf 1958123))) (node (node (lf 7895918115861830975622) (lf 810740296400142376) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015777091751) (lf 6198817663272125448220) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085556937) (lf 1098963530625744908) (lf 123709085556937) (lf 123709085556937)) (node (lf 17249001711) (lf 9076689875064563744782) (lf 17249001711) (lf 17249001711)))))) (node (node (node (node (node (lf 90119) (lf 140753999085758) (lf 1153049057485979662) (lf 90119)) (node (lf 1253401) (lf 900827139132686376) (lf 1253401) (lf 1253401)) (node (lf 135801968418983) (lf 7084261378811794538524) (lf 135801968418983) (lf 135801968418983)) (node (lf 5839167571) (lf 738675560569667598) (lf 5839167571) (lf 5839167571))) (node (node (lf 13745036271621) (lf 3211559) (lf 14496874534) (lf 13745036271621)) (node (lf 88255274378863047984037892) (lf 100061195821110) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1400987) (lf 7895981169550786134046) (lf 1400987) (lf 1400987)) (node (lf 6241820701) (lf 828753601303609382) (lf 6241820701) (lf 6241820701))) (node (node (lf 112710479126669) (lf 3342691) (lf 9002902910864219226148) (lf 112710479126669)) (node (lf 128105521160357) (lf 6715326490739862650896) (lf 128105521160357) (lf 128105521160357)) (node (lf 918844288368394372) (lf 7379481350381815316524) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16443547845) (lf 1071984265065775208) (lf 16443547845) (lf 16443547845))) (node (node (lf 14161207443) (lf 864774695835664408) (lf 1153035867104346182) (lf 14161207443)) (node (lf 368681) (lf 6715317487938654404632) (lf 368681) (lf 368681)) (node (lf 13758980235) (lf 1008905279020630068) (lf 13758980235) (lf 13758980235)) (node (lf 16040911023) (lf 8560181037701221892104) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1335443) (lf 3326211) (lf 9002893894868871446548) (lf 1335443)) (node (lf 119307280490633) (lf 864785690750451747) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953558553) (lf 7084324429206577840156) (lf 35737953558553) (lf 35737953558553)) (node (lf 12617996332616565440534) (lf 891797948303196180) (lf 12617996332616565440534) (lf 12617996332616565440534))) (node (node (lf 84122371432581) (lf 3391803) (lf 108864805060676) (lf 84122371432581)) (node (lf 8412526040113556504708) (lf 1008911880586788928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12684992669) (lf 7527136360068471586846) (lf 12684992669) (lf 12684992669)) (node (lf 193520556818512) (lf 891820486613844036) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 25840603750407) (lf 3539321) (lf 1153029267886997542) (lf 25840603750407)) (node (lf 8633859947400709554314) (lf 8264898028930557345808) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 118210990497927) (lf 8264961094718503436332) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257863) (lf 9076437670186895654920) (lf 15638257863) (lf 15638257863))) (node (node (lf 86321931657363) (lf 878296495806578716) (lf 140751985573968) (lf 86321931657363)) (node (lf 12282388627) (lf 8264852997332330070040) (lf 12282388627) (lf 12282388627)) (node (lf 130306155323595) (lf 7896125303430559924288) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577880275) (lf 1153049057083326472) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 11074084997) (lf 3162383) (lf 14496743446) (lf 11074084997)) (node (lf 10478020865789331144716) (lf 1008913530458210348) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115288719541) (lf 8264952078723155656732) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108004270019068054) (lf 1044920335768289302) (lf 1108004270019068054) (lf 1108004270019068054))) (node (node (lf 1138699) (lf 3227975) (lf 14497218640) (lf 1138699)) (node (lf 8486322024707362447522) (lf 123158389325908) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1564855) (lf 7527046293573482151976) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 936857584546742342) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10671480967) (lf 774698305241579536) (lf 972891881070002232) (lf 10671480967)) (node (lf 8707709974640019669132) (lf 7895990169053459496976) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12101532530700077006856) (lf 7527082325669036064814) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 128108541542600) (lf 127552476479496) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 30238650343447) (lf 1008913529384468508) (lf 30238650343447) (lf 30238650343447)) (node (lf 99517816152213) (lf 7895981166252251250712) (lf 99517816152213) (lf 99517816152213)) (node (lf 16040730823) (lf 828747552714588168) (lf 16040730823) (lf 16040730823)) (node (lf 7986667575) (lf 129751768203276) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 2617434119) (lf 3391773) (lf 1153035863883120662) (lf 2617434119)) (node (lf 86441664369572064459407374) (lf 1008901984982138926) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 499739) (lf 963856087936303132) (lf 499739) (lf 499739)) (node (lf 778315) (lf 15570526312) (lf 778315) (lf 778315))) (node (node (lf 24740957888517) (lf 3408215) (lf 17181802604) (lf 24740957888517)) (node (lf 2751766537) (lf 5829873768000938803216) (lf 2751766537) (lf 2751766537)) (node (lf 1614019) (lf 7379562412976084877352) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 118761215451216) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79724190736521) (lf 107212048072720) (lf 8560226106682844512324) (lf 79724190736521)) (node (lf 1071952929991475342) (lf 7896071233846752313360) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 128106595131529) (lf 918829987132964910) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429720636300764741676) (lf 7305658325498614562824) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 100615582834823) (lf 900827138461597726) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772698647) (lf 819738700702728216) (lf 31339772698647) (lf 31339772698647)) (node (lf 53331750395921) (lf 9396248588) (lf 53331750395921) (lf 53331750395921)) (node (lf 1007731) (lf 129751902421006) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 1106053) (lf 2105569) (lf 101165002326036) (lf 1106053)) (node (lf 31337759285257) (lf 107213658685480) (lf 31337759285257) (lf 31337759285257)) (node (lf 135801968320663) (lf 7895918118056491204636) (lf 135801968320663) (lf 135801968320663)) (node (lf 16309182611) (lf 891797947900542990) (lf 16309182611) (lf 16309182611))) (node (node (lf 79790579942186610048679940) (lf 3244337) (lf 135251071254566) (lf 79790579942186610048679940)) (node (lf 95119098552453) (lf 900825483422728227) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362575917) (lf 7084333437505344225310) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 118758397141030) (lf 15101304989) (lf 15101304989))) (node (node (lf 112711552835717) (lf 3244399) (lf 1153049058962374692) (lf 112711552835717)) (node (lf 1044936279962468516) (lf 711647911599128592) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1630279) (lf 8264925065921484406828) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1071986464089030764) (lf 1892455) (lf 1892455))) (node (node (lf 29139004465171) (lf 918817891968114712) (lf 1108004268877463622) (lf 29139004465171)) (node (lf 4362412049) (lf 702645110390882328) (lf 4362412049) (lf 4362412049)) (node (lf 59928551710789) (lf 7896071254737473241142) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449944145) (lf 9076689871766028861448) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 872488965) (lf 3547567) (lf 9076734914359372414996) (lf 872488965)) (node (lf 972861642219094152) (lf 900814494413422636) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3825655833) (lf 7895981168451274506268) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748167) (lf 1062934734143586324) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 110511187370117) (lf 3408193) (lf 129755526299716) (lf 110511187370117)) (node (lf 88859811084653856798556166) (lf 918844288233209928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592311) (lf 7527172388865490616350) (lf 4362592311) (lf 4362592311)) (node (lf 141302345474257) (lf 118760410144836) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 96216999387275) (lf 3383707) (lf 1153030367398641702) (lf 96216999387275)) (node (lf 7315234829) (lf 7084324422609508073488) (lf 7315234829) (lf 7315234829)) (node (lf 1646665) (lf 7896071249239915102252) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 7674512142180183867400) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516339658901) (lf 810733699330375708) (lf 1099005866923688040) (lf 99516339658901)) (node (lf 1482805) (lf 6715371531134182948888) (lf 1482805) (lf 1482805)) (node (lf 130306155323589) (lf 8265105220901695832128) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007157) (lf 78074720927756) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13221601413) (lf 3457297) (lf 134150485868566) (lf 13221601413)) (node (lf 85837127663780156267462668) (lf 864786790262095907) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115288719513) (lf 7379562406379015110684) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709622509721) (lf 11006861348) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 13624254603) (lf 3424585) (lf 134154378182736) (lf 13624254603)) (node (lf 1384489) (lf 5829855753602429288464) (lf 1384489) (lf 1384489)) (node (lf 1581121) (lf 6641611585233067819048) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 1044943975603830854) (lf 1876163) (lf 1876163))) (node (node (lf 1187857) (lf 878297594512916496) (lf 1044953873154637880) (lf 1187857)) (node (lf 3154436111) (lf 7379508356586416799760) (lf 3154436111) (lf 3154436111)) (node (lf 110514274869385) (lf 7084369475098456277038) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108541313192) (lf 17180983304) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 30238650327059) (lf 878296495940796446) (lf 30238650327059) (lf 30238650327059)) (node (lf 103916265447573) (lf 7084333434206809341976) (lf 103916265447573) (lf 103916265447573)) (node (lf 13624729743) (lf 936823497538797576) (lf 13624729743) (lf 13624729743)) (node (lf 16577781975) (lf 140751985016844) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 10134560903) (lf 3359007) (lf 101166076067876) (lf 10134560903)) (node (lf 104464276209806) (lf 864790088797028387) (lf 104464276209806) (lf 104464276209806)) (node (lf 1007679) (lf 6641584558137745408030) (lf 1007679) (lf 1007679)) (node (lf 1810643) (lf 16510050422) (lf 1810643) (lf 1810643))) (node (node (lf 80999653353768227677749252) (lf 3359067) (lf 17181884534) (lf 80999653353768227677749252)) (node (lf 57727112224777) (lf 6641530507245635469328) (lf 57727112224777) (lf 57727112224777)) (node (lf 1613893) (lf 8265006128515753967656) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 1098992668690514000) (lf 7315693637) (lf 7315693637))) (node (node (lf 79724123619464) (lf 1008913528579162128) (lf 1153035866970128452) (lf 79724123619464)) (node (lf 3154485289) (lf 7896107262643771342864) (lf 3154485289) (lf 3154485289)) (node (lf 128107668906121) (lf 8265105211006091182126) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676941) (lf 9002758780282980319240) (lf 15906676941) (lf 15906676941))) (node (node (lf 118208171532435) (lf 963857187447791646) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407855654) (lf 864774696976515096) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510223377) (lf 882790748511567884) (lf 6510223377) (lf 6510223377)) (node (lf 17248919773) (lf 7305649321597894688782) (lf 17248919773) (lf 17248919773))))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 14496727060) (lf 1597573)) (node (lf 1261038683667202056) (lf 783720896249823267) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 9076626847213796245654) (lf 6715371533333206204444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544200348022960848916) (lf 1062934733740933134) (lf 12544200348022960848916) (lf 12544200348022960848916))) (node (node (lf 79791760605869320014209030) (lf 3473717) (lf 114361557975096) (lf 79791760605869320014209030)) (node (lf 99517413499013) (lf 918839888039215168) (lf 99517413499013) (lf 99517413499013)) (node (lf 4094009373) (lf 8264925058224903012382) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 1107976778201088038) (lf 6510338135) (lf 6510338135))) (node (node (lf 7527046280383705464964) (lf 3309941) (lf 9076626837863919976486) (lf 7527046280383705464964)) (node (lf 1044936279962452104) (lf 6420223621556246741008) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12027664485213765386246) (lf 7527082324569524437036) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047274535) (lf 8707493781512778776584) (lf 7047274535) (lf 7047274535))) (node (node (lf 46731190542357) (lf 1008889885857701912) (lf 1153051260267364422) (lf 46731190542357)) (node (lf 11215908652483279650832) (lf 6420178589958019465240) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 59928820162573) (lf 7896125297933001785398) (lf 59928820162573) (lf 59928820162573)) (node (lf 893009) (lf 8707800026287440527368) (lf 893009) (lf 893009)))) (node (node (node (lf 1409392645) (lf 3227913) (lf 1153049057888632852) (lf 1409392645)) (node (lf 972878684850651272) (lf 918828887084392492) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 31339638497305) (lf 7084333436405832597532) (lf 31339638497305) (lf 31339638497305)) (node (lf 119311441649815) (lf 10403102742) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 110512261177481) (lf 3547567) (lf 17181474884) (lf 110512261177481)) (node (lf 127005338443943) (lf 112155823800387) (lf 127005338443943) (lf 127005338443943)) (node (lf 4228309023) (lf 963857187447930910) (lf 4228309023) (lf 4228309023)) (node (lf 140752589652184) (lf 1071964473856475204) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 9731956871) (lf 702640711203520528) (lf 1044953871946678310) (lf 9731956871)) (node (lf 103915460010125) (lf 7895981161854204739600) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729796874311) (lf 8265042159511796252716) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 8781325793804024987656) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 702645114753925252) (lf 864776894858919964) (lf 140753998905462) (lf 702645114753925252)) (node (lf 64325255864357) (lf 756688305919426584) (lf 64325255864357) (lf 64325255864357)) (node (lf 130305886822541) (lf 8265105227498765598796) (lf 130305886822541) (lf 130305886822541)) (node (lf 13724904574675183108148) (lf 972859992279531532) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1105927) (lf 3211543) (lf 6789140491931134230550) (lf 1105927)) (node (lf 990895282651873428) (lf 900815593925050414) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 101716973658265) (lf 8265006121918684200988) (lf 101716973658265) (lf 101716973658265)) (node (lf 123159866687640) (lf 12349038648) (lf 123159866687640) (lf 123159866687640))) (node (node (lf 1155085) (lf 3440973) (lf 15839461484) (lf 1155085)) (node (lf 57727112241189) (lf 6641512492847125954576) (lf 57727112241189) (lf 57727112241189)) (node (lf 1153027620231151800) (lf 783718699776720936) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 1071965571220619334) (lf 1892547) (lf 1892547))) (node (node (lf 1140973577) (lf 864770297789153296) (lf 8707908139066776682552) (lf 1140973577)) (node (lf 96218744414351) (lf 7084369458605781860368) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668906183) (lf 8264961095818015064110) (lf 128107668906183) (lf 128107668906183)) (node (lf 109412288176133265261412394) (lf 972867688592605192) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 84023517438318590189256710) (lf 819741998096760862) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 134702322458773) (lf 8264925054926368129048) (lf 134702322458773) (lf 134702322458773)) (node (lf 114362766901390) (lf 1071941932593037320) (lf 114362766901390) (lf 114362766901390)) (node (lf 7986913385) (lf 7305586271203111387150) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 11208351879) (lf 3522847) (lf 14496858148) (lf 11208351879)) (node (lf 1368227) (lf 918841538447507508) (lf 1368227) (lf 1368227)) (node (lf 1548467) (lf 756691604454309918) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 828752501791981604) (lf 1728667) (lf 1728667))) (node (node (lf 112709673787531) (lf 3375457) (lf 972868789983297572) (lf 112709673787531)) (node (lf 57728185999369) (lf 7526974222785304559632) (lf 57728185999369) (lf 57728185999369)) (node (lf 97926090784102505085681668) (lf 918826688598081576) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778560549) (lf 127557845344360) (lf 6778560549) (lf 6778560549))) (node (node (lf 114358941237384) (lf 756688304778575896) (lf 9003056050843736145988) (lf 114358941237384)) (node (lf 4362461225) (lf 8265060158517142978576) (lf 4362461225) (lf 4362461225)) (node (lf 8560262138234951729288) (lf 8264961099116549947444) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1957999) (lf 8560117987306438590472) (lf 1957999) (lf 1957999))) (node (node (lf 118209782210711) (lf 774711505823563816) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107957927) (lf 963853888913047576) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101206729) (lf 1044920335097200652) (lf 15101206729) (lf 15101206729)) (node (lf 140753864720572) (lf 1153029266276384782) (lf 140753864720572) (lf 140753864720572))))) (node (node (node (node (lf 1597575) (lf 3227907) (lf 135249863294996) (lf 1597575)) (node (lf 101715094462601) (lf 810742494416699427) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953558581) (lf 8264898035527627112476) (lf 35737953558581) (lf 35737953558581)) (node (lf 12544308438262509764628) (lf 738675560972320788) (lf 12544308438262509764628) (lf 12544308438262509764628))) (node (node (lf 110510650499207) (lf 3424567) (lf 130854232637496) (lf 110510650499207)) (node (lf 6641602578041397330052) (lf 105558753960000) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581245) (lf 7084369466302363254814) (lf 1581245) (lf 1581245)) (node (lf 1585320401457348688) (lf 118759605100600) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1171471) (lf 3342711) (lf 8560172046994641551398) (lf 1171471)) (node (lf 11611234443) (lf 7379454313390888255504) (lf 11611234443) (lf 11611234443)) (node (lf 14430052551) (lf 7084369473998944649260) (lf 14430052551) (lf 14430052551)) (node (lf 7986798631) (lf 6051171642093026263048) (lf 7986798631) (lf 7986798631))) (node (node (lf 46732801187861) (lf 756694358065217564) (lf 1062968273274765392) (lf 46732801187861)) (node (lf 7717969971) (lf 7379409281792660979736) (lf 7717969971) (lf 7717969971)) (node (lf 100344827939109294114947084) (lf 900825484228100160) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986913395) (lf 1044953869933412360) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 4630683653) (lf 3178765) (lf 101165136543766) (lf 4630683653)) (node (lf 1302683) (lf 963864884029186092) (lf 1302683) (lf 1302683)) (node (lf 4362543145) (lf 8264925057125391384604) (lf 4362543145) (lf 4362543145)) (node (lf 135804116164759) (lf 882790749182656534) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 7379454313395251101828) (lf 3293509) (lf 129755660517446) (lf 7379454313395251101828)) (node (lf 100617059360903) (lf 1008918473160097859) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575583) (lf 6641602578033813061672) (lf 12953575583) (lf 12953575583)) (node (lf 827427) (lf 1107993268728021060) (lf 827427) (lf 827427))) (node (node (lf 96217938911371) (lf 756694357259911184) (lf 8560172056890246201400) (lf 96217938911371)) (node (lf 846771849111306380) (lf 7084333429808762830864) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535120437257) (lf 1008900880974118956) (lf 44535120437257) (lf 44535120437257)) (node (lf 860201) (lf 107761266884616) (lf 860201) (lf 860201))) (node (node (lf 810733705035423876) (lf 85767544659996) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 93091568025198314593337364) (lf 6715389545532692463640) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854107422429315212) (lf 10402988040) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023543) (lf 107761535320076) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4764803079) (lf 3375385) (lf 972878684648570902) (lf 4764803079)) (node (lf 10551816850382935736334) (lf 918829986596020270) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 864792845495894168) (lf 8265042150715703230492) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 778333) (lf 13288562758) (lf 778333) (lf 778333))) (node (node (lf 42332338626565) (lf 3391829) (lf 2097368) (lf 42332338626565)) (node (lf 31338833174537) (lf 7526956208386795044880) (lf 31338833174537) (lf 31338833174537)) (node (lf 565315) (lf 7527082322370501181480) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 1107994368239648838) (lf 1925283) (lf 1925283))) (node (node (lf 44531361882121) (lf 918813493921341456) (lf 972886384317087812) (lf 44531361882121)) (node (lf 131404458746023) (lf 8264961079325340647440) (lf 131404458746023) (lf 131404458746023)) (node (lf 128107132035269) (lf 7896071250339426730030) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 9002749773083725561864) (lf 1941613) (lf 1941613))) (node (node (lf 118207768879251) (lf 864777994370547742) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002839869819446395028) (lf 7896017195049270280216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1712209) (lf 698136016963354636) (lf 1712209) (lf 1712209)) (node (lf 206716105818216) (lf 107761669537806) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 13356032135) (lf 3260709) (lf 17181212708) (lf 13356032135)) (node (lf 29140078370853) (lf 1008913530995081268) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564843) (lf 7084324430306089467934) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 1044925283906158628) (lf 6510321749) (lf 6510321749))) (node (node (lf 86321394720901) (lf 3490145) (lf 1153029267752779812) (lf 86321394720901)) (node (lf 101716168335497) (lf 6198817656675055681552) (lf 101716168335497) (lf 101716168335497)) (node (lf 112713432342661) (lf 8265105207707556298792) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241445) (lf 135254427000950) (lf 15638241445) (lf 15638241445))) (node (node (lf 10134659219) (lf 878297595049787416) (lf 972891882009526342) (lf 10134659219)) (node (lf 532527) (lf 6198808653873847435288) (lf 532527) (lf 532527)) (node (lf 7181279307) (lf 7896071253637961613364) (lf 7181279307) (lf 7181279307)) (node (lf 16040943791) (lf 8560172030501967134728) (lf 16040943791) (lf 16040943791))) (node (node (lf 7896026205551489900690) (lf 819747494782369827) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717107859607) (lf 6346391615862070296604) (lf 101717107859607) (lf 101717107859607)) (node (lf 114912724066449) (lf 1107970729880502284) (lf 114912724066449) (lf 114912724066449)) (node (lf 17249001663) (lf 1153030365788028942) (lf 17249001663) (lf 17249001663)))))) (node (node (node (node (node (lf 548871) (lf 17181884606) (lf 7674521155976508391444) (lf 548871)) (node (lf 13745439023113) (lf 918826693899681832) (lf 13745439023113) (lf 13745439023113)) (node (lf 135801968418967) (lf 7379409283991684235292) (lf 135801968418967) (lf 135801968418967)) (node (lf 5704933395) (lf 747682759824424974) (lf 5704933395) (lf 5704933395))) (node (node (lf 22541666230281) (lf 3227943) (lf 127554489745446) (lf 22541666230281)) (node (lf 88255274414891845003001860) (lf 963870381587324982) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 855787295240175770) (lf 8264916051025648255006) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6241755165) (lf 882796796832153638) (lf 6241755165) (lf 6241755165))) (node (node (lf 112711552868493) (lf 3359083) (lf 1153030367264423972) (lf 112711552868493)) (node (lf 128104447385737) (lf 7084261372214724771856) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412634141899923931268) (lf 7527055302971760164908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 1099005862830047336) (lf 16443547813) (lf 16443547813))) (node (node (lf 7748434236364146507923) (lf 878307490654584856) (lf 1044953874094161990) (lf 7748434236364146507923)) (node (lf 4362444817) (lf 7084252369413516525592) (lf 4362444817) (lf 4362444817)) (node (lf 1925323) (lf 7379562420672666271798) (lf 1925323) (lf 1925323)) (node (lf 1958063) (lf 8707754990291166740488) (lf 1958063) (lf 1958063)))) (node (node (node (lf 1597587) (lf 3350935) (lf 8707754996888236507156) (lf 1597587)) (node (lf 119309428007061) (lf 864785697394393132) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362543159) (lf 7379472334386467536924) (lf 4362543159) (lf 4362543159)) (node (lf 12618104422856248672278) (lf 936833944576983060) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 92918464454789) (lf 3440955) (lf 114362363281476) (lf 92918464454789)) (node (lf 1368103) (lf 1008911876090257472) (lf 1368103) (lf 1368103)) (node (lf 1548461) (lf 864777995511398430) (lf 1548461) (lf 1548461)) (node (lf 193520556802128) (lf 936856485035114564) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 81604190059559036492267526) (lf 3187075) (lf 972886382303821862) (lf 81604190059559036492267526)) (node (lf 1417261) (lf 6420241635954756255760) (lf 1417261) (lf 1417261)) (node (lf 15503909063) (lf 7379562415175108132908) (lf 15503909063) (lf 15503909063)) (node (lf 15638257831) (lf 6051198663690790535176) (lf 15638257831) (lf 15638257831))) (node (node (lf 99516071190675) (lf 783715955829489692) (lf 1153049061915164752) (lf 99516071190675)) (node (lf 16308953267) (lf 6346436649659320827928) (lf 16308953267) (lf 16308953267)) (node (lf 114912724082829) (lf 8265060184905422045248) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577880243) (lf 9003074032256896827400) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13221568645) (lf 3211535) (lf 127553416003606) (lf 13221568645)) (node (lf 10478164980977407000588) (lf 810743593928343587) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 101717107974313) (lf 7084369465202851627036) (lf 101717107974313) (lf 101717107974313)) (node (lf 1108004270018969750) (lf 1071941933532561430) (lf 1108004270018969750) (lf 1108004270018969750))) (node (node (lf 1006739467) (lf 3260743) (lf 127557308317776) (lf 1006739467)) (node (lf 8486285992611741450374) (lf 1008923970718318659) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12819226783) (lf 774711500521963560) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 936857582399258694) (lf 1892581) (lf 1892581))) (node (node (lf 11745222791) (lf 878296495001272336) (lf 8560226100085774745656) (lf 11745222791)) (node (lf 1062952877763625100) (lf 8264925050528321617936) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912455614661) (lf 810743596075876398) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108541542568) (lf 129751499767816) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 47830836387863) (lf 756694358199435294) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702322573477) (lf 8264916047727113371672) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027382927) (lf 882790748243132424) (lf 14027382927) (lf 14027382927)) (node (lf 13798700558169410289718) (lf 135249326424076) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4764917767) (lf 3440925) (lf 140751985098774) (lf 4764917767)) (node (lf 855771350710796430) (lf 1008901980485607470) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1007677) (lf 1008892084881096732) (lf 1007677) (lf 1007677)) (node (lf 1007711) (lf 15838961772) (lf 1007711) (lf 1007711))) (node (node (lf 42333143932933) (lf 3424599) (lf 135255903092846) (lf 42333143932933)) (node (lf 7046766629) (lf 6198808649475800924176) (lf 7046766629) (lf 7046766629)) (node (lf 1630403) (lf 7527136365566029725736) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 1044949473161969744) (lf 1876069) (lf 1876069))) (node (node (lf 114908697059469) (lf 963849490866397200) (lf 8707800059272789360708) (lf 114908697059469)) (node (lf 1071961176664260750) (lf 8265006115321614434320) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 128107668971721) (lf 7896125293534955274286) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726093) (lf 7674593206973476683784) (lf 15906726093) (lf 15906726093))) (node (node (lf 118207768879239) (lf 918821190502998046) (lf 118207768879239) (lf 118207768879239)) (node (lf 65424767508519) (lf 8264961083723387158552) (lf 65424767508519) (lf 65424767508519)) (node (lf 5436448785) (lf 738675560435449868) (lf 5436448785) (lf 5436448785)) (node (lf 1007723) (lf 130851414065166) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 1138821) (lf 2105537) (lf 107762072190996) (lf 1138821)) (node (lf 1261021641035644936) (lf 1008898686447255592) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 7010591510958326464662) (lf 8264852999531353325596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1089988771729391762) (lf 936833944174329870) (lf 1089988771729391762) (lf 1089988771729391762))) (node (node (lf 79791760533807327459983364) (lf 3375413) (lf 17181229094) (lf 79791760533807327459983364)) (node (lf 125905692598437) (lf 900825483422752832) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362575901) (lf 7527055295275178770462) (lf 4362575901) (lf 4362575901)) (node (lf 1810637) (lf 1044926383417786406) (lf 1810637) (lf 1810637))) (node (node (lf 112711552966797) (lf 3285391) (lf 7674674288259443916838) (lf 112711552966797)) (node (lf 1044928033423917192) (lf 7895918111459421437968) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 56630687899719) (lf 6715425585324827770924) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449944167) (lf 1099008061853302892) (lf 7449944167) (lf 7449944167))) (node (node (lf 46731190509587) (lf 918841536568459288) (lf 140751985492038) (lf 46731190509587)) (node (lf 532521) (lf 7895909108658213191704) (lf 532521) (lf 532521)) (node (lf 42336231399437) (lf 8265006136212335362102) (lf 42336231399437) (lf 42336231399437)) (node (lf 909417) (lf 1153030365385375752) (lf 909417) (lf 909417)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1153035863748902932) (lf 1409359877)) (node (lf 972878684850667668) (lf 900814488306475052) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35737953542185) (lf 8264916049926136627228) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804250415315) (lf 1071941933398343700) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 110512261111941) (lf 3440961) (lf 130855037943876) (lf 110512261111941)) (node (lf 88859811120682653817520134) (lf 109964249694280) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592303) (lf 900806792530427934) (lf 4362592303) (lf 4362592303)) (node (lf 141302345441489) (lf 1044942876092203076) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 9731956875) (lf 107214463729699) (lf 972891879862042662) (lf 9731956875)) (node (lf 59926403915789) (lf 7379472327789397770256) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453701) (lf 8265006130714777223212) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 8707529810309797806088) (lf 16577781959) (lf 16577781959))) (node (node (lf 99516071190661) (lf 878300893853155356) (lf 140753059381352) (lf 99516071190661)) (node (lf 31339638579221) (lf 7084306412609045069848) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912724033677) (lf 918844280784126024) (lf 114912724033677) (lf 114912724033677)) (node (lf 7852679221) (lf 81373255860236) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 11074183301) (lf 3277077) (lf 135249997512726) (lf 11074183301)) (node (lf 103914386137229) (lf 864786796906020910) (lf 103914386137229) (lf 103914386137229)) (node (lf 101717107875993) (lf 7527136358968959959068) (lf 101717107875993) (lf 101717107875993)) (node (lf 119311441666201) (lf 11141341222) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 11476787339) (lf 3457353) (lf 135253889826896) (lf 11476787339)) (node (lf 2751782949) (lf 6198790635077291409424) (lf 2751782949) (lf 2751782949)) (node (lf 1441187619047702584) (lf 6715398561528040243240) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 1044943973456347206) (lf 1876131) (lf 1876131))) (node (node (lf 9346855575561) (lf 819734300642795536) (lf 1071975470918910008) (lf 9346855575561)) (node (lf 7449468967) (lf 7527082309176361648144) (lf 7449468967) (lf 7449468967)) (node (lf 119311039013063) (lf 7527091332868290822190) (lf 119311039013063) (lf 119311039013063)) (node (lf 128108407095464) (lf 6125057697579801018376) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 47830836371475) (lf 783713201077731358) (lf 47830836371475) (lf 47830836371475)) (node (lf 101716973625493) (lf 7527055291976643887128) (lf 101716973625493) (lf 101716973625493)) (node (lf 16040681615) (lf 118757658787848) (lf 16040681615) (lf 16040681615)) (node (lf 16577781943) (lf 81373390077966) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11208302727) (lf 3408159) (lf 107763145932836) (lf 11208302727)) (node (lf 303139) (lf 864790088998453300) (lf 303139) (lf 303139)) (node (lf 417819) (lf 6715371534432717832222) (lf 417819) (lf 417819)) (node (lf 1810635) (lf 16509788278) (lf 1810635) (lf 1810635))) (node (node (lf 81000834017446539126980612) (lf 3391835) (lf 6789149506826970382372) (lf 81000834017446539126980612)) (node (lf 3825541129) (lf 6715317483540607893520) (lf 3825541129) (lf 3825541129)) (node (lf 46734412161093) (lf 7527172394363048755240) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 1107999867945271376) (lf 7315693605) (lf 7315693605))) (node (node (lf 936828446616682632) (lf 702645109250031640) (lf 1044953873959944260) (lf 936828446616682632)) (node (lf 4362461229) (lf 8265042144118633463824) (lf 4362461229) (lf 4362461229)) (node (lf 8560262142083443769540) (lf 7084369478396991160372) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676909) (lf 1153012773199069192) (lf 15906676909) (lf 15906676909))) (node (node (lf 118209782145171) (lf 963877533244899358) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407855638) (lf 7896071238244798824472) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14027432137) (lf 891797947766325260) (lf 14027432137) (lf 14027432137)) (node (lf 16443613405) (lf 7231871352502177021966) (lf 16443613405) (lf 16443613405))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 127553281785876) (lf 1138823)) (node (lf 84122774184073) (lf 783720904101576748) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651826838) (lf 7084306414808068325404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12544308438262509879316) (lf 1071941932995690510) (lf 12544308438262509879316) (lf 12544308438262509879316))) (node (node (lf 79791760605869320014209028) (lf 3522869) (lf 14497022008) (lf 79791760605869320014209028)) (node (lf 125906229502117) (lf 918839882200670272) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559221) (lf 7084360459103108497438) (lf 12953559221) (lf 12953559221)) (node (lf 6510338079) (lf 882806692436803640) (lf 6510338079) (lf 6510338079))) (node (node (lf 7527046286980976582794) (lf 3252619) (lf 7305793449980110340134) (lf 7527046286980976582794)) (node (lf 1400875) (lf 6641584550441164013584) (lf 1400875) (lf 1400875)) (node (lf 12027736542807803314182) (lf 810742496564248620) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927751) (lf 5460875831733246869512) (lf 7449927751) (lf 7449927751))) (node (node (lf 46732801155093) (lf 1008913529116033048) (lf 1153052359779008582) (lf 46732801155093)) (node (lf 1466419) (lf 6641539518842936737816) (lf 1466419) (lf 1466419)) (node (lf 59928551661581) (lf 8265060179407863906358) (lf 59928551661581) (lf 59928551661581)) (node (lf 860241) (lf 9002947931467330224136) (lf 860241) (lf 860241)))) (node (node (node (lf 2483134469) (lf 3260681) (lf 9003074038853966594068) (lf 2483134469)) (node (lf 237595) (lf 918841537910636588) (lf 237595) (lf 237595)) (node (lf 3825639465) (lf 7527055294175667142684) (lf 3825639465) (lf 3825639465)) (node (lf 135804250415255) (lf 738675561106538518) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 110512261243017) (lf 3178821) (lf 114362497499206) (lf 110512261243017)) (node (lf 100616656707719) (lf 112163272949836) (lf 100616656707719) (lf 100616656707719)) (node (lf 4228243487) (lf 1008893184392724510) (lf 4228243487) (lf 4228243487)) (node (lf 140752589652176) (lf 1098986071620747332) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 96217938927759) (lf 878287698908119056) (lf 1153049059096592422) (lf 96217938927759)) (node (lf 130304812884133) (lf 8264916043329066860560) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535120453641) (lf 918828887621337132) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 90169080578056) (lf 1908841) (lf 1908841))) (node (node (lf 810733705035423890) (lf 878307490923020316) (lf 1153055660595642472) (lf 810733705035423890)) (node (lf 64325255864341) (lf 8264898033328603856920) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854109071898132676) (lf 698134917183275016) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443662517) (lf 90169349013516) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1006706695) (lf 3277079) (lf 8560027923010472411158) (lf 1006706695)) (node (lf 990895282651873420) (lf 900815587818102830) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115288604825) (lf 7527172387765978988572) (lf 106115288604825) (lf 106115288604825)) (node (lf 119311374549144) (lf 13154607172) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 42332338626571) (lf 3457357) (lf 15973679214) (lf 42332338626571)) (node (lf 3825541159) (lf 6715299469142098378768) (lf 3825541159) (lf 3825541159)) (node (lf 140750441922748) (lf 7895990182247599030312) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892515) (lf 1098987171132375110) (lf 1892515) (lf 1892515))) (node (node (lf 44531361898505) (lf 878307490117713936) (lf 9076843020541638803512) (lf 44531361898505)) (node (lf 131403384971431) (lf 7379517363785671557136) (lf 131403384971431) (lf 131403384971431)) (node (lf 119310502125705) (lf 7379562416274619760686) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040960235) (lf 8560027915313891016712) (lf 16040960235) (lf 16040960235))) (node (node (lf 84023517546404981246148614) (lf 878301993499017246) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 6936804533563976614036) (lf 6715425574329711493144) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 130855844003982) (lf 1098963530357309448) (lf 130855844003982) (lf 130855844003982)) (node (lf 7986913337) (lf 90169483231246) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 13355835527) (lf 3178789) (lf 127554355527716) (lf 13355835527)) (node (lf 1400995) (lf 98961684193332) (lf 1400995) (lf 1400995)) (node (lf 1548459) (lf 6420241643651337650206) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 882795697320525860) (lf 1663131) (lf 1663131))) (node (node (lf 95118293049483) (lf 3408225) (lf 8560036937906308562980) (lf 95118293049483)) (node (lf 101716168335525) (lf 702640712344371216) (lf 101716168335525) (lf 101716168335525)) (node (lf 97926681079912863791333380) (lf 7896125290236420390952) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 130856380489838) (lf 15906709733) (lf 15906709733))) (node (node (lf 114358941221000) (lf 878294296514854936) (lf 1153049061109858372) (lf 114358941221000)) (node (lf 3154452497) (lf 1008885487811330064) (lf 3154452497) (lf 3154452497)) (node (lf 8560262142083443769480) (lf 7379562419573154644020) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449960495) (lf 7305793433487435923464) (lf 7449960495) (lf 7449960495))) (node (node (lf 118209782145159) (lf 878296496611885096) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107957911) (lf 1008889885857841176) (lf 101717107957911) (lf 101717107957911)) (node (lf 14027399313) (lf 1062934733606715404) (lf 14027399313) (lf 14027399313)) (node (lf 140753327849660) (lf 972886380693209102) (lf 140753327849660) (lf 140753327849660))))) (node (node (node (node (lf 1204363) (lf 3260675) (lf 17181081620) (lf 1204363)) (node (lf 119307280507017) (lf 878300894926897196) (lf 119307280507017) (lf 119307280507017)) (node (lf 31339772813337) (lf 6420241642551826022428) (lf 31339772813337) (lf 31339772813337)) (node (lf 1761367) (lf 747682760227078164) (lf 1761367) (lf 1761367))) (node (node (lf 92919001325703) (lf 3506487) (lf 134152767569976) (lf 92919001325703)) (node (lf 8412526040113757855906) (lf 107215269298240) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12685058221) (lf 7527091324072197799966) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348688) (lf 1044936279022436408) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 25839664226315) (lf 3375481) (lf 8707745999584586399782) (lf 25839664226315)) (node (lf 15772000427) (lf 7527028265980833103888) (lf 15772000427) (lf 15772000427)) (node (lf 15503794375) (lf 7527091331768779194412) (lf 15503794375) (lf 15503794375)) (node (lf 6912794663) (lf 7305550239107557474312) (lf 6912794663) (lf 6912794663))) (node (node (lf 46732801122309) (lf 878294296783290396) (lf 1071975472529522768) (lf 46732801122309)) (node (lf 12282405043) (lf 7526983234382605828120) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939107644646129676) (lf 7896107289032050409536) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577896691) (lf 1062968268442927112) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4630814725) (lf 3195149) (lf 107762206408726) (lf 4630814725)) (node (lf 1269907) (lf 963877534184423468) (lf 1269907) (lf 1269907)) (node (lf 4362543129) (lf 7084360458003596869660) (lf 4362543129) (lf 4362543129)) (node (lf 135804116066455) (lf 891797948437413910) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 7379454317793297612932) (lf 3342661) (lf 134153707094086) (lf 7379454317793297612932)) (node (lf 127005875364007) (lf 1008918479804039244) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581247) (lf 6715389554328785485864) (lf 1581247) (lf 1581247)) (node (lf 843843) (lf 140750642249755) (lf 843843) (lf 843843))) (node (node (lf 10671480971) (lf 878294295977984016) (lf 9002893914660080746552) (lf 10671480971)) (node (lf 1062952877763674276) (lf 7379481334988652527632) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 57729259970569) (lf 8265105209906579554348) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047028777) (lf 108860778528776) (lf 7047028777) (lf 7047028777))) (node (node (lf 1237015) (lf 107212853379100) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593222676) (lf 7084324427007554584600) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027415751) (lf 9127813128) (lf 14027415751) (lf 14027415751)) (node (lf 7986896983) (lf 114358605185036) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 1543626759) (lf 3408153) (lf 7674728322658879438870) (lf 1543626759)) (node (lf 10551960965571011592206) (lf 918841538044854318) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 864792845361676440) (lf 918820091528314908) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 761939) (lf 13959913552) (lf 761939) (lf 761939))) (node (node (lf 24740957921293) (lf 3424597) (lf 135255500439656) (lf 24740957921293)) (node (lf 57728185999399) (lf 684626313834856464) (lf 57728185999399) (lf 57728185999399)) (node (lf 581699) (lf 8264952085320225423400) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 140750777180230) (lf 1990851) (lf 1990851))) (node (node (lf 5435957261) (lf 918813493921603600) (lf 8560181070686570725444) (lf 5435957261)) (node (lf 131403384938639) (lf 7379562399781945344016) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912455598217) (lf 8265006131814288850990) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742797) (lf 1153011673687425032) (lf 7315742797) (lf 7315742797))) (node (node (lf 87421443301511) (lf 878307491057238046) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857884217955877012) (lf 8264952076524132401176) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750395977) (lf 698139315498287116) (lf 53331750395977) (lf 53331750395977)) (node (lf 206716105818168) (lf 114358739402766) (lf 206716105818168) (lf 206716105818168)))) (node (node (node (lf 7305658333200028598407) (lf 3309861) (lf 101166210285606) (lf 7305658333200028598407)) (node (lf 29140078338053) (lf 864791188308672547) (lf 29140078338053) (lf 29140078338053)) (node (lf 1564827) (lf 7379472335485979164702) (lf 1564827) (lf 1564827)) (node (lf 6510321741) (lf 1062939682415673380) (lf 6510321741) (lf 6510321741))) (node (node (lf 95117487743109) (lf 3514795) (lf 972886382169604132) (lf 95117487743109)) (node (lf 128105521160359) (lf 6346391609265000529936) (lf 128105521160359) (lf 128105521160359)) (node (lf 125907571875973) (lf 6641611587432091074604) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443613413) (lf 135254426738806) (lf 16443613413) (lf 16443613413))) (node (node (lf 12013707411) (lf 810731500307120152) (lf 8560226107782356140102) (lf 12013707411)) (node (lf 385041) (lf 6346382606463792283672) (lf 385041) (lf 385041)) (node (lf 5167996939) (lf 8265006135112823734324) (lf 5167996939) (lf 5167996939)) (node (lf 16040943791) (lf 1153029265873731592) (lf 16040943791) (lf 16040943791))) (node (node (lf 7896026202252887867526) (lf 864783498371137576) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802102669479) (lf 6420178592157042720796) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085556881) (lf 140747891376140) (lf 123709085556881) (lf 123709085556881)) (node (lf 17248936127) (lf 972891878251429902) (lf 17248936127) (lf 17248936127)))))))
set_option maxRecDepth 524288 in
private def p40737 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cde0289336a6771c6c957533984e21c7c15752658e4e499299bc5610a114cd61a682aca66722a446592c6a663132c135532f924e20c4049532da43a230a992d32511154cae4798888a65318c433c5327869e0ab2992c8a91196145a952c4e70a9a4a92991c79f0e0a1b9298fc4dd00ce14c4310931d263e075a990c65b0a3a19528ebc4e523ad4c261f593089f9700c40168fcaa63f215c463531d8e36188428c531b812620e64798838a633087c03680be882f1cbc038852a882b105423d8416a62f01040b292e2a62b1be43a5528184de4a02984c27126114c4e25f9202a623221c424c91710914c3e31a852aa61b004400681f8a61700340fd53098e2a01941574857921e215a983c3090ada03021f0c5f90d650f761f0847507b94c1628e8640a43701f490d522d899248b2981c55d0df61d12100c4c5100d07f6100801903f94c06980930320ee0ba484c530385da0bd483653019e8a3cec1758f36a5ff110421e8bd8a5fb16042ea52fb82fa06ca97cc01f01f2477297bc6b50ad21ada068c5d90ba603440a552f581920442979c13f00514bc63ba85d2a5df130420752ed8dc200a2975c17d03f54ba68cf919b0f124672142c26f006e0cbc14252e782fa06e2972c0c902954b8e0648114a5c31e7c3dd51ef847a47bc33c52df89ca1c042da850aa5bb09d4165c73105954b6e34486b2a5b31acc96bc66f0ba52276491889ca5ab1394382850aa5a70cfc1a3831d022509b6263826c84af08ec12b52d18192044a967c2410476044a966c277063a00a2957c05d255d0f9e1f382aea59720c440bc8171182145a964c01b0dc94b1e38f851789be145a281c4e50a054b1626f80690a314b0e02d80691f154b061cf8486a57f11e4242833ca57b09d439686e4a577220c41852b98aca1d1295bc2fd0e5a01bc16352b580d649fa959c09110f321e4958c9291065223648b888ca55f137c28b8091255b23044938830a5570c6c1b048df9246237a954c78702961752953c4e50ac64a960238508a5471b943d28678a5431c843a3529f84de484c144529d91ee1a82490c48f099d20a6414892089ef137427b451389be144a94dc8772533249c4605297a52e421c1679076a52f0b9c16d906aa52b19c433b85b8a5270014077529184de0a12947c06d01754a3603580710ba92b865708ad703a62b32945c7210e894a2626e86e90a7613da943c84110f54a162c085b8a5071e8433c528187661bac01d8286a4ff0c6c067814aa4fb49f40af81511fbd49f67d681591f7d49ee0be81b48237132c4044117822e003c08d51d98986476293cc7d1100d49de11c84b5038a0982330c8fd11fe22c2135c23d04d5168625f8811100e1ca424e868b0fee1d5c0de459b8b3619842d05275902249ce25f8808a4e3189c937c8e710e149b634787f689b7161c3bd880908fa1d6a0dec7f50fee1e7c37f86e4836f06dc00881bc89b309cc022870707a20c0c15140c389b611cc26c40c181860034060526b80a2141240dc8331033002c40d88188b4f03342d3811490c3248c43052698992202a933c6fb0a05499613a83fd05fe0b22931c6eb0509491e273924690a317147f34805898a2012411c82310a1498606783550295497e37c8746a4bb0e9c243525b873e104292cc0510371494e2729252a4af139413980530051495636a86c724a7142c2f78508a4a316fc31d8678a49f385c33c524d8e12014c28348bd91e622f2925c92910f149263cf87d2a48f18d42a7852aa48b05fc24348818c661f4a413c8271101034e12080d2a4871a242c085f10b7148de2e385c506cd20b643a86a3105a2402436d23710d94906165872d0e62202a91fc731059148f613a82caa477060c0fc523982fa07e22fdc5fb0d6548de49688f4a46b0a3419e523386360d9a918c5c90ba242da917c457240d09b611e814904d9485611d9214a45b1e1c404522b84ea1ccc16552298936135a913c8bb1083245c4205225893a135a911c23b0d260962427c90f109d242e48b890aa443203c3b88d2e912f20b444b521f8d16128c3fb521d925222e290dc7330591486647a88e3925a238a90bc86511ed239e41488e691d323a447f889ea41708ec90552158d22126c12b5213917a23cc43f52118d1e16f28e0c6912381224e449892310cd482e349920aa41f0c6c8f8520d87260df459f520b8952095a904c31b06c5244639187448e9f434c3ed90968e9b1d34363874e905720ac488520789321342902c45709a1480e22991c4a40312041b551ff8216095a8fec27704f2121a8fdc31b068547e63eb9096a3ef129c3b887f8a3eb1f5486951f3915a21964958864a3e30a2c24f833ca3df06141354891925622424adc4e909d619e24acc95b12b200a28f6c42107320ef28f5c6050c2d47a63028626a3cf043414a8344a3cb0e7c8f1c31b093e121a8f0c38907262cba8efc4a1035a0952417c82f11c6189a8eec25704a612840dc51db87320fba8ecc23d03c209aa8ebc7050a11475643b8883924e220a459c82d1165474e0be8028a3a308f413651cf85220c428e6c8ab239724b4436487391fe21ca8e4c0d50685471e22891c5892e13428e1c49f067d470611d810f094a095a12ac23b04a946fe11b8681091e09228dec2390d2e12c413046a7816e08d2352c6a70cba1a928ddc75b090a19e28dcc5870ba5) (q (ReplayFast.packedGroup 6 0x4f4e34587f0a7a34d4c35853cf90ca46fa9e6c7010a154f2e1fb81fea74f1e5c8395385a5324b1a995c75712054c8e01c93a699e31bc427c4c73976233c40e38c72a4430d34156510b860202fa40ec81d0251415e02386fb0a0d414e829865720e941561a69220a0a73f5c83a932b2216415c0209323270a415411493c120e2414c836906b05ae4f22829c22920a641c28ffc49b04a94156058874ca0a7018c82a91ff20a54f261f29332a65701c420b892720ea08a4995906ca78f175c2c093c5819a044a9e1c3a1030d442e839910b27864f1483953c1860201bc05e53ad84ea00a2885d10b20ae010497e8504a217415c020910aa0af3edc83993c120ea4eb49918229278e415c837859320e64eb49a9928502e62da282cc6bb09ed415e0388417124e24a420a905720da41dc82c906aa78f4f0c9e2d0710a5e41ba9e1c071124e41bc29d9076903b212440e505987ca0b7c67180b116ad415e82b90550fb241629e0d3bd008e4d4c2848505277f1c0448e53bd808e442e038910aa77701c449353b9808e4ede37d8508a76b130c13353b38b0a034a9d8ce790cf14ebe2c984f6a6eb4dd427b53ad9fae054c7db53ab80c20d3438a82aca7531cac295510b8a561b1c284481f8f2e1e4488543af875e207a9d3c59325114e8e0319240a3bb47749635385a66a41ca9b9c7010a0d4cd63cb9076a65741dc3ec907aa64741d498ec21f0cad4c4633985d4a4c703c40145241a58e1c7c1a691dca44304a498882aca3ff4b1c38f834d05ae4776465888b055924b639682c69257132c8e849298e6614aa493c7250a5506164ad818492472034910491984764772489c27524811d3e3a790d8921f13949d1490780ae4e12482c05b2669240e272932291ff01a499548fd89be4c72479c06926e523c613792628b43168493a4249846e092212ec23904b9098e11c8262916b1a448ff428384de0a0a144c26f05110a061378280850f09bc143424b846e092a126c2370499091611b8244848f08dc12344f589ba13d227dc4dd09f5099611c826484c308e4130425f8472097a155c2710555146626f8518855b09c4156451b89be146a450c8b5114121d645a887490d722d443548a991fe23f2412c8a9104920ee454883a904323cc41048c991e6232242cc8f310b1212e479884a908723cc42148d79226235a467c913119d2136489884c919b248c46648a59256229240fc92b103d234e49588d28eab24b43aa48a7925a229a44cc92d113123be4878918907f24a441f4815924e20523aac9070ea91b1648286c491db240c362466b91e219aa453c8ed0cd52296477866a88e3229c238481f914a11c2005c81f0015207640e800a902b205400548219042002a412c82500154d460319350a60f08a4983533980d24ce220bc4e7082d0a163778284a58f01a4963528185d64a02935c4e524d54e9625d9206a4cf1394933524780f6491a930c07524c1061e11f8186864b09dc19242c784ea0b1a162c2750589094e11d825284b308ec12c42a584e60a92151c27305450a7e139829e854309cc15042c384ea0b0a282c4e50a09142e272850a8a57139c29543ab84f20eaa307c4eb0c1d0a76139829c84d308f41344267847a099a283c4e50a0d48fe03c923ea6f71cbc9bd526580f2499293cc4c524f148ae03e922aa49b139492651f78d1e47da9d1c5af0a0d4e86240847d08214e7e0ec8028825704ac01443478b1219e21a0c34108ee0d1a9cec66f0bad4e6e0c4822ea733155c2738633082d4d4e33785d4a56f1c049a951e5898247921aec18303fd0b2617e806f04ea4adc396835706ba0b229cbc3ad0371222e454888a85930b241fac3f5090d24762c085ba90b7247442d523f84ea103491f53958ce619221ffc27507fe1cc416253938b02174a97cc69125f14d1613a9344a723184c9c7c8f711bb24ac46e4185a50619e40c2860ea71b060433c44f989ba13e2157c271055d4e2e0a78090859701e413a840d05954e263898516a43709d490d5387828200a2993c271264d486e1fe921aa70b1c5499a538382b602429a2c73126894e063c39268a6ff1a2448b537da5760232987c07b261d4dee273807b0c7e14aa484c9291211245e2c08678908b249c422490d922e24329aec22126b94de61128043017d4cde37d9336a68f1c949a3533584e20b6499a53778dee02529bac6bb0a2d145626f8514a6e70f9499c5371844a4dbe02180baa66701a49999338a6db09d490d5333a666222a9b5c6f9254114262728508a6d3145c9b3c129109223129b2c6f911731c8c3a343e7917224a403483e6a6c71c7c0349324a6c312e4207847509a14d2e39383010aca4d2a429c92710a54d7e3398640a6a713940269352a6bb18dc20081fc879b0f341e18486a6b716042eb409784e2025a9acc7a7090d4c3e39284e70aaa4c3a9abc6d50dae00a2995c4df07d64c7499c932b11914d5627386f7009a152c9a9c5b50a0d4d1e37d9346a65f18e433c48c1a65e23029a8c7170a2d102e02e8516880b10142058486a69f1aec957491d915224729a6c27505914d2e37d874aa6930f4c3dd43e791864b1a04bc71d07cd02563ab8772800302540008096a68f152c3a2534587fe0b2299bc4e5266d4d0e38f92ae90df219443753418646121a99fc5d102e94ac695888b8a67b09c438e83eb055d) (ReplayFast.packedGroup 6 0xc4aad0c89d115d567e13b827506c1567634094d8ab37482c0249552ab3307b40f98028aad7196c32343d587aa55aaacbc32106cd565627284e90b6d564e3db87b90dc9564626181f504d5563e36986c70f75563626181e104cd562e0f1826aab13130c0f88266ab0f1a048bf55858d0245fcac1d2170d415606340917f242e1a8aabfc70528b61424abec10b04b155ee131957990da1a82abbc11d0bb555d69ca85daa2ff125406f824aa2cb16042de4f93a2ca3e4c299917eaae70adc20a5571813605d2ab7c4a90fe955b63178678aa471a4ca9155538d26554aab5c707054955a634991deaacf113c15b830aaacb14a42ed43698f0e0d961b4847d06c954de2509536aac70ac420a553b8fa254ea6b8c433084e35c2ab0c2b127420d8aaafc1e70465557621994e2aab71cdc3ee55598d1a477aaabc10524155556345880d0d6d554e2548254aaa312a490585b124d9553e06a859caa9b041412948138d16204aaa5c731058955263058186aa8f010c05e55458be21acaaa1c66d0c89135624b845309a9550603a82c2aa7f1a2ca6f553da6da1762a9dc1e90825225e44b87e2877f12fc40784d484fb124413e8437077d54e62c480d2aa6f06b491155358976480aa4cc6ff29321dca409c8130fed54ce0c095318f4a183aa97c7a7294954b634694deaa571ef43f055298be605caa93c67d0d39549638387030ff148560829214aa4712a43fb55218b0216daa8fc1890c29225e44b8924aa3b06fc313550f8b12543aa8dc2bd25dd4fc625c93f0aa330a2c1d083d6aa2f12940819223034a06ac04c80b1259a53c2a7bc68b094e203426287f7100e20243b494f6a5b717fc96d551181fe5442a8ac31b02761e1c2648366aa271c9c3a2551181e600a2a87c12f01a55436145830aaa171c042845509877a541e44b88e0aa0b0adc20755038d161fd2a80c73d0fc153fe40686b4a9fb0a9c1f64265896a1a640e987c504ca0fbca7dc89d10e153e639682c4a9ef1ca40de54f590d62382a79c8b3124953c6081922306860cf40d58703054553be25f94ed8932203c26b54eb8516539ca74c7e9067d539e14583d8a99f1264a6754e58206482aa71c7b30fbd538615483eca9bf17e435b54dd8c9a1ad2a6dc0750051531626394c4a9b3064c12454d787be5356240833ea9a712fca68c81109ad530607594c0a99f12ec26b54cd83960fbaa60c4ef299253042cd54cba9821662a64c4910d0603aca63c19d0499531609b91d0a987115c06154c191ae21a2a5fc86510bd52f625c8445238952ee1588360a9731bf414f54b78d1a095aa5ac6f5285d52ce10b92eaa963011415053bb8ab24eeaa57c05702aa0232a56c20d285a21e40004251809206ec11d82510cf1474e03991d2a9571c7c15654a9a85e056c95954a78d760ab2a52c17f0755528e03a93f6a94300c40ad92b328f5527e0ad8000a7bb4f74419549d82ee2c7a678c61119e1526e0a692ae925b01d449654998db21eeaa4bc1cd103152562e285baa927012c150549187660a029ffc55b27fd523e17286f30772023443c8286a89f013ca2753978dea4e5aa46c175022d522e29687448f471e8c1d554898e12014ca05548780f20ff49a65485809e1c1c1ea82a2a9070134282548182aa4abaa3fc02f255d51f62a48504a8f71baca1754798e12014c28554778972480aa3ac02d255d51ce1928486a8e31d64192546f8066024aa36c6d90d921eea9c5c02d00ae4e2aa35c55b0a11486e17b921aa8d31c240298508a8cf16fca32c62d0cf1500602694008343068414354638a8e243aa30c6f509ee4a442c5832725c5517e37d855d121d5176029940ca8b701448eb490f809a243aa2cc033255d515e2c59266a8ab1bcca1754538a961422a06c2fb281951462e68678a64f1c64993544f860a1bf41e782a2a89b1c644825445876a5112a25c6f90e8951262c594478dea13daa22c6f3050d4ebe37a93aea8871c5c016815d255d51062c1875a909f0e7c20941a1909e0682a1fc6fb0ac21d2aa1ec5670e9950ee39285550e9550e6393874aa86f152c28352ad8e660b1a1e5d2ad011d0a761e5829c99df164c677543580c24754910543380c2509aa18c61f0ca550be01b8329252150b601e942b87660a1a98cc56d008a0c1c98c542980ca0f941575427818e054482a542591be19aaa11c7070545508624f91faa83f1bf42ac941d8e4a1d2aa0dc1dd030d506616d834d19a5505e183804500de5032a0ac6fd0541504e37d92a4a82322fc4138286866b4e1443b429d866a0a72a07c6f52522484c27c540d8e4e1bf4a05d34d058e0a8c8f282a0a813070440a4b6d96da2b6c0e38b08a80f1c24150487d808e1412427c84f10f9501602385650179500e0d684a10d220952a00c5af0a094ffe2d78600a72f00fc9cb8286a7fb1c5417082aca7f71c7c034834f23b94fe6399813b058d4fde1af93f58e5a48f2095c17d02564baa496c35f12594fce01481eb02954fc622684d0a7df12e426953ed8d42229447b536780c64d441a89366a7d70e7c1eb53e98e620b1a9eed21d09ed4cd619186e4a0a7414c83993dd26694f9e33b85d4a65b4cb49a853e58a1a17629f1c2d711e54f8625f84d6a7bf12f426b53dd8ada41d2913c6ed018e00e419680ef244e13da9edc4bd23a14f6639093d78dee1d1a9eac4c5090d))) (q (ReplayFast.packedGroup 6 0x32f66e9936b111b11e433887f8872b374c40b8479090a0d0ca4a8e1d072a1bf495043958e420b1c1a4934d05de106c0ad832d08f2120c759883526d622341ec8395086632f270ed4951ba61c840ad832d0102205c01582fb1c3a1724a0ac79520e538767029415018e3874419883f01de165c9818e769c3b015c177802b01223874a575495a92a0bec17f8e74a92b374c390815b065a525437e8746a44f165c9135495925a0204a0a943d1cf5505623c8485068619dc33885bb02e241cc2ca8b30a75b37ec1ef86110772345a787c0451c953c361fe930c9e07171c7754ee9847e08f4102820d040e39d471b83fd03f13ace0ad802b0cee19c433a8eb30122017402c93b11c6e4c3c73d4eb382b6490401586770ce219d42968e1d295e0234702805d00b24ec471b85c7125207a42dd90730b2a2f0270ec20d0416387473d8e3700a24c3c73b85331cf13a460288e1c9cff1a5cabd4e15848208f47874df7832a2f026e9c78b1cd5251e39382c6902f11e42428343047e090440b894704e6495cadf80291ba637dc19694949bef19c433b85bd090a08ec23f8df71e1a38541b18e91069e297c07589aa9c2b0bec3c78f029ba7399c23c8485068619c433b8241047e251c92b85bd04e600a413d881708fe56c41b193ad2b51251e40b8479090a0d0c11f847f048250549208a331c2a0d9c1b182750052251ca4a84e50b2e395a4a3d241047626942728df71cfe3acc07080e70b26251cadb8ee91e0605a4ada82e51ba53856920823f048208f4ad595a9275a3c3473f834f06a200dc7488e1504ea052c014814d0daa56dc1638f03059a56d29d6d5ab146619dc11f82410b2a165cae295af1dd6174c1a784e7275a3a2aae2c677047e090471682750052570e27385daab5f08fc120823d029617dcae180290d9e141cad755c389ca56be3c58eb4ab5337dca4ac78b1bf1490692095a91bed505640b8479090a0d0c33b823f08fe19c412085bb0b7a1394014827506c6268471695ab248252546fb524186520cb473f4e2d9c5a0d441a68e929c5b19dc33886751c0e0d3c92749a1848208f42f9814a902f11e424283430cee08fc23f8671048256bc716881706c250544d0827324ae56fc01485bd09ce570c6f48ddd1bda37bc03092410a6214cc6fa83071b6d570e19695c32b55268623f8479090a0d0cad7881706c238b433b823f0ce20904a4a832d134256ac01484e50b7a570e51985972b673a1c1a68e0aa92b37a46ee8de7069a0cacad549a188fe11e424283432b5e205c1b08e2d065a56aca4a95c3134217cc1bf8942934308ec19689a10d9e28cc2cb80e1128617dc28395b2ab870cb4ad586d70d9e0dfc4a185f70e89525623c8485068638b440b847f2b5e0d84a0a89f50d9e19dc33885bb0baa28cca4a95bca82b56bca0a832d06f256aaadfc23f048256faa0ac2cd2829205e7168479090a0d0cad786770ce217242dd8817059a570ca0acde9059e0b6c6f394151be9570e11f8241065a28ccade859524ae3a2c1679072902f17442e4823f0482570c1968a332b7a165427292571d163b1401490730e3e01a436782850a0e21dc2968816ab8717243ca8df0ab834aec04855bf854209cc3668028946f12c42674a33847e09045198a37005156f6ade85950b2237b2adecdf10b2e3a9aadcd5b9059e0b946e155b99ce60b646e04ed19da20b9c16d8e729da339f41678e8e9c5b11e424283432b5e08fc1208df71d2238b401482730d9e39fc19482cf13ea56e475994951da21c7c6fb82731cfe0ca44fa823b134200dc36795bd1466141c070852d12864abc05a8dd2ab7b37dc1398e7f065219dc33885bb0be617244a181511c29525633b86712b7a525428355bd8a9a152c18755b988f212141a18e9104e639fc1678df7065219dc33884ed296a16f443b8a331106164c77495b90b8a3b42adcc71f00d256e2716c479090a0d0cad78e911bee19dc33884e509ce16f47598ed100721c7c0348e2d1cfe0ca437a82cf146e4a442c988771dd2220cadcd2210b923852716ce9109ce3b4438f84e51d6600e436682a1054a0b347168f03060e374c0ad8533255d38b61668e9109ce3b44034871f09ca3acc2988e2d2b72232428b55b980d21c7c120823d11124eac15687971c2a0d247748f0f82d2052a716c4e51d66139c76885310e6e0b3474880690072374c189815b079e0f440488e2d1e1e20cc90e8cf0ab5f19dc11f8671048209d401484e509ce1b342de95af1bee3acc76880392b7239fc15082cd05f20bec6e98f0302b614fcaddc713255d56e62728eb300721b34396823b065228dc4d2859301c23ba4adb8f032b6a0b3417287490ad6374aadac4e51d661bd4194803909ce3b444fb83011ba614ccada55b7928e139c76884e51d6614c417388f1146227dc43f80b51072374c02e8090ab5f19c433b84e50b7a56c41958a372b6e56bc338867709ca16f41958a372b6e37b42c88df10e5a11e43fc944b0ace37caadbc6ef0d9a139c272872d08f219c401b85971d461e4c75787f92542512c16683010a5a371cadac05d295156c636684e52b620cb451b85971cee0a8417d95b38f263abaad8cde705420becad7c7931be956b63c78df8ab5708fc1208a1b142e00a2ad4c32b1bcd569e0e3825ea9131ccc03e9488853f0f4414f55a581d6092aad1c2b1089e) (q (ReplayFast.packedGroup 6 0x36ec30883b71a8d57d637b823f048200a4ad586db07161dcc4a685fd0e8952e623c8483297256fc02783daabe31c9ca3d55e59baa5794af855f3a87a373aaf8d4571b9d57966e0870d0e4e1c946e195b91b920d3c03494b5246f47541564efd800a3bf4af29236abdf3b242998eaaabdb00c40168de6abcb1bdc04a87210bde1d12ae8c2e5296948de04b8e649f97174470943d5809e0f5277ec0971cca48dc04b800508f2121419e87031f9657442e28721000a1c0ca2b87211be63b2477e802d02b61c6c95782cd0e8d57463909237000a11e4242833d0e06090411f827308fe1d1c3a2830505f60a3401485c90bee57641b0894d0ff60df42698956a46f025c00292371ba151ee17d8746a46f373c39094569f97090411f92570a5a171476f928b1ba13b7e2968edf0a664a2c7664edf8a5a4a2c7574097800a121411f84790482025c91b8fcb2812495c19e8edea8131714a04853f0a725742a04cdc90a62371a7e5c005246e025c296823f0482578c38092571f9636dc6e08dcb065200dc173947b0a6a21ec6e488410ba236e40c5858b0a053f2e23c8485048208fc04b95e324ae0cf491b852d047a0bcc2a085392bc23b8c6f88fcb20e63b14137832928f617449d4887710fe05c470786351072251457f80c700ae3904a0494aeabc7578c29f85411d4d578e6e5853b1b8d48deaf280972bc648daaf5c1770295578e2a095e2abcb025c2968005246e14fc3c7949f1d6956f6751949f8e0256f291bc78f1ba9374e3c78eb4925f20cc04640979b7a0bccaf28dd3012e00b40ad892f246e56ec9fb5237925e36f4af28dd3012e090411f827309ce00a4027815b05e6121423f85c7246e527c418888310a657742a7878f1c2e015c4838e930e6624a4923861f1c8f385c7178e47120e05ec1038e9303ae0f8c91e55dd8f1e3bdaadbc05700b238449238e00a93f00b4a4f938b0122081470880592b6e38029fbc78f1da524be6de95e51ba6025c0ad802d048208fc92b80050e0609cc179823b0eae4fdcae884dd0dd217242e28e0d018e015c9c588331062487441f8883108a13e427b89070252162c74483490ee61cb41638327051a0a2c0768029037638940c7819d125e20629fbcdbd2bca374c04b815b2bb9025e120823f24ae37b43c78df90066025a6e9d5e51b7a1e3c9fb8de71bf200c404bc5c51bde025c6e955e99bda3b7e3808ede812f025caec53f78f1e57946de82f3005a056c9fb85c51cd5579e2ad95bcabcb1e5c72f55e38f1e3baa9fbd5bb05e61cdc33b86710cea4ec4a50878f00b6015c02c8ed31d12383471f892d27ee0ff418a55e182c2056c6f855df82b6378aaeec02d1ba5576e048805d1cb557660aa815b1bb9575e33b85d2a6cf031c0a89366abab17440b8536980c64da2ae9c2e728f557462e28ea29dbf16b404a4edb9db61fec76f55cf80ba1462ae6c23f0476013c0da55cb8eae4af2ae4cedf0fd23b5aae3c23f047606d2ae2c7012b5d0f2e1e588fcab7b16b428155b7847e08f431a81faab6b0a5419e52ed847e090436f92ecab631c042ad95af8b5a141aad4c52d0a114d5e11f824126ad525633b87210e4a174aa2bc6f70ace1d12a0ac6f70e894f7637d85612871387643c808c9bef057c2c98b309ba70bccadd4005800a399a446c059040e023240bc4790476120c6148d37198a067440b8d1508aa0f5a002c0051cc1205e6fb8c288317031c0a880ee800b11e42428343102e374c0028dbd0316011c72b86710cee011c2de8043065a1bb42cb8e1d111a1e54713488d8b2e19c433b85bd0ad217146988e250a6238ac390944b1119387605285690b8a34c470e93ad9cb614c473240a5808a490466280a5015215b45988ed102a2057c4968e0ea483029c598815f1cbd029670e8d31008a08ec614802b198a3b4449680a51782064c0ca84fb117e209c39f82891cf90296052927d16613876022804324821c8470e9314a48308ec614847909060f7ca0a8d149c3b08ec6148043008a11e424180ab06122f041eb81931a29062e33b84790ce2120c6db8047008a010c2de92410f2637d4390818b1c3a56f46f9856d262a02ac1848bc11bd60f5c21c8d149c3b1c842b5944a8317377c6f38ded08f2120c9d64005800a378a04bc1610b9237c2002cdd3102e001404b8e1d03161e4c2e48e128317017426f815b065a00ac063879327ba3abc02980511cfa38ac13782e5050a21dc43d887f102a210441c80ed031602329eec15b0a66489a70ec5c50f263b321cac5410ba23b3204bc6770ce216ec002815b065a020423c84850686025c0bb8b30812f16543c98ee6800b025c6e98817111a0b94377942f10f621040ad832d00560e540778005295214b437c928a872b0b94377802b0b2a0e54a2b852d0aba152ca54805d1d8932f63909302872b165c37c86ef0e4256f43a282e50a5a1544a54805d1d45025e6e9815b065a205c0158479090a0d0c33b823f0ce209041ca8cbd059a387492b804f0dfa0a4418285bd111a4f742cb8e971d0e388c106805b011a20c4441809725c23aea9eec2cd0e423454a25852d292a387c7118e2100b61bb421c93dd0119525611d8c29282b067469b4e1d805611e43388e7300b61fe4166815b0df23874a0a872126061d1473b852d0dda4dae27b8eb3a562024270ec7210b2e165473b930320e5) (ReplayFast.packedGroup 6 0xca4698883125320f546c08db98cee19c433a93b11cea017474f82ff24ca4d1471b88fd1d050f5669888312532220c4198329064e00b414f8005012e38bc55586f705de36e41ea94431b023a049bb948ba52a374474fd2c71ce537462728721047e090413a802909fa1d126c0c3270cee08fc338824124ae16e435ed3770ba50f5690e8329064e19dc11f823b0ce2090473c92570b723a8c9bb84dd09ee3b4c35e86f1264e3b5c74483d505f6389460c80d91b0136e6177829f2bc2025c7178aab0cee08fc338824100ba016c7448e7924ae0bec2dc949c9a630ca4193829f2bc2025c7178aab1a62017402d80591d1239e471f82fb2b7e49940278e991c4a0bbc10680009a6300b414f95e1070a0242555c677047e08ec3388241047a37d46e88ee71d9a00b4af0853709be0174ae88d31065239f413992570b7215cc7578c5715562ab406c8029009e38ac6c088330122023c16c82ef040a081c7478db91d3d360690e8819031e13d2698cdf51ba23b9c76695e12ba2017429b802d0cee08fc11d86710482522c73e827324ae16e42b98eaf18ae34c45568029009e0a547158d810326067404792b109e9522e02e8537005a522aae8c05d0a6e00b411f82410b263abc92b8e7d29170b94981d34f295138be04b8e2f1cc93c4629e95df2ba138be717829f000a121423c86f71e221d5c9ec82fb067a1dcc9a39294a50f0bfc9ec4f119c5e3c4417f9345250d3c4600286f71c5e1ccca458f109f973aac29e8ee29e233c442aa829f1dc63c442aa87911ded3c4614f8f11053e19dc2eb8e2f2bc24c0c17d8fcb05de394a981c29f1c5e24a4242847908fe0cf4981937b10154c0eaf086770bae57c49818de2abe311fc2418b2f027648ac3e88412a6070ca483987911d014a1e23f880a9f974ab409d8b1c9c5f0a7c7178fcb0e4a139c33b823f0ce2090498195f124ae16e494385551b9d57c60028fcb26061d5c14f86f70cee121423c8671067a4d1caf2c5b90ee54c0e717829f1e23372c3c88dd49c5f00147e586f71c5e0b3416c943b1d1938be14f95e11f96001437b84e70cee121411f84790ce209047178de900b6579498185b91c3202444188883264e3c446fc55eb81224aec99355e59c5e0a7c6f8853d260637b2717ce2f09ce3f2c39293030a5a0a7c33b848508fe19c4120823d0b724a1c1b195eb0bad57563c88ea6a6fb016c9be9326a50f001437b8485047e11e412087570ee61d2419e828d04e600a2717c29f2bc23f2c00286f709ce19dc242823f08f219c412093030b7238bc788c7570ee60cf41398029051a4f62717c02d0e4a139c11f82412baa09cc014804f250e016c04888331062487444193271d6a38bc6788f111dee1554a2555d5805a57547458e871ce652d4aefd213275d5756016805b012220cc418924b11064c9c74094b51d694c0e7e58725000a152ca0a52879d161e447494fcb853e025c242823f08f209046fa8dd11dce3a3c0ad82d90f223c147e58eaf24ae0cf473e830f065257545894fcb8f223c1402d82d902b600b42c9853d012220cc418921d110613dc35d89051f953bf60b68b14836708fc11d804f079e089c0d94dd985de3a7a6dccf0d1c890a7e04b829f1cc9102e2ad8502853f3bf40028485047e11e423f82410dee0a7c19e8273081636dc6ea8dd9250e37243a3828d05f600a46e18363069e522c9b38a59260636e26ecd357051a57ca205c40b1dfa19dc6ec87250bb5376620584851dfa11e414f833d000a1bdc9438dd8a97337a47498e8926ce381a943c273047e0904273855100520a343a4440b88f2121414f833d000a1bdc205852d0e9a0a34714d3570e89386601680331bd9102e2e38241047e11e4242829f067a495c00286f71dfa395c72d8de3006601740ad840b119620ec04882d905de393c72989a18e4e5792205ce6b0b8e396c38b840a853f3bf4002829f0bde1bdc242847f1342544c1b14dff9cae14cc72d49a19dfa001414f85ef0dee26846ec87250e8936ee6dd837d1bf70dcc5964dbb9b762c9a14fc0050dee3bf433b848508fe1dcc368829f0e8e1d1417f855106c6371698185da9b770e2459e429f9bfe00146dd829f1b8a0b34a5c95f49b8b00146ff8241047e1bdc3b986db0dba00a401586d11b760a7c77e848508fe3714af8804f06c637ec3a24d059a0a0e246ab4dfb8a5a159c2a893032bb257e44198831243a4a6470c8dfb1d55386676b8f1126a238626fdccf11c5137160028dff048208fc37b87730db61b74014802b1b760a7c6e2852d0ace39ecaef85670aa257dcafc88332496511475b94b51bf537fe120823f000a1bdc3b986db0dba00a401586d11b760a7c77e848508fe1fa46e2852d0ace1544943930306c657c4af295f52bfa577c6ff95f8abfb379c7408e7902b657ee38b92aeabf3024402e8ec89bff37fc419924b2ba23b02afbd5f51bd63a6474b8e7500ba1bd4a5455f585ca0bbc73a55e585fe1d1a981c241047a17dc0a552879b8a154477e8dd98cee176a6e2c0050dee1dcc36887449b771bdc2d687730da24c0a14fcefd1b6e0a7c00243b7a50e03ba14fcdc71baa1bdc242847f2bca57c46e18363069e0edc182829f289e375c6dd86111a120e1466a43b78dee57c46e1834f1b8a376c3f48dd7076e1c8c3eb8dd8876f37141398dc71bae52e4afa804f0522)))) (q (q (ReplayFast.packedGroup 6 0x33bc6eb8de299df38bcad5484b81b2397c6778dcf109528b633b86710cea37bc19493b0924703646778e5f145a373c4914a2d9096248e727834f1cd5212e2e887971d9903666778479090a282419e8e5f012e00146c080d91c5a212c7688c27006e0ca46dc95d310f621fc42088bd12464c8cad9492382be1c040238dd11286205c05a85070b16062c7068dd10a9a248c5164db99c260d3474749238f2e0df42f489231e15309e739834d1c09212e33b9377252a4d1c2ea40d99cbe36040af847f090a0d84677847914120cf411d8c27142e269c19480eb01b239e47398e0514b6018494a8129109622249a38e731da24eac73e4c279cbe36040af847f090a0d84677847914120cf404b80050cee08fc33882411ba216e46dc8c270052387c7688e2f065239dc29d8e7c9c5f2c9c0538cba9c3f19dc6e04dd1847e09042728047005136e672f8d8102be11fc242836119de11e4504833d012e001433b823f047619c412085b9184e00a46dc8ed11b834ddc2eb4db9815238840538cd29b031214677847914120cf472f8097000a19dc11f8671048237bc27385d71b0200a402385b91b71360672f847f090a0d846f48ddd02b20d340b9894899df36042868479090a282419e8e5f012e001433b86711b82575c6e78dd10b7233bc29a852f1d5d33be768815f0476387c0548e21014e33bc72b4e2196d22bcc0758b2e815302bc0548ae7163e03ac5894e1f9da2057c11f82411c3e00a26e8ced102be08fc12080470052374470fce1f1c960ca440b80b51285387e5168dd78652392a6e8c52d2a15373e0028479090a282419e80970dee52549bb92b92529370628686771bd2379c1678dc1252a1e5c6fa856509ea174a6e0c23f048237046f68701008e00a436e87729b8314bc9fd8df91b734ddc6dbc7971be9360623c848514120cf400286770ce2139436686db2bc934ce1948e769413397c120823f24ae19dc33885b904e6025c0228029184e378c120823f04e6011401492571cae057c2c9852f12c22ab405a8a091c9e0b6c732856d1cc1309e2738e5a955709cc0228028947f121423f8241047a052c2e88362902f08fc12089f513ee00a235ec33d0ee50f5628695d6853f3874a484097853e0f546e58e2f1d8a017461395e11be2025c55586770ba6175435e8d311d1624b451f82cd260641ca35ec29f1c5e025c55580050a5a13d21eac005012e0a7c7178aab0dee19dc242823f08f209041ea858b0d7a578461385d30baa4ddc19e92571dbe28fc40b85931d463a1c698c2d92685205e6f78de90e3e205a613c23f048257b492b8e18902f0174957851705b20b9417788cb1bd2379c6f5883b289e49940478ddf040e378235ec3d50b16025c14f8e2f1556001433b8485047e11e41208db70b26371c92b833d0d790f560028097053e38bc5558677047e09041ea8db71b92205c6e092571b8e00e429795d70baa376c3f48dd70de213dc45b9299258e370c51fc2fb1259205e1ea88169467115418548179c5e0a7c33b85d308f2121413d833d000a025c14f8e2f15561bdc3909377252a1d142b08dce89eb1bdc94543d5800a025c14f8e2f15561bdc1ea852d0a6e13d49458ed289eb19dc97843d5853e578400280971c5e2aac37b83d51bde13d416682d9117637a227ac05d047e090427a8de724ae38646f68091106648749a784f689eb017400286f7090a11e413d8031067a02444198831243a4a64a238ded0f2237e49bb8dd1258e37a21eac097053e38bc55580050cee121423c8671005a13d413d82e51e220cf41ea85b91d464ddca218eb487ab0a7c1ea84f505ca11e4242827b067a57847178c271466014440b8a3f1c49309e2728479090a09ec19e829f2bc208fc1208c27005205dc4a14c2788f2121413d833d05ca00b414f95e11c5e08ec02884fd184e34cc51f8e25032a06740008879050128fe172802d00ba4c0a27ac3d5005a0a7caf080971c5e2aac0028677090a08fc23c86710cea090427a833d2762017469882cd05de56e4afa8db904ea49949a288cb1c6e1924741883b0c42023c51f8d391dd200a474892949a63017401695e10dee510c0488e8110624ddc94c948a89eb0f54016829f2bc2001404b8e2f15561bdc33b823f0ce2090492b85b909ea3a8c69882cd05f63a2402d80911066487427b86f12b9134c6120823f04e608ec6988cc518322824014804f052a389466e819d19e934c616c88bb1d1113d614f802d2bc2025c7178aab000a017427a88cb10760244166867727b2174a27ac05d0cee0a7c3388241047e495c2dc83d5005a578404b8e2f1556001427a82ef012220cc90e8d3105f63882698c677053e19c42dc8e2f163e05c433b92c70a2e1aec2e984f7125a3a1a27ac05d048208fc92b802d1a6213d470f8d811c434b1c28b90591d0d387ea27805d117e20ec048808f05b23884102823f047a387c1038e391d1a4d740fd8e950c3e1c6cae74e219a62360637b88bb8e4e1d1a27ac05d048208fc92b802d1d2e13d416c8e851b0220cc0478e21117621040c58e09125a1e447504e21840a090411f92571d2e08f427b86bb2b9e573430f8e2103f6081c71d4d81a43a4dd227ac241047e495c74b8273047602446628c19141220cc014921d009e0a5427a8e21033a3372698c2fb060a4b1c74243d5853e001404b8e2f1556) (q (ReplayFast.packedGroup 6 0xce46e74ea19c8a4f642ed4e9f8cea15642b68640814b029474dc00d0082025235ec23f04821af240fce4f05aa3992052c81f1d360292748c06b27cd0296748881f037e0b3433a80bf017202940b28e9f1da215642b686431d1a0b3c8294e9f8cee08fc120827519dd3a6e33b928c9d23207c16686770e060a8419c8e909d2b19dc748d28d0129207e748816b012a027403782cd0e9a207a748c2cd018202e42b4856b00de3a3416d8ef29d0b05ec103931e83431bcc1dc81a09ceb00b49c580c71c8736dc4184e3b860a50ea717c2d9069a082c1f294af25760aaa205c7050815389e8ea92909c3f121423c823b0482044c08b804b067d145e29985169c2b05ac02080bc9bef08fc120827500fa00a26f6c6f5007e4acc9484dd185a60242555c23f04822aaa6dbc271108a220c15682ab024e1afc0e688149a0b0d345a043958a6e0e52662ceeb264e3a2a661d1cd099d29ce29f8eaa941301f49564959838e390a40fce6505b6393a146c2d905e63a3a06cc6770bad02a62c788a6812f02546f1815102b6380c0358dbc812b029404b881f000a025c052881701b2121423c847f012a02a419e828f051a0a2c3b58273060e0c0c9ab92ed0dca139c50484d1133e08fc120895914e62a4472980b10862262a504c005012e029440b80d908f21214054833d051a4d5c147827325da02543b586e509ce0c0c183847f09a2267c1c98a908153001404b80a5102e036411f847f048202a41398703008a0be418382a50052139c50491c7133e2a441c38a309413139c40b823f048228244cf89589413121423f81691c060d848e3899f1c9e0d3468240a9800a025c05288171cae025c0528005102e036416680951bc628242c5848508fe00e47258329296a21ec420818b015128262c58e4b1cae281601f86f51b6e52d2054ce031c2a17242e3836306024eb2053c4d11b750256052800508f2121404b80a9008a0cf40538095102e0364166847f1bc639ac504836306022812504c0451c960ca470a8e0302a20d447174a05941a3992053c0050dfe11e404b80a9014a205c06c80a70ce2180440687f4927b3aac77985311d9102a611f824101521af636686cf005102a60028097014a205c06c8485047e11e4120893d00521b6c05483070d7902a6120823f127a00a436d80050ee6378c120823f127a00a42738005012e029440b80d9059a19dc242847908fe0cf417c8303141228147518e870e2601a405488171d0e1724a138e0a9413139c7478ecd0e3e01a450485c9284e384a504c4e70cee121423f80a8940b139c242847f140a0d8c70a8e2d14b214c49fb4a0589ce121423f85c906c228142988e891c1a1c54a194a0780c24152502c47908fe29641be84d1152124f6002848508f209cc36e86bc902f1c04023855f2b5d036606c80a5012e121423c847f102e09cc13a833d1da227d449e8329140a38542e48362940b09d46f4847f2b3e37741a689f8927b08ec4ce82731bce03ac06f8a070be624f240bca0908f2121404b8a05008a0cf440b80d9014a3c3c6f18e57065239842b48cc3275a1714506c78f1cd5282604b8a05008a205c1738e4a940b205c120823f0052281436680a5012e207c16d82e705e202fc9ab8e4b1c9e394c15184492699281627380d9014a025c40f8a05133f4eb472b481f8ad2398240bce6501b3029404b80050cee121423f86f70ad61d2439087270e4a02a61b18e150bb5029604b800501b2207c05280a91dce0c049ec40a9812e036413a8dd1014a3a9c6f8881f047e09046f6892d1c1e054405480450052139c7628531102e0bc474d934509b23bbc3ea8eec902f08ec4cf893f140a02cc4bb8a0d032a573471340a9814a37c406c881f1bda24b47078151012e09d46e88ea70cee19c42dc848508f208ec19e8a0920e60b9c40b8cc50152330c2778cc69bdb025c06c82751ba202946f88005103e1d5c33b86710b72121411f847904820bf417c833d141237b401486cd0ee537b68398e9b08f208ec2418043014e389c1eb9241076630840708b28814b19dc338809701b209d46e885b9090a08fc23c823b090609046f1815f014a0b3418082fd05f20cf46f684e70052010c05380af01560f5c7108df70a76248c7118ae915a2064c5944df79d5e39f41948df69bdb1e5c7578e7d1d9a164c01c83290dea4a442978db7a42613da699c5350a763a8a052c797000a036433b8671012e09d46e885b9103e4f644968de3090a08fc23c82411d5e164c9f384e700520114021833d1cfa38ac19486f5014a3bca677c02909ce175240fccef103e56b46fa481f812e036413a8dd119de207c17c8db708f2121419e86770ce216e42e9815f05f209d46e8823f047609042738029014e02bc7108e1f1bee14ec699481f99de207c6dbceeb0f1e3b9a40fc09701b209d433b823f0482207c0228dec903f025c06c8cef103e19dc33882751ba216e4242847908fe0cf4aeb92ad06ce36dc70f813b1bed387eaea8eb49bdb00a46ebc4e70ba5207e1938dcf103e28226e7c0452b7d36066fa8d33865239f240fcdb70652207a677c677012e036400286f706021c9c6c085d2941337c41949072924734cc6f6484b9c960b8c72940d9812e0014242847908fe090411e8a09067a0364491884b06c6575c0a58cef059a3b4437b94951b0315643a54cef829a) (ReplayFast.packedGroup 6 0x1c0c4258339054a0f3c1894001824e399c5068001005600cc018871511fb16d472b47158476090408c8339279a39da000c0a51cce08ec120800112461c540a68113080204446fa8327067222fc47e90728e2b248c00087151bc537d62c58a2d0365378e0528e670476090476285b10802059c08c8e0d064e0ce402b8e79012221e44784923800202940b089231066576a491c161014a399c33b823b0ce219d4120921d2496248c72b92890b160464193833911e21c549d84923a5be399a47fc5b50a1500067338757001a248c000858b020223fc90e8a2d0f2e06ca491c04b001a029419380ff11fe492c4788e4a91ff23fc46193891cb523fe120823d00ba016c02b8e891c1a0d7c0a540018096012402680a5047608f408b814d11fe20cc048800100ba016c02c82051d46389473c8e891c7e1ba4a568f0d1d3123fe0528e67249623fc7118e770dd60a1c3b983b90dfe3ada47fd21d1cce1c547128cf11dae1bfc3b948fd904e23c238ac0a52b750e561938118836716c42da8ea6824f02540938075072a29cc0528095024e01d41ca8e670366390c47e8715005a56b238ac09500aa025c05280911062220c9fe834f014a1c5404b92af1da523f604a8055012e37d47478f05005a57aa1cac1270b92025409380750366025c1ca88fd1d9a37d4747802d1a6123f60d98127072a025402a800d012e029447e888910720244000802d005e0814ae38dde91fb02940d98127072a399c3ab809500e601d400d801d012e11e433888ff0e264abc01688fd0e52248a47fc0a50366049c04a807300ea3a2471f93091db50e561ca8ee70a723b1247ecdf51bc237a46fe853911fd049e0d9809500aa007404b80a51cce049c38188fd1d9a38346f780c71bc64e2c4188883108a4eac744812906a23b4c3ab872d257a38de3ab801b003a38ae23c86711be3248c6f3c47f090619d43d587e9100d378e2a08ec50a5a14fc6ec8ea291fb025402a8097014a23f429c871328ea1c4c29c80a51bba4b2c6f14a2d8dd213da47ec09500aa003404b80a51cce37d4709802d1c560244418888311fa391403c8e8f13fb1c7c48248fd9cce384c6fa8095001a38ac9b38f050eae025c02a80a5005a024441892990366006c00e808108f219c40df88fd00fe3c2439689238ff606f2093c1b3012a015404b80a51cce121423f823d257e57b47218091106620c49259299145a137c491834906c20af41b380790566049c73e8df51c26391413794a90652031c40c86bb18d2073c28c412789be025c04a8055014a57b40488831108a4a6495f87130a3237c47028de71c6e031c09381cf03a627f440a4df1812e025402a80a50e26399ca50879728b257a46f84a2d9d9a28b44788e789247248c04b80a52bda399c0d98e432b760254040830f057601e404b8055014a57b473381b31c86024441892991066492c00d8e7d1bea384c72294b529524d9c47e8eaf0de63c14784932b1e0d390e04a800d1c8614e4715ce2b0a6e3b9a721c52d1d9a150429f95bd1d8938ae29c85331de656c47574d819c0a4d4474049238102025c0528efd257e025c040816d12450a363e886488367025c04a8081014a121423f807d00ee0d840d992bf061e0a340b88b1512470dcc589428d8102025403e81b3061e11fc03b848506c2015400680a51cce17146c0828d1d1e39cc6f489231d0d36062a395c4851b025402a828d1e0a3a046fc8eb5124714fca50428dabda4afc04a8055012e4c9c4448839012239d41a98cbb124614fc6c041b3812a01dc03e807b00aa025c040828d0626390c2e280a5036638ac70b878f1c2538ae6f18831110629cc483944d1e0929ce747878f1d2506ce0528e670a5a376470c8e751c5614fc5398e871c7a06cc4838e23111220e44464e2b9cea38646fa8e451d1e36e47154e759c2614fc7054e438102025403e828d062601dc03d8055001a025c7218e751c2615047074e758a5a02040528e671cea542caf14e759bea39147478db9005a38ae0638db71de620c40d9888d1c55390e03b807b00fa01540528e431bea39147098e8f1b7239d2721c0a500aa01f403d80770f2e39067078e411be23a2c6f1802d018e0d347214de3a716378a6ecc5ad24990a3604a807700fa025c04080a5051a36e47168dd900ee14842e281711639376671685410b8a2436745834d1c1d0a3623f809500ee121403e8361012e020477e40a59cce0b340528ea1051a3a7c425809500fa0b340528ea11d3e212c04a828d00ea3a8433b85db0eae029416684830cea0a34396890d290e0bcc1728ecd1c26391473e84df00ba0554381884b012a37d400e800d005a031c95e82a305420f3c1e883271c561eac103817b07fe0d240948847109220fc40c88c5106a062c3608517011e162c757852d249924361798dd8814b0b3433b890d0e4a1c84052943d0ba502964868727014a36f416c8e8c921b0b349eb484b8096212a3bcc90d0ef13b4602895c69d4302946de4e9f9c960bb47324dcf8e02140a425c70306720a82052ce9f1c9e01bc05282cd012a373c4254e9f814a0b5c72940a5814a08a473044018b624b3a0fdc165012902961668677014a07ec035806f00e201b471c82db1d4107ee05282cd047e08f404a8041017e4d5c6e78ed11c6a07ec0fc84011d3d3b461668ed1290e38dc1738e449b9f))) (q (ReplayFast.packedGroup 6 0x342a884012bad23f675381591c151c5683981591c0910060b584008aa300046de43d5807e1bd494840d9814a00047338095256e0f540208df101b10f5673386f71c51049e33b806b0bb503666e48dcb1baa371c6e1852f27f50006733800101b214b427a81272bae399c48380d9024e00047068dfe872b05342008096824f049c06cce6700021bdc06c83950e4a154206cc0d9072b0f5472d40d981b2241c00080a51cce139c6fb9355198a23f451f814d0e2a395c2738df7048208fc0148273072a00cc048883111064c9c2e888fe872b0e5474348fd89ce241c6fb88fd00b6015c70348fd89ce241c6fb8de3048208fc662802904e64bb406c80011cce4d54052895d11fa382c7438e77006202444188ec111061fec910871d1d7523f613980011cce4d5427389071bee02940198091106620c490e8883072a23f42c5944709ee309ca5348fd814a241c2738df70002399c9aa8273072a00cc048883111061c9437b823b0482046419387451bda147461382ad05561c741f187d31d050e5611d82411ce623f41ca8dec998b000473387250dee14843a2495d9bc623fc3c88ea7198a00ccae048ff847609047408eb5006237b404883271066046490e944891fb39cc74380311d66511a06cc3d5120e399c00080a50cee025404b88ff11fa257403b80d9257e37024aec0a507aa025404b80550036007473380010dee37bc01680911062220c9f380751d124c9c7158ed281b3029448383d5012a025c47f88fd00aa007473380010dee0204242847f1bee01ec03b943706c205c470c8091106603644ae8de91bc237747178dea92bb120c23f840f047a34147438e391c0e13742c980c712ba2c2ca4b8b589a0b377c6c08e3d1a0a380206cce67060a4f6406c4ddf9d2e3824682c5931a09360623f848308360f94717840f1c16164c5ac48ff80aa00747628df700f601dc72048fda52a000447f934707aa000473384f511f923fe94a83d50002399c2a58e3711fb1e4476943d580020f54016802f11fa38646ef93371be523f67338001120e0f5401880330dee23f447f8e7691fb399c48383d5006608ec120833911fa04621eac05d120e00040528e67047609046fc8e4507aa38342d8840102ce04640a683270672024441892991b0237b470593511d690f5672283d49cd70bec4254e47848208f41af80750295378e0b08de29c8b241c6fc8e671c860174052814d012220cc925921d0476090495786bb0e36391408c858b0b6a13dc75d87fb1d81391673380a5064e0ce49488e4a9c8708ec12081130ee2044271fc01d259137e673380010dee025400e801b1bf238ae3ab87210dca1d5c7154e37812a006c37b8721003a1d5c71b86e49bf301740528097012220c494c88831cce000437b8e3f1c861c9c95786bb0e2e37e4a54947b1b01390e28694b91c5a52aa71fc05d012e02444188883012a01d473593271c9d389627b9213252138362ae95c4872b162c1ca4dd38692385a539c71729012836707820d263621fa483ce611cce00044838a0d14e619dc2e9872728ad29ce7338001141a1c9c5394a0d9ba6241c7338001014a38940068095009a3a1c744853300563a4c50687172902381a6e9c907001a02540268001014a399c153805b1ba657bc7128a0d1c5a38344188883264e0ab438f8ed29c1b00ac04881551c21374e15389071cce00040528dd31c1a38963908a729c2f1c7c8ee4e0d854e00ac0068a0d1c4a38349fd8e169c4b016c0aa80911062220c94c9327258e3b4a6f8c00d0cee37c26e9c00d012a013433b8dd31be3515c3908a0d0bb5374e6e985330a7a3b126e9cea30a6e3a9a506c48508fe0d8c04a8241047a575c0b3814a920f003404a80011cce1c945068853120e1c940268eab009a3f2c02d804b005602947338dd3106620c490e8883264e3b8c0b08df109ee39ec77b858b1bda0c9c9bb4df18096399c37a8a731d01374e6e9809094e7004c00a86f708f219c43ab8df10dc9283600087251cce1bdc2a880011cce28345398dd382c23b8a539ce670002003404a804b024e393c506804d014a29cc6e98eab1cf63a74711c6f52959383e37a942c9bfb37f456a819515d937f60ce81971595374e00680a51cce121411d847f05fe4a1c9b68a0906ce4fe45908ae7032a06745678449162d29ce00680950092386a506c725120f1554a0a48538e4a1bdc2a8c5510e89049e000852d0e4a505473340018102399c09380010a5a4adc732853f2bc650246e943cf84e6012c0144001800239920d9c701009a23fa000c1270102399c11d82410002139c3cb8853005600cc018802f1bee06cc1e78119120e0ce483949078e02518a429c8530f2e000450685c51d16016c05285c50ba2383c0aa95c1120d28364298797000202947118e2d141a015c5398df582aa0242539c83111064ff453948538f2e00044298df502aa28326fac5d10b8a378e0aa8e0e90a7029400084e71bee049c02587970102399c11d8dfd106620c490e924b1106214c6fa8de30ba2171483988f1064e52326f1c4e71bee012c0248081090a11fc7118367141248ac18a83fd0e66378c03e878f2bba3bac723854f0c3e24a2711c11d141937f6399809100ae378c2e88a0d8f1e28326f1c0572b6e383a506c6770ce219d4781924e9247065c143471580b6393a1e7ce771c46) (q (ReplayFast.packedGroup 6 0x3a36252810f06853a2e3be94409d13130c2434e8783a61a641304e83893e0a2c52a83de9d0314842ec4e7d89020d1273dc39707b539e625082549cef0a2c18a4e7586360cfa739c2e52951393e6c095169c8f00eca474df19bde37c2722c2d926f938be02d8e2e9c8719f430b4e4185ce528271ec00f25f137263828dc89b8316046e04e398d2a47a2093c6f3024d145e02e85169c6f1314a9d4e2d813e559a715c6992b4d2236017888c9c5305449134e258926536270cc49f29cd385e01d949080fb01f49fc4e13806e4eba708c03f281d38360c193ca8fcf018491047558fce1d526f0c4951bc1256634489589c1700fca234e0980d252aa1dfc49d077d33c601e8cf09c0f01b4a594e058d1653fa14ec04b0539380e16d93aa916b08ec45a46bd87921af2200c705080137de2738df69c03014ca034813893a204a6ffc6932add37e62b29056925301f44944df3847612a43fc876d0ece19e430486e49be3046c54191d90e521f4a6f7c4bd2b1537ae2648783056a48226f4c67f1bc7178c3514de18d0e56926efc687099e47ccad24ddd8d02124c35092172b39375612b959b0229374e15892ee9b9716042f885d69b93140c348957e91fb1a1c47e4dc7898e05241334dc38e5e18e42954dc1a77e16e26dcc3a113c1360608195369a6723d43504d05838a46f2677c6950d021a82662c1f5276931ce9388260984f11f4239833e96db1a640e38260964704e48e84aab898252ea541c4cb100d29960f084c3081d29562408475147f0a2c19f49e186c60d9c06494da9313127ca6a83d88b6712fc26485b292b316042f885ba927f01d496e47a38f46175a49ec0512a1524363488256920f1dc493648ff905a098a47ec0e104951e8e97280770ba51c5633f86a28b6716cc1be837f16bd16ce9068d5687e716a42d9867887e30fcc23483f08d7b05fc3d145b580b64ff22abc703066e0a8227ad24b272d1006028850a879f00fc37a84f8872b1beca29433980da05f410b81fe83f708fc12083ce824f0ee414340a78e02579a051c5ef25f900060008dbd0146029c03581fa814f029c73383390a5a0e54038840109da049c49e44019cce029c19c839500e219dc75588170ba90e562968e9b047e19c4120809508024adc359839509ce37dc0148e5f08fe12141b08e111d1a0d342f48a64872b3b24755852f1dc50ce60518e9b014e02947338677047e090419c809508020e546778e0308fe09d4acf8a55069a393a1cace9b0cee08fc12080b519de11fc13a959f13f2393c1a68e028673121423f8675047a01c404e806f00da026c04c83610c86334c639895881473a6c0528e67047e08ec12084f50a5a028c04a8401259e044419c858b0b6a0c9c35e82750052139c2ab8dcb06020e5449f46bd9d36090411d80a3012a04441938e67259e16d42c5833909ea14b4052823d0d7a4b9451f8349198a154468246bd8146025474d8e67067213d429692cf0b6a090411d8111064e162c20080a5090a08fc23f8361072a1af46138949129a00a235ec0a509ea14b47338e9b0146025420092cf0b1616d4120823b02220c9c47f85510ab23604757439591fa154438a40a389ea14b474d80a7014a399c33a807100de028c050806b00da190c35e8097072a4b3c19c85b511fe414a35ec47f090a0d8411e8b15159e2bf459181c712b113d605280a70d7a025404b847f00de12140358361120e13d4038867500da190c733823d1b7224344ac8b1d013e2db24acce39069a3802486c93d102e243429a8ec8920f01c433a806d0c8608f458a8b451602027c4ac8ad289eb1af404a8e67024f13d4038812691ff090411d8111064e4b3c2c580a50aa2370a35ece671d36390a2abd2cf1cce090411d8111064e162c19c80a7014a24f46e08e7d1d5e154637a890689071bd401f88fe814f029c27385511d3601c42ab8df70d7a4d5c55584830e8a0362241c0a50aa2029c038855709ce3a6c6fb8241047e00a455580951cce4adc20093570a5618d49cc848308fe10644c4867702ca175c27a8e649313025474d873701b2059472b8e5f047a34cc058853b13c22a0c4c481c51c6934ce23f848506c2280c4fc853b1219036605d80bd04520c32053c0011b7a371c06c8e671d36029c6e48095256e374c6998095014a399c33b85d502760ce46e04dd3847a19dc12085d503f6052a699cd331d8a14c47534dc99d22029e74d8dc701b2029c733848508fe205c2008395012a01bc03583611b9201ac7014dc980de267c7279419069a026c59f4dc7814e399206cc0a7014a19dc29685510ac615a474d80d91d9a371c6e48e8f0baa372e33b81fb1c8e174a6e4cdc7048208f403493a31c2607ec6e9814a9b8f01bc0358e8f2746384a06ccdc701b2372219cc23b04820ce206cc09d01b202526e4ce670476090474a8339867204426e3ce950a5a029406c8dc09b873a8c74393a31c15370611d82410226162c08883271b021ba448393a69b031e5c7534d059d4625747434cc58cee19c433a93b11ce625760348e16920f00fc71240d98cee036247fccf10772504206cc1650ba9029e00080a70ada36f2053ce670dee544c73384f5014a121423f836301b215440358e2d11fe029c483809b0e99241e04b848508f22c9c58a83070679029e04b847908fe0c9c3a6809b0612029a47fce6701b2) (ReplayFast.packedGroup 6 0x13497a53e1873e501a927c5911c15421e22082129ed7203ca6d92729ec31f1430281d30c4d3bbe1cf8e369037206c0494e83897a480a6dccf611e9e0bac7b543c3a10e52e479d40559d0608ecad280550992478c1e1955280ab127cad294ff1d061a4c02a87f90ed21dbc9f08e191b720e4c5544db9874211ec13c831b2812127c145833d0476493c6dc87211ddd493e07b924f0051015674191c11d06569c02a52d5887e265a02ac3931d0608eca7f93e115522a9402a839f093e506426292be80ab4f846d385e72ade2fc46d58aa515523a0ca7f828b059a05346c7842d2aa6527490592d5212242548369097035203dc277860109ea153c2b380291186424c84c805527115236390948cab4f0f4caa9556faad23a0e9f095bb07263a0c3ae95a723ee4f84ad68bf11b4e1a1c07085e706fe357c00091e51b1e55bc43188692396235c2ce866504da49dc655556faade5352741c14d29fe569c8fb828b093e3a0cad7939eab4f4f84ad395bb87263152ad3d5a70ee21d743d695ad27c20e4c6d5956f1b4e1a14a6a80e10bce21a443388d711be56de2ce86690c2d56ce31e8e9ca83313141cf87b92b261e94a0c55b1a3e6133aad7c04925a556b6a7f828b27c20e4c22a8aa9154a3154ad691f71c320f746d383a30312179c34380e129aa36ac43488d72b5e1d743b787690b361b942778da1016e1d0418a55afab5a53fc1458455131156b69f08393154a2aa4a7f845505160534ad387690ee21fa4ac98da70bce569415a830d0e8256ae30090d0ab4f53fc145849f1cea56961c993e11d45567e3e2860518e71a6463954db8ef6536aab7cbf12ade3152a5fd4bf0429545e3429516aaff4b9400692d0aafb1a4caa983d30ff155be0ca8daaaacf077c134553b8a3a190aa8ec7232701546e342848f2a2f0654124550580d601bc1b054ff872653fa3c2c785269a0d82a7fd3e1072233b2a67c1e52a350f1e24083c7067d3b4e541811b0e524c7a5dbcbb719da11045f84eaf9d5e3b4aa53c80f299d4f86407849f27c10f0624f83c1294d53ae0ca91eaa813127c14a9408a9cf2024403877b0f49536e3c09592a9b3127c3dc876f0fe553560708246a97703dc06954b985e60b6488954b39dfa1b922c1c78727021cc42c154ad8a623e02a55c5d10c8d52a62239052a94f0ccc24354a184d601cc8e8549d893e06c40849222a92f4a5413354958cde176aa48c5810bb5523e03681f8a91b1c8c405548ba4fe4b941a154878a3a174aa3dc481067951d602080baa8c701ac05e800f029551662b5874c81734c3403680b8a8a7514c17482dd20d5514e79c82d11e6d421e84382df05ba3d12843d08705ea3ce23c4d0d521ae1e24869544d9132218aa24c31f1df94e2e135938b23a1511e24f829503620f5a9d7d3af00da07faa21c42d17e150de020833ca86701cc93f542d852e26229fac06f27e9509e0c483dea8330ae4208541183e254129cbc4c9272d503e26391e2a813042419e540783ea104a9fec1c507dd4fe60df826aa7ef022410a53cd80f255d29e5c69112394efe9888642a76b552c91582c300f2191a9d8c4ad084a133a829c4cb20a54ebe1d0817d07ad4eb63e8880aa757123c2468c2ea74f528c2e9539f85160d029cbc7830efa3bba9c5c1d925294e1e2c085bd1d1e51a29bec3231df916162c28642a6eb11f440553558b0e1dec3ad53518236132c9a7d1d10b9243429a1c51d0ae14cd625194eaa6571ef4a8e53238fd6256cac9531f92b606f298dd3810b061cc41b1530985220f5a981c7bd27014be60d783d6a5e7123c47e52f18f7a3a7291bc065246d4bbe035807304594bb6110826aa5bf14742ec52cf83ce149432352cb89de166a6dcc47b090236e2964c66d0ce616f277bc2791ded3c0e3c38f02a57f0c7c24352bd83be4e7a95cc06b01794ace94a91d09d2f043c74b52ad84d24a560a292f2a51b11ec4055289896e098a943c147270d49c611f83a123c5050e3278232827b050c09e526d852a06bc1ee5257836255f2927c30d00de0c52920c121096e3a42913c2a920fd4886972800d25c5484e03c82c6a3bb06a40d8802897cf10fc2138be6a1cb12041b150598f5a1f7a82bc4b1087e330c5b64bb7887a10fc5db50558eae0cfa829c91300ea47427e5c1cb04213c4687490e10f1243925fcc48108ee12147754ba597f2074c5d24f0f890211dc1ec413d827a00a2786c4e92b85366613591ef03fd32865f38d99038e3282784c0b706213c1e1d187aa9e0b0f641ed804f054129065208a450dc93c0e264814924653bf62c3875a9def0e840144eef893e478c8fe83a30dc93bb61c18cec9d2f1a4412c47a58f9e3a5a2c2c6730ba5160e1b18edf06cd0c962c18585064918e693486790e5e1e9431c87d29dd747f499a84869dd312c42568ca09dcf012c97a4ee3854e0fc276fc07526993b6e12b825500924b8a76bc38d070e332a769cced06ee357a766c28b061d3b2626492329d8b0e8c2434ec18d961b1c3e94e7d9cfa0f7a75dc48723fa0c7c3724dd789d2375a74fc49f1d3d3ade14b83409d6b330c93b4eb3803e07fa757c38d06f63362753c69121a216c412b4ea386fe357a750c06f05853a7e19f83c1090d3a76265880a9d371e0c3724e9987820d1274bc7cb0dc93a5618f94409d2722cc2674e918d32098a747c5ef1239))))) (q (q (q (ReplayFast.packedGroup 6 0x3d5c16f82e105aa0bb46dc42df9eae0bd416f8db885c33d4417090ee9eaf3d5c7ba82d105d236e27bad11305a63dd27abd0fb21ee0b747ab5109835e069c94a50f5a21243d416a82ed1ed143d67aa82e121e944268848f9d05a644d2b58c49f009a014473e568dad625a32b60d1f521b15afeb5f8fbf02b63d02b5fc15f02c23c4a369c52b0da6183ab5ec1a7035e4a1ab4fc1e30c9e190ab4ccb4106de2cc2844c0e118492c9e1a8834d21110e0e5938382ad1b31f46468371160d0e0e1c1968d2d3e33021c1cd0319a20e0c59e4b27ad322c9a82cc41b20b15aee28e92d6ad731cfc3f14a33851628cab5bc4b72d6b12d46a656b3ad6a5acc1bd838d18d55ad65808b0706ea2bf2b59cc8d06ee31c2486c10512195ac6b588c7706f62bfab58c36f070e2c02b57c697096223fab56c86d04c55aae57e838718d15aa66388c7d07062c1ab53c4ad07d95a966618262ad4712dc73f56a198e210ac64e514fa2220d3c8a754e189665382b4fc36d06e22c6ab4ec259005219b40c3569b82120d02abdc697096255eab48c6730bb510ee21d842516312c9eb488b2707022c52b4cc38706f60e3465d5697884e2b5ab4ac6950c455a4e2168b549d67005c759569186de0dd4589568f83c64e2c36f86d50fa55a361bb836d16595a2e058816d0b9205dab44c019001a06eab43c6df0d9a1eeab42c0b102e9598e09c892a90bf084442e885f113221941f784632a2d489625f9224aca31eccb28564d838e571c5b6531f897a2c8a650c23b263d2e965d28ca0a63f1a4c98f54b9896a598a506c033141938feb268e3f0dc932e6b3e94b8974b32e45d255d5899608ec25491fd2ba95a0e08481ab2445585e22d90a28307101c0c15613ac26585ab40c21d04d559fe327953aacfb007c00c814aa547256c95152e1a5c2201a71fce3f0046052ab3dc5d10b9215ba0c1c1832cf31e9c1d554fb896a53eab3bc14706c9531e24994c6acdb554c0d2966d2b19531e34294c6acdf1a440d5966ea8e3076ca384e97894a3a5a91dc079247559d60d29552ac5f064cb17567387325942b38c48b077959be0858252acdb566c09e566b8a5201fab34d20b2b3637549719596aacf4a54ab380288e5f1cbc95156678c0a13bc3095665832e47aab31c871113a4ff2b30c5bf250557fe24d93dea7fb0e6420f93fcab4b1b1c38195a4a56757fc2eb51efaaa6566c0dc48b5847647f434888b50b0247bc9594907894e241ab2fc7872c7156861cc84ad2c0e56841f65653a45a594ab2ec4a7090d596e2e4891cacb3067480d56578e0a1eeab2ac5c91255594e1c984d31d45594624988932c11593e07d8344ac9b008400d814aac971314b20877b101559263e287deac8f1da43b787a4ac87132c11e91fd2c861fdab10c85703ad53b625f962089a712fca7684d2ac8b107c1f756438ed23b4ab20c6e50f4a1e04405563f8f52182c1d5563d883a581a97dd2fb20195856b1e96151afd58f621984211b1d4bee98692faac770e9c20856398562130490445538aa602ea306c60d0f5558de00f8011022558d60df8dc6ac6718042ea5631a70e0d12b17c19718cd58b621895b11c4958ae1398275061958a62e48266912706744495627836e065480656258082044a902c4bd2409588e1d28412ac43126426b55e9832a3612269c4d32bd1587e3e89380ac3b071c1085613886610e45f844d3901e134a9d6c7ad0ff1134e916838b2c2512e626293ac889712e422584d28d8b1ebc3d886c4ac3706743d983bcac33181430a56179afe10fc5ef5615884e35d2b09c37f1a193a6e1588aab06ca120474d5611ac222aaa872c25f037e558c6e987fb21c958462408dd2ab8b5714433560f8866133aa38c3a51ba50d661ac9470a9fb1ef4a7e4199831a0664412560d88060d82b05c3a5090d58262498685033a0922b03c4ad099d3a1e25a8e86ac0b219412454fb83a61a641f794fb04c1224e44983bcac070d0c19f94238096508aa7fc04b00920f5a02ad4ff00aa57a231cc7870c7153fea7f9601901e48b2affc5db0a3a1802afec00d03693c162518f050ff157e693d82a0abef128c00a95932beb0f6c02783d8abe7005c0068114abe31a3c2c08e8f0a12484297cc29125f12f9e5f395f0a8871284a215493854201141eb5443835a524ca9b4be797ce510a8e2c4c9238957c65f38d8eabdf05246e385810f0e4e042eb94910bde4deaaf6c32101f24ecaaf5c6fd0df20f729dfc51d277d57a61c9838b1a5d32e60e581c51971579e0c48258aa7b54f41b255e58db21b443e9492591422492af1c7310fa53a6e3fd8e9aabc30c84a9c55df84ee09d41b142a187ae56bc1504e9b86ae10420f8c77f1d3507ae0f881eb005157760a48dc70f0b1e14aedc07906c118e631c85da8f0b1e141b355d78b123752ad3d5a71bfd51c60679470abab1a4c11d95231da61d5c08d52578d22128492b55d190ca45faa66c7c5299957363058678a61312840d89308ab9314742b952b392b64acaae3c8712b8b218410855c3ab221952ae0c7ad031247aa55dcabb157e00a2a49d5af29260f5aadfc5810b621e8aadec1fd2b77195482255af87ae1c1c1ed541189865042744c39f1d1156b60c495529e0b0f643818f04ab4b0c3418a806f247955be1928486a9ff0dfc02a838b1a1952e603981f8a83311040438214a80f) (q (ReplayFast.packedGroup 6 0x139c2728f49216242fabccca8b075a1b5436686df0c9e2b243e98ac50f761f143d990eaaf1b5d640c495532f1a2712858c53321615e5e79d90910a66424abcac39908425e4e3e294faaf2356b44e293132f215e3e27484e50ee2041c908578b88a6030abc4c189158a5e2453e819d2aa62712bc4d76d15661b5436684e709ca55a4bc5978f08aa5e22bc7d78f13895e46bc68a7caf172714bb68ab303125e2cbc7d7592f1b0674562578b816608d2bc4c0b30e8e15d2bc3c23b0d26256abc2ca551c315d7e27390c32ebe14c48705783931e06540758978af03485c352577f8bc62ab24b0c5ed12c12ade5628195132d263e55b8195131d097e08e825eaefb39c44ad577b87be089c1ec577991ee1a72aa2c6892a895dde345977589d213ac11e8678ae7b1bbcb9e577386560f52bb8c32b2e7d5dbe54c84ef153d5db6bb6975f21a55db6bb6853109ca42a274dc4c51d355db627390b8ae6f1c6cb9b46f3807e1bcabb5c4e709d61902bb4c5c91f415d862f485ed13725d8449b57678d2e12d47ba53c9a7924282bb2c4c723a15d8e3568678aebf14b436a86cd0e8952b629f94ac94bf27a4b518a5eaea75d4c72f975f21a15d862fb975aa9970384a65575f8d56256abadc4e709d25d6abaec86711be1852badc1390ba9135e24b84d6aeb325b402a8a7caeaf165485657558d2e598c4f257538d5e39c4354895a87f7184427d43f587f60fd2368c6c70da21dcaba8c14f01195d3e02c803104160ba4049538380b64e0c9588038879701641e54a059e8605547f046ed8b26281201cc6ed0071522637794889c0349340838e0099e71cf439d8cf289f300fc27c548986560b8c9484df780a637dca44574d8ac251a2ba5c229017d5d0e0319388807300e4ba1433987c6187c19c574980ba00bc106809287cf0f9c6785747a532145aba2c7210e9135c66b88d87084235da397c4e70e5d0576016815d01215d0e2cb84f6a8df14fca3757418e124a92b9fc71f059e1f9c8ea83d4ae7b0cac948573b80de011417c80bcae73126c911573780ce188428d560d89025832a11c1952b8a545a6dcc4c11b714a7e21396068de71bd494f428980761bcc14443d187a2508ab9ac8792889221e3f3818b1082221a949d29301195cce03580baa70700b416c93829ba300c46e8573180b60b6404852c58e3e4b12b97c03f05115cb6432824ca53f4a7c27d4b698bd217b45b455fd803257f2b95c49d0fe55ca60e284b51ea15c9e24f828b1cf93a6624f84811d31534624e94d0ae4b17d435957238e7a10ac3f15721899e5c7e33086a4ae3b1e042e954418ece5102b8dc48b2c1d5c664079278abc31a54350559d892609224a3c075128d3d8634c8f60a9ab1a1ca6a4e3d847638f2a38c44f28e13a2e1918e8a824f00ec09353df89324f7a4d0c6f913414df6249959c82830504af0460d875218323bfc77f26f95c5e24280010eba11e41a15715806241ca6f9c6931be5518601f946093c3577c4f04db780be36daa78c4a529e104ae039812aa7e701cc9f9542da64250b2b87c48f2e1d50b62b9865a9f3b1be4a16407b8c6a01ea7bdcf7b0a763e72b89c49504955c466f08d1cae1f56c4125541b834e506ab86c5490ca55c2e09096a2ae1312c45b6570780f24baa490c4b112414a260909288ae0b152432c407b80f614aaa59c017001a04427bacf750d453eb634b886310ca472c47b826302b21a8a78dc27929653c4e7898f1b02b63eb2567cb1b087e2b3aa59c481074652cab63d6c71e3605847ef4cf58cfe19f467a56b1ad621412b55c2970e1545768ae8f7b2d563e72b81c6c70a555c0624a8248adff128c3fc56fda6be176ab7dc01f00220452b7cc5971f7d5bde0c081b4add309ccb7456f58d261fe29f4c07527d15bce0448212ade3147c39a56ef8a7e458a744c23d1d11377e24a8ddeaddb477412a56eb893e0a5493683c707ad461e247824aa2bb45748b78533230d5ba613b833ead5714c47c1515d8a7214fc8ae56a98cfe19f46d14d658cfe19f46b24cd3ad525aac1c68cd296132c24abd8b5ead3b12848ee8ef72d395b9e3ae8000a837182ca0d56e5adca30941bd8c1eadcb0e1c1b88c34a7d355049f4884eadc719fc33e8b709db71a4c76d5699ad322d82abec4a32af9454682e915107d6444262fc6810cfe19f462f56b180a65ac21e3c49f078d5b8633f867d156d5b7e25195930ff15b76340867d15ed5b6e34785b6adb30b2c32056d7837e3d42b6ac4b71ea15a3e265968f04d55b4e23d83deada35b4457f557984e655e2b68cae51bc22c2ab67c0e117f95b1634b882d04bd5a3e2658e9d2b164764b62968ead9b31f46f08c0482030404014440f873e131420756cb896e3342b64c2d927f552c638194b0a8370e84a0d56c782aa05647a04cd395fe0e04b544b3f801e00340a5437799a62cfc1c683771aad2cfe5af8375167d334e58e8cd306f63392b62c6e10dae1f4a75dc49f1d755b0e46e8612a8a7514c79d82e520d95a86862879721a555e613a830aa9af21946f053d5896e356289ac49f29ad43eeb50843d084e31ba87bc4c50f9658ea789c15502a23c4a877cfdb212a054c7dd4f579eae43bc7df814f1e8143be0a981571e253dd643682609eaf3f7c7d6815d1e353d4634b957904c136e63d2880a85eb0e7c9ea42e19a3a2d54ac28c4685bf) (ReplayFast.packedGroup 6 0x5a3a52fc00524e5294e40794c29477203c9394a3189364fc2511ca310ec62ab250dc0051bad27a62f189e893ef01746f649d1800a139c2748e0513a21abc2e949d1800a381427384e92efa1aa42e949af8a6a15047bb4983aede2a424bcc497159124eebc0937c86bf3dfc96a8f8e800b0d7c12280050bba139c274893b0d0225844bc85d52cc6047455985e3130526ae2c985911f89260e4f4957b153125e64c1800492c309144e8896092770d7c1228005127625848458a8b2ec124ee1af8245000a177449d83cb2ec225e44cd43cb89d213941e5497986be091400285dd09ce1e1c97e8a8b023a26ac25b8e7f0cf6256cb73959492770d7c12280050bba139c27487870baa598cb70811d0bc6297a1afc0050bba555200ec7c51c7100160028a53003a1a2caa684790fed007649d8a5315660d7c12286a511ea24048e588b32f0e007451589a5139a1a04247929f237a28dcb57837d071e288c0df841b023a286cb0889f6803b1a9447b8865071213a427289b7003a125434096f9049524ee559835f2eee0914bc397750d1e5dd433d89ae800b294c559835f12761ffc3fd80050cf61aac12297870d1e25e44d7c6a511ee240443288b3003a0e244d28a3b091e46fc125929f2f0647645114979848a1a9447a88f71202472c43288b3003a0e244d28a3b139a123c8df929f033a46f451b8a23135e06fc20d884e803b26dc5158de11531001600e80150046256c11d8979023200124bcc23b12f22ac49554a5386be1d745298ab6a5574aac54854bf8be2555296ac5311f494aae1c48a3094a71b6c366868f0ee525e600a84e909ca008c2db85bd0bfa04424a6c45714b10d7e4a689792eb625e44a6814d12761b5436684e709ca4aac52987450e8e15b429682cd214e42dc7a0817500660174048835f10624e148414a539cbe294a955c979297e53bc27484e70baa047412286a511ea472c954869704c612c49554a5392b6434486387930fda43224bcd655129a17dca5f82450daa1b343a2894d1276139c00e84eb29de1a9447a91cb0f0e25e4329865b0ff6192414681bf0442087c91e92d507860c4c4e4494d8f0e53bc529895706fa2532529c39306fe294aba9c4e909ca23f41258a992df3035490856878932534aaa6c68b12b553564078906a97f5d4c49d53efa14e5be48645345816605d2991c18901aa091a858c19529a92ac636a86cd09ce13943a2899e94c71254196824a92fb139c272897c87971a441e54a598936134249dc93b1cc21a3c4ad49d1a1161a3cbba49838bba13a4272868f2db65b9c4ad493b9c0a0914bb6893b2efe177470282450daa1b3427384e50ae215bc3a380b512c125f64be857092d303847e4493b9c0a09143c384e7218a42e42e4892b1fc21a9486e88f50ff6472cbb590db127627445318621101e4b5249dce05048a1a9447a91cb2eda25a44f285f706fe24ea4b4ce05048a5db434b84b7024209843108ab10bee25a24bec6d50d9a139c272856f016e1d1a4bcd0b121a217dc52c4977891e1a5c34086a32d5e24041be8389071e0474459897d12f225dc94f831b1556260a4b0c5e312c14736b8491cd146d4b5634b91bd04c24aae25b8a52a55327441be89dea17f14c4863508b8bba422a858c4e52ebe42d252cca9106fa29624dfc6810cfa26fa845c4e7003a13a401192a90ba52da62f18b68a09b14e47bc4ac5aa2e0654a5f4abf91ae23ea4b6c52d12d92aee33084ce956f00044ad4aa9a9ae23da53ac4a70fed0a3627384eb03d20a3250fc65521b926be53a8a1f1bc226ba545c23b0d22256a4ddc6810cfe26ea53ed27714d321b43524a41921a53948264a13860e1d2a4f9c685138b1ecc8f54997ac1253d430b496d8cb65db21e5c1050b7109161229787138909161e586db0daa1b3427486df09ca2acc554848f132e284cbac896d086627cc45688650492091447e867b01aa037c55f85bd0ee22902509cab31552123c1e586db0daa1b34013801d002a1b7c011837d071e0e245348a13148202c4bc78abb0d0e092443288ad253e27cc5458433056228cc53e499795662aa4247899725aa27cc4568865156d27ce36d86d50d9a1b7c1be929f099e28dc5348a8b095627cc1c9838f071225b45098a41026e0ac49554ab795662aa4247951715892ace407922487970f2c55b869303120f2c4cb8ac5032e2aca83cc691020a0962826c7732a452ade55b89c4959311149f74ab39cf229f2522c4cb2b151cfe348954c8dc7128c1ed43cbaf1a5e44554978903120f2c39f822b037e4134559864f15922b1430286e30866109c21e8a7d1516284c0f0839f13e612c463987bd098a496c25182b107ae29a4145836f14891b8e1e58ac509ca4244308909f2d0e394c37186db0daa4c8c851504d8e7e139c272852d2f2e109c54581e90ca51cfe36a86cd016602c45598a130e961cfc21e90988fa7429431090b287975e2411486d50d9a139c27283cb14fa115450987d32f3a2aca3e9c6d5079629f422a801d08924d345458a132f1208a436f864f15921f4c3e2908d05b23d2a1e5d78904520884bc6814d040a1b34273801d002a1b7c1d690b10a5a5e6456287bb089e1ecc0cf8f49217e413450982a3079641e487582d3268a422a858c22921622acabcec74b0e7e42ac85d979b8a663d12858c3ad0d9a1b7c56287bb0f66))) (q (ReplayFast.packedGroup 6 0x271e00d809502ca00043ae86770bfa5b6c2a693e6933b006c04a80d5047a09d413995b9061e26744e38a0b141e27d434b86850d42485cb8957538dae1b3c3a3944b08a202d4abc46e184ee09e424e84870ce200043ae87f90d9e1b843dd57518dae1b3c3a357478026006c010823b02220252b7ec7712df3129cb7455958d125652928d2512df95bb634c81c727e15b9e86d862120895b862fa86b0ac5b124cb1656df847609dc13c84a9090d5af63c38362ac8b0e64b2248058f4a2012b56c7cd100559ce20e9672ad3b0ac492d568f86ce288c1b0566d896a5ab2b2bc0551649577e1b395df0279595600b800d0225028e28e80a2a9a312f4a6851db83a610843e284b523b5330e6618260ac970e7c22483da9d1b1dc474656478b3219a430a544186465102b20c5f3123957fe0e38f50aba304e413455cb898e04dc13347158bca1c52ae3d6af023a3b22ad8c1c72b75471e25d91c6ab3306f440355958be21adaac9c80f2bfd55de34a9294aacf1a54aa6c8f7252954463e687c90dc953de34b9288916b12f445a54e78c0a1a7c9c78616851b0c6c919836123f60a3419e54db8b92046aa4bc43f2845503640884bf100d3b263c38ec8a7e7472c8de53f189624f3eae38260a72f203425187f4a7171a2c40381bd10114dae247843f269356c4a8b49978d0a06744cb530b8f021dec37252e38a7a0572713c03105a6016c71382ae866f0ccc19b8486a5ab1c8c3d386e4a59b02b40508028a57b0b6499352b1806614f402d936a81df0cb40774923819201240024757a3a211cc12b41bd8e521fdc3ab81bc89f300ec90e924b124613e26fac0571be94ab63ab872b0dc94aa602b802d2ea14a6e8678fe902ae3d2a94ac67d0d4113f627e810b0b714a1e30286950c4917fe34485ff0d6d3dd634b8f74a4c7161c3bd85d6a49f1bdc3a451dd82ce4b8a8e9c04d0366142c38287f8800b00148e94db9800a36e28e6c0052dd93aee0028ebaa2130014b6f4f1b800a3c6a77bc0051ded43de002969ca11700148844fad800a5af27b5c00523b93c36002964683d700140f54eeb800a559a727c0052579386e00296409c270014b254df3800a4ab26e8c0052cd907c600281f097f30014a6d4ab1800a525a557c00527152ab60028f6a953f0014a734a99800a4a1a548c005252904f6002813c951700149cb4a5f800a3baa515c00517f11e9600287a493c300144f04a23800a572a50dc0051be527be002959893d30014ac949e5800a54424efc00529ed275e0028e4e8257001409549d1800a4fca4e6c0052599168600285a0837b00140de46e5800a1b92014c0050051272629e924e937f0164105808c937705a495c49b782ae4aba4d2c04f2819266eba38830931f05f410b804309e9261e0ac8128930701bc180937882bb384c958815c92fb016c6e8497785fa5d2a4b9d29b252125960b5947492c30014acd959892b709a431f85d892af12c424786811f5a092a49ec431239924de0ca8246926716ec49e928489d7149caba4101890211dc1eb40f5800a03d408044e9800a03f493144e7a07a3cec103900c89cb13945d784331755139621c843f19b50f2e0d996570ff10a3600287032b9507ee00281fb0129000e9b48003255d0916008930a804f001487b81f0802b31c46368c7517f610ccb284005802a24044598004802b0054272828d13de274412286a519de177484589e90796266a002c4e5051a0014bc3899a800b0a3427280270712273452f8005091e4a7c954838f13ae58e44e4428d93a20914272802709621a5c273908b0d4a23d48e5828d04c5139e273802713a20914340828d2af5139ebc389d1048a009c1c489a5051a55ecbc789ba851b0474786401593a20914013800509ce13a449980152aee55ea00ac01509d6193c14689d1048a13940138a5f000a27944eb85e90e76109c35288f910521f843de9269255113ae00a828d13a20914272802709ce13acbb686410c861ef40df8933126e27944eb897d095a109c2ee86a511ea240444c88b307de118c267493793a2091446a80269267274412296e1151626fa46ac4b11ea11b7e45986d5891e4a7a272caad0029009e2728a1b004d1b3609b958c89cb297c548873b0daa1b343a284e5156242ac4ad868f13051b6e46f88d4804f5e1c52f895713a209144db85ed0d4a23dc432958714560054340800509ce13a455689df0db61dc401397528db7297c00a895713a2091455689df136e17b435288f710ca1a0400284e709d22a6447e802788c255dc73f40158dbe005452f80272f0e26da013c393002a1b6cbc3893680471ef471c4015802a123c34086db004624cc2f689770d4a25cc47b977510ca1a3c12488fd131d008e00a848f0d361b6c01189652a2e2584bc04023872600561218027002a06d452f86db0046261c54f8957032a386c4ad868f02262a640708fae937317b4352498ba79e23da4b6c48b0862133a36dc6db0dbf274412246db8d3625b452f8a1b15225d544c5843f0db626e4340848f0d4223dc4329517155d1b6e36d86cd0dbe482c254955329ca1a4c0828a230ee6426c9a487f8943717dc50d4a0d85d22832955c4c510113f1625f880a9e1b00147864f77897648221a9d08d21ce0d4c7f44e0d82060cf26ebc4952a2d2b267068486956f574447b4a5f901e297a556c005002a) (q (ReplayFast.packedGroup 6 0x4adc8714339806e4d1c86042af869a00dc86082cf0dea0abcb9e83d521c60c9c19c85b521be4ddc42990e7219e14f44be45b580b60b3c29f85b5110623c2429c03710a6430219cc58b0b624ac486742af80b621dc43f888310724c9c6fa90e70a7a0ab62e290ce82cb00fc1a682cf296a031c6db8876806f0ce40b280371e9614dc29990cf2166436c65e90e70f16029c871403782ca14b419c871f00d20b3c15690b3007e1bd429790cf21b600dc98390a1055e2214925942f2e7a0f54a228fc721c60c9c87585b10da2512a157d3270fce439c2e48fe8855b059429693b9067109ee2e490e682cb0ce438f8069059e09ec4c78f4b02ca433c01b856b055e42cc40b945f21c60d047e38fb7050a2cbc43b888306fe0ab2157c339131e3d2c0b290cf0ad600dc28682cf25760abc8508309043a03024c7c0311bf2433c4c78fc702b634c26fcc03102c234c24c7c03106720b3ca2f90b30dea4e144188877116e37d49488e0b1fd20c9c2c581668673437c4c787970672433a4c7d0df0e3e0b3c13d82a70a5a14e429a85311e96433c85990db006e263c02380d92ba601ac43b8fe911061f9a4c7d0df1f8e0ce42968531280242ca19cc069059e0ce47a5938511e300c4375883110ee02441c5929086731bac167938510ee22dc3c990e321da205c859803f079e0a1c3d983358fd243aa0b2c1650f2e437a0b2c2cf27463fa403583351f8e01049c2816510ee22dca3090b30aca4adca0290e306121bbcb9e832b214200ec141901d076a516c8754335859e4fec87386ed2166159419a872128aa05a6a2590ea806f1c7c167816b02d23f1c7f48329006e1f9c443973f110a162c859924b1bf223c486f42af855e4074707887721b64a64962861f26390abe38f8069131e221446182af06724b1295dd0c125764be698390daa577413c16793c8941b05844bec97d2576388a0b3d1dd02ce566c08b415d82ba28347e3892320394b5625496f4a57b1be437b87f0a39b004400681fe9fcf05ec1f4820903ad3f2e35785670cb13e7611f89e52e2d33d69be8cc7a42e33ba146c4c106360d8415e84a7051a279411f960a851b129c260831b2e2e49741464b21886607e21dbccf5076e19f43408c1b2aae2c82593c48b198d26764ce8b269da73604a7844fd8d2213f2507c4b5141d24f6245893c926f1a1449b49f3833a27ca753c23d281d0fee01e83fa9d2b14eca564e7388f65832711c05b257909e613c92d4930715b44c14e1b8a6a5d0a706c6f52e5d0a261dc8288945711f4515476b8ed63a526ccd4a11b31331e20e95a0964f08f476945838992160a55dc1af2dd52a966e796b0953f12848e64a95898a386a52dc6f72b49290621694cc940710b47e54013802657da4ffc4c72bb927e601b8e7293b70ba471149a78dee3e724a9c4b527f92526253964290db115497c47ef898a2a7a370d2692882544236ec5810be6175a36bd511100d1b3e24e84bf09a3203cacc8a3a876f33d433e8681183617b41db880f19d247041c48cc6876f12a419dcea72a4509de9c0878728821e920fccabb0d4106d625896ca812b20349c5401b812a5be404a81b506761d74000827704f2006a0dac09504ee09cc19e84a70129006e00d8486822312947064095812a09d413b84d109925af2012c037076e4a4200dc4cb003500865938fe7069e3f6200dc01b12a612ac239894900421b5c367827504ee09cc264880d09a25bf4a72833d01aa06d4370841b004a02c418787450bee05d408e81f906fa04420fcc9db154a2a5434b826310da37a20dac9ff06fa27e2012c025098a006c239894909921344b7487e904e60084a72801304f25d6c22d4111934e47f452d401b92a611cc4a4802102221b3c009801b004a09e413986dd148241f450186e1099613242688327120e309c262845b03f241440da850b203e0f7c85a87ef07aa537c43f8839111a43747a680b50cb547f6343970e9483254c01081111481391632886b89483081436b86cf04ea09cc847907d140602c41878f4d0e8a016c018808d0a5a391441890e9270a430c2e2933e94071b5c367874721c21e5c39d90d10bee280a4a9c27304ea0b34ba892968dc31b5c367962b2af202d43a246dd80421b743678a4080431b840104949893a12fc4078e7123f91b86b6f84bf0222254cb6f84c906fa2522088c11115660e4c370402195660082bb0c4c9090d5d7e33985cb0c815d4e24988fcae8f192cb924a4f87a6116a370d6df06fe1324527402180260084ba997470dc15d6e0da83deaeb31cec4094111829a0444ba957558946116aba9c27704e65d4c37084a706795d4e13b8273093a0cf404a4111829a004c01081112e8f5bf4089569d84421172adcc21d04521912acfc48f0d0e0922a55d4ab1d3953ce3028996a7cf111cb4e53498f7a204a7dbc32d06563eda513c69724ed285e34b9294933b08f44ce4a0f83a6567a4fac48f13e9282e247934893eb1a5c34084cf2e1e22ac45880d5239622a413186a3023a17740b849c7901a37fa4cec4cb23f9094e34982529027204c26749438c661762409d4f30fc11b8637083930712250a370c9530716289a268c4d1142e0e2452744d186e60df45134095897e004c13b801b04f2008424e96df090e19c400080952e8e1d7408c88130ff21b84ba9899d09a2271c2288453017d) (ReplayFast.packedGroup 6 0x1f4017901d007a023c419921d19e22684875407d804a3d2c017901d041a081c8509265209d0096017901d0e4e39b4a0b907b00fa3f1c0ab8fe902ba3fa47e390cf02a6000c8598593018e1bd41948173004a0b8c97c90a082bb15ac92790e3065e000c8598597007a062c421887f262a0a2487541578e4e24b48738791219e15ac927828480fb01bc03e856b1c2901f602090cf02ae01f486085590e9901f603790db0ada25dc05f8e6d282e41ec017901d0e4e4284117807d0ada4c54875415780de055c10f90da82af010405f856d21b501f600190b30a5e0b8c241402f805e15747a5402f8a96433c00190b31cda0204019853d02ba413c02c802f20f6513c4d29485214201d4875820b25361bc40478833243a13dc2c8859321c639ac7e3402f85ca152c867815d209e00bc8508059000642cc29e80330e4e39b49718fc70092055c7f4892d128e3b7c1aa90e707ea0584afd824f1bda4304193807d25e9055e00190b30a7a00cc3938157012220cc90e89c907f900be00190b30a7a00cc2af974f005e43aa0aec15d072b430498790da82bb39b403c89a520f6499485082ef02fa000c859854b219e14f4019808104ea143402e92e302ba3f1c7f4929b00920e5404885711066086c27a455fae9e0ba4b9a455d9306436a2a5d43d21b50ff69eb90e2872b433c0ab811d000642cc29e808102ea2c72017c833243a272487187e921d9000e001802f072903be1838334805f00bc0778f4a805f000c0178395a1be4cdc86d4335806e41ea0b2d04f12463fa2017c2f302ca430438983350a5a00bc7e3802d02b64aba017c1b3005d05960b2833580060144a85802e865b00dc84642f9859a0bc4420429fa58e423213dd0a10fb603b619a90ec8007000c7f480ed0253437c3cb90cf0f1e09ea077c02f102e1832001c0ed21be03bc0018f4b0abe1832001c0ef0a5a000c83d80ed21be015c72081290e323f1a094c0ed0f26437a077c00320f603b486f80ef1e96015c3c990e3256e3f1c72087970f1e14e486790e70b8a4302077c047025203bc7e3412985ce1bac0a880c7065200943c9858b26e6438a077d2b7005f1e4c871400381da437c80e8709000600d40178fc71e9603bc8468e0311122324ba090c11c36433c2af890e81df1c240298e6d05f201bc425940b21c61cb442240038e12014c08e8e6d00063d2c07782f900de37dca0590c10e5a439c094852d26ce3f1c42582858f16438a094c2f9249a5cec700952881df000c7a5870901da437c8468e03110a222441f88c92e82430470d90cf0abe205c926890f21c6162c7e38151018e03ba001c70900a603b486f901d02aa0bcc094820d040e42848278003211a380c44488392b525cc2001c3fd05ee486c03c82c3269a43041a4870d0a72000a094d469025243040b2c54921b504a6a34852d05e652bc418929900ae4e22076d01d0f2a3fa414290c101da423401b854b20f503b6a098f4b02aa00bc02b83950a96013483d8fc705ca0ca406380ed02520d2450482ff2142059470b8879295d03b6063802f108e212441f924b106a03b4140819325510a163ca8fe9203a1aec867945f0aba3f1c01a832d211a0a14926829f20f50a16196908d28be3f1c06381510aba1bec2c585ad21c603bc421887f0f16439cba282cd05f60a1483d432da8be3f1c2ae86fb0e3e00dc83d8dd9249a438c2c5832d110e0b34ba288458f16439a35dc6fb11e21c844c386bb108a423401b8a1320f5211637d88528d7740743ca8fe902b2261c47887210bba3d2c0ba802f0a6e34c484690db131e428417781652e92211456d88330d7608ac925897c931f0bfca1f497d9cda25f24c3c56121b525f603c926528ba428483d82e3285523c63ca85dd27c9214e1809438908b14dc4db47958f2a41ecba690da90835d2c850454b8a9651a23cad01d006e42343ca90cf28be171c7e390c1053f436c194803b26963d2c172815b00ba4f7417f90a102ca0a7a3cad01d006e423401d86fb21b615849a58f4b05ca05849ee82ff214205941d985030a12162c0268fc706520a0443d887f108220e494947198366438a156c17b0341059610690db266e407201bc037218205947a582ad2166504c42990de8c1b1e5c86743398b8a0abe3c790e6855b0ab415790ce855b0ab47f4803721821e442e890e6855f0ab47f480370b8e4302156c03721820b3c03082ad02b2433c2e290e7264e2214925838b07a90ab60b28f4b055a3f1c0208061069a00fc01b90c100e20b3c15790cf0f2e437c392855906721c641ea8877108a261c062879521c6006c37b944b255a18340144719806e43040b28f4b0ab21c94195941521c50ce6867879121cd0abe0b28f4b055a3f1c0208061006e430416785c502d6439c38c9327110a492cb9e83d521c60c9c2d88115018a281a156c0610dea00dc86082cf065252d40a880c710ee00944418593264e0ab20b2c037218200c419c90b310a6437c39288f10a7a436c86792470b8e413c7f482af02aa05947e348f190a6437c19c90b30dea00c402d803721820b3c4fc8fc7055e3fa42e390cf02c228349588ded21ce162c2c8832726ee438a157c155055d214e01b90c10b6b1e3c3cb82ad855a439a19cc05b006e4304167833921be16d49938e0321ce17447f445b580622214441924b11e2574cb9e852d1f8e)))) (q (q (ReplayFast.packedGroup 6 0x134228cc01b0d9d13e600d86d689ef006c3704277803609da27ac01b124513a600d880489b3006c966448380364c2a204c01b2a2106f600d81bc812b006c04a43fd803625821fac01b09d103d600d80f4804f006c0134005803600121f2c01b1b710f4600d8a9e8783006c8844395803643da1adc01b25450d5600d908a86a7006c7d6433980363daa19ac01b19410cce00d872e865b006c78641eb803607aa194c01b1dd50c0600d8e4e85f7006c54a42f98036384a178c01b1be50ba600d8dd083e3006c0f842e780362fe2171c01b15610b6e00d8aae85b3006c55642c980361fba159c01b15310abe00d8a90827b006c09e42ad80361e92151c01b14350a7e00d89ee853b006c4f4428980362792142c01b13bd04ae00d812a84f7006c4e842758036240a139c01b0b41093e00d86e48053006c014406580ca4cf2106c03b0559082e08e826482e71284486416988fe20220b3c9ab1f7905962f98105279505869f789ab2ead057624f82f482af1944b924153851e39d2094c2b32ced03be34787f881db192c359407d8812100c24340378fca1f1a012c05f018e2072001c02521be000c85980370a76433c298807c817f5bec8f74037804a437c3c790e70f2e433c2e4802521be436c01b8797219e153c8608713000642cc0768f4b006602fca408fe881db00dc01290df0f2e03ba05fc0ed017e3d2a076c02505e6437a05fc02521be03b405f90e302a64234037812921ce0b3401290df1cda212c381804529623f1c151940b0aae0ccc1788733214243041e083f526ce3a841ad8fe882a7009416d90de82530b3401290df1cda0bcc16d82e705e23d2c846907b214201142ab82c8817f0b3401290df000642cc17982db05ce0bc47a5908d20f6428405f8fc71c521e2c7f4892d21cd02fe736829d0592439c01b80bf01df433c2b490da817f00943c690de806f009486f860d004a437c01b807d8672430201bc02521be1c4c00190b3006e3d2c019807d243a28b42c582f321b61e5c86790ed0d5e526c300407d918620cc00190b3006e3d2c019802521be0bcc3c78df521ce3fa42e890c100ba1c4c3cb90db0a3251bc867861f040a196435790ec806f009486f807d211a00dc860871321b603bc05f88c30f2e1e3c86790e7125a43b47f486af00c650c428c40bf800642cc86d807d211a01bc0779379203a02fc01290df0dd248749258cf121d604a4850822909b22ec427c907a825301bc01290df1cda4a0483d80450e0e502c39682ae81df01f4846802521be1e4c87182fd04f502fe01290df017e03b6173907a817f01f4846806f004a437c02282f921b5023e1d2954880fb009486f82db006e430403e93a31fd101f60128128806f00942da90de805f1b643b94025804a423419a802f00fa00dc7a5800321661bf4022941f2182436c2b680ed203a023c11484d9017e1d2c875806b0e4233c47f4932d21cd023e01b8f4b21b64c64827856d005e01f4012808f211903b601b8f4b21b64c64827856d005e01f4012908d289e023e850841507ca0b5c671402f80fa00bc86d407d806e3d2c01280ef211900be296802f20f61bf403e941d218101f6012908d00fa4284017907b0a5a000c859852f219e0b5c01280371e9601144dd86fd2e8a0d4c84690a12632413c1f2841506ca333a03ec025211a0cd401b8f4b0612000c85986fd28764304297943d219d00de012908d000642cc03e90a1011e14cc86090db006e41ec37e8e3a811f00948468335011e413c03e90a1004a423402d8003216600cca278305203a081c16c8093106620c490e888319e2388c87590e707a24f647e3938321c5023e03e90a1004a4234047802f20f61bf41828e232542439a047d0db261e43040129363211901f6012908d00b6000c859803305ba03b403e88891072232404990db0416413c987808e81db000c8598033004a4234299853d2182436c867930f0b8e413c7178fe880fb00948468003216600cc0768fe900fa38bc827407d80fa0e52076c07d2182009484685d11c46439a03ec02f20f609cc012908d05ba016c00190b3006623cc7049339209e0d241f180ed119620ec03e809301224074102814d009e05f40a98a911971054e0aa8fe881db009414f408fa58e4302017c32d004b000c8598727004a0b3418082fb05fe3d2c83d90a1006600bc29685330a7a430486d90cf261e171c8278fe9041652bc419924b288a05a2017c02f203a000c859802505f641ec37a83011e9600cc17f90a1059a09d407690c100ba27e47e38157106648749258e0b29120f540a9858b21c60c9c04793772bf6439a0abc003216600cc6fa974f02c9054e00190b3004a0bec83d86f506023d2c07690c100ba27e47e3803305fe4284166948907aa438c19385b126ee059c8738a731fd103b600190b3004a0c047a5803305fe428417d907b059a054c419924b2912511407690e282a700bc80e8003216600941808f4b00660bfc85082fb20f60b3413a8df52e9e3fa482785c71246433c3768fc6805f000c859802506023d2c01982ff21420bec83d82cd041a00bc43f8839295e3fa403e90c10b8e433c047853d13b501f62999748805f0ba470740258a96433c012808f00fa42847a5802f203a000c859853d13b641ec37e88ba811f433c0b08f4a80fb00947a59265209e016400190b30a7a) (q (ReplayFast.packedGroup 6 0x8e434b93ec8c3b5454533446f8c1607b40d493c288d71a9446688f885e303f44e0855f1386137427184df09c20bc44cc82390d2e21144da84bf07de5c6440789b1100e26f4b94896f08d619ac46f861309aa1ecc4d6446b9dc218cc78043ef8cf6146219dc78724650bc640e82f1136a24ac0a488c885e3096c9ed9331099a03f44e0855f1386137c4b085ed24623f1431b863f2171086e54186370c7e463a07ec55f09c6137c30e80fd13861a5417889b50676266499891d9037e26c4312821b11d611ac23788a10f8a0fbc20d83be867703f417889b50472187410d81d313d226c210dc0fd05e226d410d855f13861a5430e86cf101e0efc78082211c910bc607e855f13861a5419d89031362086c26284b109c6137c7a886a108ca06fc47a841b11c65a543de82f0867703f44cc80fd0436157c4e184cb0d2a138c26f84650d42106c47a88e32d2a18943de81bf07d226c4178c84f086626b210dc0fd0abe270c33e89bc81fb18742af833b01fa210c4b589b70abe2af426e88752aa606ac0d289c910f208e475489f104360bc243cc1a50356157c43c869913e20abc49548758d26137427088d111b6260c43a85e70b31260e2af84dd09c6062430a8ac29087187419d88432aa61a5426e84e309be06240d581a5136e272455a861511b6238c31281bf09ba138c27082f113ce08e44d54843867603f44c1869509ba13842f2867f1086482a4c1c95f0cfe137427195530312258c30a88dd2acd21d62af80d501c609642528a42908703544f240fd8c3a0cec07e89a910ea554c905818901aa210c4f385e31305210eaa9920b01e2566c42149b78abe0cbc5618683157921e627184e113a2229a07ec33b136e0cbc34c80fd29ca08e426e8a392aa627240c48e5910f10cbe33e867f156903f619d89b70d3234cc34c823909c6138445380fd065d27e64e48e58865f137426f8e591cba398c6f294790a9239346e7832f1cd103f626e84df01fa396472e947d1cc5274626e8e58936f1a6411c855f09ba138c2708ac3157a554c4e486830312185446d89ab9cb2229a19dd5570675240e27184df12050cee19d89aa90f3137427184e10cfa21e219dd5530312274434a84dd09c60cec33e89b70c2927a622683be867712a44b185ed101e0cea4e8c55f09a625aa4d5c55f13562a9c2af839312d526ae4d58955153a19f434a84dd09c617b434e88f711ba184c3d691f7071628a24d5c84913230e4c4b148498d2a1374271867d252a274423288f70fae5b0a30ec61d12de157c4ca86950c3e157c4ca89ab132104c6098958888cb138c27086a113d223d42338465114d187642481c7037e187499889ea93df137427184e11d863afc9f649e989c613840fc846b08da4fb24f2c69d157e16624edd31f12c521264ed861d137a212443ac9a513d5212626f84e30d2a1894475887504722124130846d0d9e19fc4efca9d05ba2ad24edc61d0abe2b0a4e4c4a90d26474c12980510802142c38092d4926b157c2f189f0903b598c49a461d8c3a157c27184df103a270c4e4899893a3138c26f9695243255da4e4c695252a23d44718625037e4cc24ddc2a907e1207626e84e30d2612a44d486950cfa20744dbc8dd253926ae33e84a90d26157c26e84e309c24a5432a88f511ee237430a861303121eb412c92d503663ab475488a69353157c4f889a5a662482caa984f5125518660cb86188c3b157c27184e10472212434c81c70c3a23ac473887504c211b4335867d0d06270c5538abd101e4854b29896a9307137427184e11305268e34586b69343598c4aa498f901a48b24c3d31f12cd260e34186db8b321b6c30a497d89ba138407086870b3125dea4f840b0fe1258649a89b5263e2662367c4e309be1b3a30cc7b30c311c66a4687448abf1c6426e9555101a157c85a4947aaaa2034aa8492389461c22487ca4b14c23bbc524490383a63a1c937862491e74ea416948f1895e12c44e748179332205c4b848c986f626a245ac5050a060034b8148878a06373c38287f090f3509430a4853808e01c405d484b8f5a4b52424c6990c3a49bcb844847901a54fa422c393126a0df41c489a92a2a268a420c8411255210e0d2832890832034a6d9554907f11fc23c8094906b132404a483194ba545451a481daa3e095240bc7ef13d51e562f38794900b1ecc4cb47ef89ba138c34281952eba546a3f2c46314811f6e1cf84491c6d1e9633686428d9f1b3c47286248f2f12a404a479589ba1384979868729951e469a186fb0aed17ee34485fa8f1f521c3fd93048e97182424147338fa2191a397c4df0a3a42e238cc5f52aa91c2626280948c3b138c26f81c70c49186630c865f0c391bd61f58e268ddb0cc408a46e58f5a1f8a371c6e322ee14cc8c846e38a7e14e48b046e1873e1b8a36cd38d24b11b5e712944d2c891b3e27084e311491aee26095608cb312a434996688c1b109c216842117b116d684890990a62424a2d8c077124d059e0b0816687eb06941fa4565808e15949db45a183d609aa2afc68b293e1fdc3f8847309461c14970449b893622d2268c4a91db50b7625f849d0d1e1342169c5f125f90b461688f7305a643e2168c2d105ba3d522aed1c10c01156625282568aaf11ec90042ab826e0d92146c5f1272501861a680610555006e00d828c8a97006c7ce44d18036) (ReplayFast.packedGroup 6 0x274a2afc007006e277407e8243102e11ac4f1864f0e5d135636f8900806f001c01b84bf0abe203c4f5875b09aa274a2afc03726620efc407822121b911ae19784dd09be1cec2f4846b0a85086e4118914806f001c19780fd0abe00dc10d82dd0d4a26344b8931f11ee24c4469897c8abf203c07e832f0d0208dc2af84e309be13849f689ef1e023b842a4865a84371334003832f01fa00dc35288f711a6237410d89eb13be25f44ed421b865e1fbc07e403785ba001c01b893513cd00de16e832f0d2a203c26f80370436228201bc32f263e17b44af40098df6120a003c0fd065e1a04004800708ce19aa004c0fd065e1a04236866a800f18a4197869701fa1a042af84dd09be19ac3508e7f1ea223dc432824b0492398c72c8e5d0c661524316865b0c3e39bc01b8e5509be39740048007040a56e46df814f0d7e075c1f183eb1ca24e0491546bf89be397436186bf10b2215c48d88370f8e22341f183eb059a4db47284037800e1afc1f48fe710b600da46cc7050a0518a6197869701fa1a0426e84e30cd61a8423388f71202219446e88b30492062446c88db120618a45518ac108ca4a7c309841b150e1eb4370490381fa0cbc340866b08ce1a5c35088f710ca09240c4846d1ea206fc48088b311ba23d447184e309be240cb4a87bd12f22a7454284652c1e131420d884f14ed25e607e832f0d02137427188490eb6184c5408a6f0f5a128cb2548db865e1a5c07e86810cd6203c19780fd0d02157c26f89ef1dc25c3478048d981fa0cbc340866b0abe137426f8e631cb25c1472e48798ef613e23f7c19510f118a6560875b14f1167e3f780fc865f157c1978aa7101e12fc07e8ac30d0a167c56384dd09c61d6c53d84d5132a065430a88db11c618a44bc8a8890d7184c0c487ad2c951d6e07e84e3100918a63e284e309be072c314461d891e074c34c8cc28c3713143e5880a8b3f157c2cf861b101e2a9c30e926906fa299a30ec55f11b227c430d87ff101e2a9c30e859f10d612bc3ad48d981fa157c30d880f154e123c30e84b1146e22b44328ac30d0a5824b878a7b01aa23624c3c6091e0d23662af838906fa0e3c5218a67241e2842435d38114cd1d6e07e855f1586282cac589948c37167c2af8807100611ec23984bf09922a9c533861b0fea19b43d587f30abe0dbc521876f0905186e2af8ac301fa167c40384bf154e49e454488030f5a59cc1738a7a8b3f157c3e88a890f9a03f426e84e115861a143ad87fb0ef6102430d8a7b0946536414e893914861fcc34784950eba2af4075859f11b221ac125461b81fa1a1424983990f6610840ce95090c351d6e07e855f15861a143e88a8914762a9c247861d095a261c337868f157a1b54b878ddf115a035452188652c12092453d818913320c7c3b4875a9333129c3e68409053a1dbc14b8e7c930f157c51d8aa70c3a2b0c3e88a890f9a261c20484ad01fa157c36a88ad10ca582453d83c10eda1dbc4cc4987895a157c07e86d5115a2194b048a7b0946261c3d687f90ed21d9c4ccca431bbe2af24c3c0fd0d0a137427196c3115926162c387692375186e07e84dd09c6067430d45fd8a3a16042f785d289fb1a442fe823b0b02028c27e8679025e04d4305802893071294081825892eb02aca38809f005125be14f826692d752ac13449618e4623c43a342f18b5e27220d9c4a905e237240d9825292ab079c4a2920a929708ec34985810cf2182c30484a90a3a149c29482a31b9225141299211035a1bfc3dd494581f2042c01449398ff606f2487c4090aea23c637c86f725a923462948642919b1a442c085ef014613f4a4380730052120c0648dc09193032411692ef008200a2450c5e5130d21e626e84e30cfa1852178c05128b6542c96a41b383664b5207ec2f101fa157c3498519065e2a9a43ac7d1114212e230ec55f0836109c219843f151229ec7778994865f157c1c48a4307260df430e896a81fb0bc407e867b0cfa146454e8875065d0c9625c84c50fa212a411d82f5073e213c20c83d30e5a0d5c8fb8325054521d61c9955712c520c61be8389106103f617886930a3221d417884e309c203f443c8a6f119a25544648985148a277411c869727da1a8423688f91cfe20a40908a512c3e4e0454087bd08421f7c3d98a9c919323344aa887914de13742f686a511ee237446448cd89ba138c27089a513ba08e434b93ed2aae27e2464c619153922862e5864890f312a4349823b134a477c4ee89850cd65ca42368a811ea21f4426282f5073e12e40df841908260d5c2238a5106f2280207ec87505e203f443c84650d2e22841c9893911920df44a548c99e060e244a248a188ca1a5c4d2837d0712273ca8a89ca90f3106c213843d087e21e44ba89810fa2131436793e7109e25c447896d690f355a417840fd90ea03f443c88a08eaf1a4c09c82690eae566c078829e9143119434b82f11142122c46483931272233494f84cf13aa587c47848cd8952137427188ad1162237445486a50bc6279c83c951f13d523264d282f0914326944e948798836109c21e8433087e29ac4fd897f0fa207a4ab1837d121d21d607e82f110ea2a8c34989a513da1a5c43c84650cfa2b0243cc433087e29e48ef899290eb0bc4422c6930a31210eb318966903b178c55a421b84364cc2367c4cb0fa24f82335c4e309c2))) (q (ReplayFast.packedGroup 6 0x5d9a4f4c10129d20f724f3c28b23e20d043f48f0e8d7b3754065802f890e1af4a5292d50d9600ba4f2cab306d5278e407836a93bf53bc1b549dd856a0c3a4edc019001a06e24eac01f02fe51ca4e9c73b12ad2746a03952092af1ecc3f1451f8a3e5c7249ac2bf14bd0dae49a803706d6272c4ab49cf803214aa4e5c4a71069270e33f84ef0d3e2afc2cd49c1a52a36c20f0c39f08923a9cac681e109864fa453249b5821200a21b5c36b136a00da4b3c67d0cfe36c21b5c037072600dc2f6893506d6314c34089671a5a037cac3958110d2199434b88d7195257bc6d287630b39259e1b58c530d0200dc2f6893512ce3c0c3c38ec9195258e408e86971b1a59b4351436b86d60e4c01b4935926a00da1b5c9a519521a5c254823b006e24d44b38957063611946d28de911ea472c1b584b52cbe36321b5c4c9090e098c08e93810f0e10141b549bd832e08424dbc7b3032e390a4dac3931b5926c6264831b04765974253940914aa49c4762876f03e2577a4d6cdeb13571dbc3b4824e93531eb417392f10fbd26865d2903c81fb043407e4995894e264e223839f1c324afc3dc87b705f5264606a80fc931b08f4223828b073e0bd40809411288e0c740d4802893031ecc0cb967092ff3b04af2833292fb12d4131497988ae25c640880c292af0e2c4ab496787260e44675496387321084b28495f87220e2c66445838636160a3d3d209080b10143d395e28aab131c470855492af0e4c696493586fe0e4c6ae49318926092a48ad21725e51c56a7b91cb11ea1a5c38a4903893248123d4c6790f52183a476c4cb05b62386252968291b71a448ff81a51143160444bd381111b54c433c45838f0e160c7bb485b904220c2424c73d086e1f8a421d28910de561a416c697105a53da25ec4bd05b606ac0849738906f0e246854025902a21da003c0070049206e003881a8d8b001c3624199800e0662005c007001520960038824902b001c40a4831800e23b2410c007104120660038818904712c42578c92903b1cec3f0416782ce4fba40bd0b50fdf1abc854413d827a57b23cace7729523b323c6c58929751d6e93891e503fd1cbe2128eb48d87255c0a8815f2d5d1afe1588e9b023a4392335d4f70bda29a22d0c4cb047a127451d880f1be20d649ac8a828b3f49b416d455f8e7a09f421b88968aab5d9413581d90279032634694b704aa012426185a101924742194d55309ea482a0c3d49d23be54dc0d6866d01ee0c04135847b030e0ca22a4c4a70129138ea5c927681fb1a3c8fb85810ee219e43d092c9123a1c1492980110c1d00de07e8b0f09c62d941c4803689c703f458784bd29a22de44078a3b05ba2dcc2f1934e89c310fc0fc4037966a3c0c01b44df90ca553207ec0fd16f2137c2a484e1101e2d942718b4508ca2dcc33f85e32b8d03f62a484df04e603f45b244e38a921a4c28c84e28a9315245b284e1101a2de4b6e837d168a155408e957a8aab3b2426f4549a9de137a2a3c29707b1138e1be8b6489c3138c26f837d29da2d9226fc4df09c1138e9168b4489bf211426f84e196ca0e2459a44df95f22cd41398b790d2e0cbc16e8b7289bb2044916446b939a54e2232c31b1d190cbe5548de881fb129441a803786fa2d12003c03701fa001c1c9883112bd001e01b855f000e57bc8fb837d0712286207ec32f006e001c07e87952cc6258a197c46b006e157c19780fd0eb621242cf846509ba1e542f186a5120222cc36a84df0cd61afc4c044df9086001a26ec007131a291455c4465800e08f434795ef0b0247dc33c84df09ba4cbc31d84651d3913768fb80072bde13742fe8a2f06de295a26fca6106de28f226ec68f000e08f42c086790c12120c3b696ff0fe225fc53887fb03c6193c32340378abe001c11e8037065e137434a8aa308d62a3c28e8a9d0eb629bc25184df152e1a3c2c085ef0bfa03bc33c971d0ef61db4304824e89bf001c01b832f01fa178c35288f711a625f44d044dd81fa0cbc340823709c613849f686c301fa0cbc34084e309c208dc9f686a111ea238c01b84df08d62a3c26e89ef1e02152477044dd806e11ac54784dd09be151c7658ea50ac2156c7678ec70faa1e3476e87fb1da9151e01b846b151e13742aa8ead0a8e4d1c7728ef50f1a1f5477c87fb1dfd155601b832f09ba138c26f85490aaa3ac43ea96951d7a18cc55146c38abe00dc26e84df1df63b6475c854908d62a3a2afc7ad01fa0cbc34084e309ba157c35088f711ba184c36187ad01fa0cbc34084e309ba157c35088f711ba184c01b8a9c8abf1eb401b80fd065e1a0426e84e30d2a157c551846b151e2a743ad861314de237417388f70bfa1a942f18a968d87001cb3189908abf157c19786950e5e1b0c560472f81fa123c3d68007065e1a0494f8427095a22bc458970f105222a406a87df0d4a1ef454187eb0fd21774197891d10391b0e54286bfab22001a2afc0fd065e1eb434084dd09c61d6c2cf861311c2237445988f70daa1afc2af897f13020b9c25c46bf865e1a54003866b2cc626e44b3466b948a001a314c48f2761157e01b832f01fa33bc5608aa30b3e264a232c5d104d1001e00384650abe27b2232c0fd000e00dc4ee848f065e1a0411b84e309be138434a8cef27da119447a890108da106c47188b30c4a5a540df87bd07d22754262884f2c1e) (q (ReplayFast.packedGroup 6 0x53e30f851d212614b481e80670a2a232c41d88c3243a40347ed87a30ff618bc95985d90b0e15a42b3814f08123cec273802b05321e423d1c61f0a3a424c296903d00ce1454465883b094e403432495750cda1824988877b0f02093c4d5855b0ad2159c3fc90911e76139c383803d0f234c0404947358f22028c39a47918c6e32e474e878d8b9217b484a47358c3e14b428e90930c6e000c38d851311864874318892b1fb64c340a790ef068f4f142ea414f9ca614b42ad856921223cec678814f213e3eec3f58347022506ae34d845b0c1a196c84b417d9bfa2bdc56f819316a1043e583810986fa2c0207bc17d021e1f6c0f487d10d36482c34991c101ee1e340d585290c8e193c30081088abb0c6cbb043a996aa2d24582823189625c6a0d5c4a5005226d40d5410f82fa043c327851d075206b48e087352a76191c33686090f9a286c050823108aa27244d5857526ca4b52004c51d290e4d0c00485768753043c28e817d0c9e2914252823b0d361cd4a9d86470cda182cb3c83a90bde272454389392416102407b88f113e106ae0d58258875354ec304851d0c8e4efc2c288010906121c95a8790821f05f434d8735021e470430083a90f921f343498a911356286c1e0852923710ea634d817d148a470430081ad27021a4c548825314361e8c2949394821f1a6c2ae8a0d0e6a05f452284a5021e5b8c5b481090d26272454389392416102407b88f1153e18cc2ec811d075201ac46643a9acea26d2087c10f1d2d04269c08a0d02fa2914b718b690d262724543920b01ee04241d4878d005214a4324867326225c7408e8e3f00d623c4466c6e316111e3611d860b034a573432495490b964a3239aca6502f915667a884b1096e2cf20bec69b02fa129490585590cb64c8434995530e6a1f443e487cd0c5e24e44d5898525aa0f04527860d15291cd634986490ce618243058a11136a2a44ab2880b290e01d423e85672de226ac77e83c08ab305f42528aa72a7627b4336860914221f3449c89ab28920f0227ad69715b10b4621f969284ab116c306909682fb0b4431886370d364c8432d825502fa47bc349920b06522a444da85d91016261403c856708f61cd414e83c1147226aa168caa70a3a14b412a817d141a13d43e887c90f9a18f4168923921ba01cc4ed87fb292a261454442d1864e132c781878d20a606c4021804f00a2116c306911121f244ec8a18f7305a227da27acaa70a3a09540be869b260a4d7c3368609119a28442ac8a9109ea4aca553c69b23822a663008a9884ab1a4c12a4aa38c022da48d24a9996d2431212ac4a504a923fe34b88fe94f34c44324410f8d22043c2c0893293db19144f68a10941b29e454c8a87241603dc8e089c914ca283454f86450c8e182c29489b4953f47045328693094a1a6c3e487cd127210244d588f113e214743008b6925d127c62c286430c02182c4f84a0d94f2482c08480f714ca1a4c11d8a9f154614a4a3285cb0052202c0d28a0c954729e4532869b241603dc0848a9f07524e048e0864f16d218044e486490ce6182c98885d32e3a26d424189ab00d601d447892d50dc60ddc383830e875318243248529005206941d49548953f470453c864f16d21a9447d884d0d36180454c8a87241603544e48a450d2612943e487cd1272102431989ab11e2176496a811d0e0e058c040833f0dc60c6c930830f06ed29960f381dd14c92a7635288f5239628ccb59869729ee098c25896b4953355a453c4a978c1a116c84a4a798d2608ec34d8a79150e554c8f78a1102fa19e443a860d08b6425c54ad3210c921f243e68409135623c484d879321312a1e3b4946d25a929e62f68a910d36554c0d4920b136a14a406a86a511f6213453c90b7218a1764865865b023a01d429681632d92420a53cc3930d4a23d48e58a91097226941e491c12d5229e435288f910c22a4425c95530352482c4da852903121a4c5438a8f037e08445cd976717c12a4634984a505ce1e0496a89ab1272261a547d5750bb61f243e68587151326ac1e04a878d36470430083c92aa606a490589b501ee566c349823b023a170c002807500d6172433c8a87101627b425585671cfe3b34b594a878c121f3431789ab2afa425a1e4d5530352566c905823b063613248f183c925aa1dbc542ca8b13c11e363c682e294e749e4539860d8c1a299a540c297238529ae6a684211a8518363068a6a94f707dc0f7802894f329e4a7b8b9b085a327253ccbcd085a353253bc0030c6e4142539d2792c2d29c686e8a6f93f64342535c43f08662f5a534c92d14b9299e3068be1087235ba532c9b524152986b1a82108847108c56b49ed8c8e550c29289ed0ab1286e25281ad2836286a52ec39f0831295e13a857494a3294401446e39f263a54826915a81a707cc14f89cd01a50d7e371835e94a327349d94a4b8a6635c2524d35f0aea58ca521c04304a528f64d592d4947318243d54a35a8a21922517c609260928b6245963c94532404459971a93f3079c4fc4a1b84b226d607b89b494334c843244a13874a5972508c4a50cda182c2ac8255021206e22a9c0710aa5283623d9548941319f433f8cb0940f193c9674a01885653824fdc64f0c0127e60ee802893df193c4f749f189b215d24f7c02909b2557a4f6c0f707a11e3615781f3053e27343c649eb87d2) (ReplayFast.packedGroup 6 0x53e34b86a32ece23d49f98b54821b18244d5400f801e241c08680f7003e003c2c0858b002a053c32783270ee247dc347958f28da512c8eb83ab22ca5b6c0dd80d501f617744fc80290a52058431787fb081219e4a4887071c96395c4cf8075103e15420b0c6a511f62134294864f2702192430487bb0e0e05841158081013e01bc0b196b3082a0ddc94b81210b6a29ac2138cce82c308a40b081d783ae0bb4298979a85db42ec29f8f3e83af429485585391e79058647a91cb0726355ca7b8ca2821b003c033c10d0b02129c3b891f70d1e48449c38501068a1eec2429282803f291400a400f802a053c32780f7064e187c34d8b690c02291453884a7003e42dc0078505214e0584821806700721f343fd87c92372176486589ab08124b4438b90c902ce1b9c28d8753118624243b24039a08642dc253800327021924b9b866d0ce6182498888c32e3a26acabf921d21921fe47df8039289642fa0b0c64f03d2088410f909514963d02007ce5f0022003cb0f93812cf2157200fc015029e1a6c3278b6901ee291453886011cbe317c31a862d0c66410c0019381001e14140fb801f023a1744abf8a350972202c7df87ed0956058447f8c9e803f193c28290a70c66000c31a90431cbe081430f8fdf24fa017c089801f018a16240dd946520261fac0bd803d219a1e740eb41f787c60fac915908283af075c42a88591032246c36087c6801f2cfc93e800f2c4a5b1a0a7c14f03ee241a13ac1511fd507de0a78581002a03dc0fb877123ee1a3cac7946d075606ac176864703761fec13a9491119245920d5c5810a3a14a418291d70356171c2db43ab847e5732182c10d0b7a0bde0238051045907de0a78581002a07740f384a70ee21a3c0fb82ed13f2273407d963085db47dca36958f0ee20434908850104ea1eec3d0864083ef160431d863f0cf2090423f89f9101604342e2891c836b16042e98dc10905053e86e80930a3a00540a7818383d21cca0a7c5ed0126147400a869b094e0344a9d86470cda19cc33a86090c161f343fe96790ff6176c95f89ab2cba10243fc80cf0df209d44f840d1894e147400a81dd01a213249c087870f9a1f240c181d513560904338877f09b227e43fc840909fe06d2068c01503c6079c28e814f0ffa060c3fd80d103aa19dc6e241d58f921f344d581e303ce0774253851d2cba4afc93f831d139a1024a4a84d909fe1fe40dac6f90ae9053e34d80f7002a078c0f381dd037e147462f93050cda19d430483ab029e06d4405925108fa047459f957f2d8a06ecb5984a70d4e522c19e89ab060a0bdcb7841b5a60a182433a866d094e17243c087ff090626acb2e87f9139a1be4273414f8cea4c4406894330ffe5972049c69b153101f630f85130a2a1c6c0338a76802b03dc0db861f029e0f8cb0f84b92b221f4400181d50a5a1474253807d02fa005405185ef0b021dc48fb868f1d1e1d2cb6d81f707961e84324407d864e404438d85131186231c92588ef0f8e1e6c3ce848320361be43838705202e4024807873d07a9005607b8c5f0ef2053c0ea84a70a3a14b43e8800309721e04ac8961f07c606dc19380150c92180c3368609090626ac37387f90f5a1be43838705068255fc98885dd0ad21a9447b88dd01260bb40da803b00f90bb630b90091c22403a03ec51d0c924c442b4800300fa06d2049c2cd08be4c0203ec51d0c924c442b485dd0cda129c3fc87ad0a5a000c193861f2522492c04987a30fb23d147f1805700f9024e35288f91052106c04941b5a0e240e483790771d0a3cda049c8c30fc61c442898793217901f641988c3012614541039040802b317c25384b90f021314ac8961f03ee0054a198b3f04f6090492e89ab2915005600a85670ada5b1a00ac1ef03ee06fc34d9279094e147425c8781098a5644b0f82ed139a00a412085892a724974b2e807d0baa4ca49ff848313560e5c1fb85dd0ad21fac1e1870b051e00540da8f7485db18c493c851d0a5a1f4400184b9064e1e441d387ab0fd21fac40082ed008a1e32176c02b285a17049948dbd1cae3994aec86e900960bb2400c04d0ac6156c7ab4791805614742968781064e120c4d586e709fe0a6438587eb05da1e36020834085db187ca1685c12652396c6de8e651c961c6cae782ed12e51de634d814f01ee075425384b90f021f44982866d0c12120c4d587f90df21c1c382967b01464b4c273c51d001e13fc14c8a492c4a0d020eac14f0fa203dc34d84b90cb65d7c39a87710d1e139c0ea956b0c8a14a42e285d10c165b6c2dd804d0355075634787712b2212e4b0f81f70e960752273c1b709cd1d2e972965a83ab07bc0fb87710fa212e4baf81ab03aa04342e292110c8214043a547358d36196c54c44e782fa40520eac1ab021a49f20d5ca5101f600a20a7c61f035614b428e845b0c1a424c0a7834927021e1c3e687c9213a26ac38b909b0a261d4c3bc88c4829f095407b81b708b61834806817d035629cc39a814f0bfa1e34051414f8c3e1474849852d207a019c28a88c3121240340bd9331094e394c193869b18be053cabf967d1f7600d40ea87fb0f9a1f243fe893f2cf242744d592bf20fe426c20482710ea61b9c40c80d70ec9075608e861f0a3a424c296903d00ce14544638857201a05ec32486730f1a202ca4384ab0bba15a447f84e703a9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18e16b800900722b6459e80f72dba1a6c0078b610bc61a941bb81e711ea2c1c8e586970ab212dc93b8263037e14745aa811d0fa210ea01cc1d5001e00e48fb87b90ada17b4522800f23ee1ee43b887db05ce1dac405858508fa149c17694912be20474972806b00ea2a7201cc00f03aa1f6c30f85ed007214b432790c50a3a42e403185c921ae1c5c28988c324960a04aa0908507224fea031c52d0c3e3f8403185151186232c925888b05024ed450290851c0615ac86940398d36075400480f718be17b400787db0c02140c04990a709ce1a6c300800f0ac2047401c87fb0f9218c201cc69b0c02291400480f7000607dc85b8039037e087cb628f410a66328a2b0c5610ff6250a2b0c003059e07de31a81f72085139e6c58d8909de361a0eac69b001e0754004869b001e03dc2f686a511ea23dc8e5886503ce11fca7b8d5b186a35648588bcc88ff329c6028b9b21623292211c78105ce261c24189ab2d550b3e2ec935324c61e0417383c1130e26aa0f3c3770a5a24ac0f3933103da564482990c5210a171c2e4813f055e3a7401582950b960b3c83a43778c0216d217cc56f008e15da176c49f23cd0a7e3b4876f1516102493440098012053e320800e81a3034454140098012241c14f4009853e003c8fb87b90ada1edc3b8868f001203dc1c996dd0b020b9c36082f90ed6202c0a7829d08fe149c9948a8f023a2cfcabd95f115ca2c1406a84e6853f002407b83932dba003c34d829f0c9e00543008b690a061a9485387db11ee24040a7886511660bb4211848f230e133c06a841b13ce1d341bb873b218d108e57a84ef15e50a7e007839300121a6c14f80150a5a4c84861807d1186492c2b09279084515861d68327059a0a2c83e828307aa1bac85a856121c10a7e34d80090726003c07b932103ce0a7c25884af16010a7eb6e829f2af63d4408e81bf08761feca4a8a8e88771924aba866d0c120b9c3c089ab2dfd0a7e5868acd26d62b920f3c65b2b2224ac998813f0c6e0a7c0018e9d052a0b9c3c0877b130e26ac12787910e865a744c440098876002400790dd148a47dc3dc856d23ee1ee43b8858105ce1dac2c285270c8e176c0f38b3f25ca57c221dd0dd00120b5e007869b03ab47dc3dc856d0f6e1dc4360858105ce0be43b585fd0b0a149cab58cb90bb5053e25684af16750426986927a8013437416b800f148a024c00487fd0ff61f243e689ab093e14740848efd078210243369495052e54ec03992e50689042628e87c90f9a26ac2408485063e07543d283c080130b5c1c9800f01264b3c3ed8a4501ee5b7428e93050c8e4d7c30481bf0e2200249da843b0ede26ac241971d0bba053c58090fb229d002652296dd016e00242ee814f02111c460df87db148a115410e80090bba053cb59450b863e093a21dc49f1576522c9699691052e120a211c45d214610ec2118ace85af0e4c86e800f0c3e024c296851d0a1642e43e887fb21ae1c5c28988c324960a0416b450b80060e4c049852d01ee5b74007861f0a3a191c85c81bf0e36144c2ac88c324960a04b59959105af4ed422e9085212e0b5c5674281875a0c9c166828b20ea3834141828121521b9c015850a8a07140c3828aa48dd31dbcb7f456d8ff615b2361c66325291b069988581047a1a3c8fb867905ce56ca353c7250c8d190618d93810f9a1f244d5877f15021022318c7cd0c6626ac8dc92d70781172e1d68327266218dc14f90b9052a4e1483a8877050116d632d90c48b0b1a3c1e0456d8ed610222a8d611162d14060f884f689cf109cb8743f78fa210521d4c81510790c1634086c283c7329c64b96091809075e340867d18a106ee29890c2835710843ef41619b3a3134b048d76821f1bf43a240d18c6e4cc2033d59108b61834851401f8bca20b200ac69b02c1003e00a801f0c9e437400a801f0c9e019c00785fd01461dc434787fb0f0e4b3c3a5400f81ee005400f80670c9e147400780d10bba06ac08786470ff61612087d6dd0d4206fc0f483050f7a4e042ac810e8357198c34b8ae51606201458640d181ee003c00a801f0c9e147435280d107ee191a068c015003e193c0f480d080cf129c327851d047a078c265969f125625ac33686090c1604fc3e687d12cf226ac26c92bf0ff2102437c8a56803f007c4838015003e019c34d8b6914dd019e483869b1545007e00780f72dba00540d5801f09ce14042c0877123ee1a3c03383ab2b1e512c8eb91652db603ec2ee80290d4a14a447b890110ca22cc0dd899f03ae19e4114809f00de18bc2da841500060ea44f590fa8a03003c07b8b690d4a0fdc007801f16d21a9448088b30aa223dc46e88650d3603dc3008e5f002a06ac27396dd00064e0428084b90ada43343f585b70c9200e430186128b6f172ca32456d8ada58245a58b030fae24822b6c7b315d915465b18b5104622c32280c00320860ea41f581f72106192433993a72621139eb6e81bf0c6e07a49c0855915ca2c0c586896316090fde3de87d1060906ee5798b6b2c122d320d5c4a7002a03dc73080930b021dc48fb868f00ce4a0c3dd87070e0a0fdc1d581bb0356459432388c90ff6176a1fbc1dd03ce27e44e6964e860b23dc47c890110ca20a445982ed060a0f2e578960916950c1618296090daa2d22182d55d15d90bb65b18af70daa2d6a0b0cb692b55) (q (ReplayFast.packedGroup 6 0x29f46c4402187fa12dc34b86a311ea472c13081bf11ee219447f811d094e1a6c010846b24ee10ec11d8693152224e4306845b103e452c2b685b7228910ee3bd8c471c4a35bc425881f08764c84862446b823a2f843bd846b0ff6212c539446b8eea06fc001881f07d61f62010c3fd096e1a5c35188f5239609840df88f9105223dc43288ff023a1a6c23592770042040c1ca860d08b620ec27595750a3a361c3cd873b26424532010cc471c4a35bc40a87cd0f9226ac6c5893701aa4e7c0dd802088d706fc34d8be10ac2040c1ca860d08b620ec41e9574872b094c3498a8f036206a4294846b072915865f08b8710aa15845ec960917d921560df8815aaea48ac01045618f7a1f343e489ab0ac21f843ee841b08561eb4bc28bae8ac31cdc39d8f110f122fa42fb856087fb1a6c5cd8c9d085a1a9447b88f910ca2184414881507fa116c40081031076094c0c48211042a06fc040881f02e24524a5183eb221d207e2fb85c52ad50ff63c0877b17360b9c5488c05103e212c4c389ab273e0ff4653484b8ff65364204481591ee21945cd881529ca200241ed22b2642454241dc7bd0f9a1f243ef89ab1095205647c882910c22e6c64e842d10762054081880b04a611f40c481b10352543c1088029037e04d4294843a907723e441488f710ca301464e8b9b094e10b440a8803101611ec23e881f051647c48e180d50fd2509c123481f9736327421681bb08ba489c63848158f7a1f343e487e10fbe26ac39d87ad19465bfc2fb96ba900330147128c968ffb0de463847d982ea432c9fa90828faf03ac596470b8e16598c033c0672b22005a3cecde11c4a3442385c70b0946598c3ce95d5002e12e466283591d111e76ac8892b0f3a005ca6d47abae22311a385c4cb16460022321c43f2e411906a8d8e251a8d173e1c48c1e8a8b1b54a8d8d508a2b128c3dc87f285270a4c1ef43fd81aa24da1c1c211041e106c216860d08820204a868ce085f31cec2778544854b0a743f9429b8a3a17dc28a415f9432191207bc5f7290d02e64e48572815f0e4c1bf80938716340a03ac38b1a51005e0578017023a0b5c2688c5f00ea1774b4688ff2d5e5ada03ac01705ae13443ce85ed1b75005e05783fd0a3a14b416b8017022e01d40af8569012602e4a4782cd0c16190c07b415f85ae3c4c6dd407585ae005c08b927d1b75005e03a869b094602bc1fe851d05ae08ec34987ab1baa482c73c80930ada005c2c480cb0ad2159c32092b30ffe0f34189838282b30ce412940af925608f403a83fd0a3a14b416b84cb20a6128c0ac811726620ddc0ad80af0b92170c74e87cd0c7a18dc33c87ed0fd657d478d829b07ba010ca29872c815f0ddc998815f291a0a940578043055f57ac3a342a5ad7e36ea0afc4a3047a147417c86371d3a0d642e782e71d8a4ca424187ed053613fc385415b8a3a14b416b845d059a02bc148830f1b765afc2e485670e59056616b84d080eb0ff416b869b0c1a116c0ad968d00ea0474910967d1f761a5c16b8dbb23de057cb728c5f2d5e56044168d0280eb0e0c166845b0a3a1834849852d00ea4e8c83f83831b7605540a881591e763eec84a80af27ea169c95942578d2612a411e87d7262e0abc12983ab0b0e27520adc92b08b618341fe82d70996134408b8fbb06ee36ec1c180af02b63cea027c23d0a3a15cc2ba85c90b8655b474e404b854a013c0258252817f02fc12b47d78082290a318c4a91ba90ff616b869b0c022da41fe879d1b761344acd87ab0c625b1a1fec4cb04d62da434d860105ae24ac09f83fd0f391f1ea46879a8f57482caa995f324711e7608b8fbf1b765b9406f80e1072634a203ec07d0cf11cce00087332e2d160e22885828c8748ac3ce86428f4b1cf43ee47a380b2081c723479da4565b6238bd63b27421c5a3cdc8f10e891bd638e86f48f231c9c4d5478d9f364194103902e8e1f574c387834f246d1dfe29187468ef31c7c28d44f9897e13e23b5c31f20a91d2e25f887885af0b5ca768008812f000404b87338eba387a396d08521724fec86b471793560d0a069c26703da25bc2c480d28a47148c39186468e230e8c4d546eb8aee15c437d92a08d8314742b646758fb2000a320d2dd247a1cb4aba4635a5ce554a318c0bb00e215b4ab586010ff652422e5c10123e1024e28e8647012654ea2b7c28b13d101fe292807e8adb1764988851283df14749a9408f83de023a285c28f0a1514562ec85d50ff64d7a087c313021e0c2a289c7fb0c910dde13581ed055d0b5e4078008858719d403e40458636541405e8045286d0a0611f924483ef0a2c78791f083ab5954a3a41bba4565504a7c82c32a964f320a7d50b250903de84290b927463f8203ed63f090d01d6306845b1fb500e63c096ac802b30d4a7b8c04801f06ec870400980720054483800901ee5b7401c800f0d362d842f1927929b22d540318b0714e25ca456c406382362a0c3e48482802b00e44838039001e0eb407b83270bda0054868852d0a3a430c86e85690ab601f47a690b51186492c706907d052a056c0aa8fc925a23faa01cc14f001200e459e8063148a2c1c25b8697001e1f6c5aa80f72dba2d8c94a85591cfe23e40df811d105207545af85e90e7601d48fb87ad03cf1f741f487e283ab193c28e953b0876024e3fd969080eb1a6c30085610125) (ReplayFast.packedGroup 6 0x25ac4ed8009027654549c087bd13be0da42129607054e118cb5349df871231ea088c31b022118e6a8f8252838325ac55989db038200244c5823b0cfe23dc46985e30d26482ca7280d518fa1d8c2ce857b027618e2096c12d026600a24edc67f0d2e1a840e0896b0d2e23d48e592770bc62404459867f0012276c25883892d5e25b408e895b1a1e0e3c25489e9197d1b963ae87930dca4b524edc1c112d61a5c47a91cb24ee23e44148ab30012276c68e84a9070a338409d89df13d313249c0878705270d9cacb87c90f9a04a4240832314560ce414e829293bf1a5c8e592770c1a4e043c387bd08761f8439d8d8693b753940e040e981d2001a278c6932a461b4427849b78712308a0e0cab312b625ac0e089b7131527561c48bfc936f23dc480886511665b341c48bfd0daa31ea0e0c67f0d2e07046f1499f8f0e10ea0e0c6970cfe23d447b89012396219445992770f5623541c481c1184526766f0898d871e31a24c5c5e30d4926261c48c20930b240445988f710ca23d48e5867f0f3a07048de4981984a25ee1c28c16853f129c264831b24e20a7c33880012e2e1d7407f91c30ff2278414b87b703e10a7e264831b053e50848e180ff052e2a124b9cc47127635ba4b7c4c1063612e43c184a7003604cc2a5855d24ba0e9443c4435886a4bfa4b5d61f001110ee09d843a92b7545400449558276006a4a1c4452389246e33e8d369213389468a48ef9a8a389461b48c991923f22466d2e72445232607196ce918f17dc9df485788a2296a1a7c85706a20d3c7f948c58f02484a445cbff1276322243cc28913560d0c1a0831f139a0a6412748758e760d443cc4859abae4aca42bd131069a4002004cab30011215640789ab077e4164b9548538bd232b2425c209131520f624f898c8c3b12d430e43358d2a0cd23a5c74b24e520ee3398874905b127ca8c41dd83ba255240fc6f71221100e201923a82af1a340ab481585ae277a3ecc54d27791bc62a6885289d70c6c55543fb89824f9a1bbc6f107f5025e0a68096866b19f4a73429b8962330a0d0c42d2c9100ee01d81a084af256c74e41ef8d021a7a027c4a90669005e08182528013002414d84eb002e17a41be8d60802f13ac14d801705ae013a00bc0170fb213ac14d800900ce17740f7837d191d07be21f81ef02b70df46b24067895e12c4647404f87265a6200bd663002e1f6414d843f00cd005e26582d70a3a1a4caea89c9002e07d466287d10972095c02786490ef623c430482fa80cf132cb3182d700ce24ac08b959106ee005c829815b21451f66275829b0eaf0df45e744eb8bc60022167c6d516f507be34b82cf03f239fc244811d03de13aa385c48d09c11b06340848f03f113ae73f8f51023a06fc2754561904a232a278c4a3053a1fd214dc0090536178c6ac429b853600242b0927909e2178c65285b59b125aa4b9445618bba17a42f18ca51b3612dcb5482cf9ea239fc0df811d0d810a6e00484f1053649e408d8a830bda13c426585dd0bd2178c6cd8b611b1204e4133877b085a07bc31b91532eaa267214dc5ed099617742f485e31b362d8409c8757053614741338cc5189e06fc31b8d891b4610b44b194231af212541678d2889e3178c5f544eb8a3a10ec98881bd0c910e56340867f186d096627786188383123c8df8209146d008627984f110b500262758259179e00840e084b10d2e190c352848d0916123c47a8d071a8a30dc8e5800904c2098c0df811d072913ae12c81c10d2e19fc35188f5239600842758d05096209840df8901116615842b687d1098a12c44b6838919fe213c1c78447197515b61c48d008ac3096401081c109621a5c33f86a3120222cc275896d11ea472c6828261037e5abc08e869b001215846a08643091e0e546194561a4f212e43e8856c89d7096401081c109621a5c33f86a311ea472c13096af07122ee4004814d12f606fc33f86a3120222cc47b8865023a5c6c5e48395170246fc8c380e702f6001a1cac10315220e520e0c0210e1609645ca843f0d4a0e2447b8c7710ca22440e08469095a322c25c8c912a3626045ff8a91191107061c48c770d4a240445988f910520e3c6358393160210fc321896d091e32240e08bfe84b30df401041c185162a4441d9375022102e65f592771b110086385802105ae02e46ac8bcd191a2cf4681867f0d2e56043518c3511ea08ec34984a92416472c6ea96fb24ee032c6a682f523dd02e6385802105ae5a3405c8d2906e22d8205cc67f105a37ea010c70b004235645e68c8d0cfe1a5c35188f511f6472c41592771a9a12e43ba81c11a061d8c1978799186a0e1439b873b19a2355c28e85f7016a02e20e0c6970cfe1a8c47a91cb24ee353425c88f910c223dc46e8a4d029a129c6ad81c1186a08ec3498103152209642b08d4283831a5c33f86a311ee219447a91cb126e545c073846111fe09840e0800680431c2c01084eb096e12e43e892790d365aa447f8f51023a06fc2b6c81f0d8216d2275c4b924f22e6c652867f0d4a23dc47c886511ba21843fe837318fa329c275823b0d26040c5488253192e15860c48439136e084430181bf10ea19e2275cc05100224dc22380d513cd0086385802107fa11ac34b86a511ea472c93b83731a3911ae1b98bbe887717dc96f43fd86e631f2010c70b0042197433f8beb194a))) (q (ReplayFast.packedGroup 6 0xf7433f800907f21b9434a86a111ee2194521867f0d2a1a8447b886511ea472c00d811d026e38ac40043f987ba1264a8a87330aba4e941fc93808dcb545401b43dd8cfe002437283dd143221544d289ff887228d242ac4c5083629621eec6e510aa27fc33f86950d4223dc432843911ea23741ee4a2b8d2a1a8447b8865100228d405c937d186927fe20d84c5240d215600489fe8dcb19fc004885529de1b9434a86a111ee23745158b4b0cfe292650d8b62946b325c05c8d429457040c4d2867f0d2a1a8447c886111ee237412981892c3a325c50d8ca68dcb00dc6ae86e52cc632a2372c1030cfe1a5cb5186a1023a23ec47c882b10c220a412981890bc6085404081710bee367c37288749433539401b48558cfe002442a8a190d2a1a8447b8865145628d4521caf11c4a2d2a51ac69b101e06dc0be8655206128ae42a867f0d2a1a8447a88f7263e23744328a2b07bb30fc6bd8237846e1814a8b8937032a0f72515c67f0d2a1a8447b88dd10ca4df46288a1b8f66599250cc037263e28466298d7d0bc624ea42ac67f13fe215434a86a111f2218447b8865100202e4b0e8d43032630d242ac67f0d2a1a8447c882910a927fe4c5867f11ee23e4432882913fe2156262880f0592201c36586c70f7a21524ffcc531c4a35f24b7c32113b525ae44c8a4082630e7c223828b07ae570470c410182061294a4e9223026206a44e68e888137040c223828b23e2040418e833901360adca864969895e138231ccd530c5230ea2c7c0d50b1e18e24aecb2d1bc22bc24add2e72c4606e248dc69b143d232621c8853ab5a58723c2c1cb14211cbe1f88a412de618ac259895c87bb185423380a883ef0a2c0fb932307b918d6aed875a89f304dc3c295ca879b566c31a409d826a02740b841c1826a232205cc4b72bfd00260e084f900122fac05c82d717820e1c56e40b98012070427c8beb12b601f61c48bc080eb19f40fc40098e5e0b5c03a80b904760024429843f0d2612a4aa9920b1baa0c8406684c900fa19e41e690970c5e4e02429c72f05ae02e411d80090d2612a49058dd52df60c844b4484b891a122c68a472f8012531403a80b9038200244b5843f29ca1cbc2468d1f1902246cb94472f8cf6133c32188ab1162472c45488530d2e49dc94a8d928cf712b42588c9e8b6b12c439740758cf616d40e084f900ea2d822dac009298a13e40e08ca512d616d233dc4f90382002430f88150cf65314652467b8172187c40a8103094a13e40e08697109636240e284b52e5210b433d95e7279d212e30f881512de002205cc84b017207044ff8af505ae0e1c61449ff838202e4425800904ce09b416b8b0b070e3202425c4f901720b5c0e0800916c234a4627868122fe219447b826d14323292133c48f0d021a5c25886a103f2212c7a842579c4a35e2069c5e91b3502e600481c109f202e409b8cc501a6099c21f8a1b13fe22c445481370f0e095c2ee86a4943712342478c2893ff581c1c48d1e84cf131c13381bf198a34a46278d89092a10b4a118da281a7002406980b98012070427c961f12b602e46528c09193e123c256864310a7267c42940b989f2070434b80b914321a046278c49185212c4246872e817323d48e580b9071227fa50cc6970d4128460438429042527fe64092771a3d24266048e25193107ce55b86a483db242461440d3898e04dc13381f303da331418d828901a6129c91a89fe937b107c4de4a0d883e08420e0c00904da07024fbcae91c4a2ca2228c4ad084a3a4a0e0c1c108a213e45cd89f705ae2b341c38b9293ef070422884f917360024a8a8b93091a587c9c0878708762e643de8b9d095a109cbac48c9813a05d2228c1c108a2178c16b80090d2e19fc34d86a309f22324acd920b09a2045406689eb8f0e4aca27cd601001111460e084510bc600244ad89eb2c3e13e433f89f72d5e04743c382938d261324934836705261f34240832308ba281614e8f0493ef13e433f8be1177e12d41c288ff175e04743c3829389521324149926893d700242f184510cfe1a5c3518901116623d444c89eb17b225ac5f0839914ce12d447f811d13e31e1c4f6d26929fa0d924f5c4b107125c6c5dd44f98cfe1a5c3518901116623d48e584f9065e2efc8de838f12422e9c36a96af037e106c5de811d2c2113e65bf8389170d114600485e309921a5c33f895b0d4623ec47c880f2e3228ec42283bf105620a440387750efa106c3de84f913d6114428a875d0f321cf45be832f174d27ae4f5832f171a538c5c149eb96fe2ef45dd8963178525a64ed91ee919323dc43288c91bc22b2c1c38b8691932b445bf8305177d07060e0896913d6232416b838b072631f2464c1c105ae25a44f58845101e045c46449eb92d2070416b8aff13d60e2458349eb85ae178c35288f710ca2114b68496983820b5c33f80090d2e27ac2f286a311ea472c93b89690716587c1c98d1c92d327ac1c5800903820b5c4f586970cfe179435188f5239649dcb0f8845101e045c4b48c2293d7178c34b867f0d4623d48e5927703820b5c00489eb2c3e1c2e34b8b5509621c2a4f5c6970cfe1a8c47a91cb24ee27ac19788452e322bba4f5c2d72e322caa188c2b10621097e1589563082206fc12f8e7293d35bec0dc49db89824b02385cb2b0e162d520e0c98b120222cc47a88990382) (q (ReplayFast.packedGroup 6 0x23dc43284a7002a04c418d84c90f0e11fcaa9920b2b360a044f041318026040400a837f1919005633f80130bca053405481010d2a1a7c47c886111ee237443288f5239657fc71584ab08c2047447e833b1d0e49042538015107a554c0c4961d283227fc6688131149102a600489e4810f021c843401d8f0e1e9c9c04013803a0024054810106ba0abc4d2867f0d2a1a8447b886512ba0e0c6f08013188e072c33f86950d4223e4414886111ea238c44c8385085a1f141b983f10fc2084c315805b0e3e382439d93248027378425184cb047a0e7c7448385182e111cae88373186a0c849a083fb03d61f3c00943838cfe1a5435088f711ba21941e188f486bb0404054801d0cfe128c1c1823b0d260d7434a86a111ea472c1e28b071baa071c743920b0ab21c2c06589da878b19fc080838306ba1a5435088f910c223dc46988f511c6472c00e83c50bc60f743b18429193a072c50187c50312189c12986692a9d10a600481fd0d3656c21eecc7d1d0e34721e2c67f015204041c1835d0d2a1a8447a88e3003a0e7c1e283dd194e18141c28c71088e0dcc64683fb2656374a1eec67f0d2a1a8447a83c511c6071c1ee938102221ef48f4838519d10f7633f95ff08da1a5435088f5239638ac05c81c7047223dc46e88e31492181471c92870bc61d8c45387c10afe163c4e19368878b238c33f8c7d038e02e46818d2b260638e21aec009020202a41c1823b0946007433f8ca91a5a1a5c1ae86a1098a0e7c47a91cb070a33ac22383731aba4d0435f84f087070404054801d0cfe002434d83830d2a1a8447a88f72396219446e96cd017238ac743811d0f56287c1e18de1186a0e1460b84471d350f0e61282371a550e0e6298ca91a5a1a5c1974359892e07f4122839f088a112cafc412b981a378464240a98152269409542afacc600da095c01d0152211433f812b0d2a1a8447a8899055e2c1c63e8c9708720e146388373191a04ec9c081110f7a32741b481cb1dc50abe33f801d0152211409586950d4223e443088f511c6472c715811d055e071c34984a90d2a4e043c387bd0c5614342ed85891baa554c0c4961d086a183408884e4855f19fc4ff8852825700740548845001200dc696835d070a33ac08883731ab9044609d812a8153007433f8009022200dc08b86e50d2a1a8447a88f710ca23744fb8de1101e06dc0be8af71c663ec4718860501521852088d663022109e626594a1266224ac11e849d14760efc1ac8ac88223007433f80090202044434a8a2b0d4223d447b91cb10ca20043ce8e2b2e5204743d5898102570ac41b4411198a632a434b89851bd104060048079901e246a00ec67f0012040403c8ab304f200741b58b550d2a1a8447a88e303961f148f48b62803b127c0048103003a4cc449591cd0256488a00ec00906ba19fc34a86a111ea238c081823b003a132408891e3078a094a00ec83d1492072c00e4279820201e4559867f001209e41b58af10d2a33bc47a88f710ca237452b42798786132c11e800904f20c6c09b863504d109e600483c30996127c33f905307061a5435088f910c20abc145842926620f7420d8213042202040c48795291a09e43b5829d0a9644d213cc4cb291a3a7492495e51d8209e41ef4429837e5742157c67f0d2a1a8447c882910c223d444c845d0b06072c1578cd10966280c0d08a4103121eb473d42af8852084c108808103120aba2c1cd4d06f233821c1d05318a6178c35288f910c204e413481bf070606546d4454b8e220f7a1eed3af06150f0e00495150cfe21541ae43618b064712157c3c3291a0aba03cc1010cfe0024a77807907ba1a5435088f910c20d845aa8b4b039626f45b1436186c25454081867f0d2a1a8447c8861146a094c0c4854b107b353405c8c9c8a97072c50643dd80f200dc1ae83618206129499891cd11990d766c6867f2e5232a203cc67f0dca28442a586950636132435088f710ca0f74b948801047a04dc134836100f20d74b2e46e586d62bc467a8b4a8a97284433f86950d4223dc43283dd039623e4414886111ea2264515905308b6183410980810a96350c3e283790fc2336c39b83128a97072c3e2937d2c8a12cc61a43dd9ade4df462341018cfe00241ee839f0202250c8f28ea704760fe41b58af1160e33bcaff88f708c22194a8b8b6287f347942a58133003504061ee867f00120fe43728a4b0d2a1a8447b88f910c2040459e80b9160e20f419bc3791635040646e823b073e127c262867f0206026c0808a4904a606248f587ad25aa0cdc1ec841b2c3a1ff46464a5b8bee140a525c0371aba026c24c46e587f20f740048a4b0dc9295e11b8b62949719fc34a86a111ee237443288f5073e127c2628a4b047a4afc50c8a51046e30d41bc8c1694a3356c1bc8ce894330e7c26284471431292e33f88558d2a1a8447b88dd10ca23d442a82371493329c05c8d5a94870a2c24f8e89063a13141cf823d257e0a5c14a82ad03d63a74534826890ab30d405c8c048dcb0e7c24f84c50cfe35742f18855047a4afc372837919d6286670c829d0f9e0ae492d48558d4a23dc4328c53073e131434d8ca92daa06fc372884f0f960cb43e78da90caa24dc73080d51d6e3aea372c44709330de467543f9a97a0f7633f83dd108a0fe434a86a111ee2374a728a4916950fe60048a1887bb) (ReplayFast.packedGroup 6 0xac9c081110f7a31cc31384b111c635e4673891f08725402015c0090026021c06e81eb038e095c32f869504f621c48e5886111ce23d431386250d4a1ef438d802b2d5224f41c48d14805705340e384c50206094c0c4961d041e106c21a8537255e00ac4ad427bae124f545b642578012004c04380dd03d609ec64c8ca504ae0e24a728c8084f7002400980dd03d657840f6c0090026021c06e81eb11ea472cb848d7911f2218446441eb9b4a32cc6c184b10d2e25b445888a91381037642280878026002413d81eb03da021c34082ab0d2a33bc47b8865055e123ca8d84e1095e0e3c1c48d37073e3a9c06e42af91ee21940f682af1a52375c6d142af83da0e7c11e84c51d4e26546ac837919cd0aae0f6823d05333694262838f071233dc4ca8d3883db128c744880f1476111454187590f9e0ab414e85150e063c3a0f5c27b0026002408081eb010f313c1c98af5071e0e241be8c191852021c61b41eb8d020a0434a95e111ee21940f58e25091e13842578d45071e0e4c1c48cdd169e021c0f642818d0236946c1843f2c5a4df40c984af10ce359c4308a6084f7004c0048279297a09ec6278c61181212c421f8695038e5c24aff93cf10e2472c32f886111ce23d4313862504260e3c35289b90f8214dca3f427b8026002413f8cef11ea23dc8e5886504f65c24a8d8cb084f733bc47b88650d023294aff84612a2e368a13cc013001209e46308c09188624f462783ef188624f4627880f017248b461b427980260024340827b04fe578447a88f723962194712827884ff36941338cb284f71a040098009101e09ecaf088f710ca242405c922d11dd09ee65986971bba360a13ccd792e122422138c7cb0f9e142a12bc93d07262c2a11bc4b50f8a31ca0f5c257189d07269ef82788387064cae241799a4e378462641318c1a116c81e40d783961f14b224015992e3014a798ca6802700544d28015002619fc004813102f21a5435088f51202472c44c88b32e12035c4ef84c506fa024c3c381c3022219620e1c389131905e6266867f06d610fc0e1869709625ca40fc8179091a348c088838f1991070e1c48c8482f307e4246837d1a1504c6254823b0cfe04c434a86a111ea23dc48091cb11322374459970901ae0df40bc801d8636132400e855c82f30e3c1c98c8b18d62c0404d8c891436324209cc4c5132904c6266867f06d65454411813106fa324a098c4cd06d61a5cb9484e109160e3c1be8d531a92026c66b412b815e36ea049c38918ed00560498015002600241c4867f185a10fcaf088f523962264b848bfd06fa0e3c1c985cf18222ba46e393810f0e04440df87bd05563b8c611409380260054004812b0d2a33bc47b88651bc2546c049813104da3422098c12b0d2a33bc47b8865120222cc049848f27623784979826715fe31ec63b81111339024e24780928257123c266836b025604e4134837d026202a60548de08263342c9c085e30c8612b41b4840d1a4504ae133812b0153219447b898a812719fc4b440158026002433f80150d2a1a8448088b311ee237447a8899071e024c11e84cb1e060df405481311862286c61c40a99e0619fc34a86a1120222cc1c788f711ba219447a8237015203742a240a99e061902049c0150cfe1a5435088f523965c241be809317fe54541c98ae4812719fc00a85e306fa1a6c34a86a1120222cc1c788f523965c2447b8865091e4bcc712959f276206240498a1f015254543c38afd2c722c12049c88b2a2a2c0a00ac4cd06d654542f18015047a132c1be8c3b12761a940498d48802b0df400a41319826265406b8c3281bb132c11e84a7073e4afc50c8cd481af12b43f2929e8153129c6358c8b088e15ba049c901071e22cc25386391326335a043c13709d5005664982671875004e0098015010e024c13680ae81270054ac9867f0026005404380930bca1a5434f88f511c6132c0a680090d36045c4078a3b150619543de91a51f9a58a407180e1037e38e46154093829a02a2043c015134a0054781809320a6004c2f2814d102a19fc34a869f11f22184495933126a21cd40df852d010e035c3fd85c92462000c84187c52665035e0048093002a0404009814d2662132ca5081ff02f224ac09f91cd000a044c40a85e50e6a14b40df93511e06414c33f86950d3e23e4414886111ea238c44c8e9d0f7a38e43158131038636642e190831f7e09c4963806901ae03742b041c38fd61fb4b938a508263053439a852d12e62a5c12a845b0c1a068450183f10ab60f9c8484093802a19fc009814d102a179434a869f11f2218447a88e31e061a6c004814d102a129c34a892b266204fc0df827b0e6a04c404380928263172432a90c481274cc40df83e3064e132c11e8e9d0c361ef4203840d23d218ac95f82fb053214b427f9333210238448354015802617940a6867f01521a5434f88f711f2219444888d311ba2184080801501265b3463e89d90476554c905959b0952038c0c48115018a032c5018c9d098a0bd42438c97072e10e450d849107760ef410893f704fe1eb40e481c3104a4b5445f875d079e166a049c01500260534080867f0152179434a869f11ee219447a88e323964904aff81c71c56118408e88fd01261e1c9c087bd0c561434a4a85db0b1218c41c58c24802b004c0a681010cfe02a42f286950d3e)))) (q (q (ReplayFast.packedGroup 6 0x40dc11391b08a9745648aa958f24bd09c6262968b06860d04138880a88d725546af84c5065a202cb4583bd86f233b208cc46b1a5e15f41de87630b961e1c09d8c55099234bcb42854b2b2e0d9c2ee85f70232120423b8da110da35fca608daa877b363ca628cab0ec6482caa9956901aa06246d58d7f2c2a1ecc2488399077a223c44a889911ae476c2a28dad133e368230dc1110b970e14676457d8222077e0ef8cec8ac3598c65544f984f636b2235cd2f08c30dcc6af41df870a34ba09bd5cb0d9a131c09b81d903be13e4144854a87e30e7ca214133826654541f844078e4e15f491e43f1acc6068c2b0846107e23ba4247837d1aaa101c6a58427253e35b48fe88ad01aa21946b5959f031211fc23585031ac61d3467985ca8bb304d4b35446b8bee02cc327851d04f61bac3e6846a84f717dc059864f0a3a4d7c13d45cb89de42aa2d8d4d905910fc6b31848f06fa32546a584b108921f6c6b683f1079e33642ac843d0e7a4d22230c3ad2cc60df4230458f8a061d342c1c4ef223915f63a281c18bee07022b0d4e509d51566262925b109e2314405454b816205b2099c51504da14540d181330d0e0e2464384b10276152cb878427087a34940888cca8a9703541c7816d0162332a099c4c9071230bc349920b2aa6477c4e483f51a3634f409984331a6a1f1c39d84ef227a089c8b745458bc24b2a0d7c819125d069e0d381af005114561be83891a19142e34991df2a4652646ff44ff889e5842278c9631b5513ae1be8c3c87cf315469783e71bc20dcc3b188691abe235c3c3843b1b4217842cd84ef1b5513963bd82e7090610244c3447f851611542e5446d871e0df466c431d863a543a235c7c9133226aca2444518c9e17dc0599342874b34941b98d54856f1f440f4844f1c6e10541d282b705121142230cc951ad6352c219960923e62482228c7d1098a129c22787171c6e10d615b83a710f110a632788c6881b206441989be880f35541ee8c9487e348b416494d91a960f0c6b543ef894e115415543198afa1ddc3af83190ea90f9e69780eb18a90f76213861c879f28641cf831f26690f16a4682570e8d0f0e3028804877710f466f439d93e653d4a644295852a00a21cdc57b0ba90e0e3ba812881db03b4325866d0cde1e3c35c435d8e4e1e6a19dc37d08d50ce62518094855f04d4ab841ff8b62175a0e5c477064237520d1c1a303fe072ca778bc68397203c0e542ab93ce4c8c2b742998d26260c0d4949d020608ec25385f724c60a643ff8781078226ac762809d13990a662eb85d90b12148419c41ff834607fc571839317e107fe0d18bf103fe0df45ea41ff83462fc41c49515178d04ce09987870bee3a020d1c27303fe263c0d1846b1799068e4c781a285031a1c8c3427b8dd6521a13cc17d2019095e253876f0df21fe20a9c4a70ede054a10dc31b0982284a06ec0dd17520e3c5e64213a85241420ffc4a7106a211c0f5c1eb03db2f341c98ad283d70df41bf8ad881bb0df406e41cb86e648b45ea41c987122ee20e1c3891725068e1c4837d1771068611d84a50ab9056e1c9838915a103761bc8bae810b070c712402b820207fc0e483ad0056004c004869b04ae056c0f581cb2b7a021406e8393071e0df458f89b1168102160e5869504862d842f687c5085a1a940f688f511f20e741cd88e310c220a48f4821304221f840d080850e721ed410d81a282b71a544d2815b04f209ec14081030f8a0a6432f82370c4e3204475848d08a10a6621284ad2e5207e42468c8085031094129818927e20844658885d0f8a238c8f4427b84f6329213ccd89193e10fc82b96ed091a062400b8d1e84af36544d28cb312ce5ca20ffc1c9002609e40ff8af50726313a0ffc281020200ac00482570392004c13c9331239a3acc26594a11dee07fc495800506d61a542518cef11f224044308829116618a45b095850f0a34a4673828b105a0f7c20d89a88503095c26581c9002609e4a50933100120dac34a823d020200ac6c48c4916b2561468f875b06f6353a13fc65f105d09e6b318257839200ac009800904ae056c13c827f04f6302213fc68119de5ca448086df194909e66c48c4904ce327a12bc27f18c107264228009101e07244078c5f0056004c004869b03fa095c13c815b0caa419a13cd7291965095e62f8d951892364c64f95e1032a57fc47b84612c0907b60e5869516c217b43e286a511ea23e41c8889911c6218439741eb9b120e4c5ac410183da269401580130012040430682570d2a07ac6b98c431af212b436041eb8d2a07ac1cc8279095a28b44b588aa84f337746274257850231820f6c279108a004c01580090c1a07b40ad82571ae6326413dc2370cbe5ca212bc2570cf624f44b68c9f11560e644b54257994a5e546c441ed9b2a32cc6c18da5038a1a5c245829a83d73774624415b8396071c64f41158196045206ec389010f0e4c598402b810e269406e802b010e08ec009800902b632941c481ea82b70a640ad91e503da19f4b548d37091a415a0f6c1c70d2e1a84aff88f50962238c6d1930323d1056e13d91cb11ea57840ad96a883d70df464091e5191d0376043802b098a111452c402b84ae28240048013010e03740f5802b2aa606240f686a505565bb42f68b60855710e421f8d788057002400980dd03d6071c12b865f0d2a) (q (ReplayFast.packedGroup 6 0x598c098820b09c503d62f98177055e03d2098c13105265804102827102310a4e559820b08c106d61de90788263082c09881b51a5e321c5e38845101e12fc6178d3d032a0a4c69284b5038a201c3de842d10bd0a4e4078845178e321c25184452e32112c32a8d3f06b2332c0e3844120b906d6149880f036a0dcc9168c94836b04c414981b503460e9c407884509460b64916874b0fe6215c1b6849506e60e946b583e7838a10b4a11436d987a0db460e43a785260b7414981b5026212fc40784a324e60b64403877b0fe63b043b94293836a04c41058cab06e6357c14982711b4d0a4e1058d8f096a2fc41498c551bc2218c8e583e716da36b2149c20b1b1e0e9c6d6878702760a4a1d3ca0f1b5506d609894bd03690c5e34783fb088e0fb41f896fe836b082c2384131862e082c0da851515662fc46558d8f083e07141d38c550326116c97d8130874f1a3c2be41b58416145418b820b0b1e2acc5f88cab032606d41388d5e836b1a3c25b85810be610e4b268dad09721f4420383ab026a174407a81b52c820e9c6f392831471163e559820b062e1a3c62a857d847612a408290790b0217cc36c85b8862f082c18b84e3956634ba18bc1a304160c5c28a84e3156632ac6d38d8f0d0e0dcc25a81c50dae4c0c6af44e38416138a28acab31afd138e559847186e6186c6af43178346082c2ec858f0afa211418b841f1b1d0c5e10585cb0346163c42285d90a2a363c24884c9073212d411c8787270204ec4f683670f7a227418b84e30cce11c228ac20b0a2917666bf88451889172e6558845181d163e105858f0b96315424e880f08960e1460e45cb8416211430d458f8a2a15f65598c548a2b2114230420b8712082c69d82710a29151634796ff0b0a1ee43c183e48a531f640b844fd941636ca0dec4a3037a1fdc511925a89f31a3c224839f07e25bfc78283ed07f50fc625184c90f720fc227bc9f32a0e172a228c17b0336001a21dc43b0ece1db428084090f6e261a21dc68f2dfe3a2c2c287b90f0613da029c4a30d1e16042f98407075604bc09a80f5005224742dc8dc100a21d9c02984e50812200c40587e92da5101e34785810be64d6c97e83ab24c614a407a85bb1b82120c20486091bce19e21f8c7b707e207c492d9441057e0a721ffc5f325f90fc6347893928820ab2138c13b04e10eee21983ba87db1d9c3b682ac85931fd43fb86ff05910ef608285810be613f449943138eda1612138c7870db903a60748544841709c4b31820a84e313342c58119040a09c45f38313096214549c0813b0f0e1ef41c48d251a360ef469f843b1a6a0fb439d93ab10250fb62c58119040a0a4a1ded0570687118ca7d42718a2a0444138431386261454266858b023212c42458431099e22ac44c93810f7a254c1c48d2486270c4c28a404b89521a4ca92804a862713342c581190222587c49e8cfd070a34fa165c6872c59050e0598142858f11ec24083a32d1d08d6115863704690b1622483f0823304646d382c52a2a0df46b442c58232369c1c48d3a826f0c6c09b4289826a00a213dc13b0bee4d12138c38f0712332a132c00704c5082e1c48c868267129c18d833f23f61324938829713c21e0c3be8a8b0ce20f0208cc13303460464a8a8d5f2cc632ac1388d8f29ca315434382c7041633b4154873d04ca11646d58289058a36b40dd827b0b1e3682162c7c505890a266d58ced2a2a357c3de83ff058a36b4a0d82cb01fe03cc14489f901321762165c3450f9a0f043368409052e1ee4253831d1d322664bbd821911a2069a162c42b03a63d8447489ba84cb363c676842b0e7a357c15486290d8e0b1427c91131d821d3437d84508417363ca728c55094e02c4105841b08aa35fc1cc82cb0732539462a841b068a598c655857d068205b4147811d081209946d6420b816254541058d7f05165e143dc840684170d146c794e518aa129c1cc842104160b2e2be83432d164dd2105cd8f08420e6424980b12a2a357cb318cab096e1ef410582a7127e0b2c1f6816d0456226c06a81892e59082e21083992cc632ac189830b0e460a3c3a284090bee36b41058174858f04cc0d181192a2a357c16383bc8c53363c676842b0e7a357c154862909f206ec45d8dad0f8a455a27ccced08561cf488a91130f8a13e43a64629aa9622e488945cb8926586a163c76f2a2a09c405882c708aa0a2c20342c79b1e539462a8d7f2c2a0e64163857d81aa152c6d54407862a101c185454b8926531c3d98892858f0e64058876f0ed2598c65594e518aa129c0b681772d1604742fb82651b4236b439d84091006202c6d5949f0fd211f427787b3033a45d4812833d289e44fa138c955058e1d741a282711432112415bc46b0ab109c64aa82c70eba35fc20c84a71b56539462a8271056e03546d68547a98e53d44f942b789721e0415b441999da0de46af42c792aa131425382c708920e7c20c8e67257e11ac4ca855888d70e7c25387cf055a0a742a344198ed20cb450c8558858f539462a8d7f058e03546d594c710d2219c46b88df0a8a27cc6d08dad0bee14740f487d1107609ecb8e82b6858f255425394e508d609c41638daa868b0c7c9aa42c79afe33b421b873d18aa129c0ce87b30a9615f4ac782c724be40ca163cced098a5a2410c9485044e088c1638345090210649b290f48afb) (ReplayFast.packedGroup 6 0xb5c32a81ed00561dc48fb90d505ce1e2c86b40fdacc603f40da818502c6350c6f78d4903d630c434095e111f220a40c38903199a47646a081ef8f8a0a220f5c0fd036a06140b18d43097a061a0f0c6812b0e219447b95e0830f06d407e818502c609fc6a141639d062cf4ab48c3503d6356407085e50cfe078440a869503de23d447b88fb11c6219442682470312061c8298d4d0f8a058c08e8269037e38e46ad416382c60e440408a3319a107860f08d0283d73a0c59e9403186a1a042f681e11a0620548fb95e10f5a356c47c8335105206240c390531a9a1f14b2497230fba106c66887370e760a2c7848d5683c30e2c59e4013979a004c6ac40fdacc603f40da81eb03c20b5c1bf8b4b006e240c58b91d926622d240df829c83c303f40f041eb81fa06d40f5837f15aa2d2ca6a802a83d703f40da81eb15aa0a5c5a541eb81fa07ac1b98bba83d707ac01580fd099606d416e8d11187e561434a8d7d2b2235ec306821483d703f40da837f15aa2d2c24d810083c30dfc1b98b2881fb132c59181850996480c14f81b501fa06120c3c49f089207aa07eca45099608f40c381d706fe03f40f082a881fb0dac34a823d0d3a178c16d80fd16c10aa6522836b06fe2d543e2905316c6181434a849f099623d447c88e3105224ac3138355037e0abc20d845513520aa458d42af855e0cda0f0c99503c10abe416859f05c61eb4055955b239d0aa621582a911ea23e444c882914021f841cb83db05e64bb4b408f68853f0614265920302550616b318184853b1cf43e2842b137624943f0429785ba00aa144c42b2a01061655981850255093e9c487e0842b12549fc942284075e04ac341b5acc606d20fac5e32e3e1b520f5ca4327d5076e2658cc509721b3c3e881f514ba111c49641b586fa06d40f5837d036a2ce40ed8cff102a0b5c11e8681091e33bc47b886511fa461c4c88d4483d7269461841db836a0df41c38b38836b0df411e83930996076cab496dd15d606d440a95e1120222cc36a838f1676265458a41db899a06d40c2c2d7030a00ac0f541b5899a04aa0c2c23d0d1e47dc2c08185266105be145849f07ae38640c487ad066905ae8ed89252c9104c60ed9622823317cca87828902dd043634881b482130044006820281ef3dec7c8406782620a4cb31806729de04c2033c10d00ce03dc08c820502620c6c25384c9053e2f9c0fe8ba5021238d422e8e9f1d8a26b2084c1fd134103de10a8131021a042407b815fa9b20a2c25387f70fe6295461386710f6e4afc40488070e52093a07bc11902620434033810929ca1da407b8297053a00e410281fd055d04260338119040a2f9c1ac81091956303c7748a0b196d04260338131021a0a2c25381090fd20f1c3db87b9273e309c19f84851d76057ca46816a82bf0aec4894109823208141ac806717ce04c4086828b01ee5bfc9cf91350cda035408482b9038a41243c5904b0ff6057cadd42b99b1e3ba41d2416b826204341458119040a0c3c0b580b50cb65a8207bc131021a0a2c0338119040a129c3b4876f052e03dc0fe81090812261c1ef89ab08f60e84201948d291e0c3a07bc119040a56ec09887690232081407b42af840a56ea14bc1bf0262019c08c820501ee2e92033c10d02620fe4a5e8066842b11b420c42139ce253641cf84a7064e0b34145844720fa4fac85183d90f6e100485a83d510ee220c109847d1d760ae49d087230619084e16684a7067e0cf44d580ff0e1a0ae493d8213211d019e08681310b620464102810d098a04c41ac82c1090a26545db8067088232aa033c119040a0434262813106b20b042428995176e0f0403381310232043426282c1090a26541e0831f073e0814165821509721f4415784e505ce19b414b913502be0d0407f927a842b04641028bb7021a04c432a82d901aa0cc483a821508da36aa10ac195126e219c4328861115a085449082e519d90f062368c5485971314102876f065a1fb43f4842d00060f1432a96c0858304c4253815d058228fc16542d9840a195486a82d91f81019e6d3806709f90b662cb85952152296c86242cb898a04c43388677078a399467985f705820d1428f83c085831da43b7832d1bce0bea157c4b909ca0b9c37442598d264b541e083d30f9e0b049d0410d826253bc08695150261043612c810d06b2363c6bf84f118a9043612c810d06b204646ba842508c1043608c843106b20964102845b055d03de3b7840901ee196cab586450a4e043207bc51d0c9219cc304848301ed09661658d5f0ac2369c6bf8119040a584c25b835918aa124c0c986872c9a38946d6886711be20a46d582590c32255c5628da109da1cdc04085f72b910b2e165835902320814b0982d92b22110664a8c0f088a32da16cc119040a584c230844105b213aa230cc451b0a352c222c4af1415110608c82052c2613ac343962d08d212bcb288d6a85970464102961306b212c416584fd18c50b2e258844118ce0b2c6c244418962282c27542af840a06dc157900d2bd23112216c7e90fa228e417d424d849a06241d3c22f045602cc32943a5989647f46cb4119874a04c4a7781188527041c3b88292874b1a3c098836d820e1dc4b204359a9ca04c216ccdb3078636d2157c1b72c5e4032105c1930422082c04242938d1e590213fc5a11255082e13f885c8263))) (q (ReplayFast.packedGroup 6 0x744029837d18a61a0425b86971cfe047434086a111ee21940cd8da5065e34b40dd815f093106ee0158bee833717cc9ad82e723ee080a0b1c11d037e10a2029c05301a70df40094053802607440c5817300a6004c00481d7096e39fc08e8f51037e10a406986970d4223ec46788f710ca048c02f816306f20dcc1a6819b19d2057c695419b840a05343ed81ed01ce066c0af850303761d34672873b0b05066e0f587ab144a0be40e681ae81cf039c0cd824683db34a40af8ce681a7178c06941eb82f2366a0b1c00903ae12dc34b8c4f18a2178c6f488ff1eea23ec47c811d037e233c41588290852313439d82f910ea13bc04087630a863094286850304260de420d8c1702c60a2473b41d181fa004c0f6801306fa03f4009818b02e6074460281d707fa014c65285e30d4a23dc432815f0ff90746029800882e707ac0e881731b0200ac1be8bee83d707ac1be820386e634b20f6c37d195107466c081d083d755a40e8c173001107261be83fc836b31f41018c04831707241b5416f8b361d84418401382de53bc009416f8202350c009816f29ca30c407e8c89029a291c6a3812f8d2e04bc94a40138202062c6a18013186233fc0808d47020203f46448697252a23dc4328de105ba35120c5c101071233fa009c1010316040467f848d01fa3224258801302de1a5caab804b2aa6482c6b283f503f2109c21e8d411c5a33320b7c101167205bc67f81b529de350a0dac10107262ce20b7c10101fa322434b81b51862561c43288f702dd06d60808387031721146a1416fa52a351a0b1c0b12a1904be34084b10d2e23d447b91cb10ca04ba0aec3a9031504be8de8263237e11448c3410180264c4c07e8013020207b400982832ad2128c34b812f096207441ca86a111aa23dc48081bf10ca22cc0b181b503a655a41ca86a111ee21941c7816f0d8246fc8c3841b03120354b8b847f199e0574262831f037b11ac427416f986e30cc60985e3073e11240b78c38836b30ec0de91bf0daa1154145818927d6354a0b1c6972ad207441ca86a1071223dc43288d52af6053441b81630b9e28540e7959f036a0a020e8c4b12ad21a5c2c581630ee2041c9cf81bd0ee2041c9cf91f70f6e1ee4ab481d1073e112426281eb0d0223540df9717109e1f3c75d41eb871e304a0e8c2a903d6198467741bd9876335c21e86c082c755a441b81632ad220dc34d84490b9e1a042478cef2af6235447b8389037e07440e78865142a09348df80350316031c1d4416382c622ac45891cb11523a1c6778c32825f004cab484a30d2e08e407e8d5d186a1a0467788f511ee23e48e5886511ba20a47438d4d073e11242628d5b0c0a06f41348d590bc605bc668812f053e029495f82b6825f35746ad860510d604ba14fc8650b2e16341258467114909a648391f7079e1eb4668873d0fba1ef42ac41bd802635346ad84c508920e7c61a868109461a5c6818269092a5c4c347824901aa0624b2595af0f5a1edc30984ed14c60004ab785bd0fd21d9c0de84e885070dac0098283053e0dacab4812b071e0abc1cf844905720c145a18b41162a178c0b7409d8bc6027214fc013053e04ac48382af08920ae4182838f079e2c5215cc39315d50abe154830507ba2cea154cc39141e30ca14fd40300250a5e0e9823685070dac34b8b3d0bda1a9447a91cb1d0e35341cf84491ab60a0c14e829704d10a76224839f094608ec0d6825305ea0f5ca7f80cb0dd90a0e1b58d5b08920e7c59e85ed050630d4ac28d03052f05bc1c88cd08507470409541ed991a324cab48bff0d0233bc47b8865237e461c1c7818901aa31ac23f80928203004c07e81ed020109a66ac8c35065e340a0f6c0130fb607b40e495690d2e35943508901116623dc43288f5239609a4abd91bd071e058c08e81bf05061b5460984550162543473b84290513269ca894283aad2333c619815f88aa02c41f781f72a1a39dc0af87b70f2109a600987db03da0724ab486971aca1a8447c882911f6233c47b88651ab635346ac8c35096a178c1978e7f1ea2340c08e81bf0852140c6ab873b09de150c286821308360fa421587dd19a208563d681f68427128c3f187e10f5a1ef43238a790c9255d433687810846515c3fc41ed80a607220f5c38f02c61dc4083939f199e1b54609416382c61b542e74075891a01d20e4c2d7025504066468101191e178c3528901116607243ed8c8a83931b54ab48bfe820332341c980531601004e0098bc902020b740098bc901fa32246a18267186212a421f81010d220e4c59c907903125bb41de8d48836b00d400341638ada353204ec1d32ecd004e009809b897e203c26b401381fa058c04e8009002600ac5e98b95179e19fc46a81d303920e3c5e58ba9088e026c1e78212813b1a3c1b6809c825f32346ad8d5d0d2e19f494a938f2c31027604e812f0126173c13381c8825f32346ad812f0d2e137a097cbcd1a06356c6eb8c34813b1a3c251810520f2495c0d481b50bba014c2c0928512660274014812f0a5217520dac4a320f20624082868f0d4a23d447b91cb11ba06d46ad867d00a617cc9428d5d09da58620dac093096246f40df81c916da289c2b68325106d061e14582cd064e162c3b8865521aa41d4377828310f6242c3b287510ea6161450c90d70e5607f43fd8185adce42e20b1c12b0d36) (q (ReplayFast.packedGroup 6 0x592c42780230f5a1ef43d28ce6800f23d48e5869704c2098c34088f710ca5c040c7971301ca0d24550800682831a0447b88652e02063cb8980e51bc223d48e581292a6a1a5c1a487db0876362454984b504ca0982084c69709be01d60948075238e06a421d84f9006e283c5aa4023873e0fec0118dd280eb04a4ab48129262601d2056d313025101d603a96dd02520424251814104da0d240568179031607bc11a8af083df1a5c3508901116623dc43283491bc207bc36a843b16c107be5aa8b5b129e04ba0c5cb2d15d22ccc4a0812e82f35b7434b86a111ea472c01b81ef1d0e2d541c08b18815b01d41368afd15fe0e0458340a38d2e561203ac1292ad20a0c0f88697015a561409480752836042425181410d36093414081d705c212d473f811d0876028c3c386012a7902b60948075283604242518141010210ec4dc88f711f6240443288cf1166062c1c68d2b1a5217b405182f902f101d609481090946050413680ad0d2e0a5cac2960106d601d4126c24d087a10ac1704297815a04a408484a3028209b4b0081ef86d601d40f7822b99de55dc61541ef8d2e23d448091cb11663a1c0c5843d05c105061cf8449045502b613681730282334c056895f0d2a5784ac288f917f6300c41481ee828309b46428c692bc223e4414838d18fa02b40f78c7a815b04a414b8108814702b426c81410566028c08b429b800e39fa14cc73d2a564e0214bc453092e0e7c115c1a7292507c613681292a6a334a084c1290212114c0f89569052e075c11586970d4223dc4328299087606a214cc1290212114c0f89569052e075c11584490d2e0b8425a8e7f023a3c4c21d8116852f08ac09495690212106c140c4b10d2e1b041c98ae9046b0e04573422b82520424229826d19a507c6084826d025255a4229836b0892106c03ac69500ea334c0f881d70d4223d48e58e8705c107c611a822a80eb1a540f88074846b12c434a81d31ea20a6c33e848d071a2cca115c38d07022caa0f8c1f119c2283c67441f18d2a0edc2588f5103f2074c0f8407598e231d46348c6f095a01d20fdc1d3053507c62468cbe834f0e7ca678259034d07b60f884c903f624d41b24109825209b414084c909461e1c9c0810906a60d941b3936d0e621204191949514090426264822b046a48fc0848ec103da0a82144c05d1182145a141c4bb240604a2140c129073e533c2518259034e1b843db839f0252533c12c81a72b5e4fac26081fb13b6297c15f87cf27410966120896e849b30542138c16846f19f4abb8605272106a64ae8b608317330465f86d5182104a6094818b075a5454016418b875a00b409481a903161ccc8f2419b8006410c31090b68317061c09488150336062c0d483ad005a0f2412395e111ea24048e588b301ba08dc743839315ad08de1678b98835304a434d83ad005a132493882d70caa1a3c73088a0831704a41d683610059061e09483ad005a00ac18d877105da04ca011c1bf0045059634a827106d504a6251812900120eb4016869b005609340b284c1073e062c11d959b2aa6276c9a08655123606a41908029057a096484287e90ee623c438190d31e1e41d422382d5030e2e9a0c5c24d02ca04a411b86950056091c1d6802d098200240cd891b0d4223d447b91cb10ca080c0c584470d7d062e015818704260e3c5df4187871200ac1c28bae82cb0934094819b005608dc0c5818702ca12c425a8be0849b203c1d6922d0059080e5cf8b7b1bc22e4a094c3ad005a09c409441fd873e1304251934113b60d5c1f241d18d8e1b241894129875a00b4264869b0b021e1c9c081fd059a04a4126868f08760c5ca2086551d82398419988a106b652442e98011056a49542f792f50e5a16f405d81d083fb0eb4016820303f909a62fe865a84074e043c38ab3288211741f6854483fb066c1d6802d0d36471421d82030caa0dac0fe904519a6074c0e38bad07222b82126c6911c7a0f42123c6810cfe2e2a11bc02b001206ec1c48bc484272df45d98de1174d083e24a86810491080e347839f07e23c120f6c481074607c41b141eb8636127cada41d18eda16b438c915c83370eb4136802c830f197c33f829717c501e674381d3239623d4af0865f046d00b604d861f00f200b206ecb9b1d0e2f82016c0fd0026026c016818706fa07445c38681173612dc34d861f1ea2066c32a84c51cc2265406e41d183a20df425b8693093e2fb433e95770c0a3d4473f970b11ee47040e9811d15b223745f58be113060b240c482990c2a13bc5f441d186fa2e6a0c3c02d0136187c00980fd0d360744015890723ee061c3d681eb01721a0433e81d7071e306a0f5c1732bc223dc43288dd03d60dd45fd951b18e907ae60294eb194d07468e0802a8317070c5cd402d805a026c009818b067602e41be81d68337074c1be8be0831703f40e4801282cb3d440e98be107122ef2016c0fd013604ac00981c9005a059425184c520f20cec0c484b70d2a187c05c81c70cbe4f3c639841b0f7a213cb83925a805b03f404d812b0946004c016816580560cea016c61f03fa1a6c83c81050caa062419d814d096e1a5405c81c716da197c7da93cf10e2472c639886111ce23d410786250d4a00b417785372675026e04d8052829f1a440b28105029d05ce340867d1815057e25184db0549014e009818b02e6) (ReplayFast.packedGroup 6 0x83c6d1819d1af105860ae813d03e202a461281fd03e2001c0ae8c5f0d2e30941c28c170d421a6c08881610c9e0392054cc0518fa02a465241f182ba317c0f88697096255ec3508f51120222ccb8d8c5f0d4223dc432814d000e07641c491bf230e345c50e837d08a107c60ae8c5f027a07840f681f119de1a843528663100a07d20aec15d03ae04f4003869b049a1a5c35088f710ca093c13f8265126109fe34b86a111ee2194003869b1a225c4c132c0d50d1e17cc97e84072e1a4a12127c15d184a09c40fec3731869058661f8c510f6623e441488f710ca0584329873b0fc61f7420d843708421ef40fe8c16849b301411acc97045705e465341fd988e07a4ab1415d82ba07f40e9c4b10d2e074c21986c083a7074c33e8389185507f60ae813d03da07c467786a502f207d665a85e90c9e32ba0f8c8f710ca58240f7c389190507b609e89d482bb07b425886970b16001c0ec86812af61a847a888f700be21948df918702f600d40638389143a05720f6c13d03c3001c1c48c7883a712c434b848b1ea207e40df841d085e074a0ecc0071311074e07481d309fe26da0e9c389182105ce21087c5103904f64d28172805f04f4263823d2aa61a4c17484a91baa0c84017413dacde371c0ec813d0601074646e89c4839b4e3c4e24173acc605cc0e981cd03a237bc1c58d2a83a3598c0b981d3039a07440f681e104fe34aa0f6c27f18a1074e13681732cc6074c599836f1685074e1c3837b1a11073613f8b6282e705cc13680fd02f3582443288f70d8620120b9c1792cc637bc0b9826d2dca2bc20c7c7d102c905ceb3181791bde09b4b72817282f3598c0e6818f03a21a54abb88f710ca582413f817883a309fc1b5418f84fe09b4b72818e82831ecc0a041cd8726063eb318007006e55dc47b8865031e09fc1e5418facc600dcabb88f710ca001c0c7960903530e24594418f87122ba20bcc00716965614688417395d20dbc5754165889e558a0a1c0eb073210842a5414188425922084c399084213da074c37d0b9d02b600c878705661604ab24007875a001c0808373075a001c07481292ad20404056837d184903a61d6800701fa03a408080ad039103a625183ad0252050422481090d02001c04d8cef11ee2194b8081890dc21edc1cf95af0c3e03a408084b71ea206fc73f811d098a103c20982ad0906498c2c385f71252176a0a0c109075a001c08084b701d21a0404d861f02521a6c73f8cef1ea2047447b81bf03a621946f097132e020dbc06a8189028236240e8868f0be64bf494292a502e1050622983a682130eb409480e9000e026c0848449073e040425b86811ea2073c0e981bf1cfe04940919313098a104c3de820506fa090c11588f9105223ec46788f710ca23d4471811d0d2a289469586050c46143409783ff1a5104be47186950c0a188c34085e301ce206441988a311860de4a57844305f2093a084c3ad000e026c080861f02524c4c1be80a481d3001c074812928ee04aa074c243075a001c04d869501fa04040848cef11ee219409780e92b0a2c1c16e96d0825f0eb400380fd02020dfc57f41098d02090c34a810900f204bc347836f0a320b82097c6810d2a5784ac288f729ae2d62084c4b72e163d440e98b2a81d31a5434095e12b0a240436f8b0481cb311c03c8c52814b347403c8d2c813b1154250839f28e20964a679309005101d668e8d29013a34b2011c69b16c2178c3b1859d0af627aa003c1292ad201d4136800717fa320c0b98129050631f40528c852bc223d448088e311661b541c78c7b18d2112401140a584da04a43ed843b18f607d464040758d2e001c03a8c2b252a240445988f511c6226433e8129050630941c78c1108aa029461680790046308a052c1292af6047425887db18464a7c213846313e101d634b86810d42240445988f710ca128c0948075091e55ec8df8a37023a062420d80a5073e533cb2593eb2b5e1edc0f640a5860a001c1a484d5144204bc69040758d2e1a0435088f9105223d447188f70472001c251812909920a0c69580751a5a283c3028d1d073e13e422481a72c96008c69495af0f5a330411b873d053e1f7405287bd03fa104203ac0070d2e1a0435088f9105204a403a841b08aa0a6466040758d3604a421d80071a52178c07286810fb6347425a8f510d2e1a8447a91cb04c623dc4328d2b11f220a447d88cf11a64e043de807481cb053407081171f8227ec7df4075839a06fc02f80e7144a257403a81431a4d01d639d82f909de1f84215840d0afe036c2cc400784da001c03a82830712301203ac389000e09b414180a9194a10ec0b2958504e22c1a003c3890506001c628838b000e19f434b81290d4223d447b88e310ca01d4a9a80e518a6283c6238449004625ea072c1292a6a26cc34b867d0d4223dc46983490fb610ec6238c4f096a39fc7a8811d037e07340728429189903963b180e8800f0e2400381292a6a1a0434b81290d4223dc4328de11b4610ec27c8da900f2362a003c6972b0a1a5c94a810902821a0447b88652e0206246f088f9105223d447181292a6a132434b84a3000e12d40bc860504e203940df93030c4d062e2218f7082f3369427c8d8c800f23d48e5869704c206fc34088f710ca5c040c48de111f220a447181292a6a13242518007141e09c4072cd890892))))) (q (q (q (ReplayFast.packedGroup 6 0x34a433f85e32a4e23dc47c88dd105201fc596801f1a0601d49c0961f0f7a06ac68e4075804603c40528d290cfe04f463e8d2b0d2e001c68885e32a4e23dc46e807f165a007c68180a900961a4c47c88290f6608ec696807503b20cd4693818904a65bec9c087bd2a621f7c3ee8679086e1cdc2c48cc109b2053a03fc0f1014a008c694867f000e344405495532416062406a89c5021634b403f8d26804702a408c80f1014a04ec09e81c10716008a0b0c7b30c0e06447214023ad521a5c35088f711a623d48e5920b01aa0dcc59e80232c3e04744be8b54823303c409d8173027a03c409d80a52d52046405481c90d4223dc46e88d3071605820f7c7dd27125a520b0c69306d65aa411d800716961ecc4e287630bc605840c4859d06e6094c2bd8b3d2df6225a0e0c38b160d05ce1c58b6282330294078813b027a329434b8da3252a23dc46e80a909521a4c05280f11b46001c6bc87b32d52554c9058dd5031206940668118827707f407880a52d5202a409e80072aa6482c0c480d507ea05cc03f813b0d2e1a8447b88d311ba07040f78d9c8383042c6bb87630bc61eccadb4173814a03c4b54813d03921a8447b88f911ba20a40549553031207f407880a52d52001c0e081731aee367c4e28d9c83fb02a407880a5027a001c6528d791b461a5c24887b3252a23dc0259553241622440c483f504fa339c71691ed1b1107c63de955a8233046430b41ef8cfe177c34e88fb10561d8c1c283730e761e6467483831ab505ae3d9842102d507060549553241607041fa40998cfe072464b8ca90132329a0ecc7b32ccd05ce07880a9000e012caa9920b031203541fa810b1b5235ec0b983851b1638b467441c98d2a1a5c654416181aa038c1298b63031208dc2c983348277329c0858ca281e3058407886970cfe04ec0e486a0827704ec1c4800707262ca20b0c0f1071202940b0413b81e20e2405281610cfe04ec24580ac827702941c480f10152058433f955324160fd406a81890d2e001c0f88d17027623dc03f88d311ba55ec68c811d23d61eb496a875d0bc616742fb852107350586003884b1a2a34dc33e80ac8277001c68b810b1a2503c61c4813d03de0e2409e80f1190a02a4052813d1902554c905807f1906062406a810b18fd03c61c4813d014a320405486950cfe04f40038c792aa6320c0c48099938a237447b85e32a4d01feaa9920b07ea0264acd80f113f206944e4864f140e27bc29285710aea47744b082ff00fd042e33f85df09de042c47b869d0cca198c36d410b91a62374b2341058d2a2c82056c4b103b10296082813b015a2cb409e8c7d01520294695867d2e16042c68140a5815a04ec09e8c7d020a2cb434b80a90bda1a9447a91cb2512340c0528691047622841c89471198102b6056813b020a04f44dc8b07142e2d8a056c38b0159042e11d8691122e18249c087870a0218bc478876d0f1102b60b088f711ba04ec08280a90d2208ec0038b4b16c619f43d98581122e0eac30186170312094c0858945015a04aa0b0c38b020a04ec0548007169623dc1b588dd16c619f4ad689c4829f113c188413b87260e24082813d15fe2ccc34b84b1252a001c5148b28804b00f413780251c1d04663018250820b02a448684770e7e0694b3781050be6543c08c84d9029d03a66be80791add02a60b080e9000e02a468881791a5502a60b0868101d202a409e8007071607f41278007027a02a407481610d02047409d824d0d2e560c34096a30369083e34b868111fe1a8c25b88f710ca06d20fec11d1696325c09d96a3002506d600996091ab5058607481fd027a03a460286970152047409d8c35096e098c8e588f5252a3142074c38901d206d434b80a9023a12c413191cb11560c140b080072e362ca20dac161036a04f40f7c39315fd06d60b080e9027a001c1c381ee82c302a40b08697023a12c413191cb115604ec0da971b239623d434b81f1800e4a5468b41b589620dbcb8d801282c303a409e8007036a058463c81791905058609e816102f20dbc64841b5827602a2074c0a9023a001c07481f10d2e12c413191cb115606d42468387146e10cc57641f1827a03a45fe838715c906d6b8d8c2081d302a409d80e88153083c34081f1027a02a400381b518fa2cb468886970bda1a8c47b88652c1234aa0dac20f03e202a40da86972b0a001c5a5824f82f22d8a0dac1f1027a02a458385ed0369083e0f880a903fb30941c58af083f71ecc62841f5ac3e0daa0f8c3930152001c1c48b2902560e3c1b4938116260a9c3de82b1164e2caa0f7cb0303db05e458641e190ea1cec2cb85430c42143c36287dc82bb28a46f440a98152057409e81d7000e09340f08d2b06e6356a0f0c6970d4223dc432800703c258246888373002507860fe8c24815309c40ae81d7027a001c05486970d4223dc43281e118a207d469541e182ba075c09e827101521a5c35088f9105223dc432800703c230fc6128c4f27021ef43d983850fbe305c21081110f5507860fa820e83b31a5c59041d3883a07ea0e4c4b1145105760e4815d03a6123c34084b10d2e1b047a886a1083606fc47b8865273609220e9c1c903a607620e4c13d03c207b40bc81ee81270724049416186de004a0aec1f102ba317c09e800701521a5c35088f710ca05840fa8d2b041f582468841f59bc2) (q (ReplayFast.packedGroup 6 0x4a45ec8bed02f201d45c38189002d006e06380b1096200040948697001200ac03e8bdb17ba19fc2f18de9071223fc47a8bbb023a472c00d8e8717ad01f606380b100021a5c004802b091603545f981d317c6255403e40d58bc619fc05880010252031c24584b10d2e00ac47f86a3023a23d448091cb116646f451b81bf083610bc30689552c220e245d340c781a600ac0008757091602c433f80ac816302c442280012cc600ac0048ba30d2a2e7c0948b9716f637a447b88652c122e82058c001005602c4b318b9b29ca070a058c0010056598c5cd80b1172a0004015800917462deca8a8cc7040502c6000802b032200245d18129172e122c06d4035805a03f45cb400b9bd23262000c00b04f62acc0008681006a031c09e80b1002612dc7a881cf037e39fc0918125023a01e400f800b0bee02cc0b881070d0204f4af088f710ca03548c3811d24c623e441488fb119e234c47a8013003e08140788d8914fe362c2f18319025e039c3df87c1104200840b740f1898a11240de40c7806a02c400984b70002002c34080c706fa35f473f81631ea1031e25b800b0bee0004059852d0d02007c102861f00f2578473f8f5111ee04740928123039e21940b880d5020e461c6bc8a6d01d2178c6bd80e706f2206466d881b1146113c0c540358162004c00f80f1018e12fc901922f0069031e00580b10026007c07880b300021a040698c97093e04f4af088f710ca0de463884551cee07dc15587410f6e26ac0af40b1801602cc000868101fe1a5c2fb80b1096e05dc0638174816302c455981008163000405980b0820300040bc8d5a816312c405840ff9566598c000817919220df465340db895e0412063c11d01aa098c4378930816310cc4fa400b803e5454005409b8ff61912029c697096202c2005c01f29de000404d800b0d02007c10280c7002612dc0698a8d1aee014c03c95e1052639fc7a88d8711ea23dc47d88f91b36049409181bf039e13142248865119e20a44278d9d0f7a04ba063c001001605e46ce809b000205e400f8697001608c445888a9052637a46d7409b9566002c00f809b01e2004c1be8ca28137002c00081792cc632ba005c01f2a2a2acc005403586f231b2005c00b075a014c04d8101000233bc47d88cf075a1a0400f82050d3600d403c84b71ea206fc1be85e90e76031c53f82931b12362c27381350a85031e24f84c5073e112442786530f9e11ac36492bf0e8a3bca01ac00119de23e441488f710ca007c1d680f10d020df439d8035193a1f1440e87dd0836085487d4035803e0eb4078837d0e761a6c65386530526329428184ef1d5645bc09c874c80170004340801f094e036c07f86970d4223ec47c88cf105620a4081800b002635bc07484b70bd21cecbb381e71cfe0a4c0df87ad023a35e443a875d0ff21fcc3368d7b09de150c28685132929002e00080db01fe040c34086970d4223e441488fb1056233c47b886511ea007c102814d02f224c4ace8035031a17a439d8293025a12dc73f8f51018e0494005842103ce1f843d787b10f86368c54d831910b5002e063818d006a29fc6c4819900160c64099412d949a353425a829b2ecd03fe06d96630002090c09688f71202219445980ff03c504b62f486a481ff1b541be8c8a81b7007c25380010d0208141f180ff0d2e1a8447b88fb11ba233c415812d01b6004c53684b70bd21cec73f8f51052606fc6bc8d7b10ea13bc3ae85430a1a04d46be84b924f2144c301866d275a184a09ac681096e39fc09181251ea21a5c35088f9105223ec46788f710ca23d40e78621025d036e00086810d2e1a8447c882911f620ac46788f710ca23d41f1801f040a05e4498959d006a06341498d5b1b462a6c2f484b701b60c641078f51024a0664005813383c25882096c00102071a0434b86a1120222cc2478a370866034a07fd663000208d4069800102f203ce1be8c90816310ccb5240a9a98648a423e8ed28003007ca778001003e040c2529223034a23844eb80f3005204d40b64001800204ccb318c050d2e007c2539515186a12dc1498c4f0cfe178c6f488ff11ea23e408e91cb105209840df80b118a610a4626873b03f602a43f181e70fba305c20d8c470f7a131425c8e37082a04c43c08434816312dc34b801f0526313c6f488f52396098447c882911ee237433f85e311fe04940918239136608140a6861f039e039407f8c51182e01d40ec80b1089e067c62681af0bee3dc46e6834b07620eba000c1332cc6301434b815d189e37a447a91cb187e007c00080130136039425b8449098a09840df812c82bb0a4c00f4133826606ec2588697003e5454149837d02ba30da0ddc1bb2cc60df45ff41c1837e1124262812d825a213a099c1bb01a504b6196834508d503fe0fd88488003132407f9271026604b43ae876f058e00048f141bbaa2a007a0d3c449034d06ae00481ba81cf1a0c07340ed8bea03b207fc0ff03d5064601582468137187c04d4187847e086a0b9c0131a95053e1028186805b0eb4016413d875a026a080c3ad020103ce079831c80570814015413b89921afa09bc49f0add046624084048217156c4bb40f1826e03f2054c4372d7102961da83b3066901fead181f104bd01d633e869503a25de2011c3731921007e55980f1000e008c6888d2b0f6604f463e8697014a) (ReplayFast.packedGroup 6 0x14c34a801500262acc25b970b1d0e09845a58ad903822d52029c015156604f440a801f17b100d60298015002603f45598035180a2bc40eb970a806b00d4559807f015900d600a80a3006901fe00a8013156653dc8e588f52aee35ec8e0800680a7005400980fd1566014c6028af10e2a313a029c01501fa004c0928ab3102a5aa4029807586fe2c1a029c015156601e4b858b4b15b20a745aa4021a7021f2c3e78787095208ec543855d030e0cb451e82ad02220acc383969a802b0054b3180210872081400a83ad15661a6c02981b700ea03541c9817c80eb403480a95c308b5014e010802b002a2acc8e0805280bf0e4c1c48b3280a757bc0954021802a598c00a83ad15660084029843300ea017c1b58815003e06dcac8845b201a17b40be405f8042017c677957713722bda03ac05300fe205403a407f8d4a017e48088b300a6008402f8075803e056a02fd71b095e0054781839301fd014e0108ab300a601d440a801f00bd01d655981d7075a578447b88650bda04ba029cab30042075c0298815003e2efc56c81f3170d014e559869500420eb435288f710ca04bc09a801500a647dc3d68ab32bde0dfc081405395661a541d686a511ee2194097813511f220a4099813918a21ecc0a08849188e305c227837f004e30d2010c9a5002b008400a802b156601fc03a805304e20a4c0494053891600ac34b893d0962014c13384e1023a19f42038c6480eb0054559807f01aa081434d83ad036e00ac01090150cb6195421c900d08b6023c22f80b501e9008600a809900422acc052807506d6205434d8ab3040a00ac1d6812b2c3e1e1c134825480eb33d403a8c0a814b122c34b8231096222c427088a913725b7204cc07f0d362acc00a8205075a03540db90150cb602641158c04813300ac34b8ddd15e217b42f7901280ff0054010c2052aa600ac11d868f075a006e06391ee802b0054000802100fe006c08c848b0d2e08c402988b1023a22a494a80170002101c5fa407f802a0004010801b0d2a10cc245811909621b04082867d1719006e00d8014804300540008ab300422fbc02f80e7002d008655980150002008402fcb8702f22fb2010c00115662e6c34b8017095241e40c48bed0cfa073494a401580420e4c00a805f0042470400f8acd0d2e08c445888a9252a2b7a02fc0150d2612a41d6807f156600241b58021002a0e4c34a843309165b8caf081f911f212ac25884ad10522b345858b0d160a0e3c2f187b32aba0cd457e87bd0312017c129402181b6005434984a9075a008403fc01f017d008655980db00120dacb5495e111f220a447b88dd002a0eb454380211736329c65280990f6607640a081891092328c64e825318e202dc262805f089e0ab4478828f0629008606d801500422acc1d68a8700120dac00e807e804f054c013401d895208ec00e407f95665aa4b8580790bda578447c882911ee237447a88e31ab235345e68d5b098a1ecc3028237066a076442484f30312355c6688253016e017c3de832d055a1f743ef9695051e1c4c05282890f263d6202fc44f026226d40f2957280432acc004836b03922b64583895116c201e433f8b552bc2131447a88f711f2472c46e882916c61ecc0b081d910922d7c58d844f016e008403f8b3c804308dc27986050cfe578447c882911ea238c8e585e3096e0c647488f7500be048c41288cb03de1efc3e0802081b700541d691c10d2608ec00f91ef2aa6031e0c08916815b2b64051d1c1003d005600a83931566028c004836b002a122cb6e8105096207b457240a3802a0e4c24596dd0146205400f80ad1599028eb6e848b01b60414af084b111ee2b345728b0110ca007c12584a706361dc48e44015875a2acc051800903920dac06396a9002a578447b88f910ca20a409781350272314407287b310921e1cb1c8c16827305e4ba98da282672e1cba98bea8013002416b801e818f028c1d68ab306d65aa406340a3956604cc16b801f177e2e6c56c80a3170d04ce09983ad156607241b581d7002a578447a88f711f2472c4328829025e04d425389070ee247dc3d68139170e03944248c17089e04ea09cc31b092647241254135803e2efcac28b8682672acc09982d7003e2efc5cd8ad9170e2f3434b884282670eb4559836b03ae031e00a95e111ee2194097970b018d04be1e58b62825b47d40014027ac720ac40134125800e007c5dd837115a904665bd81791741044608c8556821b1c9c20a4107a11234a2081cc3529e6356a080c37f07160e4465d40ff96860f0c5754015875a00543d98ca681e31db43b3840881cf12a408640dd833a405206ac193032e3142063c1b5186902c6a97955280fb09c400b40758d2a4a5433e87b3271e599200dd557002f00040948017108a00240158075003600040948017108a0644058802b2bc223d48e58e8717ae2e140bc8be4803700040948017108a0024015801b00eb2f745c7817917e9006e00d802b0002005c42281912bc223e441488f710ca203c24e844b12aa0efc109841b0e7a1f843de82008037000400b8845101e1274225802b0252006c00983791755006e015801b06f22df40bc8bb480372e040bc8bd0802f0004015801b17d602c434b825b035637a447a91cb01ba005c5e68955177e0e140888bae802f00ac000801b03562fac2f1833b0002))) (q (ReplayFast.packedGroup 6 0x45b740e585ee141206dc12d21b10356088926881a73d34103901e818f1a348ef8028817f192c2fd40b98992201a056c10f0e9901fe038852a80cf1734a324053836e09e2025c00100cd00d6000884700cd00a601a8019803200a400489e52aa6089410b88f100fe02b2014c029003223c4905801700122794945804b25aa1e6c4888a450da249a4adf404b803200a4ac7879a805300244f2864f2aa60064478920b002e00a496a804b0432148c02992d50b560a8a029d2d509521a4c268937710b1012e00489e50c9e554c0d2959b241608cc4f781dd065203349bb92b28053193ca3687bb081228ba00ec1e907ed0066aa980190446089c05c81b3002e00a400e800913ca252c8ae4029800218040508da1071234d200cd5530032085c0d2959b002e482c25486930012279411d8053013e00a406680cb0cf204ac264818f0585006605c80170096006402940b9801227943279553241602e4111851d0aee0bc42ba40b9801227943279553034a566c00b920b13de033407c82511392014c05b82330c7615d2029c0b9016200040298b368163000476b40ad8f36244435340a181ee02848cd853d22dd02862a096ee813b00046bf87b31b5501fe05b877e80fb00046978eed16cd01d600083bb1afe10dc676405580022d4c2198b66803b00048f08da080330c2c1ae8314802f211401a8001002e119400489e514ca0c6c252823b09921574b0f93812c2a0b0c3e687c92cf259fc4e48a3d13561eec00880190c02512c0a98707017a11649a68cf305be44f48a391550b2233e200bc00111da01540179553034a482c4da8a872382272400489e514ca01d40b98c9508660074050864f002d01d6017837b00ab007c017c001168e0086000837d16cd0076000801d115e20a41bd81731ad6274c6b1401d84620dec0b940178a3a243c3234009803a09b400080172ab2015400b955900120074010809d0589002600080172ab2128400e831b0aaa002402a8021875a01fc0514017806a000400b8b53004200ae00084d28043000400b8b53003a187c11d8d7f134a132464d83871a360c6cb2e8021072e35d4b0a9792802f007400b861f0476236c0154017803a005c2aa802e802f02b403e80b1003a132430f9553002e01d2058c04b0726007430f80b1017300040ef40b1a7021f2c349823b28e2113c30786790b12161c4ba82fb11e20c4203ec07d003a06840589380815b00045b380ad016b00041c48b36815b0004588807d16ba05ac5bb407d803a187c010401d803a01e6aac8034803b000400e807902e602945a34079934a000400e807900fa12fc5bb894d072233ea03ec00100f90296000805480fb01f402a80a380022dda04cc0011b5501f6000807d1afd024e0008d8480f3007403f8079003a28c411d809300fa12840d6839f05ea11249f59403288654dc148811481270004ab48d7e80fb000403e4079a9de007403c807f80fe023e00080551622283c5ae407f800235d45078c9a80f3007403c91c100020a7403ec37b16a501e60008d7f23820a7203ad20b09521a4c11d86bc803b269400e405387022c9200ec01d00a601d40008393168d01d61d68035901a00d2029c37d003b211400e8001075a59bc8e089472416554c6d5804b1a5e32ac07c8189034a00a40b587b30abe363c7168cec806b37fca9186ff0d2608ecaaa958f28da1eec0279283005b1704401402ba9de00b200ec01d005600b6407850a805704ac00ec3ad003a53bc0008dab02ae27240298d9c803b0074a77802b00020eb44e4802d1956055c0298ca2805b00d4016405382ae1a4caa9823b101a3814aaa89c72a460894ac7944b135659841af403582ae272440690b52f2a139a016c00102d6363a015c285003f0004751401da9de00045b38b07050a05ac5aa40158caa4052004c23b13b5001e120814a80030024003812900021324938800b063648b43c3923306a6004c3c384c92635004e22a81368017127c2248259034e0e7c9f594cf05290026000807d00260004004800b003a0e4c00f801515da2b5413395ef1605007600080130012002c00a84a70ee20e4c18d881515da5b74af088f710ca47248c3400b8002002423280130726002a00bc23b0d1e4e04a9989168017004c00a81a880132acc004836b0d2a004c0008015003a005c016802b1e06300464c8915001500ae00a801d156600241b5869500562d3c56a8aed1bd22404459838f0daa2c5c5a48027889e009a016c015156600241b5839309621a545a78aed2dba178c03c86c111fe23545a4841b087a04740df8550803b00ac00f8bbb070e2b5200bc00100120072009c0151566004c64b80012bde00545598013192e00040158bd91e06007a009c00100fa1a5c00a8ab3169617b4009802d0d4a23d447c91cb1052289c6b78035187e561468882d7002d00d68e0838b1a2100b600a8ab317b2007c16b80e90d4a23e44148017830e47dc3d6868f27021e1c2c082770f7a54c4b1c86790e0e1f7c3ee8cdb05d6392a009cab3002a2d2c015800917b2007c07487872c720e4466d4001800200540694001802a004c07e8ab3006a000400b802d192e2f6425b8053017239fc6be811d080d014e00a8ab30cfa35ea01ac015002603f45598035029e325c3358b4a806b014c01a86812bc223d48e58ab3002a03f4009812500ea) (q (ReplayFast.packedGroup 6 0x242016c53f0059022e045802c837717ac01641b98a7a00b20d8c53b0059020e041802c834b14e401641a18a6e00b20c8c53500590636299802c831714c401641878a5e00b20bfc511005905f62a0802c82f31cec01641738636072a03ec14d00f905c62b5813882db05340634167829a00a20afc2e702bb064409e4153867204f20a3c27306d505160c980128113022401640678e4a019c2954093845a024a050c0a10af200b20a0c5e1005904f6025807482730c243a6400f805a003c85a41378e024a9a07ec04b002503e61c583910259039e0c9880f014a032e1c9813a8163473494740a985a213d2047c573037200b203ac0a500250076277802c80270074054801d002601d422380fd011e0e3c0be40138026554c00989a5002600740d8818900ea131411d84a105ea03e4047800b02fa0574258964d2416279406587d102bd02a6ab4801280eb004c422801d00261a4c03a91df01f101d6009818d00161a4c03a89a502b901d60be84ad003a004c0e28e790312084442e91cb04ba0e2408e813706fa3b240c5401d811e004c0be802900ea47bcaa9817f0342007203ac137011e0e240be402d80ea02a40a9880d1b3a02c40168d76816301d405481530d1620340c887b70672128c26484c509961fdc6ab80b11946283c6cf8373035a349a016c0750152039c0168963078602c493c8d9e815309cc05441198b0217c43c39381051a175c0a38dc281cf039c03a81530153203c05440e7901a54b42d9879680eb039c406953f241a263c07340558be201d448e80551b95039e025839301cd041611d816681c746cc8d787d52369024e0dd81a28003000409c813d033a05b2000c00101260442016c119101a04640168273189900b608c802d084e10cc0588923188100b608c8105180e428c0168201098a1c243de83390912310451b88af1052557462c402d82325554702883f020a301c34580b101c62e240e290510cae4d740169328820b046440681190d16252408c868b0d6e598c0908105022e05147e441058be20462071c64d18b2283c62d40b182e62034058953f02e502c60b980b104e6361a058c39316ad02a60c9804b01cd028e1c58186811f21140094017901e005a017c37f01e900860528012802f064c01080a9002d00860c9804b0025005e009978b002d004e0108013244900860be8013245a0072009c80f005e02c40a0880f001600840ae817d0962041424784cf115a219405186852a365c3c12480f9002604dc071843b09f2023c01b401382fa0624009838f01f902c6407800b004205740be84b1020a123c26788ad10ca0722010c26d03162acc010407d816201f20b3d5532b36059c34981af0cf1059e2c48a7b1075057e53d884e82b302940b84115862a544c18540e381c605e4075810481c7038c06f8114828b0c9c0a28e2101be315a083c5f9009502d626580b480c7018c08380df189d05160318e20816b09ac05a91d0827f0dfc1c98d5a8237045c0b340b580a608f474e811b0c6e18f496c85c32ec5024e0ca809280c70384071812080a7018c02983930349018e01580539566018c0258141148a03e421c89a52b22116c0294063814a02d498f8063026e0dcc136818a816b018c0d280a52cc602d2031d66303b624ac09f8145014a018c0c6815f08de26d40ac415f9e06062c25981a5148a03e400c81cf0209018e40780630072057a0e7ca0b0145018e407876f00c50736ab480288393582405141718276048c0b889630131063e0c7817d03160dd407e41a5834a598c0be41a5934a048c0528a452b2205c422d813b0132056c20f81a4838741a47d282072069070633686b2837f1a2c12b41b983721b8c74a89ae837b519436941bba02a3d0c103904483731b8c0dc853d0a5e3e120dccf7d0a6e457a0dac66f0d650216105865d010906be30581b8835b00e44d5419f901a49e20c8c68b272d0496247949682430484406812482430484574953f024904860c8812106f630920c8d22d183d0486139812480eb17c434489d112b10156a5988f2800f08f400340198356068a005c1ab001606bc0ad400b8032064402a80a5087a067c00e9471001602d202ac0190726015200ec37d031500660c891d9032206b400c8123027601d40be841b02c206d400e809d01320ac4b0480e910c612dc09089972396198c13141b5835a0064091813b02d606ce1e18098832306440d68191084e02940c641af81f210cc052813c835b02940be41ab887e10e409d80a5009610fc0be41a98666200a0d3c47528f5069610282432c4d0006000962e834700040d1419f8002595a0ccc0011749064e000965283230004b0a418f80023aba0c6c00116b9062e0008b46830f0004686417d80022d9a0bcc00116e905ce0008d9082e300046c7416f800232da0b6c00117ed05ae0008dac82c700046074161800232aa0aec0011621056e0008bf082af00046d34153800236820a7c0011a3505060008b52827b00045ef413b800235fa09cc001172104de0008b36826b00046924133800234ba098c0011a7904be0008cde825b00046654129800233b2092c001185d048e0008c548233000462e41158002318a088c0011889043e0008c66820b000457d4103800233ea07fc001183903f60008b2481f3000457140f7800235a207ac001187903a60008d5e81cf) (ReplayFast.packedGroup 6 0x9b40258013027a02b401783930032056c0b0813b010a587c0b54085838e4c0c04240ad8096007a017c04b005e004c09180b9018a058c00980a5022200bc0918231115e20a405640c5805e24ac0098123029202e61bd80f48043008400940ada7021ef4aae810e805f03f401794a707160482051c1af122d007e00f8012813b0e4c0b04077a16e429c0c590c680cf01dc033408f9faa3f4c0c68f188117023c0ab407d800647e486c40178042005c52980f88043007c0a6807502ce00841c98159013204ec1e181f48043053403a81670726048a004c07d0ca205340108075019601f4328814d0c9e0024010836b072606cc0914021829a01f432780090ca2005c0a6819313c60e2c098812100420f0c0a7407d800e01f400b814d00ea022c051838b01f212ec0a7813108ae29640908963026a02740f49360813b028c15880f88117194c03ec00712e205343268009000e04042268229102249d4a0694d300fa1ca476095e508f21aa42e0835a801300244f24079a2d6460c0c68f98804f431c01690a6804b03c40454007804a001c04e8455004e02b4057828b1cee269c08a4027804e193403c80b3004a027422a880d100e02e4401847b015e1c84a258e1881673b044884079804a027422a802702da1934003814d1cee01e4095409d829a009c326836b02da009400380b3013a031403cc0cf029a5afcb6380791dce277203cc14d2d7e5b1ca59940700f103160038025004e05b40a6864d06d602cc05680c50e8a3b04264880d100d0316013816d029a19341b5951d016502b622782b12b4602b439187210d7502ce1c980b2813b0e4c0a680270c9a0dac0b6809d01670dfc09f8d430786050a04ec9cb004f0094022801f004e0312045cf3d1e8a062c79f404587160e4c0994025804a0574022407d829a5afcb6386b70d1248b4abf4045808a05b43268025000e027403e808b1e9101f603e809d029a0dac1c98ce929e6305a04ec39100fa1ecc075407d8726336a022c14d001601d40b38025000e01147a4909f0116089c081812f2cb203fa022c09d071a040c3d9812e804b0534012818f00fa01d418d8193094e1fa4b01402581e6129c41a80b2800f001c0598025000e272c0794025800e01f40a6818f094e13240224007800e009410f80c50fa2059400f40c5829a01d40b3809787260562012c653000f02ac04f8229043e08940a6864d02da0dac00381090d521abc0a3814b012e009413a8fc9022658dc06690c30da619e2012c097029a062c0af8151004a3f0c82381132c6e1884066888d000500960a882cd029a4f0418380251f6640ec81c8117064e5cfa012c17f0c42000c40f8025213641fcbb8906c804b054483e802520325dc4805402582f605340128e0f018a047c43b9625110638247dc415f83160b347e88fcf1fb63f8c9e083071fb23f5c9f191d51c1d052e2f88108828f027c00381090d520534326836b02da02ac10f85f1029a025c43e8fdd207e05447de81132c6e033433c81bd2a621f4a084c007029a19340b680ab013e49f408493a9278d042697e8346800f193404f8101131e001a067c6af2459001e0a6967d000e052c067858902120534095868b0f525972084c14d02961624003967d08e6555435486af0cf2183c3d0950282030424080814d04da04ac265854882870dfc61a40b3829a0e4c0594101821209b40a189790201050eb43810984da042400b801f8726007a084c26d01470dfc05140f387220e2c1c98cc081e303c4855818d217503c60d2802d214903ae1c9839119d10246389809081a317cc00940a992521052048c99b012102560258600811f00d41c98012810f00d404340798a56023a011c079194e008c641968702dd008e0118b0d06e201e4653816f09ba324203cc02307262c32011c0791906008c03c8c8302de48b44088389194d01e60b79687194e5454079403980722d84a5f80128073004c01c814700f212a425184a715e22d2c1ce8b2c80f31a0c0098039028e18140e580950e12132c5aa8b071ec22394aaa88dd0bea0074309403981d6004c406927901a22bc403c95230f2e02a437f84c901e22d8401c81090f3e26ac0954109901a00e493c883f0d16200c241815f2506116c2e0975f0c96512c0bc8141228d03c64a3801281a3004c406927916aa1a2c0788907165a125435a94dd01a22b641f38b0681e3004c406927901d61a2c5b086b500261a2c326864b034602a4443801d032a4244527900e81d7004c406868b0fe205744e387f516962bc423984a7100e2cb4075836b24f203c45aa814316c103ae009868b101a1fd42538b2d08e6201c4e38af102ba2d2c3f88547021203ac5aa83ed16c1072e3d687b302ba2d2a0c1c5f51c8904b660280e11949037606e90d2825342a40d890c481bb42e40c590a8805300a41148e04816702cc58d8379167902ce1c8837f19a100a611481cb0892113406e80b3025a004c014838d027500a60e58449089a037405980290306048c09481b306d504a611481288307037405980130452072c224844d071a04b6014812f01fe04a41b583c3020504a628e818281bb072c226804b002603740948387025a063c25384c1008903760e58449089a012c01482290446073c09d812301ba02620e7c04b071a004a0e5c1cb027a11620e5c04b039300ac00940918a5a)))) (q (q (ReplayFast.packedGroup 6 0x554018907d0d5e034404a4031807e055402b8033008a0b34bb9803110ee0814441803f000e002417f82cd0006423c357803c80071b1c36587e700c21c741f188810005011600380090f16171486b403f8012001c01f85c70f16214201fc5c70dee3f92019c00700121bec37b90ad0f161714857403180623874b9e400780661bec00480070fde002437b86f90e8603bc025849d0077129c02280128067001c18486fb1efe458437b86fb000e45e400386fd0df643f437b86fb0dfa00240038033059a00c4b9e88771106388c4fe8ff50b9245ea019c2ff06120b3488f8f6321e200c4b9e887710fe4a6441c912505fe445c1848f6322360174166878b22421fec2e491231fde1c6ca57851b040a187c7e5400780120bfc37e86f70e860b3401d818d006600fc00390f322525dcc43f88390f1644ac89686af007a172410294af1fe1001e01f87430076063400486fd0dee0b3402480070d5e465c711888524960192003c03b00b600fc0198743059a019c419803d040a115c003808c80cf00fc01d8743031a1bf437b86f9059a492c0339193220200f40938227204d019ebb9878b2205012601f803b00661d0c0c680090dfa0b342e48049110a2224925883900ce1abc03c977300d23fb203cc03f007600cc3a1818d0dee0b347fc8069807a0814a57406780761d0c0c686fd0dee0b34032d1072ee64652024c0090b921bdc37c804927a601660c980fc809300fc01d8743031a002416686af0ff60124032871d120a3f54110803c80933fec0aa80fc807f1d0c01d818d00120bfc18486fd0dee0b3407a912721fe5dcc43b88831c46462c8c785c91fee1f9c38e87fb231900ee00482ff06121bf437b82cd00763d4c7b28f8700f65dca01ec7430cb500ee01d82ff06121d0c01f803d1ed2089c32d830905fe00243578f6e807f00ec00483090dfa1d0c43b803f1eaa089c03c865a807f002418486f70e861b9c166803f07aa5dcc143942f064e3e7c1d68f15044e196c02485f90be227a201ec2cd0e860c2400486fb11064ce41f1871f0fce01a49939299011e016430f86572ed23c8201dc00905fe0c2437e86f70df21d0c1668067007a00ec0888f8b1eda3e9cb9e9771258621dc7918883264e17247d440679e563ca47938f2f00d200fcb9e977110ee3c5c44193270b923cc201dc00905fe0c2437e86fb0e860b34308808300ce081422780e7011e3da47a78221007605ec79940e780120c2437e8743059a21dc45b812706ee3d542c581010c021aa435792bc811f1c7c034888325324ce499387e700b2187c760808f0b923e847d5822107d63cd2047cf211e4a08841f5808e8107002417f83090dfa1bdc1668f531eca3e1c093807b90ee220c3c58f890b923c7c3f3871d1f1a1fec7c740678c2200f400482ff06121bf437382cd00ce13ec45b88bf1106209c0938f4f00d21c7c3f393271e3a17247ad40678e8600242c581010c02019c00483090dfa3d5403cc6af1ebd019e2c580090e86040430082ff06121bf437b82cd024e21dc441929900ce03d47b4832b00d24c9cbb4812880cf002417f83090e861abc32b861f1ede0166034877880130b343a186fb02120c2417f86fd20e6002407986f7022a5cf443b88832532045c7bc911922b6016c99c83e301fe187c76087c500f1002604180670dfa042483982ff06121bec37b86f90e861b9c987805922ce3de488c91692046417c19586f50f4645ac00486330cad0166041850d00ce1bf408490730dee1be43a186c7059a039c02c91a900f604ac815405982120bfc041930f01ce016403386fd06121bec07990730df21d0c37382cd2e7a0cac43f8839117a04bc0468205023613ec32b86330262184408f4131a042401c37a902c8237040408d801280b3016c02c905a825f002404481a281cf020c03386fd02120c2483986f70df23e547cb8f2d06560ee430886f30202046c073801281071bf408483090df603cc83982ff0dee1d0c1668f91010644bc8ce973d10ee220c711919f0ba23ffc3f3871d23461fec0664083a2c63e440c6917c80cf089c03386fd021241cc16683090df603cc3a186f7022a5cf443b92990346020c32b4115822a459a041c61f05fe0c2408486fb0e86020c7c08f6700d203fa041c61f0e86042418486fb05fe020c07f90b680cf04243a1812f0df61bdca9080670212397a097c2270cb61aac8684067844e042417f874300ce04bc1a78365061205d4b63801302362d02097c5b70cad04ae3088207041903be02580ef0c0104a67908f691eaa5cfc7c14123a8ce195a08dc1010b161bec37b88f1037e046a08fc20720c5045e3a181090612044a080c6f90dee04040254115a30206347ca41139e82063485b40f581ea3e7a088d105031a3d72087cf3d03424292084c743037603f4081c6f70df2040640693d281ff146c38f8f67031a4462075c02f0d5e0372013c0eb004e3cf40d88f44804f05f485581b9004d02a620b80a881f33d3485a818d218503d60c6918881e741ccb8a803f1ef103c60d28f4081d7009c7a0407ba33a460403d9060819f46bc0be91a4819b45cc8d281b91f45032e86881b91e99031685a90d1030e430a05cd0b521c206c486840ada90621f40bb4085a1ba1ab403bc12921a500be03b802f2156061c85d402f8362064485240218032012c0104019815a) (q (ReplayFast.packedGroup 6 0x15ac391803b0e9100fe9538079001d006e08b80b70166113c05480b3016e00fc00d844f045e0374a2d874e8167006c559836b016e016c010887d023202cc20b80dc8233018440185c50309006e05b801b0232171420b8802823302dc00d8109013f0464007401b816e027c00d80c4821300cc0188802813f027c05b8927023900be004874d28c600bc03f872b02110486002872501f1046603280da814f015c84a93bb082e19d486340098012045401340258022029c012410b90fa0372082c11921a503d601a89e481e31f5c5784011802203c2004c0f5001103ee03d836b043e066a051c031019101560358581004216ec02a80fb12ea4b9200dc0a301b5004608281a102fa42ea006c02100360fcca85810b002200340de40f1a16e03c4863411f9efe05f48bb411da1a243840d8817d216a1f647a640519da2014208dc58103fe0322088d733018d043e0108016821716a46e74109a73a005a082cf4503223cfa056c109015a04140d08fa48213469c8c281a51f3504160c880ac81eb043c0c381b91e7d0146025926b00a216bc2d1946b0cf21b2c07a818100f6183a07ac05103022464b7b40f3a3aa049a077c06511b1024e032937b24d6024a026c62d01ed006e00d80f7009a142436586c7139e183a06dc56310f902b68c8817d1f1d0216042810701de02b2042c085020e045408440a180de442a04dd0172022062c807408d9f4646bc01691728103430c040818b034a3dfa040cfa5031a45da03bc02b0215002e040878d02fa070a003c00700ae0252003cdcf0016001400387250211002e6e7808d0016171c03b400b8fd2023401a80131b9e002c07a80f30142044420b863f0136175a005cdcf0016036c869802d1e85036e04685bf1cc204143f480711b86036a046cdcf01b90216042808c800f0014392949f000d01f6122928e800f015c03e8171000d01f602b87e90dee244403e41199e86069485c41118222468c3ea919a822f01ec04741158e4a0012089c04700e2153405e4111a34246b40d89170821b001401986a6821342a485c8187218900064208000800f001c0004105aec60002075c0eb00010216042800082074f4400041018306000207fc119000102fe05f800080ab015400040fdaa06000207bd37f000103d60e0800081e706d400040efa5b60002076d747000103a6076800081cf263c00040d7902e000206ac83f0001034641a800081930a3400040c785a60002052c9c70001028eaca8000813b17fc0004099ae4a000204bcdcb00010256aaa8000811f3814000408d87c20002045d2f70001020e921800080f7193400040798ca2000203ac80d000101a6408800080cf17d400040658be20002030c6b90001016e35a800080b31ac400040578d5e0002029c6ab0001012e354800080931a34000402b8d160002010c6890001007eaa280008037256400040178d6e0002009c1bb02820052005c7ef000100163a680030e89000607e8017034600ac000814d2aa60082000c14d0056002c0a682050056000400f823b014a051400989e3000a21748e5839302c249047158b6d01d20474255801b0f0e12a4349817301aa121a002c14d028a004c4f181890422071c015809d00034cc40098001040a473475980051255007e015814d0041004e0a681c9040a06ac0a680530042004c052810480270534052801308b600843488e532aa6566c051401baaa61a4c11d801a8027008400980a502ce482caa9959b0d2612a411d800b08b6022c2f390950c020f3481e8199035e147433c86490b4e54bc2ae801e8043008404b8012808b026401a8b63094e20d409f403f8e9a113c0018037806604343a240338e9a000c4884015802a00cc5b04015802a01245a784c502a5005601f8af500922d3c0228b0b00262d64213861d006e20340ae921f0f6e06b400a40498066012457a803f16c101260098b710786258c01b819f16b10116009804529a22d82022c4cb00260e242a48b30807f004c3cb84c906fa2d0200cd5fd26e100561c48015101a004a00ac033165a006401b801502422ccc01f8ad1024a49e459581c512c62bfc01e8b28807f004c34594dc802b00cc5968013018e2b4400c8037007e004c3458015087e004c34586b72aa212a46ff8dc916662cc400e95a7228100fe6ff95230dfe004c11d868b0f7651b4941803f0b4a1dca01fc9a30025006600c8033165900ee001874c803300645948013094600ec3848b2a80770064594803b15fe00f6265815280771f1421384cd00260f7434c8121018e2b441a185b48033006401d8ad08033122c0098019007a00fc59584a90192415c57f403f895a035a01ec019113e21ccb8489a515fd00ee0198013018e0062019c2730025006609083c31665005632596e0800326948ec801923b2598c03a9593036e0004ac8801480631d3494580038006016437b86f927a5000e081880f00061bdc37c8743009600ec077400380060424407804b00164252004c113214d001e7a18817031a42e2001c6f7061200fc001800702aa3d1a003c003007e001c00482ff0dee17140188351069a44e2018c009000e171c17f85c506ca00cc3a18031020200745a140318062372c2fc8b408063004c2f980f6800700fc019800705fe0c2437e82cd008a00c479b8f392ee647540014031808a00fc00486fd0e86) (ReplayFast.packedGroup 5 0x8400980c10612000c18380430076154cb9980a10036030c85190b52186423c7f5907d2e7e00dc1c582d08077002c00f81a30042002c00d905100c2031405c8071260e4dc4016d0a30412407a010c021020e006c08a80b88043041c062801b8016006c04e887c8037002c00d803b00160084016804701821bc405d973300de0104184803f0096043c935403f8016011c3788705007e141a025c04b220e40a48968ffd233201348c8404b80960644801902f226646ac839804d81e6380a025d1b7200a44dc8869035024e1c7ca1a40418016011c05d806f018200ec2b2830c807f04440054027804e0c0c060403b80164934023803b0de2044201dc01b001500b602382cd0226030495c800902050086005804700ca1412005c0210012002c01d802d02424382016c0210016012c0048737005a02046ed8122805b00b406b403b80a2068c06990508017008401d8737015a3d340048737005a05f48b68ef1007e0024005403f809a195a01dc03b1f4a043c93380cb1efd00ee868803b007e06e485a403f821e499a01dc1b90042002408f803b0017068c935800a8077008400486571e16013405640218076033401080cf1f45008602c802124cd00ee01d808d235e00fc7d181a50126463a01fc0ef01c500ee01f8085021a279401d8033236900fe08a918e80771884833402f832e06745bd4029abfa4dba013c21d003d004e10b801e80230024047400d80ea0422004c079001a00c408a80c924ce00a4004805701f10036006801100f6171402b802e8023003402b802900f200ec7a6400d802601e4014807b0022009c45a800d1cbe05f46de401380f200a403d90c7006a004c7328011001a009a014c21f005100be9558057009616fc2e2802e807743840d290c2805f200c0b4897e803f007c014802b0131007e01781170052007c00d800700e24ea44938788805f00bc019803500522acc323818506d500be00d8029003e03940754029806a2acc0e6801b00ae01e403d9331005e00a406d80470fb204dca3480c701924ae402a806b29460362017c05700f201ec5598031277600cc08d801301f500a603c801b01d601e403d80352662006c03f8071275200a405593570076004c017403b80f2014c02b8097250a03dc07f92e4805f006c114807900f6029a014c07100f201ec01a801b045202f402080830026029a00dd22d006a00fc01093311566006c08b836b005e018401485c5030a00ec080810a8053045c00d9331007e00bc0308029045e019caa3946300e25252017c02100f2012c06d802e807f006c08b805b0116005ca2c809f10064aac9cc8ec1007d027e2e2809e8077))) (q (q (ReplayFast.packedGroup 4 0x39c559804c803305e402590c68013002400a801f00310036025800d1f91007e034817900370424870401980ea48b4020400d807e3efa004c025156600542538021048601d404a800d003603f43b4876f00b6023c00f80090816068c0228019032a026a02dc0d500ea00ac2e285bf035100fe0d1804700ae3f047a1803f12c9016602b9014809b00840264035822a028a014c0350051015601a80b080a700d403e4019806a0062005c12d0015014601a81d4809b050c005404b8376002a023c0890015010e01a9474808302bc005403f806a595201dd6c7001500e601a80c0806f037c005402d81c2002a013c5e7001500861c9800a803b0dfc005cab3006a002c010401580ce0252005c035002a017c2538015099a03440054015806a009400a809500ea023c03b80d7003a13cc2b485670a9e3d3487090c30e7a0174048402580ca0252010c03916c5007e0128104803700ac53a4013806a2acc0e6400f806a018c0788014801700d409f8b4306fa2d8a001c013000600ec010801b0016414410280c1003e009c17e820501820b3400785c500e22594870908f20fa43a43878fc8803f0814001803b0042006c005801f0086154c007401f805a4142001c021001641440018013040a0304184802c8027002c00f81a28007002c00981a30016) (ReplayFast.packedGroup 3 0x11c0098019040a001402380350072090c0288019060e000c1218007001a0d040074003848600640068003001d0016074801901d2001408a80310169001600480e9008e0014121820500460654005804b0025002e004805100523ebc010800a801f090c0168037010e003a009c01f1e99001605f80128007001439380330e9a000c7a6805300aa01b409c83070986104402181a6802700d400c40098012006c01f95530082019c30f801304b601149758e0700e600ea022c1c700ea4142020c04901da03d201fc0090026068a00fcf4100ae3d0a00cc1790032438200dc17900ea006a00cc17921a6015c00c40098012)) (q (ReplayFast.packedGroup 1 0xc10280010046001460481b71802009c017901300b2407a002c23b004a00ac03a80a52a46563ca3694991356013c94188030b82005a001c0150096) (ReplayFast.packedGroup 0 0x1103462acc00084a3007a03440108009003a3232000c009004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40737 : (runProg 6 (evenMask 217) (s40737,get4 s40737 0) p40737).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h44 h56 h60 h64 h80 h103 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s40737 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3255 127),Z7148,(R u1 Z3 1)⟩,⟨Z563,Z4271,Z563,Z563⟩,⟨Z1396,Z5060,Z1396,Z1396⟩,⟨(R Z2082 u120 120),Z6106,(R Z2082 u120 120),(R Z2082 u120 120)⟩⟩,⟨⟨Z141,Z3496,(R (R Z7413 u16 16) u80 80),Z141⟩,⟨Z904,Z4471,Z904,Z904⟩,⟨(R u93 Z1493 93),Z5213,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),Z6386,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z286,Z3764,Z7534,Z286⟩,⟨Z1025,Z4770,Z1025,Z1025⟩,⟨Z1757,Z5419,Z1757,Z1757⟩,⟨(R u113 Z2554 113),(R (R Z6651 u44 44) u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4075,Z7771,(R u65 Z441 65)⟩,⟨(R u24 Z1212 24),Z4907,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5608,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u127 (R u103 Z2830 103) 127),Z6848,(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3325,Z7219,(R u65 Z29 65)⟩,⟨Z601,Z4321,Z601,Z601⟩,⟨(R u60 Z1417 60),Z5089,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2209,Z6190,Z2209,Z2209⟩⟩,⟨⟨Z176,Z3579,(R (R Z7442 u16 16) u80 80),Z176⟩,⟨Z932,Z4529,Z932,Z932⟩,⟨(R u93 Z1532 93),Z5253,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6518,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z308,Z3860,Z7593,Z308⟩,⟨(R u93 Z1082 93),(R Z4792 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1798 103),(R Z5447 u106 106),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2602 113),(R Z6741 u44 44),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z483,Z4130,(R Z7800 u44 44),Z483⟩,⟨(R u93 Z1286 93),(R Z4930 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1950,Z5712,Z1950,Z1950⟩,⟨(R u113 Z2927 113),(R Z6865 u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3375,(R (R Z7298 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4350,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1433 60),Z5117,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R Z2236 u111 111),Z6262,(R Z2236 u111 111),(R Z2236 u111 111)⟩⟩,⟨⟨Z192,Z3642,(R (R Z7459 u16 16) u80 80),Z192⟩,⟨Z982,(R Z4651 u106 106),Z982,Z982⟩,⟨(R u93 Z1590 93),Z5316,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2498 49),(R Z6566 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3989,(R Z7696 u64 64),(R u103 Z342 103)⟩,⟨(R Z1144 u88 88),Z4817,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1837,Z5509,Z1837,Z1837⟩,⟨Z2664,(R (R Z6785 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨Z513,Z4167,Z513,Z513⟩,⟨Z1335,Z4957,Z1335,Z1335⟩,⟨(R u103 Z2006 103),Z5974,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u60 Z3007 60),(R (R (R Z6939 u16 16) u44 44) u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3434,Z7372,(R u1 Z100 1)⟩,⟨(R Z747 u16 16),Z4399,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1468 29),Z5159,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2299 45),(R (R (R Z6322 u16 16) u44 44) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z262,Z3715,(R (R (R Z7478 u16 16) u64 64) u80 80),Z262⟩,⟨Z999,Z4745,Z999,Z999⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5352,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),(R Z6599 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u24 Z372 24),Z4016,(R Z7740 u64 64),(R u24 Z372 24)⟩,⟨(R Z1195 u88 88),Z4850,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1858,Z5542,Z1858,Z1858⟩,⟨(R u56 Z2746 56),Z6807,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z544,Z4214,Z544,Z544⟩,⟨Z1359,Z4991,Z1359,Z1359⟩,⟨(R u56 Z2042 56),Z6038,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R (R Z7075 u16 16) u44 44) u80 80),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R (R Z7188 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z568,Z4280,Z568,Z568⟩,⟨Z1403,Z5064,Z1403,Z1403⟩,⟨(R u109 Z2121 109),Z6126,(R u109 Z2121 109),(R u109 Z2121 109)⟩⟩,⟨⟨Z159,Z3505,(R (R Z7419 u16 16) u80 80),Z159⟩,⟨Z908,Z4495,Z908,Z908⟩,⟨Z1500,Z5222,Z1500,Z1500⟩,⟨(R u109 Z2357 109),Z6414,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z290,Z3811,(R Z7546 u44 44),Z290⟩,⟨Z1035,Z4774,Z1035,Z1035⟩,⟨(R Z1762 u106 106),(R Z5424 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2558 113),Z6666,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z459,Z4082,(R Z7777 u44 44),Z459⟩,⟨(R u56 (R u24 Z1216 24) 56),Z4911,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5654,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u56 Z2841 56),Z6852,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3333,(R Z7264 u64 64),(R u65 Z34 65)⟩,⟨Z611,Z4327,Z611,Z611⟩,⟨Z1421,Z5093,Z1421,Z1421⟩,⟨(R Z2213 u44 44),(R Z6206 u44 44),(R Z2213 u44 44),(R Z2213 u44 44)⟩⟩,⟨⟨Z180,Z3613,(R (R (R Z7446 u16 16) u44 44) u80 80),Z180⟩,⟨Z941,Z4536,Z941,Z941⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5262,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2472,(R Z6541 u44 44),Z2472,Z2472⟩⟩,⟨⟨(R Z323 u39 39),Z3868,Z7600,(R Z323 u39 39)⟩,⟨(R u24 Z1107 24),Z4800,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 Z1809 103),Z5455,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2612 113),Z6751,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z491,Z4135,Z7809,Z491⟩,⟨(R u93 Z1299 93),Z4938,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1956,(R Z5732 u106 106),Z1956,Z1956⟩,⟨(R u113 Z2939 113),Z6878,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3385,(R (R Z7302 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z694 u16 16),Z4371,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1442,Z5129,Z1442,Z1442⟩,⟨(R Z2241 u111 111),(R Z6291 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨(R u65 Z221 65),Z3649,(R (R Z7463 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z986,Z4676,Z986,Z986⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5321,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2507 113),(R Z6574 u44 44),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3994,Z7710,(R u103 Z346 103)⟩,⟨Z1148,Z4826,Z1148,Z1148⟩,⟨Z1846,Z5515,Z1846,Z1846⟩,⟨(R Z2677 u120 120),(R (R Z6790 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z521,Z4192,Z521,Z521⟩,⟨Z1343,Z4966,Z1343,Z1343⟩,⟨(R u103 Z2013 103),Z5994,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u127 Z3037 127),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3455,(R Z7387 u64 64),(R u1 Z104 1)⟩,⟨(R (R Z772 u80 80) u111 111),Z4404,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u29 Z1473 29),Z5193,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2306 45),(R (R Z6331 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z266,Z3722,(R (R (R Z7485 u16 16) u64 64) u80 80),Z266⟩,⟨Z1003,Z4753,Z1003,Z1003⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5366 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),Z6610,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z386,Z4028,Z7745,Z386⟩,⟨(R Z1199 u88 88),Z4859,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1862,Z5554,Z1862,Z1862⟩,⟨(R u126 Z2769 126),(R Z6811 u44 44),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z548,Z4220,Z548,Z548⟩,⟨Z1370,Z5002,Z1370,Z1370⟩,⟨(R u56 Z2047 56),Z6050,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3195 126),(R (R Z7080 u16 16) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3300 127),(R (R Z7193 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R (R Z588 u16 16) u44 44),Z4295,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1408,Z5073,Z1408,Z1408⟩,⟨Z2156,(R Z6142 u44 44),Z2156,Z2156⟩⟩,⟨⟨Z164,Z3564,(R (R Z7434 u16 16) u80 80),Z164⟩,⟨Z923,Z4516,Z923,Z923⟩,⟨(R u29 Z1505 29),(R Z5228 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2364 109),Z6430,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z294,Z3829,(R Z7581 u44 44),Z294⟩,⟨Z1039,Z4779,Z1039,Z1039⟩,⟨Z1774,Z5432,Z1774,Z1774⟩,⟨(R u49 Z2577 49),Z6690,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z469,(R Z4095 u106 106),(R Z7786 u64 64),Z469⟩,⟨(R u56 (R u24 Z1220 24) 56),Z4916,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z1936,Z5667,Z1936,Z1936⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z6856 u44 44),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3351,(R (R Z7277 u44 44) u64 64),(R u1 Z38 1)⟩,⟨Z615,Z4332,Z615,Z615⟩,⟨Z1425,Z5102,Z1425,Z1425⟩,⟨Z2219,(R Z6229 u64 64),Z2219,Z2219⟩⟩,⟨⟨Z184,Z3618,(R (R Z7450 u16 16) u80 80),Z184⟩,⟨Z967,Z4568,Z967,Z967⟩,⟨(R u29 Z1556 29),(R Z5278 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2482 u111 111),Z6547,(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨Z331,Z3975,Z7608,Z331⟩,⟨Z1127,Z4804,Z1127,Z1127⟩,⟨Z1821,Z5464,Z1821,Z1821⟩,⟨(R u113 Z2616 113),Z6760,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z502,Z4143,(R Z7824 u44 44),Z502⟩,⟨Z1319,Z4942,Z1319,Z1319⟩,⟨Z1966,(R Z5796 u106 106),Z1966,Z1966⟩,⟨(R u60 Z2961 60),(R Z6916 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3418,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z70 65)⟩,⟨Z715,Z4379,Z715,Z715⟩,⟨Z1450,(R Z5141 u106 106),Z1450,Z1450⟩,⟨Z2286,(R (R Z6299 u16 16) u80 80),Z2286,Z2286⟩⟩,⟨⟨(R u65 Z233 65),Z3671,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z233 65)⟩,⟨Z991,Z4736,Z991,Z991⟩,⟨(R (R Z1653 u80 80) u88 88),Z5329,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),Z6582,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u24 Z356 24),Z4005,(R Z7716 u44 44),(R u24 Z356 24)⟩,⟨(R u24 Z1158 24),(R Z4831 u106 106),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1850,(R Z5525 u106 106),Z1850,Z1850⟩,⟨Z2681,Z6795,Z2681,Z2681⟩⟩,⟨⟨Z530,Z4200,Z530,Z530⟩,⟨Z1348,(R Z4972 u106 106),Z1348,Z1348⟩,⟨(R u103 Z2022 103),Z6006,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u127 Z3044 127),(R (R Z7053 u16 16) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3463,(R (R Z7402 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4431,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1483 29),Z5197,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2317 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z275,Z3737,Z7491,Z275⟩,⟨(R u24 Z1007 24),Z4757,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1729,Z5376,Z1729,Z1729⟩,⟨(R u49 Z2530 49),(R Z6626 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z402 u88 88),Z4055,(R Z7751 u44 44),(R Z402 u88 88)⟩,⟨(R u24 Z1204 24),(R Z4869 u106 106),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1866,Z5588,Z1866,Z1866⟩,⟨(R u126 Z2780 126),Z6831,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z555,Z4235,Z555,Z555⟩,⟨Z1384,Z5007,Z1384,Z1384⟩,⟨(R u103 Z2058 103),Z6070,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u126 (R Z3205 u125 125) 126),Z7098,(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3319,(R (R Z7197 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z594,Z4315,Z594,Z594⟩,⟨Z1412,Z5079,Z1412,Z1412⟩,⟨(R Z2160 u44 44),Z6158,(R Z2160 u44 44),(R Z2160 u44 44)⟩⟩,⟨⟨Z172,Z3572,(R (R Z7438 u16 16) u80 80),Z172⟩,⟨Z928,Z4520,Z928,Z928⟩,⟨(R u93 Z1528 93),Z5238,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),Z6498,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z298,Z3855,Z7589,Z298⟩,⟨(R u29 Z1057 29),Z4787,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1789,Z5437,Z1789,Z1789⟩,⟨(R u49 Z2588 49),Z6732,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z476,Z4123,(R Z7795 u64 64),Z476⟩,⟨(R u29 Z1255 29),Z4925,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1946,Z5693,Z1946,Z1946⟩,⟨(R (R u56 Z2861 56) u64 64),Z6861,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3357,(R (R Z7293 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4343 u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1429 60),(R Z5108 u106 106),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2229,Z6242,Z2229,Z2229⟩⟩,⟨⟨Z188,Z3633,(R (R (R Z7454 u16 16) u44 44) u80 80),Z188⟩,⟨Z971,Z4599,Z971,Z971⟩,⟨(R u93 Z1580 93),Z5298,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2486 u80 80) u111 111),Z6559,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨(R u103 Z335 103),Z3983,Z7623,(R u103 Z335 103)⟩,⟨Z1140,Z4813,Z1140,Z1140⟩,⟨Z1828,Z5475,Z1828,Z1828⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z6780 u16 16) u80 80),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R Z509 u106 106),Z4152,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1327,Z4952,Z1327,Z1327⟩,⟨Z1972,Z5958,Z1972,Z1972⟩,⟨(R u126 Z2990 126),(R (R Z6933 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3428,Z7318,(R u1 Z90 1)⟩,⟨Z722,Z4384,Z722,Z722⟩,⟨(R Z1461 u124 124),(R Z5150 u106 106),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R Z2293 u124 124),(R (R Z6311 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z255,Z3679,(R (R (R Z7471 u16 16) u44 44) u80 80),Z255⟩,⟨(R u24 Z995 24),Z4740,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5335,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),Z6591,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u24 Z363 24),Z4010,Z7724,(R u24 Z363 24)⟩,⟨Z1190,Z4840,Z1190,Z1190⟩,⟨Z1854,Z5533,Z1854,Z1854⟩,⟨(R u113 Z2720 113),Z6801,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z539,Z4209,Z539,Z539⟩,⟨Z1355,Z4980,Z1355,Z1355⟩,⟨(R (R u103 Z2028 103) u111 111),Z6022,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u60 Z3061 60),(R (R Z7069 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3489,(R (R Z7408 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4447,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1487 93),Z5209,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6366,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z282,Z3760,(R Z7515 u44 44),Z282⟩,⟨Z1018,Z4762,Z1018,Z1018⟩,⟨Z1736,Z5385,Z1736,Z1736⟩,⟨(R u113 Z2550 113),(R Z6639 u44 44),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z406,Z4064,(R Z7762 u64 64),Z406⟩,⟨(R u56 (R u24 Z1208 24) 56),Z4889,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z1870,Z5599,Z1870,Z1870⟩,⟨(R (R Z2813 u39 39) u63 63),Z6840,(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z559,Z4258,Z559,Z559⟩,⟨Z1390,Z5042,Z1390,Z1390⟩,⟨(R u103 Z2065 103),Z6086,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u126 (R Z3209 u125 125) 126),Z7140,(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R Z7151 u64 64),(R u1 Z4 1)⟩,⟨Z564,Z4274,Z564,Z564⟩,⟨Z1400,Z5061,Z1400,Z1400⟩,⟨Z2083,(R (R Z6110 u16 16) u80 80),Z2083,Z2083⟩⟩,⟨⟨Z150,Z3498,(R (R Z7415 u16 16) u80 80),Z150⟩,⟨Z905,Z4474,Z905,Z905⟩,⟨(R u93 Z1494 93),(R Z5215 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),Z6394,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z287,Z3773,Z7535,Z287⟩,⟨Z1029,Z4771,Z1029,Z1029⟩,⟨(R Z1759 u106 106),Z5420,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2555 113),Z6654,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4076,Z7774,(R u65 Z446 65)⟩,⟨(R u24 Z1213 24),Z4908,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u109 Z1905 109),Z5619,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u127 Z2831 127),(R Z6849 u44 44),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3326,Z7249,(R u65 Z30 65)⟩,⟨Z605,Z4324,Z605,Z605⟩,⟨Z1418,Z5090,Z1418,Z1418⟩,⟨(R Z2210 u44 44),Z6194,(R Z2210 u44 44),(R Z2210 u44 44)⟩⟩,⟨⟨Z177,Z3582,(R (R (R Z7443 u16 16) u64 64) u80 80),Z177⟩,⟨Z933,Z4531,Z933,Z933⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5258,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6534,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z314,Z3861,Z7595,Z314⟩,⟨(R u93 Z1083 93),Z4793,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1799,Z5448,Z1799,Z1799⟩,⟨(R u113 Z2603 113),Z6745,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z484,Z4131,(R Z7801 u44 44),Z484⟩,⟨(R u93 Z1287 93),Z4931,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1951,(R Z5718 u106 106),Z1951,Z1951⟩,⟨(R u113 Z2928 113),(R (R Z6868 u44 44) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3378,(R (R Z7299 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z671,Z4351,Z671,Z671⟩,⟨Z1434,Z5118,Z1434,Z1434⟩,⟨(R Z2237 u111 111),(R Z6266 u44 44),(R Z2237 u111 111),(R Z2237 u111 111)⟩⟩,⟨⟨Z193,Z3644,(R (R (R Z7460 u16 16) u64 64) u80 80),Z193⟩,⟨Z983,(R Z4655 u106 106),Z983,Z983⟩,⟨(R u93 Z1591 93),Z5317,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2502 49),(R Z6567 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z343,Z3990,(R Z7698 u44 44),Z343⟩,⟨(R Z1145 u88 88),(R Z4819 u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1839 u44 44),Z5510,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2670,(R (R (R Z6786 u16 16) u44 44) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z516,Z4171,Z516,Z516⟩,⟨Z1336,(R Z4959 u106 106),Z1336,Z1336⟩,⟨(R u103 Z2007 103),Z5978,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u60 Z3008 60),(R (R Z6940 u16 16) u80 80),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3451,Z7374,(R u1 Z101 1)⟩,⟨(R Z748 u16 16),Z4400,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1469 29),Z5160,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2302 45),(R (R (R Z6323 u16 16) u44 44) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z263,Z3716,(R (R Z7481 u16 16) u80 80),Z263⟩,⟨(R u24 Z1000 24),Z4746,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5353,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2520 113),(R Z6602 u44 44),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4023 u106 106),(R Z7741 u44 44),(R Z375 u16 16)⟩,⟨(R Z1196 u88 88),(R Z4852 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1859,Z5546,Z1859,Z1859⟩,⟨(R u56 Z2750 56),Z6808,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z545,Z4215,Z545,Z545⟩,⟨Z1360,Z4993,Z1360,Z1360⟩,⟨(R u56 Z2044 56),(R (R Z6042 u16 16) u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z7076 u16 16) u80 80),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R Z7189 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z573,(R Z4286 u106 106),Z573,Z573⟩,⟨Z1404,(R Z5066 u106 106),Z1404,Z1404⟩,⟨(R u109 Z2122 109),Z6130,(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨Z160,Z3506,(R (R Z7420 u16 16) u80 80),Z160⟩,⟨Z920,Z4496,Z920,Z920⟩,⟨(R u29 Z1501 29),Z5223,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6418,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z291,Z3813,Z7553,Z291⟩,⟨(R Z1036 u88 88),Z4775,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1763 u106 106),Z5425,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2574,(R Z6670 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z460,Z4084,(R Z7778 u44 44),Z460⟩,⟨(R u56 (R u24 Z1217 24) 56),Z4912,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z1924,(R Z5656 u106 106),Z1924,Z1924⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6853,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩⟩,⟨⟨⟨Z35,Z3335,Z7267,Z35⟩,⟨(R Z612 u80 80),Z4328,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u60 Z1422 60),(R Z5095 u106 106),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R Z2214 u44 44),Z6210,(R Z2214 u44 44),(R Z2214 u44 44)⟩⟩,⟨⟨Z181,Z3614,(R (R Z7447 u16 16) u80 80),Z181⟩,⟨Z957,Z4553,Z957,Z957⟩,⟨Z1553,Z5263,Z1553,Z1553⟩,⟨Z2473,(R Z6542 u44 44),Z2473,Z2473⟩⟩,⟨⟨Z328,Z3875,Z7601,Z328⟩,⟨(R u24 Z1108 24),Z4801,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1815,(R Z5457 u106 106),Z1815,Z1815⟩,⟨(R u113 Z2613 113),Z6755,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z496,Z4136,(R Z7816 u64 64),Z496⟩,⟨Z1304,Z4939,Z1304,Z1304⟩,⟨Z1960,(R Z5733 u106 106),Z1960,Z1960⟩,⟨(R Z2942 u125 125),Z6879,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3388,(R (R Z7303 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R Z695 u16 16),Z4375,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1444,Z5133,Z1444,Z1444⟩,⟨Z2273,(R (R Z6294 u16 16) u80 80),Z2273,Z2273⟩⟩,⟨⟨(R u65 Z226 65),Z3651,(R (R Z7464 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z988,Z4733,Z988,Z988⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5322,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2508 113),(R Z6575 u44 44),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z347,Z3995,(R Z7711 u64 64),Z347⟩,⟨(R u24 Z1151 24),Z4827,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1847,Z5516,Z1847,Z1847⟩,⟨(R Z2678 u124 124),(R (R Z6791 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z522,Z4195,Z522,Z522⟩,⟨Z1344,Z4967,Z1344,Z1344⟩,⟨(R u103 Z2015 103),Z5998,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u127 Z3038 127),Z6951,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3458,(R (R Z7398 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R (R Z773 u80 80) u111 111),Z4423,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u29 Z1475 29),Z5194,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2312 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z267,Z3724,(R (R Z7486 u16 16) u80 80),Z267⟩,⟨Z1004,Z4754,Z1004,Z1004⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5367,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2526 49),Z6614,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z392,Z4031,Z7746,Z392⟩,⟨Z1200,(R Z4861 u106 106),Z1200,Z1200⟩,⟨Z1863,(R Z5567 u106 106),Z1863,Z1863⟩,⟨Z2770,Z6812,Z2770,Z2770⟩⟩,⟨⟨Z550,(R Z4227 u106 106),Z550,Z550⟩,⟨Z1380,Z5003,Z1380,Z1380⟩,⟨(R u56 Z2049 56),Z6058,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 Z3196 126),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u126 Z3306 126),(R (R Z7194 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R (R Z590 u16 16) u44 44),Z4296,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1409,Z5074,Z1409,Z1409⟩,⟨(R Z2157 u44 44),Z6146,(R Z2157 u44 44),(R Z2157 u44 44)⟩⟩,⟨⟨Z165,Z3566,(R (R Z7435 u16 16) u80 80),Z165⟩,⟨Z924,Z4517,Z924,Z924⟩,⟨(R u29 Z1506 29),Z5229,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6434,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z295,Z3830,Z7582,Z295⟩,⟨(R Z1040 u88 88),Z4784,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1786 u39 39),Z5433,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2578 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z471,Z4099,Z7788,Z471⟩,⟨(R u56 (R u24 Z1221 24) 56),Z4922,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z1937,(R Z5673 u106 106),Z1937,Z1937⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6857,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3352,Z7278,(R u1 Z39 1)⟩,⟨(R Z616 u80 80),Z4334,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u60 Z1426 60),Z5103,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2223,(R Z6231 u64 64),Z2223,Z2223⟩⟩,⟨⟨Z185,Z3619,(R (R Z7451 u16 16) u80 80),Z185⟩,⟨Z968,Z4572,Z968,Z968⟩,⟨(R u29 Z1564 29),Z5279,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2483 u80 80) u111 111),Z6550,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨Z332,Z3976,(R Z7611 u64 64),Z332⟩,⟨Z1128,(R Z4806 u106 106),Z1128,Z1128⟩,⟨Z1822,(R Z5466 u106 106),Z1822,Z1822⟩,⟨(R u113 Z2617 113),Z6766,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z506,Z4145,(R (R Z7831 u44 44) u64 64),Z506⟩,⟨Z1321,Z4943,Z1321,Z1321⟩,⟨Z1967,(R Z5797 u106 106),Z1967,Z1967⟩,⟨(R u60 Z2962 60),(R (R Z6917 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3422,Z7307,(R u65 Z71 65)⟩,⟨(R Z719 u80 80),Z4380,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1451,Z5142,Z1451,Z1451⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z6306 u16 16) u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩⟩,⟨⟨Z244,Z3672,(R (R (R Z7468 u16 16) u44 44) u80 80),Z244⟩,⟨Z992,Z4737,Z992,Z992⟩,⟨(R Z1654 u88 88),Z5330,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2512 113),Z6586,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z357,Z4006,(R (R Z7717 u44 44) u64 64),Z357⟩,⟨Z1167,Z4833,Z1167,Z1167⟩,⟨Z1851,Z5526,Z1851,Z1851⟩,⟨(R u49 Z2682 49),Z6797,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z531,Z4203,Z531,Z531⟩,⟨Z1349,Z4973,Z1349,Z1349⟩,⟨(R (R u103 Z2024 103) u111 111),Z6010,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R Z3049 u124 124),Z7058,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3465,(R (R Z7403 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4432,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1484 93),Z5198,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),Z6350,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z276,Z3756,Z7492,Z276⟩,⟨(R u24 Z1008 24),Z4758,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1730,Z5377,Z1730,Z1730⟩,⟨(R u49 Z2531 49),(R Z6630 u44 44),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4056,(R (R Z7753 u44 44) u64 64),(R (R Z403 u80 80) u88 88)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z4870,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1867,Z5589,Z1867,Z1867⟩,⟨(R Z2783 u120 120),(R Z6832 u44 44),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z556,Z4236,Z556,Z556⟩,⟨Z1385,Z5023,Z1385,Z1385⟩,⟨(R u103 Z2060 103),(R Z6074 u44 44),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u126 (R Z3206 u125 125) 126),Z7099,(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3320,(R (R Z7199 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z595,Z4316,Z595,Z595⟩,⟨Z1413,(R Z5081 u106 106),Z1413,Z1413⟩,⟨Z2161,(R (R Z6174 u16 16) u80 80),Z2161,Z2161⟩⟩,⟨⟨Z173,Z3574,(R (R Z7439 u16 16) u80 80),Z173⟩,⟨Z929,(R Z4525 u106 106),Z929,Z929⟩,⟨(R u93 Z1529 93),Z5242,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2435,Z6502,Z2435,Z2435⟩⟩,⟨⟨Z299,Z3856,(R Z7590 u44 44),Z299⟩,⟨(R u93 Z1070 93),Z4788,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1791 u39 39),Z5438,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2589 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z477,Z4124,(R Z7797 u44 44),Z477⟩,⟨(R u29 Z1266 29),Z4926,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1947,Z5708,Z1947,Z1947⟩,⟨Z2893,(R Z6862 u64 64),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3359,(R (R Z7294 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4344 u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1430,Z5109,Z1430,Z1430⟩,⟨Z2230,Z6250,Z2230,Z2230⟩⟩,⟨⟨Z189,Z3635,(R (R Z7455 u16 16) u80 80),Z189⟩,⟨Z972,Z4602,Z972,Z972⟩,⟨(R u93 Z1581 93),Z5313,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2490 49),Z6562,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3984,(R Z7690 u44 44),(R u103 Z336 103)⟩,⟨Z1141,Z4814,Z1141,Z1141⟩,⟨Z1830,Z5476,Z1830,Z1830⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z6782 u16 16) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R Z510 u106 106),Z4156,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1328,Z4953,Z1328,Z1328⟩,⟨Z1974,Z5962,Z1974,Z1974⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z6935 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3430,Z7324,(R u1 Z91 1)⟩,⟨Z724,Z4386,Z724,Z724⟩,⟨(R Z1462 u124 124),Z5151,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z6314 u16 16) u80 80),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩⟩,⟨⟨Z256,Z3707,(R (R (R Z7472 u16 16) u44 44) u80 80),Z256⟩,⟨(R u24 Z996 24),Z4741,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5341,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),Z6594,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u24 Z365 24),Z4012,Z7733,(R u24 Z365 24)⟩,⟨Z1191,(R Z4842 u106 106),Z1191,Z1191⟩,⟨Z1855,(R Z5535 u106 106),Z1855,Z1855⟩,⟨(R Z2731 u125 125),Z6802,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z541,Z4210,Z541,Z541⟩,⟨Z1356,Z4982,Z1356,Z1356⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z6026 u64 64),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u60 Z3067 60),(R (R Z7071 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3491,(R (R Z7409 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z883,Z4451,Z883,Z883⟩,⟨(R u93 Z1489 93),Z5210,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,(R Z6374 u44 44),Z2329,Z2329⟩⟩,⟨⟨Z283,Z3761,Z7516,Z283⟩,⟨Z1019,Z4763,Z1019,Z1019⟩,⟨Z1737,(R Z5398 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2551 113),(R Z6643 u44 44),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4065,(R Z7765 u64 64),(R u1 Z408 1)⟩,⟨(R u24 Z1209 24),Z4904,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1871,(R Z5601 u106 106),Z1871,Z1871⟩,⟨(R u127 (R u103 Z2827 103) 127),(R Z6841 u44 44),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨Z560,Z4263,Z560,Z560⟩,⟨Z1391,Z5057,Z1391,Z1391⟩,⟨Z2067,Z6090,Z2067,Z2067⟩,⟨(R u127 Z3242 127),Z7143,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 (R Z3259 u125 125) 127),(R Z7162 u64 64),(R u1 Z8 1)⟩,⟨Z565,Z4276,Z565,Z565⟩,⟨Z1401,Z5062,Z1401,Z1401⟩,⟨(R u45 Z2084 45),Z6114,(R u45 Z2084 45),(R u45 Z2084 45)⟩⟩,⟨⟨Z152,Z3500,(R (R (R Z7416 u16 16) u44 44) u80 80),Z152⟩,⟨Z906,(R Z4487 u106 106),Z906,Z906⟩,⟨(R u93 Z1496 93),Z5216,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2336 45),Z6406,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z288,Z3774,Z7536,Z288⟩,⟨Z1030,Z4772,Z1030,Z1030⟩,⟨(R Z1760 u106 106),Z5421,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2556 113),Z6658,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4079,(R Z7775 u64 64),(R u65 Z447 65)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z4909,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u109 Z1906 109),(R Z5633 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u103 Z2832 103),Z6850,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3327,Z7254,(R u65 Z31 65)⟩,⟨Z606,Z4325,Z606,Z606⟩,⟨Z1419,Z5091,Z1419,Z1419⟩,⟨(R Z2211 u44 44),Z6198,(R Z2211 u44 44),(R Z2211 u44 44)⟩⟩,⟨⟨Z178,Z3591,(R (R Z7444 u16 16) u80 80),Z178⟩,⟨Z934,Z4534,Z934,Z934⟩,⟨(R u93 Z1534 93),Z5259,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6535,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z317,Z3864,(R Z7596 u64 64),Z317⟩,⟨Z1091,Z4794,Z1091,Z1091⟩,⟨Z1800,Z5449,Z1800,Z1800⟩,⟨(R u113 Z2604 113),Z6746,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z486,Z4132,(R (R Z7802 u44 44) u64 64),Z486⟩,⟨(R u93 Z1292 93),Z4932,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1953,Z5719,Z1953,Z1953⟩,⟨(R u113 Z2933 113),(R Z6873 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3382,(R (R (R Z7300 u16 16) u44 44) u80 80),(R u65 Z64 65)⟩,⟨(R Z692 u16 16),Z4352,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1440,Z5122,Z1440,Z1440⟩,⟨(R Z2238 u111 111),Z6270,(R Z2238 u111 111),(R Z2238 u111 111)⟩⟩,⟨⟨Z194,Z3645,(R (R (R Z7461 u16 16) u44 44) u80 80),Z194⟩,⟨Z984,(R Z4656 u106 106),Z984,Z984⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5318,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2505 49),Z6570,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3991,(R Z7705 u44 44),(R u103 Z344 103)⟩,⟨Z1146,Z4820,Z1146,Z1146⟩,⟨(R Z1844 u44 44),Z5512,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z6787 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z518,Z4172,Z518,Z518⟩,⟨Z1341,Z4960,Z1341,Z1341⟩,⟨(R u103 Z2009 103),Z5986,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u60 Z3009 60),(R (R Z6941 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3452,(R Z7376 u64 64),(R u1 Z102 1)⟩,⟨Z750,Z4402,Z750,Z750⟩,⟨(R u29 Z1471 29),(R Z5172 u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2303 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z264,Z3718,(R (R (R Z7482 u16 16) u64 64) u80 80),Z264⟩,⟨(R u24 Z1001 24),Z4751,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5363,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6603 u44 44),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z380,(R Z4024 u106 106),Z7742,Z380⟩,⟨(R Z1197 u88 88),Z4853,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1860,(R Z5552 u106 106),Z1860,Z1860⟩,⟨(R Z2759 u62 62),Z6809,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z546,Z4216,Z546,Z546⟩,⟨Z1368,(R Z4995 u106 106),Z1368,Z1368⟩,⟨Z2045,(R (R Z6043 u16 16) u80 80),Z2045,Z2045⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7077 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 (R u126 Z3293 126) 127),(R (R Z7191 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z579,(R Z4288 u106 106),Z579,Z579⟩,⟨Z1406,Z5067,Z1406,Z1406⟩,⟨(R u109 Z2128 109),Z6134,(R u109 Z2128 109),(R u109 Z2128 109)⟩⟩,⟨⟨Z162,Z3547,(R (R Z7421 u16 16) u80 80),Z162⟩,⟨Z921,Z4513,Z921,Z921⟩,⟨(R u29 Z1502 29),Z5224,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2359 109),(R Z6422 u44 44),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z292,Z3821,(R Z7556 u64 64),Z292⟩,⟨(R Z1037 u88 88),(R Z4777 u106 106),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1765,Z5426,Z1765,Z1765⟩,⟨Z2575,Z6674,Z2575,Z2575⟩⟩,⟨⟨Z465,Z4087,(R Z7780 u44 44),Z465⟩,⟨(R u24 Z1218 24),(R Z4914 u106 106),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z1930,Z5657,Z1930,Z1930⟩,⟨(R u56 Z2846 56),Z6854,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3339,Z7270,(R u1 Z36 1)⟩,⟨(R Z613 u80 80),Z4330,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u60 Z1423 60),Z5096,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2217,Z6214,Z2217,Z2217⟩⟩,⟨⟨Z182,Z3615,(R (R Z7448 u16 16) u80 80),Z182⟩,⟨Z959,Z4556,Z959,Z959⟩,⟨(R u29 Z1554 29),Z5268,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2475,(R Z6543 u44 44),Z2475,Z2475⟩⟩,⟨⟨Z329,Z3881,(R Z7604 u64 64),Z329⟩,⟨(R u24 Z1111 24),Z4802,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1818,Z5458,Z1818,Z1818⟩,⟨(R u113 Z2614 113),Z6756,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z497,Z4139,(R Z7820 u44 44),Z497⟩,⟨Z1307,Z4940,Z1307,Z1307⟩,⟨Z1962,Z5738,Z1962,Z1962⟩,⟨Z2946,(R (R Z6886 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3395,(R (R Z7304 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z696,Z4377,Z696,Z696⟩,⟨Z1445,Z5138,Z1445,Z1445⟩,⟨Z2275,(R (R Z6295 u16 16) u80 80),Z2275,Z2275⟩⟩,⟨⟨(R u65 Z227 65),Z3654,(R (R Z7465 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z989,Z4734,Z989,Z989⟩,⟨Z1606,Z5327,Z1606,Z1606⟩,⟨(R u113 Z2509 113),Z6578,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z353,Z3996,(R Z7712 u44 44),Z353⟩,⟨(R u24 Z1154 24),Z4828,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1848,Z5521,Z1848,Z1848⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z524,Z4196,Z524,Z524⟩,⟨Z1345,Z4968,Z1345,Z1345⟩,⟨(R u103 Z2016 103),Z5999,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u127 Z3042 127),(R (R Z7021 u44 44) u64 64),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3460,(R (R Z7400 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z4425,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u29 Z1476 29),Z5195,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2314 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z268,Z3733,(R (R (R Z7488 u16 16) u64 64) u80 80),Z268⟩,⟨Z1005,Z4755,Z1005,Z1005⟩,⟨Z1712,Z5368,Z1712,Z1712⟩,⟨(R u49 Z2528 49),Z6618,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4032,(R Z7747 u64 64),(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1202 24),Z4862,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1864,Z5572,Z1864,Z1864⟩,⟨(R u126 Z2777 126),Z6815,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z551,Z4231,Z551,Z551⟩,⟨Z1382,(R Z5005 u106 106),Z1382,Z1382⟩,⟨(R u56 Z2050 56),Z6062,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u126 Z3198 126),Z7086,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R (R (R Z7195 u16 16) u44 44) u80 80),(R u65 Z23 65)⟩,⟨(R (R Z591 u16 16) u44 44),Z4313,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1410,Z5076,Z1410,Z1410⟩,⟨(R Z2158 u44 44),Z6150,(R Z2158 u44 44),(R Z2158 u44 44)⟩⟩,⟨⟨Z166,Z3568,(R (R Z7436 u16 16) u80 80),Z166⟩,⟨Z926,Z4518,Z926,Z926⟩,⟨(R u29 Z1508 29),Z5230,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2383 45),Z6442,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z296,Z3848,Z7586,Z296⟩,⟨(R Z1041 u88 88),Z4785,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1787 u39 39),Z5434,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2579 49),Z6726,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z472,Z4103,(R Z7790 u64 64),Z472⟩,⟨(R u24 Z1222 24),Z4923,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z1940,Z5674,Z1940,Z1940⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6858,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3353,(R Z7282 u64 64),(R u1 Z40 1)⟩,⟨(R Z617 u80 80),Z4335,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1427,Z5104,Z1427,Z1427⟩,⟨Z2224,(R (R Z6234 u16 16) u80 80),Z2224,Z2224⟩⟩,⟨⟨Z186,Z3620,(R (R (R Z7452 u16 16) u64 64) u80 80),Z186⟩,⟨Z969,(R Z4595 u106 106),Z969,Z969⟩,⟨(R u29 Z1565 29),(R Z5292 u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2484 u80 80) u111 111),Z6554,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨(R u103 Z333 103),Z3979,(R Z7612 u44 44),(R u103 Z333 103)⟩,⟨Z1138,Z4807,Z1138,Z1138⟩,⟨Z1824,Z5468,Z1824,Z1824⟩,⟨Z2626,Z6775,Z2626,Z2626⟩⟩,⟨⟨(R Z507 u106 106),Z4147,(R (R Z7832 u44 44) u64 64),(R Z507 u106 106)⟩,⟨Z1322,(R Z4945 u106 106),Z1322,Z1322⟩,⟨Z1969,Z5802,Z1969,Z1969⟩,⟨(R Z2971 u62 62),(R Z6925 u44 44),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨Z88,Z3424,Z7309,Z88⟩,⟨(R Z720 u80 80),Z4382,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1453,Z5143,Z1453,Z1453⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z6307 u16 16) u80 80),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩⟩,⟨⟨Z247,Z3674,(R (R (R Z7469 u16 16) u44 44) u80 80),Z247⟩,⟨Z993,Z4738,Z993,Z993⟩,⟨(R Z1655 u80 80),(R Z5333 u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2513 113),Z6587,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u24 Z359 24),Z4007,Z7718,(R u24 Z359 24)⟩,⟨Z1186,Z4838,Z1186,Z1186⟩,⟨Z1852,Z5527,Z1852,Z1852⟩,⟨Z2705,(R Z6799 u44 44),Z2705,Z2705⟩⟩,⟨⟨Z534,Z4207,Z534,Z534⟩,⟨Z1353,Z4974,Z1353,Z1353⟩,⟨(R (R u103 Z2025 103) u111 111),Z6014,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u60 Z3054 60),Z7059,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3467,(R (R (R Z7404 u16 16) u44 44) u80 80),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4436,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1485 93),(R Z5201 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),Z6358,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z277,Z3758,(R Z7494 u44 44),Z277⟩,⟨Z1009,Z4759,Z1009,Z1009⟩,⟨Z1734,(R Z5383 u106 106),Z1734,Z1734⟩,⟨(R u49 Z2532 49),(R Z6631 u44 44),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4059,Z7756,(R (R Z404 u80 80) u88 88)⟩,⟨(R u24 Z1206 24),Z4871,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1868,Z5593,Z1868,Z1868⟩,⟨Z2787,Z6833,Z2787,Z2787⟩⟩,⟨⟨Z557,Z4254,Z557,Z557⟩,⟨Z1388,(R Z5036 u106 106),Z1388,Z1388⟩,⟨(R u103 Z2061 103),Z6078,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u126 (R Z3207 u125 125) 126),(R Z7136 u64 64),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3321,(R (R Z7200 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z599,Z4317,Z599,Z599⟩,⟨Z1414,Z5083,Z1414,Z1414⟩,⟨(R Z2162 u44 44),Z6178,(R Z2162 u44 44),(R Z2162 u44 44)⟩⟩,⟨⟨Z174,Z3575,(R (R Z7440 u16 16) u80 80),Z174⟩,⟨Z930,(R Z4527 u106 106),Z930,Z930⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5247,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6506 u44 44),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z300,Z3857,Z7591,Z300⟩,⟨(R u93 Z1076 93),Z4789,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1796 103),Z5443,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2590 49),Z6734,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z478,Z4126,(R Z7798 u44 44),Z478⟩,⟨(R u29 Z1267 29),Z4927,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1948,(R Z5710 u106 106),Z1948,Z1948⟩,⟨(R u49 Z2895 49),(R Z6863 u44 44),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3372,(R (R Z7296 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4347,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1431 60),Z5110,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2231,Z6254,Z2231,Z2231⟩⟩,⟨⟨Z190,Z3639,(R (R Z7456 u16 16) u80 80),Z190⟩,⟨Z979,Z4603,Z979,Z979⟩,⟨(R u93 Z1582 93),Z5314,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2494 49),Z6563,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z340,Z3986,Z7691,Z340⟩,⟨(R Z1142 u88 88),Z4815,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1831,(R Z5489 u106 106),Z1831,Z1831⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z6783 u16 16) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R Z511 u106 106),(R Z4163 u106 106),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1330,Z4954,Z1330,Z1330⟩,⟨Z1975,(R (R Z5970 u16 16) u80 80),Z1975,Z1975⟩,⟨Z2999,(R (R Z6936 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3432,(R Z7346 u44 44),(R u1 Z92 1)⟩,⟨(R Z745 u16 16),Z4387,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1464 u124 124),Z5152,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2297 45),(R (R Z6315 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z260,Z3708,(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),Z260⟩,⟨Z997,Z4742,Z997,Z997⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5343,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),Z6595,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z366,Z4013,(R Z7734 u44 44),Z366⟩,⟨Z1192,Z4844,Z1192,Z1192⟩,⟨Z1856,Z5536,Z1856,Z1856⟩,⟨Z2734,Z6803,Z2734,Z2734⟩⟩,⟨⟨Z542,Z4211,Z542,Z542⟩,⟨Z1357,Z4985,Z1357,Z1357⟩,⟨Z2030,Z6030,Z2030,Z2030⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z7072 u16 16) u80 80),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3493,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z130 65)⟩,⟨Z894,Z4452,Z894,Z894⟩,⟨(R u93 Z1490 93),Z5211,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),Z6378,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z284,Z3762,(R Z7530 u64 64),Z284⟩,⟨Z1023,Z4768,Z1023,Z1023⟩,⟨Z1751,Z5403,Z1751,Z1751⟩,⟨(R u113 Z2552 113),(R Z6646 u44 44),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4068,(R Z7769 u44 44),(R u65 Z434 65)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z4905,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u45 Z1879 45),Z5602,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u127 Z2828 127),Z6842,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z561,Z4265,Z561,Z561⟩,⟨Z1394,Z5058,Z1394,Z1394⟩,⟨Z2069,Z6094,Z2069,Z2069⟩,⟨(R u127 Z3244 127),(R Z7144 u64 64),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u127 (R (R Z3260 u111 111) u125 125) 127),Z7180,(R u1 Z11 1)⟩,⟨Z567,Z4278,Z567,Z567⟩,⟨Z1402,Z5063,Z1402,Z1402⟩,⟨(R u45 Z2090 45),Z6118,(R u45 Z2090 45),(R u45 Z2090 45)⟩⟩,⟨⟨Z158,Z3501,(R (R Z7417 u16 16) u80 80),Z158⟩,⟨Z907,Z4491,Z907,Z907⟩,⟨(R (R u93 Z1499 93) u125 125),Z5217,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2338 45),Z6410,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z289,Z3801,(R Z7538 u64 64),Z289⟩,⟨Z1031,Z4773,Z1031,Z1031⟩,⟨Z1761,Z5422,Z1761,Z1761⟩,⟨(R u113 Z2557 113),Z6662,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z455,Z4080,(R Z7776 u44 44),Z455⟩,⟨(R u24 Z1215 24),Z4910,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5653,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u127 (R u103 Z2833 103) 127),Z6851,(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3328,Z7260,(R u65 Z32 65)⟩,⟨Z607,Z4326,Z607,Z607⟩,⟨(R u60 Z1420 60),Z5092,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2212 u44 44),Z6202,(R Z2212 u44 44),(R Z2212 u44 44)⟩⟩,⟨⟨Z179,Z3593,(R (R Z7445 u16 16) u80 80),Z179⟩,⟨Z936,Z4535,Z936,Z936⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5261 u106 106),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6538,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z321,Z3866,(R Z7598 u44 44),Z321⟩,⟨Z1095,Z4799,Z1095,Z1095⟩,⟨(R u103 Z1808 103),Z5454,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2605 113),Z6750,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z488,Z4134,(R Z7807 u64 64),Z488⟩,⟨(R u93 Z1293 93),Z4937,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1954,Z5720,Z1954,Z1954⟩,⟨(R u113 Z2934 113),Z6875,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3384,(R (R Z7301 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R Z693 u16 16),Z4369,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1441,Z5127,Z1441,Z1441⟩,⟨(R Z2240 u111 111),Z6278,(R Z2240 u111 111),(R Z2240 u111 111)⟩⟩,⟨⟨(R u1 Z195 1),Z3647,(R (R Z7462 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z985,Z4675,Z985,Z985⟩,⟨(R u93 Z1593 93),(R Z5320 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),Z6571,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3992,Z7706,(R u103 Z345 103)⟩,⟨(R Z1147 u88 88),Z4821,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1845,(R Z5514 u106 106),Z1845,Z1845⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z6788 u16 16) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z519,Z4190,Z519,Z519⟩,⟨Z1342,Z4961,Z1342,Z1342⟩,⟨(R u103 Z2010 103),Z5990,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z3025 u63 63),(R (R Z6944 u16 16) u80 80),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3454,(R (R Z7382 u44 44) u64 64),(R u1 Z103 1)⟩,⟨(R Z771 u80 80),Z4403,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1472 29),(R Z5173 u106 106),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2304 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z265,Z3719,(R (R Z7484 u16 16) u80 80),Z265⟩,⟨(R u24 Z1002 24),Z4752,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5364,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,Z6606,Z2522,Z2522⟩⟩,⟨⟨Z383,Z4027,Z7743,Z383⟩,⟨(R Z1198 u88 88),Z4854,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1861,Z5553,Z1861,Z1861⟩,⟨(R u126 Z2768 126),Z6810,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z547,Z4219,Z547,Z547⟩,⟨Z1369,Z4997,Z1369,Z1369⟩,⟨(R u56 Z2046 56),Z6046,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7078 u16 16) u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 (R u126 Z3294 126) 127),(R (R Z7192 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R (R Z587 u16 16) u44 44),Z4294,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1407,Z5068,Z1407,Z1407⟩,⟨(R Z2133 u106 106),Z6138,(R Z2133 u106 106),(R Z2133 u106 106)⟩⟩,⟨⟨Z163,Z3563,(R (R (R Z7422 u16 16) u64 64) u80 80),Z163⟩,⟨Z922,Z4515,Z922,Z922⟩,⟨(R u29 Z1503 29),Z5226,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6426,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z293,Z3823,Z7580,Z293⟩,⟨(R Z1038 u88 88),Z4778,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1773,Z5431,Z1773,Z1773⟩,⟨(R u49 Z2576 49),Z6678,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z466,Z4088,(R (R Z7781 u44 44) u64 64),Z466⟩,⟨(R u56 (R u24 Z1219 24) 56),Z4915,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z1931,Z5658,Z1931,Z1931⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z6855 u64 64),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3341,(R Z7271 u64 64),(R u1 Z37 1)⟩,⟨(R Z614 u80 80),Z4331,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1424,Z5097,Z1424,Z1424⟩,⟨Z2218,Z6218,Z2218,Z2218⟩⟩,⟨⟨Z183,Z3616,(R (R Z7449 u16 16) u80 80),Z183⟩,⟨Z960,(R Z4564 u106 106),Z960,Z960⟩,⟨(R u29 Z1555 29),(R Z5270 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2478,Z6546,Z2478,Z2478⟩⟩,⟨⟨(R u103 Z330 103),Z3922,(R Z7605 u44 44),(R u103 Z330 103)⟩,⟨Z1114,Z4803,Z1114,Z1114⟩,⟨Z1819,Z5459,Z1819,Z1819⟩,⟨(R u113 Z2615 113),Z6759,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z499,Z4140,(R (R Z7822 u44 44) u64 64),Z499⟩,⟨Z1310,Z4941,Z1310,Z1310⟩,⟨Z1963,(R Z5754 u106 106),Z1963,Z1963⟩,⟨(R u60 Z2950 60),(R (R Z6902 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3417,(R (R Z7305 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z714,Z4378,Z714,Z714⟩,⟨Z1447,Z5139,Z1447,Z1447⟩,⟨Z2277,(R (R Z6298 u16 16) u80 80),Z2277,Z2277⟩⟩,⟨⟨(R u65 Z232 65),Z3656,(R (R Z7466 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R u24 Z990 24),Z4735,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5328,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),Z6579,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z354,Z4001,(R Z7714 u44 44),Z354⟩,⟨(R u24 Z1155 24),Z4829,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1849,Z5523,Z1849,Z1849⟩,⟨(R (R Z2680 u120 120) u124 124),Z6793,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z525,Z4199,Z525,Z525⟩,⟨Z1347,Z4970,Z1347,Z1347⟩,⟨(R u103 Z2019 103),(R Z6002 u44 44),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u127 Z3043 127),(R (R Z7038 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3462,(R (R Z7401 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4427,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1478 29),Z5196,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2315 109),(R (R Z6343 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z270,Z3735,Z7490,Z270⟩,⟨(R u24 Z1006 24),Z4756,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1723,Z5373,Z1723,Z1723⟩,⟨(R u49 Z2529 49),Z6622,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z401 u80 80),Z4051,(R Z7748 u44 44),(R Z401 u80 80)⟩,⟨(R u24 Z1203 24),Z4863,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1865,Z5587,Z1865,Z1865⟩,⟨(R u126 Z2778 126),(R Z6817 u64 64),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z554,Z4232,Z554,Z554⟩,⟨Z1383,Z5006,Z1383,Z1383⟩,⟨(R u103 Z2057 103),Z6066,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u126 Z3201 126),Z7097,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3318,(R (R Z7196 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z593,Z4314,Z593,Z593⟩,⟨Z1411,Z5077,Z1411,Z1411⟩,⟨(R Z2159 u44 44),Z6154,(R Z2159 u44 44),(R Z2159 u44 44)⟩⟩,⟨⟨Z167,Z3570,(R (R (R Z7437 u16 16) u44 44) u80 80),Z167⟩,⟨Z927,Z4519,Z927,Z927⟩,⟨(R u93 Z1527 93),Z5236,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2386 45),Z6494,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z297,Z3854,Z7588,Z297⟩,⟨Z1042,Z4786,Z1042,Z1042⟩,⟨(R Z1788 u39 39),(R Z5436 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2587 49),Z6731,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z475,Z4104,(R Z7793 u64 64),Z475⟩,⟨Z1254,Z4924,Z1254,Z1254⟩,⟨Z1943,Z5675,Z1943,Z1943⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6860,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3355,Z7284,(R u1 Z41 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4336,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1428 60),Z5106,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2225,Z6238,Z2225,Z2225⟩⟩,⟨⟨Z187,Z3632,(R (R Z7453 u16 16) u80 80),Z187⟩,⟨Z970,(R Z4596 u106 106),Z970,Z970⟩,⟨(R u29 Z1567 29),(R Z5293 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2485 u80 80) u111 111),Z6558,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨Z334,Z3980,(R Z7622 u64 64),Z334⟩,⟨Z1139,Z4808,Z1139,Z1139⟩,⟨Z1825,(R Z5474 u106 106),Z1825,Z1825⟩,⟨Z2628,(R (R Z6779 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z508 u106 106),Z4148,(R Z7841 u64 64),(R Z508 u106 106)⟩,⟨Z1323,Z4947,Z1323,Z1323⟩,⟨Z1971,Z5954,Z1971,Z1971⟩,⟨(R u126 Z2979 126),(R (R Z6932 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3427,Z7314,(R u1 Z89 1)⟩,⟨(R Z721 u80 80),Z4383,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1456,Z5148,Z1456,Z1456⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z6310 u16 16) u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩⟩,⟨⟨Z251,Z3675,(R (R (R Z7470 u16 16) u44 44) u80 80),Z251⟩,⟨(R u24 Z994 24),Z4739,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5334,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),Z6590,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z360,Z4008,Z7721,Z360⟩,⟨Z1187,Z4839,Z1187,Z1187⟩,⟨Z1853,Z5532,Z1853,Z1853⟩,⟨(R u113 Z2708 113),Z6800,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z536,Z4208,Z536,Z536⟩,⟨Z1354,Z4979,Z1354,Z1354⟩,⟨(R (R u103 Z2027 103) u111 111),Z6018,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u60 Z3056 60),(R (R Z7068 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3488,(R (R Z7405 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4443 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1486 93),Z5208,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),Z6362,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z281,Z3759,Z7495,Z281⟩,⟨Z1017,(R Z4761 u106 106),Z1017,Z1017⟩,⟨Z1735,Z5384,Z1735,Z1735⟩,⟨(R u113 Z2549 113),(R Z6638 u44 44),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4060,(R Z7758 u64 64),(R (R Z405 u80 80) u88 88)⟩,⟨(R u24 Z1207 24),(R Z4884 u106 106),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1869,Z5598,Z1869,Z1869⟩,⟨(R u56 Z2791 56),Z6839,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z558,Z4256,Z558,Z558⟩,⟨Z1389,(R Z5037 u106 106),Z1389,Z1389⟩,⟨(R u103 Z2063 103),Z6082,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u126 (R Z3208 u125 125) 126),(R Z7138 u44 44),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3323,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z28 65)⟩,⟨Z600,Z4320,Z600,Z600⟩,⟨Z1416,Z5088,Z1416,Z1416⟩,⟨Z2189,Z6182,Z2189,Z2189⟩⟩,⟨⟨Z175,Z3578,(R (R Z7441 u16 16) u80 80),Z175⟩,⟨Z931,(R Z4528 u106 106),Z931,Z931⟩,⟨(R u93 Z1531 93),Z5249,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6510,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨Z303,Z3858,Z7592,Z303⟩,⟨(R u93 Z1077 93),Z4790,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1797 103),Z5445,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2591 49),Z6739,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z479,Z4128,(R Z7799 u44 44),Z479⟩,⟨(R u93 Z1281 93),Z4928,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1949,Z5711,Z1949,Z1949⟩,⟨(R u113 Z2921 113),(R Z6864 u44 44),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3373,(R (R Z7297 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4348,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 Z1432 60),Z5116,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2235,Z6258,Z2235,Z2235⟩⟩,⟨⟨Z191,Z3641,(R (R Z7458 u16 16) u80 80),Z191⟩,⟨Z980,Z4604,Z980,Z980⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5315,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2497 49),(R Z6565 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3988,Z7694,(R u103 Z341 103)⟩,⟨(R Z1143 u88 88),Z4816,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1834,Z5494,Z1834,Z1834⟩,⟨(R u60 Z2648 60),(R (R Z6784 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z512,(R Z4164 u106 106),Z512,Z512⟩,⟨Z1333,Z4955,Z1333,Z1333⟩,⟨(R u103 Z2004 103),(R (R Z5971 u16 16) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u60 Z3002 60),(R (R Z6938 u16 16) u80 80),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3433,Z7354,(R u1 Z99 1)⟩,⟨(R Z746 u16 16),Z4388,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1465 u124 124),(R Z5158 u106 106),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2298 45),(R (R Z6318 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z261,Z3710,(R (R Z7477 u16 16) u80 80),Z261⟩,⟨Z998,(R Z4744 u106 106),Z998,Z998⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5347,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6598 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u24 Z369 24),Z4015,Z7735,(R u24 Z369 24)⟩,⟨Z1193,Z4849,Z1193,Z1193⟩,⟨Z1857,Z5537,Z1857,Z1857⟩,⟨(R u56 Z2737 56),(R Z6805 u64 64),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z543,Z4212,Z543,Z543⟩,⟨Z1358,Z4986,Z1358,Z1358⟩,⟨Z2041,Z6034,Z2041,Z2041⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z7074 u16 16) u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3495,(R (R Z7412 u16 16) u80 80),Z139⟩,⟨Z900,Z4469,Z900,Z900⟩,⟨(R u93 Z1491 93),Z5212,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2331 45),Z6382,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z285,Z3763,(R Z7532 u44 44),Z285⟩,⟨Z1024,Z4769,Z1024,Z1024⟩,⟨Z1754,Z5418,Z1754,Z1754⟩,⟨(R u113 Z2553 113),(R Z6647 u44 44),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4071,Z7770,(R u65 Z440 65)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z4906,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u45 Z1880 45),Z5603,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u103 Z2829 103),(R Z6847 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z562,Z4270,Z562,Z562⟩,⟨Z1395,Z5059,Z1395,Z1395⟩,⟨Z2071,(R Z6098 u64 64),Z2071,Z2071⟩,⟨(R u127 Z3246 127),(R Z7145 u44 44),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40737 ok40737)
