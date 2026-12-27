import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s40113 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16443580633) (lf 8707601870102859120652) (lf 57349)) (node (lf 48929945329673) (lf 878296495806578716) (lf 1044949475108126776) (lf 48929945329673)) (node (lf 1515577) (lf 864783497632743448) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 698134917183275016) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 7305658333200028598407) (lf 3375385) (lf 91269531746326) (lf 7305658333200028598407)) (node (lf 1351717) (lf 878297596391964716) (lf 1351717) (lf 1351717)) (node (lf 12953575607) (lf 8264916049926136627228) (lf 12953575607) (lf 12953575607)) (node (lf 6510338079) (lf 10403102742) (lf 6510338079) (lf 6510338079))) (node (node (lf 95117487743109) (lf 3391821) (lf 107764488110136) (lf 95117487743109)) (node (lf 128104447402149) (lf 12885590083) (lf 128104447402149) (lf 128104447402149)) (node (lf 57730333745161) (lf 918839887703670814) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443580645) (lf 1107993270875504708) (lf 16443580645) (lf 16443580645))) (node (node (lf 46731190509587) (lf 3473791) (lf 8781532974780047196196) (lf 46731190509587)) (node (lf 3020234769) (lf 6420241635954756255760) (lf 3020234769) (lf 3020234769)) (node (lf 8707854107422429315212) (lf 900814489111822380) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 6789140484234552836104) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1335435) (lf 140753864851676) (lf 9445408583757311688718) (lf 1335435)) (node (lf 119309428007061) (lf 918841536836894748) (lf 7969885260326791331908) (lf 119309428007061)) (node (lf 12416639145) (lf 783709903683698712) (lf 12416639145) (lf 12416639145)) (node (lf 53332287332377) (lf 1098963530357309448) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 84122371432583) (lf 3195173) (lf 9076545764274534137878) (lf 84122371432583)) (node (lf 6641602578041397330052) (lf 819750800632234030) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 614467) (lf 864791194482688028) (lf 614467) (lf 614467)) (node (lf 1585337444088922200) (lf 13288128539) (lf 1585337444088922200) (lf 1585337444088922200))) (node (node (lf 17043571204107) (lf 3277145) (lf 140750642741316) (lf 17043571204107)) (node (lf 3154468875) (lf 112163272949836) (lf 3154468875) (lf 3154468875)) (node (lf 114912455598217) (lf 8264916056523206393896) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927751) (lf 134154378502260) (lf 7449927751) (lf 7449927751))) (node (node (lf 99516339626117) (lf 810737552788455440) (lf 936849888703348774) (lf 99516339626117)) (node (lf 64324987412501) (lf 864790094165737488) (lf 64324987412501) (lf 64324987412501)) (node (lf 1071971074081079438) (lf 8264961095818015064110) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1657395038999380072) (lf 7305739390291907379208) (lf 1657395038999380072) (lf 1657395038999380072)))) (node (node (node (lf 9463472261) (lf 3162371) (lf 9445705821332718682126) (lf 9463472261)) (node (lf 10478020865789331144716) (lf 819741998096760862) (lf 9445831951809099235396) (lf 10478020865789331144716)) (node (lf 11584834534455200006170) (lf 1008911879848591384) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 761931) (lf 1071941932861472780) (lf 761931) (lf 761931))) (node (node (lf 6198790635083801870468) (lf 3424565) (lf 1153035863883513878) (lf 6198790635083801870468)) (node (lf 127005875314855) (lf 1008901980485607470) (lf 127005875314855) (lf 127005875314855)) (node (lf 1026932878649893058) (lf 6346436652957855711262) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 942183) (lf 1044925283906158628) (lf 942183) (lf 942183))) (node (node (lf 11745222795) (lf 3539297) (lf 129756868477016) (lf 11745222795)) (node (lf 130304812884133) (lf 6420151563962208682000) (lf 130304812884133) (lf 130304812884133)) (node (lf 5167996939) (lf 918839888374759464) (lf 5167996939) (lf 5167996939)) (node (lf 1908841) (lf 1153052356893474926) (lf 1908841) (lf 1908841))) (node (node (lf 47832447049751) (lf 878287699444989976) (lf 9002902911963730853926) (lf 47832447049751)) (node (lf 134702322458773) (lf 1008911879311720464) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 918839889180065844) (lf 14430134419) (lf 14430134419)) (node (lf 2007283) (lf 9445624753240890982408) (lf 2007283) (lf 2007283)))) (node (node (node (lf 1543626759) (lf 3211529) (lf 135249863294996) (lf 1543626759)) (node (lf 10551960982613777367054) (lf 1008893184392585246) (lf 1153056758496755830) (lf 10551960982613777367054)) (node (lf 12953559213) (lf 7895918118056491204636) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 1071941932995690510) (lf 1810525) (lf 1810525))) (node (node (lf 24740957921293) (lf 3227973) (lf 118758262374436) (lf 24740957921293)) (node (lf 7046766631) (lf 105565330628662) (lf 7046766631) (lf 7046766631)) (node (lf 127008023060679) (lf 7379481342685233922078) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925283) (lf 1153012774474874918) (lf 1925283) (lf 1925283))) (node (node (lf 936828446616682632) (lf 3277173) (lf 6789149506826970382372) (lf 936828446616682632)) (node (lf 105015105872015) (lf 6346391609265000529936) (lf 105015105872015) (lf 105015105872015)) (node (lf 12249124504285601103884) (lf 7379508371979579588652) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040943819) (lf 936831194992132104) (lf 16040943819) (lf 16040943819))) (node (node (lf 118209782210711) (lf 900809545872900120) (lf 9445804913718660546598) (lf 118209782210711)) (node (lf 101717107957927) (lf 7379400274593406222360) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426915254343) (lf 7896125297933001785398) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577650871) (lf 78074720927756) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 548871) (lf 17248886969) (lf 9445561705045130936332) (lf 548871)) (node (lf 10330573011789929414664) (lf 810733698323603484) (lf 1153035866165215288) (lf 10330573011789929414664)) (node (lf 31339638497305) (lf 6420241640352802766872) (lf 31339638497305) (lf 31339638497305)) (node (lf 9076798002144061571222) (lf 10402988040) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 40133852209159) (lf 3375389) (lf 13959872534) (lf 40133852209159)) (node (lf 88255274378863047984037892) (lf 105564660326444) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819292319) (lf 7379481341585722294300) (lf 12819292319) (lf 12819292319)) (node (lf 15101321431) (lf 891797948437413910) (lf 15101321431) (lf 15101321431))) (node (node (lf 112711552868493) (lf 3375445) (lf 127555697705016) (lf 112711552868493)) (node (lf 101716168319113) (lf 123158187999267) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455614661) (lf 7527172388865490616350) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676933) (lf 972886381565771846) (lf 15906676933) (lf 15906676933))) (node (node (lf 46732801155093) (lf 117660831105059) (lf 8707836070477622345764) (lf 46732801155093)) (node (lf 1369119578441187344) (lf 7527046280379342618640) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 14966988999) (lf 1008900880974118956) (lf 14966988999) (lf 14966988999)) (node (lf 16040943791) (lf 8781388844198808289288) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 7158066364012550996100) (lf 134156258083004) (lf 118756785979406) (lf 7158066364012550996100)) (node (lf 972878684850667668) (lf 963856087936163868) (lf 972891881875374148) (lf 972878684850667668)) (node (lf 12953526453) (lf 864790094702608408) (lf 12953526453) (lf 12953526453)) (node (lf 15101272279) (lf 698139315498287116) (lf 15101272279) (lf 15101272279))) (node (node (lf 110511187370119) (lf 3326245) (lf 9076626829067826954262) (lf 110511187370119)) (node (lf 8412526040113556504708) (lf 107215270035502) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 900825489059938332) (lf 1663171) (lf 1663171)) (node (lf 141302345490641) (lf 14496784472) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 9961448974183116652550) (lf 3391835) (lf 129755660517446) (lf 9961448974183116652550)) (node (lf 15772000427) (lf 1008918479804039244) (lf 15772000427) (lf 15772000427)) (node (lf 128107668971721) (lf 783718699776720936) (lf 128107668971721) (lf 128107668971721)) (node (lf 6912794663) (lf 1071975468972752984) (lf 6912794663) (lf 6912794663))) (node (node (lf 810731505810817156) (lf 900809545336029200) (lf 9002839861568947552294) (lf 810731505810817156)) (node (lf 64325524299797) (lf 7896017190651223769104) (lf 64325524299797) (lf 64325524299797)) (node (lf 14027432137) (lf 963875885051199534) (lf 14027432137) (lf 14027432137)) (node (lf 16443662515) (lf 8781478916191355863048) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 10000375941) (lf 3227907) (lf 82473304375316) (lf 10000375941)) (node (lf 85837127663780156267462668) (lf 107215269904414) (lf 9445705852119044259910) (lf 85837127663780156267462668)) (node (lf 1548443) (lf 918817892505059352) (lf 1548443) (lf 1548443)) (node (lf 12765570287955020955674) (lf 698139315632504846) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 7379454317793767399558) (lf 3178809) (lf 9445705825730765193238) (lf 7379454317793767399558)) (node (lf 6715398561535624495238) (lf 107215270084660) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1026932878448541828) (lf 8264898036627138740254) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 106994141370981130044981282) (lf 1107975678689460260) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11745353871) (lf 3309923) (lf 140751984918616) (lf 11745353871)) (node (lf 1062944631225090188) (lf 684626313834856464) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13758980235) (lf 900812290088566824) (lf 13758980235) (lf 13758980235)) (node (lf 15638257833) (lf 6124949611188743929864) (lf 15638257833) (lf 15638257833))) (node (node (lf 118207768879251) (lf 774708756306296856) (lf 1153035864957255718) (lf 118207768879251)) (node (lf 9002839869819446395028) (lf 918813494458548240) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135158341) (lf 900818887158333492) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007221) (lf 1098992667415445512) (lf 2007221) (lf 2007221)))) (node (node (node (lf 4764917767) (lf 3326217) (lf 6789149498030877360148) (lf 4764917767)) (node (lf 999886538786652302) (lf 819747494782369827) (lf 9003074076237361938520) (lf 999886538786652302)) (node (lf 12685058205) (lf 6715371533333206204444) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 9932333076) (lf 6241820749) (lf 6241820749))) (node (node (lf 42333143932933) (lf 3162439) (lf 134151425392676) (lf 42333143932933)) (node (lf 3825541157) (lf 918834390481076278) (lf 3825541157) (lf 3825541157)) (node (lf 15503777927) (lf 8264925058224903012382) (lf 15503777927) (lf 15503777927)) (node (lf 1876069) (lf 972878684984377400) (lf 1876069) (lf 1876069))) (node (node (lf 114358941221000) (lf 3211639) (lf 8781397866791225835556) (lf 114358941221000)) (node (lf 855780147877691534) (lf 864777999537651728) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510062301381) (lf 8264952087519248678956) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315742797) (lf 101164197019656) (lf 7315742797) (lf 7315742797))) (node (node (lf 7896026205551489900690) (lf 918841536568459288) (lf 7969876246530466807864) (lf 7896026205551489900690)) (node (lf 135802102669463) (lf 8264843990133075312664) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 1008916280579457096) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896681) (lf 7969660049559096819724) (lf 16577896681) (lf 16577896681))))) (node (node (node (node (lf 1204357) (lf 1153056760913526968) (lf 8707836057283482812428) (lf 1204357)) (node (lf 84122774184073) (lf 819740898585133084) (lf 9076770962947600744504) (lf 84122774184073)) (node (lf 106115288719541) (lf 774702704428941336) (lf 106115288719541) (lf 106115288719541)) (node (lf 1777753) (lf 882790748243132424) (lf 1777753) (lf 1777753))) (node (node (lf 40134926016521) (lf 3490077) (lf 130851950936086) (lf 40134926016521)) (node (lf 95119098552453) (lf 918828892922937388) (lf 95119098552453) (lf 95119098552453)) (node (lf 1153027620231151800) (lf 8264925057125391384604) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 14967038111) (lf 1071941933532561430) (lf 14967038111) (lf 14967038111))) (node (node (lf 112711552966797) (lf 3539285) (lf 140749837434936) (lf 112711552966797)) (node (lf 828755251310133384) (lf 918844280247222339) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 119311039013063) (lf 7896125284738862252062) (lf 119311039013063) (lf 119311039013063)) (node (lf 15369543845) (lf 1098987171132375110) (lf 15369543845) (lf 15369543845))) (node (node (lf 46732801122309) (lf 756694357259911184) (lf 9445705833427346587684) (lf 46732801122309)) (node (lf 12148170899) (lf 6715398548333900709904) (lf 12148170899) (lf 12148170899)) (node (lf 14966988943) (lf 810743596075876398) (lf 14966988943) (lf 14966988943)) (node (lf 8657952877) (lf 936839991085285384) (lf 8657952877) (lf 8657952877)))) (node (node (node (lf 2483101701) (lf 1720445433782452286) (lf 7969732108252646506510) (lf 2483101701)) (node (lf 1269787) (lf 878294296917508126) (lf 1153035866970521668) (lf 1269787)) (node (lf 106115288604825) (lf 8264952076524132401176) (lf 106115288604825) (lf 106115288604825)) (node (lf 14564384921) (lf 747682759690207244) (lf 14564384921) (lf 14564384921))) (node (node (lf 110510650499205) (lf 3260711) (lf 8781532967083465801750) (lf 110510650499205)) (node (lf 88859811120685952419553314) (lf 900827139535339566) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 55531042086981) (lf 1008911880117026844) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345441489) (lf 16375832692) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 87420906365063) (lf 3539291) (lf 140750776959046) (lf 87420906365063)) (node (lf 1417261) (lf 123156241842260) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 7379508369780556333096) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257831) (lf 1062977065811017832) (lf 15638257831) (lf 15638257831))) (node (node (lf 17044108140563) (lf 89619862028304) (lf 7969876236634862157862) (lf 17044108140563)) (node (lf 93091568025198314593222676) (lf 7527091316375616405520) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027399313) (lf 7896107279136445759534) (lf 14027399313) (lf 14027399313)) (node (lf 1108019665060905138) (lf 936856483759947784) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 107762072190996) (lf 13221666949)) (node (lf 990878240020267148) (lf 918821190502998046) (lf 1062968273274765400) (lf 990878240020267148)) (node (lf 1466539) (lf 8265105198911463276568) (lf 1466539) (lf 1466539)) (node (lf 1810587) (lf 747682759824424974) (lf 1810587) (lf 1810587))) (node (node (lf 5033287691) (lf 3359035) (lf 9445795897723312766998) (lf 5033287691)) (node (lf 8486322024707295297670) (lf 918833285130903604) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504451858498) (lf 864785697058684958) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1876163) (lf 891803996086911014) (lf 1876163) (lf 1876163))) (node (node (lf 1140973581) (lf 3309929) (lf 140753058660456) (lf 1140973581)) (node (lf 1433647) (lf 6420169578360718196752) (lf 1433647) (lf 1433647)) (node (lf 59928551710789) (lf 8265060171711282511912) (lf 59928551710789) (lf 59928551710789)) (node (lf 1049465172316979368) (lf 6124985639985762959368) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 100615582834823) (lf 878297595049787416) (lf 9076770953051996094502) (lf 100615582834823)) (node (lf 31339772698647) (lf 1008885487811330064) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135043605) (lf 918839889314283574) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896983) (lf 9002983960264349253640) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 11208302727) (lf 3162383) (lf 7969822183543728963604) (lf 11208302727)) (node (lf 303139) (lf 918826693899681832) (lf 9445804941206451241048) (lf 303139)) (node (lf 1548445) (lf 8264898035527627112476) (lf 1548445) (lf 1548445)) (node (lf 1843421) (lf 882790749048438804) (lf 1843421) (lf 1843421))) (node (node (lf 81000834017446539126980612) (lf 3293511) (lf 107763280150566) (lf 81000834017446539126980612)) (node (lf 57728185999397) (lf 1008906378532118582) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259987013) (lf 810734799982854174) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 891820488761327684) (lf 7047258149) (lf 7047258149))) (node (node (lf 14161191059) (lf 3449251) (lf 7231952429390097743908) (lf 14161191059)) (node (lf 1071961176664227982) (lf 7895918111459421437968) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306155323533) (lf 7896026213243641315372) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726093) (lf 118756383326216) (lf 15906726093) (lf 15906726093))) (node (node (lf 1253401) (lf 963853888912908312) (lf 936857586492817464) (lf 1253401)) (node (lf 135802505322663) (lf 6715326495137909162008) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038389123694614) (lf 117660629778516) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17249001689) (lf 13959790604) (lf 17249001689) (lf 17249001689))))) (node (node (node (node (lf 1204359) (lf 1153055660596461752) (lf 8707908114877520871436) (lf 1204359)) (node (lf 119307280507017) (lf 900809546141335580) (lf 9003083065844430651448) (lf 119307280507017)) (node (lf 106115288719529) (lf 6715398552731947221016) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332287348809) (lf 972862740790706184) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 79791760605864921497911300) (lf 3440927) (lf 8707601875600417259542) (lf 79791760605864921497911300)) (node (lf 99517413499013) (lf 963877534184423468) (lf 99517413499013) (lf 99517413499013)) (node (lf 140750441906360) (lf 7527082315773431414812) (lf 140750441906360) (lf 140750441906360)) (node (lf 12987084341976450695256) (lf 11141341222) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 7527046286980976582794) (lf 3473751) (lf 127556503011396) (lf 7527046286980976582794)) (node (lf 1044936279962468488) (lf 109964249694280) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 119310502125705) (lf 864785697729773608) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986815079) (lf 118761215713368) (lf 7986815079) (lf 7986815079))) (node (node (lf 99516339626131) (lf 878296495001272336) (lf 9445795905419894161444) (lf 99516339626131)) (node (lf 16308920467) (lf 783705505637187600) (lf 16308920467) (lf 16308920467)) (node (lf 16040648847) (lf 7379517380278345973806) (lf 16040648847) (lf 16040648847)) (node (lf 1056879) (lf 9002758780282980319240) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4630618117) (lf 2105569) (lf 9445615749340171108366) (lf 4630618117)) (node (lf 1302683) (lf 878297595452440606) (lf 9003056050843736145988) (lf 1302683)) (node (lf 7084382990303170461848) (lf 900825488791502872) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 14564270233) (lf 114359612309516) (lf 14564270233) (lf 14564270233))) (node (node (lf 92919001391241) (lf 3457327) (lf 1044949472826425366) (lf 92919001391241)) (node (lf 100617059377319) (lf 107214061338670) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681115941660810297348) (lf 7896125283639350624284) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564942032) (lf 828752501791981604) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 10671497359) (lf 3440993) (lf 16376266868) (lf 10671497359)) (node (lf 7315234829) (lf 1008923977362178134) (lf 7315234829) (lf 7315234829)) (node (lf 8560262142083443769480) (lf 7379517376979811090472) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577781959) (lf 1071986464089030764) (lf 16577781959) (lf 16577781959))) (node (node (lf 47832447000599) (lf 1008885487811190800) (lf 936857585284857894) (lf 47832447000599)) (node (lf 101716973625493) (lf 900825488254631952) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008921229187940496) (lf 864791196093300788) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1675403390463148084) (lf 936857583271591944) (lf 1675403390463148084) (lf 1675403390463148084)))) (node (node (node (lf 1006706695) (lf 3482023) (lf 127553281785876) (lf 1006706695)) (node (lf 1302559) (lf 107212987596830) (lf 1153049061915361384) (lf 1302559)) (node (lf 4094074925) (lf 6715326497336932417564) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 114359612325902) (lf 1728715) (lf 1728715))) (node (node (lf 11476787339) (lf 3350935) (lf 91270471270436) (lf 11476787339)) (node (lf 22542605918217) (lf 1008905283517022260) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027736550504384708614) (lf 8264916051025648255006) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892547) (lf 1062940781927301158) (lf 1892547) (lf 1892547))) (node (node (lf 114908697059469) (lf 3457393) (lf 140753461313646) (lf 114908697059469)) (node (lf 61026049777679) (lf 702640712344371216) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249052438445024641036) (lf 783720898799976492) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7449960523) (lf 8559955857719852957704) (lf 7449960523) (lf 7449960523))) (node (node (lf 118208171532435) (lf 105563317100568) (lf 9003074048749571244070) (lf 118208171532435)) (node (lf 65424633159703) (lf 6420169582758764707864) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974708232082422267924) (lf 7527172402059630149686) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577880279) (lf 9445777875628221857800) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 13355835527) (lf 3277077) (lf 8707836061681529323540) (lf 13355835527)) (node (lf 1351843) (lf 1008898681950724136) (lf 1351843) (lf 1351843)) (node (lf 516151) (lf 7379472334386467536924) (lf 516151) (lf 516151)) (node (lf 1810589) (lf 1044920335634071572) (lf 1810589) (lf 1810589))) (node (node (lf 95118293049483) (lf 3457353) (lf 127554489745446) (lf 95118293049483)) (node (lf 7046766601) (lf 112163071557699) (lf 7046766601) (lf 7046766601)) (node (lf 57729259986953) (lf 7379517371482252951582) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564549) (lf 1044942876092203076) (lf 7852564549) (lf 7852564549))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 9076626836764408348708) (lf 7748434236364146507923)) (node (lf 385069) (lf 864783497095872528) (lf 385069) (lf 385069)) (node (lf 8707854109071898132676) (lf 105564659679276) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676909) (lf 134149546344456) (lf 15906676909) (lf 15906676909))) (node (node (lf 31337759301641) (lf 878288799225069596) (lf 9002902921859335503928) (lf 31337759301641)) (node (lf 9076653869361651925142) (lf 711652309645639704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415303) (lf 963880277192114248) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577667257) (lf 130851279847436) (lf 16577667257) (lf 16577667257)))))) (node (node (node (node (node (lf 90117) (lf 16443580601) (lf 7305658327697637818380) (lf 90117)) (node (lf 48932092846101) (lf 783715955829489692) (lf 1062963873617641528) (lf 48932092846101)) (node (lf 31339772813353) (lf 7379454317788934766616) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116066455) (lf 698136016694919176) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 1122313) (lf 3408153) (lf 101165136543766) (lf 1122313)) (node (lf 29140078370853) (lf 810742501865848876) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575599) (lf 6641611578635998052380) (lf 12953575599) (lf 12953575599)) (node (lf 778327) (lf 738675561106538518) (lf 778327) (lf 778327))) (node (node (lf 112709673787525) (lf 3440973) (lf 108863999754296) (lf 112709673787525)) (node (lf 101716168335497) (lf 13087801428) (lf 101716168335497) (lf 101716168335497)) (node (lf 12101532535098123534404) (lf 105563720155166) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15638241477) (lf 1153029265336860699) (lf 15638241477) (lf 15638241477))) (node (node (lf 46732801122323) (lf 3506559) (lf 9445615761434799013924) (lf 46732801122323)) (node (lf 368681) (lf 6641602564839673528336) (lf 368681) (lf 368681)) (node (lf 8707854109071898083468) (lf 918828887621337132) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909419) (lf 7231862342004387381256) (lf 909419) (lf 909419)))) (node (node (node (lf 1597579) (lf 140753864851644) (lf 91268994875406) (lf 1597579)) (node (lf 119309428007049) (lf 89620667334684) (lf 8707755023276515573828) (lf 119309428007049)) (node (lf 12416639129) (lf 7895990173451506008088) (lf 12416639129) (lf 12416639129)) (node (lf 48933972287513) (lf 1107970729612066824) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 92918464454791) (lf 3227941) (lf 936849887629606934) (lf 92918464454791)) (node (lf 8412526040113757855906) (lf 105564793585699) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 680003) (lf 7379517370382741323804) (lf 680003) (lf 680003)) (node (lf 1585337444088905816) (lf 13288824902) (lf 1585337444088905816) (lf 1585337444088905816))) (node (node (lf 17043571204103) (lf 3293529) (lf 13960265798) (lf 17043571204103)) (node (lf 90068884478223274941366282) (lf 963882476215304259) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107668906181) (lf 6715398561528040243240) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927719) (lf 135253890130038) (lf 7449927719) (lf 7449927719))) (node (node (lf 6641530511650192507012) (lf 105564056190992) (lf 7969822193439333613606) (lf 6641530511650192507012)) (node (lf 31339638464533) (lf 7379508356586416799760) (lf 31339638464533) (lf 31339638464533)) (node (lf 1071978771065159822) (lf 900825490267897902) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7986913395) (lf 936849886690082824) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 8707908115977032499214) (lf 10000343173)) (node (lf 10478164980977407000588) (lf 878301993499017246) (lf 972891882009591878) (lf 10478164980977407000588)) (node (lf 1564861) (lf 7527172385566955733016) (lf 1564861) (lf 1564861)) (node (lf 778323) (lf 1098963530625744908) (lf 778323) (lf 778323))) (node (node (lf 7379382255801213173892) (lf 3359031) (lf 8707836062781040951318) (lf 7379382255801213173892)) (node (lf 127004935774343) (lf 819754099167117364) (lf 127004935774343) (lf 127004935774343)) (node (lf 918844288368394372) (lf 864783498035396638) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 843843) (lf 1062939682415673380) (lf 843843) (lf 843843))) (node (node (lf 96217938911367) (lf 3162467) (lf 130856380121176) (lf 96217938911367)) (node (lf 130303739076749) (lf 6641512492847125954576) (lf 130303739076749) (lf 130303739076749)) (node (lf 12175328511995280900106) (lf 105564391243816) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7047028777) (lf 1153055655428358260) (lf 7047028777) (lf 7047028777))) (node (node (lf 84023517546404981246148614) (lf 711652308504789016) (lf 9076689888258703278118) (lf 84023517546404981246148614)) (node (lf 6936804533563976614036) (lf 900799095949033488) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309182611) (lf 105565196550196) (lf 16309182611) (lf 16309182611)) (node (lf 16443662517) (lf 972891877848842248) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 2617368583) (lf 3227913) (lf 140747421515796) (lf 2617368583)) (node (lf 86441664369572064459407374) (lf 774711505823563816) (lf 8707908156658962727000) (lf 86441664369572064459407374)) (node (lf 12953559197) (lf 8264852999531353325596) (lf 12953559197) (lf 12953559197)) (node (lf 6510321749) (lf 1098963530759962638) (lf 6510321749) (lf 6510321749))) (node (node (lf 42333143965709) (lf 3260741) (lf 127554355527716) (lf 42333143965709)) (node (lf 31338833174537) (lf 107215270101046) (lf 31338833174537) (lf 31338833174537)) (node (lf 118210990497927) (lf 7527055295275178770462) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990851) (lf 882806692436803640) (lf 1990851) (lf 1990851))) (node (node (lf 936828446616682632) (lf 3309941) (lf 7305658340891777351716) (lf 936828446616682632)) (node (lf 131404458746023) (lf 6420178585559972954128) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724082885) (lf 7527082324569524437036) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943787) (lf 9445408580458776805384) (lf 16040943787) (lf 16040943787))) (node (node (lf 118209782145159) (lf 900803493190197272) (lf 9076897053841562697766) (lf 118209782145159)) (node (lf 105015777091751) (lf 7526974227183351070744) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 918844288031883336) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805189939383) (lf 81373255860236) (lf 135805189939383) (lf 135805189939383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17248755897) (lf 7969876222341210996748) (lf 77978150488493595035746308)) (node (lf 10330573028832560988180) (lf 810737553593761820) (lf 8707836081472738623544) (lf 10330573028832560988180)) (node (lf 11511025036863824265240) (lf 6641602569237720039448) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9076770979996205891734) (lf 738675560167014408) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 40133852209157) (lf 3391773) (lf 118757322850326) (lf 40133852209157)) (node (lf 88255274414891845003001860) (lf 105564659540012) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819226783) (lf 7527055294175667142684) (lf 12819226783) (lf 12819226783)) (node (lf 1843423) (lf 114359612391446) (lf 1843423) (lf 1843423))) (node (node (lf 95118293049477) (lf 3391829) (lf 129754720993336) (lf 95118293049477)) (node (lf 128105521160357) (lf 123158188548192) (lf 128105521160357) (lf 128105521160357)) (node (lf 119310502125765) (lf 900806792530427934) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676901) (lf 1044943975603830854) (lf 15906676901) (lf 15906676901))) (node (node (lf 29139004465157) (lf 878287698908119056) (lf 8781623046772594769956) (lf 29139004465157)) (node (lf 1466419) (lf 774698306382430224) (lf 1466419) (lf 1466419)) (node (lf 16040730823) (lf 864790096179003438) (lf 16040730823) (lf 16040730823)) (node (lf 16040911023) (lf 9445471630853560107016) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1089541) (lf 8658018415) (lf 129751902421006) (lf 1089541)) (node (lf 7969822186296669536392) (lf 963877533110681628) (lf 1044949475913433156) (lf 7969822186296669536392)) (node (lf 101716973658265) (lf 7379508360984463310872) (lf 101716973658265) (lf 101716973658265)) (node (lf 123709622509721) (lf 698140415009931276) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 110512261111943) (lf 3162407) (lf 9445561710542689075222) (lf 110512261111943)) (node (lf 1368103) (lf 900815587817930787) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 918839887569453084) (lf 1728707) (lf 1728707)) (node (lf 123709890961617) (lf 15570526312) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 87420906365067) (lf 3440987) (lf 130855172161606) (lf 87420906365067)) (node (lf 11745452171) (lf 117658683621460) (lf 11745452171) (lf 11745452171)) (node (lf 119311039013001) (lf 7895990182247599030312) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040927463) (lf 1108004265991782488) (lf 16040927463) (lf 16040927463))) (node (node (lf 810733704834072708) (lf 900827137522073616) (lf 9076626837863919976486) (lf 810733704834072708)) (node (lf 64324987297813) (lf 8264952072126085890064) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101206733) (lf 1008911881324986414) (lf 15101206733) (lf 15101206733)) (node (lf 16577880275) (lf 9002839845076273135624) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 11074117765) (lf 3260675) (lf 90169885884436) (lf 11074117765)) (node (lf 103914386137229) (lf 900806791725080606) (lf 9003074066341757288518) (lf 103914386137229)) (node (lf 1564851) (lf 7896125281440327368728) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 698140415144149006) (lf 1827037) (lf 1827037))) (node (node (lf 7379454317793767399556) (lf 3211577) (lf 8707908120375079010326) (lf 7379454317793767399556)) (node (lf 8486322024707362447522) (lf 900818892459933748) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1630279) (lf 6420241643651337650206) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 1153011674963247140) (lf 1892581) (lf 1892581))) (node (node (lf 6420178585566483398790) (lf 3342691) (lf 129757942218856) (lf 6420178585566483398790)) (node (lf 1062952877763674252) (lf 7895891089861657165840) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1925323) (lf 7896107275837910876200) (lf 1925323) (lf 1925323)) (node (lf 15638241481) (lf 78074452492296) (lf 15638241481) (lf 15638241481))) (node (node (lf 87421443301511) (lf 878296495538143256) (lf 8707836071577133973542) (lf 87421443301511)) (node (lf 9002857884217955877012) (lf 7896125277042280857616) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610181) (lf 963869282075836468) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443547829) (lf 1153035862943989768) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4765048839) (lf 3195149) (lf 7969741118750436147220) (lf 4765048839)) (node (lf 999903581552459926) (lf 105564391890984) (lf 9445795934007196483672) (lf 999903581552459926)) (node (lf 1548469) (lf 864783497901178908) (lf 1548469) (lf 1548469)) (node (lf 6241820701) (lf 10403086356) (lf 6241820701) (lf 6241820701))) (node (node (lf 42334217674757) (lf 3211591) (lf 135250937036836) (lf 42334217674757)) (node (lf 2751766537) (lf 100066497560630) (lf 2751766537) (lf 2751766537)) (node (lf 8486466154191170060422) (lf 6715425577628246376478) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315726437) (lf 1044936279022436408) (lf 7315726437) (lf 7315726437))) (node (node (lf 1543675923) (lf 3252619) (lf 9002758795676143108132) (lf 1543675923)) (node (lf 1071961176664260774) (lf 7379409277394614468624) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130306155323589) (lf 864791195556429868) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693645) (lf 107761266884616) (lf 7315693645) (lf 7315693645))) (node (node (lf 7896026202252887867526) (lf 89620398899224) (lf 8707746009480191049784) (lf 7896026202252887867526)) (node (lf 100617327796375) (lf 6346391613663047041048) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151174) (lf 112163071623244) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577896665) (lf 90169349013516) (lf 16577896665) (lf 16577896665))))) (node (node (node (node (lf 1335429) (lf 1153056760913395896) (lf 8781623033578455236620) (lf 1335429)) (node (lf 101715094462613) (lf 105563585536028) (lf 9445705844422462865464) (lf 101715094462613)) (node (lf 101717107974313) (lf 7895981166252251250712) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332287348821) (lf 891797947497889800) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 40134926082057) (lf 3522845) (lf 134150485868566) (lf 40134926082057)) (node (lf 125905692598437) (lf 918841537910636588) (lf 125905692598437) (lf 125905692598437)) (node (lf 1153027620231151800) (lf 6715425576528734748700) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1826975) (lf 1098963531296833558) (lf 1826975) (lf 1826975))) (node (node (lf 6346382602072256233604) (lf 3359063) (lf 108864805060676) (lf 6346382602072256233604)) (node (lf 1044936279962468516) (lf 918844288233209928) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107132035271) (lf 1008893184392724510) (lf 128107132035271) (lf 128107132035271)) (node (lf 9003074085041038983332) (lf 1107994370387132486) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 83418980840614172431630340) (lf 878294295977984016) (lf 8707908128071660404772) (lf 83418980840614172431630340)) (node (lf 16308936883) (lf 864786795630805008) (lf 16308936883) (lf 16308936883)) (node (lf 16040730767) (lf 7896017207143898185774) (lf 16040730767) (lf 16040730767)) (node (lf 909421) (lf 7969741112153366380552) (lf 909421) (lf 909421)))) (node (node (node (lf 4630585349) (lf 1720439936224313406) (lf 9445471634152094990350) (lf 4630585349)) (node (lf 237595) (lf 774708756708950046) (lf 8707836088069808390212) (lf 237595)) (node (lf 12953526441) (lf 864791194214252568) (lf 12953526441) (lf 12953526441)) (node (lf 15101272265) (lf 828747552983023628) (lf 15101272265) (lf 15101272265))) (node (node (lf 92919001325701) (lf 3309863) (lf 9445615753738217619478) (lf 92919001325701)) (node (lf 88859811084653856798556166) (lf 918829992434565166) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734412128261) (lf 900805693018800156) (lf 46734412128261) (lf 46734412128261)) (node (lf 9445746397716005191888) (lf 16510050422) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 96216999387271) (lf 3318163) (lf 14497218648) (lf 96216999387271)) (node (lf 3020251173) (lf 123151745450051) (lf 3020251173) (lf 3020251173)) (node (lf 7969930299079227113608) (lf 810740297540993064) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577847527) (lf 1071984265065775208) (lf 16577847527) (lf 16577847527))) (node (node (lf 30238247673875) (lf 107212048072720) (lf 8707745999584586399782) (lf 30238247673875)) (node (lf 99517816152213) (lf 819734302656217104) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101206673) (lf 918829987132964910) (lf 15101206673) (lf 15101206673)) (node (lf 2007157) (lf 7969876220142187741192) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13221798021) (lf 3326211) (lf 108861583835156) (lf 13221798021)) (node (lf 990895282651873428) (lf 918841536971112478) (lf 1098997070293794904) (lf 990895282651873428)) (node (lf 1466523) (lf 6346391615862070296604) (lf 1466523) (lf 1466523)) (node (lf 1827027) (lf 828747553117241358) (lf 1827027) (lf 1827027))) (node (node (lf 9597722763) (lf 3391803) (lf 9003083047152732979222) (lf 9597722763)) (node (lf 1384489) (lf 918841538447507508) (lf 1384489) (lf 1384489)) (node (lf 12027664485213765386246) (lf 7379472335485979164702) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1876131) (lf 114360350629926) (lf 1876131) (lf 1876131))) (node (node (lf 1140973577) (lf 3342697) (lf 135255768875116) (lf 1140973577)) (node (lf 3154436111) (lf 6641530507245635469328) (lf 3154436111) (lf 3154436111)) (node (lf 42336231399437) (lf 6641611587432091074604) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 6789068426640514777096) (lf 1925227) (lf 1925227))) (node (node (lf 118207768879239) (lf 810737553325326360) (lf 9445705834526858215462) (lf 118207768879239)) (node (lf 65424767508519) (lf 8265105194513416765456) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400632900) (lf 105565330767926) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986798679) (lf 9076770936559321677832) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 13355786375) (lf 3211535) (lf 9076626827968315326484) (lf 13355786375)) (node (lf 319523) (lf 918841537642201128) (lf 9445831962804215513176) (lf 319523)) (node (lf 1564735) (lf 6420241642551826022428) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 891797948303196180) (lf 15101304989) (lf 15101304989))) (node (node (lf 86321394720907) (lf 3342663) (lf 108862791794726) (lf 86321394720907)) (node (lf 57727112224777) (lf 109964048269379) (lf 57727112224777) (lf 57727112224777)) (node (lf 40136939708425) (lf 7896017198347805163550) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852630117) (lf 114362363895876) (lf 7852630117) (lf 7852630117))) (node (node (lf 12013723795) (lf 3187075) (lf 7305739405685070168100) (lf 12013723795)) (node (lf 8781505959233624260750) (lf 8264852992934283558928) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629957) (lf 8264961094718503436332) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726061) (lf 127552476479496) (lf 15906726061) (lf 15906726061))) (node (node (lf 13745439023113) (lf 1008889885857701912) (lf 7969885253729721565240) (lf 13745439023113)) (node (lf 135801968320663) (lf 864778000074522648) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748167) (lf 123158187999316) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249001657) (lf 118756651761676) (lf 17249001657) (lf 17249001657))))) (node (node (node (node (lf 1335431) (lf 17248985325) (lf 8781713105571002810380) (lf 1335431)) (node (lf 119309428007063) (lf 900805692213452828) (lf 9445804923614265196600) (lf 119309428007063)) (node (lf 106115288719513) (lf 864786796167675928) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287348761) (lf 1044920334828765192) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 79791760605869319544422404) (lf 3490079) (lf 9445471638550141501462) (lf 79791760605869319544422404)) (node (lf 125906229502117) (lf 1008900880973979692) (lf 125906229502117) (lf 125906229502117)) (node (lf 1597507) (lf 810733700471226396) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348696) (lf 12349300792) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7527046286980775231620) (lf 3490135) (lf 129755526299716) (lf 7527046286980775231620)) (node (lf 1044936279962452104) (lf 963880284506996808) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128106595147913) (lf 7379472340983537303592) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274567) (lf 127557308735592) (lf 7047274567) (lf 7047274567))) (node (node (lf 86321931657349) (lf 783705503086960656) (lf 9445804912619148918820) (lf 86321931657349)) (node (lf 8929043885775664726162) (lf 7895990169053459496976) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16040845455) (lf 7527091332868290822190) (lf 16040845455) (lf 16040845455)) (node (lf 893033) (lf 9076545756577952743432) (lf 893033) (lf 893033)))) (node (node (node (lf 2483200005) (lf 2105537) (lf 8707836058382994440206) (lf 2483200005)) (node (lf 1269907) (lf 810737553727979550) (lf 9003074065242245660740) (lf 1269907)) (node (lf 516157) (lf 918839887301017624) (lf 516157) (lf 516157)) (node (lf 1008925627905540248) (lf 972862741059141644) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 110511187435657) (lf 3244337) (lf 1062963871335940118) (lf 110511187435657)) (node (lf 96218610196615) (lf 963865983540641827) (lf 96218610196615) (lf 96218610196615)) (node (lf 97926681115943859833552900) (lf 963856087936303132) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843877) (lf 882795697320525860) (lf 843877) (lf 843877))) (node (node (lf 11745239183) (lf 3473761) (lf 16510484598) (lf 11745239183)) (node (lf 59926403915789) (lf 5756068777307456864272) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443753096) (lf 7896026211044618059816) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781927) (lf 1099008061853302892) (lf 16577781927) (lf 16577781927))) (node (node (lf 30238650327059) (lf 1008913528579162128) (lf 7969885243834116915238) (lf 30238650327059)) (node (lf 134702591025317) (lf 918839886764146704) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728595) (lf 7379517383576880857140) (lf 1728595) (lf 1728595)) (node (lf 13724904574675183108148) (lf 7969885227341442498568) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1543577607) (lf 3514795) (lf 129752305074196) (lf 1543577607)) (node (lf 10551960965571011592206) (lf 963857187447791646) (lf 1099008065410072684) (lf 10551960965571011592206)) (node (lf 4094074909) (lf 864778000342958108) (lf 4094074909) (lf 4094074909)) (node (lf 1728667) (lf 972862741193359374) (lf 1728667) (lf 1728667))) (node (node (lf 13624270987) (lf 3547567) (lf 101166076067876) (lf 13624270987)) (node (lf 57727112241189) (lf 1008905279020490804) (lf 57727112241189) (lf 57727112241189)) (node (lf 14430052551) (lf 6641611579735509680158) (lf 14430052551) (lf 14430052551)) (node (lf 1892515) (lf 1071947981182058534) (lf 1892515) (lf 1892515))) (node (node (lf 114908697059465) (lf 3482023) (lf 135256305746036) (lf 114908697059465)) (node (lf 91277957943849737030778894) (lf 7895909104260166680592) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12249124496039062568972) (lf 8264925065921484406828) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040960235) (lf 8707529810309797806088) (lf 16040960235) (lf 16040960235))) (node (node (lf 118209782145171) (lf 105564056256536) (lf 9445795906519405789222) (lf 118209782145171)) (node (lf 93694038668630720082395158) (lf 6641530511643681980440) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726246480931749908) (lf 7896107283534492270646) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880247) (lf 9003074032256896827400) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11208417415) (lf 3162391) (lf 9002983966861419020308) (lf 11208417415)) (node (lf 1368227) (lf 1008913530189774888) (lf 1368227) (lf 1368227)) (node (lf 4228243487) (lf 7527046286976412385308) (lf 4228243487) (lf 4228243487)) (node (lf 1826911) (lf 1062934734143586324) (lf 1826911) (lf 1826911))) (node (node (lf 112710479093899) (lf 3244363) (lf 130853024677926) (lf 112710479093899)) (node (lf 57728185999369) (lf 112163273834572) (lf 57728185999369) (lf 57728185999369)) (node (lf 57730333745221) (lf 7527091324072197799966) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564517) (lf 1062957274601717828) (lf 7852564517) (lf 7852564517))) (node (node (lf 1220629) (lf 3383707) (lf 7305793448880598712356) (lf 1220629)) (node (lf 3154452497) (lf 7379454313390888255504) (lf 3154452497) (lf 3154452497)) (node (lf 8117504253868195217548) (lf 963875884916981804) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307497500845) (lf 135249057988616) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 48929945346057) (lf 756694358065217564) (lf 9076689898154307928120) (lf 48929945346057)) (node (lf 9076626847213796245654) (lf 7895918115857467949080) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441649815) (lf 963882476215369804) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248985321) (lf 135249326424076) (lf 17248985321) (lf 17248985321)))))) (node (node (node (node (node (lf 90119) (lf 16443449529) (lf 7305739392490930634764) (lf 90119)) (node (lf 48932092846089) (lf 783712101566103580) (lf 1098992670636671032) (lf 48932092846089)) (node (lf 31339772813337) (lf 756688305919426584) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002144061571270) (lf 698139315229851656) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 13745036271623) (lf 3424537) (lf 107762206408726) (lf 13745036271623)) (node (lf 88253503491431971867082756) (lf 878300894926897196) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575583) (lf 6715398554930970476572) (lf 12953575583) (lf 12953575583)) (node (lf 6376054815) (lf 747682760361295894) (lf 6376054815) (lf 6376054815))) (node (node (lf 95118293082253) (lf 3457357) (lf 13960151096) (lf 95118293082253)) (node (lf 128105521160359) (lf 117660629778499) (lf 128105521160359) (lf 128105521160359)) (node (lf 12101460469257547055112) (lf 963875883977457694) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15638241445) (lf 1153029267149291588) (lf 15638241445) (lf 15638241445))) (node (node (lf 29139004497941) (lf 3539327) (lf 8707755005684329529380) (lf 29139004497941)) (node (lf 368657) (lf 864785696119160848) (lf 368657) (lf 368657)) (node (lf 14027415751) (lf 7896125292435443646508) (lf 14027415751) (lf 14027415751)) (node (lf 909415) (lf 7305649318299359805448) (lf 909415) (lf 909415)))) (node (node (node (lf 1335443) (lf 140753864720572) (lf 108861181181966) (lf 1335443)) (node (lf 828746454143238280) (lf 85767544659996) (lf 9002902928456405270596) (lf 828746454143238280)) (node (lf 106115288703145) (lf 8264925054926368129048) (lf 106115288703145) (lf 106115288703145)) (node (lf 53332287234073) (lf 1153006725885853704) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 110510650499207) (lf 3260709) (lf 7969822184643240591382) (lf 110510650499207)) (node (lf 8412490009117514285188) (lf 105564794544174) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1614019) (lf 819740899725983772) (lf 1614019) (lf 1614019)) (node (lf 123710025179345) (lf 1704091) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 25840603766799) (lf 3342681) (lf 118760544075846) (lf 25840603766799)) (node (lf 11745468587) (lf 963882483530252364) (lf 11745468587) (lf 11745468587)) (node (lf 119310502109321) (lf 864786797241417768) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986798663) (lf 140751448268928) (lf 7986798663) (lf 7986798663))) (node (node (lf 702645114753925252) (lf 105562780491792) (lf 8707691956389057855526) (lf 702645114753925252)) (node (lf 64325255864357) (lf 7527082309176361648144) (lf 64325255864357) (lf 64325255864357)) (node (lf 1071978771065127054) (lf 918839888777412654) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16577896691) (lf 7969822176946659196936) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 11074084997) (lf 3195139) (lf 8781713106670514438158) (lf 11074084997)) (node (lf 10478164998020038606868) (lf 105564056305694) (lf 1044949476047650886) (lf 10478164998020038606868)) (node (lf 1548467) (lf 900803493995544600) (lf 1548467) (lf 1548467)) (node (lf 778315) (lf 1107970729880502284) (lf 778315) (lf 778315))) (node (node (lf 7379454313395251101828) (lf 3408183) (lf 8781623039076013375510) (lf 7379454313395251101828)) (node (lf 100617059360903) (lf 105565196288035) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412634141899923931268) (lf 7379454321087469649950) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843811) (lf 1071946881670430756) (lf 843811) (lf 843811))) (node (node (lf 10671480967) (lf 3195235) (lf 134154915053656) (lf 10671480967)) (node (lf 846771849111306380) (lf 864774701002719248) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1679563) (lf 963875884648546344) (lf 1679563) (lf 1679563)) (node (lf 13282128667113555558440) (lf 1153056754939986038) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 87421443301523) (lf 878288798956634136) (lf 972891879862108198) (lf 87421443301523)) (node (lf 9002857885867424759972) (lf 7896107262643771342864) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1089988771729391762) (lf 963875885453852724) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662517) (lf 1044949471886901256) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 4764852231) (lf 3260681) (lf 6125057704176870785044) (lf 4764852231)) (node (lf 105014031999119) (lf 878296496611885096) (lf 8781695132953935151192) (lf 105014031999119)) (node (lf 1581245) (lf 6420223628153316507676) (lf 1581245) (lf 1581245)) (node (lf 6510321741) (lf 1153006726288506894) (lf 6510321741) (lf 6510321741))) (node (node (lf 42334217707533) (lf 3293509) (lf 129753378816036) (lf 42334217707533)) (node (lf 57728185999399) (lf 900819985864613942) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503909063) (lf 783713202218582046) (lf 15503909063) (lf 15503909063)) (node (lf 1990819) (lf 891813891691561016) (lf 1990819) (lf 1990819))) (node (node (lf 114358941237388) (lf 3342709) (lf 7969741127546529169444) (lf 114358941237388)) (node (lf 131403384938639) (lf 6641539514444890226704) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871749) (lf 810742496564248620) (lf 130305886871749) (lf 130305886871749)) (node (lf 1071986469458493610) (lf 90169080578056) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 6715326495144419672198) (lf 900827138058944536) (lf 7305793459875714990136) (lf 6715326495144419672198)) (node (lf 101717107859607) (lf 702645110390882328) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254295) (lf 109964048367688) (lf 65426915254295) (lf 65426915254295)) (node (lf 1112522164304265398) (lf 6051198665889813790732) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1106053) (lf 15638143161) (lf 8707745985290935238668) (lf 1106053)) (node (lf 10330573028832560988168) (lf 878300893853155356) (lf 8781623057767711047736) (lf 10330573028832560988168)) (node (lf 1405154423445192728) (lf 864785696656031768) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 9076798002144061472918) (lf 747682759421771784) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 22541666230281) (lf 3440925) (lf 127553416003606) (lf 22541666230281)) (node (lf 88255274414894044026257412) (lf 107215270019116) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 864796144030826654) (lf 783712102706954268) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101321375) (lf 972862741730230294) (lf 15101321375) (lf 15101321375))) (node (node (lf 112710479093893) (lf 3424597) (lf 130854232637496) (lf 112710479093893)) (node (lf 128104447385737) (lf 123158187999299) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147973) (lf 7896107270340352737310) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 1062958374113345606) (lf 16443547845) (lf 16443547845))) (node (node (lf 46731190509573) (lf 734173610343907344) (lf 9002983975657512042532) (lf 46731190509573)) (node (lf 3691421747) (lf 7895981161854204739600) (lf 3691421747) (lf 3691421747)) (node (lf 14027382927) (lf 7379508373079091216430) (lf 14027382927) (lf 14027382927)) (node (lf 131407344877742) (lf 6789149491433807593480) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 872488965) (lf 1720445434319454302) (lf 130851414065166) (lf 872488965)) (node (lf 972878684850667656) (lf 1008895937198424092) (lf 1062963874422947908) (lf 972878684850667656)) (node (lf 12416622761) (lf 810731501447970840) (lf 12416622761) (lf 12416622761)) (node (lf 14564384969) (lf 10403020812) (lf 14564384969) (lf 14564384969))) (node (node (lf 84122371432581) (lf 3211559) (lf 936856484699471894) (lf 84122371432581)) (node (lf 30239724216359) (lf 900815593925050414) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 105563585937436) (lf 1613893) (lf 1613893)) (node (lf 141302345474265) (lf 15838961772) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 96216999387275) (lf 3473755) (lf 134153707094086) (lf 96216999387275)) (node (lf 15772016811) (lf 117653516222531) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035209) (lf 8264925063722461151272) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577798375) (lf 1153040260453302299) (lf 16577798375) (lf 16577798375))) (node (node (lf 810733705035423876) (lf 918823943845543952) (lf 7305793449980110340134) (lf 810733705035423876)) (node (lf 93089501971846011145191444) (lf 864791193677381648) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14027432081) (lf 7527172397661583638574) (lf 14027432081) (lf 14027432081)) (node (lf 16577880243) (lf 9076626821371245559816) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 91269397528596) (lf 13221601413)) (node (lf 121506572181645) (lf 900827138461597726) (lf 9445795924111591833670) (lf 121506572181645)) (node (lf 1564843) (lf 963853888913047576) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 10403037198) (lf 1810643) (lf 1810643))) (node (node (lf 1138699) (lf 3277113) (lf 8781713111068560949270) (lf 1138699)) (node (lf 8486285992611741450374) (lf 900818886352986164) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687899719) (lf 6641602572536254922782) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925349) (lf 828753601303609382) (lf 1925349) (lf 1925349))) (node (node (lf 1187857) (lf 3178857) (lf 134155988795496) (lf 1187857)) (node (lf 8707709974640019669132) (lf 8264825971336519286800) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663115) (lf 8265042157312772997160) (lf 1663115) (lf 1663115)) (node (lf 15638241449) (lf 81372987424776) (lf 15638241449) (lf 15638241449))) (node (node (lf 100615985504407) (lf 783709901133471768) (lf 8781623047872106397734) (lf 100615985504407)) (node (lf 9002857885867424645268) (lf 8265060158517142978576) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972254741) (lf 1008905279020630068) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443547829) (lf 8560262102494514708488) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 9597689991) (lf 3244301) (lf 9076545763175022510100) (lf 9597689991)) (node (lf 999903581552459918) (lf 107215269986344) (lf 9003083083436616695896) (lf 999903581552459918)) (node (lf 12684992669) (lf 7379454319987958022172) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 738675560972320788) (lf 6241755165) (lf 6241755165))) (node (node (lf 42334217805837) (lf 3227975) (lf 140748495257636) (lf 42334217805837)) (node (lf 7046766629) (lf 100061195821110) (lf 7046766629) (lf 7046766629)) (node (lf 1646665) (lf 864790095105261598) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 1071957876786708536) (lf 7852597349) (lf 7852597349))) (node (node (lf 10134659219) (lf 3277175) (lf 9076545771971115532324) (lf 10134659219)) (node (lf 1071952929991475342) (lf 7526983229984559317008) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912724033677) (lf 7379517379178834346028) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315497005) (lf 108860778528776) (lf 7315497005) (lf 7315497005))) (node (node (lf 7896026205551489900678) (lf 83568521404440) (lf 8781532985775163473976) (lf 7896026205551489900678)) (node (lf 135801968418983) (lf 6420178589958019465240) (lf 135801968418983) (lf 135801968418983)) (node (lf 103366625961301253300994070) (lf 963882483328925772) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577896633) (lf 107761535320076) (lf 16577896633) (lf 16577896633))))) (node (node (node (node (lf 1597573) (lf 1108019664322756792) (lf 9002983962463372509196) (lf 1597573)) (node (lf 119307280507029) (lf 105563585798172) (lf 8781713129760258621496) (lf 119307280507029)) (node (lf 101717107974297) (lf 8264916047727113371672) (lf 101717107974297) (lf 101717107974297)) (node (lf 48934106603593) (lf 114359612276744) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 79790579942186610048679940) (lf 3359007) (lf 135249997512726) (lf 79790579942186610048679940)) (node (lf 99517145063557) (lf 94568939421740) (lf 99517145063557) (lf 99517145063557)) (node (lf 140750441922748) (lf 864790094971043868) (lf 140750441922748) (lf 140750441922748)) (node (lf 1843297) (lf 1153006726825377814) (lf 1843297) (lf 1843297))) (node (node (lf 7526974222789667537028) (lf 3408215) (lf 13960249412) (lf 7526974222789667537028)) (node (lf 1044928033423917192) (lf 109962102210632) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912455614601) (lf 6420241649148895789096) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892455) (lf 1153030364848504859) (lf 1892455) (lf 1892455))) (node (node (lf 86321931657363) (lf 774708755769425936) (lf 9445777891021384646692) (lf 86321931657363)) (node (lf 12282388627) (lf 7379481334988652527632) (lf 12282388627) (lf 12282388627)) (node (lf 13624729743) (lf 8264952088618760306734) (lf 13624729743) (lf 13624729743)) (node (lf 8657952873) (lf 8707610875103090622472) (lf 8657952873) (lf 8657952873)))) (node (node (node (lf 1409392645) (lf 2105473) (lf 7969822180245194080270) (lf 1409392645)) (node (lf 253979) (lf 878296495940796446) (lf 9002983993249698086980) (lf 253979)) (node (lf 12953526425) (lf 819738700702728216) (lf 12953526425) (lf 12953526425)) (node (lf 123709622395033) (lf 882790748511567884) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 110511187370117) (lf 3326247) (lf 9445624760937472376854) (lf 110511187370117)) (node (lf 88859811120682653817520134) (lf 918841538044854318) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 55530505150469) (lf 8265042150715703230492) (lf 55530505150469) (lf 55530505150469)) (node (lf 1013431976714764496) (lf 17181139072) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9731956871) (lf 3375457) (lf 15570960488) (lf 9731956871)) (node (lf 3020201997) (lf 123158389325908) (lf 3020201997) (lf 3020201997)) (node (lf 8560226109437932765320) (lf 8264952085320225423400) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911047) (lf 1099005862830047336) (lf 16040911047) (lf 16040911047))) (node (node (lf 30238650343447) (lf 963877532305375248) (lf 8781532975879558823974) (lf 30238650343447)) (node (lf 134702322573477) (lf 7896026197850478526480) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912724066449) (lf 7896125293534955274286) (lf 114912724066449) (lf 114912724066449)) (node (lf 1675403390463279188) (lf 8707745983091911983112) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 7231862348606289805445) (lf 3350935) (lf 13959856148) (lf 7231862348606289805445)) (node (lf 990895282651873420) (lf 89620801552414) (lf 1153040265822339160) (lf 990895282651873420)) (node (lf 1400987) (lf 6420178592157042720796) (lf 1400987) (lf 1400987)) (node (lf 1827019) (lf 882790748645785614) (lf 1827019) (lf 1827019))) (node (node (lf 11476770955) (lf 3506491) (lf 9445804904922567524374) (lf 11476770955)) (node (lf 2751782949) (lf 98966985932852) (lf 2751782949) (lf 2751782949)) (node (lf 12027736542807803314182) (lf 774706002963824670) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925351) (lf 972868789379727398) (lf 1925351) (lf 1925351))) (node (node (lf 1140957193) (lf 3195245) (lf 140753327095916) (lf 1140957193)) (node (lf 7449468967) (lf 6715317483540607893520) (lf 7449468967) (lf 7449468967)) (node (lf 59928551661581) (lf 864786797509853228) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 7231790284410349322248) (lf 7449976939) (lf 7449976939))) (node (node (lf 118209782161559) (lf 810731500307120152) (lf 9445777892120896274470) (lf 118209782161559)) (node (lf 65424767508503) (lf 5829873772398985314328) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762089264516544363790356) (lf 963875885588070454) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986667575) (lf 9445705818034183798792) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 10134610055) (lf 3244303) (lf 8560172037099036901396) (lf 10134610055)) (node (lf 352291) (lf 107213658685480) (lf 9003074085033454960744) (lf 352291)) (node (lf 4228309039) (lf 6715389547731715719196) (lf 4228309039) (lf 4228309039)) (node (lf 1810637) (lf 114359612375060) (lf 1810637) (lf 1810637))) (node (node (lf 95117487743115) (lf 3375433) (lf 13960003622) (lf 95117487743115)) (node (lf 3825541129) (lf 109964250579016) (lf 3825541129) (lf 3825541129)) (node (lf 57730333745223) (lf 8264952079822667284510) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693637) (lf 972885277557686299) (lf 7315693637) (lf 7315693637))) (node (node (lf 14161207443) (lf 3219847) (lf 7969822192339821985828) (lf 14161207443)) (node (lf 3154485289) (lf 6346436645261274316816) (lf 3154485289) (lf 3154485289)) (node (lf 121509793800333) (lf 900825490133680172) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307900154029) (lf 129751499767816) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 31337759301653) (lf 734173611149213724) (lf 8707755016679445807160) (lf 31337759301653)) (node (lf 7010591510958326464662) (lf 7379409281792660979736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748119) (lf 1008923977160851542) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577798361) (lf 127552744914956) (lf 16577798361) (lf 16577798361))))) (node (node (node (node (lf 1597575) (lf 17248985309) (lf 9445795892225754628108) (lf 1597575)) (node (lf 101715094446217) (lf 900827138327379996) (lf 9076897063737167347768) (lf 101715094446217)) (node (lf 12953526455) (lf 7379481339386699038744) (lf 12953526455) (lf 12953526455)) (node (lf 48934106505241) (lf 1062934733338279944) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 79791760605869320014209030) (lf 3522847) (lf 936839992024809494) (lf 79791760605869320014209030)) (node (lf 125905692565637) (lf 810743601377476654) (lf 125905692565637) (lf 125905692565637)) (node (lf 565315) (lf 7896017197248293535772) (lf 565315) (lf 565315)) (node (lf 12987084341976450695256) (lf 13153894427) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 7527046286980976582788) (lf 3539287) (lf 134153572876356) (lf 7527046286980976582788)) (node (lf 1400875) (lf 112161125466188) (lf 1400875) (lf 1400875)) (node (lf 119311039013061) (lf 7527046293573482151976) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047274535) (lf 129756331991148) (lf 7047274535) (lf 7047274535))) (node (node (lf 99516339658901) (lf 783715955024183312) (lf 7231952430489609371686) (lf 99516339658901)) (node (lf 1482805) (lf 8264925050528321617936) (lf 1482805) (lf 1482805)) (node (lf 1071978771065159878) (lf 819750795330633774) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1056877) (lf 9445480638052814864392) (lf 1056877) (lf 1056877)))) (node (node (node (lf 4630683653) (lf 17248821441) (lf 8781623034677966864398) (lf 4630683653)) (node (lf 1269899) (lf 810734798842003486) (lf 9445795923012080205892) (lf 1269899)) (node (lf 499763) (lf 105563317501976) (lf 499763) (lf 499763)) (node (lf 778333) (lf 1044920335097200652) (lf 778333) (lf 778333))) (node (node (lf 110512261177481) (lf 3375413) (lf 1071971070590697494) (lf 110512261177481)) (node (lf 127005338443943) (lf 963877534318641198) (lf 127005338443943) (lf 127005338443943)) (node (lf 112713432342661) (lf 1008892084881096732) (lf 112713432342661) (lf 112713432342661)) (node (lf 942181) (lf 891802896575283236) (lf 942181) (lf 942181))) (node (node (lf 96217938911371) (lf 3490145) (lf 17181573248) (lf 96217938911371)) (node (lf 130303739125925) (lf 5829855753602429288464) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 8264961092519480180776) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 1099009161364930670) (lf 15503777959) (lf 15503777959))) (node (node (lf 47830836371475) (lf 734172511369134104) (lf 8707755006783841157158) (lf 47830836371475)) (node (lf 134702591025301) (lf 105562780631056) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839167571) (lf 8264961099116549947444) (lf 5839167571) (lf 5839167571)) (node (lf 13724904574675183108148) (lf 8560181037701221892104) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 130851816718356) (lf 2617319431)) (node (lf 10551960982613777399830) (lf 963877533244899358) (lf 1153052360450244718) (lf 10551960982613777399830)) (node (lf 4094009373) (lf 7379409283991684235292) (lf 4094009373) (lf 4094009373)) (node (lf 1663131) (lf 1044920335231418382) (lf 1663131) (lf 1663131))) (node (node (lf 7453250302387237781643) (lf 3178821) (lf 108862657576996) (lf 7453250302387237781643)) (node (lf 3825541159) (lf 105565330522147) (lf 3825541159) (lf 3825541159)) (node (lf 15503794375) (lf 6715398556030482104350) (lf 15503794375) (lf 15503794375)) (node (lf 1990891) (lf 1098969578946330662) (lf 1990891) (lf 1990891))) (node (node (lf 114908697043081) (lf 3178869) (lf 140753863966836) (lf 114908697043081)) (node (lf 131403384971431) (lf 8264843985735028801552) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249124504285601153036) (lf 6715425585324827770924) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15906726091) (lf 9002677715489687502856) (lf 15906726091) (lf 15906726091))) (node (node (lf 100615985488007) (lf 105563317362712) (lf 9003083055948826001446) (lf 100615985488007)) (node (lf 93696104730989123407855638) (lf 6715317487938654404632) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400518164) (lf 8265042165009354391606) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577781975) (lf 9003083039456151584776) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13355901063) (lf 3277079) (lf 9445705824631253565460) (lf 13355901063)) (node (lf 1400995) (lf 783720896249823267) (lf 1400995) (lf 1400995)) (node (lf 516143) (lf 774704903452196892) (lf 516143) (lf 516143)) (node (lf 6510338135) (lf 1071941933398343700) (lf 6510338135) (lf 6510338135))) (node (node (lf 112711552835723) (lf 3293515) (lf 135251071254566) (lf 112711552835723)) (node (lf 101716168335525) (lf 12885590051) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933166948361) (lf 819741999237611550) (lf 48933166948361) (lf 48933166948361)) (node (lf 6778560549) (lf 1071964473856475204) (lf 6778560549) (lf 6778560549))) (node (node (lf 15944596496403) (lf 3408255) (lf 7969876235535350530084) (lf 15944596496403)) (node (lf 385065) (lf 7895963147455695224848) (lf 385065) (lf 385065)) (node (lf 8707800064226900869260) (lf 1008911881190768684) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906480301) (lf 140746616209416) (lf 15906480301) (lf 15906480301))) (node (node (lf 48932092846103) (lf 878294296783290396) (lf 9445624779629170049080) (lf 48932092846103)) (node (lf 9076653869361651826838) (lf 8264852997332330070040) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 1008918473160163404) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248985305) (lf 140746884644876) (lf 17248985305) (lf 17248985305)))))) (node (node (node (node (node (lf 155655) (lf 17248887001) (lf 9002839847275296391180) (lf 155655)) (node (lf 10330428896601853558792) (lf 878297595318222876) (lf 1107999869891428408) (lf 10330428896601853558792)) (node (lf 31339772715033) (lf 8264898033328603856920) (lf 31339772715033) (lf 31339772715033)) (node (lf 8191327264458147414166) (lf 698140414741495816) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 40133315338247) (lf 3522841) (lf 108861718052886) (lf 40133315338247)) (node (lf 88255274414894044227608610) (lf 819749701120606252) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819292335) (lf 864786796436111388) (lf 12819292335) (lf 12819292335)) (node (lf 778271) (lf 882790749182656534) (lf 778271) (lf 778271))) (node (node (lf 112710479126669) (lf 3490125) (lf 118759604551736) (lf 112710479126669)) (node (lf 128104447402121) (lf 117660831973462) (lf 128104447402121) (lf 128104447402121)) (node (lf 12101532535098123534344) (lf 1008911880251244574) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16443613413) (lf 114362498113606) (lf 16443613413) (lf 16443613413))) (node (node (lf 46731190542357) (lf 107214463729699) (lf 9445624768634053771300) (lf 46731190542357)) (node (lf 335889) (lf 7379472327789397770256) (lf 335889) (lf 335889)) (node (lf 14027415695) (lf 8265060173910305767468) (lf 14027415695) (lf 14027415695)) (node (lf 909359) (lf 8707601867903835865096) (lf 909359) (lf 909359)))) (node (node (node (lf 1597587) (lf 140753327849660) (lf 13959806990) (lf 1597587)) (node (lf 972861642219094152) (lf 107212853379100) (lf 9445624786226239815748) (lf 972861642219094152)) (node (lf 106115288703129) (lf 6715425574329711493144) (lf 106115288703129) (lf 106115288703129)) (node (lf 12691760790363645214744) (lf 698136016963354636) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 92919001325703) (lf 3309861) (lf 8707691947592964833302) (lf 92919001325703)) (node (lf 8412526037914533249156) (lf 105564793757742) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630403) (lf 7896026204447548293148) (lf 1630403) (lf 1630403)) (node (lf 141302345490649) (lf 14496235547) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 81604190059559036492267526) (lf 3359067) (lf 127556637229126) (lf 81604190059559036492267526)) (node (lf 11611234443) (lf 1008918473160097859) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 7379481348182792060968) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798631) (lf 1044953871208480856) (lf 7986798631) (lf 7986798631))) (node (node (lf 810733705035423890) (lf 107215269789712) (lf 8781478932684030279718) (lf 810733705035423890)) (node (lf 64325255864341) (lf 810727103401459728) (lf 64325255864341) (lf 64325255864341)) (node (lf 1071978770662473870) (lf 105564793897006) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16443662547) (lf 8707691939896383438856) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 9445831922122285285390) (lf 13221568645)) (node (lf 10478164998020038606860) (lf 105563720015902) (lf 8707836089169320017990) (lf 10478164998020038606860)) (node (lf 1548459) (lf 7896107267041817853976) (lf 1548459) (lf 1548459)) (node (lf 680011) (lf 1153006726154289164) (lf 680011) (lf 680011))) (node (node (lf 7379454317793297612932) (lf 3424567) (lf 9002983967960930648086) (lf 7379454317793297612932)) (node (lf 127005875364007) (lf 105565196410932) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026930679425286276) (lf 756691604454309918) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 942187) (lf 1098968479434702884) (lf 942187) (lf 942187))) (node (node (lf 11745222791) (lf 3260771) (lf 135254426697816) (lf 11745222791)) (node (lf 1062952877763674276) (lf 7379382255796850196496) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15772262603) (lf 1008911880922333224) (lf 15772262603) (lf 15772262603)) (node (lf 15638257865) (lf 76974940848136) (lf 15638257865) (lf 15638257865))) (node (node (lf 100615582834835) (lf 878294296514854936) (lf 1107999868683468838) (lf 100615582834835)) (node (lf 9002857885867424759956) (lf 8265042144118633463824) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972369477) (lf 1008911881727639604) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007269) (lf 1062963870396416008) (lf 2007269) (lf 2007269)))) (node (node (node (lf 2617434119) (lf 3293449) (lf 8707601874500905631764) (lf 2617434119)) (node (lf 855771350710796430) (lf 783718705078321192) (lf 9445777919608686968920) (lf 855771350710796430)) (node (lf 12685058221) (lf 6641584557038233780252) (lf 12685058221) (lf 12685058221)) (node (lf 6510321693) (lf 698140415546802196) (lf 6510321693) (lf 6510321693))) (node (node (lf 24740957888517) (lf 3342661) (lf 130852890460196) (lf 24740957888517)) (node (lf 57727112241161) (lf 900827140072210486) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430036103) (lf 7895990176750040891422) (lf 14430036103) (lf 14430036103)) (node (lf 8929278100447367282850) (lf 114361558589496) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 114358941237384) (lf 3162487) (lf 8707610890496253411364) (lf 114358941237384)) (node (lf 131404458745999) (lf 6715326490739862650896) (lf 131404458745999) (lf 131404458745999)) (node (lf 112713566560397) (lf 7896017206044386557996) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 91268592222216) (lf 1941613) (lf 1941613))) (node (node (lf 7895918115861830975622) (lf 918817891968114712) (lf 936856486981173304) (lf 7895918115861830975622)) (node (lf 135802102669479) (lf 7895909108658213191704) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003799) (lf 963880284305670216) (lf 65426781003799) (lf 65426781003799)) (node (lf 17249001717) (lf 936830095748923404) (lf 17249001717) (lf 17249001717))))) (node (node (node (node (lf 1138821) (lf 1153056760913527000) (lf 1153035863212425228) (lf 1138821)) (node (lf 10330573028832560971784) (lf 819744752848519196) (lf 9002983986652628320312) (lf 10330573028832560971784)) (node (lf 1405154423310975000) (lf 7379472332187444281368) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 9076798001593970114710) (lf 828747552714588168) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 40133852274697) (lf 3473693) (lf 129752439291926) (lf 40133852274697)) (node (lf 99517413531813) (lf 900827139401121836) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115624304824) (lf 7895990175650529263644) (lf 106115624304824) (lf 106115624304824)) (node (lf 1827031) (lf 1044920335768289302) (lf 1827031) (lf 1827031))) (node (node (lf 112711552835717) (lf 3473749) (lf 135252279214136) (lf 112711552835717)) (node (lf 128105521160329) (lf 123158390112352) (lf 128105521160329) (lf 128105521160329)) (node (lf 110514274869385) (lf 918821191039942686) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547813) (lf 1071965573368102982) (lf 16443547813) (lf 16443547813))) (node (node (lf 46732801187861) (lf 878288798419763216) (lf 9076770951952484466724) (lf 46732801187861)) (node (lf 12282405043) (lf 6641611572038928285712) (lf 12282405043) (lf 12282405043)) (node (lf 16040845521) (lf 7527082325669036064814) (lf 16040845521) (lf 16040845521)) (node (lf 7449976937) (lf 7231871349203642138632) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 1409359877) (lf 1720445434319323198) (lf 135249460641806) (lf 1409359877)) (node (lf 972878684850651272) (lf 1008892084880957468) (lf 1098992671441977412) (lf 972878684850651272)) (node (lf 12416622745) (lf 7896017195049270280216) (lf 12416622745) (lf 12416622745)) (node (lf 119311441666201) (lf 738675560435449868) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 92918464454789) (lf 3227943) (lf 8707745990788493377558) (lf 92918464454789)) (node (lf 88858040197222780681601030) (lf 900815587818102830) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 46734412161093) (lf 963875883843239964) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345474257) (lf 15973179502) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9731956875) (lf 3490139) (lf 135253218738246) (lf 9731956875)) (node (lf 8633859947400709554314) (lf 117660831105108) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906121) (lf 864790095776350248) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257863) (lf 1153040262265569368) (lf 15638257863) (lf 15638257863))) (node (node (lf 1237015) (lf 918841536031588368) (lf 936856485773213734) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 7379517363785671557136) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101206729) (lf 900815588623450158) (lf 15101206729) (lf 15101206729)) (node (lf 16309182643) (lf 9445561702846107680776) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 11074183301) (lf 3293443) (lf 101165002326036) (lf 11074183301)) (node (lf 846763051944411276) (lf 918823944785068062) (lf 9445831952908610863174) (lf 846763051944411276)) (node (lf 1564827) (lf 1008889885857841176) (lf 1564827) (lf 1564827)) (node (lf 1810635) (lf 738675560569667598) (lf 1810635) (lf 1810635))) (node (node (lf 1006739467) (lf 3326265) (lf 9003074039953478221846) (lf 1006739467)) (node (lf 8486322021408760414342) (lf 918833290969448500) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 47833655336967) (lf 6715389548831227346974) (lf 47833655336967) (lf 47833655336967)) (node (lf 1990885) (lf 882796796832153638) (lf 1990885) (lf 1990885))) (node (node (lf 9346855575561) (lf 3211625) (lf 135255500439656) (lf 9346855575561)) (node (lf 1062952877763625100) (lf 5829873768000938803216) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679437) (lf 918826688598081576) (lf 1679437) (lf 1679437)) (node (lf 15638012073) (lf 6051198663690790535176) (lf 15638012073) (lf 15638012073))) (node (node (lf 118208171548823) (lf 783715955561054232) (lf 9002983976757023670310) (lf 118208171548823)) (node (lf 1499191) (lf 963849490866536464) (lf 1499191) (lf 1499191)) (node (lf 64327403610133) (lf 900825490804768822) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023543) (lf 8707836055084459556872) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10134560903) (lf 3293453) (lf 7231952420594004721684) (lf 10134560903)) (node (lf 8191210140077751713934) (lf 900827139132686376) (lf 9076870059731589120088) (lf 8191210140077751713934)) (node (lf 1548461) (lf 756690504942682140) (lf 1548461) (lf 1548461)) (node (lf 15101305037) (lf 747682760227078164) (lf 15101305037) (lf 15101305037))) (node (node (lf 80999653353768227677749252) (lf 3260743) (lf 101166210285606) (lf 80999653353768227677749252)) (node (lf 31338833158153) (lf 1008906383028650038) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933166964805) (lf 7379508364282998194206) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258181) (lf 1107986673805738040) (lf 7047258181) (lf 7047258181))) (node (node (lf 12013707411) (lf 3309943) (lf 9445480653445977653284) (lf 12013707411)) (node (lf 1071961176664260750) (lf 711647911599128592) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130306960662733) (lf 819749695819005996) (lf 130306960662733) (lf 130306960662733)) (node (lf 13429720636300764741676) (lf 13959757832) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7896026205551422750854) (lf 107212584943640) (lf 9445615772429915291704) (lf 7896026205551422750854)) (node (lf 105015642742935) (lf 6641539518842936737816) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151126) (lf 1008918479602712652) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249001705) (lf 108861046964236) (lf 17249001705) (lf 17249001705))))) (node (node (node (node (lf 1138823) (lf 1153056760108089528) (lf 9445705820233207054348) (lf 1138823)) (node (lf 101715094462601) (lf 107215269888028) (lf 9445795916415010439224) (lf 101715094462601)) (node (lf 12416639157) (lf 6641611576436974796824) (lf 12416639157) (lf 12416639157)) (node (lf 48934106603545) (lf 972852292208517128) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 79791760533807327459983364) (lf 3408159) (lf 140747555733526) (lf 79791760533807327459983364)) (node (lf 125906229469349) (lf 107213927120940) (lf 125906229469349) (lf 125906229469349)) (node (lf 140750441922744) (lf 7379508363183486566428) (lf 140750441922744) (lf 140750441922744)) (node (lf 70925010313305) (lf 11007123492) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 7527046280383705464964) (lf 3424599) (lf 118760409858116) (lf 7527046280383705464964)) (node (lf 8560118005452542083208) (lf 109956800512067) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906183) (lf 6641602578033813061672) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449944167) (lf 1153030366660919366) (lf 7449944167) (lf 7449944167))) (node (node (lf 99516071190675) (lf 774698305241579536) (lf 8781713118765142343716) (lf 99516071190675)) (node (lf 16308953267) (lf 7527055287578597376016) (lf 16308953267) (lf 16308953267)) (node (lf 14966907023) (lf 864791195690647598) (lf 14966907023) (lf 14966907023)) (node (lf 909417) (lf 8781397851398063046664) (lf 909417) (lf 909417)))) (node (node (node (lf 2483134469) (lf 1056865) (lf 9002839848374808018958) (lf 2483134469)) (node (lf 1286299) (lf 783715955963707422) (lf 9445705851019532632132) (lf 1286299)) (node (lf 12416524441) (lf 8264961083723387158552) (lf 12416524441) (lf 12416524441)) (node (lf 15101272217) (lf 891797947766325260) (lf 15101272217) (lf 15101272217))) (node (node (lf 110512261111941) (lf 3309867) (lf 972891878788366358) (lf 110512261111941)) (node (lf 88859811120685952352403462) (lf 95668451049518) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 918820091528314908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564942040) (lf 747687708499165220) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 96217938927759) (lf 3408225) (lf 15839395948) (lf 96217938927759)) (node (lf 7315234853) (lf 1008923970718318659) (lf 7315234853) (lf 7315234853)) (node (lf 8560262138234951729288) (lf 864791195287994408) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911015) (lf 1108013062084804712) (lf 16040911015) (lf 16040911015))) (node (node (lf 47830836387863) (lf 1008895936393117712) (lf 9445615762534310641702) (lf 47830836387863)) (node (lf 134702322573461) (lf 8264961079325340647440) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085524113) (lf 963865983540953134) (lf 123709085524113) (lf 123709085524113)) (node (lf 1675403390463279156) (lf 9445615746041636225032) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 1105927) (lf 3449251) (lf 118757188632596) (lf 1105927)) (node (lf 8117414155484147122316) (lf 86867056287774) (lf 1062977069367787624) (lf 8117414155484147122316)) (node (lf 855787295240175770) (lf 6641539521041959993372) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1826971) (lf 891797947900542990) (lf 1826971) (lf 1826971))) (node (node (lf 13624254603) (lf 3522875) (lf 9445831926520331796502) (lf 13624254603)) (node (lf 31338833174565) (lf 963869282075697204) (lf 31338833174565) (lf 31338833174565)) (node (lf 98531217821732469624815622) (lf 7895981169550786134046) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 1044926383417786406) (lf 1990887) (lf 1990887))) (node (node (lf 79724190736521) (lf 3285391) (lf 135255903092846) (lf 79724190736521)) (node (lf 7449468943) (lf 864776900026007568) (lf 7449468943) (lf 7449468943)) (node (lf 12249124504285601153092) (lf 7527055302971760164908) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7315742795) (lf 7305577260705321746440) (lf 7315742795) (lf 7315742795))) (node (node (lf 100615985488019) (lf 819738699561877528) (lf 8781713119864653971494) (lf 100615985488019)) (node (lf 65424633258007) (lf 6346382606463792283672) (lf 65424633258007) (lf 65424633258007)) (node (lf 102762974726248130400632852) (lf 1008911881861857334) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13798700558169410289718) (lf 8707908112678497615880) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 11208351879) (lf 3195157) (lf 1153035863749296148) (lf 11208351879)) (node (lf 417827) (lf 1008898686447255592) (lf 9445831973799331790956) (lf 417827)) (node (lf 4228309023) (lf 864785696924467228) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 972862741596012564) (lf 14832738461) (lf 14832738461))) (node (node (lf 112709673787531) (lf 3408201) (lf 118758396592166) (lf 112709673787531)) (node (lf 7046897705) (lf 112163072270412) (lf 7046897705) (lf 7046897705)) (node (lf 48933166964745) (lf 864791194616905758) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693605) (lf 972885282054144068) (lf 7315693605) (lf 7315693605))) (node (node (lf 14161436819) (lf 3416479) (lf 9002839860469435924516) (lf 14161436819)) (node (lf 3154485265) (lf 6420223621556246741008) (lf 3154485265) (lf 3154485265)) (node (lf 130305886822541) (lf 918839888643194924) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676941) (lf 130851011411976) (lf 15906676941) (lf 15906676941))) (node (node (lf 48929945346069) (lf 711654507528044572) (lf 8781541992974418231352) (lf 48929945346069)) (node (lf 9076653869361651925158) (lf 7526983234382605828120) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610110881991) (lf 918844280784126024) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577798329) (lf 129751768203276) (lf 16577798329) (lf 16577798329))))) (node (node (node (node (lf 1204363) (lf 17248919773) (lf 81373390077966) (lf 1204363)) (node (lf 119307280490633) (lf 918820090991370268) (lf 936857587298123844) (lf 119307280490633)) (node (lf 101717107875993) (lf 7527055291976643887128) (lf 101717107875993) (lf 101717107875993)) (node (lf 53332287332425) (lf 1071941932593037320) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 79791760605869320014209028) (lf 3178789) (lf 7969741119849947774998) (lf 79791760605869320014209028)) (node (lf 125906229436549) (lf 878300895061114926) (lf 125906229436549) (lf 125906229436549)) (node (lf 581699) (lf 8264952078723155656732) (lf 581699) (lf 581699)) (node (lf 1585337444088922204) (lf 13154607172) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 1171471) (lf 3211609) (lf 135253084520516) (lf 1171471)) (node (lf 3154485291) (lf 112155823800387) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035269) (lf 7895981175048344272936) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986864231) (lf 130855843618926) (lf 7986864231) (lf 7986864231))) (node (node (lf 99516071190661) (lf 878297594512916496) (lf 7305739406784581795878) (lf 99516071190661)) (node (lf 64324987412517) (lf 6715425569931664982032) (lf 64324987412517) (lf 64324987412517)) (node (lf 999913480043151502) (lf 7896026214343152943150) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1056873) (lf 7231952413996934955016) (lf 1056873) (lf 1056873)))) (node (node (node (lf 4630814725) (lf 17248821441) (lf 9076770939857856561166) (lf 4630814725)) (node (lf 1286173) (lf 819744752982736926) (lf 9003083072441500418116) (lf 1286173)) (node (lf 499755) (lf 963875883574804504) (lf 499755) (lf 499755)) (node (lf 761939) (lf 1062934733606715404) (lf 761939) (lf 761939))) (node (node (lf 110512261243017) (lf 3391797) (lf 1107999867609726998) (lf 110512261243017)) (node (lf 100616656707719) (lf 1008901984982138926) (lf 100616656707719) (lf 100616656707719)) (node (lf 125907571875973) (lf 8265105201110486532124) (lf 125907571875973) (lf 125907571875973)) (node (lf 827427) (lf 972867689868099620) (lf 827427) (lf 827427))) (node (node (lf 10671480971) (lf 3514795) (lf 127557845188696) (lf 10671480971)) (node (lf 130303739125901) (lf 6198790635077291409424) (lf 130303739125901) (lf 130303739125901)) (node (lf 7181279307) (lf 900825489865244712) (lf 7181279307) (lf 7181279307)) (node (lf 9076870068535266164902) (lf 1108016360619688046) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 47830836371463) (lf 702645109250031640) (lf 8781541983078813581350) (lf 47830836371463)) (node (lf 103915996881045) (lf 963875883037933584) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309215443) (lf 900825490670551092) (lf 16309215443) (lf 16309215443)) (node (lf 1675403389523623988) (lf 9002902895471056437256) (lf 1675403389523623988) (lf 1675403389523623988)))) (node (node (node (lf 4764803079) (lf 3178761) (lf 134150351650836) (lf 4764803079)) (node (lf 10551960982613777399822) (lf 1008895937332641822) (lf 1153055658985128052) (lf 10551960982613777399822)) (node (lf 12953559221) (lf 711654508668895260) (lf 12953559221) (lf 12953559221)) (node (lf 999920077649821850) (lf 1062934733740933134) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 1155085) (lf 3195205) (lf 13959987236) (lf 1155085)) (node (lf 2751782921) (lf 105565331415094) (lf 2751782921) (lf 2751782921)) (node (lf 13490512007) (lf 864786796570329118) (lf 13490512007) (lf 13490512007)) (node (lf 1925315) (lf 1107976778201088038) (lf 1925315) (lf 1925315))) (node (node (lf 79724123619464) (lf 3195253) (lf 140753998184566) (lf 79724123619464)) (node (lf 131403384971407) (lf 6198817656675055681552) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939107644646129676) (lf 864790096044785708) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726059) (lf 82472499068936) (lf 15906726059) (lf 15906726059))) (node (node (lf 118208171532423) (lf 107215269855256) (lf 9076870032243798425638) (lf 118208171532423)) (node (lf 93696104730988573316399126) (lf 864776900562878488) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1761367) (lf 918834385179476022) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 9445831918823750402056) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13356032135) (lf 3326231) (lf 8707908119275567382548) (lf 13356032135)) (node (lf 1466531) (lf 783720904101576748) (lf 1466531) (lf 1466531)) (node (lf 516127) (lf 7895981168451274506268) (lf 516127) (lf 516127)) (node (lf 794719) (lf 1153006726691160084) (lf 794719) (lf 794719))) (node (node (lf 86321394720901) (lf 3375437) (lf 140748629475366) (lf 86321394720901)) (node (lf 92919941079177) (lf 12886237268) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259970569) (lf 900825489194156062) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906709733) (lf 1098986071620747332) (lf 15906709733) (lf 15906709733))) (node (node (lf 29139004465171) (lf 3441023) (lf 8707745998485074772004) (lf 29139004465171)) (node (lf 385041) (lf 8264898028930557345808) (lf 385041) (lf 385041)) (node (lf 8707854109071898132620) (lf 7527172396562072010796) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1067481769849749676) (lf 6125057697579801018376) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 31337759285257) (lf 774708756574732316) (lf 972891881070067768) (lf 31337759285257)) (node (lf 9076653868811560468630) (lf 6641584554839210524696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 8265105227498765598796) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248985273) (lf 936838891842076684) (lf 17248985273) (lf 17248985273)))))))
set_option maxRecDepth 524288 in
private def p40113 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x225a9f6c32d08ad4fae2a58764a6a74d4c46f53e9849606aa9f3c03326894f8e02893e2a7cb09cc39482b4a62f1cc498b53e38a46131a9f0c35305654f7e43493dd91b223cc9b453db893e1c942f084d6a51f003400e928ea7b34b4c47553d7926622ca9eac6dd0f194f4e3758744a7a31d1499f894ca79f0d541595345893a1be42e584b88c1b129c28793448c17182c329860ca79b1e9438686e6a797173425c53c9894a4a3a7ffc031005a3ffa623c1fb0bc6311a9e3c7250bd2135a9e2d3a300be25449e1c09b10cf24cc43353c1843201bc06343fd8e7201cc27543fb87f6112c1fe532f84e24cba9dfc8af10eb25ac43a53bd8dc61b5c9ddc5fb09d54ee6008800d03c94ede00681e690fb255c43e43cd861e14bc06443c9879a11141e453b58d1e136c30252d180fe4b429d9c1cf0d2218220f6c68b0d7107a60f6801903d14ec69d893b321c60bbc88453b385e60bec86d53b19ee63da41788f64a75f3d347bc83ab1ec94eb613c804b05414eae204840318654ea62a2859ea74f4e9c82b910703ea422a9d3d3a7209e07f482453a7840607dc84153a582da068a06dc5a50b3a036c0a553a38e361d129d0c71105514e7e39b939d8eb61e329cdc0d302254e6609f8028a72f1e042ce42d18912122c1685395890e0fd2372c6e500514e4e0b681e6a7231b2c366878c84ab08dc12a495391b2254a9c7c71d00d61d14421894c851309c401b833b0511095633c8254a71b05b40d4538b81a6052a9c4c0d3022d4a8e11c92a30cbd4e1e39d82d0a70b120c96f53838c96193c2ce49858866032a46bc9850882236c46b538187ba25fc463c971118d09b6245826ca6ff08dc12a537d8866123a9bdc0d302294de611e823702294dde3da894f12bf25d44af537584fa0c9c014534f80be4d3a9b9c35302514dc61e982b4a6df120c247536d90be210e42188e909a94dae00d86e6a6d31ca426ac49f09a94d9e24f806b09ad4d9637d828d0f7b1ef49b1c8a512c3255c4b05361871e115a991c21926454d7e224845506894d7602881a4a6b709ec39b86e6a6b34a2c42f45f582ea17d42e2535786061cdc03882cca6ab0264450c8a126a725d443048bb92d622ea9a8d28b12994d3e24f84d5269b02649a5c8e912e6217a9a4c32506d124364b8890ca68f12942929345808e131a25bc49d096d4d0e24f84d0a683227c99fc97311d14cf699e90f905aa438a99ec2ed05c2436299dc6510cba15ea99cc27105114cde03780c2a66b01b4039859ea66721b445153318a8a15ea35ac68b0d691e9e3d3865ea65f0e8c378803b05154cb637784fb0e894cae19280d902954ca67f88151204d4a460b681a4823b073c348826e82330464007811c8c8312249484561846a11dc0da825c84d708e4135455b8ab619042b053278cc6187c34c53258bde215c44c44998cea209a0d6c825104e1e9438386e6834f069c00881ac892f09e4022870f07760c2415340cb8932110c24b40c981960034064532380de0322423c05109852116005884710894c8634f931f90624c764bc8934a58324e4442c97111090026004800125814c6e38184c0a6331c141808750a62f09ec1f28305059d4c563788288a5eb129c97a53138bf213aa988c39708ad4c3e25385130e5e13aa986c38f07ed4c2e02881a8a6134bdc465530788d611bc154492192e62532426c84d1242189a982c16d03d523364ab88cca607129413c805300514bf63848573098121de97e8744800f001c000887690a321444b153018b0a16242ff865ea5ff398432f52fda5ee253a97dc71100a6131297cc93311c921de0c988770c4d4bde4ba88a0a5eb17ec28884eaa5e7173462252f182de115a454c04f078206a242ac8551151037611e80dca583189c96084b8a5df255c49052e18cde15142d5857a928316342c5836e90bb227434f885d128122569708894a5db1e041b752eb926a1a7a974c70b0efd4b9e39d82cea5cb09ec16852e382da079242dc67310b54b864bd8934a5bf0c941b752dd8b261664891426d8d2608e40a4826ca59b08dc96652db84f61cf416852d988c6125296bc77d258d2386470886d92d621b296ac46509291a8631c86a0a59708dc96552bf8326238c43cc95710f121de95f8876a5a725d446f52d18e7a0b3a489c97b12254ade4458936923724fc48d491784724ada42bc857122d4b3e11b92b6a59b19dc965c46304a94b264728933114d4b1e33a8580a58b118495452c38c4e4b0646f92bf92ea247a93ec67724f94af6460897111194ade33c92b6a57710cc3a78816a573237c4ba894ea56f11c412a4959864a0daa42cc85912b14ad6230848ea56710c424752b1884e49fa1ffc3ff255f11441b952ad821a0952955c27d04fe115a954c32506954a9e237877d1051222e4bb888aa54b0a3c2338344a54705d413548bf92ee22fa950c4a90956197a94fc38d075d4a762de85eea5370e3c94cc32508ce115a94bc5bb0cbd4a56234819d04a54a4e12a825108d206a2948c239039a09aa947c70d098d4a3644f928b92e622aa4a1c84312861b2245cc95b11714a260b68028a50f08e4136528592f62252941c983113724fc44d497992f625e2940c42524ff117c247527d846e044442dc46d04a91a8e42d889084a708dc12946a1817e08ba31ec6a30c7a1a8293dc76508aa197a93cc54b0b39) (ReplayFast.packedGroup 6 0x1c0c262547d8caa1ae29dfc353277d51ee2318252a8f3121413354778912099a492c3d1124951d61c88178a8e70c1c03880c4a8e309ec014546f90ea2122a36c7092895518e023807328c551ae039897aa8d31c0c26354678a920372a32cebd0cbd518e27586cb098d0ffe24383fea8c31a4c134545f80224ab2a2ec6ff0ea14ab603792aca8b74a1412e545980c60d4c38e82b2a8af1cd4275543590321e9440b542980ca4f329b2d365265d509e38484c4a82b05b495653fd8e9a1fd440087b10dcd4fee32986590b3d4f860798028a7af20fc06553cda65e1ca41a99364a78f1a3494353c58ce609429dfc129277e0aca9b2c8f311560aca98ac73705994b9e34593a890f321e400552ad83ce07ac24492938d264a1a623c73d09d525ee39784ea92ef4a84a1a487f83ee21fa4bac4f9278925ce138936492e308dc949496d8e3a4b9a4b5c4f7188d256e252945692af13d4a13494b80b250a24a4c05d27c11afe03386be928f12949e6493f80d64f5a49ec49f278d24ce0359414926309c498a42458466091212fc23504bd24be33b92ac850f09c4143428d84e20a32142c27105090a2e138828a848f08cc123424984660922120c2330481090e11982428977127425d4263846a098a12ec23504b9096e11a825a856f09cc15b42af84e60aba26bc49f09ad0ace13982b2856309cc15844d9893e136246dc4fb27f9227646d889c9127236c449488791b6221a469c93f11a5241e49f893c91b324fc483485391b2214a467c8d9119d21a646c8868909724cc425484f9266213a478c93311e121be499886e920b256c48248f992b623e2460c971118122de4bb88b6888325dc220490192ee240247dc97b11f5230e4bd88c2925b255c4b6454392d6150a435c97510d521064b988408d93252c364492b92921b22494c9470d9119264988648924f24ac32448fd925a192247dc9270c91234e4978648916f24a4324454391f6150a425c8fd0a8511064698440864722dc191400b9096002a424c84900152106420800a909f213c005485390a6002a9f2c06527f54ef603e93bc879b088c1e653a180d64f921f8c4f707e10b4613d82d0a6d309e49d042898dee0a222fac4ab0be94cbe0359368823b08e408e531b85e24cba423c4a5108d4ad624192b4a60f09e498352fd894a4bf298cc4a526354bd603e92f490b71cc498c4739846e216a0bcc23b02f10cbe13e832e859b09ec16642cb84f60b2a127c237049d094611b825084af08dc12b42a984f20aa2153c279054d0a8e13c82a2854b09e415242c984f60b22261c4a50985132625284c889d7129c275439b84fe0e6a2e2c4ab0b890a8613c82a084d308e4134426f847209ba133c23904cd131625284c48983129426043f380f60fca301c7390c054c5e03d9316a5b701fc96d52fb894a4bea953c675254d515e2b684c4a8ab114422683f689a31c6c24f93d109a151160e28028869f13eca2243498692111c1a754538c9e168aa28c17b04514f2e27d93caa89f033c09453fd807a4f2a9abc13b02c90ff628c84a70bf20ff2490c64b0c9e167a15ac71b056a24849d1529b8e124ff246ac487253522464488441127e2352167c30300e209ec9ab873706ba0d8c16748e9873a06a245ac9370d3522ae46c88b4856b09cc24f88ab11d20ad426b83cf0bbe07aaa26c5490afd0b3e16783e187c2115aa25c5450afd512602385252781511e3ad9278a88b00f499692b927954b9e172809f26a21d121f9c27b07e64b9aa21c6590c1d51063478608a87f09ec1f3873b059550f6349943b8a8a16729f9c27b27e550e62e99437926e242e4bb890aa797127437793caa857127ca1554358f4e197c0ba85c48973127425c543384e60ad2a18c14f01314e1e03d827b07e64e1aa17c71b09a94b4613d92d0a85b0504014542b8bc6135a9e7c273279d4b461f292d0a8531c749f054278dda4e8a9f9c73b27e5254e4a98868a84b4d4c04d541d843a5072a11d3590129508645a86c911b2252a9ddc07d2775165e2cb865e8c07129c03e860309d54c8633f932092ab0bd420645a592ea25522d0c5a10caa16929a3c703268d507e37c85d10f7521c64b98870843f087ca0ec043018d4f8e38193e291a325ec4688440a7c309cc16f93e0a837502c9fd54198dfe0272a0bc86911b223cc269c49f09a550561e893e491bf127410188dea827087c02180c2a7bb1d3c061492580d624949f2496f84f64b42491c7e107f5247e10880c691bf173401e8627123e248c4ba893311be25bc25c86bd0fad24969ee88b490ff05ac2e681c30c4e21fc46c8924a8231fbc065540f8fc2182a9ecd3d92689131e25284c6a81b1354a05c12910ea23b2a04c6590caa181243dc97310f51afe35f86bb07a20ad2a03c6590c094ff6252804d27f94f7e9ef809aa80b15142d1409f84e6027aa01c3bd034d4eee39784a70a2e4eeaa00c6d90db600a29ebc49f07b24f1c9f293d711e14ffe25386ff009a14349fec577098915d62ba85670cbd4c4e253872d0a2e4c4a9fdc72109a94fe602f84d487e3017c9ed43ed87da0fc422b53f78d764d3a9fac50d0ea125164ba89450d91239613d82ce90a32144472496792e6259a9b8c01f0235027e3939370813b1d6c3bf4001813a000404f53f387ce0b3a982c21326094f8e25293e2a7e31ca49a753ef9116)) (q (ReplayFast.packedGroup 6 0x594623892cf0ae21262b27c10704a1593639d82caac9717040bc56499076124ab23c0430189589621a9624ac8b119441355b58ce21194ada5643907a19c435b56318d0e11fc3ea9630ac8301dc164563f92de1682b1ec7872c7711fc3438830ac73153406e5637833a093ab1ac48325614f5636b93d4ac671eac2e252e387ca01ec9715631838220cc9418262a5db047c976562f8f920f12b16c6732ba158ae38582a28837117c20d56298aba191434c56278b5a0592b12c4630925588e387870b10514b3608392ccac431194b0fc83b2b2558762388826ac3720e435b56198a8a15e2b0bc0df259d58560bd85d4ac2720e4b08c7c9104957f62a695fcac1f0b149ca560d909e24aab05c6730c6e20e4ae1560982760da2b03c91b0bdd581620c848eac0720ecae955ff820257fab00c787106157fe07a8028abfb04bc06e55fb851e0c42afcc709098d57de3e781af07f557d623788392be719c441255f18c6e57be41c95ccabdb19cc39c8253009203e40ca8028918f231c44c55eb8e6e0b2aaf4c07706dd579e23695e69127224c48855e78ce65602af2c435091d578e38582a6abc319ccae255df9076032aaeec28f0789576e2309592abb3041496755d789ca1b9aaeac105049d574e21a80caaba316cc0f655cf907e18dcae6c6712b85572e3389594ab9301dc01455c78ce620fcae2c6372b871a2c35b55c1907e56fe34585b30ce21ae2adec109069556ee21480caab7304ec9c255b780fa4b8aadac83f104d56ce41f8494ab63032c4028824ab5f1a3432055ad890256a2ad5c48108ca56a620e8492ab4f11f423f8ce0ab4b1194ac955a388fe20bcad0d28304bd567e06f8281068956760c28244ab3711441a355998c8a1572acbc8d3130556160769584ab2b1a2431486b6ab27120c24a55918ce651eaac7c7d5105d0e7e1cf88d0ab0b12bcac695850ab5532ea658556ab1b116433480ed2b17063c12455898862032aac3c13706dd5616482888e9237246c4c155838e1e0a8aac0c10526fd220e4458882a4ff1204208927e8543013c150557f835e55f63e783f8aaf70ae41b455798e0a0a8aabbc673259555d6339937e8837120420d8492a697017427b872901364d2c26b55738dfa53baab8c21127254b0e10185cd007a4b0c25c556f8e0a0114152556d85d253baa35c51b28d54fd638193f4a61354041d29308aad701640a98094aad307fca7688a10001559e01f950125924d12126c049035608dc126865ea51301d494455658e520acaab1d4ef02aa4d52ab0c6bb0565557e0b7839aaabb01dca57555b806205549aa9528aab30814aabc155000155560658d3eaaa71cacaa8c7050ea15096a129344a90b1744a42531580ee4c52aa7c71d2659553602493e903564aac9f0554b819e0abcaa4c12703762112aa3c58b0afd551601784fd299d550e1d18284aa371c44a8d554185d61bec1d580952a7f22841455509809e5422474c6fd11d154f63489286aa770c04153553982ce04623d4c7a9073554de43288cd08154fa602493e8aa6b1c4402994c8aa6701ec1f288e4aa63013c38783c1054d54be48a85eaaa5b0134261552b82a64d3a4bac02f03fe25d2a94c6f129dd549e388805309915496016934e8ec71d8c19755238cbe54860b885c4a86300b402c9430aa3f0bf4968551d8bf6142c623551b80a6131aa8cc5852a2f17dc2f9865eaa2b14244ad55138e06147c4ad551180a6165aa87c0512791256e026895aaa1b00cc9a7550b8aba532e48288fc8b2f0c04a6545958b2a165a9e7c723279d5426185870507720a9aa83c723129154061d29500aa0b153ca81c6fd096d540637d828a8a8f151c3b254ff871e0fe2984d309081553362e694cca9fb05b413554fb8e460acaa7cc09926b20acaa7bc73d059953d6016814f29e701649f2934b012d4cde10c9336a9e3018ca7454ef806e0cd499c54ed807a0e8c14553c18a5e011418693c0a9d7019c1e89432a9d3033c0a893be924f243449354e78e1e0a9aa49d493018953961c7848707f1538e3258608a9c31b2c15254df839205e2a6ec2e106a6349aa6dc06f042e031aa6cc30d008a01c4a6554d78e0a0a929a8c2e129024d4499654d5807e1bf4a6783a329a7239c42a828aa9a30cd4a6654cf8b9a12e2a66c6fd26724b2425c54cb8e621c14a64c8e5059a0a9c46a82a4a98f1c441534bc5836221025b5cbc5168e06dc5b554c58e220a92a61c1f7298350ac2f1884d909a23baa5fc06f042e030243bd31b0de221daa5ec68f0c0952ee349826a9a7710041fd83d11a7552e60ce94b788d219dc12948e9807e23a414545838e3a0b9c159457d8afa193c2c154b58e5201ac1aa9364a9671cf409d82cca963192c2ce54af86ca1cdc972531586ca4c52a56c48907f150ae034942aa9571f0437354a98f464d143eb892d11c5529e06787252819529634e94a3916e24daa50c06527ca0d5ca05549f82da4c2aa4ec38f0785526e19686e6a933194c32c85a2a92f195c32e859ea92b206c8c654938c720302a48c4850929238637a80cf00720ce407888e1096d523e3388820a91b111c9bf548b929a522699f932ea7a31c6c26a86ef27a1521e32f87610f19251e3ad8946a90b1be425c4cf999f234340da8dda99f306e40db8cf8a907300c6a581b7198952061a982b2a8df51bc094547f808e) (q (ReplayFast.packedGroup 6 0x4fccb5387b0acef17441d58d64aa8f011474b5471a8e2014c0238e0aa8e338440228eba9e770f949dc4f398b1a3c7a798c23b047207c40ff81f31d723a0c1f281e49e3b1a04b3b4ed982aa00ac32e86570ca2196c76c80992aae017c02d820528ca3a0c9dd8ebe9db30554015865d0cae194432d8ec32ad60254727805f28ca163486f4ec383fe08140fc8e6d1d7e3a0c02893bb1d7613cc75e4e5f847a08e479d4e3f8aaa347270ec7931d5d2a4639882cc8bf317e41fc4843889211541a5823b047a210c548827926062a4c0148e1d1c7e0ce4b554e3f8ca219742c08455046e113c71f8f391cbe0dac76c8355156a03b45034e5f86021e5c7984e1d9d5a112422a834b0ca2197411e823b15224c0c2c0827900520a04421844f2d660daca3896b09523210c2248455069608ec227823d2a8e535c5488e5f06de0dac13d80291c3a5aac25285551d3d3876a6b8237140238fc76180e301d22664b5d8f1d1e62056cb5b82eb1c39397ea6b823b047a08e4b5696b128e23ce4761835506ae00dc76c8e5f04f6052c014814d0db25aec1668f3105a65adaa38d6ad1522197411d8657047a1554b6396c51e3e16741aa84a728e23b4ab63c65d0476195c11e93cd04f600a425385a6ad8b08ec11e8239029616c4b6380290da61314b6256c7894a5b163c98efcad6338fcb55c7931c81535ea6b96ab1c7d551e421844908aa0d2c32e823b089e194411e857f0b021294014827b06d639ec9e696ad29ae5b1471f54d7866a0ce476153cda79a0d5c1a98edaa79b197432b86510cb639441aa92fe9cf708f411c85ad0295210e22484550696197411d844f0ca208f4b588e7b10860da4a6b954704f24c0c54980290b02129cb638e311c4e38d471b8063279a13c42798e3d061a3802b63c3392d8e5ab2aa3c44f089211541a596b110860da473d865d0476194411e96c50672551cb568029094a1604b63ca910aaa3b3c1a98e54ad8b38c47138e2f06a60cdcb565547889e112422a834b2d62210c1b49546ad870dfc4ca55478dc21b6c3c654d7ad62535c19c837d2d592a4e11d823d1525535e16994d6908739ec224845506965ac432e86510b2615fc42182d32a8e535e71882d505c238bca6b8e3caa8f08ec11e83391522551c9818ed305aa437a421c5990b2608ec11e96c106722a44aa384a526063b4c783802921be1ca403586d30512131444f84ed10855b062c98e38ad7b4d6404c4a93854a09e43688028952308ec11e8a91152600a2aa3ce390aaa3bca786cf0d05aa0bac7064f0d9d6e0b7c7054efb9df60bb41708eb69df73b0416a8ed69cf7112422a834b2d6208ec11e8e3f1db239ec01482790da63b0c19a82d514c65af477d95471e1a1ca471f82791d860cd4531823713fe00dc36996c11522131407184ed132a4d3c05e8e1cad8338fc13c8ec3066a1974328857f0b5a164c4ca81511cbd551e32e86512d82551c26256c18a1e143418a56bd9db209e476182d51c7e55cc44f928b1e3a5af42c58f0cad7b1ca403596bc9cf7112422a834b2d623b6471f84a5094e3bec78680390e5201ac73d8ec3066a1bf416a9339113e3c7494596bda902164c72f4e7b9db2129c7868729094a3bec01c86d1054a0aa41698e7b1e620c3470e815509e64d3a73dc2d31db2129c786806b0e52129477d84f11cf65af447884d4ad7b01ac394823d047222cca2c82b31cbe0d4478e8f3b82b6052a73dc4a51df6129c78684f10e820b4c76c806b0072387418c815507720eec04c8e7b1e7621849699484ad63197411d8651047a09ec01484a5094e1b442c096b11c7e3bec78680392d7a3b0c15282d305fe0c0470e8f3102aa13fcb5fc71b269d5af62528efb00721b4439b8237066a2a4c50080e31e3a5aec79896b705a60bac3a8852d1c395ade2528efb0dfa0cd401c84a71e1a29941838e1d09e65adab5dc999094e3c342528efb09e20bb44988a8f14ca229c05e88671c3a017c04c56b18ca2197425285812d660cdc54996bb2d62194432e84a50b020cdc54996bb08921e74b5c8e46ad77129422486510aaa1e6c77c879d1e0a5ae63fd8828ad6f017cab156b38da21294b5983391526155475d82a506025ad63cd8ef8ad6738bc15283012d631e6c71e56af8f2e3902b56c23b047a2a0453f8028ad570cdc71756a9813655ac02f8e270b1a38da426c5e1109a4f6aa9ac73d00fe54d2b53c3bb05455a960768246ad470ae420f8318ad4309f413d8368ad3f199cace569da59e0124b29569b83b2077c01456998cfe08cc33388b6ad2f0cac1b75695894a12a42bc47c58f8a1f34373569389121a440f0826aad2312240e68266ad1f1a440e78268ad1b1a440e7826aad1712240ee8266ad13199cb3756878cce59bcb42d2b70d395a0e333966f2d034adc34f567f912a18f2b3ec70d2a1e131cb3dc10d04ad59e632c86550c1159de12f9675912a1a72b39c979250a11fcb1d825f0f02047c2d356718d1e510c2d3566f88ba038412352458a8a1602915d22b1f8a13cc922566d88e22092b35c5bd0c2e175ab0ec6792c39594e33c9652acd310dcb305667833a0f22b32c70f0551598e33c9294acc30aec18843718f66175a1b6c371089a0db2b2fc68f039218c4304563788d258dab2ec2b907f5596e0d7811f04c55966a2a836aacaf074c1165655820e4b3ab29c47104a5) (ReplayFast.packedGroup 6 0x1bc40188f17129e254497b8867051655641ce81f103f608047158e2900a24e9278bc23d04764c0c71786f10f2e4e8c7208e370b1638e2749c7091d2608f411d93030e121e5c76290df1dbb15ac04e4e9382aa00b417c83352a52556c3cb88a3114e001402f886d10ce03c42a7877f1dba1d6c7874e67aaae38e21e0c3c101610f9e02f84d687833d1417c83c110c2219c96989511e2e4cb21e0cf4505f20f043778e6725a6253c3cb932d29de4e8c38e8e931dba38dc7878f131da250c41f3955d1cad3b7676e8e391e3e50c42cc8e589dbb162c2c68e4128623982749ceed1dca162c7734e6785f200cc25688db268a3a6c97181552aae02640f88e6700ba08dc76e94031cdd399e97181550132017caab81fb03e208ec11e827b1cce0bf47498e7300aa5b1a749c23704723a4a971c2371c52390c1de81a703e2084c04d805b1c55399e11b823902aa555c04c81f103f6017c7338e93a5c6069c1de8e929ccf39cc9688e66ad9308ec11b804f03493d161e08e011c1e00e47a282d305da0b847058e0d2d92236c9a28e052a623882b64d3f31c461c6446e933f0f2e387c70a87372a66381ca15858b1c253d167a287190e3a388c70693f305fa382ca9488a725f23c5a7a2c0390dde08ec11b8745069e253c70292d325ee4d14ab98e211c160ef402781aa87831bbc11d823705ee3d143a2834f129e254496992f710ce5aa47008e05007255cc9a28e0b1c42013c1e081aa9e8b0bdc38b871b2d9221847a296a91e815b269698f16ad8f129c01456a980660814aab9559ad5238e27a2ce1f2ab2390278bc71d0e361c6438b879f2d8e3c5c70f8f419c26162c70a4f17a7ce3c5c7a08f3d0b163c827a0cf4110363d127a0c7070f4a1f9c7a08ee12d8b1d6c9ad4f179e265b1478b56c7894e384c7898f1727ce5b163f38f10ad7716c40b456b7847608dc0d256b58e1251c2b3bc23b047217ec0f354ef8e321d12372c23b047a1b8c37254d78e121474a38c56b09893b6602f82ef1db150062e5884c9e630b8c76cc20501353b0e11d823d280138fe2d487509c3b004c00a86ff08a6196c3ad93fd0ea1360e22486511002201c412421b8476113c229823903ce07bc10d83f69a3b228404a4c7ba9de0a225c4c2f92d7d02c60588eac9087105c472417d80b607cc04a40b19086112422a834b0cba194470e817d1c7e31ec76180470b02360c05880b717123bcc29696b497130ce42aa8b89070e34726c1c651008e010c32e85811c7e0ce476c85551b063cc473b96771ce6162c73a4f318b9a3aa276cc0471d3d3b0e22484550696210c0be8e3f1db23b0c2aa8e111e62535a761c17d1c3a210c2248455069638fc63d8e151db2162c7098e19067200acb3b94711c2201447028ec32d67228c43696b10b26380ab58c0cf02a203c2b3bc65d0ca212b427785811afd3b66421817d089211541a58e3f1c2a19743289677095a15542c08ed8acef384428f94d78f36386a76cc8431c3a05f42248455069638fc70a83390b26380c0a8815f171131ee22484550696210c70e817d18f63822761c6f706720a24146956d05da0eac7078e1b1006388263dce3f008e3a7c328865d008e160402183390aaa31ec73a85550ca219742c0852b0b1635fc73984f11cf2200476c4c7b9d4a14ac2c58d7f18f6358e75184f11d5531ee0228043100208dc63d844908a60f2cb588d629c7f380402380450086535c3cd8e3d1c7e1fec3ce8e469c7f38a47178e350892114c72183cb2ced05f67168e1d108638fc76196b302fa1e6c2c98e5c82fb017c24f8155067200ac067879b2d6e3be402980511d8239e413882eb0512227c45188a7108221b443380ef02fa0252b5bc15509e62382b59c58b0f363c2aa77c8a710ce555a761ce3f0f363c6a71fce3f1c3a210c328844910520bac37b94ef114e219c451886d02aa0ce40158ec301e200140679563012a1fec40188012d6613dc1028ee50b32394ab59c79d1e5d5ab678384f71e313b0e17586f700563b0c79884ed0a3e1434ab1805f1e0d3cc62a793189d8715543fd879d1e0938fe0aa8339108600ac22484550696197411d8651047a3b0c71f82d31e624c0c02782950616160476c96ad0aaa3b8c7678e7103fe017404a885f2516027c3f48f00ad5b08dc63d8d632d5a5ac60c78d82ad5b39c43a788011afe13f473b4f31810611243288311100620a2765d353013138fe7618e3f1db21fec3ce8eca9db3112432888289c7f210c22484550696197411d8651047a4c0c02787052af2160476c8e3f2d4e20a271fc3391d9a3b8c16f8e3e9db30ce4224844f08a6100417a83c70ff6124468c4ec386723874421844908aa0d2c32e823b0ca2114c11e96ad08020bd4761879d1db24c0c02795790b020f1c68e87fb0aaa3c1276cc72b11ca4c5472780cf1db13b0eb568e1d02aa0ce4421802b06023cc472790df019e3b0c430886b01e2153c2aa8ebb0a3e4c62798c59321bd3b0e02c82f500560264761956a9db30bd40aa833900560f3c76c886110ca21ac46680f10aaa3aec0288e6d1e622552b56d6ad06020c1475c56ad9c3a1cac0aa8339089211541a5823b047a4c5447296ad260655e442d841709da394c77188e18aaa2382b56c72b11ca112422a834b0cae196c75c931727e63a0c764880d1d7e18242f281fb0846304ab55c4530cb6)))) (q (q (ReplayFast.packedGroup 6 0xe241518455089e206c39384ed0a52144c4da8d1f06d622ec4018d291c663c14a068e3b1c8d3c167178ec51d7a0554732c721269d391e04c800100be08147844e3b9c7639043cc8e469c77218497b8f2b1dfa1e647824e339a5238cc7728ee31d72017c37e95629a530bac17a8eb89a3f08f411c85b1029526d639385130cae0a8c32e85a68e4f02c440d823d04761bfc3bf86df0dc200a401586d5132e0e24151865d08aa112411b8657089e114c3a8880105a61fa43e4880309221c9c45d8055034e25ac1b792e507f207544bd85a692d71634a53896b1aea0e145dc496b829a3acc75189b51d511c9e058899707120a8c11d8657089e114c32d823907ee1c9c2c6860503de08b47408ea312d63aa2393d3a51a523cfc76d8e610e4e347a694d3a51a521c8c68f87991cc9347e02c89491a3e22cc06788671c7638d427e80989a531e647704d1f80b24efa4cbc6ff0ad6147c2604389854638041c480b092e74ccc07843899c22387c37f8455089e0e2445d8e0d06d60d544b9830b2d4e54247108e050ba235641c18d2892e722ec70683551c4a206c70782791c2211243288e21104a250c4b9804f052a38142e883a71b2125ce11d823d005220ec55449438892114cabc8a93009e0f1a45dc44908a61cc41809579152623943e4804f082e0f1a1c4ce1f089219447058997071222ec17496aa91771bfc70596b3132e153c3bf87530dfa0cd41388039093a11242299573113e347c7078e25103622ec71083c512860e9439089731c2612bc2898d609c4b1e647124d1f8cae196c18293f32a6620347118e070c1238642f28d1e9177206c71087a30fde388a1c4ce0b066a387c22a8237089e38341b58f0d06aa55cc63988a301c622ec1c456b39c161c54398872f1c1a3c34709835500d655cc94682b2932f1bf42248651132e55b4b55ce0f269b202471fc8031049265e37e83350072228c453886d25f25ac425b8e030b1a384c6c184ef1c310a8e058875b132e3b7478086ff013a153c7ff82a31c7e0b4c9a68e011c16384419a9573006e5aca9a6c0b10b163b749a695299b06529ea5384f709e63bdaa53cef109fa3c229fec031005a38ba9a6c0b10dfe02743ad8fff1c7e0c142d4934c9c7f1cac71f534d81621d6c37f809d1ffe09ec39584490ca2114c32d934d104a1fbc3d886e70b2616b49d289aaa69b1124227881b0f82124457a86e685471cac18082a29fff1cac7894f2b85d655ca780c3c11d550a8e13c844908a62a4c1518015009e1f1437383c72d563c4a4cbc3c1132e3aaa4dac05f269a0fc24cbce09078202c43ad844908aa0d143858997136a3c042c580b10eb61cac3c68f130b260d4442d93a50a5238ec7848f2b1cb6017ca5349b58e563824058875b089211541a2870b04f2194478089b51e2620943e087c90dce0054a9d49b58b16196c30886570c0a1cac2248455068a02c438582790eb6114c3fd87b10dce3c4c2c9885b274a16c42d789bb136a184c4d94f1388aa113c3c6859306d13c0622486511c371fbc3f48824932f08f411d930304f2112422784530cb613b42c58f011c26384470d84ef0e561d4442d8e190616201c3fa93fd1c1a383c1fb8491132e388a780c4ed04f2112422784530cb63c0427984fd1e163c24395875110b60c2c40387f527fa3b4477283f70922265c7894f0189da09e4224844f08a6196c7788ef909ee1cac3a8885b1dee0c2c40387f527fa3b3c77183f709223c044cbc3d315c50f0605884550476112411e83c1295e265c5e29303068a3b725e2c58b178a13fc27c8f16978b384c2788e10932f38542248455047a08ec1e096cd26060d14a5784ed0472140417c84f929423c6471c8fff21be3c1c13883352a521664a2b889f114e058c72c85fb10ce265c5b080cf00b23a2c5e2956aad9b385427f8ef2aabb05a40a554af8f2e3aba5c4c0ed1701261e3cb8efc8783382417c8ea5295e2e240168155130e0f04b5f94028783261c70483c11d4a52bc5c4823d047609e42538029009e055417c8455089e16344a0955d10be4a2c43d96c90a221e5c730805912963b6c39e8c4725ea177cb65ce611cfa3a444a5816b03e63b6c0e183cf25c95b263cb8f28ad8f016402d8e5b25ea392aaaec02d2aae50c404c81f11cb6016cb3b8e4aa8071e5c78749879c123a94a578b8902aa00b411e823b260602c4385827905f208dc3ad94031e2e127437785930b16395c06780592862218442f92d310d64a2c43884b9096e252c094854f1da20d443bf8737059a0cc4148828f01de00a40d58e730302063c4c38844a807382475294af17120554a014b89847a08ec9818e350f2e39040198b88a95f3a947048797295e38bc72080311713162c71b955d17115b0671a8edd8e123b72aaed6c1274952be3cb8ea51c120be40168155295e162c7575559acee3a1aa57d6bf05f21d0432e86570ca2196ca32955b0f2e017402c805b1e1e3b4472b8e89262a52bc1f2831aa943055471c540d82aa38b2a01c02d17114e960a981551c4d4b8e32e86570b393d16067815129413d06032940c9c530bb4a9443c1847608f41e08e291c0238449818e0b05da54a43cb92f71c3e253c11e823b2606382c17686f127463d02714ce291d3d3c5e2c58ef09d2707c410096c91ce138a617c80b108aa08ec2248237047a4c0c1a28e931c5e) (q (ReplayFast.packedGroup 6 0x29b2532c23b047a298c532802899a70d143bf43c189964b8a151cd1d2a8508c61518e1504623c1c02f8e63294238e41e08f1b0cba195c2ce859f1c1a399c76993151c860b4c66990de9c1b0a8c1188e150782383478d4e6785be4fc2731c23b047a4ff4981896a9c870c0498a4e25889219443a8934d062138366c196ac9aff3b1477695091cf9334e9fb956284630f041188eaa932f1f044124231847a08ec253899704f600a415180b108aa1124229865b0dfe08c43ad935b19a60c041a2877f267612f462387d918f1334e37f84a70eb64d6c229865b12de1f6c63cc7c10f6122ee13d8e048463265c15184550cae113c32d8231060a4b44a7b896f101a4fcc1b7860929663854a508f191d163c8c2f281fb08462d2a118ce25054608c445d880704c2385245dce2504620a8c70a8f1f04c24c4c2e3cf2510563c8a130cf1909fa3bca118c2a304623c7c3cc8f248463383411885171c4a08f411d84a7132e09ec014802b05463bcc7738f1905ea5aa443092d3268a1fec79042318546385415186570cba168c4cb94a104620c0472182f51d3508c615194a10cae19742d1811f0472265c62386511c4a15ec11d84550462112411b83451a52390c73181af277638b473381f103ca0ae473d833518f2334c6bf866d2b4e1a1c1308e930aa6225c45d88b70b8e3c62749cee3040a3bda73dceb9040a3afa733ce6710c24bdc74f8f2b1d2d398ea5086570cba168c73d8e631c5939ee2278453170e04ec96d87e107f1398e19a90de9c8f0e8c6154e43a9ee04ec5bd4e3b8cae196c18292d10fee1822712c2a3132e112422a823d04764c0c1a28e15294238e432b865d0a1a168c623823d0476129c13d802900a24c0c015844908a6437c73a83351c4a3c641008e3b262e0f0c77383a31706302c09d81d525b538ee7128f190402195c32d8e8b0c12016caa087e91e4138969dd8e8b00b607ccaa088011e41387e227845326264eec1fc49978546265c70a4e0d85463852702c6ff08a6196c3ad86e710061fdc3d849978546265c16f8ed29a3f02649ac93ce932f265c1518e38932f0a8ca508997094e3c043978d1f1c1a381478f4e0d8892115411e823b26060d14780872f0546113c2cc93f502c60da418884331285381622a823d0546197432b844f04721e047024d1f89da0a8c32e84550cae113c328823d047215ec68f8e0586d655742d14e0380ba508c9e74d1f81621bfc22a823b089208f43ad877f0ea20d1414882790051265e15194a11e021cbc05886ff094e197422a84490ca2114c32d89970af6347c3ad877f068a09e437387c10f621fbc4124d1f805a3b4c02e809910be4a2c9e78f1e932f0a8ca508f0108aa08ec224823d260614341a289971a3e01747694e0190563b8268fced3005a026442f928b047a08ec98193cf1d8a0cd4ab18d1b0df60c444018f3c932f1434397859927ea058c18884331771237e0af8b76917700b417594d0834708ec11b804f077208840d1438985ea3baa151c3c11d560a8c058845504761124227823d0dfe0e241a28279260622ec7008e1f1c2238ec4cb8e1311be0a4418080291c1a0dac1aa8e251a3e13bc4038e189a3f3d145588d1f1c05237e70f8721047a08ec9818e1100721154227875109da14a47a28e191c06347c1b588e5079e237c71187ef1c49237e3a884ed0bc252a471088032a62383c46f8e049c77387c11e823b2606115422787310e5e1cb47618e0d06d6013c1aa8e3b100e389271dce051c46384c70886570cb6386430285cd0bc236da45dc8bb0546197432b8e3b0e5e169a71dc8bb08aa0a8c2248389068a02c437f89971c7538ce7188edb1da23d14728499784f208ec11e84a70a2600a41488750917708f411d844908aa0e241a293030b1a54a445d496b805a00cc71a48bb8b1a08f411d844908aa0e241a2930305463a7c7518e2d0066017c0aa88bb11d623cc969886901320bd474d8803101a54247198eb091773abc2c68ea30e424fe2393c5cd10990e2605889970712503415180b1132e0e2439385a90dfe115422788bb06d60dbc398885b0b1a1d44182896b136a3a5c71683351ae926d674f84f31d4525ae224844f091d22ee151872712d626d473d8449089e22ec224844f17020e0c9be8b769c77197432b85a6936b1c9c73d815e92d71c9c73d815f12872e4c1bc8b8491774f3439882cd060a123a393c4490ca21c9c41288090e4e02c44cb838911760b4c4a18d28917702c432884490e4e209411e823b0dfe1dfc36f86e1005200ac4cb838905461d9c22a8237089e26d445d804f12860a541b58e3b1b061fbc41d896b279a368c6aa8da51b16369cac28c869c7713b429485131a3e4e9471d8e4310c2217c969933f1c8e38cc7498ef69c8f3c4479e93e51cc5390e04c8e4700be3b9271dc00110c24b4c71d8e351c66390a71dce3b1c663bf477894f51ca938ee7888f3d29ea398a719d48527ce39da4dac0b108921c9c11e823b0dfe1dfc36f86e1005200ac4cb8389046e114c02a83c51c66069c0f884ed0a5226d47178ebb1d7e3b1caab935327cd26d6a0689b49c67112439380b1132e08f411d86ff0efe1b7c37080290ca2209401583891b061fbc41d883912d6057c2dc49b58a52144c7198e4710c24bdca808eff2ae6390a393c23d047602c437f877f0dbe1b84014802b132e) (ReplayFast.packedGroup 6 0x517427690df0a26147ca3294011d754d3622a844f287e57a49f952d18a26168a790c5cf074e30b2761c0512d6d39ee428941e95270fa470449958a56167243fc21101811c9e385834305490fa63938e9900e20fa416980af15263c82393c3e905ba3a6a1f4c2d30cae196c1f481f1043a088c10b899525a209ec9f98e7b0c124d3443f8c4714ca3a047518ea91cd63a7c75980690e4d21fe13d8e7b042e088c10e823b047a13b405a8ec30052239425383cf1d023a8c73580691d3e3aa42f1887ea6a715c49bc534d8e62108c4724efb82ae02ba737c77d02252656036807100e6265432b865d26a50fa632e86571cde0fa4036807100e601bc74282e126a90fa673782d3047608e40578041018e3b0c5498efb1d02079c0f283e926993bee1698efb2a663a0c1768e8e95270d0c54953559d1e4d4e43c85a6a69b195c32d851b0a5e1812737ce6f2697003402080ae932708ec11e8992a67708ec11e86df0dc200a299ac06d292d39be7378ea4a667197432b9335015d39be737815d015e01c4968c4490ca24d344ca4e6f908606bc16986570cb60324060852b0a5a145403886072d6e39bc1708ef91cf23c2c9688f269cdf196c32b81af0c0e3b547688ecf1cde4b462f185cd03ee3132940c6c310bd3c4e1e893089d9b0b7c1a981f907a255ac9ac82ae9d6311542248237047a045408c804b068d398e27984d49cbf08dc11e81130b5a046a702c15d008203126b1c23b047a09ec03f80289a3b1bf401f93552671334e32e82370ca208f408c8113009a15e253dc2d901311b0e139887125160acc15781270d8606ec4204a758d0e097a539cf1f279e3b4a538c2df1dc129be16f8eda94c713fc2808ef693fb01fca7b49998c3a06dc74649959d560b8474c499185be0be476b498b85ea3b3243cc01b003a1cac702419390f2064a2dbc5552d6108c60fd85e3269502c60578e2d02a20554726806d1c1102be05882311d4a02bc2968e2d13fa05442c98e4c816302c41188ea5108616dc05780bd016e115411d8449047a262c0148279068a398c4ca498b9d4a08c405780b1108616dc05e84ed05a611542248237131638b44c8834514c603b44cc49918892113c184848f134d02be05882311d4a210c2db844908aa26441a282911d860a4c13c86e5015e1dd437384a706120c34227848f14dd264605882311d4a210c2db823b089e08f44c882790e16011418682a90052129c9408a6f938e2bd24c8c0b104623a944218e9f04623a9405888430b6e0b4c0578e2d14de153c22a844f00723a5c19a9573114621b4b58899094df153c531ce971d3e00fc37e92d12ae526467268e5f0b2616341b583071ac502be75280b1089211541188991008a0d14057809d108616dc169844f1c5a3abc531836b060e27f2531c0451d2e0cd472f8e4d02a20d5c75849fda95e3aaa057c0b10e0e1bfc36686cb089211541188991008a0d1475288430b6e02bc32885b9104a1ac441e8e2d015e010c02282d308aa113c4fe894114e2298c7894a6594de299427884fb1e1129c6021804505a61154227836b14c70c0c5314a6f9de23be427a8ef694cb4e947854a639d563a5c7518e6b1d3e3aa474d84f129a927f672f894302a239324c8c23b047a26444c9c6d10da600a24c8c0b104623a9442185b708aa08ec224823d132200a436f8993061a334a4c9c23d0476264401486df01621dfc716823d0476264401484a7016208c475288430b6e0b4c32e84550892195c227834505fe0c244fe89931de23b3c38d806b2666210c767859329d239524fec4a71dae3c2c394806b13fa164ca748e5c93fb129c32e84550cae113c9994993894e1154227899306d6397c9e68ab109e2500a4c9c4a70b26264c2788ed11cae1c74a7849fb80c64efa4c9c449089e123c57a49918162115422482790dc2334a421c709008e1484a3845b7a6763a9411884550892113c2db827904f60d1477d8a6310860cd44c88e5f0b260daa4c8c27b1c62113cb508e2706a6299a421c23713f609e471780ed01c229c42d689908b6f210c2248455046216dc0228345008600ac9a9933b1d4a551c7168e9f1cd60cd471488a725f24f2c754852b1a36358c2c594ae908708c42db804526a60bb474b45b7a6a608c411d823d005216dc17b82ed05c2210c06086d11325210e9a9823d047600a42db82e105ee1b447618ea5046202c422a844913fa4fc41a282a71d36210c74c49fd85c20bb417b80c713273b0c74b8e991d360a9c20a88e48b6f1b44253933b1d4a08c44fe82a714ca264c2db8a6f138f358c74f45b78a5616dc05d8a7b138e3aa43108a7494cb08c4227814d1a3a03024fec23713fa129c9a98ea508aa11241a28a651c6a3c042788a6f14e638b29f8c6df0da216d43bf4a7381da038453985b513254e962778f26a6a73aac99dcea5046202c432e84550cae113c37f852d0ea21cac398872f26670dac72f85a6a60720ec24a52e58da21dfa968d2c9096d3cfe01484a70b3d3cf602181aa9e57129c2ce4a93808a2a4a721ce3d066a3b0271ace431c693c8674b82e91d353c1628d87509cc7398c7164f018cba195c328865b1c6e0cd4a324eeb9cba0d4c76b4eb99d6e0d4c7274eb1970202bc68a4e7b847608f425280470051398e19a8e969c870cd475d4e0d88aa113c11e8239029616641b54d1da562))) (q (ReplayFast.packedGroup 6 0xcc41a188e709aa437a4a3c949128e29a2161c54f058529a61c48ead046e08f4783857126a6056408d8e5706620d0c02c8ebd0132228449849499d5a1d6c0068a6f1292153c0818a6925a60b0e16183ba94df012c00683890662040453492f712623a5a534c98b11d650bc751498b847a08e402f805d00b23b4472b8365029525260258049009a0e2411b8239023205344a488610132000402f805d00b607c47788e731d7a3b4474486ef2ad23cec772494987123ab497b89491ce23aec378828b0efe0eac3838efe92934b4c1c486ef128e39cc75e9569290a236c7728f11100a3c2226ac8551261068e04081a3029a0e2475682372806017c38d87971e3e15c49a981190056012c1988ec512624d0426a41a38102068ca01894787125afa49fc331023524f61a190de877715c42bb8ef283473ab4015803300621e5c11b823d1dfa3b142bb81278686046a040c0af010201dc0938a63071202bc0408077024e3ab40d183bb127a24fc01696ae927f02bc02b80b10712026442f928b0b060d541c4871d01624d3c787493d815e015c0588e3d1dae3ccc0168d1e877702bc0068a71077629bc78543bb89f20eea093c0810b2602bc0408077034602c449f81271e1638f476b802d1ccd049e1c481a3010224fc0938ead015e01d403b80b1128e1c6c9a7802d127a1ccc9ce494783463c1a093c0af00ee015c1a889471e163b440938582928f02bc02b80b1128e38f476b802d0e5253e24a3c0af00ae02c44a34127815e015c05888b310ce049c04c49479c723b4c01696bd0b0524fe78d84f91e0d24f671e8e2b1c62391427c893e824f00b47164081834602bc02b801d01620e2475681270e1602047858e571c6e033c1dd943110be4a2c43894591da204a41a883571e1e1d6c9ea935a87773c1c27684ff10f23bc2040c0af00ae02c41c4808109f21c6ca92871b09f20e24713936d13150b0e37784b6810302bc02b800d01620e247568e3d1cba00b4537809910be4a2c0408e8f00f63b5c394894881033ab472e8e3d015e00345378f451e6602c40d18083035e020439b82c306a24e72161cead001a29bc02b8389005a026442f8871289d049e0d180af00ae02c41c48ead08aa113c11c935f27fa29c404c886110be4bdc99f83bb093e0b0c1a88369058a0dbc03d82bb024e3b0471e8e5d1d1e09c4ab18335019e211435d8cc1037a135a093c49f016202bc02b838927fa026442f8871267e4d7c38d84d7127a393c7178e83019e049c0de81c114d2210249ec0b1015e015c1c4871b1d5a556ca8696c11c710eee7858f0112623af2161c3bb01620e249fe8ead034629c4b5f80af01060c54161807b0162015c1c493fd1d5a068c538809910be4cfc43092f700363b0471e8e5d1d1e55ccab18f45127a3be437d8f331e6e251c79a4a71a6be02bc0068a7109f229be5378f1a94e33c2c27f8f071de23b74a014a6f89f213dc2798f2729ae3be246fce4f27ca3b121ddc08301620e2446f935f0162020c0af8a6e834702c4057808307121154227807f00f20da40d1935f062a0eec0b18b7714df0de45ba43bb810602bc03f81a3062a113c03c845506d2015c00683891d5a162c53883bb1dae3adc7188a6f1d9d29c628496b4877702bc02b83bb1e663b147208efd14df13fcaad43bba7fa4d7c057805701624f3c459886701322a4c1ac8d151c6a13fc72141a3815e01e403f807d00ae02c404183bb063229bc2c58389034629c473087971cb929c64c5885f2516298c4a595071e65298e76b87971db5068e1c48ead09da21e44b58a9314e213fc5318ecf1d0e068c4a58e711166219c0be4a71952625ac71e8e8f1dae3bac77c80cf09fa29c2549ce5d09fe3952537c0af001a02c453784ed01063ab478d95f92d9929c63618f2710be068c0be8e7894df0e2402b807f132301f403c8e591d1638e4769898b005a033c1a99280931750c471648ed8eb61cd43c648798ad64bea1ddc0af00f201fc1c483bb279a162c1f4ced306a639621ddc44f015e01e422a807f06d202c404188de87133ab416983e9152626441dd8727015e01fc16983e915260eec39380af132201dc1c443bb85f20bac76043899526197432b85a70eb60fa416984530cb6264439b83892a660be41758f0b1cba3a3c760849f00be054c3858727015e38f400e800d005a033c9ad82a7054a0ee41dd83311cf21ec40f9816b287e0d44094887310ea21ac42288ed10c65ac43628e63012e153c77c84ed25f50e2617c838887d311243288e1b131634a41698727015e003437f82a707d2382453782f505be3bbc76f88790e62105c707498b87d20b4c69487271c1202bc03d898b10f202bc03e865d0cae01d42d34a6f9c160fa4704873113161cac537880914e1382e69482d30e4e02bc00686ff054e0fa47048e0b101221e420b8e0f14de29c64158a709c1f1154227807706de0b2a705c2d30dfe34a439380af001a0a9c00e83e91c1209e422a844f08a6196c1fc898b00ee0b2c1b7875b0dce1f0c3d8498b85be262a703c4df0a651c9e02587269a530fa478687311a52382c1748e0f262e0fa41748e0f1c0e203440187f71c42388c1f48e1905a6517470a84ed0a26147c7098e1100d224f401f93d89a530fa4786873105a6197432b86510cb60bac69493171d06016c40688030fee3afc7638ec903f6) (q (ReplayFast.packedGroup 6 0x218497b8ead0eb6132c32e86570f1a04ec9a7859f0d76397c198834326723a5a49fc237047a39bc08a48bb803a4daa362cead00021b14057801b0dfe1cac00e875b0dce114c32d8c7900361cac00e875b089219443f781ac90f7033caa446c580be0e24058809910ca233442f933f25162184057849f01023ab400086ff0cba115432b844f0ca2196c43d836f11761cc403d934f0d761b143908e4125fe3a44ab180cf11be2114180953b02d60b2c1ce8d7f079e07e4205487b816202bc03b887a9177132c71993cd2ac921ee733934f0e423b6a2e3c6ff08aa113c3ad872b0ea21e342e3859305760da22e3c65d0cae171c3c647a5896e4b2499c45c7828e167a161c51f2d6905f62a7893e810f0d4443d4081801a02bc0258049009a00ac000838908aa113c04080870e6205f42e387a506de0b3418288bb00be261c16181ff1316026c4a0885f267e237a4c5cefd1caa054ca7942c3801a02bc024802b1cfa0b0c73249879dda394c4a4c7212a5525064a381ff2786229a45dcef11ce63af472b8ee50dfa054cab447a5846e0034057804d009202040be8ead0002171c3d288bb0cba195c2ce857102320cc4025802b07123aa47358e97299a3a7a45dc65d0cae05642ce47a5800205f44038eb50f323aba2e3c00d015e0134a94417d8002021c3988081001a02bc0268ead0cba195c9ce83650b3e171ca538ead0002021c39886570cba0034057939d06ca020400a86ff0b3e171c2b8809d0202262c19888bb00960124026802b0712261c43092f702fa39c475d95431dc505f67568001010e1cc432b865d001a02bc9ce83650102005437f859f0b8e15c404e810113160cc43c0804b00920134015838902fa054c4a482c282fb0e240be8d1d1d79171e2948e1c82fb0e247568099269e218435d872525a64bdc99c8ebb0f4a39b2043c17d01023ab40008389010e25047694087801a02bc0268ecf1da213cc0158edb010e1c84a958e5082fb020400680af009a00041c48ead055601742e394a702fa250404393cd130e217c94593cf05661ca47874987801a02bc024802b0132026c0a982c30402396a4a0c75b1ffd05f600680af009a02042e394a70556012c75680010dfe020c1c4817d0a661cac712487b8e524d922e3cd83000105f6155802b001a021c0be8e57296a39820bec05d02a6026442f928b267e4f3c9978f0e810f1154227836b015e08f411c92e302b2052a040c00101063ab404082ab010e3a92040c0010e5e0034057804b00920134756838908aa112432b844f08a6196c0408e9902fa144c987858d1282517496d83050fc20f0c70f860903aa21ec2e38ebb1dc63a4c72345c78a2e261c0a98e5a8a2f0804979417d9d320204000872f001a02bc0258049009a00541c48ead02fa145c18288bb269a20242e38f1e930f3bdc75f8ee912971bf4ab449478dfa53b249ec93d1686061c5a9493d831e062459d487b801a02bc0248e6a8a2f3bcc73a90df1dce535478c417d801a112422993132776145c40683c31c3e39d486f8f231d163b9c1d183d51b75021e397800d015e012c11d86570cb608e4289930f28ba0c4421b87f7084220340f2860881030004397800d015e012c024804d01063ab4276808109fa021c0be8ed528ba0ee6406831082fb13f4000800d09da25ec39780af00960124026802b1d5a0e2422a8449089e114c0be858b0b1a2504a2e92db060a1f841e18e1f07f2396c75f8e771e523ba40ea8357074607fc60b417d84c239d486f93bb101a1bf47458ee702fa2284a76408789fa13b44bd8ead071205340a983b9010e39d21dcc58d0ae216e43148e5a810f021c04784ed12f6177c13090df26264eec37e8f231d1605ac4068ee729da0f5444f887b0385020600680af009201347388ecf077202040a98a691de50ee610083b91ded020600680af0096013475d80491ce20004276897b00560e2422a844f0102098471d858d12823b8c72a92db074655ac1e7953681034eec743805b2a82200477f400181063ab4040800109da4a6c75584ff2d9a2f144c343b983e207ccaac41a384f2012c01440019d5602040418ead046e08f40d184a7000200ac0198031005e358c1dd83b90236298c49e40018346020400089471296129c2658d63009a3c5c77949478102068c00084a7128e358c026898694d3163472a4a638e125452000c0010346298c4a5c58b1da601741c4858b0b3239640a996bd1295298e000894783460e2453493cd128e01645318a7182a60262531c85f2516160c5314001834600045388153128d29c62cc858b14df054c72c49499c9e533472d42c382a63922000c0810346129c6b18049000239d43cb858b1cf900061c481a3094e358c040804b01063ab411b800110c2217c96992f7251621ec16188db129216642c590df12620cc4a9c4949894e358c0258049010611542278a6906de27f496d831b07ca1cf44a4807f0f2e5b2478f96cb0a22177c6234a69823e251a000c73d0132000402c8201129216644a3c797128d252602c96c71cb1251e32e86570ca2196c79c92fe8f4b52147628ec91d8e1d6c3d2870726b5135602e8e9887733aec738870b0e4e0d0c15483b90631068e0408ead03461354015803300620eec11b823d02360d0c75d8709099113561c48ead046e08f44a48947029a04549a981130586) (ReplayFast.packedGroup 6 0x1df424c45c781c6091a2b9c04b06860aa22b4c5450cbe15a42d145658aca15cc32f42d185a209aa125c04904964dc49f4458382de1ea2292c05d0b05135628a8e0487d31c2c1a082a487834bdc47443b980a213221c4c7030c19086e381850d098d068e39883070ea105f6037816d042207aa055c23b047a068a043c07d0c06021a051c3ab0515021e2fd821a810316a49d4400180023824055808100da3bea040c0871d5a05f427683b900e6028c256808114c9028e7568087077201cc32e865701463bdc421859e81473ab404380ab02fa0ee403880a300de01cc1c4884304c10e2632b865b010e181c227845506d20e2478383e91d16178c69543b9a6960f0405742619d3e3aa42778ea282fb02ac9a5808707123ab432e823b0cae08f413080af02fa0ee479f8e4d089e09ecb508aad06a63a621dcd34b0cba08ec32b823d017a3cfc227827b2d42299c74c83531c99098622a8657089e196c11c8073014a01c403780a301420da43038d27290621ea055c0ab015e4d2c75687a5077213b49bc8577047a08dc08983310a9e05f41c48ef30776437a055c3b909da4d2c04383891d5a195c32d807300e202ac054806d00de181c29280b104c24de43d2857709aa437a292c44f08aa0da411c8b77167e2d7c5be81b710f50ee61c48087077202bc058844f00e2115403683690b8e149403986570cb601bc3038ead04721b1443d8b7b014e2daa43dce8506a6392a362ca6510860fa22e3c0730cae196c037860704722e545bb8b9b16c6029c4cc8b408a4b0ee405780731d5a02062e380730101135611e823702260cc49bc854f071213541ddc6fd07750ee6756934b07810b0e37e803f0771021e161808700e64d2c0578ead078305f4752430b818603141118312810f0004704830b010e3ab49a585250d8a02bc94d88df10f602bc1c48ead0cba195c2cf813b0f4a0f0246fc2390cba195c11e859f1df6052a43dcf0709e23bca362d3350a4b4d2c18580871b063ab422a844f108605f413080af00e201b41b4852500da3932292c071138e3a64a6e835301462e52185cd831d55021e6c183890cba195c27682c30a4a14ac9a5830b1e161b140438ed70b3e197432b8efb13161672043c6c5047a08e403594291cba3bec043814a8d8b01c40368ed728523972185c6c5061621ea3d2c237047a1e92185c0a5061602ba43dcead046e08f499987a58686044a362d33309da0e2418583c089ab3bc476794291ca90f0611b823d022a153c08983311de61bbc86f83bb807e1e92185c65d0cae0c2a1dcd4850756534a185c1570b3d0b0e0008e0882fb05749a94127807e1bf499c40818cba195c03685a680033ab4000808102fa049c6c194a705865ab2130c14d26a602c2093c08100023ab432e84550cae113c2538d6304c202bc03c836912d6168c25380811ac6098405780791d5a0004227845506d225ac0be82c3024e3b3c76d84fd1daa1fd44038e011dbd049e1c4800102fa129c0408d6304c202c4057807d00f23ab4227845506d225ac16181270dfe1cbc27683b90ea24f3402b808307760f041858e2487830f0427e8efd1d26380a1e0ce8d1d9a3ba21ddc0b1010611242278807101a12440af8b92877339547288e611c9613f470181f91cb62034729426182fa13b4756929b094e02046b1800101060e2422a823b089e08f41dd858d00f2166476982611e3e00a41b5835504f20ee453343bb9d5a129c0408d6300021cbc22a844f06d24e7432e86570b4605f42768ead2536129c0408d6300021cbc37f8083046e08f42b8875102360d0c188880d10123a7c27e8f290f323cba0bec0811d5a00041c48455047608dc227823d02fa0b0c09383bb094e358c289858d06d2162c9e68aad0052015c03e83c10ae24d4c08d814d06620d0c4c343c1889e11541b493cd15562abc22980b10132218442f928b10e20f049e787991c6239447428ee110f620241fa8d988783197432b86510cb6390476d92ff2a963a420bec17d07770eec751417d8782020400083891d5a129c6b193ff127e1b14706814d09aa3a7c2538d63047a08ec014827902fa00cc04c885f25164f3c2cc88de82fb05f476746c5894e02046b186c500ba016472846c5889e129c0408d6308aa0da4537823d047624fc01483c100023ab49ff83891322395476783530d8a2ab24c8c27900023ab49ff84a70102358c1c480330132218442f92d3251605f44c8854f2a0612dc75c956093230e2404084a71ac600047568279089e11541b4872f0dfe020c11b823d02360cc47128d1d1d721b163a78a6682fb08dc11e8eb70d8a05f468e493f8782000475693ff094e02046b1838908aa113c02b807906d224fc4b5c72f273924fe5378ef314e600ccb5e48df846e08f47628efd0062347404c833110c2046c96995048d8b3adc76780311d96540a1e0c38901020eec05780b100ae00747838d6313210eee04080011d5a0f0401681271c720f040188e971d5a02041e08033046e08f41a183bb0235049e0188033046e08f4161896b1d7615c409343c180be020400083891d5a08dc11e86c5127e0f04161857126a6056408d814d06620d0c04c885f267e237c68e8e5527ca3bf21e0c93f0781298e1808726931708f411c836500ee052a4c3ce9f1a3a3a5a49fc0810d8a3ab4000872b127e017c1c4814d0132))))) (q (q (q (ReplayFast.packedGroup 6 0x3b8e07c8ee3005152061bf8daa877b0ef4b2948e9a84632c4a4087670f924a9ca1188e9288a0a3c6208def0cda038c1bf8dab000223546eb94831112223c94289050aba191413685611a0d520e9fc817b085a0f22a40c7c911d25114216828f08ce393c1e48edb07220d3402481a4a8ff16e489e5477864a0d1a474d42319622c2c587944508560a3c3e492a71c9e3ba41e48def072605ec33680e31be64fe4447890511d21d9c3bc87730ab61b9c26484af0e9237a405f863909ba14da474c8e92889220e441820ea8cb19aca32547183965182a36c26d1a0d51960c38244a8b301b40388368a89f1e2c4728368a88b508ca1fc3871a8d50c60e8960e876b11441da8346a85b1f2495354238852577aa0dc1872cd550362649527009a0d1294ec46705324a72a01c46705324c4aa00c015004e06929ffc48509254ff639b878c8f9b119c3e6877910453c1e3e781af1e0d4fe60718242a5a34b442d353f78caa4fd607c80dca7e70b747c753f1828a51829f4c5bf0fb21f0c7694b3b8b7a2cea780c47f0d0e3c04b1d53e7a1fe0f4c88853d98c62182a9e8c4f11f714a0e23f9282a79b0e3c1fa53cb895e48a29e1c26b00ea4a1a9dfc4670342042c12753a592f2382a9ccc14504cd4dc6325864f0b4d4db62a285a6a6d7136c9b4c68f0b393e7602080c29e733ce47ce536592fa382a9afd3b900de03020c9c5cf03254d56342847f1c160704780535388f64b6a9a8d14122861e3c89f43b38766115a4c3c1cd130e0fe439d82cd00ee099a9a6c467053206841e153358c6208b2999c08f1bd14c9603781eaa62701041a252ff8f9e20ca979c07526554a0e192836912b2047c3c0928314e94bb603888e4a5c713b43a252db8f0e3af4941d2832c754b264618880a53b042c1a252998c2e4a72940c7e103c20fe2904c6870ac13ffea1f95eb25b60b24b20807b2ce13f6633b944a9e7f4fec3034f3bac9a4b6c164807b0c153ce67c582db1fb13cde23588352c213cd63e78e0e9e67112c1c88f31828a4a1a795c6831cb93ca63478c469e4f1f3c3c088329e4718e47884e938a8a1604749951a9e3f0cb49f54f1b8eee20a278cc44d06993c5e696812519913c463a788189e1f136c2d04f0d92de182a785c1d309c6182a784c4af0ab5237e225845111bd3c1e7078f01a506097277fce0f2afe097277ed63b25da29d277dc1cf0b053be619484568537119c14d87cb07893af63438ebc9def072ca224ef380da0312766c1111d993bc630a929c828b05149cc4eef88f6097a776c14728593bae11d839125313b660a18ed89dd30a640cf83c89dcf472486083d124113b960d0967a9dc70c4c038831a9dc301ec1664edf833206840144edd839a160a73ac62d1ce93b6e228844707893b6609e80289daf065c0144ed584d64a8c0f54ed387261ec273dce7b1c753b461e283c7009e0a92767c46725324aac1c986e69d9b19dc12b4ecba26a437c16d90f49d934aaca4d84569d8f01dc4724ec5a6fe094c02493889d83351c1bd8daa9d7f0e4c22b4ebd824a097a743ccbd0b8e37f21e5ce8707953aee2548f2a9aa335442e38c709d7301342644eb78cee44f42b8937e9d5f01c4164432f81b20cba755c3290a8d3a8e94694329d33222c2e34e938b52512a748c46d02220d2a747c48908ad3a360e0868504b93a2e3738e85058e0fda744c38f1c9d3a1e228834c9d0b1f6c3ef86e69d070e3ca564e7d8fba1b9a73cc46904a539de34785a29ceb136c3054e7385d6558a738c03b2a811c7638e9350834714b40d1451789fa145a701c2df1c0539be02e8ecc9cdb01747984e6589ee3b62731c2ed2ab53986032941a9cbf13c49e84d838e1a360a72ec47d2c0134762a28d1c932319f44c84e5b8dda53ba051c6fb014539662e0965e9caf1194af248e182a2238272ac6872b45394e22d959c9ca30b94aa74e4f88ce5772726c03b2a85392e01e94ce9c93018ca40432384ea0c8a2a1c4a10a85212e250884a9c8f117470d4e0f8d0e383a705c4791c1538063458e0096bf1a2c5af496b88d625aa3d2c66f0f49135603984d49c8b00fca814e4380d65592720c07d2ced38f627e93e69c7700f4a424e3980de55c271bc46d2b0138d603e951c9c670b84a2c4d29890a4f1a497c237125d160e3498d288ae71c2c2b943b7876e160a1dcc70d0771358e2538d629c63014ca624e2f8cf259b2715c30d2add389e293947e988f01fc6234e2580a64da2711c23708e220a43bb87710cbe16fc3734e1f88fe4a144bc8e1e9c431214b464e1f8d0e383c12e87cf035e182270ec6650d3d386e33696a49c2b4dfcb4e81169c1f11fc4174e0d85724e52705c6832b1d38062a285ab0b45360e26086772cf935fe343928512f209741ea882e8b8f19b42e34d29891605241374d1f8cfe1a7268ed46d0af5345623695ec91bf0e4446f4bc5820a58da5bdc9350d392dd633e86670d392dae0f0947696bf19bc2d586b296774c9412e4193819e00d40c94aaf8d0a06dc12e4aad8c3618f2549c681106e1a7c99089350f024a149c2811f04bd29ce3498a6f82724a1a534c69d13334c7441749918c264a724c5c4872af5261e0e6848907e925ae3e48822927f119424295e491d31144222828f068d237e1b5836f01a6572243dc4672b360f123d2c5450b5615fa362c0512bf1197633b937e8c1b) (q (ReplayFast.packedGroup 6 0x237c41a81a70c1a0c940a69477068a1de4b6293790f82115c3d688110e9e0c1c73e45c38c1a0c940a6836d04f60af42e1800f052251dc1a287730ef25ad4373831b0f821d3c41285b90c96514a2e1c36d057a0aec13d92df08960c944c581a70c1a05341b2829306020e642b98773265258e437385b90052170ca1a81790c5a07a21ccc8231e3e52aa1b2c36d057a09ec306832528ee0d143b98779022a1b9c06b87c1104a192c2d185a70b72144478840b1961e053441a860d064a051c0a080b106ce0d94b6c827905260a44a7c8eed0dca0e62058c14d106a18340a08b0f064a5bac05889592db2112c13c829305224dec4ca87732551265646f81a71dda26543a486e70f82170c3d881790fb207a24cac995063102c641a860d0282237c0d3814d04f60af4058937b2d6a0054148947706361dcc3bc874f0dce1f0473ed333275d02c619292a901620d143b987792dbd2656036814d0186237c0d38eed1cfa05e432986590b861b9c26e89952dc539f60f481750d1e136c3168605286a39f2b6fc27906c2115cb6f96daadd70ae42438958add31454061538188f21f2c3ea81b9270137fe6ff80e3197d5b9e07e80d72d9d4f769ee8310adcb403c0aa8fcaadc74e9c1148c40adc309b478b43998732115ab6fc6e3004e0e6ab6dc2bd06020bf437387c12db55b76b3d9054adb71eb440856d9868a5ad418856d7895e140ab6ad28512f23bf2b69c14927095b460d78582ad9f16e42cf56b38f0220b278bd6b32d9e34b423e8ec118e2237c69a845b19923c5c53a88971116354469688e908c2183496dc83525b558162409604ad9f5b3cb648cb0ad9f237cb67837f1b295b3eb5996cf2d9236aab67c47d2d92341c75e88972d9b222cb65d5eb1be55b2621995de9d0f116caf58e868f971a0c3e556c79d260d32b60c88b2bd532f60c48cbcad675acca4056bf852202cc18d56bd84f209ec18956b78c72311ab59d6b32b0156a641d95a8ab37063cacd56b580820452b59d6b311d14ace24292b2ad671214230937cad5f06e4b2f56ad872a0fe2b52d28512f229d4b1d811f2d495aae05f822aad53341c6e38dd7188248240c2889711160902b4bc6752d2d23a64749528acdb0c4cb368318ad4f06bc3e7878107fd5a963c0837291d320ecad288e887b7230c46883db063a0aac1b448e991d20e146408cd91ab611ec46f8d691d7a225c44595eb1b115a5e3bb87c71041526e33a8499104a1dc43bb94aa91d323a4a4d567b830a063c6274e1b871a224470d48e991d210cc41d846527fd596615c83fe9e4f11fc343848305721064b3d9659113620d44c18491088a111c1fb8f2706d559f63a78318acb3121c15c84192cf6226c4c18e0f2c761f3c3c09658acf7106423f868714ea097408f81af1316114470654d3a9a62232b3bc4051bad0d7e1ca8e0c81b30d7c06c433386662342b36c0452cc9597e23c87d52702382ab1fc70b2c7d59361628368ac930e5422b56418e0a0a9ab1fc045054d58469f78a74ac1f4a144bc8eff08a23bf2b00c7e103aa248c4fe93d8abdb1ecc40955eb88b619ac0c782449dfb11fc77e4e8d88ee3a32af4c88b0489531e02994c6abcb2234aebc8c10759231e0e0868507ba231c12e55c991822262ad3d5a71b7a102461b55a7880e100c61855a39bae100c6e3559d89061242acdd2bd075d563e00880190181539e1a583470096539aac0c37f070e34b2abfc02100260452abdc46b2c2155c602580490785520e6838c41036a375a46fc8df2a52520cab7c4830f7d3fe67fa87951ff155a60c38f4c8f7f11ac21496488f731efc35e87b8aacb120c72b55638d264a82ab0c5a709b616e2aaec75d0b4d556e00681a4aab311aca578828854b4a44152554f878e013c1e2554b802e003408b5549a95e208aaa3c023002a044aaa1c68708fe0972aa0c47f1afd29d623f8a74aa770a9402283c2aa73375c62084071a8d54de19580fb28cd54ce7058df49e7f1a3c79f5529870a35f2a92c781023e0db2a8ed63f06d9545615581af07b554361c08d46853f068414f83c8aa0f0cacb1c550584fa09ec1b554ed9dda53b2a81c8c707b50a961e1870f05491f2e3ea88328f870e3c3e587c31d1553e63c4878b0dcd0f5e4bc83d70f0258ea1ebc477046a4a144bc8a7507ae047c468831d06dd53de0ee81d7005153d60a4858329e71d8ca77c07b06d153b61b69697058a00a21ebc4790d0e383c1eb825ca9d3012402583c8a89f0e1c1c28d208ec7513c1b742db9ee63d9c16d8f64877b0ef471740d981b21d8a772c67708d23b92a6ec5c10cbd3cc634992a11e614db6347936ca9af2264a69c885041553463d9817b2cd5533e2d185a10a96575a940c48925013bfe343847f250a25e477f470f87861c3c1e354cd8f9e183a799c6931e65531603e81ea9d1f0e3c747549ba93636aaa5ac20b296705ecb294b3b8d0a185c59d54af878a1c2c76854ad9132221410354a18c8e155aa4dc3771af9521603a81e4a73701349cd54458d2209ba999d33318813f9e0718fe68c831a4c32046a38d46260a94ec9791e553b8e11988909d9f08bc112863103dd23a6474837706f63482474cd2d0702356a46fd445085a119ca41944511d219e43e488290ee61de4a118e4f161e0e44225827f064a4a74233828f068a08dc77188df0e563b3aa41d4232901) (ReplayFast.packedGroup 6 0x422c01b8f12adc7011477955c99ad62eb4b438ca0ab57067c0cb81448797119c02680510795569e7f881551edd540e27586d70b8943ee0e7862f0c0d36f603a807727990d5e1ab835321f50dd6a818dbd06ea3462a81cd551a4a0e045c9437b96d2337c1bd8cc28cbb041c32e543f8d3e225412f52d9a3460d54906437586ea0ddc5bc4efd8cb2169a5e1c621178536f61bd8375170935a64bc9285064a121c77e4d3d884602e43a496e29a6b57ac9f78e8c9a5b04e4b474cc9803200340d54c718d0a07041314b9d8172059a5bfc48914e510f623d8aae87b70f6c231898501622e7421e95db16fd2e761ed8463130a564c696837d0706356a45ec7070efd10f6082824f25b211341a2834b009e578a1edd5d307b622f46b48b9d14de261469a8c9f2b5636f467a95a71862482444b888b06fa3654241813b064a0da41559503087a5bca45ec3db130a0e0c69a43db917a0f6c4c295db18e20df464848bd87b62614638838319010f6eae988bd07b656ac5ce8a6f130a34f4aed95a706fa332269ec8bd2bb656ac1ed837d1b41332667495c9184922f6ae983db2b562e7453789852b4e0e0c6b996f519b10f6ead58b9d14de26141ed84612ba634f41c68cc92b4e301c904928511790f6e5ce89852b56574c69e838d14de332423f845b18c6569c6968c07287e120c09d83db08ca22f2b7ad5c9182934b669083791a595bcea328dcca75b38c4b1593ad0af95bc6272860e973b26145ce56ef8902395a5ced5a5173957261c68185075a540c16c94ac875b0e3422d8185241257241d6550388fe06d4a814b9d81622dfe5bf837d173929be349848514dd22f644488bd08b6061472983af0cc21ecc4125503aa064822b76c38d26655b9e0e882c507f5569ead38d35180e101469e56e385820c624a0c03312815b664ca96d90dcd5b8621082b928aa262ab6dc749102d5216b6d9484ab47568c6a356df8216066c12756dd808a0302b6dc01f0032052ab6cc8bb0046052ab65c5990b2614c2b54c7790f8e208a463c477118d5a9e0a3836cab17116cac5567b886e08b2a10d653032a5084b48558b8cd6562a631c233046a318aa38c677033651c21afc1c706bd3b362368ecca89f59e4994543f980e33240da8d3c816302c4a27943eab03095ca9883448f9711e43e5544fa89e576c05895809d7b11f475e567788c256b2af2c7b31aa132f60c28cbcab3f121cb075583ab0658ac41154ad88f21a1c0da94ad04b9513e058944eab371194ab0c4812b5102c616980b0a957047c99454838d1e387aa38c10d04a1514e1ca8e0ca8435a7476c42b183c2160a139c27328420ac29d7d3af1be550d63ec85bf0c094ebe0c483aea6f70514a388028a6b70624b355333863e11642204f118a56504a058c0b11e2226145858b0f2c3a38bc38388df0f824ccc21b94812a521dcc3738749057a0c4c2b992cea66737cc68388df1b8e38bc62081892ca64a0c0b6816f02e252047068dd7290659dc904908311321fb44028885212a081c3ea9333276a37d2706c4211c194ca634795611ced4af620283ae9e2f003c00f81a89e2302c47888f171e0e38bc2388679046e5204245832508ae0edc1295283aca65a740d44f238c5a16e278bc0b11e0e3c4446f8dc72c3a38bc38387b30cf218346f7877316162c3c4cb84211d0a37cc37386690e920b0440b83fb0c2206bc0e681e1188237d40c4966b1222221c104808306313c4605895291e0f11c4a484ecf823e5a9a743c487057211fc3438e0d1e0e0fda497c693046e4aac33b892f0a8a4a8c798460d88de18324cbc46f132d39f623784569aff164ca254d5188b6566caf549958042006c0a548e9a7de394a3d6d59f07590f7620283dc8e3b4af472946e588b60614af28e5286cb1ebc2e0839a81633c5c058943f04da332447488df1a6a31c422d832509060e646a8888906ca5b521ccc46f0efa539c9534365906a576a058cf1711d25b24b7088df1b8e02c41b288df1962341c6eb845b08fe1b94b548437073235fc2e146e588de037c07192a90efa37ba1ccc3990b872224b654399a50a25e453a963b023e054c3c0879706da3da4183910886cb0c246834363872e0fda184c2b9090e4a0a058c8df016210dc2378835034e18340a68dc7161e0d8c0a98cb12cf65b747a685b9061210dcb3d8f4d061e11bc1929477068a1dcc3bc957f281a0d94b3d96dd209a4164828852b00c61c7482b4365857a0c0c37387c1275d02c60588835029a0c9446f8dc7161e11bc3068363023e0d944c586e5068a0e64008800d0b851b96237860d029a09e414994f90f82208c79185730b724ca21ccc7890f1611bc306832528ee0d143bc957f022a1b9c00b87c1104a3c8c32596e728ae18c43ec881286cb11bc41a860d06c6047c587814d064a237cb75836d05760e641a283650022170e05980491d9d0e661b682bd04f611bc306814d05260e643b985730dce4ca43e08f230b710d8e6588d072c223a1a058c46f106a053419288df1b8e18340d38b0f0162170c1b1800f052251dc1a296d90ef25b14b5a87c106364ebc3a7933286c70c9458788350c1a237c0a683630dca09e414994f90f82208c2b993290b721d3c788852b06311b9618983112db21d3c00b80c286c720d43c48b0f064a09ec1b182bb0f5a0a4c9ad96db0dca115a3d6c363161e))) (q (ReplayFast.packedGroup 6 0x3e7c80087b91f1242dc451886d114a233443d90c3218a16dc7d050c58f3a484a861c79d24e516de1d2803f066e1e7492a85b7019207c420745b782ba056c80b85b7208121ee8c4920b24d249441d28d2f081e21ec0f88d1901920cd40ae9010a16f1fbc3fa87e90fee1c1437f870320023f267c48fc91fbf462490592691fbb00fca804fc99f063e863ce91909f070cdc09347b98e061bfc3fa87ef0f723e0c7c4d2370f3a48ca7c1c7ef0fea1fdc3a586ff0e06092c3dc8f8320021d3438286e90fd23e847c492531f86437cbb183a509e65404921889f114a180c9458961216e1edc0fc86c1261253ac1e7896f23893e868c48fcf24d200c427992470c06430c0fc9309079e0f444b791ca9f131fbc3fa87b91f121e747ea4f898fde1fd43fb874b0dfe1c0c12587b91f0640043a687050fd213cc7c4879d24913e2601984f30c06162cbc18f890f225e1c9399309079e3e827c4d0c524da07e498483cf07a225bc8e64f83a41647a49098fa50f2213cc90691ff0b1647ca3dcd00104961d3438186ff0e0a1d2c37487f70fd21fbc3dc917b230213bc7e48f83235e3e227c1d0df1f063e2a7e4cfdf1f923efc3c8858b1fb946be01f85cb074a5e04a8051818fde1fa43fb86e90e961c14381874d0496400437f87b922f61e747db517b89ee13f48bd9181235e479c8f7879123ca162c8f651af840a46ba8c0d241244a48bc3c8858b247d45ee86f918322f61e442c59180a35f00c41d2828b2612227c45283cf251625843db86c12226180c4b791af29d61e7485951afa36e46bc3c8858b23691ee63dc84f709fa488c8f5917f2476180c1028031215e4c241e783d112de46ca3dccfa71fb63e1c7da85cb074a00fc3dc9363a6c60a2a833c3a5246940061258f9f0e061bfc38287f70fd21fd43f7896b2d525a5c41086710706357c6bc8d7d1aee187c257923523d20e948be424b9f3e1d3437f87050e961fa43f78d3f2c3a25acb5488232d2e32a46df8de51aea378c0c7828301da1db4833824b20013ebe33795949f434924301896f21920f448e94f9f8dfe1fa43f7977a9f133ebc7d18fa71f3e1e442c58fa89f073e0c3c8858b1f113e7e7cf84ef1f415e2e34088370d3e4c747075783a31246443c8918a9f0b437c7e182ef23fd3e0e7c184ef1f09591ebc1927699933324b23578988be5ce424849998cfe266216bd21723320b5c8ed555b8032556a7b1cf63040a13f48f74f639f6e3ebc27781fd1f82180c7b1578789e607e492486032191493693b9217233248f41d2803f2ace13bca80924d114a180c46690d12f0b07f42075783a4d6172c91e5781a6c61ee2bbfc2432efb4adc34d5187a30e13bc8c1577b88ca208abbcc6630cfa59aca1b869aaeef06d423b9674aeeb20e47175773907a2092bb8ce5327de2abab57c38d2d5d56ce23295b2aedf16bc35a564590765912bb6c7c92e755dae333866316b1151e3b8854691af0c7c46b8e5caed3116c122576788fa5c2a9fcc66d27f139960188e64ad5311bcb544c7188ee31c21afc41f06bd4ffe23193fe814700ec051569f88c25242a83c45b2d3d3c7e0a095068f131e2478f576588aa00043b3844906955d8e01890de856b01ac15a4a9388fe2a4a711c6791c451b0e03086c2ace71a1cb394d3b835e34eabb0d7611bca188461c57618c4a187c61e575f88f2365abaec663263d5d6e3f08604a63f19fc98f869c980b301431286211a913016602861f18055d661e2950f07855d5e22e8246aeab0754a0757538a8a15e2ba8ce0b19ed2c66ba48b1b0c262c62ba7cb1b15ce4d54526574d8c7218c4275574b802e003408d57498c32187c59754df9c8e35aa9f9c19729bd46769f9919d05be3e7a9f9c2f527e55d1e0bd8224ae8b365c9aa8da89ddf04947774efd8d1e181a329c6531df95d0e03e84eaae47225434f56f79ad64d546bd4fe19a0a184c6814f4b926e1a7a75cd6f71e9605547f045778aee3ae25a3d723168d5d061f98604ae075c0c8134d4f8cca198c6a743cb8796130ab9fc6cb09d55cf622e8244ae7711ac414499993321a7ab9cc44b08860f12a03d4070b4d5cde00f8011022d5cd60b881a4ae670b541758f90a44309e491057318cf220a2b97c6390a715cb622f936e9d1f137439f4bc384723a3a5a3cbc3168d599e1a19666ae573b7c12957298cfe1a7a910c27d068d3ece9108fb309e23eea910c4f909fe4882b93c6650cc637aab92c6650cc636cab91c6250c3e2d22b90c05f1cbd5c7e5a2862117795c763b38000a9bf1704a6f571b8cca198c5e45719a5f61304423870d07915c5e33c8ec4ae2b1c0438283c4ae270a5402883c8ae235c4461e861b1be15c463108613187d4296852921107b2468ab87c6670cca198c65b43cb80a60f2a1dac46707695c36332866316411f1623587c510515c2e33f8a688af319d42bc53878cee15e25b6c1af2ce91cee5b68b6085a31cec9c382d0adff09e4b7f4b6d969e391c5b64c5381c6314a12dc68110ba096ab84ccd11c8e316ab83c1030051537e1c894deae0b55c408a570382a63dba007c00f001a052ab80c88b048d3b5e0248ed6adff09ec18856fd9116391ab7dd13f0e364492b7cc70909813ae63848eb8adef054c0a88f46adeb3ac405756f3a04e3fc40a78f6e912b225412e56758d0259d412e4f13a1c243dc7f99145220e) (q (ReplayFast.packedGroup 6 0x1d3c05f85369d3f435486284a50d521abc74f92a0a1ab129488a50d18d5a1a9c95050cf894e12a434981390b3d125622f8494a19b04ec3c650c98d623ad435286ab25414316252912095cf29342b08ae68977129c25284f7243d0f8e2e884ba87c30f8c1f050c38d961b543bf50bb8df600fc9b18e7e9a6706240c28c6e97ff34cc633818717fd42de038941ca16b053c04a405b80b600c40fc82ef013542ce2e88e3b074e4afa857d0e105d63dc2855c68d0d6d411e8239132a14f429c84385e5225d429e2f185e12129426e84d90510b96417a84dc5cf0b9a447284cc6f7208938c697d81091c61411e89a84f522453e263388f88a08b0cdc1749338a073014c6b19534a067088c063487f80de21fa810d34525724cb2003c2030bc2001c42640098bc2002442641fd83fa5302806c3cf0bbe05f2800c05f005e07fc04d496d80d625b27eec80509253f560ad96e29f8320ac8a94fb78f0e349a15bc8ab056d17e64b785f9188d23263d188c89f43505c04d4f9f89e238ea3aac7dd0c0909ce1aa875504e53e2e39482d51c924a340934f8988ca5dca7b1c33726713d0e038804505fe0312797c6ab2a2d3c8637784f127453a56231824e9cff172c37c87ba94f7178439287d6923f1cac3a848c9874e39ea457c2db05e60b9c86c48a3830e534ca3246c18f0e4c822fec46b0ce2584a2b4c68d090a09aa26ac1b50ac21014a6b428d80761bec146440b80de010c48f40678fde4034033840b060e43fa205c56909da13543fb87f50fde102c7b192372f0e3f52205c7ef0fea15a42058a7b1fba3f02205d00d0fde1fa426a84ed0ad2019c3fa8a7b1f3e102c169858d1efa13b401984fd1f4249cc8e9956b10b621848c892f72a01102e1699241236e3edc913885b0b1a460c81c80312ad60abe450950080cf1fbc2b491210fde1fd43f484d5201a15a42fe84ed09de019c301913080cf1fbc3fa87e909aa40342b485fd09fa019c205830d1ef9019e3f787f50fd2135480685690bfa13bc169924f24be435c2c683d100ce07f48238353055e22c435fc8cd0819102e3f787f50fd2135480685690bfa13bc16985cb0d7e228c85a83a508151afe3f787f50fd2135480685690bfa172c37c84fd05a61afc01f83a52a02102c44f88a521824a2c4b0858d0f7640843608e488d7f1fbc26a82ab2136437c7c583d10b1a51ac819858b0fc20d4c1b68d9c8bfb0aac276923724e649542fe8a7b1faa4924301858d20023e822fec2d3061a464401f9501113e4a2c2fe860324921ca40358e49279e41122fed501113e4a2c864893307a2019c9249309055e16341a990988ad315a43f7913c881707f41e8840b119217f494586be8bfb232c464895f25163e222b4c8af09da180c80684d50fee1fa43fa87ef0ad2086c7978e9503fa3d0cb898051008e08ac7908e7e8ad313b445785890b1a1cb4853800d0b1613ac2fe85692631429e12584c6a13341040fe9020915f092c27688af008e131a457c8af0fde1fd48a484f722614116820901b8b2649c2457c7ef1ef921b672496b110da22ba806c4ed04961cb43a8500189fa00cc8e98e6f21913f7691384fd24913e8682084fd20713e7e7e5925509fa48c253dca7b1faa13cc91b4a7b89de13dc7db48a3a30e464243dc06d018521c60188a7a8f73017416f80988b6f1ca49b344d58fde1fdc888424ba0021c0c37f87050fee1fa43f784d511964bdc43d824b242e466491e8fdd24ed092e43d872d0e9a1ee43f787e90fee1ba43a587050dfe1c0c7cf824b200216dc26a88cb25ee21c4a3587e125da180c69b8fa10e9a3e7c80087b90fde1fa43fb86e90e961c1437f8703049616dc26a88cb25ee21c4a3587e11a6e21ec39692ed0c06228c3cc900d2406162c90a500d87a2459c7ee91d890f71d343dc87ef0fd21fdc37487050dfe1c0c7cf824b200216dc26a88cb25ee21c43ce887b201a460a438c8710f3a461c80684ef007e47f4a80924ea01b47bc9208ee7874a0cdc143487190e213bc8fa91851fba492a438d1eb22fe48ecab683a5245a4034143815d070a2de226ac5b72002092c38186ff0e0a1fdc3f484d510e2446c27791f5230a46bc925487189aa16dc800824b0e061c143fb87e90fde1e748c3912109de47f48d7924e89ab16dc3dc90011f3e1d3438186ff0e0a1d2c3fb87e90e5a1fbca3587e125da3b9c438896510aa1352773c6031dce34dc3ce8fa1a3d642bc1e891b29dcf47bc920918321663b9c8db4871a0021c143f78871113e135626a879d10f73e0c86f858b0f26466a26ac5b70e9a1ee43a590010e061bfc38286e90fee1fa43f7924d0c061e6443d84d50b16485480d956d232d228e451879d214e433c7ee90989147435c8558fdd213521c6438879d0e5a1d343dc946b0fc24bb43a590011f3e1fdc3f788a29dcf07f41e883a50815228e30187931dce228c86a858b21813b9e8e4858b23c1228e3018d3707a23b9c2c5921a90e321c4945872d0e9a1ee4a3587e125da1d2c30190010e061bfc38286e90fee1fa43fa87ef1146485c8cc964723b649dc86883a51f131eec36094ea91471cb43a687b928d61f84976874b0c0616dc80086ff0e0a1fdc3f4879910f613542c5858d23ae433480d904500ce033c0a8937290f7437c901925b21760e94bc245b78fde1fd43f487f70e961c1437f87030e9a) (ReplayFast.packedGroup 6 0x1b7c36c84a7004e0074254815b14de169c0f2878d086a02e4241936f088e1d8a033c4a70952129425586f70ce21a2c3ce8b070c0a1adc41a806714ca197a3cec2730c2a2c0a3acc1cf0c0d1bde37b827289f70a1c13984fb0eb216ac37bc6f7161d1d6627d88a50eb113ee27d86a92bbd13ee27d87588def187c581459189064d2227dc27309f61642354c005061e212a2c8c4a7224d136633986b689371bdc7b1428784e6435425384ef224509ce89989bb13120b4c00284a50b222a5c1868307061e09cc8f491a3241645d47c18b2900d6227c81a928b279e126a139c2731312001454b830d0b2213644dd88cb00d609cc4c4859105a61294143923724d63e0c594889f20824a2c9e7901a850f1e744dd88cb00d60a1c4c48005152e164416984ed003a005425292330fd2454c04f83d3115a22c497b88cd2ae6103480881f10d51232e139800513122a5c183859111950a1e1398989000a2a5c1838591050e232e8e5879d23a50a1e1398989000a2a5c18783070b2226ec169806b0e52232c4568e49050e3842465c30f061a0b4c25292f71f9113668c8879d23110a1e4dd872913120b4c724806b279e001454b830f00ce0a1c81a849b8b264832143c9bb0e5226241698e4900d64f3c0028a97061a1644276801d002a1294499849b01860a1c818859323150a1e0f884d9081e232c97b8b2f0df65404143803f066e48ca597d2351f0649a226cc3a3074a41ec10890c68937056c3ce903a84e72a5c3f787fb131200141878307061a16444dd82d3094a13643948b2f00d62ce470888ad25ee09cc8be91e9246a1bdc773427393120b4c0028a97060e0c3c3f789bb0b220c343fd84d90e522cbc0358e11115a4bdc2528b3909361bd47c1903122ea46348c787a307a6164c139918a9c234f3c1598e11013e4b642c990349c2349bc2c9903e967348cc8c49153241649a401f90d7013d2cbe4dd89890b22001454b830d060e0c3c3fd87ef09b21ca416984a51c9222b497b8b2f1fbe48ca597c9bb131216440028a97061a0c1c18787fb0fde136439482d31c9222b497b84a5165e1bdc19b82871652419c8f44b2f9312001454b830d21c12ca619b8f8a89b312948d891a322ca472c8e791d10dfa00fc82283a50f461362354c15d0185164600284ed0ece00042c8815d0ae21aa2452cafb095e2c0a35dc64b04a516464528b290ade153c4c4876700020b4c00284ed002a12a425284ab0cbe2cbc59c858f24ca404c186947323161aec2c8903c967316b459446bb806e0cd4b58886f114e4ce409386bb10da46c2597cb290b5a12a4594856f09561d9c00088a50cbe1a3c2c88693227e0054276801d000a030c3c0898905a6009c1869473061e0db43be8b2f03de566c7f9902902a2250a597d2cf03e2009c00a822903561f247894b2996521d9c00084ed0d5122964dd84a511492ca64dd8989000a1294594911721c213c4186913e965326ec25288a5000a1b7c368877f02b6262419889bb094a44fc88b9029060e3e2c87b46a98d5216e254bc4a5222e26ec278913e9377129c8924989894e449427686d90da21d44252913f114b13c488b484b89da1b643688750800b43c400284f722391d6625384a52225001600290f0897715c49674005800a384425d84a709de13ec7de87e91c32459a002c4bb000a177c8b390f08eaf04ecb7044d9914a25843db4005952e3f444dd8b2f1c22172425784bb1672198c4c484a5094e3ecc7e686f91f76385c24d867f106e019c9938fd3126a24ec39287a311f6216400287590eae1e82002c945125623ac425800509b126ee25384ab297a12ec7088a971f8612942538fb31f9a2ca43f78067106e16b44dd4b358cea2092594c4a709561a3c3028067166a12bc41b8b28966b20dc59a4a978976459c2538e1109de3efc36886d909da129c70884ef09f63ef43a885cb09762cd431289ef086e384c58149b3966a26cc347838506fe4a8454b8ab90cc22a4a8b3d7491672185459a4e19894e12aca5e4e138d1e129c25594110c0938462528f6a937702c44dd44bb9c32384c27784f7094a12ec70886a89c27386425d84a722ce384c35451679c32447625284a709fa444a878c4a7094a437688b912509e63dc270cce191f861aa635495cc9f873f0c25384a5245213cc9214e19894e1294a538e1888ef1a0423b9722a177129c255975a924b24948874fb989164a1a75dc66f2d293a7e3458eba8d5b1a2c32f4261894e129435690c904c11ab674f84a909561aa47dc86a70d5a197a7dcc4a71d46411a354c4a909561aa4357865e9d3f3a7c253913109de43248a44ea389da1b6436884a71f723a8c89887510ff60b4c0338807101244b4897912522061e8c27e8f6d061a43741d290ba9d473ee427686d90da213cc2778ea322923df40338801101a457c8ae875122220b4c186830721da43fc9f3803f2742435e94695009d473ee427784f309da1b6436880670ff6201c4048f71228a451c88387250ea20b4c186830721c243dc01f806b07a63a8ca804fb989da1b6436884a7094a448488987510ff60b4c03388071012447488f911722021e8c39284f71ed60c1c878806b07a650cc458892d14f512ee25d84a7094a3ee2868c4ff27a13ee67d884ef1f7112ee27e84ba888309d413b8440a193432475290d12279433e2d890cea18b)))) (q (q (ReplayFast.packedGroup 6 0x13ee09b8fb887ef12a42528ee682cb1b7c36886750efd019e03383f7138a13ec20c814d00ce1b6436f878d07ee1e740b286110f0212a425288370c7a24d44bc963b20621e841c28a3489f7019c36c86df0f1a0fdc3ce81650c221e0425384a9094a13ec09d89210b3e15ec33d868b01be041c20c859b138f289c20c459b906e4c7c2c7869d0876166c4fc458f906e163a27dc78102ca1b7c36c878d07ee019c3ce89c5083220dc27d8983120e184431e49c58d1619bc75d876700024a822cdd701126d163e23f931e895702ec0b342b7856e23ca033c0670d16106441b859b07ee059489e84a7094a409c88a9123100e202c0329135220a0bdc72f40678db21b7c3c683f7094e12a42cf89b30276019c9508671203610621fbc1650b1e12ac1fb86ab0b56019c95049b5894e12944da4591906e1062249c18727f10fde4e286d90dbe1e3420c84ab0b1e05943c083f70b221e040b286df0db21e342c784ab138a0fdc24186d1106a576c232809d09262014bbd43f7890616a41fb883525a90fde13684190c2218f449a897909f6271c465897904da106425384a90cfe20c423c967314860e1c518927f07ed271e25384a92ce629324e2c6d90dbe1e3413684190956163c0b286110f02129c25288370c7a24d44bc84fb164a16a472b8807136619d43fe92a1254e271caa389c5143a03847164b25906e12ac2c7859193661642255c6df0db2163c3c681650b66106413684ab1649395e41b88cb15e92c9641b86110c7a24d425384a92ce62922255c6d90dbe1e3424181650b1e09b42d885b31cae129c013801d0956119431d883b2b5212443fc8f12964309cc33f841894bb3a6449b49c5894e12a4b398a348f4312a42528677022215ea3cec4a709521a4c0a4859e82cb09cc20c88370f021b7c36c878d02ca2714136827308321e8433f8a5d1306226c4838e1d04e6106433f84a70956294c23f825d035e3bf45928b210cc61e7252ec273083219fcb1d883108f2290c524885988c655823d0c4a7095212942d485330a624e1c3a087671366594c33d868f1c721e84416963b0f9e297485391328f43260442c87a0938b09b41398419000a129c2558a4d0cfe20dc23f963b1306226c12e81af1dfa2c6cba78aaf090e279472b8af482cb1b7c36c878d04da09cc20c80050f0205944e28a4d143a20dc23f86672641271613682730832129c25285a90a6640d409d80bb010219ec3479401144e20dc013801d03ce1294253853104e6106434f893512f227149d3880922792716b1d89c4a06b12a4252903187c21df42bc43e189521294aa386750af5059636f86d90f1a09b413984190f023efc1f08165203720dc2c8c6df0db21e3413687811f7e19fc990869f087611fc49b898f13f23a6452943e184e61064002901b1499059636c86df0f1a04ec136827308321e04253801d002a12a425280230b6214cc2cf80bd0cae059408d83252062120c2c892b508c20f843b150319f7e292480dc47f106e4c82773c6771dcd3f263338fc8a02f1084b2e5013a026279280ac4a7094a445489184f12269404e30d8b1aa01719847df823725413f7ebbe95ea919712944659120944f199c3318a269f6313e47d84883a8ca061c4414ad3920a24ea542d6fd126d26d64da8e08941b2b4c5428e4714193f4e5039507153d3f4630886670d3624dc44595eb16053f360c484d49f931a6c95b95069f8711ecbb84fbf8cce199451043bdaba6009c06583bd25053ef63e48fbb907638ba3acc4a7095618c43488758912757ac44985d69f67188c049820e9ec712bc8284f1383ca183a773c1070af538663bf96449c2f121c211960e961f12bc88a441988322c3a709d3ef2bd538461c78a96891f426c82b44199076508c1ed43f789061b4400a84190572123c95a844505520fdc3f78312967312143df4b2f884a032a594c677020e095a4c4c45f13112c4e33b964e952f1f24534c46b078d29962798f7294b31fd418b4a2b907602c24e0c4a9094a1df408492c693771a4487d49b3846e19e49504989871e10441e348cb894e44c475184f122a122c6216828f0791212e72392b70c79207623e931e8fd3270451581b713f11e76309869c8d6b061cbbf46a984e62c3c41b86b504e62c3c33a8afb0cf2285c5818661002a1294011879d160e19f434c893711161fa440e86a9134e04549fc80e32016174480a47e98cc209cc58786b50cea2bec33e8699126a2c0c2de8679142e08cc00a84a5004648dc47d8553202e1aa408a479d8d6a09cc58786610c96129c255860521761f3c571867f08f229a237bd31d0d311ad61398b0f1606001457a86610c96129c25586210c26277c583883721f6181c85d8a49035e11dc57146a9800a2bd42d8913284e7001435486b516261a2c13986732c351ad633785ab0d6909ce3548005143a09cc4d5868b002a008c2a780e3022a38b437b46a98ce25dba153c30d054d13eeb1d898e84e71a2c36f86d9094e12a42d9859f219a3a7a033c01d002a4de40574005894a09cc27d84ef09ea446400280670d524f5a37bc671254100161399167094e12ac0028efc850f1214a9e4005850e005400284ed00ce007470c868f0fc21bdc061821100ce0054276801d000a030c71080c5086e09cc27d84f509de129c25280cb0fce1fbc91c8a6520ea173c4d98a588def) (q (ReplayFast.packedGroup 6 0x5c2c211811f024a06bc2f487cf07f62aa489291312cb253244038a6d29264ec22cdc023004e1d6458386b50832198c3098d1f126a25e42cd46578c6e009a254c2610d6a10641308023142e269c01386670cfe1a7c49a89790d5212a45248759160e166e705864115c512a60118a170cfe199c34f893711165a24546893512f24a1403384a7095229d475e811f1552169c3478657160e382c57188d50b351aa6011867f0d3e24d44bc84a70d52263c754912525421a3c5838693149211fc70785e92ce9263e011867f004e263c5248759160e184c581498f88fe008c03384a7250a25e453a825d1c1e047c0d785e50f9e59c45834261804e20dc52e4027804e1644345867104e6009c41a826125421ae44e389b50b5e008c57a4027804e106435ad0c904e5009e013802313be188458140278046009c50b89b30c7a24d4942868f0d26263a013c02304c208fc0138015034a277c58189a7030e188433f968720ae418c54687fd254e1ad24c7c02313be292450e8b069283105c77f47a1830e5cf2371c48b2b0d1b7e3f0901684c3098401392cf250619e4aec81070dbd0ef634884fa84c309840118a1684c3098420c823f077a008c2538027002a12940d289df1606061c828905309e2416441b8ea284c30ef40028261106a574403386ab1d3d0ef601183bd083209cc3198af4877b008c57a90cf0046292423f89df00ce129c013801d095216c49b585a103ce2c1c1de811f0c3606dc5578f1d21222264415885713222c0a1fbc5ad07ed0ef6b8683bd144d1b7e36f86d10efe5db21dec5b507ed055e17789408047580c37187a11cae10641de867f0d3e24d44bc802302ae019c4c78e5d2b7228e24c7c6e30f42395c20c867f0d3e24d44bc899f1cba263a4cfc7a11cae10645498156931f4a1425384a913a211fcb398aaf0d1e2af23d0c02302ae395c20c86610cce199471b89c114411b8e72b8590877b29bc011ce5708320ef437189af0cca008c0ab80670cfe20dc34f893512f23974b69899e8dc7008c11c86752ac5008e1de898f02ae395c20c80232ed611fc37140238046055c25484a50cee04443be85808dc72a4c360899e8047395c20c83bd135e19944c78157003a008c3718a9302951b8e72b8419077a26bc332815700ce4e144cf847b0d8320dc36043bd9cae106441b8a43077912ee23f8aaf0c3659fa1dec4bb1cae10644fc89e90cfe0ef47df869f126e222c03386df0db21b4425386e32db24dc441d957b06fe1e824f4ce57083220dc4f48a4382ae281e41d860c93d327e44f48e57083219fc54f8a430f0e2ad470e893711160ef450393f9030e2ae2521ca9f1cae1064349900b264211f455a8a43077a281a54fc15700ce5b4a4f4ce57083219fc0ab806713d2387449a89791cba5b4c4e84a8f90763c1a4fcc93f13f212ee41d84ba93f3395c20c83bd0cfe019c36f86d90da2129c37196d913f2281c33388370d3e20ec49a893726e22ae44bc888b2af657ac54749f9877a395c20c8a9f13f22ac63338a53906e294a54fce5708322a6641b935293df12044f74a8f953e2a0633f8e5c94a711f436049ab890625621acd0fd22ae0d6481747e9836a11da25dd5db02af395c20c88371cae106425d8a270976395c20c815708ca1fa449a893712f2222c33f8e5d2c3e26aa526c17b04891fa672b84190d3e18f43088b2082af055c2d687e8941b1174a3247e994de395c20c88371cae106425d8a270fd2279644589372e511fa636f86d10efe395c20c84bb144e580c529867f08fe1a7c49a928512f229d412e811f0fd227945068a35907625aa3f4ce0f0f9e06bc03384a72ce21fa24f7c41129fd2796a8395eb13dd12ee36f86d10cf2386425d89b30cf6395cb018419146a1a4c347863b1632001431e89e5149a2c6c49a847f036e516a51ac5a902ad12ee33c846302ae1b7c3688835104e12ec3bf4a1d88fe2aba500cf3913970b6417991d4938f007400a852b018526ae4cf8a812cde281a46bc47d11ad15f6232937c8a675b5497543e1907656220b2c6390a65055eb018ee702ae0ef41f041579cae10640ab8ee7259a280433389cb0afa019c25384a9106e4daca1e85a1153228d408f861b1d31055e1de8ee702ca15f41f080df00ce129c25289ab02ae14ca4d5ce570832019c2538611287a168408f89c713565d5c4fc88371d3126ae4458937106e347a1dec83b077915f677381650afa2a3c4d580df1cae106425484a5259a2874333845d048e222433a84650af24a14789876706f22ac400092a10cf63e04ab289e52b362b9a7c0ce57083204dc348936f02ce51e410b901293570e144d54f1381be395c20c92cd143a199c22e8247111624dc1bc8ab11cae106433f869d106a56922bec6d90da2001480a8751100e26120b2c4a9094a15ec0b2857c82af055c2d04ee79dce44dc36f92e49dcf1d9c03384a72706591275dc67f2d0d3a6623f8f1c94a7294c4fc8e471469395e03384a7095209cc72b86a70d62167272bc06704e6129c2548e570d5652c272bc0671d3e3e2423282730d4a4a842278fdc9c5b5ccc86f4b25891209aa57dd16105be3e0252ec4190c6e09ca521c67f26421a7c21d8a5c946304dc5b548a5914a2bd24e2c1a904ad1e867e989d08f3b11e499046b59f7e285c57d8b0313be167e07186210d69166e50b8fd11591) (ReplayFast.packedGroup 6 0x1e8456c8a2d2bd62cc23d0c88b046a2b2c23989ff0f425bb456a47a18cc626f44e987a1141527ae0128ac31076574c57595eb2506283a4e4c68715961204239827b12fa225c12f8a3b0226272441b8aee939309ec565868712fa11cc44b825f147620d4ae980252412274c4e489eb250626f251dc47310621e041ab4a238d023bba1cfc1b5212d0cce448958c82371ecc41d8e2f002600845658443104a19d408d866109061204242847313fe009400981ab066628ec5618acf141603b4bab8889250a574c90489d2866711641998a4f14aa28fc51b89f52b1a0e3418f8ee28667116411a833314462adc5758b1d063e386a199c23508b209e41998aa115d2283c18f958d01da063c444839f1fc90cce11a845904f20e344de8a03156657ac0c780ed11120ccc7f249bd871a08d422c831f2666234444b88892bd6574c90489bc93ff2b2c2408485150628cc5438a9513fe57ac44492852412574c4e44aff8d0e235a565c27d04fe119422b865100021d9cb224a19826e0da24f0c27d04fe1184910971d08ad26c63be846f2441224e2de8892935f08e42429012915f19bc76c42db935e437216cc8af05b643e416c90e293534c04a0349a1886e02e4b7f48c78faa231a369c27b0026006c13c93dd2d790f763ea83dc862b030c18a43bb88421d3c40a41138226079e41c95be822757bc36980130c66131c0128637035220e400d827901864a0c08981e713c22b2c4d48a1920a23f8c7a6904b01c6038404683ba83cf57bc31b8025250618cc009801b0186079c36d862909d61b4c26381a904f226844e989bd031e26c24d0c279134206244d8c9b120a613cc82849b19eae3d547a784f11eb220344008f53074a3d724d0c9a11416023cab441e7abde18a431b86331072079c52a8fbf15fd079e59589eb003600943388259036e079cae88b1513d6004c00d80c31362023c7af48838c46220a089c0130042044c306957ea03720e4ae545af8d1616bc359501584fe09f411b847108ad404e23292aaa01709ec13c90db05aa43ba1eec38d07b902ce059829106213f7615c930c9fa7005c00681149fa31a3c26d80809f7f1214ad94e918efa3a427dcc5591f03191c2ea4f4189164f1a2a3c32d0a8d3cfe2d6944a9e671d2418b4f13836e186cb3a4f078272518277bc48b026e099a779cf3f0b4206bc3c08f009ddb12bc8904ee7907258b2344c6892c353b7e30d869c9db31a2c2d586b89a53118c33995751a52094a76bc67d17fd3b262e081d90c113a8e30d8b749d3f4c9400893369a5315a40248d289d3312144974341acd60d045574e8b89b63bf2742c6130b7a1a6ca1b85d6894b0c942524e61864a4b7c252c369255212941a24141864a03e40a096389cb712bc2ab40058d1a4f1c002826a917b19e4b0e8e2f0e6622f272bd4d704b9224e335818f11252cee0db8b3a8683243444c433d867a0d0422b48a5816226da1d1c3a3114902a605a80a90051388e9fd93b49c331f840ea93d89b7b0b7c9e744b9807212e2078c33901e101260698049000934ce9438d1f88864dfa565cacb030a286268bc46b0f92552250bc6d5082e0e3c36b86cb142d1cce23789972d52209c3b986e6835b1ccc413875b035929c602c8a709a2b1d6c39a86e6984f016401690b497ff198c34e457b897a04342bd4b2188ca4c0a44ac681112a1a6a4a9c09b12a6396a58dc15927112c66026857709921c344144005800a4a22583c0052e551f1600287c496070014ad54af5800a3b5a573c0051dbd2b8e00294f6959300149bd4abd800a3bda55cc00527e12ad6002949a95530014a104a9f800a53b23e1c0050f852a3600294f894db0014a674a5d800a4e62524c0051e65290e0028eec828b00140a24a39800a3b62513c0051d9128860028d14942f001474549f9800a388a4f4c0051d09277e002969a93a30014aa649c7800a57fa4e0c00526e906b600281ac8dcf00143734029800a00a24dac15b1de526ce0278596854f011415349af935e3db42778f6a935f13f427b9112934f0854a4f499f808e130a1e0c16d0422010c1e0498f8676345a465c071060e087a452c1f5184e2fbc0e08c2e90e30174438475982e24a8c22182528db3061c12146c58afe1b1499846d1800a121c192838f11aa3bac11e97652ae200a46de964c8d6b1394b3846a9819e398232bc00501ee5c1a31ac00501fe4f822cdd0831ed207cc82744a79a662ffa1fbd71107ed1296002870b2d8902ae00280ab015d000e7a08003269d106600893b687ef37cc6fa8617188109ce17c82e11ecd0986b39893482cb1054a72402784e21bf401f960c80471e5c28140158c1a1ff49534005802a009c00280bb094e12942d88164800b008c57a80050c22098400a80270c6e18c420c8b07160619fc2de866304e60fdc4529327126e242c2c8d6152ca509ce011802715ea00143188637083219fc5818b0704c24c9c49a893712f2222c72e8e0b155209cc57144a9826e5a42139c0270846008c50b80051606098446595eb0fe22b24a72838f042a2a5a033c38f1dfd00764868902802b008c00a801d15ea001432b8590803b009c41b84190c6a09ca00ac6b50832008c5818663004e005458386310d51005601189a709522c0c2cd8a4908fe1ad420c8663046e009c03386d90da2129c00e801526aa184c5718f1d2cea))) (q (ReplayFast.packedGroup 6 0xdc89782d50d8655ca0adc037225e00c40ad911f152a453c3978aa509fa451c89d92f50b1a4254817835302a60c3c7fd4aa582b6447c37e803100ba00dc89786e11ff62a7c1a9c15306a52a5601b912f079b1e5c1e6415b80ba00dc89782d502b6453c54a93cf1c66455c2cc902e952b00c4456928b25ee2a54714849b09da3fec94d915295132a248974a9fa05e2a262c6913a82b7056c89d4871901a443a1a9c353006e44bc16a8a890936049c8a98331153e2a948a7887122752a9602e82d509fe14949458a9490e3020c01b912f05020aac39794190a26455ca2e8871062213f4550c80d228d2a7e2b8913a95130174361c89f25164f3c1e6d157066f162c89d430f807e0d4c16a9573019e1b0c44f415b806e44bc2c6902f05aa544c7fd815b0567162c8ab415b8e4653c201bc28102b60acc27680371ef600c427984f72276447c8a395130e064f8c7fd906102aa20347bd82ab221e0c440ff891f1c06455a01bc2b302b61ca403582d5061e447c01f84ef2276451c01b83cd221e0cdc4568925a5ee540446ec80122b50cde9e78e4922ae164c817430f856613b40ad804728d10c2e2c991568567056c394806b05aa0a041858f7b227600dc296830f223e210ca89915306923fec19b8289170e227c945837f05650c3e0ad830b1ef644ec296803709960b544928a89221e0c3c10b80c8861700c489d830b1ff60554733430b8062056c16a9513223e1bf4a44885f113e237453893391c8a40bc198854f02b1056e8a7815b229e1ca416a8281055613b427c84f109ea3dec89d911f228e00dc54f8047061638a4036889f205e4a2c7244a9fa29e3fec0ad84ed09e2447c54ec56d2a592a5601886f110be227c04c83852671056e37882d5271d00de39482d502ba056c7fd902f066a00dc724886d1f1622b42a7911f25ee389c498914e95132a2483082c329aa456c400914695131ca403583c1115a23aca19900d0b6d249689782d5124a0c3c1e691471507182c8538d4a924b425416a8924950316341b6487190e24d644de415996360564b4e811894ef50ac84a4a6da0c20f044a74a6b8fb60e5c1fc4a6788e25cc252fc26904ce192c68f4a49806613f4a124a45802200340f54a03890e5a845014a37aa0e4adc7514a3395c6160a501c487064a0da4162846f1406271c11d9648940711bc24383252eca27d69888e6093d7136ca0749e1885e2a5a4bac7810da50bee17d8974932b121c4ca47c3882e1f0a2bdc6770af51b6633586d887c700f41f149db880a5aba4e7c837150126f602e8dbc90ff010c43f49b78d223b22465c52f119526be18190b6851b0eac14642a78e0a0a9a4d6c7751d55268e9e18ed4934308e4798499d88da56024cad505153d1f0e24387c2931b1a3c5364973855634ea1e5d6f90795252e2348b06875b10141d648a5891653d2370c0371ce51b6e177894a84ff09fc52446d38a8a16b473b439f906e353c333866318de11c41cf883b1a850ebe238839f9d6e58721abc46f0efa56f213ec46f146609f413f80131cf90d560d7838d2cbd044e01b89732671009627585a08027009437086db002627ac3c6801b04f62a945418357027240b2012c4730036044c37086db04f600941a8878d06ae2914343811bab4258f2012c0250036044c009827b148a2a94535848702762b7c1b687811e0206d44d089da804b044c13d8279004a09e413d811b10124cf208dc27b04f2402c17482dd21b1006e41d8465022609f413f801b1d6a115a00dc11304f609e400d8025a1fe0b54876401bab4a1b8436d878d090226bc08991590f0e006c0128a371542299cac481e5073e273a089c837106a044c58595a5130a2afc1be8a7680270d54009883b0236044c4db883708ca1b8436d827d04fe3ad422b8483133a1e343c3915886ab046c1aa83af022626da1d7c11b202a120c4ce88371502260c48389af131a1a1c369927d1c3a26b21aac9a30237044c54483550226046c5859015029a0ebc5228681137a49f457b8e1d126a046c54a8a4504f628621d7c48b15290d560a680130237053408d901509060dfc1c38a672c060eba08dc3550236120c4f04355935e044c0a68355157e297c45286c188f64b6a1aac9af164211cc2408a0306aa1b044fa4355935e2c842408a030dc21b6c3c6814d132a09ec092902306aa40b2501c27b146e280c5508667106e11dcbc581b507b20f544e7843521dd2a561bf8aa4951320d441b80b0950f5ae424c4a7f88b6171a4d8c8031c5d008626d8e228027004c0108a7f137a26c408a4a838f0e2a92089c5fd022529fe13e827914fe26f4237834494ff09f413c8465068a046a360c6670d8129563f392a6949f108cb004a3f8be6171251dc0df2b1528ceb8e9220945b104c7ee47a184f609f43d0960913792866942897913fd283e4459506866f0ce419b8fea94171a042b049ff94ea5494b1d49eb84f609f42458a1893a719fc41849c98c422ffa128c67904a126f64d1838515111e8655283791511046e565811b088609fc13c84292c5d1b4e1bc96c282372b2c242811b090628dc1bc8a32875f10cc369411b82362b2c24187a114fe580c240848315422a744e781b5075e225caa143af8902120c5508405071a116445f83af02f60614b298a028f4327244458acb090227ac41d95d30226222c012883b2506) (q (ReplayFast.packedGroup 6 0x51744fd41a380e244ec089c52d1c0900b689d802d0e62000c88f82cb1ef600cc08984ed0a52144c8a3912f214e017c98b807b221e239417a8205079e026c35f886482270b2c7bd802d0bbe1cc4001911f1d6651746239153225e13cc0d191471002456c1859095055e43aca8489b3221e01dc17a8113205d0abe001911f006621c402d82ef055d0c2e39881a3228e20048ad82cb1ef6000c88f802d0bbe311c89784f328ba3acc98b807b100e443c4d982f521d60e944b58d3083470b2c7bd8003223e00b42ef8c47225e13cc398945d22a609ec75990a7262e01ec770910f1366068c17a820521d640bc63d830a859700b42ef88cb0a5a51ac8a3840b214d00b6016913b05963dec29689ae8597000c88f9317212a033447192ef101a200c8a3915b09fa07ec2e58626819b000c88f880d1006451c71e915a80cb200c8ad402da27603348178065005a3dec8878731034627f477082cb225e42540fc82f50006447c2798d4b149e300a0d1c73128ba454c8878003223e3acc17a81a3225e01fc7948c4712de162c4d98585090e455c875830f09fa451c9dd85f9100217cca72844508a20e548ad824d074a3fec1a6898e861f51748a98003223e1d44380879122b6457cab38807228d068e398945d22a6044e001911f09e600cc538886110be4bdc99f8f8327ca43acaa99156819b01940168f7b221e1cc4001911f1d6601dc98a89b322ae0bd4875913b0b1a5174897915309e6017c3908f832682135a032c065225e144c89d4065a27600b47bd805f09da443c001911f0a52451c26988eb11e64b4c4348e3d1cca456ca9890ea805b09ec038804315220d44016840b02da21fc276851b00520534096912f019a40bc032940b09a500b60388a910e624bb424394e507f200b4018c52d227500b6021827b00e21cc497683950052114454884871d6651cc4e895fc800700b47bd8113229e1c0c00190fd034644ea001c0310006044c8a793e3228e00b47bd8527061e102c853860b212a00dc8759509221e0b744b9430f8226453c0168f7b05e30c3417e421ba74644ba089c2f1005a044a018c02d1ef60e2428782f1229d00b6016914f006243ac19c951a8063000c028802d229e00c410d912e80630bac001802d229e4f8c8a384f700be132c018830f212a429c0fd8fa0861f00dc87e8003005a453c9f19147262e443c187915b2a1e0ce628f913a861f1bec0188e65074a0bbca9f402f8e4e00ba077d095009240ba016c2f901de44bc38d82f109da0c3c7fd802d02aa4d3a187c577005d0c2e0248ffa81df03bc17842fd806e43aa178c00300a257e401742a3806e43f2144c2f110ed0a1624b910e82a30b4c17b872280c74cbc87e4003800640bc0318095a29e44ec3cb830a8007025400181139ef6148489d4003812a13b400190eb00c6453c02c8e6302260c3c7fd411380c603c63cd914e812b000c8758063229e02547bd80590f36454c94d8ffb1cc61e5c27c913b22ae162c8974095808e03c404a8ffa81e30bb43788151019e0cd4089879b0a9e509c8a94095a53600be3cd9152800741843888003006a00bc7fd8f7b227614844ad40038e22014c08f8eb300063dec04a82ff00e240e4a64912f0e6e455c07884ed1e8a3fec39389fa81e30bfc97d8f431c62589a04ac0031ef61c44031914f21fa38cc456886b2276148442192fb12b6454c2a78ffb02a2033c07840038e22014c031914f20c2054c17c809503fe07cc8879095000643f471988b310ce1ee427684c680070f9417e951f00f60b24472912f06a21c5427c8002812b546c04a912f01df142489d4095aa3613b417c956b10be4cfc02c942e80c7418404a902f051244bc03190fd006e1434875406387123dec0a9802f00b2086c286804d21d63fec1758335019e03bc094835113fa0c1488780631c9a2284ab540ef819e00bc439887510d64bdc43180ef050a06146134289812a40bc38190612276544c28f8ffb006a0ce487e82891c4e131497d8f7b001a43ac1518353228d0a2619c90fd2a263fec06781510a3e1c0c2a7856b22a603c443788a70f26455c48f82d306020a248754339aa263fec28f87030e5200dc875887925f6454c2a7833910da0b4c48f82318f26455a04ad061081e01d4036807900ee42547bd912f21fa00bc02b82df0462451c291928f22b621c401782df074e025489d440f893643ac36191470a46546a04ac0632a263fec0aa809510ca233420749fb8f26454a391d033221d1b0e24d90eb0a1a1b0c897450d8a1a546a361c49b21d61b0c7bd8eb32a2243f416f9061040200bc02e84f727bd1b0e029830d0a4e26d489d449ba0c200dc87e913b2a26163428f8ffb225e0a8c8a383531ef60c1c02389b486a70cd401d82eb02aa080402f8e71012a456c43092f71c9a200c88742a3866a00ec9a38f7b05d6055402f8353060a443c03182a286a74d1c7bd873111ca200440683cf22b6443c0319308861f15dc8a9415b9542443a031c20503fe451c9f19060806f00dc897815b1ef6018c88f8389152a453a0aec58b022f1e5c8ab4063a276018c81780370b1a44ba031c037225e0b5403181172276162c8ab93cf115a4bdc1c28126822f00fc89d815b1ef60c3c7fd804100c600dc89782d50b1605748ab8723279e22b497b849b024e454c1988571022e03344fd430f80c6) (ReplayFast.packedGroup 6 0xfe0a1813d00522b8ca29403787de0fac22b402f84f200a419589c129c20b32016c061019e51ba001c02d229e000c88f802f227613c40ae912e80671aec135402f805a453c3cb91572276164c016914f006e451c032913b0a2244bc38d8003223e00bc7bd803300c654ac8174037805a453c3cb9157005a000c01780650c2214ec2c58536805f018c032802d229e000c88f802f21fa00dc875913b0a5614548a3912f007e255c728828522b500fe032913b0a2a44bc017948b21f900be032802d229e00bc38d912f0a2a44ea017c0630006447c016914f0dde00bc3cb91572276162c10d8003223e00b48a786ef129e4b4c4a6933f00c601942958515228e44bc8108e4b2856456c830909504220f040b688a921d500be001911f005a453c01c8ffb007e43ac17f802e80c700b48a7806322a6045c169802d229e3acc17c82e105da0bdc7bd90fd21d6443c02283e9059d01960328f7b00ee00b417c914e80ef01fc03b913a80ff44ec001911f00ca3dec019895110ce025403f912e812b000c88f80651ef600b4b90914e80ef000c88f802d229e1bbc9d1874500ee44ba03fc58d14e240ba03bc02d229e1c5c1594065812a01dc87e8071012e087c830807f00ca44bc016914f0006447c790894f25a638ec8ad88050ffa555204bc07f005a453c032912f0e3601dc87e8003223e0bfc18190eb221e025c790887714d9025e84a8069005a453c0018e5f223d025603f802d229e0194897871b00ee43f4001911f228e025417f830321d6443ca6a8f2120c2253c4a683c1267e29da04ad14700fe00b48a78065225e1c6c001911f1506102c1a7906080ff00b48a7807f05da43aa03fc2d300ca01dc87e8071005a453c001804505ee05448879147092e536c4d790a72136182c6fc4077805a453c1708065225e01dca14902e80ef00b404a4065805a0f348a74063805a03c202dc6dd0efd00c610c8e9e805b00b487e82fd0062451c40680631ef600c48a393c1212a0194830816b0006447c01e805b221e07d485988dc80cb018c7bd8031228e4f0484a852f00b601dc01690fd2a12443c1fd83d105ba34e2018c0631ef601dc032912f1c5609e402d802d21fa000c88f861100624184a849531012e456c2ef860b0df2172c2db806f02da21fc47589c725a60262018c003223e1734018872b22ae00b487e80631ef601dc032912f0e52011402d94c3212a01bc89d852d136a044c062902f06b23fec0a686a8806300c403f409989723fea018c06300623dea04bd10f005a43f40318f7b00ee019489787291c560a9c233805b0006447ca98915b0b9607f484a817d1c7251545e1407f80ee5542032c7050e5e3c1202dc0770006447c2768065228e13bc897872f00b65544875407780c63dec01682f121f9019601690fd101a443c02d90eb09da44ec16e802d00c63dec02289b50e0a247c1ac90fd221e4f0484a83d107f60db46914063805a43f416f8063221e000c88f802d21fa01dc03f906104020174524806480ff018c887802d21fa542417e407782b6018e01690fd00ba000c88f803305c601dc03188b310ce23c4736809b228e07e484a93bb012d01de001911f006600b487e84f309fa44bc8a3913b2776163484a8e6f205d018e01690fd00ba0b8c03b8063225e0cdc03f407780c644bc01690fd0b3226f48ab406380b643ac13c802d21fa0b8c02e8003223e00cc4998e43274242541a883cf00c623cc43480770136026483081f1029a013c0b680cd028a5212066c153205d018e0168062812f4cbc897407fa1fa455c1ac94fa80b70a8c016c003223e00b4169830706020c147bd90eb221e00cc02d84f309fa44bc8a3913b2776163484a902f03f255ac492886080b701fc8308003223e00b418090eb0dfa0c1c7bd8305221e0b4c13d8097225e017c3708ffb00b6218497b80cd2275016e001911f006629c402d80ee819b000c88f802d060243ac37e83071ef6025c897805f0dc23fec0198305221e0b4c84c812722a60cc42b8941902b2455c4a4902e812f000c88f802d060e3dec0198305221e0c0487582d3012e218496992f71c8a426409395010a9e454c198915b0ff650648af879922ad025e001911f005a0c1c7bd803305a629c454f407f8006447c01683071ef600cc182910f060243ac16981ff012e229c433956b205e2a2403bc4f3200100b603b90eb00fe44ec0d18f7b0006447c016906102a60bac817858d225e13cc02f815705860194887407780fe068c7bd8eb302aa054c7fd902f009601dc2cb409785de251a03fc23103463dec001911f005a418401e82af205e016403f88e710d255ac04b82f509fa056a03fc2af227608c40d18f7b005a41843988003223e01fc8a9945d019a13b4294910f045e1b6c17a8b3f21d6298c0af407f83463dec157902f00b208c401690610006447c75986f52a8a451c400915b07c638ec738855509e643ac7fd912f009601fc2cb42afa27608c40d18f7b0006447c0169061007a1cc4763858d079e44bc279805f012e218443292d3119a08c40d18f7b019a2554887423183463dec016906103fe07cc88793172129068e01690610e623acca6c90eb03463fec157902f227614b4a2e9153059644bc2c5823085970cec001911f0aaa00f447096b109de21bc8a388a710020a348ad42af8e624c548ab913b0a5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb3228fc38f2501146e17a89150bd9145641c86b88a27037c965450d8ece299a284c68708fe2abc30b84b889ef19c408b44ef8946127c3ea85f0898b08d425184a10c92227412e44b99132215c205449b8176058224bc4db1de5103e57c89a52caa2852205c4a3093e06dc2f643f18f663e221f7c08d0812083a1f5c45f26c10fa62ec863f0bb90f361c784170e1e07f4a7f4359843609ba186c38f14d10bee10292b714fd0bd625084a3116d0bbe2d592e685d70a1404b42e9a20e0f5484542e38602523406e42df832a0c0216ec6ed05f50b5e34682cf04d50b562b596f8855b08dc3ac865e854f118c74c42058cca5ca2063c405071a5792035c4712e2d017e3b388352c39002621481a6800f002417187fb1012201c16b87470e921cb4398872b0e5e017c1c1837d000e468c8d490690b9e37946d789ab1b01001e1be806b05d20bd410280c71f32001c7a84205a39a473c83591650f2623248e291cb10f246c2063c5e1055a031c832800722d5031e1538e2b008a119c06383c7089625649588da280d747448d5906d23c60df417a82e90b9e471c7cd806b22d9017e00487fb1012201c16b87470e5a1cc4395805f06fa0b7c16e82d51f5a41cc908921d22f2173c903806b861a0db46d7405f85c601ac00487fb1012201c16b87470e921cb4398872b0e5e1b2c02f82df05aa08148388fa5241a45d49078793054e1e8c8ff920b073a39ec43c91e8840b0df49ed88eb25a6081457d8fa91f563d4c3c98e3b1f463e9c43c919c840b17841568205243245dc902830d1c0a40dc7a29006840b4f6c47592d3040a031c0f8884d0b9e172c263906e840b00ac9a28204855b01b4037836d0c1636c2102c045008e45c202fc2dd05ad001e2e783a7000d002616b800905ba017c17180090ff6202440382d70e8e1d24398872b040a01ac16f82d51f4a3ea47d58afb27b61e4c3d183e911d63e8c7d3839d12be21e473f919c840b017c00482e31012201c16b87470e921cb4398872b0e5e102c1fd860b079a0d6415690a50bc20814851405f80120b8c404880705ae1d1c3a4872d0e621cac39782dd24220df416f8fad240e102c10285e3215100261718809100e0b5c3a387490e5a1cc4395872f001247448d5837d05ea471c7cd82050816178c850400985c61fec404880705ae1d1c3a4872d0e621cac39786cb0e2a0bac004840b07f60f341ea837d213e1784102909c8013017c17a8f931f32178417487931efe3e447ca804f10f21c9c1f5919d1e921be401c94a9080e0022175d1a32352469c1be85e10f2646848d282051f1a0bac1f8916111d621e49698e3d2339081620580430c1626d41b68db080bf469c8ef91cd23ba0bbc7cb805f040a21342e5951b23690fae2e584c71f1d0bbe8d38f9705de45a21f4c04f2c810f06236937e85c71cc439790f30782202416b872f22060b8c7b643d988964aba1e0c7fb1012201c16b87490e5a1cc4395872f07b2467c8e091bb237e470c17487a30f26458c8dc91bd054e210c393839d235a0f0480143d985ba0b548fb91f323f247ec8b987930f460a9c8f891f5073a210c39391e5200a0f0637c85cb1cfe214425c42d78e921d1c69f83e90e921d1c1e08d4d0e5a1cc4395867f106e20ec6a486630d3e24d449b928512f2222c4e78d271356346c1f58cc52f16550c53a81af07b2047c1ff82d687d71d1c3a48d49127e300c5068c6d13624ffa1f4c7490e8e34fc41d87490e8e0f046a688370cfe34fc398872b0daa1b2c8f08fb71356120c8e48d490cc61a7c49b888b07d220043e491d31a623014af5962518d90fa6232977b104a15bc3bf43c18e921d1c41c86711a7e0f047c443d18c6e42aa1e6c74705ae373a1c4c68b0b5650ea16bc7470e621cac16b89ab0712366215bc06b056e4cba16bc7471ada1d2469c87310daa1b2c41d83cd0cea19c43bf8dd91bba25acbbd876d106e55e440182d6879b1d1c395872d107635b43a48d392af636ecabc82830006439c41590ec87832004ae143898e8e1d241be8d3886b30f646ed85e50bd247ca1a9c35306b22f840c78c4486b306140c48cb286a7325c61581871b910d3e3ad955c85170eac3de828a861b0c347ea40778e0e1d740514013802601da01fc013007d0cee0098a328093004c02440a9802602a219cc0131a2906b600981ac866f004c399430f802622f2002c01300090c2e0098a16860b004c694430380261b42180c0130c690bfe009865685fb004c4a542f980261f1217bc01316050bc60098af485cf004c57342cf80262b8a166c01315910b2e0098abc8587004c55c42b380262ad2157c01315510a8e00987c2850b004c546427d8026263213dc01314b909e600989a08463004c52141458026051210dc0131471084600989f883fb004c4f441a38026277a0bec013138d05760098a208147004c3734029802600a200dc8a10145004e00d827d00261e820adc4690cb905662178d1682af48c492c84ff1f95054e08386770d2604e469941518b5a041c7ec414392f258f209eca011e7245bc1739194824f25e44e740cf92f24a1434380cf04b9045e319976e822706bca6640f18bea197a077d28512f2550c067d5f71c1d03362458e7c81370a4ca3b409989ca1d5204bc2bb2d4d02564b7974080ff0c9445240779076119455a40658cea20a2031c839291d) (ReplayFast.packedGroup 6 0x12149679653009209aa2c8c679027209a4699969d01e6068a2aac4a3094208d434094a489df17040ec819928e91366332849d094213bc24e84a3120624342c8449989320c1441b8a2e89330c1451784b9142a0c14517867f0946128424c848509b227da24cc83b00be28a424f8499046a3c5479689f70bee17ec1354499860a28bc33f84a30942529202fc05f093228542aa893f13ed155602f8a150aaa126411a85e303825bbc508455580be0c1451784b98cc6289202fc499060a12e402f8555137218ec1828b27093a1aa4b29819b032a146429d82351dea298410a82c28d5319e424e84a111fe242435d86a90ab11aee182849d094605ec2ea8b328aab126425c85552ca619f424e84a3093e05ec0cd81950c762c7c2ea8909122617b40d784a309420b0c528823511f5155633e849d094219942aa92ce8d530c1406f80e504ae11b454d467b838e0744180405f893212e402f92cf2ca65a7407981950cf6295c2f882cb28f22c0233dd653259e05ec06f86570836294232bd653259e03cc324d69d0a4518ee1828635166619a459345278be2297a02fc4b90a4e017c31ac6630cca2c7a02fc4b90a4e1a1431a88ff121224d424e84a309424b3cb2980df02f6175458f855f00be1a7231ac685046a128c25088fa8a4f1a1411a8305093a128c2508b33164e594c334817b0a4d12e6b2a84b88be304c409580288b9b122c10d826689730c142e68835106e12e22e6c5f10b9917e649f8a568be311c433b883b1d6e59122f5c49d0946128433185268bc3198c2ea890b126e1a722e9ca2b1371173618285cd161915a6b2992cf2d3a15a22e6cb010cc619f434c893512f214ec7958235154e09b4523456981f6148a24cc305093227cc4df85690cc627b22b4c569060a27cc33e85cd107627722e6c4710cf2127425184a12c3a38bc3d989ed0ba624249bf88fb0aee3c0a2b4c305106e27ca284c1312d15136611a94a48933136424c81b7037206bc52b8aed091252ea26cc4d90cfa1264251849f0bda24744438509144a15a441a85cd14ae4ffc20094b48b9b1264580456989b219f424f84a30bda215c49c863c8a13127c251867d0bda247444e954289b312641828b3289330c142848569145e298424c84d8803b00742af4499860a127433c84710a32094c967817b0aee126403288350f660fa448489791c162bc4244892e8a3311c433c8b1904a201441dc84c90e12299a26cc4d90bbe14622b5c8051016209228cc305093a127c88b91131ed6146431d44d9860a15a451784d90cd22c9c182851bacaa26e4058830510762c3226cc5df09b21a0c24e84a30a76146c48485cc8ad315a42b545cd83e617522b5c6630d06128c250883729490c3620b830c8ad3177c26cc305093a127c7538ea109b23a722aac0df0ab2240445a450b8baa13de0bd825089df585c2ac44d98a1618ea25cc0b11371106e24e84a309421782205c18f0ba90c1620584b9093a128c2b58683060a08cc335853b1212106c26c86150bc615542ea85d3035e1f540bd818f0f6615a452089891479136634182f5122a102c25c84f7149615a40d785e309de185c57295af13c5106e2b5868309720c14335823305ea225c29d88890bd6102c27b847f155e13644f18e8d2bd62b9420d8acc89b30c1423f856b0d0612e4335823305ea225c557853b121223d411f840b093a128c24f86150a0a178c2aa85d5010606bc0e087cf02f6173421a8224860b17ac45783050ad61a0c20584b909ee127425184a12b6a1d9cb7c84d90c2a2c4474e94ca89b3102c7c487b32b6a1d9c34184b9093a128c24f84a10ba6242448789130a7624142f682350aae06bc2b48a50860b15ac34185eb081612e433086690d1622bc35b8a1f060a294423f84d90c6e279a2b5c5eb081612e480d85f1145215ac31a86690bf118d680d840b060a296c11a957701be17ac24e84a3094223f448285590bf322bc59145f1a03612e433582330bd6102c24e84a3094219c4ada8f890bfa1d9c3d98ad7031e176c484890f11f6241433d85570d7216ac59145eb907e102a2e6c40b097226fc4eb818f13de2752205d01b160a1a0c20589dd0b9a291cad78ae108f21f5425c84f715e61854251849f0bd6215c4bf882f0f96246447c849d0f2a140a2e6c839046a406c58286830816277425c84f715e6185424e84a3093e12844578af90cd222dc2f1853b11ee06bc0e089090a0a2b842ea808308465d1a205d01b160a102c50a8233097219ac0c3849d09ee2bcc30a84a30baa242429dc4a309421a0c47d440b8972406c58284f715e6185424e84a3047e173420589151232242c47c85d50cd214ec207440ba0362c1434184b909ee2bcc30a84a3093e102c2f68a47035e06e434685f08b9b19cc25c817b031239e456345558946127c2aa44d9a03613dc0db825d1132215c205861109b217322b5d01b0d061a1c514830514b512e625c95cf160112e6580901b09ee2cb458b89ed0ad612e47df8a5689731a0c23f84b9155d17c65928ae08bc71a0c28d45e18cd217762ac801d0ba9146e251849f0a35176641c86b28b9b28a430e8a1a8b6f13142cbc5e51c1d15be41c860c8ad715ac311861d165915ae4f6861513e1155617a952e8a77127424f808f0a0914be0d78f068a5b1a1c47d452989861304006973e8a4f249c2ea4523832a)) (q (ReplayFast.packedGroup 6 0x563c8468b7d059209ca27bc52d0bfa2ea45e795eb11124a142968bbf1f7e2dc4343959b2b9e13da29dcb8d177e119424f883506f2564c5cd452d97a620dc24f45138022171224fcbbf0a26127c5b88fbf0cfe2f4a28dc83f115d144e24f8b710a262f4c7df8bbe81f7594c0ca92cf2d3a173407d82ca8a272efc41d85130c1a2f2c24f8b711c3a146c49a4513971a127c5b883790a25146e4bc8e5d0a2709b45cd44f7976a15845a5449f977e127c5cd87871e02131641d959b2ba62ed40da8b4a89471f2441d9788893f127c5c68383177e13145be449f893e2efc24184a32b662f4a26fc38f08263a1a24fcbbf16b655bc5d484c516fa127c1c18b8c898b120c2be44b9864a3a42251c4830d0e0c9474896d5179624d470e44a1907a576a24fc483064a5b5444495eb179d12765428e1c8863113477f440f88de183426096f90e1a208a1f4c70d098108863088554803b088433f83e9003a199c25184a12d323d2a1f4c83704410e5e1cb8c78874b1f7440943058fba1f640514221860a088458642f58d2604e42d6940484430c1459983050ba6007418282f513e619ac5378a610d0e11fc26281b504410bd600e866b060a0bd444495eb15b6237c4dc83052c6a2b0400e82330946128421a878714de298434388d3130658ec41a80ca85eb0c1400e8233074a0bd2180c83b07b50bd6530853b1c422cda150c779105109be2a5877324f506b626d85450b524da2086c6770b6a08dc2a2868f1fa215ec32f812f026a1704014401d821a0c14517851b060a0434599801d035a2cdc1378a610d0a18ec5938a2f074a0a8441a83e8835b18ec086830504de298411a84a30942103c41a868708fe234c17a8983112e58ec70787810f9e29d408f81ad0d1e0c140868a2f003a1844304860b2cf2170427383012651106e34784e50eaa182cb2d8652881f18ec0868305164e09bc5308b33145e0a841d2c2350946128429642a1ac3a1d9c71787b3093a128c25088ff1212157c2ed80df09ed09be182810d161a0c140868b33145e0074143893f166e185c4f942618d22068c137410d84c2043425c4261906e04341d28a290cfa0a844fb82610d3e24d44bc89cf1c16281476e8a10874b043415089f704c2388450a42a18946128411a868129461a7a130c10d137e00743108a24835b06bc262410d803a127c0868261035a18943108b170542103c31d42a1835a18943108b1704c219fc30885b7050e295c23f84c5035e06d44f58aec835b09842388679035a270c14385b6835b27b430f89e30cc6098433f8611046a11fc26282f5035e225c2db8a7510761a3c26d811f0c0e194c0d6860a84c30984310841a84c327b430d8b2c821b007433f82a1021a198c13083a5046a15da130c93f04c1043633f810d106a09842fc82350ab10436596867f021a18d458f83e908620e9406f8916821b2cb430c8b17093e594c9678195021a16a426f91228543144c31d82a1093a127cb2992cf032a043427191130ada448a150c49d093e0a84b2992cf22260654273810c8a27007433f85130542127474e857785ea156449b88350d3d1556b3c8e768a27136cb298195093a127c2aa851327b213642bb4513a59e127424f87e70a26299a2dbcb010c4227722bbc51922251566967961d0aee1d9c71787b301be594c0bd849d09461284890869711f6542c88a89092ca22c7c24e84a30cc6176a2aad61d093a127c96785138aee444a150c4710542360c2f1825089b3074c967810d81f60434014430186024b3a24cc7010dfe299a218c49d094219942ac8ad30d3d106e30989f0881f136c2d4912287d3128c25082352b2e11fc2db43a594b6184c52b4261960a184c58041118142089a02fc46d2ba9007600e805f0222098452d88370aaa198c596426180be044400e849904c22c8c1538b0484c31364596411184c2007424c8111050e0fa44e18a570cfe3ef451e8189106e0e921f4c3e9106e004c31e84e5126a1a3c2a2967287d30fa411a867f13ce3ef458f8ad1031217aa1f4c2350cf219fc24e84a3094219942aa88fb106a23fcb0e87670a26157a150c0512a1e57e45334111803a12640888af909b22c02088c499259e153c24c840f02220e14545426184c220dc00e42618932007433f826129660e92130c49900be007433f82a11602594c967969d04c20a1c52b42618932065400e85550c7603ec01485550c761a3c2a284e704c218f21d2c49d09461782150c49d0946594c0bd85e11659007624c805f003908763488590803b0c1459b821d003a27cc18282a115b63ef458642a1860a10145868221ab362bc200ec305003a26e40588835060a00744dc88df1666087424e9653259e5a740bd819501be106c59380fb005208841f489090d1e0b342a284e72ce62982110c30515b612743d983a514ce15cc2bb863122f900761828b330cf2127425184a11c6e2a6cb2992cf2caa05ec06f8b270c7617543b6801c843b0c145868305046e127423186a913e619e4b2992cf2cc6088488b9107163210c410e927d14f20a848574221893a127c1109103220217cc2fb857516311aa6b29830502f61aa45308b33093a1aec1f487b31f751aee3438235060a128c250890912224a1447d88870ac218ec1078af1259a26e475e808d15823c9c53c46a9860a0a1c58645e38aee299a143c691050e) (q (ReplayFast.packedGroup 6 0x19e4b9384e3126a4a144bc8a752a86383cb1d811f035e1f3c3c0884127d25db417e87790ee61ad445d4841a4fa5c9c2718935250a29d408f96530d2a4a0c39385c10f8a18b4a0985b92e051f16b9384e3290624d23e1c0732dd10bae2dc8b0e855b1afc069927d2e4e594c967819501f200a40e986810d3e24d44bc8e0f0f9e05be27393d881a7034c156927d1a0219945298cdf0cf2594c96780f90d1e05bc67693e92eda0b9c1c3877905d6330a0b7d2cf01be594c0bd867917e6340c310927d1a0219945298cdf2e5224e44428937120208dc1ce83ef2506330c2e0816d02de197c706853d19ee15743c9879c8f7b44f47919148855b1a4411b8679259e5a7407c81a304d205142e082ad0b2a161c303860f0fe244f23ddc0c3266e01b413444e38cfe081434e8deb0c4230ea069c0d309c51ee633186651a1d1eae3f68e2e8f4318bc7854795a81a14da27bc4e70c15138e68186bf24fa18c4b2992cf0a32065407c80290a463c2c2bd80a909c613da291cd010d2a33fc2dc85228e2700a43188f0b0fe615ea34bc1c9005115ee31780290152595a291c61f279513de3fb8536879b05140ef81a313821562069c6bf059901e631886bf2d1e073c9ec89b7276601e4326802901a60f02166d68d08965a3c0e7813f059a148cb25407f8d022174511400b876e0574aed827302ba086c1db860d0e2a01fc1e6867f0d2a13dc2bd81f1086a1a5c41b83cf09021a7c49a806700151a5e30686950e2a1e543d0837f106e367cbc5847705f60f543899009146a1f241a197888af70edc0ae846504e656b42bd43cd8d2a0f3434b407f82ba566c0ae84850afa24fc13983b70c1a086c3d5807f0d2a1c543d088372e52294c49b8c231b6e222c36c47ab8d2a0edc306821b0e2a01fc34b41c38f9e5acc1b6400b8cce24d449b9285111629d4511812302422aec6c995432ed205ac0e1818b00151e866ff87150d2e038c3caca531b691d6614792a50692206c76d421b8436580c0ae43b79076057202dc3b72abe299c367805a8af715ec058421b82ba3ef494186792c8a4b2c10d97370ae220ec13983af03da02c21d7c837075d086e0ae883b04e6576c065843304351c9e00c800d035115ee33f87590af64a1449a87270f2320dc34f457b944615ec611475da5820fba3accd110cca13da3a2c48528f65a7413c46d1acca15cc53342798d2653f413c46c9a7365862296c77103f905760ae852d0b9b20e445745af8eda156a0aec2730a5a1b243a28d0502ba1b4226ac01909d505766f685cd0d0e19c441c85fd066e37143c582bd1be25bac1b68dd5023e29d444b888b14fe32bc0ae8c3f0312135430886230b5e379a3a2c26d0d911cce332861f095e1a6c396cad30ab51c9e33186651bf51aa608c86a91ff914b62968df48b8f042c014455584da36a2296c8370e4e09cc657867f0cce5a0c34f8d7b126e222c2968ded254e1f246f895eb1b8914b633f88370e4e32bc333869f126e222c13996831af6155429682fb0b8e4fe46e2843b02f64c843c08729864a11bc3e4842f1dd20f1c225839104620dba393c2730da214b436480330cfe12e419282731a0a37b423f86651c3a4c8449a81410f024a144bc825d04be06bc08f85cd2daa27fc21b809708960af4967810b005206540bc86532e9a5aac623419d8cf206743e4842f2eda599c12846c98d9209ca24fd6530336127c967472387365cdc128400b90fa002a296c2730a5a1b421f6c487082e0e3c1fc83ed27291c86a9b82ce8e370624105470182ea531237ec7ab0a7705d42e2452d9bea09cc2e686c9187e19fc41b853b195e09b43338d050d3e14b449a453b906e09cc61f86c9064a12e46f68205126a230c29d8d05046e0c942458e7d071637b43328c3f0dfa371438084991ba91c5e20b94e48e2b199c3328cb88e27364c5588c9c893311bc2458237064a4c440a081490b060cec01b810b06e614641288285009e12643e387790e251c46046840904191c0641b848b08f21e7420287810292160ca8a83728dfb20dc245832511aa37543ce87810292160c37ac37303d701ec0f546e78ef21dcc05146e188421f2474446db8cca294a368c3851af505762e684370c6e49f40ae82bb014e0c64116874f263201f416d8de68b9b0e1c6a2421b86fe0e1c695403389160c9423686bf0066173410d82cb27ee4a1a019c1c5032a00ca364c37f1b51091e22d82468d87118495946bf88da5b7a35dc435256917e62f085f8879b2a4c63042f788ce08e41c781cd09125a4477c82f70799015625e80548d531aa407280e318fd1aa66c280e119711a5e65f8a53191d178e3dd89610bc518d631a889e805b144c263401d803a00b2013c01d004d064e00e81928d0b0074424400b803a002a31dc01d10a518d600e88408bf3007449545f7803a25122f5c01d0d91178e00e89288bc3007442745d3803a21122dbc7a52bf24b822bdceef0ac2367a2bbd52d108e4f122afc6330b5d15662a693f483d73bac46a81ea8aab294c6d4453ba50a5b5490484871ba914b69428979241227fc15c8dd489ef294c67343d18ce220e41e844c592f23cd216bc48905ae034c9e34049aca60124967449f81f2148a139c52d093e20d4338853b08de20945df8fbf0bfa2dc427b8b5b2aee564408595db2b5a574c06581a9098a07a421988030032) (ReplayFast.packedGroup 6 0x43b202bc03709b61a3c069943509da069c2ef828900ae414c0ba93b900de079400f85c1022a1d5430286e70fce1fbc82d905f20b21bcc26882d3018222841a4406f9fa601d4037887082eb00dc26d80d3034e414c144868f286a13b413681d903be0e6c13287f30fce1fbc168904f20be41640ba904c84cb415426d90531cd60a24237868f286a13b42ef80030e4a4d0c47592f7114e09942c98ef91cfa417443b90590f1e416c19e833f209638a47f1428988de136c34794351d16182c32687e70fba02de373882880af00dc26d868f01a650d427685df00ae449405b82b503ca17043aa86050dce1fcc3f387ef2282441c8a2913f2df61bcc14482dd09a243847b882d32db90ad67e9807500de3fcc814814f1ee102de01b84db224a1a3ca1a84ed04da07640ef839b016e1fcc3f387ef05a2441c8a2913f21ee05d637682e5056902de0ec84db224a3aa4237868f286a13b419885df00061c949a188eb25ee02dc13281451df221dc89f81752d961e5c8a141758056549c02390e11ee21bc41799338816f136ca0480d32e1e1a3c34a9329250e1e04239931e80af11bc01b84db0d1e1a540699435016e4ee402b87cf0fe61f9c3f787dd0dce20a4327817503ca007c08a82d90b4e4aa4a4242d981a65c3c3c0867f0d3e24d44bc882c82eb3f4c03d806f10a614dca63834880af4ee426d868f286a13b400193b502ea079402b8fd300f601d403784bf27b623cc43482d90e8e1d3c373964106910b6634785df10ba549c26482d90dd2134445d44bf8af2409205bc0d32e1e09b405b813f8f9e19fc34f893512f2221c41740b7806e136c34780d3286a07641cd826d047211bc19888b5114e04fc13281451df221dc25f96cb0a6e5ad405b80451d5e0d2474786e6897f00ac2ef84ed00061c949a188f112a223cc43488eb25ee4ed432684db2a4e2c6425f8047014614e42c98e8f1e760b4c45d895712624f4c874881b21c922ee7b98ff50402555a453c4db2812034c45348b5806e136ca04868f01a650d40ec839b047211bc45392dd04ca3be443b84db224e1e5c89548a7ae1e1a3c34a9329250e217e3c086eb88e64c822bccfef029e3db201bc0d3114e034c45e80d3117622d433a92a70efa151434787e10f8e1f0401b86090c16170427284e7014626b42c585990af100de30692a70ffe1f84001846f0cea1df454385452d26069c34781e303b6217c1a98e6b20b64164827865f0dd617fc82988c312da4bcc01b904c90bf076c0f192a70f821f1c3f0846f0cea1df454385452d261a3c1378605208e196c461859325e626b401b885e918719d43be886b021e3a4c1a4426f8d1e17fc272865f01463a942c5826e9177034c45d88a7917a229a45dc0d3117622f600a8611034e1a542ef85b90f7a41543f888070ffa202c1a98003226a44e488287190dda1e8c1d387b712ba25944b388550fae4c6c1ea83d321be422487a92fb1e8617ec44e48bb81a61a3c45a860d08de1df495387c70fce22ec3e086090c16196c2e084e50f52028c3c489ad1df21664134848c9177183495387e7034e1a3c45d860502ea22f41a9976120ad22f623786750efa2a1c9538545117a01d40f28145021e4b1c0239761227e449427c8f70917b22f443593c900de0b6a45ec10f27723a4c78c92869177151434785ff00fa139495386750f8e1f0432f80a304724ee499d48b5834e1a542dc913320aa0d4c30f862517ca30b417d8c488af315e42bf804d10d5229e0d388a691674e2c6bf48a7968e21e482b486b90d603f40144879927a2d645a48185174d21c680f8f4d029e3f8a12bc46d0052171c0cd825690cb16e489945238b72495226bc681287d0f9e2918d02879b50d443c839b114d087e2788f211f3e135c1f382d320aa015c10f8f6e84f70f3413d4853862e549c29b48498cf21f7443883368a3f214ca5f42e787361b5c47240d381a649f45dd86650cfe1a545de851905ce2da423f8e1d2f1624d499087cf250a1e0453a9543023e06bcb38932909b616145878bb885cf034c1738ba1177a49f45dd86650cfe387449c8a53110a2e4c0198b452e3e062428f84991759147e20296d104150b9e069927d1776199433c846d05ce2da40ce8b452e3e163c3c39777277e094c3c08b93175a06644ca42e781a62ef493e8bbb0cca19fc33c86912cc62d144e4893512f25db49f4851f0dce2eb44e78479172621240a4814109ca077c17388648a3f105c28f48ad8c9a538a454c4c90a6d1deebb38b928eeb1dec3ba80a290d721ac01448a79df221da450d641298e14da44fc3250689227691590d11f62487a432c8650f024c82443c47d2ebd218e0ef81a31382037207cc0f910c521fe0a285c10b2a3bf243ec64d0b82271243cd30b008614da43bc7470e96028a43ac4e50fba182a438c7d90fce21321acc48b06b121be2df860890db1f64373486b9382519a433c77306092196348846d0b4e4dc42a6825710c7042c0d148618c9e037242fc73f01452176a0485372d9d21263ee84e528862122429c10b109f010c128484d8dce299a424c6950fba139430586110c5a4c7c2dc93968f6316fc3d848458ca63bf2420c1d502c9029e215828f014e59823bcc63109b6431234bc1d30d2d171e07c85c687830e5473e42ad88da19342e083c104a6042c0d440d3855a034c93e92cf01f2)))) (q (q (ReplayFast.packedGroup 6 0x1b84527425b8dce25aa10bc4c10e1a0f2a101ca5319c5079672e8c8c82eb19d417c41559a0633b4af58c5a8297199c3318cac824b379465495eb1b7d033619280cc821f069c43c906281fb1a54a3f40b78d2a148a034c69510c900f65ab95eb174100de01e80370c6201a407e8125016e21d40878e8a816f034c26d8e19016d049601b80fd09b618c403481cf137621d4087c64d066d03f603486950c1a51fa034c0370c62034c01e80fd00d2136c70c8289016f19fc0d7976b0d3e02dc49b8b4f16ca5b045b740b788ee2eb2034c0fd006e18c4087854514aa02dc72c81d503a64a9c33a87c10f8e1ea41378a550d1e1814461865b265601a473e82310919043e34a80370c6200f42dc91331772187c5de40fd806e18c40e78289006e034c77d803d2ed603f43e7810f023a187c3bd411d94a62e62087ca53172903f631881cf10ea034cbb5868f2cf2182c4568609027e16fc05186e706521d943c085990dd6047201ec0370c6200f202bc05701fa13c453240fda24e13fc7b64057a226446427c8f6a807b015c306803c80af00f401b8057016d030611d94dc816f295430588750d1e295430485bf0eea196c4568e590a8a139c05b886b0462163443f938b0afd02de52a88750d1e043c05b88ad0c1249142df8774816f011c028822680af00dc0e781d30392075401e868f00ae50d41cd88c325e601a41188697047a123473e4069821e01a202bc03703a6072401e85ff00ae02dc34b886b047a02fe33a8594816f1514087804725ad015e0e781d30392015c34b886b01fa1634ad34057821e015c192806988de1df433a96c680af043c0078eb8807b00dc01e84db2eaa02dc01e84db006e034c19885df017e3a2c73a85c109da07c48a49131212e01a426988eb11de4bbc313805722ba1fb41168229016a06aa02bc0570b96418c8908051035502fe01e84db0d1e50d405b80370392073c1cd8eb5017e1f7423796a90dce0c143c4848d1df102fe01b803d016e034c0e784db2262074c0e4868f286a13b4b8785df276a000c05f8725268623cc455913100061c943268eb5073606bc27680c1064a049432983371cfa1d1c1b08e8e824b0d44142878b0e96239440b915121fe085c2928f7c81830b2487f837b08ee096c09282b6816f00f426d80372eaa00f4144803d09b61a3ca1a80d32e1e00dc0e4839b016e0304192846f02961f9c3ee86e70f1220a4182864f0ca239f442f85a704620a741a3414b88de0c940e484db0d1e50d49da864d0cb601bc09f8285135208c405a8794827f11bc3e382a0818300dc0e7803d09b61a3ca1a81c90736074c246846f01821f9c3ee86e71052193c3288ef91cfa1e3499585a6818311bc26d868f286a4ed4326865b00de39f49958327015214dc58c8eb8817f02fc3bc874f086e08bc1dc8814816f136c27685df1d4a448c05b83251cfa03043f387ef22725cbc2989135017e549c37684d107e63b2a060c4db004250241b3936a816f3a940e781d309b61a3c06d848d272211bc73e8ef926560c14010403d8d2a16e489e86950b7200dc0698ea5226602dc43a803d0fc2108c72c822d1e7a08a201ec69501a600dc2dc8ea5226600f405b846f0d1e030409f88ad0c1216fc37388290f12045209fc46f0fe61f6411682290dce33243c4809b06090306237848d018219342df85c107361b9c77c8829022b1f1c05140b78d2a16e401b868f01a607540e481cf022a0c9405b86590b7e17fc9fd859d07360d9c73e40b7ae1e02dc30f867f0d3e24d470f8d02822b00dc0e781c903aa1a542dc868f01a6123406085bf0bfe4fec1cd92f31cf90306b8780b70c3e19fc34f89351c3e294c67240b78cfe1a7c49a8e1f18ba33bc17d8d08807b00dc77d80d32e1e04fc2378037039e034cb8796790c1622b49d98e5909ca16fc1cd86e710521f1c05183290eca217c77c4037807a034c43c81a7006e18b4b8f9056807b00dc316803c80af4b4c97b8e3b051a4484a9390ec807b00dc01e81ad1fa2015cb4984db0d1e1f84a1a940f276a078c326877d254e22cc3e38284807b034cb878057079e00dc26d84ed034e1a3c19885df0fc250d4a078003276a16ec326803d20ae39a483190530e4a4d0c47588ef0b4a24b453d86c70d7a1e8c33f905f0d3e206c49a80c120b623ec05b9050807b000c1e784ed007a45248988725227a4d0c47588ef25a624b453d86bd1c9611bc413833722421d1ca938843102e45448768f7d07ca272c268403d80060f3c276833100de00f475391252df64d0c47588ef0b4a24b43eb86c70d7a1e8c33f9145294a206c0609141222e02de2a8876e80df11bc3a387fb016d00f62378003079e13b401e8725268623ac47788f325a624b44348a7b0d7a1e8c725806f070e1342060c46f2a4e2c641a4406f89da44d488c914d2a4e2c6429087ff276222ea01ec4ed2246449c01e9113163214847f781551ed900f638c803d0dde4b0ca5491030ffe44b202bc03709b61a3ca1a8057035a3f442d485450c1a1df495386752c3215fc14487c7097a03f403a82850346052a02bc46f006e136c34780d3286a069cb8780572292418cb54806f0fba0c14373854b0652208c3b287ed0f024444101879d186501be26d9131229213b42ef8003276a1c943269343066e23ac3a392d3102e454421c88db05a6448426895270de2) (q (ReplayFast.packedGroup 6 0x24dc4858901035e11fc33289990f9e4c843c084d7023e59c426584db1b46189413e8d8b1b4e12bc0c485030baa1e3ca5044c9ae4e294a13ed6710d6a4fa423587c9082e0e3c49194ff2a9e0f144fe8d63089a216c14b8811102a028c13e93eb103e546225fc4af0a0a155c0f98f80892712cc25885f880d3136c2d8949700d1123e0b5801c891b30ec2b08dd088ef1a04332869f126e222c49a92850db25194074843b09ae09740d8801c887316c478743e598b6394c67643cb82020692199c6650cc6312210ec31f066500de41b84391b4a306c332867f0d3e24dc44580371aaa391c643821d07962e4a01bcda50cca19fc34f8939110a24dc445803707ca04e46438b6b1ca6365c6c587c91b4e18840c386d901be11dc297820a88ef100420382e51a4910e621c83cb0db62eea21cc6910b222ac436d8caa886b391c7298d5e87e7537c65043e79812391c5ec43e5abb200da1e6d4a10ba90c6634786792ca65a74b0e8e2f2af606a49c687070f821704060854b00ee0c14b78405d82fa4a92010c5b100ba1f7401041a38d2213bc18c80ff01e617c40d1826886331a4427783cd0a4e068c2f8831886671174119838d06650f3623481a1049d0f2e00483b986fe0e146aa439b870a35da19ece4717010c66943844d10c234ca189c2a9009e012c12840418082213a022c31306320114061426f8fe6202c3044009806e002419e95da821f0004137976481f31e047874009806e580c19e8037019620dc01b833d08c256b40048429021e49f407c42e78f0e207202ec4db292e136c3478f0f00ba4feca43421f8d2e087a164c12302421782085c2c702150ab6008829105cd09be3b38eb082af099c0ec82610a9a218a085c7e307f501a6347805d0b424fec30787e3290d017626d8920801300dc19e95db067a00dc06580690c6218b401b810b067a2614207860d08c21074214856b100a00241cd880d0c9a192c411805d13fa09bc164405d8d2a16e4064805d1c5a0d0c156808d0122310c1a98fe717c1017606488372dca49647e591c924c2497c1dc815706865d8c02e89528773069c7e59077011e0d4a034c037067a032c01b8461067a0e6c21a84332d521834ad6810b079601a426d93b51cea193471f83b887371f641cd43cb806e0cf4b4f43c7904621b440943b9a6be4ee4454439b8fba1fb41cd4069886a01a21cdc6e7104501a606486950c1a002420785b900d2445482a85171edd0dee0fc8f4c86cf1b3c36b8750818b0c94a2c80c5008a4c4a1b2c48f228a174488b434daa82441a19fc451064e5c1219ec83b006d0be611d92f085cb0a3c76d92a4821700dc41d860d1c5e19e428c961d10921f0419b8773021618b443b92bb09c2205c29b851f0c15042e01b883b1c5e042c40280ca821700dc41d84612b5a574c33c83371c5e1f04424961d0c1a3ef4143823705f2042c19284831cfa0b941cd868f02e61822085c0c90d2a16e479d810b2bc638b46028837016d0be621996da85d7308430f8c1c85c357e499842ad9f220b847e2427ba71601d427b413d8c9a22b4adb860481f300dcae980f901fa032c2198fff055a13b487f84db22624cbc47889510c5a45243478607276a4ee43f687f7297e22848ae9151027a255a07cc237006e118434884851c4209ac07e969301f207643168e9504f6136c1e641e3858a078c49142e586ca115a168c0290b8e037215bc3270ab10a2630787f10c0d042e085800f2de5087e3178e8a842f199c30f8fde81a70e340c292bc81330624310875d0d3500de41b803680df10bc3e4896b0f9a219c409403780de183401b93e900de1a54069957b04b61934325809881a718443de406f806e50b410f806f006e119c0698bbb042e18b433f87c91c3a0a8449a8bad12f211e441787cf0d1e09b426d8b69281259ca10bc21f17762ef401b86951772085c175421f81a600dc233806f0f920a84a16970f04da19fc34f8935126e4a14445821f0c5a0a240d7954304ca316c67b8d010f3a4fe43c0817b0e51087e0698695006e50b4b87867f0d3e24d4233806f0f920a8410f82170b7210bc3189115220a0f9caa0827f9ba637442578dce84cb340c62d8bf309263402037c037285a034c037976b14a62e4a037c03727d2034c3e4970f04fe10bc31882651dd20b4415b83270cfe221c990869f0f0224d44bc882f0f9e205403788770c9e207c3b242d18d2a16e410b8069227244542e58a531b4d09fe0698695006e5c3c3e4821f0c5a09fc2718935250a25e416887c52c7629d432c82dd8f0252aa168c67f2e1e080c6818c5b0b3e2fca13fc0370f92087c069862d0f924fa4233828905a20b743ee87f30dce0a34228827f053253a41a6428d8f920a3216ec62d0512136cb4986910f924fa423393b50c9a5db409f806f0dce20542168fff0e7e164c943844d281a14dca0194be85a318b414481df09b61a4427685df2272448c16e87ef0fe60b4489a910521ea1bb417284d085bb18b414481d909b64ed4010864d028a01bc16cc531008e14e210fc037073a177c34a85b9042e5d8489c911500d21be43f8880b100e000c88291350f461c6410f87b6856f4fcc217857a856b22b4373976c85430e3c3f08487082e2104a7f828d878e553c948426f80f6183a10fc95d12c6257c99f896725f2253c10f87d722460f542fd908884cb) (ReplayFast.packedGroup 6 0xab40ab402381b2008c24a8bf2813702940b34023906e1a0406c8665092a008c004869f086a002434a847f264211c433c92cf00d61e0425f8e14804703642ab893512f2383c3e7963b0f024a1453a811f2a8624ec47c814d092a1a04007835101361664011876d13b230cc0dd852f187a30e40758732804725e4b1d8781022614bc2658c11181e12bc30f80228b335b842c9cc0d0706300204dc557126a25e470787cf2c761e049428a75023e003c6b492df06da112c2218591064a25e470787cf2c761e049428a75023e550c0d781130d6a25bc37393eb0136028a2c8c5bf18f115fe06092828aaf1a0470e4435926e222c6068e4717bd036641b80d881fb430c3e387c1144e557c39140d981fa0364004800f086a155c2acc38519a1155e00780d9001210d41c2800f01b2002421a84830afa00241c38cc0886b199433f869f126e222c39d8b6908e2587a07ec6650d021a7c49a89792c761e049428a75023e0364004800f0d2a03f421a92cf2d3a552cb9b84bf005103f606c86650d021a7c49a883b01f914de15c831681fb0cf407e44bf81ae4ca21f3c979250a550c4ff81af1e190f962439360879b0f9c7fe8b4f01da2d8206cc837040a12fc24a80d919ee0f9449a893712f224044858665001e19fc23c88310f0214bc67f97611a0612bc1e692cf19a2037c2d743cd88e2041495482510ece05ec1e645178a2e556225fc0d907ca125400787e12bb233443ab836b8706330a196d4190efe0cb41b540d98d02387406c8681126a4a142b08979092a199400785371ad61db4b1d87810a5e5d8425f8dd28a6f57641f244bf926a4a1408995430996136c25f8dce88ef121c11b846d064a04144fa40d98d02387400783e52bb212543f087571272221449a92850fc21994aa18113035e132c26d87172ec203643b68531097e11da298c3831a7d12fe49d88f9126e242c48084be88ef0e0c6a140d99af2357c68c80d91ae902f621082b9017a59f2075c0eb003903660c480d887cb20dc24a800f07ca10d4b8492b7040910d63408e1d0d0224d449b9285111615841f984870fc210d453a811f2dc214c221ac935086a0e3c4a043e5840a24dc4858901111611dc00784950cca316c1f2830319ee1e743c0813b087233fc6819761095e061c2ea879329410c0e20b830288ef125400786811c3a1a0449a92850ac205341a8853715ba328423b8dd28a6f35a449a4435926e222c33284348a6331dc1c18c6a8a5f04ec21c42038d02080a24ad621001d103e33f84830cca20ecacd84951c3a24dc297888b081d14be33289371116394c675879d0f0256e2282c13b1405103e7298e4719990cbe332890711b258a2143c67f0dee20b212dd57b0c96193421493e90f92119412d84950fba112c408828d0e5e183a007c837001d080e3108fcc81f308cc448966e81b310247d9407788fa5bb201bc0d924f20cba007c40f2e4a003c07c840f172e00246ab80370d2a19fc34f9683126a322c143928512f208dc1018a752a86383cb1d811f035e1f3c3c093290ab259e42c2883b00ed0c664e492b7141903e62079725001e00dc537840f19c6307c23f80f91b5a18944cc863d112a5ddc3e78937035e366c44589ef1b1e541c18c8c8a81f311fc2d880f90c4236ca207ca530cc6199c0078037063232da1f3cffd06930394629433d89b6044a187c44b295d0bae2728112816f06bc08f87810d69003e0078665016e294c0d8c2eb0c4a18846d740b7806e20ec0078695036200242dc80b71e4a01dc3328a53067901de34786792c3a38bc86187c100ee0c3ca8b9446867b0464297900e836300dc007866514a606c418cc83b063106c641d863d126e222c0d88c1d18420d241f341b188ca20eca48814d067a18f449a928510761194ad6853703620d262078eec867b0cf467041b18c7a24dc4458935250a19942ab954314ea5ddc0d88c851c8e14c453e80e900390cf66d78c89155611da14ec17d0dce0d2c1a4832913820a74051400f8c5a136c3479435006e20ec232857f0b221414004833d046e003a282c037107614122c8c57f006e0a1c5378009067b19fc332869f126a24dc4bc888b14a60cf41f3852f0c4214c4b3781e48aff18b401b883b2291003e7de86792c3a38bc861830f00ee511c1a7865f001e2c6c43e4579926a044e4bc92850d1e59ccaa181131c1d156633f869f126a4a1434796732f16550c089c6590225155e332867f14a6332c24e8c548aa31a0424e453799ca48246ce453198e61b646ac433d867a2d42297c52f01c60394639452f97122d42282c5b122790b464e082d0855b003415643bf8cfa1412069c45b01a50ece1df83b28a4b012c3684523886e1a82251c429094514863098ed689b3072426c43eb89020faa1eec47907b9002e004800a8a1f143ca3143978fb60e5a28fc3251315145e2438a2c8617121c18543e38df20f8a282c6631d09140e30d977887bb06e41ee44a783e2129a181c467060513de3c386212eb913be95b89c884431a044be8897126e383cb1d954314ea1a743e78781035e047c11044e188fe136c347928512f2097c12e811f035e3c3c9fd878125fe183a07ccf1d263e047c07c44d3939237aa268c405253d00de41b803684fb199c3328c8a806f132460d803719be11fc33f8da50cca1a7c49a928504ba15846cb893b11f2))) (q (ReplayFast.packedGroup 6 0x244c33281db0c3635ac6688d5f14a635540a48583035e1c4468c96e10f9e4a646bc41e58cca076c0f1cb8516d20de41368b9282e7199400781c3010a05740ed820d046e11b4102893512f2382c0b981e503c6294c6cb8325091605242c18ebf05360a1433c813e85370c9437a41e588da08dc20b838f11aa4d3414d81e509123be40fe930d29fe01ec0eb829f93822f0a0f2ca5319bd05ce00781c3010a0574332820d040a24d44bc8e0b046e07940f18a531b2e0c9424581490b06050473e8a4502e653bc01441e583860214007815d0cfe186c33281db041a0a7c0f282a286934e34b5681a88547081449c888508da08dc332815d03b6186c6768a5319be0c9424386792ca64c4409f817b050a0fbcb758cc2853f19945b48699126a25e470589cf175a12645c941e589120792106c665001e070c042815d03b6186c33f869d126a24dc4bc888b1c160834132827927f205ec14f830d14a60a8a186c7c906190a7e13c82fb0cca294c1368d8a84f31994529829e84cb003c0e1808502ba199433f861b0d3a24dc44581db04c908363328b5716d22eb4729823914a62e8446a8b92805f122420b838f0536119c11c8ef903fa53fc0eb81dd035e4c34169808d041205ec1e18299005e2f0a0f2c6792d3a09e4b2940858386021433c87450cca003c10d81db08c620ec7de8e2f0f66294cac98cdb19ca07660c4850281331f54b03408583860834332867f0c361a7449a89791c160264042848503ca0764acd8c75070215f4634433f946a1f24a5741d98cca19fc30d869d126a25e470589372d060764acd8d6e83cb199433f861b0d3a24d44bc8e0b126e11940f28b55069220ec20e959c83cb222c7238b8b03b3242c445861b0cca16f40c386d92d3204762a985d4813302141368085041a047433f861b0cca1a6449a89791c1624dc4458099079a038c36c8a531b390266042820d023a1994230848503b2294c04c8c8308222f0c19f81e5070e31920f2c759165d0266529867f0c361a6449a89790afa079404c8c6483b319fc30d86650d3224dc44580e327f20bec36c817b03b2294c6c841d98822384208ec67f0c36199434c893512f2382c08e8325081e2d547e48b9f2e5a1094452411d8cfe186c34c893512f2382c49b888b08c20ecc1a48fc914a62e3c208838f023a10ec41787cf03b10476a32811c879b294c64243b394a62e421a4ca5316a1083600783b2810b19fc332800f0d2a0ecc30d81db0d3a24dc445820d02321cec1e683491fe63fc44038ff50b72147429585111fda3d1c7f7808d010a397a106c00f0766199433f861b0d3a24d44bc8e0b126e222c0ed8435041a2d9c07186d919f910d62309560881f107495a43b384e60edc00586a883871994007867f0766070c0f1840f0c361a6449a8979139e382c151440f8aaa19fc3328695139e260c48383f70d31078e33f866503c6186c0ed869919ee0ef69d2893483c734143f48dd483870ecc0f1800f16fe19fc33283bd0c36076c34c893512f2273c66f813b08ee33441b582b903865b821dec67f0cca341423f978b1c3a294c26b93210f9e24d46d4811f0f024a146b495431af606bcb2c83831a890ece0f18a6f0cfe199442c8e1d14a624d494289790766076c705962119b90ece3328a530cfe003cb108d9f0ac2339a158c7d52e1507ae20b87c90536553c0fe82cf29fd078e0f581e314de186c33e86650d3a24d44bc8e0b16fe273c151c26d1b2d07ae0f182390cca003c33f82a3195e127434f8a531af624dc6d4888b091604dc77b83251ca60da40f58dc4854729bc0f1c00f0cfe1994151861b03b60ac40f1869d093a294c49a8cd119be25e409d8e0b140633da158c66503b6186c34e8935126e25e44458e0b2b3608347298a5319d655bc66e42a38cfe199415181e31a0a127470e8a531af624d46d492851ad215846ea42a38cfe566c15186210cca294cb108db6854719941518c6114a6103c67342a38cca1a7449a897908fe5ddc78e963b194e047c3c08a53093a367c9c28d70853f09b46434295826e53cc77b4261ad3a4e34b29409b826a026a106c1db1c1631620f1ccaf03bf316c0edc47f1e2507661468e82804711ec789400f8046125461d8837001d06863f08487046e11a420b830b071e4fa438b81e327da028c0ed82a30e1e0a7c01483c506560eca007c1d9092a008c007869503be2eec1de848b05623744b938deb09c61e7431089390f0222142c18149265206bc2a6820d02ae09846a08dc1034210b414a87c907910ef624a80231a021a0421a81df0012003c0ec82370cf211c4b4e9653259e3854b9b832b07ca06a20efc4950046003c0ef800f0046125434083bd086b1234942893509a50ef634087e10eae5c9c6f58d410c4227242c7893512761e0408988f90a5e132c6f187430126141a0efc3bd1a01076624a81d90012008c0078bbb1aee20dc655826d1a021a04b4141d9906e003c01184951956155c680848b026e2daca2281d903be10d418c45579956199c09d831914061fa46e844bf9ca6370218cccab0cfe35dc18c8dea886b374423c867f064a4b7c0be87630f024a944188dc1141e25f2156c62d092d083604684070419088641d957a8377222c1104157880a1c6a06cc691029213942d34023801e09b401140a5a88a07640ef817d16d608e42378e7d068a) (q (ReplayFast.packedGroup 6 0x134c1b682bd188e4dc419b41698f9658c44be811f111628ec23b41678faa371c707897d1306222c44d8c71023e11dc06f958b1be5035602b804b0172035425f8d0681ab36ac3c3847d00ae012c23795d901721a1c21b80d5106a37cc0b48dd702ce37d43188133045a08bc3e487c103a607240d5829d0e925afa0b3c68703821f543e596310b7a25fc08f885702ce17bc2d886151bd105a66f980b9086e0a4caec8cb10cda11bc1698b09079e1b840ea8d3d1b8e37d419b845b031e16f432683970dce028c411875306521ecc1a3834b0502037c1248889111a25e4460890d10660ec42ed87d10fa6103425888cf0bd5035602b84370d0e11f405c963d1306226c06a8dd726aa37d4318822d035e074c0e4826302fa047c0af40d5ac7a260445c897d1216222c23e8057086e1e1caec8cb10cda02e437081d501aa371c6fa8de91be612bc30a85bd0815035620f80b90b6203540b3843f08b6047c1ad83151b8d03562d8809b02d2037c0be8249038e5d1a025c50b1b5651b46be850b1b561184658845d0cda09dc3b680b9086e012c6eb832d12fa225c46280d5106a0aac6fa8631045e05ec124888f120a134c1e342ab88fe177c0e087d50f9631c43c0811f06da0aac15e82bb09a60f7c275838d26e255ec6e340d5865a25f406a9532865b19b444589010919035621b866d017218c4117817b049222244478979120a58ec3c0852f078d012e6588d7d0eda02e424380bd05725a8c6f4874d065a012c41a896b1be656146e3404b817209dc6be876d098a0004243841f05720d7cb5183110e0a0cb480e974b009600a4154930701a9142e1bc8d7c812b25bc32986310d1e025442244ab8b6212aa281c7c91dd211365398f07089a07140e582cb02fa57f227dc81b295d138e211867b04590a4621b80b90c6208b411781d3039205f444f82910355134e09d85b11739131605c96a30fde1d5a0eac1d52669118696796532cc6149423082de897f3c1c09c81c5039605f40af44a9886e02e433d82bf045a29641fd4499870635f224ad6cd12f9123e24985d4826711bc09943e79c2629d2053c6311e3e1a5c43a405d898a0f9a00fc7c9014e0174458801f032d10c6228843085271d34149831a891b09240bd8523078f37a47848df2852b3bdc254848b026e07140e58295074b05f423b40b385720d7c28f841f016504ce31883a4816704cc09680b300510e961d283c680bb0c9402e43398c1622b419c8826813716c404d44778172057a230c0a12cd110ee2d886391c0d065e0cb819f005110d62d8849a80bb029c02e406f8c6201ba193c3272bf910966b983791b4109de6be80ed196109d613a827711a10a6614c802888270de460643b598321f5461143b3890e0ae421081fd06c50d864bc92852daa567c4ff83612a39096e1c688c680af015c1da84651076096cac98c2484b720ec0588b4d14de20ec5fe83db1f7a0de460a967704b630dc6288e8d0f0e0eca1dacc4100af015c41e867108ca1a2cad886b680af015c60683b5070a2d121dacc3b181a1db433885fd107230a47738bdf0abe30e4ac28c3c862b0aacafd41178b7e0a7202bcc3b1072015a04bc3b529cd015e33881170abe015c61c8c3d095e11bc28c8671104a570c400842480af579c208846f0ce20cdc412868b0f16015c359925d10021e5c92c405788de146433883370bfa579c4138825062a1ce4b29969d2b860d0c3938c391002025ca498056862b1e2c39e8a80812f1e2c3a482bd012e0c521e0c325090e0f0208bc671022e11bc2fe8671104e209438384c12b8620042098c39187a12bc212c79f2231104e0d3906322420d4c2578c3c8823306c1dec37f16890e062478a7485171bec1454319837206dc67d41e588b610144514149877a20dc0a48085001e37b46e880998c3619fc23c87d5013218fcb854149877a20dc18c867908e2104c208814903d607920a4c3bd106e0c642099727010a3704208861b0cfe0e0449a893912f2244c44289cf1b4a09945dd8deb0b0605240d787cf253105260a485832dc206bc3888d408823021430d8d012cfe287218cc413077a0214212841103d60c62208c0852e1e0e0449b888b082110962128667195510960ed8d0088270ef4042800f1bd90ef61de848516410ef6042800f2b36104c41b80850c3619fc1de863f0cc6109404c8cfa884b4d546ef43bd83b60e041de8cfa882719fc6888de1106e15849428935139237ea04cce0b03720262208c4bf1955103e1018dd4810b20dc04243f3837206dc67b43e5861e28d21e6d2c902ad0ece44d89830f950e0633e8ede85fb0ee44a142a38546127206ac0d507c90b8e7468d6a85471db4acc429f86560f9213cc13709f6142477b864b0caa075c17182fc84cb3bdc0eb9282849f0e3c209828f07865344727420d820a11b49df824f0a12066414f41eb871e122411c8e7d064e119c77c81ea83cb1f24132976c83c705ec18641c3824e24d20b9c0df0aa6142a042c00f038602140ae866503b605cc0f281e3040a24d44bc8e0b041a09e414dc3851ad509e63e48a6708d61994007815d03b61564132cbc3082e1d7c9748eda841b003c0e1808502ba05cc0f2866503b6078c102893512f2382c49b888b04ca0fcc13c830d02f64fe20f2c173001e070c042815d0cfe07941c28205126a25e47058939110a) (ReplayFast.packedGroup 6 0x1382010c04b016600841928dc71bde096c658866d00d2280c6eb8405071a0224371848b0f020da49c080a51be902266588d0711d24822034ccb1023e04dc68388e914e900860348def04b6375c6d5804b1b8e10141c68787270237d4658866d030a116c119847501661b941228889111a4a1446888c124120c840698d070df6022431681390041022658483311bd237cc22d8405110605640458093011206cc31a933880d3099c02581f1016636ac6e38def04b632c40c2866d1f86394c6fa8889250a25e453a95432c7a047c0d7883500d25aa42608de91be6069c7b1426796fe341a025c0b303a6015cb01804a84bb02ecb5d4179ad1e4fcc2f8413185961934325826b04d2112c09885f105e205e20e9c1090efa074a12dd5d9016507969428431019e29d415f811f05fe519c01441dd844a02e4a9d41b987ba06e430b83cc83a719d479f41a1885211943df87c907c9035603b897c816702cc06a8a6f1af9059e33a81dc81ab02cc53780d482b3188c0f24103891604dc11c86930b0615142d6829504cd0356059826d062902ce05980d51afa119408184270f9220ec51a87bf2b120c3a081c1a101ab02cc06a81031a0e58d40e9410381aa02cc0f881032c6a012c33a8159085e1f24abd976d2ab220d43b88777089611441c783931bae028c9aa8df50c620c1440a87310e5604ec1b9415983e258d4025867508561f24abd976d106a1dc43bb81d51bae4d546fa93e90c620aaa081c0b301aa598c63181f1085e040c0b3883b0f7e112c0ac41678f92012c6d58cb10cea1174abd9559106a0e2c57f410387c20c5206ac0d50602341a06ac0b302ce580c6e3845901aa07c40258dc70206375c1408447088610dcb2a8cb104b637cc1c6868708fe57ac69a8889092a37d4942863104ba29d408f836f0f0220cc3e783d52bca204a12dc4432caa32c441a825a850307c402581031bae10dcb2a8cb10cea371c1468281055220d41598825057a0cea154cdf3071a063caf58889111a5504aeb428d817210dc0f8804b2caa32c433a831b0e9a1d2454382b310361dc441a87ef01464d546fa87b10896096e1eb85c2820702e421b867505725a8c69e83110e9a389415481030482151c3ad87610b0109061d980a282cf0c0418a40b3816635f466c8c1508ca068441d84291f7a362464082411ae6482444b889b1116260c36c959d182a35f41208d73036a28d441d957b0cea430c6c38fbd190236240c387c908521a1c23f84651ab64e743c3837d1a4215f441984a308961f3ca93828d02ce42c42e490d2848310a4240838f04b506861808d7c816702ccb1081a103a70de467441a18166074cab781d3034202cc194883b1f7a55ec33a84252412225c445824106f23242194c057054319d4110425b88ca15f419f4241941a391c6fe41d3860202ca0d0d59b0167310468380b30342375c904889711160cb4904889b1306225c4858901036a19e4bb68767048236acabd883526aa3c046fa87810a5e04ec6f98de90da6074c6f742419e6e58f20d0c0b308d6341c62081a119620c541208df50f920a82120c46b143a225c445830b1c8e37bc33a82b3106a07520d0c6791be60c5412081a11be9090623f8b3b048220ac0ea4241836e3cdc78040b39a0e31046e384590166375c1bc92091b56225c445825b196206141d683350481096e9048897117e0e34202825b106a38bc3d993ae84b7482444d8983080a096c6fa86872c761e042978df31bd2188c7e640b381660ca219dc7492cd902ce18a87e10eae02ca156c5b1055904360868b2886530ca4683432d996228346f943299b8e31046fa81b70d0e11fc6f983f703122cec72b87cf0812351c3ab831586f236aa189c68f01810aae05183050e9220520eed76d02721a4c2d6940511da4ea20ebc13716d61a4c2c185450b5a168c0ee81d727520bfca2b8f1f266212f419d4293882e0a4a124c54504910a5632f85ff2751099e34982390a8a04e413385ad0cbe1c049fd42938f920e3c0fe85168523047c4ba42778b5a52642d08ed30e7a028a124c0c10d1e16b436993a911da139c12442638cea512c68e852c84930bfca25410d820e15142d6810d0d8905d63bb817483ab0e3c3e4841709be55620e9c6691e12188c72d864702e503ae0758f08839311c433c9623062506ae22680ad097d04ae09580b9032e0892025c04b1bdd04461928294814f04142f8852703960b42037c1350051012e02b804b016605a41368d07014e20d43cc8df308fe1a1c2828dd7064a5764658846f039237d403781d512fa20cc3e7813b03a618c408080f50d2e3964080817d035604420e9c32525520d14b1f815e83931a1c0e087cb2c6225fc08f88570391029e34385051bae029c3c0813b2a3a0db42d880951bd237d40e087d51c1625fc42b8ef11be5029e28283252bb232c4237963b12fa074c6fa80a703aa37ca053c63108de1f2421793e927e63ba412492a9014e1b9a124c0f502fa1a5c050822c83ab22fc4458dd71b8e568c22d838d2b16063c3d641d3ac7625fc42b8dd70d0e0704b18811f1be607263ea85bd0bde18542558de882d3351c1be8daa82cf19b4119890b116e154c2ea85db0c2257b206ac3831a8d02ce24c8d468097015c02595d908de32c406a80b304da375c683801f1b8e0a446fa8167106a37cc0b487810276))))) (q (q (q (ReplayFast.packedGroup 6 0x312a049c67702a2041c17040818cce198c62f4053906e014c01b808101261c545294093acc604aa040c053006e50b41064053806e13240178037028a0204049842f27e616b43e48675021a04d4097819705fe00a41e480532661024e23d85450b5a1a3c33a810d0126030408f8135025e052c78e82ff00525d8425e9330812711a40494145851a340a095c149187d04363478675049104061bc8cd0806f00dc05696031b1502b601b9603015902deb6481a0815b00dc0178101015a20dc5e2942d04fa337c3408235285a2a8c6d38da51c3a24d449b9285121611fcaa1978b264229d40d780610f9e1e043c28783016e36a4ba286130b7a1f440de830d294a05ec068848e816f18c49f4841b056902b60808037005e043466f88370f9211ac34080ff085e369c05b867500ca55ec3bb877108fe02b46d486130a424d5478e970b263e24d46cb811f0f9e1e0413b80ce815b369c217863127d202b418280a30c3e001e0038814821b598c01b410185fa00bc0868cdf106e50b407f800b1726369c6438da50a42038c49a8937250a222c08081e30485043617e819d006d04060058e8d1b2d03fe3338663191902de6d28c87093a3552056c14b08fe017a01bc837006e02b46c98037182e00bc66d8d910167198c0ed40ad805e00dc66d80ad08fe305c0a480131b221f7433186210b1e59d405b8f1c815b00dc6c540678cee11c40864037906e00bc01b808517da0a840078c1f18461a042148e1d126a4a147468c190902019a042c2a1029100de01b80b3183500de60d802f010a0524a168036810b0524017808508d22ca40cc86771dca55ecbb68cdf1b4e198c3108681285a5ddc34e89351b2e0e3c20b84fb08fe0792042d27d05f9017e2c782911e3900de66f8c1b1b4e00dc34084ee806f306c6aa8da7141a321a017c037005e017c0428a6f015a04ac07f8c871b2e36a433381010cfa20dc37b8e0a820302b46d486131b4d017e01b802f00be24fc6c5405f927e017c6d286650202002417b815d1b2e221c3ea88371331040633f8b931aaa598c64388372d05017e49f94b91726321c33f942d04b65a0c6aa402f806e00bc02f808594de362a02fc16714de0402017c03700be305c01780851b1d00be01b805f106e19fc5c7802f151e20ec641860d2d06354a02fc02f006e0a840078149183e20dc611867d16823ef451a8bd90ece06cc071832f00be260c0f581c4805f00dc0178d8a8203306c0428da4805f306c0a488370cfe2e4c040815d0c3600bc6439687285a3552017cb93106e02040ae861b0c7a24e44428937121602646cb84691b4e198c17e802f049e3492040c00905f9017e5a08bd92d0e302201bc03714de00dc0ad8837139e19fc4c1890701020de46af805f192a199c6968139089a1a646e281010c3210d46df408182b630a40a489cf1306241c41b80372caa325475181cb1b8900de41b80370102056c004893f1b8a19fc4e781451306325448381778cce1a7a0a2d27d2e4e370c30986990c8224d49d28db8810300dc49f815b06f2357a01bc15b050e00dc547883b0c1a5c3c5294037906e056c143846510762a3c15580130cea209414786d7090a08e434985450386197c15485a909ba020401b845702ee05142e2862d05b10aae0a483791815070e0ad81c306fe2d0a154ca530cce325a147c8030195070e31281c30c790a1e1bf8ba0850324dc29041a39ad628346e9415b82b6068c53780ad0cfe10bc2818131106e5c9c10689cf1306241c34c861306f235e2106c3791af5068e0ad8ab1127e598c1bf8b5682b72ac41478a6f106e0a045ef841302b65c9c34a81a307ee30fc1068c330f0e1f54143428f96720a3c1de429589ca4db2147c149285a0bf2146c66314a50a060b3814884cf382c619425b906a02920e7c9371216175c053c7b31076209202fc05f1c6e1afc0ca864f014d072e33a8691027209220e2ce0b183106ce0d9861b0c4236da0d9cc210c26308a0cfce47182504ae244838f2d2210540e689870a1204aa0bcc61f0c7904c669681390d263c1c0e281cb036502b631880ac81ff4a54b1b80ff01e604c2056c179033e05e40e780ad044d06ce2d693a905fe501421a9456834b184c98f41698bd244c20b0c7d51c16246c4c841598faa266209ece0b176504160bd8ecc816720d4abd86750291029633a957a812f071cb56406f8b5a57f40378160812719dc086408ba2823dd4100905a8113415c82481fb1e99012e0b6935c804302cc0e980b308de0084025823901120c9437181370916033475f84a506d23bac080817d0e6e0aec03d86e706b2025c325973a8113012c537808a8097012c01095bb1076012e0448021009607c4059808b064a024c082813d2a721f24052413d81660084045809301120c94082846f0f9a503402587c92af625ac3b98d070c9607c423f8cb11bae37cc0da81870d0e395c30883f721360c1409e4105820a19e471792a51339024e04580890042012c0f880b304b6024c0ac953881270084044808b04b6012c0f8883501660564683804b1962375c6f98d47030e4d54a568df5012637a409d82ac82b31f2419280a588de0a3c952842d11620404b9c82f90349022e0b48021009607c405987c9085a22c472782e5072204141e54089804202cc181927f01660084370816880430c0401040698d0e) (q (ReplayFast.packedGroup 6 0x6b61ce800700a602b405b82e70c2607520bac39d000e014c0ba80b70bbe068a0bac39d000e0b9c056416584421944150883b146a1f2440988190496430c3bf86dd0ebe0fac3f240a5845e08943088b6c800f0214b31826d014a001c0408085085e1f240b28ccf08f206b430889990f9e05d20d6c26d010a059466784790f9210bcb8587cf0faa335c3188175902620ec668400782ea0294003956f034735e43098d7a800f05d405281e5010a10bc30886811af2187c0038d751aee387426d857882eb1a04052808502ea31f43318bff126a4a144bc842f02ca31d423f970b2a86382c0d781ad18fd05d604281650d02199c34e8935014a05d40d196351ad5068e9428e8d2c6a35ea0bac08502ca1a04333869d126a02940ba8d6b010a18c421786810d3a0d3449a41758c620884326864b1c3d029613680a502ea079462d4175810a10bc13680a5010205d40f582a103463f820f5c0a504da079433f849d1a010796ab280848347184415081a31a06187c67f4175810a0594136817519ee0a844258cfa82eb09b40ba867f0d3a079449a82a112f2382c682417584da05d40f2c085109658d46804175810a18c49f487c9085e11ac0ba82a100ca19fc3b884792d0e028c182931f16d220543c0872f02764db20ead3551ba50596217846b033a0c32052c085014a0594b1a8cac82cb02943e4808503aa58d409d81650c22184c30f81dd995e07946544165810a58d4331813b08fe10bc340869d0b1e5c2cb3a893512761e043e781af11f205946509355195e18c4089843900be20542658ca919561d04b6b41d5870a11acb0f8b56814b02943408085093a5a0c0ee96351bd605d433a81d50276374c9aa8df127d20a1436941dd977a0a845e441a3a7d21f24235817500ca1dc4182887710290296121861f0c2618443e48085085e199c340846b093a5a0c0d19635014a07ac6f3817500ca02ec09d877103ba22244bc8a192c76383c3c087cf04ed07762da975701be058a052c007041a378a003d3e90f9211ac052817500ca1dc40518305000d068e3e4846b010a09cc9f993e9048a2eec5dc817500ca1dc4051887709ca068c0ee42458f9202142178695146a088441d82a10c9e204c40c87cf283252ac72a424388ba199c34096870d3a24dc44597572e7a039c0c086810d3a24d49428937046a0d4423f8441003903ae3b680ea84630b8c6bd420d827607920f5cded0c2637aa0f2c5b1092d06b631882e8803b550c00e8a74834702d40548f1f04623f4408c419f85920c8a0cec38f2862065c0ccc23d053d04ce33185210b7a50e2042c837010a0e740978303010a0e740978135064a0d5c0cc80f7033a04ca0ccc39d2ade04ba09ac837010a0e74097830301ee06741ce812f010a55bc004813517e503de0a4942d010902ce98f970b1e3a3b3cb3a4085906e0e74097819d2ade02cc04280f7029204ce0998bf281ef1f24533823708d6121c1c78417078a4fb43858198810b06741ce812f2ade02cc0a48bf30f9211ac099838f082e021426f8ed0810b0e74097819d2ade02cc095814917e604cc1c787c908d6105c1e2954f090e19f438582972e2a5db44b582a50ca21c5c1f693cd0fe20d749a880f70c2602120ccc30b082e0e3c3e4846b04823b42099c149001e04d2059c0b30cea05d41ce812f08d61f24032877105260a840ce8bf3026604d60a28c3e82670e74097819d054205d423587c900ca1dc40598bf327d2028c34084e5050a044c0d68c3d126a5d845ff40b38cea05d41ce812f08d61f24032877105260a8409994b7033204d40cf869507ee068c6ea80b31ba5068e50597771136198c4c18e0b1be1067e77293e901461a040cf8dd313920bac49a419f836a067c7804135833a04d40ce94b703323b941ce812f27d2028c67b8d0308f2198c310931f033f1e042a284e50d1e08c42d341338cea05d41ce812f08d61f24032877105260a8409981a30d021a541fb814b033e1a720d1c1330cea05d41ce812f08d61f24032877105260a84340819f1392374c0a581b51e025ddc3c081ad2ec1067e49a8937250a222c50581a3194104d609a8d04826719fc150819d02662724681413399a224dc445813281ef052449a89371116567c07b412d801e03040cf8be681ef2fdc5ea8e4717d5015602a802881bb0cac096854901ee03720f1c13b1fa105d636586cd02e907762d48538839757a449b412b801e04aa0e1c61b038507160fa837a8387184c30c8c44836711743338244834319e44bb8a668207075c081419d873a09b409741678d9e1b2c3f2412fa84604ba0a2d355186504be01b8053028a059c0ce86950bbe0fdc097419d8cf23cdc93e819d0db631220cec6630c260b9a0b3c145285a0522097c837025e2f7a0a2c037028a104a0adc89b13063caa0a8d3551869051601b814508f6014c557889b1306273a0a2c037005e040209ac09919ed04ce6818a0d18b502160a48e1d1891014e01b805302660214b0186db0016074c0604085806e1b6c017803700a604cc09a8085106e0a846c2842708be598c65c871500fe09cc22e86670d0208d43c389cf11ae3c044be838b035e222c52681dc810b014c09982a1010a312a09ac2a10db63442099c053026604d208dc47b0d02046a099c42710761f2409980b6826b014c150800e825f199c17340c18292) (ReplayFast.packedGroup 6 0x1eaa037c0bd00de2e140358cd100564d4c6aa80dd0c7a024c0d140dd817a01bc5c2806b19a24d4c6aa802b126a024c05e806f170a01ac66893531aaa385cb7b40938c62024c3b88788817b0e14037867f005611c45de8545017a24d42908bff02f205743088bb90d1e136443a8e7505661f9c10840bd80de01ac5b4802b08fe25e44e9963d0f022e4c2a38e17175a4d540ae86310127151433b82370d1e136443a865f042216fc08a406f805619742238b13032a51c408385ad2bfa01bc0548092805702f4015811f00d6001c06e8cd11abe0f9c6bc40dd8056047c0358007070a03745b48bbd2c2200f206ec06b005602f408f813b0cfe037423f825f112e222c1bc80eb806e57ac6d340bd98ee03ac0158c77027602f2076c97d112e24dc0c0869c805703b4333806b000e00ac6688d5f0d021a7c49b888b2bd635e2015c0ed00561a04b41868102ee24d409380e6805703b4035802b16d219fcb4140ed805631dc075c38516ad039e49a92852a8624dc445866708ba06ccbab80e702d64a1411a80d188fe09d400e40618f9e03ea02acdbf09c23712015c06b0056018406e868100aa32b46bc849d1bd50156035802b00c20374340814b000e0344b40805481a300ac06840dd99a20de466f40d198ee02f61bc8c8680c300ac0a5806b00c202f46568da7021a37c40f2810d1be2001c6e1824701be16b430c849b1bc902f6030861f0c2602f400380d1111225e408689cf1b51034609295eb1fa2371205ecca91fa232ba030c14b000e018405e82e71b4d02f6340869d126e222c10695eb05ce00da015c16500d600ac05e80d11a0632b46bc85511bd503460a5800701a20154447888b120a24dc0f58cd11a0203b415140d18c26187c0ee8c5a817b00ac0a5806b000e0704340869d126e222c05e8cad042635e205ec14b00d600ac0e086810d3a24dc4458351000e01546558c770eda052c340869d126e284c0038c9512162404445893512f24a140b2814d0b1e29d4aa18e0f0f021f3c05e8125017616c421c925524a232bc40d813d0776108c635962b1f0902f63b684af1cb603ac32381830ba90156109821c8057052c0b2806b000e037401580d11a06370c65685ad08fe05d46f280bb1fa237c40ea80bd08464eb402a8889031b4a144bc81818b2e550a02ac2472ed2037c0bd822b03a2071c02a41758c3237c44ba932081a300ac0a5806b000e187c30980d103021a042d6818d1fa205d46e2418d829604940dd8de6830333fc0f18d0481a3184c30f8ca903c632ba015c35102960534035800700560184340869d126a24dc942888b01a2370c57e8d79048e5da4073817f003903460a5800700d60184340869d126e222c49a928500560d440a695eb1abe2b140d997570302063400e40619a060554445867f126e2ffa015c0dd0a9e052c0358a13195a316c11a868117fe24d4942897908fe163c53a95431c1e017c3c180610f9e32bc2de813d037a529407d80d10a8600ac34241eb8d021a7a0b2c1652e1e1844035800703821a0434e8937111607ac1098d79043b57ac6af42139c8e06cc6f5818f1b8107ae30881652e1e01ac0e081eb041b0b9c64341eb82ca5c3c3408c77070631ac308869d126a25e494289ff057204f43188cae8383316c668884b1a0106b6173801c82cb18440a6806b0b5a18f449a8937250a25e444581650296068411a847f035a116caf582472ed211046bc80e702fe58f400e41ad8c2218f449a89792c761e0423f805f0b4258f46578c87027a5adc05941a198b657ac68141658c2218f449b888b126a25e4942814d00d6001c676814b192a357c56295432c7a5cf4bab80e7070103ee21196e7090e025c01440d5992e2e8cb448d6080ef199cb418a531aa9016e07d848b0472594c33c82af08e23854195805b08ad01ae03b80d502ca01acb4792cf08e219e470a80d72a96594c0ca969d04da08e40038693058625dc0d0824d042a084c861939d2c66194ca4c930f102905962b4807681ab195c03bc165035a035471080770cfe03e6b418d7880ef0354710816500ee2ef206ac1ad02ca09b406a893f005e116c3338da71af219fc23e831f2d1203e4444838b071a25e46e9882f039a1224211957c81ab09b401781ad0466059403b8b9904e603545c541ad82ca01dc5ac8c7d04da0ddc6464175ad0257aa0b2c1650cc609b401789e52bd50596320826d0cc605947108a53190d05961368077127e198c650815d110e184c1584161883e597209ece0b194104067058c9280ef04f4136810114de34b40178df1046601da09ec1610203198c09e8131020104f613686631a5a2dfc09e8c8f06f231fa03bc26d16fe369c6e9807726c905865378cac820329bc003810102c209b45398d2d16fe11cc6f68d7b1b5208746ea4161805e3bec6e241018cfa184c0808b7f1e0e06bc0b08dd11ad65a14ac6413d8cfa184c5bd89791c16273c64240d58c822ecc06a813c8147108c535965d07f60fe498a82c7088a151c05187c71e3501de6bc80771ba50406136802e816f07040b040078202198c33080b7073a001c01782211a0504061ce800702ca02dc0178101015905961ce8085085e001c02985df015a059430882e6816f0214b3180b7029602dc1ce800700a602b41738613195a0e740038053015a05d40d6830d02f65cf40f2d29d1111))) (q (ReplayFast.packedGroup 6 0x17dc3b584b5017200d42ea8b988333003c139971b0db606043098bc88307119c20a819903060e3ca4e94310531068e41b819f8c2602420cec837093e009a0afc83702bd065e445828082eb328453f8dd0813720dc04d41638f6614342ad415fa4fa009a0a4cbdf14fe30ea007c837001e0024013403d807a2ef209cc00b004d04de41b92cd003d04d609a8b428263065411c86930586192416680d712ed04ae64380f51b4d04964458246822f1d1c40b411197be316c6508203195903d6309889281d706140c48cac81d303ac64340e5acaa03ca060c01f0cea040a05bc2390bbe007c33a85450d2609b478382f50cbe4f5429d40a1946e077a04dd655003d024e0a9801f8136588400f80f3003a024c0ba80a102a202dc05dc613030102de60c80b718410286acd809b8136007400f868101e611fc61d812b0cca4d546198e1d133224d43e78d690eae164a00fc01d01e602845fb800f17f619f470e893512f2007c705959b17e10286537801f803a03cc5f9826d003e00740798bf3013604dc00e80f3187604ac5ef867d1c3a127449a8c0d140625e4133409b81e6007404acc3b0db6306a049c00f01e6308c36d80c080ab2f8c36d8bd8803f0074083800f2ca61c9c09c94151e0d0076b0180270126042401380930276141400e84ed017616c40b180df012a11fc0498027064a1a0408886670d3e4c8449a80550f0210bc00f836080ab1a043338935126e222c1238db926aa015200ec01d0f92009c049801f085e025434081110cce1a7c49a8979250a141409d80f5064a11fc990819d13fe1e04225973912de27849b881972eda02841a1815e803b025434081110cce009c049869f126e222c49a92850a0a11bc1928351047e0534092847f13324c840ce87cf0f02112c00e82171b724d546e2863101ca396408984e70291007649b888b126a4a143338afd1bd6370c123976902fe03a400e4093812a11fc34081110cce009c237869f13324c8404989350f9e1e04318868f0226387c9428e5901ca139c08b4093812a1a040888667029a1a7c49a92852a861a04333869f126e222c49a89792c7a5e2c01b8aa31b521794bb48247037a062c0494095813604ec25580270356026c33f8cff1a064c9c49a89790a0a33dcba88479012a341204dc0270356337c01381ab01ea0444333867f1cba260c48386991a064c9c3098cff1a0a026c0088130833b19fc333853282fb19fc333802a8223580c08841318b82087a088c0272bb2044462d80270262321c36d81d3195504c6013846f08fe1a0419283571956199470e978b2642135c49a87cf0f02047c94296d5033a550c2258caf035e044c35a84e702f904460138111190e1b6c0988caa82fb39640a4c1490539042608485ad26ad026e12e809b02f9067649a89790a0a04f204ac13b004e20bc4e987cf0f0239641b6809505760e920c1c415033904ce3098132820704c40814181906e0b9a0bcc27904c9030600780c082ef19aca0d40d98f1603620bac33300ad059611d83c0819b08e406641498fb21642097c0371b290456198802681ef07c407b4107873a04ba029c39d00a502b61ce80ac81eb03d419340f383e20522072c7dd0835037628e84c6807700ec14540cf96c65a0c62a40bda50a08d423f8a75033e2342049c6810cce1a7449a92850359024622d809080df187c03740918cc6063c030407f98ae3aec5b2406f81221d0c2834027ac06009a030c68103961a72015d6d516f500962dc8024804f01ac0138cd10d0201bc6bb866500562e1434f8935250a01fc6aa869508fe4c844cc954314ea385c3c087cf035e047c08a8230805700ac03780271aee594cb4e92cf1af205ec0ca80df01e60b7c05e8d75020e0182013c1650eda01ac015806f012619fc0b28665004e0574b0b8519019e1a7c49b8901126a25e494286950aba14f453a82dd2c75033e33f8d030eda1ccc67f877906d502e63968e1c804f024c0b286650172009c5de81d500fe08142118da72b3e24d2013c0b90a4224d49428e8d126e2404309802b02ca024c11a80cf000e0724332876d1e12156c2ae80dd0a7e150431c80e50ba211fc4cc858f0f0a550c3e881bd037e009c8c894952311039629089371216184c2de86650baa12cc25889010aba14fc2a08521126a4a1430990e104e211fc4cc858f0f0a550c3e885eb037a06fc31d40dd8cca2ee46e7807f1c2e368a067c67d0cca03945de85210c2616f449a8937121605cc47d40b9812601ac1c28b68812700ac0b2806f2ca65a74967851901e60b7c05080610c621a5c05c822d012614c427382da80c301ac01581752ca64b3c16f817b00de1464b4e802b01e6037c06780dd00c1033e3408df103aa11fc36d8e1d0846369c49a82c5019d018633280bd1bce4d543098a5308fe5c2c6e780611b4505d6b2992cf05be028406f817b1a06341405e852119fe24d431c897909c65d420b2c06f02ca2eec037839a82cb00ac003806f1b820724b29969d259e37ac07982df014205943188697017208b46a080930506378c30f90e082cb00acb2992cf05be01bc00381c902ca374425483831a8105960378deb1bda01ac03780b71a010456318944e820f024c2bd40dd814210ea05cc0b92cf502f633284af0c3e02f449b86990c8a190c2ee40bd9202242c7dc4093aca60654b4e87a10e26) (q (ReplayFast.packedGroup 6 0xbc41b81d5106e124c0b981630265024e017847f106e19f40118027064a05340048695090e1a7c26b8999264224d408f87cf0f024a14b529543058a0b1c0d784230282009404b80fb0c7202a40cd822a812319e441b802700ab04fc02a407783c65d8201bc09b006e01ae2318069ac3e008a01bc037168901560a08679064a11b411b848702ca4c4473e8257050a0b140a383d8806f20dc01380232c0612e433c8033005e2eec5b4866526aa5e2c5d687cf02ca108c0a096e704ad00be41b8027003a002a011c069006e008c349867f01e6151403580f300aa008c017823901fe1e4449b888b2a0e01dc33a929680ef03cc33a846500aa03fc011802f106e32343108189039e2722035c091006f008c03480f3054e00dc93e83b8806f008c03480f3054e00dc02a8b9280d319fc011805500d2024c537807700d60254005406b906e01ac604968317b102560348093004624fc02a8023005e2f6401a8c2080ef008c53784850d2601540178837168201dc01386c30c822ddc1358b9108060d52049c0690123015407f867f106e1a7c49b888b01d101de02a883702722d02034c023151e008c0ce8037082101561bf805501e6008c0178077054e29bc034976b015a2d6203bc055004600bc034807700460154079847d0cfe20dc5ab82f50f02274c4c18907139232b203bc05501e6008c0a980bd1779015603b805515620a345f24077804624fc02a8076810320dc6f582fb195901de0a58a52806b20dc01a405580462a3c011819d051a30f201bc837012500d60cb95ea804720dc01a801d0046015401b8bed0cfe020462a9507111624dc03b40818046015401a813719bd01de4e48ce480ab01540118837006a007408380770102024403480ad19e101a60349506812302040568c5e80ef01540118035106e007c09b809100ce01da048c6631a0501de682861b030101560118837006a00740838837003a2fe45f7805500ee2f52034c1271111015641b801d026e2fca011c023006e1a0441b805500d2199cb40950680d300d4011805508fe01a441b801f0122198c07f80671b6d024623f8069106e007c0488c8d191e188402f4091906e007c09b80671b5101a641b8f130cc603fc09b8da680ab008c01a8837003a01545ec8037106e007c00e8c2103460244af58c23036222242da806880ab20dc00e81371835008e01a8055106e00740838023106e007c00e8107012a03d433380bb015a372a05dc8372a0e050c4444095906e007c00e810701ea31346178077939e1a8caf54023906e199c00e802300ee025405d8c2c812b20dc00f85ad0cce014c4458023003a068c123815101be0604131841d002620ec30881170385015602a8035106e11ec00e8095019e03b441b801f01eb043408f811a81db20dc27b8cba819f20dc00f801d03a60de45eb409588f620dc04a883717ca1e1c33181a480ab015401a40bd8cc602b202ac13700ee20dc00f801d00ce0152056c6210301015634a8df107ee015203bc837003a177c41b869507ee01dc04ac15b087901de61e80558cc60602029c681106e03b201ac053006a20dc02a800b004e19fc04a803719ca332c5f689c9019e062449b8cdf117e332c22c8bed1076566c717807719b90256529866306ee335203bc7b309a1015601a8055106e01dc0138095006e2fb44ed8cdd2b36337a04ac83714a6273c331898317f2241c5564077a54e1ecc03b803719ca03d41df810518a901de529927d0101015601a87b90cfe20dc34f893512f220dc0798e5d17da580c66f40538cfe00d45b188371cba260c48380530016009c59e89c916dd014e01a867f16c620dc72e8983120e14845b74035806a02b441b9353106e014c05686810db639744c189070a422f2441b942d000d00d601a8675106e02f4005802700aa025403b866301fe04546db40b98d1e15fa03bc8370016009c23f80370d021a7c4cc84d7264224d449b87cf023e1e04942888b2a8606bc09580770172541cb418c08817302e46474077906e01dc643412b906e002c013821b0cea04569418545062502f604a8035025202f408a8663184104a641b84ba822b177c23f883713323c4c1da959b183502f641b802724fa4a9c3d98037140e04aa04aca9900ab00d402a80bd106e02540058027168209cc5cc868f0a8a11fc01b8681106e18840c489c901224c7cb858f1d2cea24dc5a886750f021f3c08f81af121608dc35a865f042216ec1b84095812a02f63318b98812b20dc0ed8b41004e00dc41b927d1732067c5a84055806a015404a40b98d6a004a04ac83708f61a0472e89831136241c12f811f106e002c01382731fa22d1c31e4055806a20dc3408e5d0f0e260c7808907036e1484529976b02be2d2201ac035153203cc02a8c1f2c06369202ac037001e20dc17d80550436323a02ac837040a24d4942954308fe199426b812102464c844cc871f006e0bec0798681046a1f440c681bd0bce529429f80b9139a01542388679012a20ec4128c210f66124c09940b98242048cb018837022a08d441b86650d02081449a818d294a14fc9429543037a24dc48580371546369c24985d5026606441d083a9017900d60078273106e1a0411a819913362e5c23f8e1d0cca135c4cc9321126a24dc3e887d30f064a140c6890b2a8606fc0de85e7294a150409488730ba6) (ReplayFast.packedGroup 6 0x3c01b8c9b006a2f6c0208037001e325407980230a8a01840548c5680c300dc007866316a6002464a867f106e1a7c49d88f9126e222c49a80232eee0cf40898c9301aa132c793806f18cd0106007803717b619fc41b8c9b0cc61a7c49a9285193a287404b8c56806b003c01b8c9b006a026c64a4035804620dc01b800f0cfe198c5a9869f126a25e40178101090e16f40138325001224dc485928514121a5464c8edd18ae29d4bc595432c760244b52400f80d2010433f800f00c20204007803500c2199c0354093975a4d545b4406b805e184c41b8dd308f20562030c03700c200dc0178613195900d601a8041801e20dc00f801d008100d603580350cfe003c040c695106e0fdc00480810c4203e45de4081906e2d14b418c0c80d700d40078023106e009c211802f0c32184c0b28667090e19fc3088037177a02046f286750c1a4a9c3f3869f2dce24d449b818d1116340cbb481cd02f6028c11580b510d500d60078037006a00bc030cbdf0c4232b201ac00f0c2600dc656400f80d6199c33f88370d3a24dc44595eb2a0e24d422d823300c200d4007801d004630d423c838d263e23443c0831d0dc62fe2035c061001e008cb108837003e19d401180370206316a030c00f029a01ac340823500460d4441b866708b6018434e818b02fe24d449b8093024901ae41b800f003e19d40118109003a00dc03580a10906119441d857d034e560c24888250ad6200c8c8907d24ce0bb425340a1801e00d412c8837003a00dc088406b906e00740354035906e008c1a8800f029a19fc01a82330cce116c34e8935126e222c1239769031605fc04995072b3620dc00e802317e602dc5188c3e81274a140684035ab3600d400780370046024c5188cae812700d400780a1012611fc41b801f006e052c02f40a1806e316a049c037195d00d6acd8837001e00d400f86750046075c01b88370296028201ac837001e007401b959b17bd003e01b800f015a00d401781a70cfe02e4005806b00d220dc01b95c901d6101482b90631016413a035c037004658845ef4035804620dc0358667146e00d45ba8935126e25e44458e0b048e374c61a80df0126009a035c675006e20dc0358935126e25e4059890b027a382c5ee8465194a198c05340b3906e009c01b8979140e04f2056c67f015a02cc05cc00b005e00dc41b86670d3a24dc44595072ed257ac43c9687182102ce01b80b32b36052a059c0ad0cfe20dc34e80b92b3619fc41b869d1272221449b888b005e00dc011815d17be5a4c07581a107de11fc05982b918d502e649b888b006e566c01e40ad8cfe003c41b80ad017228dc01a8b49187a5a1c05d8c10817302b4acd80b8814f029c9ad40bb88ca008c1929605073102e601b8023106e052c5ef826d014102b60078837004e1df4953860d0cea005409f87c10ff6008c142935081530364009409b906e281c013400f806e5c3c41b867f0d3a24dc445800f01e600dc017800b0259003e01b970f106e19fc34e8937111624d44bc8e0b001e026c034c46500d1026e0ba803c801f566c01b970f106e19fc34e89371216222c49a8979250a003c07980230d2a00f40a48081006a16f45098cab1dba068423f8a752a86383cb1d80b30123047c0918121035e06f438f87d10f021e0c16382c50846124c01285d50c72514201fc1e31b9100de01b80e5012e00dc07985450cee03dc0f880b9006e00fc07b88370436186c04c806b126a4a1450e8ced00ef566c675406b906e18f2033c78b052900fe035803e8083008c34a807707ed00fe01f814d0082086c01b80f30cee03dc0f881148083010401f803701e6008c41b89db09720a6a020c097007e00dc07981f1029a49f401184870cee03dc238969d2ca64a0c130817b072a05c4020821b0fc20d242b594408083008c706804106d63342020c61b0cfe20dc23f81b703b6395c204839e807f010401b80f3007e595433f8023106e2eb45de86210122272201fc041007e00dc079809b00ce37c42078d0481372da45d682031779010604d803f006e03dc07981f1004612e45c2827304c21f8480b8040807f00dc079883713b600fcb2a8bac80830e0c5bc403f806e03dc0798023015201045de81d90f6600fa020c03703e205e4011403f897207245338b850eee1dc41c181fd16f20ae401f84210482010479940a9806e02a40948d028153177c01b80f701e607c401188370cc607640ed87b316d24a9c533847119a21ddc3b88b29070607f43938cc32726405a048c939110a5b440ab4037804600dc05e84b9012202a454780ac815302a405e80bb10760eba05dc6790122021401b814d106e02ec08a821a819f09b45f7403f884200fc390965c817b008c054826d006e0534007821b012211c433c8085046e008c41b80bb090620ecb228e2f01fa20ecaed8022817705145f940a98152566c01b8091015b0e1460640a98046059404880852505025e136802281271df496240918126024204ac8371a025d4498e82048123057c0118837004e00cc3dc8091005e19f40118837004e00cc34f893512f21aecba8409382be00dc048802f106e4d5404986650cc6377a048c0910045024e01780531216240441b935508fe08d433e80270046024cbc58a930d3e135c99087d30fa22b746e88935024604843c19285031a550c0de85e711f6)))) (q (q (ReplayFast.packedGroup 6 0x379c0d786df0081026e02985fd1f7e0f4402b8353034e36fc6f28de3010a03443348a7f01c62234486809b1b46040c7df85fd1b7e57d400e80cd0f660e2c07e935b1aa201046f3840103c2042a04dcfbf06fe021204bc5fd1b7d02262fe8ba2810b03445dc40778112015a038c59b038a02ba035c4071b710156030840900dd001e003806b00ee063c04b4007800e01c402a4079836a016eacd804080a7016c33888392b8a32a402d85fd034e2f8433880bd2b363efc07c4041814620e405195bf1b9e028c41e8baf00822ebc0298ca31ada03846e780a31f1220f4ada86710e0e1a2c45786b7023202747fe88011ff1014e6e780a32b6a3e24383883d00a622bc05b40538146373c41e8baf0083576c1bf8d98802700cc020848500261efc03c40418082580c0194041810a0294020805300661194150883b2b3601e404d8b35018e029a042c053010a0104019866d2b36029c90488971116394ca118078820b19b448581870c2e16f408e88b6820704647f1410180de116c02f40ff812201bc02f8d35012903f638e80d281f7276c05040e581ca0c646f040f983d20d4c67c904881ef19bc2a286ac81eb03d405c800b84da002a038c18700e103d601080f50013002401940f580422ce40158032815302a4019400b8042002a079c37f007d03b69d58c2881d7110c78c40e9a11e03a47ba40ab9c8202aa074c1f320b5039e0f3802081cb0c640da8d1081bf16cc01040898112037c0f982012115037e7b881f71ebd0196afc84c32792019206cc64f28f9035e338822081ab17040d440d1804216cc067c68d018319c428a40bd9072565205dc5fd035102e641d801e816f1dfc34596430a961b7433895b508ca08dcabb8ec50cbe5cdc51f834e816b16ac33786c90f4902ce7ba8ff7029e40aa057c59b1ebe07fc82440ab9cd638240f98e80800302bc0558455089200043b3834719a502c624482cf297502b62c2865e800f001c65e4057800e015a054c0071d81029e0038bb6814b001c5e640a3800e3772050c0071bad026e0038bd08133001c6894097800e313a04ac0071be5024e0038df48123001c6834085800e2dca040c007188101fe0038de880f3001c5d54077800e30c2038c0071b9901be0038dc680d7001c5f44069800e301a033c0071a4101860038d4680bf001c658405b800e32d202ac007193d014e0038b5c8083001c5a6403f800e36aa01ec007178d00de42380510b6d00d633885d8803b19c400e4033800e2f02017c07309d500ae00388de8043001c0104023801e086c31880230cf21a24013c0072a5100960038d7d2a1a2f02011c00f04362124007821b00461afc0a08e590d2e05bc0144023801e086c424800f043601e4011863104f64b3a011c00f04361afc318846d056e1a5c9ec9679115a094c273819b032a0b4200fc0070161003eb31800f2bc220e4007c01f2aca003a00fc00f0046001c00f8dd71a0e2f04058883526a9007e0078007003e35f41c28bc0804700cc02d401f8cf2015200ec839066d003eb05800f003a598c097401d803e177c24f801c803f003cb31800719ea2eac00386c1016100762b492cf08e219e470a80d71d8a5a44aa59653032a5a7411b869302620b0c32f8a67260a0854b1985c5218620549ea92d10049002641d8008801f003cae3800f0027001c1ce8300801f582c005c00729022f02004c3db000f008c13688370016001c004942d001e002c042802f004658d404a4009906e002c003942d0026002c042802f0cce014c445847f106e4d5400380232c6a00740078009012637449fc842f02f64c8426b8a97014a1e0408f839107b201c40f7801e8027002c04280232c6a00dc62d8023006e002c41b8007010a00bc9aa8012803f20dc0058007010a1f24774801d00462a5c45880a504520f640389492801f002c0428837000e003c0114013ac6a3284007c1650305002e0058023001e20dc060400f804e00d4015800f106e002c00f80230276019c009400f801e20dc679809900ed009e01e8035106e002c00f800f0046009c3108625007d009e01e8837004e199c23f800b00be007a01ec837004e199c01a81db0cfe002c00f814d001e008c1a881091ace039c4e48dca806b20dc005801d001e2fbc41b800b003a003c01386670cfe007c0a6802306a2042460580e70d3d00ae007802b19da009c33388370016007c00e800f004611fc0ed8dc503c65d8402f402b801e20dc005801d1851009e00780370046588464a400b8cfe003c0118837006a199c013802b174e370cb418d6500162a4c30d8cf1127e30b2015c00f106e1884309802f001604d4b418c0a804f003c01b8027005600f404b80f3106e01fc5038ccc807b00ac01380350cce20dc33f869d001e076cbbb800b007a5a1cacd8d5c807b003c011835101ce2e0a015c035004e199c41b867f0d3a24dc4458023005609b401b81548057199c41b867f0d3a24dc445800f006e076c01e800b2d0e357a013c027006a199c41b867f001e008c09a9683181630a454980ce804f00d433388370cfe1a740118027064a00ac241817d106e008c017800f04da24d44bc8e0b00ed00ae00780350cce20dc33f869d126a25e40178e0b1b72009c49b888b006e008c76e81550046121c1928667106e19fc0154035801e00dc64d80350c42184c0178bda806b) (q (ReplayFast.packedGroup 6 0x53404b8053076e02e40348a1d1136260c0158055004e016c03c93531c1e00fc3e7901700925b82034c14d0172017c04b8053076e01a44409285143a0242034c05f02f602e40a6809700a60edc0348083040d01a60a6809700a60edc0bd806b0172017c034820b010706dc0484069811a020c0fd814d012e014c1db86170c2207c402d802b2d3a4e3407d87f310121ffc001908d21261c643d1806880d70224068820e80d31bb49bb92e280bf00ac05c800b00a601e401e405b805607c40d3405381ea014c0a6809710760242029c069079e00ac2ef81f1029a025c035805f0fc2000c05c81a700a6202c40487ff0842416482f87190f461bb43eb896912be1ed402d879b01c603cc23792a7064a416c384940c80a700ac029802108b6017c0f88079034e413c02a809526a603b401f8889057203ba035c68f0056053404b87e108e219e4b29969d04c215fc78b80d5051218242a2839709ca1ff44268e1480d31a3c01581f1029a025c05c806b00d219e4b29969d271a03542bf828904de1614882406983e201a2004c0cb00122f240708bb1203609cc0dc809c81c3566c5dd40cb80fe2e92062cf69101a3dc2059d08d01864212005d59b001500e630b866b030e16f43418233036e11fc50e977116760d0444b88990fa2222c485888510ae1b642ea82090bda041437c8039018e038442887b680bf017c01040a98cde5132051d3012e8502868f38fa301a6480204dc0132229024e7ba911b018e44a2042c0a91edd001e0f880070112039c43c4007933e3dbc4cf9319010a3dcc260870d03e2001c04986b12df21aac4104093810a267ca9696f903e2001c2d988790126162c2c680b30f1e3dda049c99f1ee2032c7b6408583e2001c04485b310f101be88191010186442202fc18500a50086010805e80bb1e9c408402180420172035c027010101a60108009003e20ec04080210012007c41d8101034e001c03c8027209e202c82b803d012a03d4076809b01220cf44444061810a008441d8085012d017605c8008806700cc0108009070e01a2019c5cd00ad009e050840500dd008e05180231a6e10146974023a75601aa007c0f3001e04340488079070e009c1848060801f01e40a6800f02ba043405093550121003e086814d0066008c007809100be01bc05080952bd6222494289792a8606bc43a868f012601e4aa0805d2c76009c21b87930dce442a007c6392c0618dc00740a9a26a034c88a4025821602a2007c025001e04340a680330046007c0798631100e057407f96a3014102a67b58f7301863db2012c637070e0182007c637001e05341118219021a008c012863102b900960a68033004a02a4088814d090e031422283f90fe2007a007c219021a053431b863102ba003c019801f01e61fc40b0811181fe0282084c3fd021104361e8826d2c0603ca085c10b2232031c893410b819a034c8894109988e0fea083c6310a5102b62c480ac820744347bb81f9212103f631995f881f73da488381fb2105026668180fb08664f5c04c40fb998e03ec1c38b6e81f7079c04c40f98e6a5d0a076c05f28ca0202071d09b06c9038627684b6802b13f400a40d78e860052069c4ff0029034630e8014819b13e400a40cb89ea0052063c4f30029030e2788014817b133c00a40b7899a0052053c501002901061c78040804b0534012404b842a012a011c14d0045029630086fc80ff17f403f40a381da300204dc6230029025e00f800881271f64437408f8d561a94a914089811e0052042c51b00ad01de113807680ff00840194079906a007c033c0210011016e1c2838700cd014e00f883b005601ba020c4172eb100f603780fb012500d629a889d002900ce0158008802712bc00a40098066004c7de8008802b00f40208cff00fe0f4401e8de5010a379c61c86170146014c0c3807900fe19c400a804119fe1a345dc88390bfa026c01a8097034e15bc4498d750f66038441085711fd1005601e807f0c6e00f461c80a300f201fc5dc805b002a0e146ba4085807a01fc41c803d008233fc051807f0c522d7c04d4079829a00f4020808519fd010612c803d1bca01fc0518041011230e2020c03d2be201fa01ec03d1f7e00f405280a3014e010441e84650ce2069cad6959501f1010605380a5185602940518053008257ac6224041807a010403c8fbf014e33ba03cc04111124a1405280a7185601e4aa140a781ae00f2020c041111a24344449285007a029405180531f123efc3d980a717ea34340bb8d0a814f00f47df8a752a86047c053959b19f1029e01e8465107e029402b82b31c021cd41774041807a20fcacd8041007a028c029888d11820294053805707e2034a053cfaf00790296ae7803c8147028c03f803d804202e401e40a3907258b433995c32d3a4b3cb298e2f2c3a17f431b8805100215cc39380c32762032c18d8d3e813b57c402b405b8136014c2fe80891bca37246fb8f890cda016a044c053107219c4335809d0112028c67f8da31f8656546f340a38cd63e2402dc7b301fa016a044c5fd1b7e3634ae0837f011102762fe8839013a56946df409d80a619ac41c86712bd622244469285121a0274afa813f08de00744cb84a10f6633fc07e935b14ea550c0208de7023e06bc3ef82c70c520ce41ff409d9072569467f8d75070634fc50e95432412) (ReplayFast.packedGroup 6 0x4e01c80210106004c0739337019e1062009c005006a200401c808b001700e403f80d1034d001e37f87510172430a002c0650042020c01c80050026001c005806b0029006e0b49096802b015c4cf80708017014c0488419098e130c367856301e1001e00280530122016c03280210106001c244826b2526002c00a8563011100562c380148017008400d4007800a008400d80390042001406f8091001601940098a9d04a20b54a8d95df0106001c0118027148a09ac03880eb016a015a013c00500b6008404184c72792059c4084023a50e038407583748017011c3dd40078042546c18d40058072020c010806500f60014005807900b200b4a8d95df009601340238a45010a001c02f826b0896110c24583c3004603bc013939f062d012e01c8083004201ec005802d098e130c079803d00f2159c4d1848b272203ba002c0792a360144a878847098e57e436780052a4215d2002c03d289a0014221973904aa069a005c07b00f2016401680210072002c028804a80b3008440380592631012e0058047009a01e4244826b2786012ca8d8001000e0c5c29b82c10a8a16749ce8026801757e426180b101ea002a042c04d00a2094203dc0392bbe039c041815d004200b4a8d8085100e1fc404a8087083207a40009337098e14dc18b86cd27fa01ec06d4087800642242f49122810b00e4042804700a20232042c02101c6130a032c06500723b0c010951b010608e40f4844908a60f0c7408e6b1d2e0e8c74d4065889208e401080830072021420c8064810b1124227845307f21fac3f880fe805b00840418039188e00b4229844f1c820fd4042402d81060084294802d001a57e4086402d81060084294803d09d6515c36b86cb019600b42ca408581060084623850f2a36577c01c845308923b0c1e1808712f60212043c0212a3600e4761844908a60f0c041850f188e577c0069469010b0c5c0118e9a808b0324039946b188e011203bd05120a6031c7a640759c82041202fcfa323e20334900404b809203ec04382508003020c01c80850002202c02f8001100a018a000c04b01f20214000952d020202040768075010d010604080c0800f015cb8c800720a90006042944901ce01dc020804b007203e4045808d012a03b401380f300ea000498a84190aca122400785f4811b038c0454087809a159c26389930d9e03c2025c039010a021c03b80412892012c40580ef0117015c02ac0551edd012e042808701b2012a02fc0fd25fa017a025c0810b390106a8d804b134e11a402040898cbe25dc0528810810f38d49de8529010e032c2fa80be80ef020c03b80850072291426195f9004d01de042804d2a5a131c36785f5010602242ba807900ed022611c8076810b039c991808480ef00e40f440619ec242e406990ac80bf106403c806680b300f40334055a0aa07fc8824009a26e00247ba805500b1004e0298091108e01442b6856301ba197c367801302e202342e24059a25203348a5405580360024049401b8e0601ac260401580a6024432f85f50d9e1302009c05102e225c4b9a4009803600247ba80d3229500267ba803f003612b401b80810026002404480570072017a009c01b002a44dc02d91408013006c89b80df095a00dc004801300aa455489b858b007e02749dd8039101a1fd40308fc10205015606f8bbc8077201c00f4037807a01acb0c401b803600dc03580272ea60134a349256806f00dc00d8ead0076161488d83e90a52139406a8059263201dc0518055101d016675683e925f616342c280d5153a211c98c9263203241fc8c9904324ea432c0b5820104e201641d58192807748b400d931924ad00de00d8fb51fae1c0c2608703004e0134263401b80363ed47e380371fb601ac1f44037806e3f1c01d915300ef01ac301884700ed00ee7e387a300d64bec7c380371f9e211c7ad85cf01ae00ea01bc08b0bf600dc42380e9020d00de04585f31d5a03da00dd11b006e006c045c5291d5a043200dc01b0bf6022c08591368117211c0744037a236006c053925100d6211c045401b814e0444928951b23120bcca8d9189153a40442c6806b006e40ec1f49079184e006c93441119d5a041c08885f301ed04467568107021b009c07b804d098e1b3c36584d50b89041e08380568217016c071410580a602449de858501e1040601e952c8187416482980c320a102ae05580568153020401f805e801702a400540c18182002a07ec0fd0015023e047800a81ff57cc00540f781ee002a05ac0b50015033e067800a817702ec00540d981b2002a00ec01d001500de01b800a81f715dc00540f585ae002a079c5b7001503be1c4800a81db0bbc005406380c6002a002c0050015038e457800a81c33d0400540d59e5e002a068d7750015032e700800a817357d4005409dab86002a04bd2e100150256353800a81231a94005408d8c56002a041c62900150206345800a80f31a34005406b8b56002a034c8390015019e35c800a80bf1adc005405b8d62002a02ac6af0015014e355800a809319cc005403f8ce2002a01ec66f001500e631b800a80570f4c13f40278f4a002a010c6330015007e0f6800a801f1f6c1b1400b80ce02e4005800f0101002e05c814d0016007c02983b7004e594c01080390129002e05c802b00a601e4048800b0079009e05c805f0122))) (q (ReplayFast.packedGroup 5 0x18a004c23d046e08ec055955b0051001e2c2806b01be0044006950309d6197c36586d52dea043c3bf400580a6037c01787c30dae00449a585c50159000e00087f90006037c405880d0042020c01c8005000e0324219815d003600242f4879f224d00263cf908c800f0004402880d0042001c012400581be0084000880d000a0094402800785aa018a002c0010042020c01c80c9084200c2000c00100d60004002880701c500160008005004200e400380350016018400a8008801739049de85f501ed00260108083000a001c01a8c4700120c5c0008097006e01fc2b94009807200ca003c00700e6000403680ec800f00e4010800701ce3e72003c001007a00149984001807e000400480070072015caef80210106004c00f8017001e002a00fc05701be0574084858d28c20fca005c01300020024003803900ae01c400580179d3607e4704401380261fc400f40138076004c0108001000a00e402b8009002b02840fc8f6e802700840418007188e00041fd80090072015c00295df002a03940738012802b00bc36b8081047209a478385950a2621ea009c15d036e026c04c4001807e00840038081277a17d401c8e410b2a197c2a68001004200e404180e728be4cda000c0210072001c03a93bb0002020c03e8c4700ae0c5c02a816d009e00a2004c0070072015c0108083001251ac4bd8015002608dcaad80ae802b0084041800712f651ac01c804900a6556c04540138012201c0408067001f001c010808312f6005ca3588010072015c06f80710b0a02b4aad8727011e1ebc2348e152bba0d9a004c0070072015c0028021001201840388e810017014c048805b01061614056808f02e258cc02e4009800e008404180390012037c02240098042001c041807328ae0ff403490c1217a20ac85f40078082037c01c8057000a00840038009004a01bc0fa80c31e22010c00c80ba8013577c04180df02ba00e402b800710021fd400185e9220607d40059052800f037c00380052bbe008401c9085210e420c06380b31ebe1fd40648003060e42041fd802a800f001c00280210026003c01288010015001e00a80390042001402b8013001e009440095df0106037c0ae807703fe3de47b68f6b016e02f43fa80030f460e9ca0f896325f20f8c4b2885512ba4a2c2e886f90072015c0ff88010042008c169800715fa00243b485e28047251c04f8f6510b63d9a00ac021000a004c00780250c22440488180c70189003e06f8021010600e499b801108324ab411c800f0b0e014c048805b01060222007c0830072008406f9337083208e400892ad00621224064805301220c1c007858701e1) (q (ReplayFast.packedGroup 1 0x160108053000600e4041800500d602440038009015a540c274801d0106008404880530006001c03580390002001400480ad0b8a1b7436788050efe) (ReplayFast.packedGroup 0 0x3480a9008201ac0018001100a00840418005003213ac05c90c300c5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40113 : (runProg 6 (evenMask 217) (s40113,get4 s40113 0) p40113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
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
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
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
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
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
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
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
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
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
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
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
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h32 h40 h56 h63 h80 h103 h106 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s40113 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3092 124),Z6954,(R u1 Z3 1)⟩,⟨Z580,Z4132,(R Z7706 u40 40),Z580⟩,⟨Z1413,(R Z4941 u32 32),Z1413,Z1413⟩,⟨Z2231,Z5954,Z2231,Z2231⟩⟩,⟨⟨Z139,Z3432,(R (R Z7294 u16 16) u80 80),Z139⟩,⟨Z883,Z4316,Z883,Z883⟩,⟨(R u93 Z1580 93),Z5097,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2386 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z285,Z3672,(R (R Z7434 u16 16) u80 80),Z285⟩,⟨Z1019,(R (R Z4527 u32 32) u106 106),Z1019,Z1019⟩,⟨Z1838,(R Z5259 u32 32),Z1838,Z1838⟩,⟨(R u113 Z2550 113),Z6562,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z466,Z3884,Z7527,Z466⟩,⟨(R u24 Z1213 24),Z4799,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z1975,(R Z5466 u106 106),Z1975,Z1975⟩,⟨Z2787,Z6795,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u126 (R Z3205 u125 125) 126),Z7067,(R u65 Z29 65)⟩,⟨Z607,Z4156,Z7734,Z607⟩,⟨(R u124 Z1448 124),(R Z4972 u106 106),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2255,Z6018,Z2255,Z2255⟩⟩,⟨⟨Z172,Z3489,Z7330,Z172⟩,⟨Z930,Z4374,Z930,Z930⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5127 u32 32),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2460 u16 16) u40 40),(R (R Z6313 u16 16) u80 80),(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩⟩,⟨⟨Z302,Z3729,(R (R Z7452 u16 16) u80 80),Z302⟩,⟨(R u29 Z1056 29),(R Z4596 u106 106),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1857,Z5322,Z1857,Z1857⟩,⟨(R u49 Z2587 49),(R Z6618 u40 40),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z502,Z3998,(R Z7580 u40 40),Z502⟩,⟨Z1317,(R Z4827 u32 32),Z1317,Z1317⟩,⟨(R u103 Z2026 103),Z5527,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u56 (R Z2861 u40 40) 56),Z6830,(R u56 (R Z2861 u40 40) 56),(R u56 (R Z2861 u40 40) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3317,Z7157,(R u65 Z62 65)⟩,⟨(R Z692 u16 16),Z4207,Z7767,(R Z692 u16 16)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5007 u32 32),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2299 45),Z6086,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z188,Z3566,(R Z7376 u40 40),Z188⟩,⟨Z971,Z4403,Z971,Z971⟩,⟨(R Z1759 u106 106),Z5193,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2496 49),Z6378,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3764,(R (R Z7469 u16 16) u80 80),(R u103 Z342 103)⟩,⟨Z1139,Z4737,Z1139,Z1139⟩,⟨(R u45 Z1880 45),(R Z5364 u32 32),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2628,Z6698,Z2628,Z2628⟩⟩,⟨⟨Z531,Z4052,Z7602,Z531⟩,⟨Z1353,(R Z4854 u32 32),Z1353,Z1353⟩,⟨(R u109 Z2122 109),(R Z5599 u32 32),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u126 (R u124 Z2973 124) 126),Z6855,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3352,(R (R Z7200 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R Z749 u16 16),Z4235,(R Z7817 u40 40),(R Z749 u16 16)⟩,⟨(R u93 Z1528 93),Z5067,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2329,Z6154,Z2329,Z2329⟩⟩,⟨⟨Z261,Z3635,(R (R Z7404 u16 16) u80 80),Z261⟩,⟨(R u24 Z996 24),(R Z4471 u32 32),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1799,Z5225,Z1799,Z1799⟩,⟨(R u113 Z2517 113),Z6446,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3847,Z7490,(R Z401 u80 80)⟩,⟨Z1191,Z4769,Z1191,Z1191⟩,⟨(R Z1950 u40 40),Z5433,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2719 113),(R Z6771 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z557,Z4082,Z7629,Z557⟩,⟨Z1388,Z4911,Z1388,Z1388⟩,⟨Z2197,Z5674,Z2197,Z2197⟩,⟨(R u124 Z3035 124),(R (R Z6886 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z3096 124),Z6991,(R u1 Z11 1)⟩,⟨(R Z587 u16 16),Z4137,(R Z7711 u40 40),(R Z587 u16 16)⟩,⟨Z1427,Z4952,Z1427,Z1427⟩,⟨Z2238,(R (R Z5970 u16 16) u80 80),Z2238,Z2238⟩⟩,⟨⟨Z150,Z3451,(R (R (R Z7299 u16 16) u40 40) u80 80),Z150⟩,⟨Z906,(R Z4326 u32 32),Z906,Z906⟩,⟨(R u93 Z1591 93),Z5105,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2409 109),Z6258,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z289,Z3707,(R (R Z7438 u16 16) u80 80),Z289⟩,⟨Z1029,(R Z4533 u32 32),Z1029,Z1029⟩,⟨Z1845,Z5268,Z1845,Z1845⟩,⟨(R u113 Z2554 113),Z6574,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z475,Z3950,Z7547,Z475⟩,⟨(R (R u24 Z1222 24) u32 32),Z4804,(R (R u24 Z1222 24) u32 32),(R (R u24 Z1222 24) u32 32)⟩,⟨(R u103 Z2008 103),(R Z5489 u106 106),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u103 Z2829 103),Z6802,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u126 (R Z3209 u125 125) 126),(R (R Z7075 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z614 u80 80),Z4167,(R Z7741 u40 40),(R Z614 u80 80)⟩,⟨(R u124 Z1452 124),(R Z4980 u32 32),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2274 124),Z6034,(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨Z176,Z3496,Z7351,Z176⟩,⟨Z934,(R Z4380 u32 32),Z934,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5138 u32 32),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2469,(R (R Z6322 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨(R Z323 u39 39),Z3735,(R (R Z7456 u16 16) u80 80),(R Z323 u39 39)⟩,⟨(R u93 Z1077 93),Z4604,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1861,(R Z5333 u106 106),Z1861,Z1861⟩,⟨(R u49 Z2591 49),Z6638,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z509 u106 106),Z4010,Z7585,(R Z509 u106 106)⟩,⟨Z1326,Z4832,Z1326,Z1326⟩,⟨(R u103 Z2057 103),(R Z5536 u32 32),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u113 Z2928 113),Z6835,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3321,(R (R Z7173 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z696,(R Z4212 u32 32),Z7781,Z696⟩,⟨(R u93 Z1487 93),(R Z5022 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6102,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z192,Z3581,Z7382,Z192⟩,⟨Z983,(R Z4428 u32 32),Z983,Z983⟩,⟨(R Z1763 u106 106),Z5203,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2505 49),Z6394,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3773,(R (R Z7473 u16 16) u80 80),(R u103 Z346 103)⟩,⟨(R Z1144 u88 88),(R Z4744 u106 106),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1906 109),(R Z5375 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z2663 124),Z6718,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z542,Z4062,(R Z7611 u40 40),Z542⟩,⟨Z1357,(R Z4869 u106 106),Z1357,Z1357⟩,⟨Z2144,(R Z5610 u106 106),Z2144,Z2144⟩,⟨(R u126 (R u124 Z2985 124) 126),(R Z6860 u40 40),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3359,Z7216,(R u1 Z103 1)⟩,⟨(R Z772 u80 80),Z4265,Z7824,(R Z772 u80 80)⟩,⟨(R u93 Z1532 93),Z5076,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2334 45),(R (R Z6173 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z265,Z3642,(R (R Z7408 u16 16) u80 80),Z265⟩,⟨(R u24 Z1000 24),Z4478,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u103 Z1810 103),Z5230,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2522,Z6506,Z2522,Z2522⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3852,Z7497,(R (R Z405 u80 80) u88 88)⟩,⟨(R Z1195 u88 88),(R Z4773 u32 32),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1961,Z5438,Z1961,Z1961⟩,⟨(R u56 Z2737 56),(R (R Z6782 u16 16) u80 80),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z561,Z4088,Z7690,Z561⟩,⟨Z1396,Z4916,Z1396,Z1396⟩,⟨Z2209,(R Z5712 u32 32),Z2209,Z2209⟩,⟨(R u124 Z3080 124),Z6910,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3100 124),Z7017,(R u65 Z21 65)⟩,⟨Z593,Z4143,Z7716,Z593⟩,⟨Z1440,(R Z4959 u106 106),Z1440,Z1440⟩,⟨Z2242,Z5990,Z2242,Z2242⟩⟩,⟨⟨Z160,Z3456,(R (R Z7303 u16 16) u80 80),Z160⟩,⟨Z921,Z4334,Z921,Z921⟩,⟨(R Z1654 u88 88),Z5110,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u109 Z2421 109),Z6278,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z293,Z3715,(R (R Z7443 u16 16) u80 80),Z293⟩,⟨(R Z1036 u88 88),Z4555,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1849,Z5279,Z1849,Z1849⟩,⟨(R u113 Z2558 113),Z6590,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z479,Z3986,Z7551,Z479⟩,⟨(R u93 Z1286 93),Z4814,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2012 103),(R Z5514 u106 106),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u56 Z2842 56),(R Z6810 u40 40),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u63 (R Z3235 u61 61) 63),Z7088,(R u1 Z38 1)⟩,⟨Z618,Z4192,(R Z7747 u40 40),Z618⟩,⟨Z1456,Z4986,Z1456,Z1456⟩,⟨(R u124 Z2278 124),Z6050,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨Z180,Z3503,Z7358,Z180⟩,⟨Z958,Z4384,Z958,Z958⟩,⟨Z1729,(R Z5143 u32 32),Z1729,Z1729⟩,⟨Z2478,(R (R Z6338 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨Z331,Z3741,(R (R Z7460 u16 16) u80 80),Z331⟩,⟨Z1095,(R Z4654 u106 106),Z1095,Z1095⟩,⟨Z1865,Z5342,Z1865,Z1865⟩,⟨(R u113 Z2605 113),Z6654,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z513,(R Z4022 u106 106),Z7590,Z513⟩,⟨Z1333,Z4840,Z1333,Z1333⟩,⟨(R u103 Z2063 103),Z5545,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R Z2942 u125 125),(R Z6840 u40 40),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3326,(R (R Z7192 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R Z719 u80 80),Z4219,(R Z7798 u40 40),(R Z719 u80 80)⟩,⟨(R u93 Z1493 93),Z5042,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2317 109),Z6118,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3589,Z7391,(R u1 Z207 1)⟩,⟨Z988,Z4435,Z988,Z988⟩,⟨(R Z1786 u39 39),(R Z5211 u32 32),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2509 113),Z6414,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3799,(R (R Z7478 u16 16) u80 80),(R u24 Z356 24)⟩,⟨Z1148,Z4754,Z1148,Z1148⟩,⟨Z1930,Z5385,Z1930,Z1930⟩,⟨(R Z2677 u120 120),Z6751,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z546,Z4068,Z7616,Z546⟩,⟨Z1368,(R Z4884 u106 106),Z1368,Z1368⟩,⟨Z2156,(R Z5654 u32 32),Z2156,Z2156⟩,⟨(R u63 Z3011 63),Z6866,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3382,Z7241,(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4278,Z7829,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5083,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6194,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z270,Z3649,(R (R Z7413 u16 16) u80 80),Z270⟩,⟨Z1004,Z4495,Z1004,Z1004⟩,⟨Z1821,(R Z5240 u106 106),Z1821,Z1821⟩,⟨(R u49 Z2526 49),Z6534,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3861,Z7512,(R u65 Z441 65)⟩,⟨(R Z1199 u88 88),Z4778,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1966,Z5448,Z1966,Z1966⟩,⟨(R u126 Z2768 126),(R (R Z6786 u16 16) u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z565,Z4099,(R Z7697 u40 40),Z565⟩,⟨Z1404,Z4925,Z1404,Z1404⟩,⟨Z2215,(R (R Z5732 u32 32) u106 106),Z2215,Z2215⟩,⟨(R u124 Z3084 124),(R (R (R Z6938 u16 16) u40 40) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3104 124),Z7022,(R u65 Z25 65)⟩,⟨Z600,Z4150,Z7727,Z600⟩,⟨Z1444,Z4967,Z1444,Z1444⟩,⟨Z2247,Z6002,Z2247,Z2247⟩⟩,⟨⟨Z164,Z3463,Z7315,Z164⟩,⟨Z926,Z4348,Z926,Z926⟩,⟨(R (R Z1658 u80 80) u88 88),Z5118,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R Z2456 u40 40),(R (R Z6298 u16 16) u80 80),(R Z2456 u40 40),(R Z2456 u40 40)⟩⟩,⟨⟨Z297,Z3721,(R (R Z7447 u16 16) u80 80),Z297⟩,⟨(R Z1040 u88 88),(R Z4564 u106 106),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1853,(R Z5316 u32 32),Z1853,Z1853⟩,⟨(R u49 Z2577 49),(R Z6602 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z491,Z3992,Z7560,Z491⟩,⟨(R u93 Z1299 93),(R Z4819 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2022 103),Z5522,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u56 (R u24 Z2849 24) 56),Z6815,(R u56 (R u24 Z2849 24) 56),(R u56 (R u24 Z2849 24) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u126 (R u124 Z3302 124) 126),Z7136,(R u1 Z42 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4200,Z7756,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1460,(R Z5002 u32 32),Z1460,Z1460⟩,⟨(R u124 Z2288 124),(R Z6070 u40 40),(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨Z184,Z3540,(R Z7371 u40 40),Z184⟩,⟨Z967,(R Z4396 u106 106),Z967,Z967⟩,⟨Z1736,Z5159,Z1736,Z1736⟩,⟨(R Z2485 u80 80),Z6358,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u103 Z335 103),Z3760,(R (R (R Z7465 u16 16) u40 40) u80 80),(R u103 Z335 103)⟩,⟨(R u24 Z1111 24),Z4676,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1869,Z5353,Z1869,Z1869⟩,⟨(R u113 Z2615 113),Z6674,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z522,Z4031,(R Z7597 u40 40),Z522⟩,⟨Z1347,(R Z4849 u32 32),Z1347,Z1347⟩,⟨(R Z2082 u120 120),(R Z5587 u32 32),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z2969 u60 60) u62 62),(R Z6848 u40 40),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3335,(R (R Z7196 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z724,(R Z4228 u106 106),(R Z7807 u40 40),Z724⟩,⟨(R u29 Z1505 29),Z5061,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),(R Z6138 u40 40),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3613,(R (R Z7398 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z992,Z4450,Z992,Z992⟩,⟨(R Z1791 u39 39),Z5217,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2513 113),Z6430,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z383,Z3829,(R (R Z7485 u16 16) u80 80),Z383⟩,⟨Z1167,(R Z4761 u106 106),Z1167,Z1167⟩,⟨(R Z1946 u40 40),(R Z5424 u106 106),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2693 49),Z6758,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z551,(R Z4077 u32 32),Z7624,Z551⟩,⟨Z1380,Z4907,Z1380,Z1380⟩,⟨Z2160,Z5663,Z2160,Z2160⟩,⟨(R u124 Z3028 124),Z6873,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3417,Z7273,(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4295,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5092,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6210,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z281,Z3656,(R (R Z7417 u16 16) u80 80),Z281⟩,⟨(R u24 Z1008 24),(R Z4519 u32 32),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1828,Z5248,Z1828,Z1828⟩,⟨(R u49 Z2530 49),Z6546,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z455,Z3880,Z7520,Z455⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z4788 u32 32),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1971,(R (R Z5457 u32 32) u106 106),Z1971,Z1971⟩,⟨(R u126 Z2778 126),(R (R Z6790 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z573,Z4124,Z7702,Z573⟩,⟨Z1409,(R Z4930 u106 106),Z1409,Z1409⟩,⟨Z2223,(R Z5768 u106 106),Z2223,Z2223⟩,⟨(R u124 Z3088 124),(R (R Z6942 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3093 124),Z6962,(R u1 Z4 1)⟩,⟨Z581,Z4134,(R Z7707 u40 40),Z581⟩,⟨Z1415,Z4942,Z1415,Z1415⟩,⟨Z2235,Z5958,Z2235,Z2235⟩⟩,⟨⟨Z141,Z3433,(R (R Z7296 u16 16) u80 80),Z141⟩,⟨Z894,Z4318,Z894,Z894⟩,⟨(R u93 Z1581 93),Z5102,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6238,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z286,Z3674,(R (R Z7435 u16 16) u80 80),Z286⟩,⟨Z1023,(R (R Z4528 u32 32) u106 106),Z1023,Z1023⟩,⟨(R Z1839 u40 40),(R (R Z5261 u32 32) u106 106),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2551 113),Z6565,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z469,Z3885,Z7530,Z469⟩,⟨(R u56 (R u24 Z1214 24) 56),Z4800,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z1976,(R Z5474 u106 106),Z1976,Z1976⟩,⟨(R u63 (R u56 Z2789 56) 63),Z6796,(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u126 (R Z3206 u125 125) 126),(R (R Z7069 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z611,(R Z4162 u106 106),Z7736,Z611⟩,⟨(R u124 Z1449 124),Z4973,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2257,Z6022,Z2257,Z2257⟩⟩,⟨⟨Z173,Z3491,(R Z7345 u40 40),Z173⟩,⟨Z931,(R Z4377 u32 32),Z931,Z931⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5128,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2461 u16 16) u40 40),(R (R Z6314 u16 16) u80 80),(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩⟩,⟨⟨Z305,Z3730,(R (R (R Z7453 u16 16) u40 40) u80 80),Z305⟩,⟨Z1065,Z4599,Z1065,Z1065⟩,⟨Z1858,Z5328,Z1858,Z1858⟩,⟨(R u49 Z2588 49),(R Z6622 u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z506,(R Z4006 u32 32),Z7581,Z506⟩,⟨Z1321,Z4828,Z1321,Z1321⟩,⟨(R u103 Z2027 103),(R Z5532 u32 32),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u49 Z2895 49),(R Z6831 u40 40),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3318,Z7158,(R u65 Z63 65)⟩,⟨(R Z693 u16 16),Z4208,(R Z7769 u40 40),(R Z693 u16 16)⟩,⟨(R u93 Z1484 93),Z5012,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2302 45),Z6090,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z189,Z3572,Z7378,Z189⟩,⟨Z972,Z4422,Z972,Z972⟩,⟨(R Z1760 u106 106),(R Z5197 u32 32),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2497 49),Z6382,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z343,Z3765,(R (R Z7470 u16 16) u80 80),Z343⟩,⟨Z1140,Z4738,Z1140,Z1140⟩,⟨(R Z1894 u39 39),(R (R Z5366 u32 32) u106 106),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u56 Z2647 56),Z6706,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z536,Z4055,Z7603,Z536⟩,⟨Z1354,(R Z4861 u106 106),Z1354,Z1354⟩,⟨(R u109 Z2128 109),(R (R Z5601 u32 32) u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z2976 124),(R Z6856 u40 40),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3353,(R (R Z7201 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z750,Z4254,Z7818,Z750⟩,⟨(R u93 Z1529 93),Z5068,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2330 45),Z6158,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z262,Z3637,(R (R Z7405 u16 16) u80 80),Z262⟩,⟨Z997,(R Z4472 u32 32),Z997,Z997⟩,⟨Z1800,Z5226,Z1800,Z1800⟩,⟨(R u113 Z2518 113),Z6494,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3848,Z7492,(R Z402 u88 88)⟩,⟨Z1192,Z4770,Z1192,Z1192⟩,⟨Z1951,Z5434,Z1951,Z1951⟩,⟨(R u113 Z2720 113),Z6778,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z558,Z4083,Z7630,Z558⟩,⟨Z1391,Z4912,Z1391,Z1391⟩,⟨Z2198,(R Z5708 u32 32),Z2198,Z2198⟩,⟨Z3045,(R (R Z6902 u16 16) u80 80),Z3045,Z3045⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3097 124),Z6994,(R u1 Z18 1)⟩,⟨(R Z588 u16 16),Z4138,Z7713,(R Z588 u16 16)⟩,⟨(R Z1437 u60 60),Z4953,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2239,Z5974,Z2239,Z2239⟩⟩,⟨⟨Z156,Z3452,(R (R Z7300 u16 16) u80 80),Z156⟩,⟨Z907,(R Z4327 u32 32),Z907,Z907⟩,⟨(R u93 Z1593 93),Z5106,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6262 u40 40),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z290,Z3708,(R (R Z7439 u16 16) u80 80),Z290⟩,⟨Z1030,(R Z4534 u32 32),Z1030,Z1030⟩,⟨Z1846,(R Z5270 u106 106),Z1846,Z1846⟩,⟨(R u113 Z2555 113),Z6578,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z476,Z3980,Z7548,Z476⟩,⟨Z1254,(R Z4806 u106 106),Z1254,Z1254⟩,⟨(R u103 Z2009 103),(R Z5510 u32 32),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2832 103),Z6805,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨Z35,(R u63 Z3216 63),(R (R Z7077 u16 16) u80 80),Z35⟩,⟨Z615,Z4168,(R Z7742 u40 40),Z615⟩,⟨Z1453,Z4981,Z1453,Z1453⟩,⟨Z2275,Z6038,Z2275,Z2275⟩⟩,⟨⟨Z177,Z3498,Z7352,Z177⟩,⟨Z936,Z4381,Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5139 u32 32),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2472,(R (R Z6326 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z328,Z3737,(R (R Z7457 u16 16) u80 80),Z328⟩,⟨(R u93 Z1082 93),(R Z4650 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1862,Z5334,Z1862,Z1862⟩,⟨(R u113 Z2602 113),Z6646,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z510 u106 106),Z4012,Z7586,(R Z510 u106 106)⟩,⟨Z1327,Z4833,Z1327,Z1327⟩,⟨(R u103 Z2058 103),(R Z5537 u32 32),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u113 Z2933 113),Z6836,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3323,(R (R Z7188 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z714,Z4215,Z7788,Z714⟩,⟨(R u93 Z1489 93),Z5023,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2313 109),Z6106,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z193,Z3582,Z7383,Z193⟩,⟨Z984,Z4430,Z984,Z984⟩,⟨Z1765,Z5208,Z1765,Z1765⟩,⟨(R u113 Z2506 113),Z6398,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z347,Z3774,(R (R Z7474 u16 16) u80 80),Z347⟩,⟨(R Z1145 u88 88),Z4745,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5376,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 Z2668 124),(R (R Z6733 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z543,Z4064,Z7613,Z543⟩,⟨Z1358,Z4870,Z1358,Z1358⟩,⟨Z2150,(R Z5632 u106 106),Z2150,Z2150⟩,⟨(R u124 Z2987 124),(R Z6862 u40 40),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3373,Z7220,(R u1 Z104 1)⟩,⟨(R Z773 u80 80),(R Z4270 u32 32),Z7826,(R Z773 u80 80)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5077 u32 32),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2336 45),(R (R Z6174 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z266,Z3644,(R (R Z7409 u16 16) u80 80),Z266⟩,⟨(R u24 Z1001 24),(R Z4486 u106 106),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1815,Z5235,Z1815,Z1815⟩,⟨(R u49 Z2523 49),Z6510,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3854,Z7498,(R u1 Z408 1)⟩,⟨(R Z1196 u88 88),Z4774,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1962,(R Z5443 u32 32),Z1962,Z1962⟩,⟨(R u56 Z2746 56),(R (R Z6783 u16 16) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z562,(R Z4094 u106 106),Z7692,Z562⟩,⟨Z1400,Z4922,Z1400,Z1400⟩,⟨Z2210,(R (R Z5718 u32 32) u106 106),Z2210,Z2210⟩,⟨(R u124 Z3081 124),(R (R Z6932 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3101 124),Z7018,(R u65 Z22 65)⟩,⟨Z594,(R Z4145 u32 32),Z7717,Z594⟩,⟨Z1441,Z4960,Z1441,Z1441⟩,⟨Z2243,Z5994,Z2243,Z2243⟩⟩,⟨⟨Z161,Z3458,(R (R Z7304 u16 16) u80 80),Z161⟩,⟨Z922,Z4336,Z922,Z922⟩,⟨(R Z1655 u80 80),Z5115,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6282,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z294,Z3716,(R (R Z7444 u16 16) u80 80),Z294⟩,⟨(R Z1037 u88 88),Z4556,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1850,(R Z5293 u106 106),Z1850,Z1850⟩,⟨Z2574,Z6594,Z2574,Z2574⟩⟩,⟨⟨Z483,Z3988,Z7552,Z483⟩,⟨(R u93 Z1287 93),(R Z4815 u32 32),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2013 103),Z5515,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6811,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u63 (R Z3237 u61 61) 63),Z7094,(R u1 Z39 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4194,Z7749,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 Z1457 124),(R Z4991 u32 32),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u124 Z2285 124),Z6058,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨Z181,Z3505,Z7361,Z181⟩,⟨Z959,Z4386,Z959,Z959⟩,⟨Z1730,(R Z5150 u106 106),Z1730,Z1730⟩,⟨Z2482,(R (R Z6342 u16 16) u80 80),Z2482,Z2482⟩⟩,⟨⟨Z332,Z3756,(R (R (R Z7461 u16 16) u40 40) u80 80),Z332⟩,⟨(R u24 Z1096 24),(R Z4655 u106 106),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1866,(R Z5345 u106 106),Z1866,Z1866⟩,⟨(R u113 Z2612 113),Z6658,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z515,(R Z4024 u106 106),Z7592,Z515⟩,⟨Z1341,(R Z4842 u106 106),Z1341,Z1341⟩,⟨(R u103 Z2065 103),(R Z5552 u106 106),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2946,Z6841,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3327,(R (R Z7193 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R Z720 u80 80),Z4220,(R Z7800 u40 40),(R Z720 u80 80)⟩,⟨(R u93 Z1494 93),Z5058,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2318 109),Z6126,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3591,Z7392,(R u65 Z221 65)⟩,⟨Z989,Z4436,Z989,Z989⟩,⟨(R Z1787 u39 39),Z5212,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2510 113),(R Z6418 u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3800,(R (R Z7481 u16 16) u80 80),(R u24 Z359 24)⟩,⟨(R u24 Z1154 24),Z4755,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1931,Z5418,Z1931,Z1931⟩,⟨Z2681,Z6753,Z2681,Z2681⟩⟩,⟨⟨Z547,Z4070,Z7617,Z547⟩,⟨Z1369,Z4889,Z1369,Z1369⟩,⟨Z2157,(R (R Z5656 u32 32) u106 106),Z2157,Z2157⟩,⟨(R u63 Z3016 63),Z6867,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3384,Z7246,(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4280,Z7831,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1553,Z5088,Z1553,Z1553⟩,⟨(R u109 Z2359 109),Z6198,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z275,Z3651,(R (R Z7414 u16 16) u80 80),Z275⟩,⟨Z1005,(R Z4515 u32 32),Z1005,Z1005⟩,⟨Z1822,Z5241,Z1822,Z1822⟩,⟨(R u49 Z2527 49),(R Z6538 u40 40),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3866,Z7513,(R u65 Z446 65)⟩,⟨Z1200,Z4779,Z1200,Z1200⟩,⟨Z1967,Z5449,Z1967,Z1967⟩,⟨(R u126 Z2769 126),(R (R Z6787 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z567,Z4103,Z7698,Z567⟩,⟨Z1406,(R Z4926 u32 32),Z1406,Z1406⟩,⟨Z2217,(R (R Z5733 u32 32) u106 106),Z2217,Z2217⟩,⟨(R u124 Z3085 124),(R (R Z6939 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u126 Z3195 126),Z7027,(R u65 Z26 65)⟩,⟨Z601,Z4151,Z7729,Z601⟩,⟨Z1445,(R Z4968 u32 32),Z1445,Z1445⟩,⟨Z2249,Z6006,Z2249,Z2249⟩⟩,⟨⟨Z165,Z3465,Z7319,Z165⟩,⟨Z927,Z4351,Z927,Z927⟩,⟨Z1659,(R Z5120 u106 106),Z1659,Z1659⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z6306 u16 16) u80 80),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z298,Z3722,(R (R Z7448 u16 16) u80 80),Z298⟩,⟨(R Z1041 u88 88),Z4568,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1854,Z5317,Z1854,Z1854⟩,⟨(R u49 Z2578 49),(R Z6606 u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z496,Z3993,Z7563,Z496⟩,⟨Z1304,Z4820,Z1304,Z1304⟩,⟨(R u103 Z2023 103),Z5523,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6816,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u126 (R u124 Z3303 124) 126),Z7153,(R u1 Z43 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4202,Z7760,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1468 29),(R Z5003 u32 32),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2290 u106 106),Z6074,(R Z2290 u106 106),(R Z2290 u106 106)⟩⟩,⟨⟨Z185,Z3547,(R Z7372 u40 40),Z185⟩,⟨Z968,Z4397,Z968,Z968⟩,⟨Z1737,(R Z5172 u106 106),Z1737,Z1737⟩,⟨(R u49 Z2490 49),Z6362,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3761,(R (R (R Z7466 u16 16) u40 40) u80 80),(R u103 Z336 103)⟩,⟨Z1114,Z4733,Z1114,Z1114⟩,⟨Z1870,Z5357,Z1870,Z1870⟩,⟨(R u113 Z2616 113),Z6678,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z524,Z4032,Z7598,Z524⟩,⟨Z1348,(R Z4850 u32 32),Z1348,Z1348⟩,⟨Z2083,Z5588,Z2083,Z2083⟩,⟨(R Z2970 u60 60),Z6849,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3337,(R (R Z7197 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R Z746 u16 16),Z4231,(R Z7809 u40 40),(R Z746 u16 16)⟩,⟨(R u29 Z1506 29),(R Z5062 u32 32),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2324 109),Z6142,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3620,(R (R Z7400 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z993,Z4451,Z993,Z993⟩,⟨(R u103 Z1796 103),Z5222,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2514 113),Z6434,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z386,Z3830,(R (R Z7486 u16 16) u80 80),Z386⟩,⟨Z1174,Z4762,Z1174,Z1174⟩,⟨(R Z1947 u40 40),Z5426,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2708 113),Z6759,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z554,(R Z4078 u32 32),Z7626,Z554⟩,⟨Z1381,Z4908,Z1381,Z1381⟩,⟨Z2161,Z5666,Z2161,Z2161⟩,⟨(R u124 Z3029 124),Z6875,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3422,Z7275,(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4296,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1567 29),Z5093,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2382,Z6214,Z2382,Z2382⟩⟩,⟨⟨Z282,Z3665,(R (R Z7419 u16 16) u80 80),Z282⟩,⟨Z1009,(R Z4520 u32 32),Z1009,Z1009⟩,⟨Z1832,Z5249,Z1832,Z1832⟩,⟨(R u49 Z2531 49),Z6550,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z459,Z3881,Z7522,Z459⟩,⟨(R u24 Z1207 24),Z4789,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1972,(R Z5458 u32 32),Z1972,Z1972⟩,⟨Z2779,(R (R Z6791 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z574,Z4126,Z7703,Z574⟩,⟨Z1410,Z4931,Z1410,Z1410⟩,⟨Z2224,(R Z5796 u106 106),Z2224,Z2224⟩,⟨(R u124 Z3089 124),(R (R Z6944 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3094 124),Z6983,(R u1 Z8 1)⟩,⟨Z585,Z4135,(R Z7709 u40 40),Z585⟩,⟨Z1416,(R Z4945 u106 106),Z1416,Z1416⟩,⟨Z2236,Z5962,Z2236,Z2236⟩⟩,⟨⟨Z146,Z3434,(R (R Z7297 u16 16) u80 80),Z146⟩,⟨Z904,Z4320,Z904,Z904⟩,⟨(R u93 Z1582 93),Z5103,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2395 45),Z6242,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z287,Z3675,(R (R (R Z7436 u16 16) u40 40) u80 80),Z287⟩,⟨Z1024,(R Z4531 u32 32),Z1024,Z1024⟩,⟨(R Z1840 u40 40),(R Z5262 u32 32),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2552 113),Z6566,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z471,Z3886,Z7534,Z471⟩,⟨(R u56 (R u24 Z1217 24) 56),(R Z4802 u32 32),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u103 Z2004 103),Z5475,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u63 (R u56 Z2792 56) 63),Z6797,(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 (R Z3207 u125 125) 126),(R (R Z7073 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z612 u80 80),(R Z4163 u106 106),Z7738,(R Z612 u80 80)⟩,⟨Z1450,Z4974,Z1450,Z1450⟩,⟨Z2260,Z6026,Z2260,Z2260⟩⟩,⟨⟨Z174,Z3493,Z7346,Z174⟩,⟨Z932,(R Z4378 u32 32),Z932,Z932⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5131 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2466,(R (R (R Z6318 u16 16) u40 40) u80 80),Z2466,Z2466⟩⟩,⟨⟨Z308,Z3732,(R (R Z7454 u16 16) u80 80),Z308⟩,⟨(R u93 Z1070 93),Z4600,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1859,(R Z5329 u32 32),Z1859,Z1859⟩,⟨(R u49 Z2589 49),(R Z6626 u40 40),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4007 u32 32),Z7583,(R Z507 u106 106)⟩,⟨Z1322,Z4829,Z1322,Z1322⟩,⟨(R u103 Z2028 103),(R Z5533 u32 32),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u113 Z2921 113),Z6832,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3319,Z7163,(R u65 Z64 65)⟩,⟨(R Z694 u16 16),(R Z4210 u32 32),(R Z7770 u40 40),(R Z694 u16 16)⟩,⟨(R u93 Z1485 93),(R Z5014 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2303 45),Z6094,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z190,Z3574,Z7379,Z190⟩,⟨Z979,(R Z4425 u32 32),Z979,Z979⟩,⟨Z1761,Z5198,Z1761,Z1761⟩,⟨(R u49 Z2498 49),Z6386,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3767,(R (R Z7471 u16 16) u80 80),(R u103 Z344 103)⟩,⟨(R Z1142 u88 88),(R Z4740 u32 32),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5367 u32 32),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2652 u60 60),Z6710,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z539,Z4056,(R Z7605 u40 40),Z539⟩,⟨Z1355,Z4862,Z1355,Z1355⟩,⟨(R Z2133 u106 106),(R Z5602 u32 32),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u126 Z2979 126),(R Z6857 u40 40),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3355,Z7202,(R u1 Z101 1)⟩,⟨Z767,Z4256,Z7819,Z767⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5074,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2331 45),Z6166,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z263,Z3639,(R (R Z7406 u16 16) u80 80),Z263⟩,⟨Z998,Z4475,Z998,Z998⟩,⟨(R u103 Z1808 103),(R Z5228 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2519 113),Z6498,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3849,Z7494,(R (R Z403 u80 80) u88 88)⟩,⟨Z1193,Z4771,Z1193,Z1193⟩,⟨Z1956,(R Z5436 u106 106),Z1956,Z1956⟩,⟨(R Z2731 u125 125),(R (R Z6779 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z559,Z4084,Z7688,Z559⟩,⟨Z1394,(R Z4914 u106 106),Z1394,Z1394⟩,⟨Z2199,(R (R Z5710 u32 32) u106 106),Z2199,Z2199⟩,⟨(R Z3051 u127 127),Z6903,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3098 124),Z6996,(R u65 Z19 65)⟩,⟨(R Z590 u16 16),Z4140,Z7714,(R Z590 u16 16)⟩,⟨(R (R Z1438 u32 32) u60 60),(R Z4955 u32 32),(R (R Z1438 u32 32) u60 60),(R (R Z1438 u32 32) u60 60)⟩,⟨Z2240,Z5978,Z2240,Z2240⟩⟩,⟨⟨Z158,Z3454,(R (R Z7301 u16 16) u80 80),Z158⟩,⟨Z908,(R Z4328 u32 32),Z908,Z908⟩,⟨(R Z1604 u127 127),(R Z5108 u106 106),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2412 109),Z6266,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z291,Z3710,(R (R Z7440 u16 16) u80 80),Z291⟩,⟨Z1031,(R Z4535 u32 32),Z1031,Z1031⟩,⟨Z1847,Z5271,Z1847,Z1847⟩,⟨(R u113 Z2556 113),Z6582,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z477,Z3982,Z7549,Z477⟩,⟨(R u29 Z1255 29),Z4807,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2010 103),Z5511,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R (R Z2835 u120 120) u127 127),Z6807,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u63 (R Z3232 u61 61) 63),(R (R Z7078 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z616 u80 80),Z4170,(R Z7743 u40 40),(R Z616 u80 80)⟩,⟨(R u124 Z1454 124),(R Z4984 u106 106),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u124 Z2276 124),(R (R Z6042 u16 16) u80 80),(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨Z178,Z3500,(R Z7354 u40 40),Z178⟩,⟨Z941,Z4382,Z941,Z941⟩,⟨Z1712,(R (R Z5141 u32 32) u106 106),Z1712,Z1712⟩,⟨Z2473,(R (R Z6330 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨Z329,Z3738,(R (R Z7458 u16 16) u80 80),Z329⟩,⟨(R u93 Z1083 93),(R Z4651 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1863,Z5335,Z1863,Z1863⟩,⟨(R u113 Z2603 113),Z6649,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z511 u106 106),Z4014,Z7588,(R Z511 u106 106)⟩,⟨Z1328,(R Z4838 u32 32),Z1328,Z1328⟩,⟨(R u103 Z2060 103),Z5542,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u113 Z2934 113),Z6837,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3324,(R (R Z7189 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z715,Z4216,Z7790,Z715⟩,⟨(R u93 Z1490 93),(R Z5036 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z194,Z3585,Z7388,Z194⟩,⟨Z985,Z4431,Z985,Z985⟩,⟨Z1773,Z5209,Z1773,Z1773⟩,⟨(R u113 Z2507 113),Z6406,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z353,Z3793,(R (R Z7476 u16 16) u80 80),Z353⟩,⟨Z1146,Z4746,Z1146,Z1146⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5377,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 Z2669 124),(R (R Z6749 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z544,Z4065,Z7614,Z544⟩,⟨Z1359,Z4871,Z1359,Z1359⟩,⟨Z2151,(R Z5633 u106 106),Z2151,Z2151⟩,⟨(R u126 Z2990 126),Z6863,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3375,Z7225,(R u65 Z115 65)⟩,⟨(R Z774 u80 80),(R Z4272 u32 32),Z7827,(R Z774 u80 80)⟩,⟨(R u93 Z1534 93),Z5078,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2338 45),Z6178,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z267,Z3645,(R (R Z7410 u16 16) u80 80),Z267⟩,⟨(R u24 Z1002 24),(R Z4487 u106 106),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1818,(R Z5236 u32 32),Z1818,Z1818⟩,⟨(R u49 Z2524 49),Z6518,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3855,Z7499,(R u65 Z434 65)⟩,⟨(R Z1197 u88 88),Z4775,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1963,Z5444,Z1963,Z1963⟩,⟨(R u56 Z2750 56),(R (R Z6784 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z563,(R Z4095 u106 106),Z7693,Z563⟩,⟨Z1401,Z4923,Z1401,Z1401⟩,⟨Z2211,(R Z5719 u32 32),Z2211,Z2211⟩,⟨(R u124 Z3082 124),(R (R Z6936 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z3102 124),Z7019,(R u65 Z23 65)⟩,⟨Z595,(R Z4147 u32 32),Z7723,Z595⟩,⟨Z1442,Z4961,Z1442,Z1442⟩,⟨Z2244,(R Z5998 u40 40),Z2244,Z2244⟩⟩,⟨⟨Z162,Z3460,(R (R Z7305 u16 16) u80 80),Z162⟩,⟨Z923,(R Z4342 u106 106),Z923,Z923⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5116 u32 32),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2435,Z6290,Z2435,Z2435⟩⟩,⟨⟨Z295,Z3718,(R (R (R Z7445 u16 16) u40 40) u80 80),Z295⟩,⟨(R Z1038 u88 88),(R Z4562 u106 106),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1851,Z5313,Z1851,Z1851⟩,⟨Z2575,Z6597,Z2575,Z2575⟩⟩,⟨⟨Z486,Z3990,Z7556,Z486⟩,⟨(R u93 Z1292 93),Z4816,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2016 103),Z5516,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u56 Z2845 56),Z6813,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3264,Z7121,(R u1 Z40 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4196,Z7751,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u124 Z1458 124),(R Z4995 u106 106),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2286,Z6062,Z2286,Z2286⟩⟩,⟨⟨Z182,Z3506,Z7369,Z182⟩,⟨Z960,Z4388,Z960,Z960⟩,⟨Z1731,Z5152,Z1731,Z1731⟩,⟨(R Z2483 u80 80),(R (R Z6346 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u103 Z333 103),Z3758,(R (R (R Z7462 u16 16) u40 40) u80 80),(R u103 Z333 103)⟩,⟨(R u24 Z1107 24),(R Z4656 u106 106),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1867,Z5347,Z1867,Z1867⟩,⟨(R u113 Z2613 113),Z6662,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z518,Z4028,Z7593,Z518⟩,⟨Z1342,Z4843,Z1342,Z1342⟩,⟨Z2069,Z5553,Z2069,Z2069⟩,⟨(R (R Z2967 u60 60) u62 62),Z6843,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨Z87,Z3328,(R (R (R Z7194 u16 16) u40 40) u80 80),Z87⟩,⟨(R Z721 u80 80),(R Z4226 u106 106),(R Z7802 u40 40),(R Z721 u80 80)⟩,⟨(R u93 Z1496 93),Z5059,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2319 109),Z6130,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3595,Z7394,(R u65 Z226 65)⟩,⟨(R u24 Z990 24),(R Z4442 u106 106),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1788 u39 39),(R Z5215 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2511 113),Z6422,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3811,(R (R Z7482 u16 16) u80 80),(R u24 Z365 24)⟩,⟨(R u24 Z1155 24),Z4756,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1943,(R Z5420 u32 32),Z1943,Z1943⟩,⟨(R u49 Z2682 49),Z6754,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z548,Z4071,Z7622,Z548⟩,⟨Z1370,Z4904,Z1370,Z1370⟩,⟨Z2158,(R Z5657 u32 32),Z2158,Z2158⟩,⟨(R u63 Z3018 63),Z6868,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3385,Z7251,(R u65 Z125 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4288 u106 106),Z7834,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1564 29),Z5090,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6202 u40 40),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z276,Z3652,(R (R (R Z7415 u16 16) u40 40) u80 80),Z276⟩,⟨(R u24 Z1006 24),(R Z4516 u32 32),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1826,Z5242,Z1826,Z1826⟩,⟨(R u49 Z2528 49),Z6541,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3868,Z7515,(R u65 Z447 65)⟩,⟨(R u24 Z1202 24),Z4784,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1968,(R Z5454 u32 32),Z1968,Z1968⟩,⟨Z2770,(R (R Z6788 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z568,Z4122,Z7700,Z568⟩,⟨Z1407,Z4927,Z1407,Z1407⟩,⟨Z2219,(R Z5738 u32 32),Z2219,Z2219⟩,⟨(R u124 Z3086 124),(R (R Z6940 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u126 Z3196 126),Z7030,(R u65 Z27 65)⟩,⟨Z605,Z4152,Z7730,Z605⟩,⟨(R u124 Z1446 124),Z4969,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2251,Z6010,Z2251,Z2251⟩⟩,⟨⟨Z166,Z3467,(R Z7324 u40 40),Z166⟩,⟨Z928,Z4370,Z928,Z928⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5121,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2458 u16 16),(R (R Z6309 u16 16) u80 80),(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z299,Z3724,(R (R Z7450 u16 16) u80 80),Z299⟩,⟨Z1042,(R Z4594 u106 106),Z1042,Z1042⟩,⟨Z1855,Z5318,Z1855,Z1855⟩,⟨(R u49 Z2579 49),(R Z6610 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z497,Z3994,Z7578,Z497⟩,⟨Z1307,Z4821,Z1307,Z1307⟩,⟨(R u103 Z2024 103),(R Z5525 u106 106),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u56 (R u24 Z2855 24) 56),Z6817,(R u56 (R u24 Z2855 24) 56),(R u56 (R u24 Z2855 24) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u126 Z3306 126),Z7154,(R u1 Z44 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4203,Z7762,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1469 29),(R (R Z5005 u32 32) u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2297 45),Z6078,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z186,Z3563,(R Z7373 u40 40),Z186⟩,⟨Z969,Z4400,Z969,Z969⟩,⟨Z1751,(R Z5173 u106 106),Z1751,Z1751⟩,⟨(R u49 Z2492 49),Z6366,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z340,Z3762,(R (R (R Z7467 u16 16) u40 40) u80 80),Z340⟩,⟨Z1128,Z4734,Z1128,Z1128⟩,⟨Z1871,Z5358,Z1871,Z1871⟩,⟨(R u113 Z2617 113),Z6690,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z525,Z4050,Z7600,Z525⟩,⟨Z1349,(R (R Z4852 u32 32) u106 106),Z1349,Z1349⟩,⟨(R u45 Z2084 45),Z5593,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2971 u62 62),Z6850,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3339,(R (R Z7198 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R Z747 u16 16),Z4232,(R Z7814 u40 40),(R Z747 u16 16)⟩,⟨(R u29 Z1508 29),Z5063,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2326 109),Z6146,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z244,Z3632,(R (R Z7402 u16 16) u80 80),Z244⟩,⟨(R u24 Z994 24),(R Z4469 u32 32),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u103 Z1797 103),Z5223,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2515 113),Z6438,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z392,Z3842,(R (R Z7487 u16 16) u80 80),Z392⟩,⟨Z1187,Z4763,Z1187,Z1187⟩,⟨(R Z1948 u40 40),Z5431,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2713 113),Z6761,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z555,(R Z4079 u32 32),Z7627,Z555⟩,⟨Z1383,Z4909,Z1383,Z1383⟩,⟨Z2162,Z5667,Z2162,Z2162⟩,⟨(R u124 Z3033 124),Z6878,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3427,Z7277,(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4313,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5095 u106 106),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u45 Z2383 45),Z6218,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z283,Z3668,(R (R Z7421 u16 16) u80 80),Z283⟩,⟨Z1017,(R (R Z4525 u32 32) u106 106),Z1017,Z1017⟩,⟨Z1833,(R Z5251 u106 106),Z1833,Z1833⟩,⟨(R u49 Z2532 49),Z6554,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z460,Z3882,Z7524,Z460⟩,⟨(R u56 (R u24 Z1208 24) 56),Z4793,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z1973,(R Z5459 u32 32),Z1973,Z1973⟩,⟨(R u126 Z2780 126),(R (R Z6792 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z575,Z4128,Z7704,Z575⟩,⟨Z1411,Z4932,Z1411,Z1411⟩,⟨Z2229,(R Z5797 u106 106),Z2229,Z2229⟩,⟨(R u124 Z3090 124),(R (R Z6945 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z3095 124),Z6989,(R u1 Z9 1)⟩,⟨(R Z586 u16 16),Z4136,(R Z7710 u40 40),(R Z586 u16 16)⟩,⟨Z1421,Z4947,Z1421,Z1421⟩,⟨Z2237,Z5966,Z2237,Z2237⟩⟩,⟨⟨Z148,Z3439,(R (R Z7298 u16 16) u80 80),Z148⟩,⟨Z905,Z4322,Z905,Z905⟩,⟨(R u93 Z1590 93),(R Z5104 u32 32),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6254,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z288,Z3677,(R (R Z7437 u16 16) u80 80),Z288⟩,⟨Z1025,(R Z4532 u32 32),Z1025,Z1025⟩,⟨(R Z1843 u40 40),(R Z5263 u32 32),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2553 113),(R Z6570 u40 40),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z472,Z3922,Z7538,Z472⟩,⟨(R u56 (R u24 Z1220 24) 56),Z4803,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u103 Z2007 103),Z5476,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u63 (R u56 Z2796 56) 63),Z6801,(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 (R Z3208 u125 125) 126),(R (R (R Z7074 u16 16) u40 40) u80 80),(R u65 Z32 65)⟩,⟨(R Z613 u80 80),(R Z4164 u106 106),Z7740,(R Z613 u80 80)⟩,⟨Z1451,Z4979,Z1451,Z1451⟩,⟨(R Z2266 u60 60),Z6030,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z175,Z3495,Z7348,Z175⟩,⟨Z933,(R Z4379 u32 32),Z933,Z933⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5132,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2467,(R (R Z6321 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨Z321,Z3733,(R (R Z7455 u16 16) u80 80),Z321⟩,⟨(R u93 Z1076 93),Z4603,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1860,Z5330,Z1860,Z1860⟩,⟨(R u49 Z2590 49),Z6630,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z508 u106 106),(R Z4008 u32 32),Z7584,(R Z508 u106 106)⟩,⟨Z1323,(R Z4831 u106 106),Z1323,Z1323⟩,⟨(R u103 Z2029 103),(R (R Z5535 u32 32) u106 106),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2927 113),Z6834,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3320,Z7171,(R u65 Z65 65)⟩,⟨(R Z695 u16 16),(R Z4211 u32 32),Z7777,(R Z695 u16 16)⟩,⟨(R u93 Z1486 93),Z5015,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2306 45),Z6098,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z191,Z3575,Z7380,Z191⟩,⟨Z980,(R Z4427 u32 32),Z980,Z980⟩,⟨(R Z1762 u106 106),(R Z5201 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2499 49),Z6390,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3771,(R (R Z7472 u16 16) u80 80),(R u103 Z345 103)⟩,⟨(R Z1143 u88 88),Z4741,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1905 109),(R Z5368 u32 32),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2662 124),(R (R Z6716 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z541,Z4060,(R Z7610 u40 40),Z541⟩,⟨Z1356,Z4863,Z1356,Z1356⟩,⟨Z2138,(R Z5603 u32 32),Z2138,Z2138⟩,⟨(R u126 (R u124 Z2983 124) 126),(R Z6858 u40 40),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3357,Z7210,(R u1 Z102 1)⟩,⟨(R Z771 u80 80),Z4258,Z7822,(R Z771 u80 80)⟩,⟨(R u93 Z1531 93),Z5075,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2333 45),Z6170,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z264,Z3641,(R (R Z7407 u16 16) u80 80),Z264⟩,⟨Z999,Z4476,Z999,Z999⟩,⟨(R u103 Z1809 103),Z5229,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2521 113),(R Z6502 u40 40),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3850,Z7496,(R (R Z404 u80 80) u88 88)⟩,⟨Z1194,Z4772,Z1194,Z1194⟩,⟨Z1957,Z5437,Z1957,Z1957⟩,⟨Z2734,(R (R Z6780 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z560,Z4087,(R Z7689 u40 40),Z560⟩,⟨Z1395,Z4915,Z1395,Z1395⟩,⟨Z2205,(R Z5711 u32 32),Z2205,Z2205⟩,⟨(R u124 Z3079 124),(R Z6909 u40 40),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3099 124),(R Z7015 u40 40),(R u65 Z20 65)⟩,⟨(R Z591 u16 16),Z4142,Z7715,(R Z591 u16 16)⟩,⟨(R (R Z1439 u32 32) u60 60),Z4956,(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨Z2241,Z5986,Z2241,Z2241⟩⟩,⟨⟨Z159,Z3455,(R (R Z7302 u16 16) u80 80),Z159⟩,⟨Z920,Z4332,Z920,Z920⟩,⟨(R (R Z1653 u80 80) u88 88),Z5109,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6270,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z292,Z3712,(R (R Z7442 u16 16) u80 80),Z292⟩,⟨Z1035,(R Z4536 u32 32),Z1035,Z1035⟩,⟨Z1848,(R Z5278 u106 106),Z1848,Z1848⟩,⟨(R u113 Z2557 113),Z6586,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z478,Z3984,Z7550,Z478⟩,⟨(R u93 Z1281 93),Z4813,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2011 103),Z5512,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u56 Z2841 56),Z6808,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u63 (R Z3234 u61 61) 63),(R (R Z7080 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z617 u80 80),Z4171,(R Z7745 u40 40),(R Z617 u80 80)⟩,⟨(R u124 Z1455 124),Z4985,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2277,Z6046,Z2277,Z2277⟩⟩,⟨⟨Z179,Z3501,Z7357,Z179⟩,⟨Z957,Z4383,Z957,Z957⟩,⟨Z1723,(R Z5142 u32 32),Z1723,Z1723⟩,⟨Z2475,(R (R Z6334 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨(R u103 Z330 103),Z3739,(R (R Z7459 u16 16) u80 80),(R u103 Z330 103)⟩,⟨Z1091,(R Z4652 u106 106),Z1091,Z1091⟩,⟨Z1864,(R Z5341 u32 32),Z1864,Z1864⟩,⟨(R u113 Z2604 113),Z6650,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z512,Z4016,(R Z7589 u40 40),Z512⟩,⟨Z1330,Z4839,Z1330,Z1330⟩,⟨(R u103 Z2061 103),(R Z5544 u106 106),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u113 Z2939 113),Z6838,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3325,(R (R Z7191 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R Z718 u80 80),Z4218,Z7795,(R Z718 u80 80)⟩,⟨(R u93 Z1491 93),(R Z5037 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2315 109),Z6114,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3587,Z7389,(R u1 Z195 1)⟩,⟨Z986,Z4434,Z986,Z986⟩,⟨Z1774,Z5210,Z1774,Z1774⟩,⟨(R u113 Z2508 113),Z6410,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z354,Z3794,(R (R Z7477 u16 16) u80 80),Z354⟩,⟨(R Z1147 u88 88),Z4751,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1924,(R Z5383 u106 106),Z1924,Z1924⟩,⟨(R u124 Z2674 124),Z6750,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z545,Z4066,Z7615,Z545⟩,⟨Z1360,(R Z4883 u106 106),Z1360,Z1360⟩,⟨Z2152,(R Z5653 u32 32),Z2152,Z2152⟩,⟨Z2999,Z6864,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3378,Z7238,(R u65 Z116 65)⟩,⟨Z776,Z4276,Z7828,Z776⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5081 u106 106),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2357 109),Z6182,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z268,Z3647,(R (R Z7412 u16 16) u80 80),Z268⟩,⟨Z1003,Z4494,Z1003,Z1003⟩,⟨Z1820,Z5237,Z1820,Z1820⟩,⟨(R u49 Z2525 49),Z6526,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3856,Z7500,(R u65 Z440 65)⟩,⟨(R Z1198 u88 88),(R Z4777 u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1964,(R Z5447 u106 106),Z1964,Z1964⟩,⟨(R Z2759 u62 62),(R (R (R Z6785 u16 16) u40 40) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z564,(R Z4096 u106 106),Z7696,Z564⟩,⟨Z1403,Z4924,Z1403,Z1403⟩,⟨Z2212,(R Z5720 u32 32),Z2212,Z2212⟩,⟨(R u124 Z3083 124),(R (R Z6937 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3103 124),Z7021,(R u65 Z24 65)⟩,⟨Z599,(R Z4148 u32 32),Z7726,Z599⟩,⟨(R u124 Z1443 124),Z4966,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2246,Z6001,Z2246,Z2246⟩⟩,⟨⟨Z163,Z3462,(R (R Z7306 u16 16) u80 80),Z163⟩,⟨Z924,(R Z4344 u106 106),Z924,Z924⟩,⟨(R (R Z1657 u80 80) u88 88),Z5117,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2447,(R (R Z6294 u16 16) u80 80),Z2447,Z2447⟩⟩,⟨⟨Z296,Z3719,(R (R Z7446 u16 16) u80 80),Z296⟩,⟨Z1039,(R Z4563 u106 106),Z1039,Z1039⟩,⟨Z1852,Z5314,Z1852,Z1852⟩,⟨(R u49 Z2576 49),Z6598,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z488,Z3991,Z7557,Z488⟩,⟨(R u93 Z1293 93),Z4817,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2021 103),(R Z5521 u32 32),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6814,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u63 (R u56 Z3272 56) 63),Z7125,(R u1 Z41 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4198,Z7753,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 Z1459 124),Z4997,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u124 Z2287 124),Z6066,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨Z183,Z3524,(R Z7370 u40 40),Z183⟩,⟨Z962,(R Z4394 u106 106),Z962,Z962⟩,⟨Z1735,(R Z5158 u106 106),Z1735,Z1735⟩,⟨(R Z2484 u80 80),Z6350,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z334,Z3759,(R (R (R Z7463 u16 16) u40 40) u80 80),Z334⟩,⟨(R u24 Z1108 24),Z4675,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1868,(R Z5352 u32 32),Z1868,Z1868⟩,⟨(R u113 Z2614 113),Z6666,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z519,Z4030,Z7596,Z519⟩,⟨Z1343,Z4844,Z1343,Z1343⟩,⟨Z2074,(R Z5566 u106 106),Z2074,Z2074⟩,⟨(R (R Z2968 u60 60) u62 62),Z6847,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨Z88,Z3333,(R (R Z7195 u16 16) u80 80),Z88⟩,⟨Z722,(R Z4227 u106 106),(R Z7803 u40 40),Z722⟩,⟨(R (R u93 Z1499 93) u125 125),Z5060,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2321 109),Z6134,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3596,Z7396,(R u65 Z227 65)⟩,⟨Z991,Z4447,Z991,Z991⟩,⟨Z1789,Z5216,Z1789,Z1789⟩,⟨(R u113 Z2512 113),Z6426,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z380,Z3823,(R (R Z7484 u16 16) u80 80),Z380⟩,⟨(R u24 Z1158 24),(R Z4757 u32 32),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1945 u40 40),Z5422,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u49 Z2687 49),Z6755,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z550,Z4075,Z7623,Z550⟩,⟨Z1376,Z4906,Z1376,Z1376⟩,⟨Z2159,(R Z5658 u32 32),Z2159,Z2159⟩,⟨(R Z3023 u60 60),Z6869,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3413,(R Z7271 u40 40),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4294,Z7847,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1565 29),(R Z5091 u32 32),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2364 109),Z6206,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z277,Z3653,(R (R Z7416 u16 16) u80 80),Z277⟩,⟨(R u24 Z1007 24),(R Z4518 u32 32),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1827,(R Z5247 u32 32),Z1827,Z1827⟩,⟨(R u49 Z2529 49),Z6542,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3875,Z7519,(R u65 Z452 65)⟩,⟨(R u24 Z1204 24),Z4785,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1969,(R Z5455 u32 32),Z1969,Z1969⟩,⟨(R u126 Z2777 126),(R (R Z6789 u16 16) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z569,Z4123,Z7701,Z569⟩,⟨Z1408,Z4928,Z1408,Z1408⟩,⟨Z2220,(R Z5754 u106 106),Z2220,Z2220⟩,⟨(R u124 Z3087 124),(R (R Z6941 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u126 Z3198 126),(R (R Z7038 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z606,Z4155,(R Z7733 u40 40),Z606⟩,⟨Z1447,Z4970,Z1447,Z1447⟩,⟨Z2253,Z6014,Z2253,Z2253⟩⟩,⟨⟨Z167,Z3488,Z7325,Z167⟩,⟨Z929,Z4372,Z929,Z929⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5122,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2459 u16 16) u40 40),(R (R Z6310 u16 16) u80 80),(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩⟩,⟨⟨Z300,Z3726,(R (R Z7451 u16 16) u80 80),Z300⟩,⟨(R u29 Z1044 29),(R Z4595 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1856,Z5321,Z1856,Z1856⟩,⟨(R u49 Z2586 49),(R Z6614 u40 40),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z499,Z3996,Z7579,Z499⟩,⟨Z1316,Z4826,Z1316,Z1316⟩,⟨(R u103 Z2025 103),Z5526,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u56 (R u24 Z2858 24) 56),Z6829,(R u56 (R u24 Z2858 24) 56),(R u56 (R u24 Z2858 24) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 Z3309 124),Z7156,(R u1 Z45 1)⟩,⟨Z671,Z4206,Z7763,Z671⟩,⟨(R u29 Z1470 29),(R Z5006 u32 32),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2298 45),Z6082,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z187,Z3564,(R Z7375 u40 40),Z187⟩,⟨Z970,Z4402,Z970,Z970⟩,⟨Z1754,Z5178,Z1754,Z1754⟩,⟨(R u49 Z2494 49),Z6374,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3763,(R (R Z7468 u16 16) u80 80),(R u103 Z341 103)⟩,⟨Z1131,Z4735,Z1131,Z1131⟩,⟨(R u45 Z1879 45),(R Z5363 u32 32),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2626,Z6694,Z2626,Z2626⟩⟩,⟨⟨Z530,Z4051,Z7601,Z530⟩,⟨Z1350,(R Z4853 u32 32),Z1350,Z1350⟩,⟨(R u109 Z2121 109),(R Z5598 u32 32),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2972 u60 60) u62 62),Z6853,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3351,(R (R Z7199 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R Z748 u16 16),Z4234,(R Z7816 u40 40),(R Z748 u16 16)⟩,⟨(R u93 Z1527 93),(R Z5066 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6150,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z247,Z3633,(R (R (R Z7403 u16 16) u40 40) u80 80),Z247⟩,⟨(R u24 Z995 24),(R Z4470 u32 32),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u103 Z1798 103),(R Z5224 u32 32),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2516 113),Z6442,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3843,(R (R Z7488 u16 16) u80 80),(R (R Z400 u80 80) u88 88)⟩,⟨Z1190,Z4768,Z1190,Z1190⟩,⟨Z1949,(R Z5432 u32 32),Z1949,Z1949⟩,⟨(R u113 Z2714 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z556,(R Z4080 u32 32),Z7628,Z556⟩,⟨Z1386,(R Z4910 u32 32),Z1386,Z1386⟩,⟨Z2189,(R Z5673 u106 106),Z2189,Z2189⟩,⟨(R u124 Z3034 124),Z6882,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3430,Z7278,(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4314,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5096,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6230,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z284,Z3671,(R (R Z7422 u16 16) u80 80),Z284⟩,⟨Z1018,(R (R Z4526 u32 32) u106 106),Z1018,Z1018⟩,⟨Z1834,(R Z5258 u32 32),Z1834,Z1834⟩,⟨(R u113 Z2549 113),Z6558,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z465,Z3883,Z7526,Z465⟩,⟨(R u56 (R u24 Z1211 24) 56),Z4794,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z1974,Z5464,Z1974,Z1974⟩,⟨(R Z2783 u120 120),Z6793,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z579,Z4130,(R Z7705 u40 40),Z579⟩,⟨Z1412,Z4939,Z1412,Z1412⟩,⟨Z2230,Z5802,Z2230,Z2230⟩,⟨(R u124 Z3091 124),(R Z6951 u40 40),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40113 ok40113)
