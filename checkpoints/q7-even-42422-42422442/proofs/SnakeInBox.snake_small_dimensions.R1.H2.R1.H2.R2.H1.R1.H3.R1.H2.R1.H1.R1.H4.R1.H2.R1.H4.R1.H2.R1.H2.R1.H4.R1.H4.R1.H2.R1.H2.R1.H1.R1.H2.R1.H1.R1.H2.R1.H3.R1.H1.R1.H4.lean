import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s32133 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457321) (lf 9076626836764408348708) (lf 57349)) (node (lf 88253503491431971867082756) (lf 16913031292) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042054213) (lf 12080513076) (lf 55531042054213) (lf 55531042054213)) (node (lf 14832804045) (lf 1130522267014070342) (lf 14832804045) (lf 14832804045))) (node (node (lf 22541666164741) (lf 3391829) (lf 8781541992974418231352) (lf 22541666164741)) (node (lf 11142328850567594852390) (lf 774706002561171486) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8560262138234951729288) (lf 9298113886230101524552) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1892455) (lf 5534689829625983565832) (lf 1892455) (lf 1892455))) (node (node (lf 1543675923) (lf 954852741401444376) (lf 1062977069904658520) (lf 1543675923)) (node (lf 1499191) (lf 11543085096) (lf 1499191) (lf 1499191)) (node (lf 16309199059) (lf 1130533257969762312) (lf 16309199059) (lf 16309199059)) (node (lf 202317723713616) (lf 7674584201973245181964) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1677910025) (lf 12215148598) (lf 1677910025) (lf 1677910025)) (node (lf 1548467) (lf 8265060173910305767468) (lf 1548467) (lf 1548467)) (node (lf 48934106603545) (lf 747687708499165220) (lf 48934106603545) (lf 48934106603545)) (node (lf 139104664527037) (lf 9076626827968315326484) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1597579) (lf 3408183) (lf 9076689887159191650340) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 83570400231448) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670170696942895236) (lf 7896161326730020814902) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123710025179345) (lf 127557308735568) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1138699) (lf 3375457) (lf 1044943978355015748) (lf 1138699)) (node (lf 1581231) (lf 7527091324072197799966) (lf 1581231) (lf 1581231)) (node (lf 51132727140365) (lf 116561923440716) (lf 51132727140365) (lf 51132727140365)) (node (lf 15503777959) (lf 1153011673687425032) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516071190675) (lf 918823944785068062) (lf 1108019664321953908) (lf 99516071190675)) (node (lf 101717107859607) (lf 12214255656) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400518164) (lf 1130517865075179532) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727329169461) (lf 1071984264059142156) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 119307280507029) (lf 109964249645128) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362575925) (lf 8264952088618760306734) (lf 4362575925) (lf 4362575925)) (node (lf 119311441764505) (lf 828753601303609382) (lf 119311441764505) (lf 119311441764505)) (node (lf 3260675) (lf 1153040261795479572) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074084997) (lf 3473729) (lf 140753058955300) (lf 11074084997)) (node (lf 3154485291) (lf 7084369463003828371480) (lf 3154485291) (lf 3154485291)) (node (lf 40136939708425) (lf 7822338327135587500096) (lf 40136939708425) (lf 40136939708425)) (node (lf 106994141370981130044981282) (lf 140751985139800) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112711552835723) (lf 3408241) (lf 1153052359644790852) (lf 112711552835723)) (node (lf 33538930286629) (lf 900806794409476126) (lf 33538930286629) (lf 33538930286629)) (node (lf 8707854109071898083468) (lf 117661971955796) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930637) (lf 8781532959386884407304) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 47830836371475) (lf 112163272884264) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953558569) (lf 954875276826345512) (lf 35737953558569) (lf 35737953558569)) (node (lf 9002984002601856041108) (lf 138004279705614) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986667575) (lf 9076536752677232869390) (lf 7986667575) (lf 7986667575))) (node (node (lf 172045) (lf 13690830915) (lf 172045) (lf 172045)) (node (lf 1564735) (lf 9298077843139431333934) (lf 1564735) (lf 1564735)) (node (lf 680011) (lf 140748629696550) (lf 680011) (lf 680011)) (node (lf 3162383) (lf 8781478923887937257494) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764852231) (lf 3408201) (lf 1044949473899970598) (lf 4764852231)) (node (lf 11611234445) (lf 117657945423896) (lf 11611234445) (lf 11611234445)) (node (lf 128107668906183) (lf 1008911877164236864) (lf 128107668906183) (lf 128107668906183)) (node (lf 1876069) (lf 1108015261108060268) (lf 1876069) (lf 1876069))) (node (node (lf 11745222795) (lf 3391869) (lf 1153052359779008582) (lf 11745222795)) (node (lf 103916265447589) (lf 963857189192777758) (lf 103916265447589) (lf 103916265447589)) (node (lf 53331750412361) (lf 698139315229851656) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135037413527748780) (lf 140753058725896) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 100615985488019) (lf 11544059948) (lf 100615985488019) (lf 100615985488019)) (node (lf 94298575369917379513745432) (lf 7527055302971760164908) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 135804250415303) (lf 1130534358286712852) (lf 135804250415303) (lf 135804250415303)) (node (lf 206716105588792) (lf 1153056754067488782) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 4362330137) (lf 14227767363) (lf 4362330137) (lf 4362330137)) (node (lf 12953575609) (lf 8264961099116549947444) (lf 12953575609) (lf 12953575609)) (node (lf 1663131) (lf 140754334187576) (lf 1663131) (lf 1663131)) (node (lf 3473695) (lf 1153052356557783062) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522861) (lf 7969876235535350530084) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 7084261376612771282968) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 7822284278442500816950) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510338135) (lf 1130533262130511942) (lf 6510338135) (lf 6510338135))) (node (node (lf 9740205152082650513412) (lf 3359063) (lf 1044953873154506808) (lf 9740205152082650513412)) (node (lf 11745452199) (lf 774706004842872862) (lf 11745452199) (lf 11745452199)) (node (lf 5302231115) (lf 117661166649416) (lf 5302231115) (lf 5302231115)) (node (lf 7986798663) (lf 7674512142180183867400) (lf 7986798663) (lf 7986798663))) (node (node (lf 10109185075051545919507) (lf 1134996726496591896) (lf 140753059381336) (lf 10109185075051545919507)) (node (lf 65424767508503) (lf 1008901980485435432) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309182611) (lf 1130537656016338952) (lf 16309182611) (lf 16309182611)) (node (lf 7852679251) (lf 8781388846397831544844) (lf 7852679251) (lf 7852679251))) (node (node (lf 48929945346057) (lf 918839888039215168) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564851) (lf 7896161321232462676012) (lf 1564851) (lf 1564851)) (node (lf 48934106505241) (lf 1130517866685792292) (lf 48934106505241) (lf 48934106505241)) (node (lf 9445872513899808129212) (lf 1044942875622146068) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1089541) (lf 3522871) (lf 8781587017975575740452) (lf 1089541)) (node (lf 819750800901554310) (lf 7379481339386699038744) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98530627489893313900199942) (lf 117659958689846) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141302345441489) (lf 1130534362313244752) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 9597722763) (lf 3490145) (lf 1044949475913236548) (lf 9597722763)) (node (lf 3691421747) (lf 100066161770526) (lf 3691421747) (lf 3691421747)) (node (lf 100344237589254090412032012) (lf 123158993305676) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108541542600) (lf 1044926382142177288) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 117108257235077) (lf 954870333990141982) (lf 1153052362329145452) (lf 117108257235077)) (node (lf 135801968320663) (lf 954868679756480552) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470319301) (lf 1130533258238197772) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461525) (lf 1153052355886694412) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 101715094446217) (lf 13422362691) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094074925) (lf 7896026214343152943150) (lf 4094074925) (lf 4094074925)) (node (lf 123709622493385) (lf 1130517866820010022) (lf 123709622493385) (lf 123709622493385)) (node (lf 3449251) (lf 1153051256911921172) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 3178821) (lf 9076897052742051069988) (lf 13221601413)) (node (lf 11611234443) (lf 105563317338136) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852101) (lf 112163071557696) (lf 48933703852101) (lf 48933703852101)) (node (lf 1876163) (lf 130857454231662) (lf 1876163) (lf 1876163))) (node (node (lf 918828891447050372) (lf 3506545) (lf 1153035867104346182) (lf 918828891447050372)) (node (lf 64324987297813) (lf 9298077834343338311710) (lf 64324987297813) (lf 64324987297813)) (node (lf 61028331806735) (lf 138552693194836) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016382146554406048989228) (lf 1153030365385375752) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 84023517438318590189256710) (lf 1335336) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3825655849) (lf 138546787237928) (lf 3825655849) (lf 3825655849)) (node (lf 65426915254343) (lf 140754333843470) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805928259798) (lf 1044936278149627918) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 2080563215) (lf 123158389325902) (lf 2080563215) (lf 2080563215)) (node (lf 4228309039) (lf 7896161322331974303790) (lf 4228309039) (lf 4228309039)) (node (lf 1810643) (lf 936849887965347896) (lf 1810643) (lf 1810643)) (node (lf 3326223) (lf 8781541974282720559126) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9597689991) (lf 3440973) (lf 1062977066549215270) (lf 9597689991)) (node (lf 11611185293) (lf 819741997224230942) (lf 11611185293) (lf 11611185293)) (node (lf 128107132035269) (lf 12885819456) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564517) (lf 140754334613612) (lf 7852564517) (lf 7852564517))) (node (node (lf 783713206178758790) (lf 3506557) (lf 8781623070961850581072) (lf 783713206178758790)) (node (lf 134702591025317) (lf 9298167906335885885470) (lf 134702591025317) (lf 134702591025317)) (node (lf 62127843418185) (lf 1130494775062216712) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856700463) (lf 9076870015751124008968) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 118209782210711) (lf 95668451000366) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288703129) (lf 9297942734051098345516) (lf 106115288703129) (lf 106115288703129)) (node (lf 122609976533143) (lf 140754333892628) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056435) (lf 6125057704176870785044) (lf 2056435) (lf 2056435))) (node (node (lf 794689) (lf 14362894422) (lf 794689) (lf 794689)) (node (lf 17248559289) (lf 7896071253637961613364) (lf 17248559289) (lf 17248559289)) (node (lf 6510321741) (lf 127556503429188) (lf 6510321741) (lf 6510321741)) (node (lf 3244321) (lf 7674593222366639472676) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1335429) (lf 3506479) (lf 9002893903664964468772) (lf 1335429)) (node (lf 1026919682631049378) (lf 711652311524687896) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125908377215173) (lf 900819986267308086) (lf 125908377215173) (lf 125908377215173)) (node (lf 6376054815) (lf 1130537660177088582) (lf 6376054815) (lf 6376054815))) (node (node (lf 10268778631) (lf 3490135) (lf 1071984267011932216) (lf 10268778631)) (node (lf 11745419407) (lf 8264925058224903012382) (lf 11745419407) (lf 11745419407)) (node (lf 13758980235) (lf 13422690376) (lf 13758980235) (lf 13758980235)) (node (lf 16577798375) (lf 6789077433839769534472) (lf 16577798375) (lf 16577798375))) (node (node (lf 14161207443) (lf 10201096216) (lf 1153052360986968152) (lf 14161207443)) (node (lf 93696104703966975552176150) (lf 864790088797028392) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 46734814781461) (lf 140754333794312) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880275) (lf 8781478918390379118604) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759285257) (lf 1008911880586788928) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466539) (lf 117659287601196) (lf 1466539) (lf 1466539)) (node (lf 5973385289) (lf 1062939682415673380) (lf 5973385289) (lf 5973385289)) (node (lf 17249042624) (lf 1044943975133790228) (lf 17249042624) (lf 17249042624)))) (node (node (node (lf 4630585349) (lf 3440955) (lf 1044953871812329508) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 783709905562746904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575462789314) (lf 138550679928886) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1153045214564909264) (lf 127557845606488) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 13624270987) (lf 3195235) (lf 8781623064364780814404) (lf 13624270987)) (node (lf 12148170899) (lf 7822284265248361283614) (lf 12148170899) (lf 12148170899)) (node (lf 114912724033677) (lf 14227767374) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976939) (lf 7674674271766769500168) (lf 7449976939) (lf 7449976939))) (node (node (lf 954846693886673028) (lf 1134996726899245086) (lf 1153055660998295662) (lf 954846693886673028)) (node (lf 9076626847213796245654) (lf 12885426216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311307415701) (lf 698139315632504846) (lf 119311307415701) (lf 119311307415701)) (node (lf 1135041812513980628) (lf 6789140487533087719438) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 828746454143238280) (lf 112163272900684) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8389107757) (lf 7896071250339426730030) (lf 8389107757) (lf 8389107757)) (node (lf 1008925627905638600) (lf 138004279902246) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3178761) (lf 7231862349700968775702) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7231862348606289805445) (lf 3342661) (lf 8707691956389057855526) (lf 7231862348606289805445)) (node (lf 15771984011) (lf 112160387203096) (lf 15771984011) (lf 15771984011)) (node (lf 12101460473106039095364) (lf 7896161332227578953792) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1892547) (lf 138005219967094) (lf 1892547) (lf 1892547))) (node (node (lf 43433863536651) (lf 3408249) (lf 1153040265150922822) (lf 43433863536651)) (node (lf 93091568007182266614972436) (lf 86868935426078) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 100949364581849158054887438) (lf 14362214486) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 139104127590605) (lf 1044953869933281288) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 100615582834835) (lf 918841537910636588) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362543157) (lf 14227767336) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038939215151174) (lf 1130512368053829652) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135805122822326) (lf 8781587005880947834894) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 855771350710796430) (lf 1335374) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575599) (lf 9298122879135705120814) (lf 12953575599) (lf 12953575599)) (node (lf 1827027) (lf 127555698122808) (lf 1827027) (lf 1827027)) (node (lf 3162391) (lf 8781623039076013375510) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10134610055) (lf 3359055) (lf 9076861025044543668262) (lf 10134610055)) (node (lf 15906218125) (lf 86866653413406) (lf 15906218125) (lf 15906218125)) (node (lf 128106595131529) (lf 918844282663174216) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241477) (lf 140754334629998) (lf 15638241477) (lf 15638241477))) (node (node (lf 14026924169) (lf 878288798956634136) (lf 1099005866386817104) (lf 14026924169)) (node (lf 134702859460757) (lf 138549069316126) (lf 134702859460757) (lf 134702859460757)) (node (lf 12396716473473078771784) (lf 1130512367248523272) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 131407344877742) (lf 8707502790911056789516) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7896026202252887867526) (lf 11677491246) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105565532881048) (lf 100067101294636) (lf 105565532881048) (lf 105565532881048)) (node (lf 9076798002144061571222) (lf 891797948437413910) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020088513050675347516) (lf 7969732111551181389844) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1351843) (lf 15033720928) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 900818886755680308) (lf 614467) (lf 614467)) (node (lf 8389369941) (lf 1130534361507938372) (lf 8389369941) (lf 8389369941)) (node (lf 3326245) (lf 1153012775078117412) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335431) (lf 3473717) (lf 1044943976207532068) (lf 1335431)) (node (lf 30239724216359) (lf 819738698689347608) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377182341) (lf 112162400469046) (lf 125908377182341) (lf 125908377182341)) (node (lf 14967038111) (lf 140750777180230) (lf 14967038111) (lf 14967038111))) (node (node (lf 13490004101) (lf 3440987) (lf 9076861034940148318264) (lf 13490004101)) (node (lf 16040452239) (lf 810734799580200990) (lf 16040452239) (lf 16040452239)) (node (lf 44535388921869) (lf 1135019264605536332) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911047) (lf 7674584199774221926408) (lf 16040911047) (lf 16040911047))) (node (node (lf 3556974613) (lf 783715955963707422) (lf 140753327947884) (lf 3556974613)) (node (lf 135802102669491) (lf 12080021544) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400632900) (lf 882790748511567884) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566579) (lf 1044949472155140108) (lf 8389566579) (lf 8389566579))) (node (node (lf 5973155865) (lf 12885450816) (lf 5973155865) (lf 5973155865)) (node (lf 2056363) (lf 1135001672419770412) (lf 2056363) (lf 2056363)) (node (lf 5973286937) (lf 1107975678689460260) (lf 5973286937) (lf 5973286937)) (node (lf 3162371) (lf 8781587009179482718228) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 1062977066414997540) (lf 4630683653)) (node (lf 31338833158153) (lf 7379508360984463310872) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035945575395639430) (lf 8265042170506912530496) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 827459) (lf 1130534362850115672) (lf 827459) (lf 827459))) (node (node (lf 5167751181) (lf 3309933) (lf 1108013064836268100) (lf 5167751181)) (node (lf 16308920467) (lf 9298023791147809767454) (lf 16308920467) (lf 16308920467)) (node (lf 8117504253868195217548) (lf 15033172046) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943787) (lf 9076626821371245559816) (lf 16040943787) (lf 16040943787))) (node (node (lf 954862087250813060) (lf 13087522846) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 35737953558581) (lf 109958679560232) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704470204565) (lf 891797947900542990) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041811574325428) (lf 7969732108252646506510) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 972878684850651272) (lf 112161125695564) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12685058221) (lf 900815588220796974) (lf 12685058221) (lf 12685058221)) (node (lf 1008925627771322520) (lf 1098969578946330662) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3293449) (lf 1044925283570057238) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617319431) (lf 3260743) (lf 1044942876830105638) (lf 2617319431)) (node (lf 11068316684945203691532) (lf 83570400542744) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 110514274869385) (lf 116561118134336) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925283) (lf 1071986464089030764) (lf 1925283) (lf 1925283))) (node (node (lf 9961593097067773902854) (lf 3539321) (lf 140753059233862) (lf 9961593097067773902854)) (node (lf 134702591025331) (lf 954849989938020382) (lf 134702591025331) (lf 134702591025331)) (node (lf 1712209) (lf 138553498501216) (lf 1712209) (lf 1712209)) (node (lf 1135037413930598572) (lf 1062977064535949320) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 118208171548823) (lf 1008913530458210348) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953443865) (lf 15033172008) (lf 35737953443865) (lf 35737953443865)) (node (lf 119311441748167) (lf 138004279754772) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986683961) (lf 1108013061212389390) (lf 7986683961) (lf 7986683961))) (node (node (lf 8191210140077751713934) (lf 1008922877850550356) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 1135002771931398190) (lf 12819226783) (lf 12819226783)) (node (lf 1728715) (lf 1071957876786708536) (lf 1728715) (lf 1728715)) (node (lf 3522845) (lf 1108013061749260310) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355901063) (lf 3539279) (lf 1153056755678101542) (lf 13355901063)) (node (lf 25841409253391) (lf 10603528222) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107668906121) (lf 109958679609416) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676901) (lf 140754334695542) (lf 15906676901) (lf 15906676901))) (node (node (lf 1712269) (lf 864780748853870616) (lf 9076861048134287851600) (lf 1712269)) (node (lf 9002857885867424759956) (lf 963864884028997672) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206729) (lf 1130522262853320712) (lf 15101206729) (lf 15101206729)) (node (lf 131407344877742) (lf 6125057699778824273932) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1677910037) (lf 954870335466537012) (lf 1677910037) (lf 1677910037)) (node (lf 516139) (lf 864785693971841068) (lf 516139) (lf 516139)) (node (lf 1777753) (lf 1062934734277804054) (lf 1777753) (lf 1777753)) (node (lf 141304224719085) (lf 7969822183543728963604) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1351717) (lf 1335408) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 116560312827956) (lf 1663171) (lf 1663171)) (node (lf 1024093) (lf 140750642962500) (lf 1024093) (lf 1024093)) (node (lf 3260711) (lf 7969822192339821985828) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 90117) (lf 3391789) (lf 1153022670682914852) (lf 90117)) (node (lf 88255274378863047984037892) (lf 711652306692849688) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115943860034904130) (lf 138550545711156) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16980353237) (lf 127556637646918) (lf 16980353237) (lf 16980353237))) (node (node (lf 40134926082057) (lf 3424597) (lf 1044949475107930168) (lf 40134926082057)) (node (lf 11142328842320922066958) (lf 7822194193255813709854) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8560262142083443769480) (lf 116561655005256) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7986864231) (lf 6789068426640514777096) (lf 7986864231) (lf 7986864231))) (node (node (lf 5570207763) (lf 954870333587488792) (lf 1071984269159415896) (lf 5570207763)) (node (lf 31339772796967) (lf 900815587817930792) (lf 31339772796967) (lf 31339772796967)) (node (lf 14295916691) (lf 1071941932593037320) (lf 14295916691) (lf 14295916691)) (node (lf 202317723697232) (lf 7969732107153134878732) (lf 202317723697232) (lf 202317723697232))) (node (node (lf 3825410071) (lf 12214362166) (lf 3825410071) (lf 3825410071)) (node (lf 1548459) (lf 112161729380396) (lf 1548459) (lf 1548459)) (node (lf 53332287348809) (lf 828752501791981604) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445872513900345131228) (lf 1153022669609173012) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1335443) (lf 3424567) (lf 7969930278730879074340) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 10200875032) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172895966150788) (lf 116560447045686) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 141302345490649) (lf 138004280246352) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1006739467) (lf 3408225) (lf 8707755023276515573828) (lf 1006739467)) (node (lf 1581229) (lf 7896026205547059920926) (lf 1581229) (lf 1581229)) (node (lf 59928820162573) (lf 117661435084876) (lf 59928820162573) (lf 59928820162573)) (node (lf 9076870068535266164902) (lf 6789149491433807593480) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117108257235091) (lf 89620801503262) (lf 140753864818804) (lf 117108257235091)) (node (lf 135802102669479) (lf 900825483422728232) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307530437) (lf 127553751842828) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664576213) (lf 140753058758668) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 101715094462601) (lf 109964249923656) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362575917) (lf 98967723868206) (lf 4362575917) (lf 4362575917)) (node (lf 123709622509769) (lf 1130504672680280102) (lf 123709622509769) (lf 123709622509769)) (node (lf 3293443) (lf 1071984264596013076) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221568645) (lf 3506497) (lf 9076861023945032040484) (lf 13221568645)) (node (lf 3154468875) (lf 100065759117336) (lf 3154468875) (lf 3154468875)) (node (lf 48933703852103) (lf 7896125303430559924288) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892581) (lf 140754334449752) (lf 1892581) (lf 1892581))) (node (node (lf 11610988677) (lf 3441009) (lf 1044949476047454278) (lf 11610988677)) (node (lf 31339638464533) (lf 109961766567966) (lf 31339638464533) (lf 31339638464533)) (node (lf 61028331806791) (lf 123159530176596) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727060930605) (lf 1044943974328483848) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 47832446984211) (lf 10939383848) (lf 47832446984211) (lf 47832446984211)) (node (lf 35737953558553) (lf 1135019264605519912) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002017000365523092) (lf 1062934733740933134) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13798700558169410289718) (lf 7674593210272011567118) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 4093812749) (lf 13691805772) (lf 4093812749) (lf 4093812749)) (node (lf 4362592311) (lf 112161863598126) (lf 4362592311) (lf 4362592311)) (node (lf 1007691) (lf 140754334040102) (lf 1007691) (lf 1007691)) (node (lf 3211535) (lf 1044942875756363798) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2617434119) (lf 3424585) (lf 8781587019075087368230) (lf 2617434119)) (node (lf 15906218155) (lf 123155503644696) (lf 15906218155) (lf 15906218155)) (node (lf 119310502125705) (lf 9298167925027583557696) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852630117) (lf 1108015258960576620) (lf 7852630117) (lf 7852630117))) (node (node (lf 10671480967) (lf 3416479) (lf 1153055658313941062) (lf 10671480967)) (node (lf 103916265447573) (lf 9298122870339612098590) (lf 103916265447573) (lf 103916265447573)) (node (lf 62127843434569) (lf 698140414741495816) (lf 62127843434569) (lf 62127843434569)) (node (lf 1957999) (lf 8781713103371979554824) (lf 1957999) (lf 1957999))) (node (node (lf 118208171532435) (lf 11543273516) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288719541) (lf 783720898397323308) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441649815) (lf 1098963531162615828) (lf 119311441649815) (lf 119311441649815)) (node (lf 206715971371064) (lf 6051207677487115059220) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 6510092319) (lf 14228676692) (lf 6510092319) (lf 6510092319)) (node (lf 17248559295) (lf 100067638165556) (lf 17248559295) (lf 17248559295)) (node (lf 9224371956932425629850) (lf 1130512371275055172) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3490079) (lf 1153056754604359702) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1106053) (lf 3359023) (lf 1044942876695887908) (lf 1106053)) (node (lf 125906229502117) (lf 7526983234382605828120) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 8265006136212335362102) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510338127) (lf 1071965573368102982) (lf 6510338127) (lf 6510338127))) (node (node (lf 79791760605869319544422404) (lf 3408215) (lf 8781623057767711047736) (lf 79791760605869319544422404)) (node (lf 11745452175) (lf 9297933719155262193694) (lf 11745452175) (lf 11745452175)) (node (lf 7181295691) (lf 9298167929425630068808) (lf 7181295691) (lf 7181295691)) (node (lf 7986798631) (lf 7969660047360073564168) (lf 7986798631) (lf 7986798631))) (node (node (lf 10134659219) (lf 1134990677303123992) (lf 8781713147352444665944) (lf 10134659219)) (node (lf 65424633159703) (lf 1135002771930857512) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929188018558074372242) (lf 1107970729612066824) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896691) (lf 9076536751577721241612) (lf 16577896691) (lf 16577896691))) (node (node (lf 1677893641) (lf 105564055650368) (lf 1677893641) (lf 1677893641)) (node (lf 1564843) (lf 954857686519414828) (lf 1564843) (lf 1564843)) (node (lf 5973401625) (lf 972867689868099620) (lf 5973401625) (lf 5973401625)) (node (lf 9335178535360133824700) (lf 8781532965983954173972) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 872488965) (lf 3277113) (lf 9002947946860493013028) (lf 872488965)) (node (lf 1035927981531652258) (lf 783709903281045528) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 98531217785703672605851654) (lf 123157516910646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1013431976714764496) (lf 1130537660848177232) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 11476770955) (lf 3514795) (lf 8781587035567761784900) (lf 11476770955)) (node (lf 3691405331) (lf 7379562407478526738462) (lf 3691405331) (lf 3691405331)) (node (lf 100344827939109294114947084) (lf 13691125836) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108541542600) (lf 8781397851398063046664) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 117110136316053) (lf 1008895937332641822) (lf 9076897092324469669996) (lf 117110136316053)) (node (lf 7010591510958326464662) (lf 963875879145439272) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007239381) (lf 1130534357749841932) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104664461493) (lf 6051198666989325418510) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 119307280490633) (lf 13423370312) (lf 119307280490633) (lf 119307280490633)) (node (lf 499765) (lf 100067235512366) (lf 499765) (lf 499765)) (node (lf 123709622493337) (lf 972868789379727398) (lf 123709622493337) (lf 123709622493337)) (node (lf 3482023) (lf 1153052356423565332) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 3195205) (lf 7674674288259443916838) (lf 11074183301)) (node (lf 15772000427) (lf 900803493592891416) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 1008911876090347584) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876131) (lf 138004683096174) (lf 1876131) (lf 1876131))) (node (node (lf 1171471) (lf 3539313) (lf 1044953874094030918) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 112160789856286) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 61028197523471) (lf 9298167937122211463254) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127639757) (lf 1044949471886704648) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 84023517546404981246148614) (lf 1597480) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655833) (lf 639016) (lf 3825655833) (lf 3825655833)) (node (lf 48934106488855) (lf 698140415546802196) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805928259766) (lf 1044942875219492878) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 34636696838159) (lf 13087146062) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228309023) (lf 8265096203806836424750) (lf 4228309023) (lf 4228309023)) (node (lf 1810635) (lf 1130517868027969592) (lf 1810635) (lf 1810635)) (node (lf 3424531) (lf 1044949472826228758) (lf 3424531) (lf 3424531)))) (node (node (node (lf 10134560903) (lf 3457357) (lf 1071984265803972646) (lf 10134560903)) (node (lf 15906218149) (lf 864777994169024542) (lf 15906218149) (lf 15906218149)) (node (lf 114912455598217) (lf 138551351017536) (lf 114912455598217) (lf 114912455598217)) (node (lf 6778560549) (lf 1130537662861443182) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722761) (lf 3539325) (lf 1153040265822011472) (lf 9597722761)) (node (lf 134702591025301) (lf 123155906297886) (lf 134702591025301) (lf 134702591025301)) (node (lf 62128917192781) (lf 828747552714588168) (lf 62128917192781) (lf 62128917192781)) (node (lf 61030076637231) (lf 1153052355618258952) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 6715326495144419672198) (lf 107214061289518) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105565532897460) (lf 95669054717996) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804116066455) (lf 747682760361295894) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056427) (lf 7231862348601457147924) (lf 2056427) (lf 2056427))) (node (node (lf 1297089473536049176) (lf 123156241973344) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1153027620231151800) (lf 8265006135112823734324) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8389402717) (lf 138004280148036) (lf 8389402717) (lf 8389402717)) (node (lf 3178789) (lf 7969741127546529169444) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3522863) (lf 9076680879959936892964) (lf 1597573)) (node (lf 1026915284114751620) (lf 86871619387416) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111478853765) (lf 7896107283534492270646) (lf 117111478853765) (lf 117111478853765)) (node (lf 6375989279) (lf 1107994370387132486) (lf 6375989279) (lf 6375989279))) (node (node (lf 13490004103) (lf 3277145) (lf 1099005864776204344) (lf 13490004103)) (node (lf 16040452263) (lf 783713204097630238) (lf 16040452263) (lf 16040452263)) (node (lf 15772246155) (lf 138551887888456) (lf 15772246155) (lf 15772246155)) (node (lf 15638257863) (lf 7969669054559328321544) (lf 15638257863) (lf 15638257863))) (node (node (lf 7748434236364146507923) (lf 13087473688) (lf 1071986469256413292) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 954862082686615592) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327403610181) (lf 1130484879725854732) (lf 64327403610181) (lf 64327403610181)) (node (lf 16309182643) (lf 1044942875085275148) (lf 16309182643) (lf 16309182643))) (node (node (lf 48929945329673) (lf 1008913531800387648) (lf 48929945329673) (lf 48929945329673)) (node (lf 1466523) (lf 1008900882047959084) (lf 1466523) (lf 1466523)) (node (lf 5973385241) (lf 1130533259848810532) (lf 5973385241) (lf 5973385241)) (node (lf 141304157438144) (lf 8781541973183208931348) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1409392645) (lf 3473723) (lf 8781623046772594769956) (lf 1409392645)) (node (lf 31338833174565) (lf 95667712540696) (lf 31338833174565) (lf 31338833174565)) (node (lf 963880284776317062) (lf 7527172407557188288576) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1153045214430691536) (lf 138004280311896) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 7453250302387237781643) (lf 3309923) (lf 1062977068562481220) (lf 7453250302387237781643)) (node (lf 16308936883) (lf 7896071241543333707806) (lf 16308936883) (lf 16308936883)) (node (lf 130306960629957) (lf 117655261069390) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960235) (lf 7969822176946659196936) (lf 16040960235) (lf 16040960235))) (node (node (lf 954862087250813074) (lf 10603487262) (lf 1153056760509939822) (lf 954862087250813074)) (node (lf 9076653869361651826838) (lf 918844280247222312) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704738771093) (lf 698140415144149006) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041812513980596) (lf 7231862345302922264590) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 972861642219094152) (lf 954875276826345507) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1024061) (lf 8265006131814288850990) (lf 1024061) (lf 1024061)) (node (lf 1008925627905638552) (lf 1062940781927301158) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3211529) (lf 7305649325995941199894) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3162439) (lf 8781478932684030279718) (lf 1105927)) (node (lf 8633859947400709554314) (lf 954846689524039704) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12101460473106039095304) (lf 8265096213702441074752) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1892515) (lf 17181769883) (lf 1892515) (lf 1892515))) (node (node (lf 25840603750407) (lf 3424633) (lf 1062977068696698950) (lf 25840603750407)) (node (lf 93091568025198314593222676) (lf 10603839518) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 100949364644900102929465358) (lf 138552827412566) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590573) (lf 8707836055084459556872) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118207768879251) (lf 94568939372588) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339638497305) (lf 14362001448) (lf 31339638497305) (lf 31339638497305)) (node (lf 103366625961301253300994070) (lf 936833944576983060) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1112522164304265398) (lf 1044953870335934478) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 999886538786652302) (lf 639043) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575583) (lf 117659421818926) (lf 12953575583) (lf 12953575583)) (node (lf 1827019) (lf 138004280049720) (lf 1827019) (lf 1827019)) (node (lf 3277079) (lf 9076770944255903072278) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11208351879) (lf 3408207) (lf 1153051258119880742) (lf 11208351879)) (node (lf 130303739076749) (lf 1008893184392364062) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668971721) (lf 112163608428616) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241445) (lf 1130538762775740532) (lf 15638241445) (lf 15638241445))) (node (node (lf 1712271) (lf 878296495538143256) (lf 1108013065641574480) (lf 1712271)) (node (lf 134702322458773) (lf 864785690750451752) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085556937) (lf 936833943771676680) (lf 123709085556937) (lf 123709085556937)) (node (lf 131407344877742) (lf 1044916486805815308) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7896026205551489900678) (lf 819754099167117364) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 499763) (lf 7527136367765052981292) (lf 499763) (lf 499763)) (node (lf 9076770979996205891734) (lf 1130517865746268182) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14020088513050675216444) (lf 1044925283435839508) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1368227) (lf 15033172035) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 7822320306140008218676) (lf 680003) (lf 680003)) (node (lf 761941) (lf 1130537660042870852) (lf 761941) (lf 761941)) (node (lf 3162407) (lf 7231952429390097743908) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597575) (lf 3506485) (lf 8707755005684329529380) (lf 1597575)) (node (lf 25841275035655) (lf 864774695634141208) (lf 25841275035655) (lf 25841275035655)) (node (lf 8412670172896167502018) (lf 963870381587415094) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1843297) (lf 140750776918086) (lf 1843297) (lf 1843297))) (node (node (lf 110511187370117) (lf 3490139) (lf 1153051259327840312) (lf 110511187370117)) (node (lf 131403384971431) (lf 8264952079822667284510) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132727140421) (lf 13690847308) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040911015) (lf 7969732104954111623176) (lf 16040911015) (lf 16040911015))) (node (node (lf 5704458261) (lf 864780749256523806) (lf 1099009166532313198) (lf 5704458261)) (node (lf 105015777091751) (lf 100060793061416) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762089264516544363790356) (lf 1130511268005314572) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8389566549) (lf 1044953870201716748) (lf 8389566549) (lf 8389566549))) (node (node (lf 48932092846089) (lf 13087801408) (lf 48932092846089) (lf 48932092846089)) (node (lf 2056347) (lf 11543642156) (lf 2056347) (lf 2056347)) (node (lf 103971162662587912732344344) (lf 1107975676541976612) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3187075) (lf 1153035863748902932) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 3375425) (lf 1071984265669754916) (lf 4630814725)) (node (lf 1333096278779019300) (lf 7896017195049270280216) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1646665) (lf 900825486107148352) (lf 1646665) (lf 1646665)) (node (lf 827427) (lf 1130537661385048152) (lf 827427) (lf 827427))) (node (node (lf 9887797121270128132100) (lf 3285391) (lf 140753059217476) (lf 9887797121270128132100)) (node (lf 8929043885775664726162) (lf 105563719991326) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707800064226900869260) (lf 138546787516494) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15772246187) (lf 1153022668803866632) (lf 15772246187) (lf 15772246187))) (node (node (lf 1237015) (lf 94568939094056) (lf 1237015) (lf 1237015)) (node (lf 31339772813353) (lf 1135017065582231592) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003002018649834406084) (lf 936833944174329870) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023543) (lf 1044925283033186318) (lf 2023543) (lf 2023543))) (node (node (lf 1302683) (lf 112163273179212) (lf 1302683) (lf 1302683)) (node (lf 16980091061) (lf 109962840309806) (lf 16980091061) (lf 16980091061)) (node (lf 761931) (lf 1130537658029604902) (lf 761931) (lf 761931)) (node (lf 3326217) (lf 8707601875600417259542) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764803079) (lf 3293511) (lf 8781532975879558823974) (lf 4764803079)) (node (lf 11068532865973856059428) (lf 10201186328) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 119311039013063) (lf 8265105220901695832128) (lf 119311039013063) (lf 119311039013063)) (node (lf 1990851) (lf 1130534364192292972) (lf 1990851) (lf 1990851))) (node (node (lf 9961593105863866925062) (lf 3187075) (lf 9076861042636729712710) (lf 9961593105863866925062)) (node (lf 99517816152213) (lf 9298113863140357341214) (lf 99517816152213) (lf 99517816152213)) (node (lf 44535523156041) (lf 16912449648) (lf 44535523156041) (lf 44535523156041)) (node (lf 1067481769849749676) (lf 1071984263790706696) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 100615582834823) (lf 94568939651116) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362543145) (lf 138546787516456) (lf 4362543145) (lf 4362543145)) (node (lf 119311441748119) (lf 1062934734143586324) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852466233) (lf 140753058775054) (lf 7852466233) (lf 7852466233))) (node (node (lf 253977) (lf 1135023665269669972) (lf 253977) (lf 253977)) (node (lf 864796144030826654) (lf 11677859886) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 2056403) (lf 1130534360702631992) (lf 2056403) (lf 2056403)) (node (lf 3359007) (lf 140753058840598) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13356032135) (lf 3178833) (lf 1044942878038065208) (lf 13356032135)) (node (lf 34637770711055) (lf 6641602572536254922782) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560262142083443769540) (lf 13422411848) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443547845) (lf 1044912088490803208) (lf 16443547845) (lf 16443547845))) (node (node (lf 1712265) (lf 878307490654584856) (lf 1153051260938453072) (lf 1712265)) (node (lf 9002839869819446395028) (lf 1008900880973791272) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159329734856) (lf 127553751810056) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129856946257) (lf 6789140486433576091660) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13745439023113) (lf 1135006073083625524) (lf 13745439023113) (lf 13745439023113)) (node (lf 417835) (lf 105564659515436) (lf 417835) (lf 417835)) (node (lf 53332287348821) (lf 1071941933532561430) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304224719037) (lf 1044936278552281108) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 29140078370853) (lf 917571) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 8265105214304626065460) (lf 1728707) (lf 1728707)) (node (lf 15101305045) (lf 140750642700356) (lf 15101305045) (lf 15101305045)) (node (lf 3309863) (lf 1044936279626022948) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155653) (lf 3457325) (lf 7305793448880598712356) (lf 155653)) (node (lf 88255274414891845003001860) (lf 6641539518842936737816) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926090784102505085681668) (lf 7379562420672666271798) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16980353229) (lf 138004280164422) (lf 16980353229) (lf 16980353229))) (node (node (lf 9740061028098481635332) (lf 3490133) (lf 8781587028970692018232) (lf 9740061028098481635332)) (node (lf 11142328850567594852366) (lf 7895981169550786134046) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8560262142083443753096) (lf 8265105225299742343240) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927751) (lf 7231790284410349322248) (lf 7449927751) (lf 7449927751))) (node (node (lf 3422740499) (lf 1008895936929988632) (lf 1099005866923688024) (lf 3422740499)) (node (lf 31339772698647) (lf 95662746484776) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309215443) (lf 1130534357481406472) (lf 16309215443) (lf 16309215443)) (node (lf 1990771) (lf 1044925282898968588) (lf 1990771) (lf 1990771))) (node (node (lf 5972893719) (lf 13087719478) (lf 5972893719) (lf 5972893719)) (node (lf 1548443) (lf 94565516820524) (lf 1548443) (lf 1548443)) (node (lf 6510288983) (lf 828752499644497956) (lf 6510288983) (lf 6510288983)) (node (lf 9445872513900345131196) (lf 7305793440084505690132) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597587) (lf 3473719) (lf 1044949473765752868) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 8264916047727113371672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 8265105215404137693238) (lf 1630279) (lf 1630279)) (node (lf 123709890961617) (lf 1062963871671484496) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 2885804043) (lf 3440993) (lf 8781541999571487998020) (lf 2885804043)) (node (lf 12886327468) (lf 8264961087021922041886) (lf 12886327468) (lf 12886327468)) (node (lf 59928551661581) (lf 1008918474234003532) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108541542600) (lf 7674593206973476683784) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 117110136283283) (lf 107212987547678) (lf 140753999036534) (lf 117110136283283)) (node (lf 135802102669463) (lf 918839882200645672) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704738771155) (lf 138004279689228) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664576181) (lf 9076861010750892507148) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 119307280507017) (lf 1135017070347386952) (lf 119307280507017) (lf 119307280507017)) (node (lf 532541) (lf 7379517380278345973806) (lf 532541) (lf 532541)) (node (lf 123709622509721) (lf 1130511269750145062) (lf 123709622509721) (lf 123709622509721)) (node (lf 3326211) (lf 140753058824212) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000375941) (lf 3522881) (lf 1153051257985663012) (lf 10000375941)) (node (lf 7181033515) (lf 864774696573861912) (lf 7181033515) (lf 7181033515)) (node (lf 44535120453641) (lf 8265060184905422045248) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925349) (lf 129757942603884) (lf 1925349) (lf 1925349))) (node (node (lf 13758472325) (lf 3457393) (lf 8781587036667273412678) (lf 13758472325)) (node (lf 64325255864357) (lf 8265060166213724373022) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535523106831) (lf 1135023662652325972) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129722466349) (lf 8707754990291166740488) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 47832447049751) (lf 123156241842216) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543159) (lf 13690830888) (lf 4362543159) (lf 4362543159)) (node (lf 9003002018649834291348) (lf 1071941932995690510) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 135805995245751) (lf 1044926382544830478) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1279072875734794252) (lf 117653516173347) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 4362592303) (lf 963865983540903982) (lf 4362592303) (lf 4362592303)) (node (lf 12765696389844770111562) (lf 891813891691561016) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 3244303) (lf 8781532967083465801750) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764917767) (lf 3457353) (lf 1153035864956862502) (lf 4764917767)) (node (lf 130303739125901) (lf 10201464856) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147913) (lf 123158187999296) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693637) (lf 1130538762238869612) (lf 7315693637) (lf 7315693637))) (node (node (lf 11745222791) (lf 3441021) (lf 1153056757825585222) (lf 11745222791)) (node (lf 134702859493557) (lf 117658348077086) (lf 134702859493557) (lf 134702859493557)) (node (lf 62128917192783) (lf 738675560167014408) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856929839) (lf 9076861008551869251592) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 100615985488007) (lf 13087637548) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107974297) (lf 8264925065921484406828) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804250415255) (lf 1130537656821645332) (lf 135804250415255) (lf 135804250415255)) (node (lf 1024123) (lf 6789077440436839301140) (lf 1024123) (lf 1024123))) (node (node (lf 532505) (lf 14362632278) (lf 532505) (lf 532505)) (node (lf 12953559225) (lf 7527136372163099492404) (lf 12953559225) (lf 12953559225)) (node (lf 1810525) (lf 1130517868833275972) (lf 1810525) (lf 1810525)) (node (lf 3522847) (lf 7231871364596804927524) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138821) (lf 3408175) (lf 8707745998485074772004) (lf 1138821)) (node (lf 125906229436549) (lf 711652309242986520) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840344261) (lf 864791191529979958) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510338079) (lf 1071965571220619334) (lf 6510338079) (lf 6510338079))) (node (node (lf 9740205152083657170950) (lf 3424599) (lf 9076770962947600744504) (lf 9740205152083657170950)) (node (lf 16040452267) (lf 94568603549726) (lf 16040452267) (lf 16040452267)) (node (lf 5302214667) (lf 123158724870216) (lf 5302214667) (lf 5302214667)) (node (lf 6912794663) (lf 1044916486537379848) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013707411) (lf 1135014318682636312) (lf 9076861052532334362712) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 11677319208) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1744981) (lf 1130538755527983112) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 1044926382410612748) (lf 16443662547) (lf 16443662547))) (node (node (lf 3825410069) (lf 107215269249088) (lf 3825410069) (lf 3825410069)) (node (lf 1564827) (lf 116559775957036) (lf 1564827) (lf 1564827)) (node (lf 53332287332425) (lf 127554355945508) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304224555201) (lf 1153029266679037972) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 9076734923155465437220) (lf 1409359877)) (node (lf 1035923583015338118) (lf 7895990173451506008088) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821732469624815622) (lf 1135007169977909302) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1153045214564942040) (lf 1130538760359821392) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 13624254603) (lf 3539297) (lf 1044953873959813188) (lf 13624254603)) (node (lf 7717969971) (lf 7527136360068471586846) (lf 7717969971) (lf 7717969971)) (node (lf 112713566560397) (lf 138552156323916) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638249672) (lf 1153012773199069192) (lf 15638249672) (lf 15638249672))) (node (node (lf 117110136283269) (lf 1008913529518686238) (lf 1153055660864077932) (lf 117110136283269)) (node (lf 9076653869361651925158) (lf 1008911876090232872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510599237781) (lf 1130537656284774412) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104664330421) (lf 6051207674188580175886) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 119309428007061) (lf 112155421147171) (lf 119309428007061) (lf 119309428007061)) (node (lf 8389107765) (lf 7379562416274619760686) (lf 8389107765) (lf 8389107765)) (node (lf 119311307448473) (lf 1130522264866586662) (lf 119311307448473) (lf 119311307448473)) (node (lf 3514795) (lf 6125057705276382412822) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 7969822193439333613606) (lf 13221666949)) (node (lf 11745452171) (lf 109961363914776) (lf 11745452171) (lf 11745452171)) (node (lf 48933166948361) (lf 105560633098304) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925351) (lf 138005085749364) (lf 1925351) (lf 1925351))) (node (node (lf 25840603750411) (lf 3252619) (lf 8707836089169320017990) (lf 25840603750411)) (node (lf 93091568025198314593337380) (lf 963857187447881758) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100949364644900102929465414) (lf 123159664394326) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127639725) (lf 8781587002582412951560) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 84023517546408279848181766) (lf 900827139401121836) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35737953542185) (lf 116555749425192) (lf 35737953542185) (lf 35737953542185)) (node (lf 65426915254295) (lf 882790749048438804) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805928128694) (lf 1044943974731137038) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 10551960982613777367054) (lf 138551552344142) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4228243487) (lf 116559910174766) (lf 4228243487) (lf 4228243487)) (node (lf 2056413) (lf 972878684984377400) (lf 2056413) (lf 2056413)) (node (lf 3195157) (lf 8781587010278994346006) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208302727) (lf 3490125) (lf 1108013062823002150) (lf 11208302727)) (node (lf 12684992653) (lf 900806791724859422) (lf 12684992653) (lf 12684992653)) (node (lf 128107668906181) (lf 918844280381472840) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906709733) (lf 1108016358472204398) (lf 15906709733) (lf 15906709733))) (node (node (lf 1171597) (lf 3383707) (lf 1062977069367787600) (lf 1171597)) (node (lf 103915996881045) (lf 1134993975838375966) (lf 103915996881045) (lf 103915996881045)) (node (lf 62128917192777) (lf 1130504670667014152) (lf 62128917192777) (lf 62128917192777)) (node (lf 110620845065368920025317422) (lf 6051171644292049518604) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7895918115861830975622) (lf 1008901984982138926) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717040857240) (lf 98967589650476) (lf 101717040857240) (lf 101717040857240)) (node (lf 9076798002144061571270) (lf 828747553654112278) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 7305649324896429572116) (lf 2072701) (lf 2072701))) (node (node (lf 303139) (lf 1135030262339436640) (lf 303139) (lf 303139)) (node (lf 565315) (lf 9298023803242437673012) (lf 565315) (lf 565315)) (node (lf 794717) (lf 1062957274601717828) (lf 794717) (lf 794717)) (node (lf 3195173) (lf 1044926384021225508) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3391797) (lf 7674737337554715590692) (lf 1138823)) (node (lf 1026919682161262724) (lf 783709901133512728) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747289221) (lf 8265042165009354391606) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101321431) (lf 1107994368239648838) (lf 15101321431) (lf 15101321431))) (node (node (lf 110511187370119) (lf 3359067) (lf 1108013064030961720) (lf 110511187370119)) (node (lf 12819226767) (lf 95668115193886) (lf 12819226767) (lf 12819226767)) (node (lf 1053954476615417994) (lf 1008918473160114252) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638257831) (lf 1044917586049024008) (lf 15638257831) (lf 15638257831))) (node (node (lf 1220629) (lf 89620801191966) (lf 1099008067020685420) (lf 1220629)) (node (lf 101717107957927) (lf 1008905279020367912) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972254741) (lf 738675560435449868) (lf 48933972254741) (lf 48933972254741)) (node (lf 9224480056519836713138) (lf 1153029266142167052) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3825410057) (lf 105564055928896) (lf 3825410057) (lf 3825410057)) (node (lf 2056371) (lf 9298167914032467279916) (lf 2056371) (lf 2056371)) (node (lf 6510288969) (lf 1071946879522947108) (lf 6510288969) (lf 6510288969)) (node (lf 17248813248) (lf 1153030366190682132) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 2483134469) (lf 3506491) (lf 9076770951952484466724) (lf 2483134469)) (node (lf 22542605918217) (lf 6715425574329711493144) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035937878814244998) (lf 900825483825446976) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 843877) (lf 1062968269717995608) (lf 843877) (lf 843877))) (node (node (lf 1155085) (lf 3342691) (lf 1071984267817238596) (lf 1155085)) (node (lf 12282388627) (lf 8265006123018195828766) (lf 12282388627) (lf 12282388627)) (node (lf 130305886822541) (lf 14362001486) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726091) (lf 1044936277746974728) (lf 15906726091) (lf 15906726091))) (node (node (lf 7822230218758660702340) (lf 10940039198) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653868811560468630) (lf 109956397858856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134705007206597) (lf 828747553117241358) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135041812513849524) (lf 7305649321597894688782) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 972878684850667668) (lf 954875284275494988) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559221) (lf 864786793483468846) (lf 12953559221) (lf 12953559221)) (node (lf 977398781112287384) (lf 1130533259983028262) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3227913) (lf 7674584207470803320854) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1006706695) (lf 3211591) (lf 9076626837863919976486) (lf 1006706695)) (node (lf 1417261) (lf 963853888912998424) (lf 1417261) (lf 1417261)) (node (lf 119310502125765) (lf 954868681635692608) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990891) (lf 17181769851) (lf 1990891) (lf 1990891))) (node (node (lf 43433863667727) (lf 3449251) (lf 1071984267951456326) (lf 43433863667727)) (node (lf 101716973740197) (lf 7896161313535881281566) (lf 101716973740197) (lf 101716973740197)) (node (lf 100949364644900102929432590) (lf 1135030259722092640) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127393965) (lf 8781623031379431981064) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 87421443301511) (lf 954870334929666092) (lf 87421443301511) (lf 87421443301511)) (node (lf 3825639465) (lf 123152819290152) (lf 3825639465) (lf 3825639465)) (node (lf 103367511432038939215151126) (lf 1130517865612050452) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913369) (lf 1062977064938602510) (lf 7986913369) (lf 7986913369))) (node (node (lf 999903581552459926) (lf 1597518) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292335) (lf 9298167915131978907694) (lf 12819292335) (lf 12819292335)) (node (lf 2056415) (lf 1062950677531951160) (lf 2056415) (lf 2056415)) (node (lf 3391773) (lf 1062977065475473430) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355835527) (lf 3457359) (lf 9076870032243798425638) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 86868935114782) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311039013001) (lf 963880277192065096) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443613413) (lf 140753864188020) (lf 16443613413) (lf 16443613413))) (node (node (lf 1155209) (lf 810737553325326360) (lf 140753059315792) (lf 1155209)) (node (lf 6936804533563976614036) (lf 900814488306286632) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027432137) (lf 1130517864806744072) (lf 14027432137) (lf 14027432137)) (node (lf 16040935598) (lf 1153002877862707212) (lf 16040935598) (lf 16040935598))) (node (node (lf 7896026205551422750854) (lf 864790095440904244) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499755) (lf 7896071249239915102252) (lf 499755) (lf 499755)) (node (lf 9076798002144061472918) (lf 127553751924758) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14020088513050138345532) (lf 8781388850795878055956) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1400995) (lf 15033983072) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 109963242962996) (lf 1614019) (lf 1614019)) (node (lf 8389369933) (lf 1107993268728021060) (lf 8389369933) (lf 8389369933)) (node (lf 3211559) (lf 7305739405685070168100) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204363) (lf 3522869) (lf 8781541981979301953572) (lf 1204363)) (node (lf 56628003282983) (lf 83568118530072) (lf 56628003282983) (lf 56628003282983)) (node (lf 7822338331541218279556) (lf 100063074959414) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6510288977) (lf 140754334302278) (lf 6510288977) (lf 6510288977))) (node (node (lf 13490135177) (lf 3539291) (lf 9076870042139403075640) (lf 13490135177)) (node (lf 8781505959233624260750) (lf 98966650126366) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162629) (lf 8265096220299510841420) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781959) (lf 1044925282630533128) (lf 16577781959) (lf 16577781959))) (node (node (lf 5704687637) (lf 878307491057238046) (lf 1108016365787070574) (lf 5704687637)) (node (lf 105015777091735) (lf 1008906378532012072) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400632852) (lf 1130512367516958732) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566517) (lf 1153040261258608652) (lf 8389566517) (lf 8389566517))) (node (node (lf 84122774184073) (lf 918844288233209928) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227824150015983770) (lf 138550008840236) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123709622509781) (lf 140748495478820) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195139) (lf 1044953870738587668) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9463472261) (lf 3408193) (lf 1099005863434027044) (lf 9463472261)) (node (lf 10920724715757726105608) (lf 8264952076524132401176) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 44535120453701) (lf 109964048269376) (lf 44535120453701) (lf 44535120453701)) (node (lf 843843) (lf 1108004263844298840) (lf 843843) (lf 843843))) (node (node (lf 11610988683) (lf 3309935) (lf 9076861041537218084932) (lf 11610988683)) (node (lf 1482805) (lf 900806792127774750) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898132620) (lf 917582) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224444023324234301610) (lf 1044942874816839688) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 47830836387863) (lf 95668450738216) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772813337) (lf 13422362664) (lf 31339772813337) (lf 31339772813337)) (node (lf 8117540287063797563540) (lf 1130517865209397262) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986896983) (lf 8781388847497343172622) (lf 7986896983) (lf 7986896983))) (node (node (lf 1269907) (lf 1135019267223158860) (lf 1269907) (lf 1269907)) (node (lf 16980091053) (lf 918829986730311726) (lf 16980091053) (lf 16980091053)) (node (lf 778323) (lf 1107976778201088038) (lf 778323) (lf 778323)) (node (lf 3195149) (lf 8781388851895389683734) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1543626759) (lf 3342663) (lf 8781541983078813581350) (lf 1543626759)) (node (lf 11068532865973856059404) (lf 7896161310237346398232) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107132035271) (lf 963875880890449984) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990819) (lf 1099008061853302892) (lf 1990819) (lf 1990819))) (node (node (lf 9961593105864873598982) (lf 3219847) (lf 1153051260267364422) (lf 9961593105864873598982)) (node (lf 134702322573477) (lf 116558836432926) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750412365) (lf 1130480481410842632) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135037413930401964) (lf 1099005861554978824) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 118207768879239) (lf 107213927350316) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362543129) (lf 917544) (lf 4362543129) (lf 4362543129)) (node (lf 122610110881991) (lf 1130533258775068692) (lf 122610110881991) (lf 122610110881991)) (node (lf 1693418338862694456) (lf 9076861011850404134926) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 532511) (lf 1135023667417153620) (lf 532511) (lf 532511)) (node (lf 1581121) (lf 138550143057966) (lf 1581121) (lf 1581121)) (node (lf 1728667) (lf 1130537659237564472) (lf 1728667) (lf 1728667)) (node (lf 3408159) (lf 9076861016248450646038) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7305658333200028598407) (lf 3244369) (lf 8781532985775163473976) (lf 7305658333200028598407)) (node (lf 61026049777679) (lf 7084324430306089467934) (lf 61026049777679) (lf 61026049777679)) (node (lf 7969930299079227113608) (lf 8265096218100487585864) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547813) (lf 8781280757807751200776) (lf 16443547813) (lf 16443547813))) (node (node (lf 114358739894408) (lf 918841536568459288) (lf 1153052360450097232) (lf 114358739894408)) (node (lf 9002857884217955877012) (lf 94565516541992) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167571) (lf 138004279656456) (lf 5839167571) (lf 5839167571)) (node (lf 202317723713644) (lf 7231862344203410636812) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 31337759301653) (lf 13087703092) (lf 31337759301653) (lf 31337759301653)) (node (lf 11585104751533025017898) (lf 900814490990870572) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 48934106603593) (lf 140747891458070) (lf 48934106603593) (lf 48934106603593)) (node (lf 141304224653533) (lf 8781478922788425629716) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 24741763391493) (lf 16912769148) (lf 24741763391493) (lf 24741763391493)) (node (lf 1613893) (lf 117659824472116) (lf 1613893) (lf 1613893)) (node (lf 15101305037) (lf 140754334285892) (lf 15101305037) (lf 15101305037)) (node (lf 3326247) (lf 8707691955289546227748) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155659) (lf 3506477) (lf 7674728330355460833316) (lf 155659)) (node (lf 88255274414894044026257412) (lf 6715326495137909162008) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681079912863791333380) (lf 7527136373262611120182) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826911) (lf 1062958374113345606) (lf 1826911) (lf 1826911))) (node (node (lf 9740205143286557491204) (lf 3539285) (lf 9076734934150581715000) (lf 9740205143286557491204)) (node (lf 11142328850567594819598) (lf 8264916051025648255006) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1663051) (lf 963880278936961096) (lf 1663051) (lf 1663051)) (node (lf 7449927719) (lf 7305577260705321746440) (lf 7449927719) (lf 7449927719))) (node (node (lf 5570224147) (lf 1008913529116033048) (lf 1108013066178445400) (lf 5570224147)) (node (lf 65424767508519) (lf 963865983540641832) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134419) (lf 1098963530357309448) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 8707601870102859120652) (lf 7986913395) (lf 7986913395))) (node (node (lf 31337759301641) (lf 900825483422728227) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056381) (lf 11543363628) (lf 2056381) (lf 2056381)) (node (lf 5973401673) (lf 936838892849070116) (lf 5973401673) (lf 5973401673)) (node (lf 9445872513900345000124) (lf 7674728321559367811092) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 7158066364012550996100) (lf 3506487) (lf 8707800041680603316260) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 94568200896536) (lf 100617059360903) (lf 100617059360903)) (node (lf 47834058006599) (lf 9298122883533751631926) (lf 47834058006599) (lf 47834058006599)) (node (lf 141302345474265) (lf 1130533262801600592) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 5033287691) (lf 3473761) (lf 9076689904751377694788) (lf 5033287691)) (node (lf 1466419) (lf 9297978755151535980574) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114947140) (lf 9298167931624653324364) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638249700) (lf 7969741112153366380552) (lf 15638249700) (lf 15638249700))) (node (node (lf 99516071190661) (lf 954852741804097566) (lf 9076870070726705397868) (lf 99516071190661)) (node (lf 105015642742935) (lf 105558351282216) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311307530389) (lf 1062934733606715404) (lf 119311307530389) (lf 119311307530389)) (node (lf 134706483601589) (lf 1153051256375050252) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 119309428007063) (lf 13423108168) (lf 119309428007063) (lf 119309428007063)) (node (lf 8389140541) (lf 819750794927980590) (lf 8389140541) (lf 8389140541)) (node (lf 119311441666201) (lf 1130512369261789222) (lf 119311441666201) (lf 119311441666201)) (node (lf 3350935) (lf 9076861015148939018260) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 1153052357497307172) (lf 11074117765)) (node (lf 11745468587) (lf 8265006119719660945432) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964745) (lf 918839884616663104) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990885) (lf 138004548878444) (lf 1990885) (lf 1990885))) (node (node (lf 13758734477) (lf 3482023) (lf 9076734941847163109446) (lf 13758734477)) (node (lf 64325255864341) (lf 918821192918990878) (lf 64325255864341) (lf 64325255864341)) (node (lf 52232238784527) (lf 14227996756) (lf 52232238784527) (lf 52232238784527)) (node (lf 68726792233005) (lf 8781541966586139164680) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 84022336846697872777953286) (lf 138549404860456) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339772715033) (lf 123151745400872) (lf 31339772715033) (lf 31339772715033)) (node (lf 1761367) (lf 1130534357884059662) (lf 1761367) (lf 1761367)) (node (lf 135805189939383) (lf 8781397854696597929998) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1302559) (lf 117653516173379) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 11677581358) (lf 4362592287) (lf 4362592287)) (node (lf 1827037) (lf 1130512370469748792) (lf 1827037) (lf 1827037)) (node (lf 3260687) (lf 1044943975268007958) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4765048839) (lf 3391821) (lf 1044953871946547238) (lf 4765048839)) (node (lf 12684992677) (lf 138548666662936) (lf 12684992677) (lf 12684992677)) (node (lf 119311039013061) (lf 1135012667536048192) (lf 119311039013061) (lf 119311039013061)) (node (lf 7852564549) (lf 140753327317100) (lf 7852564549) (lf 7852564549))) (node (node (lf 11745353871) (lf 3473789) (lf 1044953874765119568) (lf 11745353871)) (node (lf 101716973625493) (lf 1008893185466564638) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750395977) (lf 747682759421771784) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856897071) (lf 1153051256106614792) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 118208171532423) (lf 864786796906020910) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288719513) (lf 783720900679024684) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804116164759) (lf 140747891441684) (lf 135804116164759) (lf 135804116164759)) (node (lf 2072827) (lf 7969669061156398088212) (lf 2072827) (lf 2072827))) (node (node (lf 794649) (lf 14362001475) (lf 794649) (lf 794649)) (node (lf 17248559293) (lf 7822284277342989189172) (lf 17248559293) (lf 17248559293)) (node (lf 6510321749) (lf 1130522266879852612) (lf 6510321749) (lf 6510321749)) (node (lf 3178785) (lf 7305658340891777351716) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 8781532974780047196196) (lf 1204357)) (node (lf 810742502000967812) (lf 8264852997332330070040) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 112713432342661) (lf 105565330604086) (lf 112713432342661) (lf 112713432342661)) (node (lf 6376054863) (lf 1130534361642156102) (lf 6376054863) (lf 6376054863))) (node (node (lf 9740205152083657170948) (lf 3473751) (lf 1062977067757174840) (lf 9740205152083657170948)) (node (lf 12819226791) (lf 783713201815928862) (lf 12819226791) (lf 12819226791)) (node (lf 15772262603) (lf 1135017065582559304) (lf 15772262603) (lf 15772262603)) (node (lf 16040927463) (lf 8781316786604770230280) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013723795) (lf 10939990040) (lf 1153051261475323992) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 819754091852234792) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972369477) (lf 140747891343368) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662515) (lf 1044936278015410188) (lf 16443662515) (lf 16443662515))) (node (node (lf 5972893717) (lf 954870336271843392) (lf 5972893717) (lf 5972893717)) (node (lf 2056383) (lf 963864885774172204) (lf 2056383) (lf 2056383)) (node (lf 6510288981) (lf 138004279885860) (lf 6510288981) (lf 6510288981)) (node (lf 17249042656) (lf 7674737328758622568468) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 1153035864822644772) (lf 2483101701)) (node (lf 1035927981061849222) (lf 8264925054926368129048) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821735768159698950) (lf 12214730806) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1153045214564942032) (lf 140754334384208) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11476787339) (lf 3162467) (lf 8707836088069808390212) (lf 11476787339)) (node (lf 12282405043) (lf 864777995108745246) (lf 12282405043) (lf 12282405043)) (node (lf 130306155323589) (lf 1008922871206674510) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638233288) (lf 7305739390291907379208) (lf 15638233288) (lf 15638233288))) (node (node (lf 810731505810817156) (lf 89620801781790) (lf 1153056760375722092) (lf 810731505810817156)) (node (lf 9076653869361651925142) (lf 105560632983592) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704738771141) (lf 140754333827084) (lf 134704738771141) (lf 134704738771141)) (node (lf 134705544077493) (lf 6125057700878335901710) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 119309428007049) (lf 112161125417036) (lf 119309428007049) (lf 119309428007049)) (node (lf 499757) (lf 7527136368864564609070) (lf 499757) (lf 499757)) (node (lf 123709622395033) (lf 127554490163238) (lf 123709622395033) (lf 123709622395033)) (node (lf 3547567) (lf 6789140491931134230550) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3293509) (lf 1044936279760240678) (lf 13221798021)) (node (lf 15772016811) (lf 8265060162915189489688) (lf 15772016811) (lf 15772016811)) (node (lf 48933703852041) (lf 12885540928) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990887) (lf 135255500742774) (lf 1990887) (lf 1990887))) (node (node (lf 43432789794827) (lf 3309943) (lf 9076770970644182138950) (lf 43432789794827)) (node (lf 93091568025198314593337364) (lf 1008893184392675358) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100948774286038799349235726) (lf 1135024762163953750) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307900154029) (lf 1153035862943596552) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 87421443301523) (lf 918828892922937388) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953542169) (lf 1135023662652096552) (lf 35737953542169) (lf 35737953542169)) (node (lf 65426780905495) (lf 891797948303196180) (lf 65426780905495) (lf 65426780905495)) (node (lf 1112522164304265398) (lf 1044949472289357838) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 105014031999119) (lf 639011) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575607) (lf 8265105211006091182126) (lf 12953575607) (lf 12953575607)) (node (lf 1810587) (lf 1130522266074546232) (lf 1810587) (lf 1810587)) (node (lf 3277077) (lf 1044953870872805398) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355786375) (lf 3539277) (lf 140753058971686) (lf 13355786375)) (node (lf 15906349229) (lf 918821190502776862) (lf 15906349229) (lf 15906349229)) (node (lf 119310502109321) (lf 7896125307828606435400) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443580645) (lf 1130538762373087342) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171593) (lf 734173610880778264) (lf 1071984268622544976) (lf 1171593)) (node (lf 134702859460773) (lf 10604118046) (lf 134702859460773) (lf 134702859460773)) (node (lf 12396644407632502292552) (lf 891797947497889800) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16040935654) (lf 1044913188270882828) (lf 16040935654) (lf 16040935654))) (node (node (lf 7896026205551489900690) (lf 11678277678) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 105565532897432) (lf 819749697698054188) (lf 105565532897432) (lf 105565532897432)) (node (lf 8191327264458147414166) (lf 1130511268676403222) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020088513050675347548) (lf 7674584206371291693076) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 319523) (lf 1135030264486920288) (lf 319523) (lf 319523)) (node (lf 581699) (lf 105565196386356) (lf 581699) (lf 581699)) (node (lf 6241820749) (lf 1130533261996294212) (lf 6241820749) (lf 6241820749)) (node (lf 3309861) (lf 8781397866791225835556) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 7969885242734605287460) (lf 1204359)) (node (lf 8412526040113556504708) (lf 810731499300388888) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311429) (lf 109963377180726) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101321375) (lf 1130538759688732742) (lf 15101321375) (lf 15101321375))) (node (node (lf 10268778629) (lf 3391835) (lf 140753059119160) (lf 10268778629)) (node (lf 16040583343) (lf 6715425577628246376478) (lf 16040583343) (lf 16040583343)) (node (lf 1679437) (lf 112157702864972) (lf 1679437) (lf 1679437)) (node (lf 16577847527) (lf 8781325793804024987656) (lf 16577847527) (lf 16577847527))) (node (node (lf 5704425491) (lf 774708756708950046) (lf 1108015266275442796) (lf 5704425491)) (node (lf 101717107957911) (lf 1135006070465789992) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135043605) (lf 828747552983023628) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 1044943974596919308) (lf 2007157) (lf 2007157))) (node (node (lf 5972893705) (lf 12886237248) (lf 5972893705) (lf 5972893705)) (node (lf 1400987) (lf 123156845821996) (lf 1400987) (lf 1400987)) (node (lf 6510288921) (lf 1098968479434702884) (lf 6510288921) (lf 6510288921)) (node (lf 141304157438144) (lf 1044949472692011028) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 4630618117) (lf 3522875) (lf 1153040262869221412) (lf 4630618117)) (node (lf 31338833174537) (lf 7084360455804573614104) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486466154191170060422) (lf 7896107289032050409536) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 942181) (lf 1130533263338471512) (lf 942181) (lf 942181))) (node (node (lf 5167489035) (lf 3244397) (lf 1099005865581510724) (lf 5167489035)) (node (lf 16308953267) (lf 864777997390446622) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898132676) (lf 1135030259721961550) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726059) (lf 8781478916191355863048) (lf 15906726059) (lf 15906726059))) (node (node (lf 954862087049461892) (lf 10603749406) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1515577) (lf 954873077803057192) (lf 1515577) (lf 1515577)) (node (lf 121510330671253) (lf 1130511268139532302) (lf 121510330671253) (lf 121510330671253)) (node (lf 1103514964915290292) (lf 7674584203072756809742) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 972878684850667656) (lf 1008918479804039244) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 16980123837) (lf 105564793733166) (lf 16980123837) (lf 16980123837)) (node (lf 1008925627905540248) (lf 1130534359494672422) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3260681) (lf 7969732112650693017622) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1543577607) (lf 3227975) (lf 1153022670817132582) (lf 1543577607)) (node (lf 59926403915789) (lf 1008889885857792024) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147973) (lf 9298113881832055013440) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925315) (lf 17181925608) (lf 1925315) (lf 1925315))) (node (node (lf 9961448981879698046982) (lf 3506553) (lf 1108013064970485830) (lf 9961448981879698046982)) (node (lf 101716973740181) (lf 8265096195010743402526) (lf 101716973740181) (lf 101716973740181)) (node (lf 100949364644899552838074382) (lf 15033303136) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135037413930598604) (lf 1153040260990173192) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 100615985504407) (lf 1008900885470511148) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825639449) (lf 1135030259721961512) (lf 3825639449) (lf 3825639449)) (node (lf 103367511405016791359471638) (lf 127553751908372) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986913337) (lf 1071984264193359886) (lf 7986913337) (lf 7986913337))) (node (node (lf 999903581552459918) (lf 963886881576763476) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292319) (lf 123156980039726) (lf 12819292319) (lf 12819292319)) (node (lf 1826971) (lf 1130533261190987832) (lf 1826971) (lf 1826971)) (node (lf 3490077) (lf 1071984264730230806) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208417415) (lf 3490127) (lf 1153052357631524902) (lf 11208417415)) (node (lf 1433647) (lf 1134993975837786142) (lf 1433647) (lf 1433647)) (node (lf 128107132035209) (lf 1008916274136858696) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676933) (lf 140754334679156) (lf 15906676933) (lf 15906676933))) (node (node (lf 14026907785) (lf 819744752580083736) (lf 8781713142954398154832) (lf 14026907785)) (node (lf 9002857885867424759972) (lf 918828887084204072) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101206733) (lf 972862740790706184) (lf 15101206733) (lf 15101206733)) (node (lf 16040902830) (lf 6051207673089068548108) (lf 16040902830) (lf 16040902830))) (node (node (lf 1253401) (lf 954862087988478004) (lf 1253401) (lf 1253401)) (node (lf 516147) (lf 8265006130714777223212) (lf 516147) (lf 516147)) (node (lf 9076798001593970114710) (lf 138004279771158) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852565098911132447113276) (lf 1044926382947483668) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1466531) (lf 138549404860528) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 12080234548) (lf 1630403) (lf 1630403)) (node (lf 761933) (lf 1130538759554515012) (lf 761933) (lf 761933)) (node (lf 3227943) (lf 7674674287159932289060) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335435) (lf 3359031) (lf 9002902910864219226148) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 963853888912687128) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412634141899923931268) (lf 12214452278) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944728738600517712) (lf 1130522267685158992) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 900803497552822404) (lf 3318163) (lf 1153052358839484472) (lf 900803497552822404)) (node (lf 1433773) (lf 7084369466302363254814) (lf 1433773) (lf 1433773)) (node (lf 44535388872717) (lf 9298113888429124780108) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781927) (lf 8781388844198808289288) (lf 16577781927) (lf 16577781927))) (node (node (lf 83418980840614172431630340) (lf 900806791725080606) (lf 140753462165614) (lf 83418980840614172431630340)) (node (lf 135802505339063) (lf 100063074762792) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726246480931749908) (lf 936833944040112140) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852433461) (lf 1062977064804384780) (lf 7852433461) (lf 7852433461))) (node (node (lf 101715094462613) (lf 109962102161480) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548349) (lf 7084360467899201519662) (lf 1548349) (lf 1548349)) (node (lf 119311441764553) (lf 140754334023716) (lf 119311441764553) (lf 119311441764553)) (node (lf 3219847) (lf 8781623037976501747732) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 3440961) (lf 1108013062688784420) (lf 10000343173)) (node (lf 1333096278779019272) (lf 98966247473176) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 48933166964805) (lf 918839882334961728) (lf 48933166964805) (lf 48933166964805)) (node (lf 843811) (lf 1130538760896692312) (lf 843811) (lf 843811))) (node (node (lf 13758472331) (lf 3375473) (lf 1153051260133146692) (lf 13758472331)) (node (lf 29140480991253) (lf 8265042151815214858270) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854107422429315212) (lf 16912449614) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 8707745983091911983112) (lf 1941613) (lf 1941613))) (node (node (lf 47832447000599) (lf 107214061027368) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655861) (lf 112155421147176) (lf 3825655861) (lf 3825655861)) (node (lf 9003002018649834406036) (lf 127553751859214) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986798679) (lf 9002749776382260445198) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269899) (lf 1135019269370642508) (lf 1269899) (lf 1269899)) (node (lf 1135012671898681516) (lf 918829989012013102) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 778315) (lf 1130538757541249062) (lf 778315) (lf 778315)) (node (lf 3244301) (lf 9002749780780306956310) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617368583) (lf 3375433) (lf 9076689888258703278118) (lf 2617368583)) (node (lf 11611234469) (lf 116558433779736) (lf 11611234469) (lf 11611234469)) (node (lf 114912455614601) (lf 117660629778496) (lf 114912455614601) (lf 114912455614601)) (node (lf 8929278100447367282850) (lf 1130537662727225452) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10671480971) (lf 3375485) (lf 9076870049835984470086) (lf 10671480971)) (node (lf 134702322573461) (lf 8265105202209998159902) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843434573) (lf 698136016694919176) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298226494919463764140) (lf 1108013060809736200) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118209782161559) (lf 1135001675037114412) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825541145) (lf 16912449576) (lf 3825541145) (lf 3825541145)) (node (lf 122610110881943) (lf 1071941933398343700) (lf 122610110881943) (lf 122610110881943)) (node (lf 1693418338862694456) (lf 1153051256509267982) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 794655) (lf 14228414548) (lf 794655) (lf 794655)) (node (lf 1441187619047702584) (lf 7084369478396991160372) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2056395) (lf 1130538758749208632) (lf 2056395) (lf 2056395)) (node (lf 3440927) (lf 1153051257046138902) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1122313) (lf 3342673) (lf 1044943977549709368) (lf 1122313)) (node (lf 11142112669538808283150) (lf 7527046288075924013086) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8560226109437932765320) (lf 954873079682203720) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15369543845) (lf 1044913188002447368) (lf 15369543845) (lf 15369543845))) (node (node (lf 1204243) (lf 107212584894488) (lf 1153055658985029712) (lf 1204243)) (node (lf 9002857885867424645268) (lf 1135001672419213352) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430150867) (lf 1062934733338279944) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792662171728) (lf 7305649320498383061004) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 48929945346069) (lf 864791194952532022) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564861) (lf 109962706092076) (lf 1564861) (lf 1564861)) (node (lf 5973401685) (lf 140754333909014) (lf 5973401685) (lf 5973401685)) (node (lf 141304224653501) (lf 9002839851673342902292) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 55528357437477) (lf 16912449603) (lf 55528357437477) (lf 55528357437477)) (node (lf 46734412161093) (lf 123157382692916) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980386013) (lf 1130517868967493702) (lf 16980386013) (lf 16980386013)) (node (lf 3375401) (lf 8781478931584518651940) (lf 3375401) (lf 3375401)))))))
set_option maxRecDepth 524288 in
private def p32133 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a2e13b84cb251640a2953c3ef0d12152421652a58526471a951c301205a4a862a3874ca53f0c041b7529d8016006c33d852f08414a6e2988130a53309b4130839ca52f09f4814529590722172949c3e9205d4a4644f87faa51f05dc0d781a920463dbc2a5810124ed4a360f7868d088e0fbc79b8197011a1eec3dc8839113e21743fd921f085a0884265854904ee40a4816928b8d2e1d4e3a9855f8caa1be22adc55f0ab6178a944c4cb20514a1e192902ca50b065c04652838db24a0632a87308aeb0fb43338513081115ce2b985d10ae949fe03d919ca4fb168427f8570a4f719ec29791f4915f0fd44575279805e00ac780527787de10b40a4925f10b149d6344854f085949ce0459271913e1ee2937c1a524db01ac04f43338d3a01bc21b433186620e24199526b8e620acc3705269919a1f12933c563086d4996007800b02d5498e005816ca4c307bc11b82212412022a218c3f70861497e45d87d285ff01d421a42fb85fe0e0417d525d8bf6496e30a862aa30701ec8c1525982b218642b8525789e61ce292ac46902e719c4352416f82e6005c0b7525383e2011c107525186be0d6c51b524f821604ba39cc5fb0e6b16a431546e18e72191c39a46dd8dc2191436e524d8bfa1302925c8e7100b231c4024c578e3a1c7c62b52498f2218c2404c8471011491e1208284842f19fc10b52458d661bc20ebc38506fe185c0eb52438bfe1e42118c3d707b208c2920c3d5065548fe085816ca47b190c91dc6450de148e608581348ea31c2c39b474d8e9a193c3a851eb86fa47ac46f515b8376456c2f1463387ea17ec2fe84228c6318cc2e38630906f0df442388369047235441152378e82290a91ac6430de148ce30b862a8e2b140438a523183ea0924013522fa3f60232683cd070eaa33da8fec05b23f902b60568494a45b1a3c377522b860e088a914c2770de5489e00c865ea44b1a3490f52238526488634d86f2a43f0fbc215521d852e1bc290dc3e90f29486634c86eea42f0fbc033842ca42b0a6437a5213855e0e72908c2fd06e1483e3ab8755211148360268130a417088c904c6f70f61481e088855b0a15481604487ed8fda480e46e87b2a40347cc8fc8088a3ff479443d51fd87de10ac04491fb90a647e646d87b0a3ef1464472888391aa220a89cc765227147d61fa846f00861082388c65f0ed21c442f151f387de07bc3f9885304461d0421651f188da1a928f7c68f0d4d47b621390c2a3d723b441651e98b521e5a469c3c507bd1d76472875d0f531ea446950c78e82431a8f3c3ed080d479646d8852a3c7173c2f084b8840707b410147718eca1dc27b2c18b030206547b2476f8eca1dba8f0cd57031605e467d806b1ae933866a58ce302f233826a5c18b0302352a8efc68f0d4947663b491d8a3bb0b641ce51db84c60e728ecc70d0bc5475e3968786a3ab042c098514587ae45128e9c601081612e28e8c7290e46197a2f3c3b10d8e1dd20eac1bb03a916362f3858d0c3d45fe2fa86c122711f7e8bf87dea39f173c2e381d68f1318143c441398ece1e1c3c4870b0cea197a099c133001e04e28e6c04d08391e7e004879f0f3910e603c83f70ad61a7421c51cb8ce2106a8e4c1f3239146b61fb91aca3930c84117453588ba1ab2294c5290a6a178a8e3c1f30d2a08b28e2c66f0d4d470e15b839ca3830abc19651bf821605c2415c8bb105510ce1fb8432a37b0fd40f8804f004d46ee27f85e2a373115c8d744b38cee12cc2114d459a8e35142f151b78cfe013c20f51b5913e213a8d9c8dd0fd910ce2b1845b086546c622e91af8d2646928d6c56308b610da3f8c10d07391e9e3d387f0a357009c059c1bf016546a614782890739224e45d8892a34f0fdc21951a587ee10d28cec3f72339468e00e8174a3431eac3f0519f8d661bba8cec6a10869466e34f822ea33307cc1185197821605aa8cac4f30c5521c643888ed1141464e0918129004d4646300853ca31f0fdc21c518d87ee1a8421c518b83e61a8411847bf919a1efa8c4c8ed10e11f3e45d87ce916f233445b481d8bfa12e23d7c7af1039461e3b38788a30b237442551838d4208ba444c8b7119a213243ac8ed11111eae3d588749007228c4718802a30323844514891915622428bfc7a91119209e44888ab104d45f6427889f0fdd45ee30284bea2f31c741d68772a2ef1acc36c51758d221a92357c6430e951ab635686430d5d45ce32786550ddd45c632186450ddd45be3d688e8a2db1a5c3a5516b8d1e1ab28b4d14f0d86239c37f88c58f5623128a7c3af229d457e1d5915ea2cf0cd48b2c3910539458e0fa81f7073945863b383bd0daa1e2a8a4c7652291457e3b285f90e3a1dca8a5c3c322951f5647187d4a2bb45341ef515b822207528acc83d102b238c40a515787f20fec2f151558afe13f428e5153a26e1c0a8a8c6c304b9453e2fc86c30ee9091e157824707720e728a6c8e11079452e154830ea29317e43b95147825606e28a2c1bb02ae07528a1c66f0d4922be33d84208def236c3f946f58dea193437b48458f5e2112409c7af10251e6e3cd88af0c81203e463880ea2830f443c8480b91da202a89fc10b004d44f60dd81d6a27713fc29f51398dfe1dd489bc8c111c3238c47047db91da1f6a3f1c8ab0fc516ee2dd84d28faf0de412e47ad8f5a1f5a89ac6e90e01) (ReplayFast.packedGroup 6 0x19bc3aa902a8a6f22e4803803120461c147f48059046e3fdc29b884b11ba1ecc45ec197010d1c1634981f30e0a08ba45cc69302e7115c0b94705a0460c8c1948ff71f6a066c02b92a90ce219bc803902b0ddb00c4215c5752406021a056d1fb0101028642d86ed113e22f2040d01500b6409c2158ff70e0a3fa4050864f0c861a3c34890290d624b540bb80810b6602b40cb90228b6705dc96d40ada04e1a3c814868d03de0fbc18080ad10aa216c46e889f10961fec112827d1e6e4b648038407094a03b478040ad8d1e1a4432686510c9e1a341f7842d0a8e4b648039029244a40b493a8fb5060240bc35686b10d1a07bc1f783e9015a213c425889f11ba22e43fd92d7044a3c0413b86e9094a0a9412a86c8815b36246c385b3080e16a43118627092e129490385e3015a3c0296cc46d0d594b56816868d03de016c1f792c120464a9c42a885311ba236c45887b10c82021c3838031005a40ac8038f6f0a720bac39b52c1a05a1a340f7805b07de4a1404387b30f76237441c88b110ba4b62050c0a12046065c02d92d50e0a3fa434692dd25821d2a96ec1970602016c0028fb5064a4b5681692a710a6236c3d880870062401c33886a6800b016c1f7854b085a214c42c88db11761ec43e980048143409c050817725aa4b6e949836ea5ab409c0508177250a1c147f4868d03de016c1f7830125aa40b435386490c961914338866f200e40ac38392db109e227c45987fb0c82089435892dca5b740b4815870706023fa434681ef07de409c2038409094a145c7808f6f25b6190445888dd0fea4b5c11292dda45240a296dd0271b12361c3589029205e011490e83e906e20abc1718335073a042c0558026a5b3190439e842ca5af1a340f787f5044a09f40768f36a5ab0c94969c1811f69028694287051fd21a3402d83ef010e1ecc3dd87b90f621ed446e8839113e236c46688b110961e7442e87fb0fa21fa4912842d0a8e0284960874f205a49d47da81a706de05bc2d983dd038e186c0f552c18c8e1a9a050c1ef0602089413b80a11f6a0c9481686a70c8a19bc379902b20521c1c35886408143151c05080ff02023dbc0d692b70b6a11b48038407094a3c0402281308e0b016c1f781f30d2a47241178fb506020c8c81692750a9e214c42c88db11761ec43e9870520460624002c087000a052a382c05b250a0604043442ba02a016c1f782371fd207cc34a822d254a4b04148827720523cdc342842b10a6215c46d88cd0f621f1406d8003032a021a256d025095a4b3c38252d18d6640a2967c693245719b4353468b83de0164047c68b2455023635986da80030234000808ea5970c8c11752c587da00c420451bf833e46fa95ec68f0de51c168128705095948be1fa922e8e0b4054336916d1fd21c1494292ad23e71a4435347058d1a07bc02d92bd044209dc1f7808923fa1ecc3dd87b111ba20e446d88b110ba47cc8168691255e195438286410dd61bcc81452bd80b60fbc3fe87f31072236c42e87b1085a0234044858b25034a148115239a5021b5a8b6c66d25511d463a783291f6912b6812902722da47ec81192bd1fd201649628ff7095a1ecc46e884b259646bc22b900707da00c420484070aea145429b850d094a40ac7b7902d1e020bac18580451f6a067c91c453787da1d42256c69307ee36246c3808d011206240c98029006249e47da8f6f200e115c3388421083e10dc27f8537095a15a42f152cb80b207bc3d987b911ba227c42587fb044618f4345902d235e115c8038751806210242ba85150ea240ac1758f6ea58b47ec8118059033602343d988dd10961ee444f87fb00b21d6481692c506020c14965856b1f694b160f78223043e1a1c13b86f520514af68fd90230d2607cc9628ff7045e0c8c816875525794b36127839ca5971a4c1fb84370e9e115c3859007258e40aa964c4570869480e901884aa58f00c42ba4751806210242ba850d205619bc3a852c5a3f6408c95ac75b257947ee34983f708c210d28b6d025202a47ec812805b250a02243dc889f0ff645b418092a11fd21a5495a868520524b0e8b886a6a56b016c812928501121ee444f87fb22da0c049508fe9258647f22d9c5b30b6e143423692b4a587409434a81f3045a4b0695282912052132c79b52bf8e161d22917c04d245d4af681592bb8cde4aa634a86a6a54307bc3468222a2db016c94280890f7620e442e83ef25523ed493a902d22da3fa434692a0a5531ec446d92a8a5731a548e452a9a55240b434491f31fd207cc34a822ea56f143429892b58812401a050c1470012071c05080cf01d23cda8b6c69522da4ad4342917320514ad61f792a1a54210b2954c5650e994a160148031005a3dbc803853107ea19c4917c46d0841482e0f78187060a482c04651fba02a016c813902325663fdc9178fe903e61a548e4822f1f6a0c8c0c4902d011a47ec953522fa046405402d83ef0d1a4ab491792b31fee016c19292850d224aa2959c7590eb640b481592b18d2247128b6c3ef0e9e45b42a390290d0a10b2957c3ef03de1a34111842d0602151c3a7522f9f6a152c0c4922f08594aa634681ef07de1ecc3dd87b911ba20e444f88b110ba1fec21682210a8e09dc95452ada02a408c02d902d254e214c46d87b125094aae42d929104414aa63a786550e0a1bcc32086b12051)) (q (ReplayFast.packedGroup 6 0x3a6480a87531179033e0168101019e021a3a9c177250a06b47b78101010e033c2a3854f205a0c8c3a64149a3f605222d9c4790d5905267fb901500a63a643f981492046066c3a98fe9046e16cc7da8071202a1a348118e9907de014c00087bb0f7220e444f885d0ff610b4950854706024a322d9c54b0b651d4e80a8e990fe6052481192b51fed05267fb8053029201dc0388fe91e6e4a140ca868d046e0fbc930808b04ee09f43dd87b9205220e444f868f10ba1fec216808f2542151c81683010ea505269428ff700a63ed43e681491fd11f360c3928682933fdc7da8187250a0fbc029800b002e021c3d9814911ba212c385c70b02611e76336808c8e1747a495b42d18d0a132c90f41499ede04040398f370d2a3fdc1f780530032006c3d987bb11ba20e442587cd10ba49d481682d108da401c067854725461434204811f058e18d433086652056487c813870b09964b4432f40cf8f62236c3e887bb107221743d988dd0f3a0fbc2168149085218fc067800885a31a548a182d08fe74054029922900ee01c40ae815b1fd23fdc74c82371e6e1fcc8118819205a1a340f7817700021eec3dc8839113e21743fd9225251608823f9c68d046e07bc0bb928524c2022c13b827d0f761ee48148839113e1fcc347885d0ff640b42af92ae8b670fbc2d95229a02a06dc0298ff71d323ed49148fe900e63cdc34a817700324a1404387b111b61f043e881c9251201cc79b869500a60c041138147000e03642659280a51308ac13b829325120372951cf6f254640ac333851708114a8e337870b0e6e1cc43a782af07760bd22d9c2370b654a1e11b808b24124802376c6710cde401c376902aa45308dc346920a8b671a342d99201860a4a82082c70b0e9502060408e99204a041451dc3f70d26119421a484f83e6460a2a2c19d013d15062a085c90a892066033920085a33dbc7fb902b05f60b1c51c4105a02a020474c902523f6041440c8fb525723fa4356847908e2408c803868d00ce05dc1f78099031e3dbc08582d1085a215446e884b01ea3c0401b857520560bac9274819903211e40c29022903305dc04f803f02f23dba168c5470a924a1c0b84105a04a020474c901523f61ab4238900708f2408c07a8f01006e041495c8fe90d1a03bc95690290d1e1a9c322866f205615d4914884e847b19bc8f74105a04a020474c901523f61ab4238900701ea3c0401b8099013a11e481183ef1f6a01942a581050d1a10b442a885911ba22ec42587d30aea40ac0e08f6f05d60db4180814b01fe04ba082d01520463ed42a58065204a020419b83ef1fd207cc34a822f06020c8c816857324ea287c42c823d0eaa22ec400902b0fa6231c0a58819020a04041688f6f05d628ea94ac68d03de0c041928225205a1ff494a92a6909f1a340f78f3700c20fbc4278849113e236c3fd8853044a10b495392a2a4ef1d3481647c580c20fbc2a581c9085a49dc42b8007119a1f1406b442187ea10822d9c5b308594ab603380f501de3c0479b80a3099609f490f929381b64a469348856a3f73fdc8fd86aca50340a491d86a6a3f711e48fd527991b61f42256c3f5009212b28f4c5310a6647a4803526785d614cc39b5201a54e16cc047c1ef011d233e35886c8917b1a9c356867108f9216e23086ac8e871a4c1fb846124cd1c1614891c68c6f194432980268b674a4442d44ad896a107a040d025010219848ed9279205a12b49008fe9046e3fdc02c86610c6a01fc80a85b32456193c32886ad117a08dc7fb85b30d5a198423690070cce40ac31b902e815f0a2c13180af04a518de1f487048b6740b402c86370c6a409c33186652056401c96c9023254e152442d8853113e236c46787b10e8640b402c8301061616cc7da8087005a3dbc175819f06d949e625692011fd208dc7fb86610c6a1a4429b86ab204e198c332902b200e1c2c23684572046405496e874aa403198495447f380b20c1c11187f311b61ec4000808903364a028f4c66720551d4602d92a68e1f1c3c1ce44ad895a4b3c31a901500b61d448f451fba566408a8f4c6610d4d12b68138665200e0fd42568693259112b631a901500b612b43a8c6950d223fa481692ad250a4802256c05b204e19948038663205619848f890230c721eec41c885d254e40b438584ac8c73065c00044ad8c7218d43dd87b91072227c42e87fb085a4abc2a3854b0ea23fa2040d025010212b2376c18900ae1bb2203c1890d120012040c0810cda101c8edc6930d4d101e0408537205a19b403f901500b61a2491586510c9a1a543478fe9046e3fdc3568407117b408c23e92a710b6214c44f88db0ff61ec445e929306d60dbc0bb8087005200b493c8f6f096a04ac21148bda04607bc180822504ee4a4c152827124f222f2203c2371fee40b420391db06163ed40d392daa3b716cc8f444078d5a11b4803928503de40b4344805b07de19b46c48d87060247a48fd827707aa08943fa87fd11ba20e4425885d080e49d424b8fb50db60c5c13791daa3f747ec81748b191ba22c432047818dae1b6c3c091daa3f705dc6c48d8707d20a941b8826f04c60abc1ce831d25a547a694281ef205240b4344805b2582021c3dd87b91072227c42e87fb244a1bac11247058ef247a439845378cda47ca056c1f3045d02060408693015a408c29b902d0d4e) (ReplayFast.packedGroup 6 0x1ac8d3926f013e06748bc86ad229d3dc67b8917f1e7a13148ef8f391e5619c4337861d1e66150428a8c7ca29f469c8a74f7198ee18747b8514f800a40648a78c7aa2f3001407a917922ff3db40e08efea2f3110c7b8cf7103823c0a8b9d1731e6d45a6085923f02e20f5c8a8c6172279453e2628f3a9e7b13142618f3c91c7238c818514b85261a6c1165029a052405c21e9008a053112422190049ed33da40e08ef89b0f186c2db47cf8f9e0022476ca4703ba283a471c44320312376350843691b71a4c21b48d5819a1e7a466d1571b0d231e3b2917e916b1d948b44231837608c22afc6970abd2166342885891670ec48a848ab87ea40a2454c3ef24e9227e03392008bcf1d942f3489d8ece475a3bbc7650eed081e0f68206840307b4100420583da0812201c3ed080510161f68404912f0ce48a5422583de089210fc1ef043d10b61f7842c844307bc11048958eca453a423c76522f11dce3b2877288530fbc214442f87de10ba3bac7650ee920a642388288fcb211c3f247d9908e1f62442c8ab115121de455888490db22ac43b4839915621b23d2c8390f491f2641c87c88f7720e43dd47a3913e1e8a435c8c710d5219646388649003231c400410991aa0422431c8d510c5205e46a8816905f238c41747a191c61e82433c8e310cd20c64768830903f23b440f487d919a21f23f4c8cd0fd11ef646e87bc8f33236c3cc4641916a1902419c8b30c81171644e85c4906322542e2482f912e17121bec83106f91f2e419837c8f4320bc1be41098f960422004c7a100111e663cc80088f471e8c00447a58f4a0022903c7790cea4a0a8fdc6550db147e6346806723d3131490f51d98d3210c2168c06105a1473e2ce925ca39b019c9504751888e1d4217fc3f705fd085e0f882168e2b1da438a51cb87f6481a8dbc06724491e263b38788a35b0fd48e6519b87a6473a219c079086512ce1fa84b2a3170fd48e5518380f246b2089c1bd0225094e0fa8252845b07cc116422b83e608aa24ac3f9092908560f88214842307c4108421383e2084a114c1f3045110761fa841c88470fd421146bd8ed61af23c3c7670f0d1e163b387848f071d9c3c1443787ee10da15dc1f70575142e1fd850a841f07c410741d38376074a0ecc1bb03b107460dd81d08f171d9c3c551498766452220fc3f5083d106e1fa841a865301dc19447b98d3a1ee28b0c077257102be0fa80ae8e0b01cc382502f80f6462a816c3f5236d40ae3029160a05312c420f5027804e1944116502589fe15b2811c14f004d405616f839ca00f118c8d2489b80de463a41ac5c506fa20d444d4ff78d324692199c46307ee158419944ad8cee12b27f4c6170b6d091e1ea8246906b22ac41a4fb580da1f4a3fec8390ff93dbe24884bc862b0c541ce4f378d2e1d223c0c6750f013c06021846f24dd0ca60f98329233508c60f9823103a13a6613b816f038e03726c4c1f306461a7c115422f83e608bc11683152351214e42988db0f62021a3e9c1f30fa5220647188809b0f47642f181110a1522f600e8136917701ec8c6455f8abe1d22204c3ed0811088e0f78222815f1adc057489987760e72446c32106dd21660f782d104fa4aaa40cc1f31031212e29881ad0b6920b62a885c5111a235444c48198642460a3f9c075231d1f4e34f92ca8fa31ad42f147c1a3f21f023e2d2030115101e0d48406800b409438580048e8701e43a145278a4e178a3dcc3f700f215ac21b443587ee01bc21a4753838e05b23a7c8db0f811c2e21d86ac8ddb007407445b38356101e01f809e85af14bc2da40cf8ce2033a0a4c43b0d49001e0038146819f14c4917408191da20b41be4005a04a0204002806f1d3201e47da869310b6408c37686a680a708dc90540058102014c812901507de0524002806b00da01a47da8fe91e6e1a3406785b32046152c216885911761f4c0e48185029a0c0496d428d830a1f12067c1c9251d0016812808102923a640678fe9202a0b5c002840700e2014c005801703163dbc14692da85c71934353428d86020c7418b828d06c604ba146cf370d1a07bc6c48d8706e20b8c1ce870b044a1ff441c885d05a240a4347828d0d721bca385cd891b0e09dc152929901f9101e00280711e6e0b5c0678fe91d320524029870b080e214c46d87b120463a6480a80870062401c338902f07d20dbc8f792972529101e8119015254e101a385d015250a021c3dd883910ba0b44814829b8d1e4b0a002ce991f6a06040678fb51fd20a6c80a868d2046001474c429b9d324a14067807d05ae40541f780530016005c04387b311ba212c14d870b1edd0b5e0bb90151d32052402982d7034e05740ad819f20463dbc01680870f7620e442e92a724ed0b5e0678fe902923ed403e82d71d324054346902302ee0016002830b080f40b434888bc85af06b47b7829b81da070478040cf9d320524029807700e61d4c03b8fb50f72408c0398f3702921a5480a80530032152c0c48d891b0e1d3c06780031ede101c1b6836f04560b5c17183d104ee0e7414d90290f9b132c94982d0880f0c04191840720591ee603b8fb50302052494280731e6e01dc7da8695202a014c00c874f87de36246c380870f7620e442e927505a240b4814832306da0dbc11583b507a20a6c1ce82d705663dbc3a78547019d1d4e79b8fb50d2a))) (q (q (ReplayFast.packedGroup 6 0x21ee7b98009087600143a9813f08e203d430e91f910ba1ff442b92690d1a131402f84ef092e21ec43f849f093a3c1c33691ef0d4e3c24326827d0db60894151929e90ff017c77e80a30946036c806827d0cda47bc807487b90fe3bec24f849d10f521fe7f9875b0eb24044958901290f73c1c3ac866d23e63c2a3a9c05f001204fc238846508f210ec0029017200a4a143a98ff51ee6024c07a8eff014600dc24f917f10f63ecc60881c9203a1a3c8f786610c8a479c379884904ee1d3c06b487b800a401477f849f247e45a48df831d227a171c2e984b919511d4e3ad8759203e4ac4810413f8ea604fc80d8fec827f04fc43d80088ea704fc00487531f6221ee818846320311d4e0d29030827f3eb47b887531fda0014004857907fa11ec03780f5027e10ec02f887e8ea700242bc8fad1ee20ff423d806f0876001443d813f1fda017c0f780f50ea521ee00485791f5a3dc41fe847b034621ea7d6c005098a3efc7b9901b1f5a152c52ac18514a9406e0048061000a131421d91f910ae49a407a8fafa44a3eba7dfcf731f633fb40028061098a0fbc004843b03de47e442b885d24d21e927b9c09d00113dc6805800908b24062277d1b723fe13ba7b5c5150809361e8b48a568f4b01ac07a8f05014603640e3816d247e03fc7b980330f4931d62ff8782982315e40028fb303923daa5e2c31702e121fe78292250146127c30e80d910fe13ba525c2eb0a751d4e78280370ea6143428a8f73007e47523a9c3ed0146127c3a9884908091e6634c918e8ea71d3c3cc80d901fe1d4a0a0c1410f3d21ee21c9178858f17f425b413f8992463c34c903a8013292c0028009058e21ec0368f711e5a237479a8f3b254a3cf409f4a4b90f601b416380091ee2292c04f803d007e2374002928b254a407409f4a4b90f601b446e82c700123dc40028fb914964062092c1250225292e262813f827e292a4cfc667081121ee356887a827f31d409f813d18222f1455e487b9e764a0400292611fda001400482c72502267c07a887b149601748fc885724d2361c7d7c0d901463c126c3c2c7027a31d243dc05d1dfe07240518a4b01b205e40c2874f1eda405c43d803f2036361c277499f9ee23ee2163c99f0d5a0b1c03688dd001200149008043013d1f1e1bf8334885f010c338841e858f1ab494080051ee20024163842f0f8e3fea425c5d30c5d1f1e3e380f51e091f1e900884b03823dca217d2010086027c00b8fed1f72017418280f52032489478284c50306028c06c87c724be051c080929b1ee50b1e0048005058e10bc79d8f3924ee110c79a42c7858e010c471c06d013d10be00480051ee24a0447182c70ce210ba43fc7c910fd10be002925d0392017447191df01ea407493a80a301b249a442b87f71ed6110c7f590330d1a09f42178225027e283451583d903a13dae80b9285030a295c9478a0c940f0724503400981ea002263bc3d303a12f161eb81d0974f2f140a28ba6846301b434a823098df0ad408940098012267e3568f3a801300147b8800918de06ac63b92812516267c262917e8c7718ec8f3499f933e268404b80911f5d3cae94880d898ef4a048bf843d1dfa07047b54c6f80123dc463b8f2d1e723cac79a854b1e7600141638f331dda127c6378f391f7e1874336924d19093cae03788db1e753bde29e85d9097131de8149277000a00241638f7118ee405c7db84c5039231d455e854f03a240d41eb874c98ef0014814927700120b1c7b88ef71e564a140e48c7722d6407263bcc77251e2af277bc0051dee3ecc7d8861d098a127c63b8c6d250f17f425c920b8ba618aa8d5c06d229540a60028f7100120b1c94092869e5713142a58c74858f40a403788db241640c2004c2c71dda00240d58f2a80130b1c0048f3b0ce23efe79c8f711e5a49dc79a854b000a477c79e8c74858f1ab4004804307ea3dc40029281251206ac0d7927b05f645fc262899f17e202441638faf9ec6072455e4f6383a617448d542c79ec63ebc1638fbea5174a2c77b528f8c2e074a946c1c11ed94a2e0e08f62a5133dc4002928100124a1e80c84c518ea40c42a58fb8a50b187480b501d8992131480e52838a7222ba940c06f234d45e68bc8ffaa4ef01bc46d52759dfe110c78151ab83a2074c1c4838b0ba6044c8d540098d5a002292ecfb708863eca004cf71000a4974037806d00123cea92ecf3b1ee200148d388e3035606bc93d8ffb05f600247dc81c9245e406481e8f73098a0b1c54c522f83a20a3c1eb8228a4531244059400991c606bc7fd81ab02ee40641f780611f723c147f68f73060a04040e480a3006607bc0a3925f0011459e1ea9166a44b07247dc514f83923eb27f4c49f23cd1f0e03084c51df23f9491780a301b21f0c934918510ae479c31a921e9ee349748a7800f2452489401f803d000a01ac0b8816d07ae236c89e86171fd23dc2914c06b244a236c8a78043001e001481481a502da05c41eb8fe9227948968a79229244a00fc01e800524c23bb4795c1c11e5549862629018a44b4974035914f001e05c40b683d7000a010c9128a4b227a185c0f38c76a4bb025c8a7522580d64892917cef9093e3f92914c06b234d3bee7f9849f1df548968d39201a4024062905c4492015480621e900aa037125c24f84a3200a406c8ebc677083d45e63ac903ea29f) (ReplayFast.packedGroup 6 0x5ec0c98fdd0e8644326c3c7b3230a46c48d790f908c2127c0a3910c8f9b13047728705238e3d7413b805501461f3486d84ef010e1ec43a78d8689df13047728f6d09823b948b087432132066c8864149a24e052479284ef1ed114d62608ee5117214d485e844b21f13dc62608ee5088a110487c925521793da62608ee51ed2445c1239043046a08e4838909922c23db60c08fdc848f13047728e651cc219cc10a821307723db47ee824720e208dc84c825f1ee1091e03b82469ee33db47ee81771cca398416a839d07c20c741b74f6d89823b940c3817b21320b9c7d34f6989823b940158f6921b63db47ae8055010e1ecc3d887bd0e9e3dc488b42e184ce0b841074f7189823b9405180551ee2410c11a907100f6471c13b8d8781b613246c34f718d261304772802b0ce6084c12a80bb092e3dc485e849f21f211743544f7188ae107a7b6c4c11dca00ac88b870520e208d402c82372086021c84c86730f6608548c282e922561a4c35588b908c242f42ba910c9ed71a841164f6989823b9442990f91e6f3cdc7a0c0f31eb93cf612f839c9e6f00ac14648538d0a016c01584c310a6487a79acf39051b015479a414989823b9479b9043046a41c488b87051eba015411c909922c23f740179127029219c485e81811e7a09dc07c90f90992112c06e87c1010d05262608ee50e0a3d7402a91611fba1a54893818103923cf413b828d015a0c0400387b10292021a79ed1611fba130477281810e0a471c03d8f3d21b53cfe8b08fdd0e0a1a548938e651cc208bc03d90db1e723cf67ae84c11dca015407c90f9088a3cd279cc4c103023b92146d1270e0a3d7403d90db09961a142608ee522c23f7434a8277051a43e422282d110ae49a406e428d8d5210ec239828d22193cde88b826900b93cd642982d09e6700e416182049e63018c18282229e5f158c9404f2d8cfa0852795c5c70ae13c2e32191a49e0f031c0be4f05825644ea781c15302253bf603581a3013d01763398212800f01743a79279000e035a77dc5d10c553a6601d866b159a0b0c42887a70409361e8d890f8959b14542044a558a96110c21642478d2a19cc056822d042a091c1094a3b8cfe08524e2c67f042513062608fa701ea21fe0e08f2490f709a410947c387d244ba3d2c041041d13be21d86ad222d130601f84c1221a06ac27790db00de118c04f44ef8982443401f80ef1eba018407d80f521f23c9426287a50f8641c48d584ef05a2449a3e1c4c1221a03ec87c87a501de3d7426280f51e4a018401f84ef23f11e9621e91170a5b033c85e44ef8146215c93480d903923f749378479222d13060778f5d007e13047ee819d0a5a436c030806b01f603d487c8f250c3a110c26280a324da13bc83891ab224e0b4442b926901b609dc8e3911689df131422184ef093e42f423891168a5b01ac04f8465222d130626080fb21f1130688b80ef1eba072407a8f250146130486d852780de28ea260c05d088613142a58f2b085112ee3d987b123661bdc10282030442088c1d482bf04820f243d08821061d05f625d85cb0981051e01c8f6a827f14b429340a1820205f40a34009814204fc0028d871e6a3dcc3d28f2d00123ce42a591ab1e7a2952004c00901421f0a3d2c0a1027e002443d83291e823cec8b087591e61099613286b714a518ee15782f489e31a7c11642b7856e1c52118c24f0cbd028609f80a11f6a21fc0368009087618ec23c869522c208b41188277254a001426284f1206a21f47db463b814218ec0d78009027e3ed4002887f00da10ec81f8061098a1a2490f885724d21e94917887d1f711e961908e99045118ee09f80a11f6a001443f84c500da18ec81a903707d21e947db922f10fb07242a78acc8f4b068c446463b827e02847da903f10fe018400284c507de002421d92a70a92215c42e89c524d2027407a87a51f5d028643f813f001210ec31d8479014113c691584f0814301b434a822d04ee00148a5922b01420ca477d84f1898a187477e885724d221f406e84f11f7a1bec7dd4efd80c20b44214854b1f79028634a922b00da452c116827700c2131477e8ff920023ffc7fe92a70d121bec35880a09dfb3bf481a875b2576412277ec7591df518ee004813f00da21fc77e846f000a018426283ef0876452c805903b05a2215442b885d230a49a431d4efd8876452c81891790d3e0ca4116827720763ee4342828c9df701b434a822d04ee01842628efb05a2215c93480db014603d4781463b8876027407a8faf1e0a1e9401b849f0c753bee8a590329df309dc06e4eed8a72108a608c64d0dad294e055825281bb017406e487f801221fc529901908f2405a529c46308ca40c243fc005001204fc2bc806d22963dcc5299019203a11c4608916110fe06647fa4d87827e294e036918c90ff00149428d87200a405c00292851eda145452b8a530bf61ce42e8853c8ea71a3c91540dd8392037209fc13f00121d4c43dcf390f8711e479d4753827e3cbc00480050ea63cd430e843b01ea3bb479d84711e66127c2778f3d23de191c3378f3f0eaa3cdc7a047538012119479d413f800a002409f84650ea63f9c2388fe508763dcc04980f51df200dc3e18f69038e48fc8a7475380be002409f847108f210ec0028753098a47e442b926910f6402407a8f030146127c06c81df09dd)) (q (ReplayFast.packedGroup 6 0x15405090bd006202243d991b3230a00b408581a1221a15d489581490ab2479c42990430406081415e8137008a02e47924149814242f4016866b0ab2410a084c37d02121e7a06cc20505e6410a067c4c11dca028485e9117089643e42268f6d22190286016804d01a2028488680cf222d034601687cd20e213047728235046e410c84c8149222d02860508f25005a445c27790f9045e034426086391dc9034688b87b123ca0284792802d0f9a41c47ae80030ce213bc87c822f23f205cc86d40a1a22e3d742608ee5005600b402687cd20e20154067910d01a2436c3468447014211a487c8e65098a21748fe87bb046a021c1239042814319c405040d18ce2115c050d1df000500b63e6907109823b947ae80551f4e00b40689099046e064404287b3014246147ee80d90c6a1a3486d911700f21d0c88682e1005a113456640d99eba130477280550f9a41c47d3802d01a2426411b8191010a02847ee87b123ca1bdc3d991850442088c13c827b0606445c21490bd07da070c87c844b23f2436c3a1910d1d322b340a390430cc2127c06c81031e4910a67d387cd20e213047728f5d01a2426411b91170ce2000c34784c11dca00b402a8191010a1ec48f28f35038703e443f40a18f6249e437b87b303de3cc418281010c7a087c46a80a0822f19fc02782128207011c10940d989823b947d3802d0f9a41c40689099046e3d7402a8191010a1edc44987b10e9e47943d987bd03de398c12a82691e4a028c05d879f092e127c24c84a10386040c08b90bd106e40b42e2843b098e47e406c90db0c22183422a859b221903467d380d1222d05ee33f852c81a31304772842902f6436c3e690711e82410c11a80030d1e00b47ae80551ee2034404444298f9a41c42608ee51e82410c11a802d1eba0154068870b011505ce22b91de81a31c2c00187b123ca1bdc3d991850f9a41c42608ee51e82410c11a868f066e00b40f78f5d00aa398c21490db07de1a348fc91b7044243e413b80d10de61e7c322810102e612ec33590bc885310a442d910c88531304772802d085219843388f3e9e83000c33991ee9e7f2b3485e4f398096052279bc6192279214e2608ee500621434299885308113cd687c86a51ccb130477280550876115c8f490da9b0f011409b40078392001a455c077239120d644585508ff7012420e45698ad2463a31fc67f009e108a214d1ef0005050690f842901b218fc0a047f7a476000a3e6c00305261f0e37a80028f83195432287368cd300ac044455d82160b9c09a455980960bcc796453585d20852296c04f084114462ae85590bc5000e001911689df19c4234839e89370134941439f809222aa170d1b9217908be2608ee5089e112c296910c829319cc06ec2e70429029616286690409000e35680dd20860e7c21d84c11dca000c792802b014a052489380890f66461415f822f21790afe3358fe881bb130477280031e4a0524893870b057e1a0434990db01ba0b8487c439fa1f21c2c22e90db05c3449c34284c11dca000c792802b029247f42658f40857f19cc353422f88ae436c0f6c68501b905ce23486a881bb00ac3e640db891e1af2053c8510f760222052c4c11dca016402a90710e0a3d72001c0f921f2052489384c11dca029484c80a720e21a543828f5d00aa132406e81ed221a066c00087b30f6246148f2874f05a2436c03d91c704ee036c00191c5225615d40b990bc83db130477287051eba015434a8149224e07b485e803101121ec48f282d110b6436a0f6c67123e1037626080dd1dc9029e84c8149224e130477280590d0e03b47ae84c904fa08843fb87fb24d249c406d8003014e0214225844f032242f488680cf1f4d0376222853521b502963e190f90e16449c2608ee51cca3984052826904da410c01781ed20e21a54382916101ba3d747ee8f3521b507b62608ee521f21c2c0528269208600bc12a8149224e0164343808909823b9402c802f0f661ec48d986f70402088c15e8f7283971a4c22b9142814b02940e5822f1e7e07b4838422f89823b94014802f0426410a0e5c70b014a052489384c11dca399473086430ce6410c0178d8721b603740e5907081bb01ec11740a58292449c2608ee5014a0b84821802f1b0e436c0f690710e0a458403d8f5d1fba471c2778055099209dc04587c101b907b60a4912709823b940e5c0a701da3d72053c68700b209f40449209044102961cf837f07020cdc0a4912709823b94731800b005201240238045217a410c7d3866b1b0e436c349817b014a41c402c868701161ecc25d91b30276081419a82bd06d5029633581ed07da13047728e630e0a471c05691611eba09dc1808fdd00aa040404587b30f6246148d9879f24f2001c8f38409040a029c052814b0c22072c24d8511057e20d26c3c149224e130477286850f9b130c8fe4149a24e130477281490052445c38587cd1e4a01240238045217a410c7d38235047219ac83890990d2a1c148b08f5d1fba015479c8087051a1ecc86d918508122b3428b910d225611848a14853889a44323e6d1170052002c2608ee50f9a41c411a9043009e012c85e8fa71b0e436c79b90f90316214a79bc7cd20e2361c86d84c11dca3db488681931e6d3dce180836a9edb11cc3564d8782f6130477280591b0e021a7b4c69308c21aaa0bdc4c11dca) (q (ReplayFast.packedGroup 6 0x2dba6c3c67b083d333e34d822a997722c442a4c2da2ba216a5ecc4df226921de27e85f30e3e04743b1851d10ee235a5ccc50302252e3e44387af05a52e2e3ec8886970b211446c4b7d8c2603540e64b6f859e205c472877294b31b04518d1530edd284627f856e861b08641864a0784f218c24cfc6150b4a18b246ac48909a5226690584bc912704ac17c487f91d221ae442861e90b717c442348538c2e4512416c6c3112a1fde925825a8f970aa410c87cb101e0a023dec3d90f791bb634e843084f30a8c13c44298dda134a160c8e1108d09e627b84d904f21e3466d82c119550b862f8871b0ee50b062fa8b9b0bce239c4358cbd0d8e17d424482c084f71c6c8a4427985c20ed427b827b0bf622746558cdb04f20c0e1e980f322a109e607984f704f617ec17083b5113a1b7415080f904f109ee27b82a104f617fc214830301e603e436e827919b50c0e079919a84f713dc65584d909f209ec27b82e10fee0c0c42985f50eca1b7441680f910b520b65b78b7d170a2e3c5c5857d0912183c3a0842709fa20b242dc6c701723c9a429ccbb191e30b45cc8cc5199e12241ff857d0bde183c3a0842709fa154442d888a84f32bbc65e8b9b17b6035413c430389b213e427b827b05c21fdc66d8cc709b213e427b86150c5a16942bc84290e360c0c429485b90ce02e425447f7876a1e1c8c387250e561c5c35f86db083619343a587f70c2a18b42bc85a510a7324465e8cab198e299424485ef07fe129c4348883023614823fbc431192230bc65e8cab198e33441ff8741084e429a170c27b185e13e427b827b05c217fc3c683b70f0e461c33a86db0caa1ad432687670e6e1d2c3a18cbd1922334421887410fed20de21390de8fef109c70987f70c4220362c390ce8fef18b4292c5250bc50b8627b8cab19b632f45cd8c0107621b1c2fa848909b21c7417087768f9b0aa404047438c2a1d0a3e2c3a90bde02e43e1c11d03891ef607391508f6f16ac2fd862c8e87167431646eda342073231ed0530c731a541154635902621e22e2c7a911c910d634e84348b3720e4474452d8cfa0842287c8e50f521d8a277cf5303923f3a263c4950bc51306473886b095512ee29f853b094301348eb44998096083a214c4f719550c0e3638b9a85c3239c43582c1817212aa13dc3cf09ee13e407980fb054603e48a882c1158229d43568a89158e02e41708ac7151239ec0418a1104460edc13d42e1958e2a243c6827b8dba09ec57642c181f20a8415180f309ee13e4181878d0d5a1b7417082c11dde2e6c05c8caa860703e415082a301e613dc1be83031eb50e7e3638f2686fb13e435643318ce60842181c30304460cc406a81db14b10cc60ed8a3086070edc36e82e1058303545df8b6705822f62170c6dd170a325c65d82c1817209ee3638f1e84f302e43638ef0845f01e48d34223879e0d9c1f5421f8ce6070e020821282e7119493b414d83223ccc3f68000829301c489f410d8e6e1cc415788988213043415d402d80e21bb40ba4003805a000c14c87c281b31e84406828481a301d47fb40cf8062066c3e285748143145c4cf40538cfe119c1cf402d89823b943e69071005a014c11a80d10096410a029c4c11dca028485e8031005a3d7402a8003019e02243d9918500a603640d6910d0aea44ac11e911681b3445c3e6907109823b947ae8055019e028485e803101121ec437b80d904460c0402987b3236600b479c904306da19ac15e820481b3014c06784c11dca3d7402a80a1217a00c404487b3236600b431a91171e72410c10282bd06da130477280a1217a00c40678f5d00aa02243e69071222e1a043d886f70602087c13b87f70d4d014e06784c11dca3d7402a80a1217a00c404487b10dee1ecc8d9918507da00b408a87cd20e207bc731909902e6014c1808331065a0ad411191cd043e036409d82a7055e18d486d827904f6102488b850d0e8604d48868d870096143c792904301460814160810880a705cc0298149045e44f4117802d0216033c2608ee51eba015405090bd006202243d886f70f9a41c4001861902e201e486d868d05c208820a4c02d00a6068488680cf09823b947ae8055014242f401880890f6646142ba912b029200b408581c281b300b406784c11dca3d7402a80a1217a00c404487b3230a068488685752256052442980d902161ec437b87cd20e2473486d911700f2361c8d880fc80a7426406784c11dca3d7402a80a1217a00c404487b124f21bdc3e690711fba227c182805321b61a0488b814d21321f348388fdd060a1304772818702e63d740e88a0682e7426406784c11dca3d7402a80a1217a00c404487b10dee1f34838800302e63f74182821f05c309dc37a417382e60b8411783d90f850b8600183d50de905ce84c80cf09823b947ae8055014242f401880890f6249e437b87cd20e205cc7ee889f060a014c86d8681222e05360bb81c9036e053423085470861070e06c88530385091e32a8736838700b40e18136845f00b408580cf09823b947ae8055014242f401880890f6247943e6907102d605bc03c854721b61a3421640d98292033c2608ee51eba015405090bd006202243d991b3005a0af406c41c389823b9405090bd0062033c7ae805501121ecc8c291e7236600b4025804520863c9405c820282e7033c2608ee51eba) (ReplayFast.packedGroup 6 0x36220a0ccff1c0e11141108d43098a050c6c8802f037608e48fe86850d1a39646d9829314e22c140668140829b06f40df81f300f6009a030c0b71a4e03d467f8e4500c237546f6842f1c0e10f426c81bb047a11f464940618442350c6f6842f1c0e10f403081431b2219ac26c85cf0bc212dc05b8d27037e08e40a6842d1ab6095402280c8847b08846a18ded085e381c21e84c50286364401d8e670376324c1c285cf07d229140bb85af051a1e5c72c823d0f1510be0a18d911bda19ac01d84d90b9e178425b82211a8602dc69381bf01ea33fc2258055085e022421687b304aa46148d980c908120814022811d1ab510be0a18d91046a08e46d98e4525463752216c66b007648141014221816e03b46934143816e349c26c8269008e17842e781bf0192271425b40b7885e350c52a80b7251236ca05bc95319fe02dc11b8e451baa088479c874e816f08840f8895319fe10bc6a184d90bc2173c05a84bd037a06fc05b91bd1bda127c4a0802700961d3a05bc02b00b202243d891e50dee1ecc0f785e10b9e02d425e81bb00ea01c47038d7907de1a348e6842d028a050c53780b70f3d08861108e44a5130a449444221885e350c11087051b6508866c892951bda29544a98cff046a088252ac953253e33fa110c95319fe0164015842f1a8606ec04487b10dee479464981bb08ae11b47038e350d1a473452a842d04420c046bc854704ee00b294ac95319fe00ac2178d4308960afc42887050f7636cc02c89af846a02224a9c42f01de350a217d29519fe10bc26484c51cb2381c34c806f234a1194722442fa52a33fc26c85e10b9e02d425e895300de381c4d78ded012610bc72249af893e10f40498c6c92a74a5467f84d90bc2173c05a84bd037a06fc4a98ded093e26bc9524953816a0e5c0de8385037e49548de89af04ea02e44a952a59362009c01f874f8382356a0a0c29300aa452c69d80771c0e35e41f784c5030e021c3d987b123ca1d3c0a052a3a2c21a542eb85dd00f61f4c8d2918f08c215c2950c077064208a294fc4450896381c94dce45117237b294bc535042a0b9c29f529580fe032c05a84d901f94a4e2d785a5086129160dd9293155e076c522529383ca07745065291801603a2945c1df15594a260df81bb00e603a2539cb2d03ba29ca942c5f907661dd2930cd391c1713242628e0aa17b06f40df81bb1926026404e8027120b06ec48288f903b6246a482c1e512093dae0dd926103ca42f269dc07b1ed534e62f085d70b9e177469d8d45098634e2941c33506dd1f3e0de929a83db11140f6411f8f9e047a93bc66d0d5149c66f492711c0546be324864b004d11ae33b804308d646ba93ac6570c9213d436d5271887e38c2930c1bb123a497e0ef8992a4bb1acc95e5255837a06fc1fa8043004d493621e8de89a33241c0ed892c8fdb06f40df8d15237a3462100c7ed040148fe0c882c3147148be8ba8570a413119c9044d19805600c468c522596ee077c53e4d15805e00ac68a52018cee4802904c52f08354806257808ca3ff0fd41fb8480949706f42e785dd0262292c09751e986461d2a8dfc1bd0376158c0b651b98cee119c8d7c4af083d466e11b819b0115264649581dd132118de0de81bf0c6d02163f68084a2ff06ec64940a7814e479a6cbc7551b2d45e62b0832e913b180c1dd889ca2df0ba410851698cee19d429d416782c6059c013515d89fe167c29e514f87ea0fe425b513f8e4a1cac32f512f87ae18640b481d4a257193c3218736a24f121423e8693231d445e1eb815703a1443630c815903a51eae26787ab111d43e630c815903a9437e1eb816503a118363068abaa1b70f4c3ca50cfa1523b2c22090c2a17b241c0f188f0920b23bc0f189049ebb112c770458189fa160428e45e78bd221fc2f34c9399263d74561481789fa20c23b8c15d036d096e38e83b10d861dc447288e7102e201412d509989ee4922838c7910c59412630a85a50c55320638e871f1901324e6498c90a00b17fc80250438d3e08aa81bc5eb108d40d61db878d04453dc61db918699272b0c7b88c9316fd40761da836907d5405e03982289927324c1509017203940a612086c5204302e412e501d8d5a3ef280bd0171775404612080d50509324e808878d203a324a80fc7b911ba0cb280ec2a10d862eec44a90171fb93d567ea81c91ea9406e2fc871b09fa3e9e7d388e4a02f1ba463d42d3875207ec1aa82d2a02719e4109501183be3232214c3cd0dd2184c24480d50851403606a8635850a18d426950098f1a1e1c8c382478cea091c36d50058f1a461a800c5f50ee93ff63ae91489fe701dc1144fe98cf208423f1c7e310213f9e10c827e9f733ee48b781c48e8717ec3a14fe5895616fc30f425b83f6096c1bd82cc9fbb239c46286fc9f7f084433e86790f153ef637a911e9f77090412e4fb98d8e17d43bb4fb78bea179a7d9c48909553ec627e857f0aa93ebe30a862e9f5b1ebc46c4fa7910614727b9c22724813dc67b88ac28abf0cac196815f0abd333e18082190692413c66790909ee30a8c7aec1dd18793d0607780b29e7f13dc2fe862a9e6b030c05e80269e630abc17c4f2589ee031c36a88989de3174c25e4eef89723b9633b84209d3345743b94e658f5e221a5b7c72116dd398e1ef914d0ee9166e2cd84a69c2712242534b6f875a))))) (q (q (q (ReplayFast.packedGroup 6 0x11940f99255015a2414036838d0726248c8c6446583e601b492a919d24e1117634a927682e70534232842f0d5a05ca0a6c465085e175c2e7814d02e611dc23884790c5617842e780f5013a024c22e414d829a01b421d846b0f3a175c2e780fb10f911ae8d592890f3a01b421d846b08ea11e42d78a4524c23882232c0b70d1211946e8414d87ee02640a649238ac645e23cec06d0542026431b822c88cb46ac03685d70b9e19b434a91c70e0a1aa469a843b08ee119423c8dc91c1618ac6e6861d13920a8485e4689816e1a240778d348d1302dc6e8879d00d6032c6d085e1072e0e342e780fb01ea372468b89230d120a746ec827d099225a45b19255017212e45de492381f637240de81bf053e0a8c92e8dd904fa1324522896b12d2025c013479d816e374433685d70b9e35b40e480fb0f3a477c344843b012611e4151887d8c5611aa3cecdc9019636841cb838d03760a746ec827d09922a3a344c0f501f619b48ef879d08e2478a139c67904e6084a235d0bd08d616e60ee925e88d706ec22cc91d03d224b20b9cd8d046636ba05bc0b7034606bc2eb85dd0d1211643368465245e05ca22cc689016e06bc71884591bd206ec04e80fb1926112471044598b7202dc0d181af0bae173c0dd846b24aa11643158c9301de06ec2ca8d751a7e072449546898b7202dc344866d0d5a026c31b86a68d1302dc04e80b7035e06ec649927108d6380c71884431c4116e604880b688bf132c43e417f84fa132c5d38a8e816f05fc05b8397071a06ec034806d00de01ac6998d6b1ae235d43a98d7b053a09f42658a8f03b628aa0bfc0b70bc2175c2e785dd01ea05fc2dc86891aea0c9422f856d1e02248c23a85a308bb12e421d809908ba1e7c36d82a31ed642f2491c1bb1926241607d8e21249a380a22fc0b702fe35d407a81bb237e38c422f809f192603ec0218e21089237a222fcd231c6217842eb85cf0376117c22c84b90c5638846f4849f0c3a2b140ed8a4e8d1306f40dd816b1ae916e60de81bb02da35d20bfc1bd071a0e4c0dd866d23e605fc0b686a70b721a5419a45b986de0fa46be442f808205020bfc6ad0bae177423284790ad902de21780b70c8a193435985b901f6002c01e803f008606ec04c8c930d5203bc15191a5148a49c469c817f1c161a222dcc42f016e193432280fb001600f401f8041008606ec491809919261aa407785b9234a49c205bc42f016e178402185cf007a00fc07d84b900820e141c989050a69248e2f083850bae173c1c984b90c5e24161f486dd06e21de417e474f8cda1b6a2dcc5e10b9e12e40dd8c9302fe05e434486ad0b711a260e08d1e8b7306ec69f81c9141e139c505417f9a9a354c21e8d4f1aae19b47b440b7885e00f401f8041008617842eb85cf01f6026407782a309721a2432186d70e9e1de431786ad06e20dbc44e85b902fe1a7405b417f82760e341c9817e8e9f0e141c9921082ff0cd4350817e8d1310bc01f8041070a0e4c344867524211a261c283930dae48440088013227e0dc2217c5e10b9e03ec0a080ef085e027c07a863708ba1a243a784b90f3e1b6c14f809f0c6e1d3c482845d0f3e17842e784b90dae027c21d81bd070a175c1c98371217a18bc39c877902620bf2482c5d70b9e0fdc9228a451ed634e43158e0b08f238823cfc1bd037e46ba3a7c5d70b9e11bc92a862b12091a260dd82a105460fa4915853523c6495422c92451c4234fc0e48e0b124514d61c285cf0dba1b6c33a878688bb06f40df86570cb2009a217c06f01de03ec04986ad085e06ec7108c931a7e072470184c5087a28346f487cf23c110be2eb85cf037618ac7108d3f039238c40c2861d141d05fe2eb813b0bba15dc0dd8e211c0634fc72784c510f902de2ee85cf0a7a175c09d856f1aae37a470180b71c6105061359012816f152c28a817f14b9018605b80611c4a050467f84771c89050605b80611c4a14d40a08ded016e10ec21787b3230a1ec48f2845d1c0e01fc71a8481258e1d4472e92b11cc110be22e8e0700b605046f6842f1b2200ec05b843b00c238940438e451eda065c71a445d816e018422e8e24800321443dd8000885f02dc0308e25085e381c22ec45d1c8910be05b80611c4a10bc71a853588e63912217c42f008233fc02d804b1ab600a405b843b0326021c21780b7008210940a08579090219cc67f85350f6110be05b8e4500c238942398e350d1219cc10a82e91baa1d64217468980c2389405b8e4508ee33fc22e8e07028237b42398e350ce610ec72e92c7109214d68f28751085f47cc730423d8cfa14d20a0c0611c4a02dc2348e44816f0184712814122fe08f46a1807500d202da11ed17f02820184712823d1af201ac03c80b799fe381c22380b6847b0184712823d01f633fa11ec42f02760504065807f00fa08f494d442fa2fe08f46f6814100f601b47038cff088e391471a86710d2a47c211ec1bb19260184712823d19fe113405bc0b71c8908f603080fb1c4905060a08e44844319ec90441438a5e1cda0a0c0611c4a03ec67f91b11c0e06ec6498447016f3db471a4061816e349c07a8061028222e472241418442350c67f80550286364401780611c0e131422281411baa08f48fe921f046a21746d98e450f761a54455867123e2021c6bc81891c6908f6342868d0d1239646d98e610526) (ReplayFast.packedGroup 6 0x85a3f6c3d321f1047e30b85ab0c5900ce0518033023d1f4e0ab83d706551f3e89e8c928f130e9c17043138daa1e22188c31306ee0c423d5c60f09fa1eac2a947b1809a3bb23cfc67524711e76314878e8e9f0af4370463799f618dc3a980608c6f18dc348922b00c11a2603880e88c6f1d3c681863719de1a2426180f319e51a263448637016e06fc0dd879d00e203a41508b2703ba29c23cecd0b19ce33bc2eb838d0726177467183350aee0c2c2a78c1a8e9f340c31b8cef0d12339c1cb838d19be0a7413e84cb178d1a268b680608c6f4b3c030453783ba311223ac96d03be2462101c66b0076080a235c06710b10b460de81bf127a24fc01342738036489a101d1e722fa080a0e5c16d032249cc3f7416d8cd63cca0a6c4af205904060238272816f018405b8101029a45b40b682d103961a24171c779051b0fa43c841cb8a6e02340a6916d02da072c14682351b721d546de428d9b2e36620e5cdab046a362a0b6c66d04d605040b980472456193436d91e309ea1ab20a6c66d255202dc0a68ce319ce023467b866d0bae0e341c985dd23e615c419a8d0b06161534614414d816e05340b682d10313012c0a0416d811a19b40de85d70bba06ec8f9819f0312292c005816d23b615b20c4c0b70cda06220a6c0b7011a19b40a68189a3e6342c68380b70cda47cc6858cf70bae17740e586ad0ea633bc2b684691a06152467984c3196905ce0278140829b02342e785dd0a7a053405b866d0d4e193c39887791a1d053605b808d0cda47cc6838d0a8203018408081410096011c4954101816e33ec0468101016e11940a68d751c6205cc03d8e03088e01cc69f8d8d005e0624146879d1c9105ce0468101016e11940a68d751b1a00bc718818900ae175c2ee87d31c9e15c40b987b1010e10ec22388dd1c0505ce8f28751231a380a0a6c1bd0bae17740dd807706520c8440c856d02e9040605b8101028f05346e84101816e023433c814104d6012c0238029009e084408080f319f634fc02a8e311ba237a46ab844d0336021c3dd8851028e125c36e838507260be43bc8e52820305cc94480fc811b02dc2f085cf011a04042358679028209ac023804f09720b8c0b9928908e905ce0b98cfa88eb02342358141008e02dc07e446b816e0404168846b22da3742235c0b702020b448b6814c85a311ac6728ce7046633aa080c1010016050404680b705a209c415184750cda47cc35686a70d2a1d3c1c683930f2a03f42d78071250511d616882710202002c0a0808d016e11d423242d18202002c0a0808d016e18dc232807b00e601dc3ce8cfb1c9234fc7018d751c42132c22282d110ae49a472983e91df20a9231bc6370202002c0a0808d016e17841cb838d0b9e19b43a986ad0d4e11b434a84b901da0a7415283e90e9f343c344cd9d046a370231bc1010016050404680b7037e032423a84650a6b19b4171447580e603f2080c08d016e06f41c2838d0b9e0e4c0df8535020205041358047237a45bc3f682e30db61b74326878707d203f49448475234a463c2d385630ac24a0a23ac47f19f6388470181bb088a324a171c2e30e9d040629a808d016e06fc0dd81010d5a1a9c236864d0c6e1fb436d829f04e2052e07480fc8203023405b8465020208b469d8637016e119494480fd0296012423f4101811a02dc23292890a6a0a7c080864d0c6e1b6c06280fc82030a8405b8465011a4a241c28393020203f43ca87910ef2052c2d785a306e2463c17e847f009a1f3a0a5c0b7095a11d2080c0b708ca023494481f3037a06fc08083f5004e012407e4101816e11940f9808d037a06fc080802707ee11fc23a4101816e1194056830111560a7c1508277229602349448535070a173c01487ed0db61b7432a878724ce11d421d847f231e151c2d386891aea352c02b80870f6249e4003814b020234c2344ccf319be340c2648a448a6b023405b86430c8a19dc33686790f3e1fb4232822d0d120a7c29a446588ca33ea3f6c5e10b9e031425c4689854211d423f87950b46463a23ac92319f5023623a887d120a11cc27a84f9011a119434486430c8a08b4150829f0f2a14d2344c87d120a11cc23a808d08ca02dc0a68dd109f213d423380f9070a173c344829f054608b4327864d0c6e1b5c02892670f2a1e1a344c87d120a11cc23a808d08ca02dc0a68dd103e613e427a846701f206f41c285cf037e49d436d86dd004e1954326805124ce08b43c382a10f29023648284f909ea116c239843b10fa11d407980f9070a173c33c826b011a1b6c36e864d0d1245bc90d87868d131fb40b9822d05421a240ca8d3f1c060a3472446899b8a37643448d34920b03e4482814100963db4495490590fa11d407c81bb1eda324c4828923009a24ae69181c11aad248e0dd8c9308ca37a493f84411c05241623281f3037a06fc01391b907ee117243ec475001605048dc887d1eda06ec232807b08ba324a43ec47501f2002c0a08d1501e610ec239845b08ca01dc7018d7503021e74724828d1a7d1e7634d829324891a26265828d02ee291223ac0b71eda33ea0b9c1731ba111ae2358239046e3602235cda1046a360a232cdaf046a363222ece03088237a20b9c2371b5d053667d82391b1902de0dd814d192605cc0f9806d24aa117405b86a1120902de05b817300da05340dd8c9308ba)) (q (ReplayFast.packedGroup 6 0x1b44394878a8e43216c3908fa69d5b3ab47a4528b841e08440058643015915563088554a05f0f2c8174ce58246339208fc5fb023d15a603c85688f970f243e550098bfe4022667c277199d407e03c901ea513077c0f388f0a507079c5095279878a0f0c5d5527585ee126c17a51bb83d246ea939c209235d49a600a800b0191409e0f990269113048444452618cf6108a92fc52f05f149761ed839c886f01e421b4a0d8d42197a25ac4b514190ca6194856ca4ab08d4830425184a21af283fd07b088241fa507ca0f083949367818ed0a48b17642e5853ea4770eec3c5523987120dfc17b522f8b5a120a913cf9703823c62092c503024914ae159852a92d706ec4b5521f82f609a40be521b87f6196c328874b0ad93c0e8568441219522262838f028a1314244445211a05a106c8d6867b05f54826337867305ed481602682faa3fb1d047e94a0f809e283a8f8c5850b1e2b528f1c7a90ec1476e2c2858f1981474e1dd913f0f15350e15883950566350a8dfc53d0a7e1cbc20f4c378b2a30da8b7c0c5004d049615881249e070ac4781471585ce45ba295c7270e2914962958524a37307a48dc51bd910214628ddc1df123546e60ef8a6aa36307a49454a0983be07a40f38a089b2f19dc20d4a0d8cee28325c0c03f1702027a534cd9706b60d1453451af824e0142827c1b305ce06da7f6cfed209e08cc11c8ea8a09f413c11a8eb49fdb3fec7f682371d3946768188ed1046a419a507c3b900920134507519b87220e0c17e51918b0a163c628517f856245fa8c6c71b1ff945fe0908112a2df40b4174854094ab458c52a839ca2db193c32187309a9707c40fb8d4a95b7163c56d4d4b8cba192c6a54d918e361b1c6c84d9794d60d2454f430d87920c32444cd97111142f63048550941700545055043802e002c09b502f8c2205140e6502389d21c0a802c65b0c921cda787cf0f03823dea800c24105013be62e78ef9016d3fc68f7868f24753dce53181db15d53dae33e8732839700c40e54c4598c23114631434d869a2c7458a833916593ab67568e7e99ab14b47f48782994f07ec7fd47c3875617cc3e149c584320d244e2830c994b08a44e4807703612e9e30c8ba6972b14b47f48784859f0e8416748978276225a388c69d0e212e4e12083a90f412a3e5478ca7172a1b1466a4a8f97261b045474b93994a2e4a189c3bd06253da61de839c8cf319e436b4f3d882a01423e6c3c90f990b3615482cc9e67194c32c86ee9afb35f45eb4f25878630aa77cc6bf1ee13bc608e871f059d3bb6349865e9afb34e466b47d387ae35f2039d11702ae01cc3e942878ce60852141c28706f20a0a756c2391e7537566ea85d923a52dbe2fc811d16dd2f8632187329477013c51d434d9d5a2f841a68c0a9d5b0cec1a08bea9d4730ac733c741199909761d1825c9cc31d047d84e5d87762c9c3c54e59809a0bd2722d1d51ba138d61dd872d0c061e2a712cdd100820bd2703ce0705c1382e3288697148a009a703c5930e36143a652c6c7194937b608b817c9bb3167c27f8dd588164642414c82911b1083610682fa9ba30bd46cb82129b9b19e436c4dc98ed64b326e2c8091195370627f859f0c02102c29d4dbd8cda1a9c6dcc64d0db105960b28161004d1a6e34d80ac9b6718048dd4dab98562d6410c8bd69b431c643cd4d9d8a0e178a081cd9702060bd26ccc8df05c1365e17a867d05f136461d8825d24961dda4b5c2af12d5362e2fa86c10eed2c9e17b8679164d292e525839c99ef045467b4d898be6046c2c985209b070f4c89e4d818c0212da6bec61902d207626bdc69d0e9535e61e48c2a8aab1d0427e857f028a1552039c073065d353e6a784f1065d35d62ed85cd0a7935c63ca889c9adb1e548c34d6b82b63dca2c0c11b0b01356e32886570ddd355e1e983ea84171a541054d53802a08a26a7c2af065535360ea80712279082e35383b90415352e39882f68417082c33782f680e71a7c039822c9a87142c2f14d398dd232e269ac78f203934ce16d839c9a63415c75682391fe10d1e10c83471d4531163608c449a4f01ac0b84d2380da02b268fc00b0451345e15382f49a2b410c817822900ee15ca685c2b102160bd23b9c3a70ee524ae1dc892b05e904e68ab81389a0f0e2c13a4cff834e075267bc1f905f533ce0fb8a5499df171c7784ceb8ed6092c1ce4ce782aa408a672c14f1731338e2d381b691131cc417c46c991121b2266fc73105f5306e1ad8345163925b6300896c978b0f141e38a90974f059c0ea423187220e0c1cb8230970304840134b6383aa456c0b84b2785ee0be40258212959b23144204a8f8d862e0252ac2b1004d080e1198202927f1804205893f0a75293e47087769497123c2488252948b093414e4231a2c608c41ce4047808e0172507c92b05f90b561dc82d51e7928360248422941700740b8489b890a226c23d49c980da08a24e2c37b050125b620584b681b7092c06d496b87ae0e724a9c3d9053921ee023887a927f176425b492d8d824002495c39104e9248e41c8806905b0ecc416491980b2466a15fc5ff1e49096e1aa825a806b00d415f490580722b3246ec10f178922ae03c91be915319f48b7487d889a4b1a050c039014115a634c856880cb0194454485987a645423d8c67b0f61215e1db90048fdf01ec46e4217809e) (ReplayFast.packedGroup 6 0x1b1c57a47fd85ce064c3fe80f51a411ff6173819300a608943468e270ab238ac3b387f9894a1fd65a1871b16811bae01b87f88d1b1dac3b3867885cf0894173849d093e1bac346470b8ce621ec69446eb80961a5e339887b028234a2346c49f093a120669281011c8d11ce73584c3167d0b9e0c982e6844b064c6aa822505cf014c5a24225893a127c6ae81011a25064e0c98deb08e615e421280fb090200cc2e687670bb615dc29d8e4d19021d6c289875517e6374c72882e7044a3562191c0fb19f906460c8808a844b37ac333870b1b62019c34681ef07de17343b385db022a145c050854310921bdc8f28323242e46dc34b85471c961d3418082250dd63684664470b8ed21a7c8f443238ed21d243a585470646485c6d845778cfa15da2bacdb10e760e3c1ca8dd3065a08dc1838b1e8a2b1dac91140dd80960372239c1930f3a38ca0c9cd3708e61c2c33983ef0b9a1d9c2ed92c323de1a9c95486810d2215d42bb853b0fea1ac40c987fd0a2a37dc7398e3f1b7e144c43e81ef198a368442447fd8cca198c6f945158d62175421285db0d2215b434083ef0ece1ff46d68e3b03de1c1c72188b10a2a1e423fec54919a11fd672f8e370eaa000a0c9cd3708e6176c2e686730aee14ec38592c323de1a9c34885750d024aa407b83ef0d62064c6f98de71b4a37dc33181ef0ea21c1c65d41938d6219cc35386910d024aa41f787670cca064c71d8e3f1c8636b4383879103de22c428ac3e90fea1a2c6e741938ce61a9c34892a90a2a39cc6dd81930ea23ce442e8ddd0ffa1a2e11b868a8a2b1d9c2898ca10d8233220c9c5d5084a176c2b6807f0ece39cc73b8d650a921e4428a819314ba0fa40dc45778ed21d9c2ac85768aeb00cc6f88e391cb639bc01886650ea221548c28575120a39ac2ac8d609a6f03cc69b4c7b98f61ba46484d37806634262ea838f0f9d1c2e38584770d591c2e339870b1a121ab435384730d2233e43aa8d0c8e1719cc3b487670ab23db42bbcd750e610d8610a8e1c80671c2c01942158c52017a07bc5df0b9a4b0c02384be80bf1d9c3c740538bbe173425c8101096d00ce02f803308764abc67e8e0502f6111c2228e331c46014c29880699a4a07046ac405f871e017c03485d500d60764036803308760e641ca85db01f603dc07f83610ce645d48ef83350aee0a7410a843d1a7a36a46b9817f1c5108561cc838f053a17540ec8da51a6e35bc0bf8df081ff3c2c81640f7806610ec3568e0480bf0104019843b013e03dc1fa86490ca2085407d843b070e0e5407f805f228616ce70283619bd610f471140f78876010404f83990bbe0e1c1ca836101ee16cc96392d5147516ce2ef8399087601041b080f7003a027c0198387072a07c407f85b3035e3d0479a8103041d3d062ef83991e820d8207bc0f701e202ca1b0c04108760e542ed81f1004e4b5c1b052c7887600cc3568e331c46110c7024361806610ec2ef85cd085e03ec07a84bd205a03fe07f83611c0210f470f4361889210fc6ff40ff9bc637942218de6806710ec0198361258e03fa96bd26f0b66044a96ad27b00bd4b1e7768deb205a03ec785436180663bb421d8deb205a0d84785c5df0b9a05cc95584bc86c33bb40198deb0baa0fdc0f885cd0ed6177c1cd867f0e2239445068db114763c2c71983610eaa39321b0c2bd0ab20ba46ac8dd3032608dc1b04f0b9dda1e763b3879d1cad03fe7768cfc80bf16cc0d782f880673bb421d92c719fa01bc7858eed258e33f421d806f00820fdc1cc85df072a176c0f88a0d042608546d880331c461124719926f0b66044c0138f351e8100ce0f782bd013e05dc1f683990bbe0e542ed80f101ee350469280b300be009c5c080ff02263564019926f0a2a38ca776c1f10ce63bb2963c44d089610ec7118e33259e39442198d7725aa213c6d8830b258e03cc6a08db107320e3c725829d04fa2eaa96ad2cf071e0e5493f8334a2f3374c1c783951aee45e46d8832b046e0c145905179909e45e43f752d3890a4692506c76b0ed20fdc506525f82f614c492f52d18eb238ca2aec04b0ab94b3e3b492ce9af71da46bd52cf8d3a15843a452b58ed64ad2966c7690ece0ba47b54eed8ed61da41fb8eeca5971da43b3873090574b0c70447f9894a479a1b0c68b0ff220ac183876706c20f743c88e56a59314bc39852c38ed61d9c96152c78ed64862961c26b1b994b066fe84411a214af6299873091db282447681db03ca2ad295cc563045d4ade33e8730a56b1a6437c4f2f88c63cba959c6430e914ac63b5876903e20fd433f865e8807198c289849d08054abe7028deb088233f28c0c3b723014ab6323850aa1d7074c64950d18262407409b50c986ea0a1276bc1d519253b2630b83d303a91516035803f0a893a867508ec921a211148754ec9888e113c8644ea19dae3b3c2218ec89a6334c411b82331d4126be01789aea55709a408b402b8056021a023c269008d485e3469216840f00ec1034ea584663a92953c6151421443e887912ca54b180429d85d91b0203e425f52a380da08b2887d10f0a2642fa91cc3b524720faa57fc6c515fd2e9e1e98ba6a3031e343c3513b8bf6167489d51698bf2187c8c091488fa345a436b876b0fa14a7e1a4876291270abc1b288928ee71d743b9529b918a229a94ac33907bd235e44888d69f4f))) (q (q (ReplayFast.packedGroup 6 0x17542e68483141a1c442ba8e50817700e433f804f0b9a176c94b40a389b200e43b3805308da3c2c31f85a901431e3c72b40898df6392a043c7670f1e34bc04384a3192d021e73884c31c39014e26c80ff007300cc0f880a109b2014c051807f00723bb411280871a761a8403d8a0d0cc219f48a5829124fe463c24285611bd639347258d411ca20fb4018849d23ce1ac434184c90e0e46d44d68832810f089401c8eed014601fc05084d900a600cc0f88deb1b6200c4332849d03de01648f3884910a21eec04482371ba64b3472680cf1c9602ec3438086819f0fdc3b587690d3245c432f40bb9a8236c41cc838f1c960a7413e84c91779021e6f5866507da136403a80871c961ac43cd87071ca21a7496792d2810f0a6495a40398072381405180391bc600c405080330ce6021c7048665093a479c42688b70176095406791ef1c1d033e37d88ce817700e46f180a1010e382424e80a3006200cc33291e710921bdc33983ed0ed61da40f8833100ba004c32f86910d2a09cc70b8da71c221a2c1748dc68147028c01c8eed19e2087c12a8de30ce6028426c805300661dac0f8868d10f6382468e8665093a1bac42688b701761bec0c940bb8ed61da44678e0f0d1e26ec32f40a38072028c70240878142136404340a38146028426c80530809028e1fb80a109b2014c019876b0ed217342ed81f1014633f46f58e4b093a1a6432f867d1c9a02ec719853b0a2638cc26c85d50b9a18ac30e8c9c817717541c7846301a21f3a051ccfd0082028437d86b1006637ac332849d0146084c43d825501763492051c06f0c8619f48038e4d014237ac24e866507da1ac426c8053006617342ed8e330a76144c20189b31092028c3cd86870d061d6c6d88e511f6a374a051c5130ece1c6464f40a18072028c05083231dda03ec67840a18146089401c8033019e378c70283ed0cca19cc07b8f39259a354470880a110921a9c139c6810d1e1a4434a8e0f1c2e369c358870703de1e6a07bc0391b8e0d8470080f70d221d6470b40f78072371c33982250ed61da40f8865f04e619cc01c8de301ee21ec4a084a51a3909ce0f887690ed619cc32f801300ba00940108273007208dc6d3829f204d033e0518eed1bd6033c1738dd3046e36c4350845b1dda34ec1488d4100aa07c4506867d1c9a374c0188033033610aa173ceed1cae0a363b3828c819f3bb46f580a3044a00cc06792cd0f3a39346f585cd0ece176c719853b0a262cdc5a78e5707d22d343c986c109e62d02067c0310cca3bb40198dd308e636c402c82e71c66246406787b31c9a461433e85590dd6241443d8ef285cf00cc17344739dda374c01981f11a761a8450682910cfa35047268055019e116e719845b230645e2173c45b1679089601c8191832220aa0c9d22d1c1d064677692c31c8d028e01c8dff1dda388a01cc1930072028c71140bb8d921baa051c19300a619cc52e8673007206440c980330ed61da40f88e27014638a434286b10176197c34886951c5a36a411280471a4108960f7866507de1bac42491e50f361cf490b40bb8072064c71381910ce6014c43d8d21094a270a051c76b245900e63b58039245a00e40c8819300a61a3472392150a2a36c433280331a8245c48fc887b10aa34948c286ea810f014c3464039844a064c0c8803900a6392c339868d1cb6127433280330ece21ec69580370dd6213442887bf0f760b9c682805b010e028c6a387051b6e08dc6ed8f3903163582051c4c50146325c64c86c301750b9e339887b1a56177c2ea85cd0bb6087c12a80ef1a8a028c05d42258326064402984c305ce0894202c68d1c8d0b9e261876b0ed207c433982e713aa197a173c673098600cc3b587690ece1a5436b82251b6a46dc42a918510f634a401b849f080a479c28686670e62397a112c49d0df6325a0c8c19300a61dac3b38deb0ce60b9c6f581931bca1dac0c886fb245a37c20c8c1931bca08946f884c3032108966f5867303263794029876b0ed207c4347865f044a346c25189ba844b011c6f541919bd619cc0c98de500a6064464b4039807237ac01c819300a61dac3b38673044a0b9e36b8dee844b064c01c86731bca014c5a28191894621ec68d40398326014c17387fd08e619cc1738665044a00e408a819300a600cc24092cb0a1a35d420492cd109221446e591e50f76064467a804108f249bc8ba8d7300ca38b20c8c05b0321120608a85cd0ece176c2a18e2b0a2e1fd45a786c1169911ce173819300a61ff471142e78326014c3b5876705ce19e471342e785ce15dc112811505ce35d40c98053084a00cc239885d0a2e2cdc23d868d0e150b9e112819300a60b9c24084730d1a1c2c7234473893e2d0428b8e5f08e61d4c72644818ed21d9c95b42e78326014c0198b45167a16a45ac84dd169508960c9805305ce089424f8b44844b0b9c112819300a61ff434b848090bb397c0808d2c8d2f012c34b87fd893a2d12173c2250ab2176c2e682e70a76064c02980331c4619cc57a8e270ffa129443d8d208ffb1d9c59987f98b521e3c71742e7844a15640c98053084a00cc3b382e71c561ff442e8d210ff211fc43e47f98ab238ac3b38af50ff2389a57ac67314bb1dac3b386d690bb064c080885d1c4d21f659b871b167521760c98053084a00cc3b3887b04d219cc23f8b3b1666) (ReplayFast.packedGroup 6 0xfaa260c4df09121302342c5f30e3e4552341d07f1d691a0626f8fb28cfb090441646638e8241522cfc71b073d12061a4821920a90fee1da8369203a0e241518dd0873f0e9c74c421f875a30b209fc09d037101a602980690bf6180c30085cd0b9e0fe409f86570c92004c010839f043e07041fd80c90dbe3c9c24081e711e61b1c486448193de1b1c4ac445989ba179a10fc39f002600841fd84810192079c10f8ef4873f26dc0f388fc80d3014c0128013026201a41cf83fb0c4a116415185138cc624740f288f088b33e6c1fd83f71f2a195c32882a30f7a158426186f91f550fee1fd890703ca0a8c4c943fb83d2079c15188fa873f01a40128013026200841cf83fb0a2623cc38d890d0c0a116447e451383ce1204302871b13dd12064ac8013004226dc22cc0c901723bd21fdc3f51f1a195c32486250bfe17f47cd86df1f52127438d89be873f0fd47c686570c92240c0f389d90c4a17fc2fe8f9b0dbe26d424e8fa880d3195c324801300420fec0e080690a2e240c4aa81e713b217fc2fe86df13ba26d4064839e80d3070400983f500423c5406485fd0c0a01a40f3845912050fee1fd811b054623ec0f489070bfe116638d890c87f7240c0f282a3131d087e05c88f280d3276408d890680a7014c8ab821f00d206ec328864909020fec2d486a51ca50fee1fa8df90376009400981311ace145c49481db1205087e1fa8df903760fec23d853b1c82144c49481df13b101a61fa805322ae37e41fb8e19070a0e340dd821f08b206ac0d68d0f07d6110403485af192511661fa8df9070a0e4c0dd83fb05f2359c2a183690a2e263c0ee8928843f014c8ab83850f0e0fd46fc83fb043e359c2a1851713ba1c744bc421f87ea37e41fb8e19071a009400981ab034204dc68785ad08823b5a029c395070e00cc10f805304e6167c0198d9f07ea37f41fd8d690a8611622cfc0331b3e06b46f082c512f909ce17e81ad05ed014e02987670e362802029c21f13c60fd46fe80331b3e00ec33383f71c3a0e1c1ca8651004a006c32d83fb0a8609cc15e82f70ce610ec2cf80530e9221244288e7923ca1e9c03282051afe395c0b8832108f2370c11a8d108ce726ac1fb8e1d07ea006c009809f258109ce0128013025d087e1fa8dfd07f611ec29d8e430a26276410f8e4308f627641fb83fb0ce609ca33cc3f907f639d473b85e28ce715bc0af921a8cc707740ed88fa8cc326744d186570c920fe41fd89a50dae1b040308e690bc5176e2eb862c88f70b9c23d45158bfe1d9c1fc83fb0a2916e62dc84cb09863d0a2dcd063098a3d1a2b0c98d03ca23fa28ac1bb0a2911ee1fb83f50ac213e423d459b9402166c4dd86c712b9166e36086c312a115de1548b6e8aeb18542b74561873626aa239c3d31e6d10ae3b38790873711cc215843b07360c8c2b0442b8736112421f842b08760fdc19180fb218515861fb83f52142110c85445158c2e178a258c3d921f112069448d1888e703ec215439b88560fdc1fa839b219603ec873843d215910ae1fa83f708560e6c238cf03088e1134850445b887e3af2215c43b0ca2192421586a51da1116628b82c912f110ae324865108760fdc22c843f08551166324865108760fd43528ebc88571a94761440987b244f2202c5fd229d100e26189d4873710ec191c6510c921a9218dc5f90b364a1218ac71b22d10b9e32886490d4d0a6638d89b484e716144eb4225844a26c427589ca844b137427289ba843f165c48141ef86360c520f6c6430c9a1b6a0c9cb130236285a0c8c6170c5905361d886c30bd61dd207fc1dd03ca280a07bc5870b222b52068c53d1b0e14fa067c4eb09ca31b205dc4e709da138464b40a3814602ec7e381c91e9902ee22184ee81473f2c0e48f4e814317ec3154087a37229ca034c5b908b1017e35992350dad014e01d8408807317fc8c04033810e014c0198e1f00724ac451d80691b960ba4715875500bd01a63ac805f9c5a1a447114033806601a402f80898d5a395a034c03908d20224019c0390066156427b902d08d2356495581c11a4900ce01c8087006619fc06e85cd0bb614fc0bd84690c7e12c40344033807200cc2348dd3007200cc234808701423932019c087014600e40a680fb010e4ac434080331dda1a3c3488695017633b46e38dd71b9e376c6ef8da307de1ac43a881ef10aa37743318707116102ee1ca838f0d221a5419680cf01762cf2067c5d50bb615b46748d0d19e233e41838549182502ee34a8691046e36b43ac8dbe814739346e980a18eb638ca043c03914760e1c1ca80a1010e119c92f40a1814200e42368f6d01fd028601c92ab0cfe037403440878072014c3b380ff1e161fe431f40538142021c01c805308e205cc72340a18142021c0c840a1810e00e495892ab02e6340469480a11bae028c72d81ed046e391c34a8db481471a3c72340a1810e00e40b984d91e1618fc07f80bb08da391a043c08709b200e495880ff25563c2c05084711dda1a3c6788cdd1a0a128c37d84c3192d028601c84d91e1618fc07f85d50b9a1cd4044c7670141021e051807f09b200e495880ff1e1618fc05d80870df6033c24186990111033e34786911cde38e43ac8dda810f028c01c84d91e1618fc05d92ab01fe4ac433f83f50baa17340f880cf1dda1a3c3158086819f01fc3b585df0736)) (q (ReplayFast.packedGroup 6 0xc0419691cd0f72381201dc1b50066363c1468dd3070e0e3c1ca8d7700da0af417b82f5093600fc6f588e30cd600ec1958db10466018c10287eb0dee023c44f8e511af63812036cd77036a00cc6c7828d1ba6177c2ea838f0b9a0e5403682c5058639346ac849b007e37ac471832b1b620c1407d80ef01ea388c6a081d91a4a12e40e4849f154101b60da828d061201b48d580fb24fe027c71184c3008616cc5f843099aee374c1c78395065636c41828183146906d60da819d1ab2070407a8d24836b0e3c2ea8ed703aa35dc14680fb1c4600cc6c78dd3070e17341ca86491bd60c24719862b036a187424d82f71c9a0b142cd8a9a86130a3407d85d5071e07546bb8e230066363c6e98387072a06ac17a8d5905860c2470280ef1a8213140e48a98861335dc6e9838f072a0ccc728832f06122f8a324cd771c4600cc6c78dd3070e0e3c1ca83fd089216cc71983330356394419782f51ab20c241618a970b3707240778d408ac301644d745378ed21d9c33d92c88987392c2618e04851b0a3404445159c4633f42228e048a270814286874e89cf32d45e986e919a1132e63d8bba896f13fc2ce853a88f70ecc05c8fb888ef0e441c182f485330a6491281dd150d11ae00980bf22dd100e7b28e8302f23a421fcc3f914360d4450b43f986ae0d7458841938232064a1fbca0303ba286a067c00f24c502ee05d80cf18e10fd624b84e709ba033c63c439b83720c5c0d942e7a36214dc562429983be07a453e4013853227d423d8579002616ac2d283f913c6077449c88530a2a26143838a01068a463214cc1e907f10896073911680d3220c43440538c321022009c069135608944fa801307ee194403486490d4a08944fa839b08f6196c14c85b50e62185423d80530bfa189487a82e709c6100a14cc22513ea01a4009879107ea0a62201c4db13750a6614c85fb0ce6455a173c0130ac101a603482e687f3004c4cd4069802601a41fbc5150a2501a627c839b08f6004c034851287eb185c28943e58b9a1754317439b80261e4214cc0130376144a034cd5b002619241fb865b0b52185c28a87310ac201a489890e3098643fa009c2a3002505fe67f8d5681d70d8c8e0401382fe27d40f3801312250096770823520dd008646e839c8037211c2c2887e8027006c012801300420a8481380eb01f6192410982990ca21a9c4a580250cb63fb4232836706d20aec1f2432390fe0532075c0eb064602741fa83f70ca21924353847e864705fc173c9f5044b079c48940eb935603ac19182e70d1903ae11283f901d60e6c328864900261aa493782e708d6100a1fcc3f907ea12e4359817c88d7356c1fb90ef2186132c7a7440382fe27d40ef892501de31da173c17f13ea138427689ca844b05fc4fa82250e6a089432886490d56195c32486db21da0b9c112832285cf0894173868d129a267436289a285cf0fd485482e7000a11ac4a884a508b90b9e3248013042508963248013044a0b9c109800485cf0fdc1fa82e708fe0894201896508d7095c22ec0f51e31100e32b86490db6089417390ec86c33b3c11a9064844b05fc11289f4853305fc4fa83610b9a1d9c32b86490db2453c14c436186c20e6c20189ab01f647fa202c78f0445100e079832308ee100c95d876702fe17542e6878f00a5100e3b3817f06c20e6c3c780331ab60fdc6a48d111b3e38747388dc3046a11aa1b0c36101e6100a1b0c403080a0fdc1b044058806101410a8d48880b27546ad84cb0806085473844038ece195c32485cd07ea0fe420186d9096d100e0bf89f50533195c3b386490dbe173434b859b1c4d05fe6ad86570c920fdc23d817f0f1a189c311862905461b64202859b00c2455c7048e5b0806389a0bfc2a302fe17fc2fd86490cb61cc46ad83f708f617f432b801307ea008436f80c90b361c2c86e8f27225242fc89684c3093e0a644e643e587c20f94150868e82ff1be430a845d0e0e00943308515003605d4328865b0e920a840bf445d88f611743308039076e1454328801b002640d41e783eb06c640142d48c932286027c33c46f98c5e117633088570d7e14543b3847b0c42455c23d84f91eda324c07d83f707ea117431b46618ca211ec37c862100a6192432d87310b52450c3a883f70036004c1fa84f70cc2027c9578e5322ad1be637c86570c92004c01087570dae0a8c064859b1e4e07047d447578cae19241fc83f5080a12e406386d88ea311ec32886490cb616942d585af0e921cc435280530c42185c3a88c928df311ec32b86510c920094009865b05461b6437c85a50b561d24868838d071e0f3c8ab87070c42000c202859a8df3195c32482a30db21be423d8651004a004c32d8131025e16743a4821324720d8c38380030b3613dc20246f988f6192432d92bc885b08d4216417f803619448cc802101d2356c1fb913321ca3f8c7b0817f20f119e61fa86f880a7014c33c475187ea43d437581af0e211cd639a89b109ce268239ac4dd09c2267238cc57910d5102607384088e23448c8928757212d1ace32b86490d661b6a385c6570c921b642fe86250b3643ea383c9850e8227a237cc68d0dd73d7485d46c988ba33ea359c6050db11ac61d3892c8d2f0fe41fa84d9096e0892347c65700420e7415182528d1b0fdc1fa90ce8d1721c430f42c18c3e0b04451468786c6) (q (ReplayFast.packedGroup 6 0x350a1ccc26b243d0b5601982d483970e640e543bf856a054492043438ece3da219cc4f90b5e48ca053c66b014d09f627c85af0c61007e19c83e30ca60ce432589490d4e1e3400f83b70ece19640f981f503ee07c41ce8465054203bc3788e491a7e36bc13e84748673007c1db87670cb2192c0fa81f706720e742e785d71df20a8c7b886db122a0c243594339929227e415086590ca61bc41e781f312de260410c90770dd22742167c33905520b3a011c50b098d007e0dd87670d2d004632c8653243a0f8c1bf81f503e20a7c00f801104ea03d407c80c70046436c347402386860f5c94789970ca6192c0f981f1004617fc91986a7077e3fb44a443bf834e0dba1a1c12f12ce265448d89891316035437484df1ea1004600883e3025e265a00cc45b1d85004600f829f0cb2194c90e83e3068603ec4cb83d7129207a40f286530c9607cc008801912de26044e889f9121e27c43748219221a18a427b84f91d56463c93b89a7083e11c21a1c99707ae194c0f9894912de26044e889f90dd208642dc81e903ca41744f8890f2526008c2ff9232803f0a7c1f1837f03ea00640f8801f01de03b4079827501d20f5c4a489970686008c3c9434383d21de43be89f10ca6192c0f981f703e248cc3538fed06de09cc1b5412f83ba24d2011c7310e9e1e9c09787210c960044011865d03e204c466f412f8ea21e9c398874f07ba192c00880230cba1ccc09783bf0f3644ec1a186510d1a358c6b2916307ae1e723a8c7310e9e0f743a88757068644bc3ce47578f4e1d3c1dc8d4b0e430f74390475193fa1e9c398874f0f361d5c1e083c303ca1e743a8816911ed1e6e325801100461974399812f227619443cd47a7866e1cc43a783dd03ca1e74897890911ee17e41e187210b3e2402398c74f0b4a18541ee86530cba1cc442981590e9615c42e490708e6307743a785a507ba24c430a86590c96004432e8791125e1d0c3168309124e1cc431986d712421b04887479d83ca0774477479b8d1a3dfa2edc5cf0bb51dce07d86308ed713dc33247578bf207dc0f883b905ee1c5c1cf475183ca0774477861703a91d3e3a781e503ba243c42989348e9f1d3c1a289808e9f07740f283dd13fa243c4f2893513021d0438589df0e6b1e4408f47218f221d0a385c5f10e3615fc3b947078b4618c2346c7070d1a2402383c11b023225da37ccb850ec10d0e1a1897312fe0d3c47b46f7848247aa32bc65712be256c360894e8dbf13e439c46b383be251232bc65713ee1b144de46578d8e1b0c4dc46518cae1c7432846ab93da1b0c4ab469787a60edc8b1468fa3762642346c11d11e919e60c68e808ce719cc0c7819703323a0a339c6731d6606347454673832a062c7bc46698cd219cc0c0818b1ecd19ce3348e8b02f23a4a334c18f032e061474046658bfa2262330c6610cca3e3c2258f848ccb11042228f868cc33a1c742843d1d110d0e1a1833d067223e21a1c8f5068625d232fc4f30c61196e13e89688caf25ec38f89da8ca31c6c4bb464989be23522d9c72d1e09166e34987f2862b163c18a402187a6185c6a68ec910b206ec3b383b710ae1e341f580af0041130e00a800b09851486213880c8a2b1d942f8882e8a27185c18444f187b2039c0e844c58b220ffc2f785208987185c10280e303a510d63538fec8027185c8a8801303a90e561dd8786871f13e431840638896018a04dc3211391025604d8095004d029e018844b00b2029a000c665089600048f3438780ea469a199c61520490c262fe84f70c5d0c1e0a8815b08d50c1602484b50846052633d878a8027004c0a442c580262e9a161c01323a50a360098cf28463004c52a421580262e020b2c01302c908160098ce68397004c11841678026059a0dac0132325066e009913e830f004c79a416d80263d8a09ac0132461029600991d0811f004c32f40278026009a045d1a50c9a1252044c3c5101e21041ef408589fa01b62f8872080cf010c20e405789e20cbc1144045886a15ba017c6ad005d00ee33686d8805f00cc6c7828d1ba602241c78395007633f411c802f1b62011404780571ca20cb41838b2080af1da41c783950f721a74195874a808b0a346e9803b0066363c67e8239167900be2ea838f008a3b5c67e8045011e00bc6f5844b089a01b4711402f83e628346e98d77030e015c0198d8f005e08e433d8e4d010a0292022cdd3008a1ee43f7856325a23942022c07703e600cc6c78cfd005e374c11c87671c0a016c047804502ee022c3d991852366029472680671bd619ac28992c480cf00cc3b483870ece0e5424d867b05ea1cca022cdd3011e33f40338044811f381467e84470a2a01b610a8e3280cf00cc6c78dd3070e0e54036806709360bdc72682c51472013409a819b0a6238ca033c0331b1e374c1c3839505ea019a036c0331b1e374c1c38d0b0216019e91f8d58808b004c67e8e0500b600cc6c782390baa0e3c6f592af0396356408580671a4a011401380a90f9d019e0198d8f0472342403180f31c45018e01a92030cd100ee14685d5071e06d401d806301de238c07d927f008616cc3e740638066363c6e98db1046649b4007803f008635646f5816d0fd61bdc8f280631a4e01b4728808f00ce1d647028f2f1c6501b62a387b90aca3814719843f242d018e6e980331b1e36c4119838f072a) (ReplayFast.packedGroup 6 0xfb41f7845080d317bc3dd831b0af20fb41f983f110ae00e435f871700d1212634682210f05145628a89fe8637133c4cc8615109227ec4e0831b10be27fa18dc1e1063626a242fc5ff0f1a18b2424c6151e7d1eee267899889e70fcc1f78848899f27ec4e987bb0bfe133c0f2891109e64122267c87d09c60fcc1f783f113ce161c307889110be462443a84cf0aa6032c09d928f03ba24da44cc3ed07de386c6fd88b91ca91eee43e88990f7627fa44cc3dd0f2221f44ff88990e86278244cc76513a6279c2fc858710611eee2c887ba90630fcc1f888910c1e20c442f489187da0fbc271845090ff06d401384150a7913ce27984f7138120d621891a70c86002c20f42ff8ade1a7417f46f38de620d21cfc71d06a217d41cf44f389e627ea253c65b159a1c0a034c4a700d2146243ec1e1135113ce0ee893703ca17dc3de84f30f7a07841f983ef07e21bd44b889d30dd224441f1887d13ce469c3078e0d105e21cc26f84cc90fb17fc88680f3209113ce24b84f28a2b0fb41f887f486371b041f683f109d20c6a279c97113fe27044e983a709be147a0f0c4f903c2185c39c84f30a2a078427985ff0672079448848718b461cc4435d2430c61210e44888428a3f1ba4463451587da0fcc4ff89e10be21eec3c4871b0af215fc2c988e513ce2444441809d02b2145428f485da192234a424c6f31116154a279c4f309f22122279c99903c213cc2c9857f13ce1fb448844f38ff226640f084f313fd21468fb8776909b1c6c8fb484983c2185c39c89e083c3078449b44f38f1a0edc2ff83d31d92185c1f5862d034e168c01041e183c207744cc41e189e60784406c78d071d13ce4ff81e1101a20b42e9860709e61d941f983f10bf220c446f92850d7e25b413d89e0901b20343b283f307e217e41d9883111be270449689fa908f20c46cc482d8bfa4652415c09d0365203630989d28ffb1b0494247f987da0fcc38d85f10a32220c47291488feb1b0418d47bb87da0fcc38d85f123ee1e2228ac115036507862d789110f7622040f085150fea0fb44cc80390e2e36223fac5a913c114562d185a90f76279c30889e107e60fc428a89fe8f77168c3dd86130c22271a3ddc88b0af2279c1f983ef027a154a3d9c71700711e6e1da92128e9f425c770823720dd1c3e85d844121b11bce1f883f3105d1aae1a2834b067e28da354c5ff0f15059630b816503a91a362578d968cb70e8c1ef465982ae445c0d880df01c606d232bcee9213a08dc83a465389e2132a325c68f1df9173607a85b9849a02ca264c4c91d6608d47fc44c9846608dc74d44c39fd608e4826428780960a1a235c38922c910d633a86b5011d0046008874e87c70044261409580220252183c011060d004e008801286c3004423542c580220b12161c01105850856008821482cb00440b2420580220812160c0110b7104e6008813882cf00440b341b5802206d20cdc0110335061e008818682db00440b640a580220292047c011011d009e008802683ef1c3c3c341f59dde1daa0f9c5eb0b2a182c27082c083e340e483482351db102de10c9074803f0eec39b40118cb2194c32581f303e2004415082a30de627e405b81f7003e07d401287b30db21aa43dd86570df613d41b08004803f02dc4fc86590ca6004415086f30546192c49d8943127a1ba400f86d90f36251a0fbc0b70cb2194c00882a10de60a8c32580fb01de007c36c81f703e643ec8948f5f20e6132432d41f780220a8c3258659003e1b6407a80fb016e195c0fb84bd0ba618bc1f183d30d550f8e07d81f7016e0044151801f0cae03d432586590db212f42e9862f01de44f435541f780220a8c00f865701de171c2fe8d830d5502de4fc86590ca6004415086f30546192c1f483e707c6007c2e686d90fea10d407d80f503ee02dc8b141f78c96196436c81f30bbe07dc34647f5928e24ec4a1893d0d861ba40308e5b22c510d6325865303e607c421a40b78bc202dc0fbc4bd0cad07d600f8011802227e2097c6c309ca17ac89c401193a204bc4b786e9132e1fe43fa8f330ca6192c0fa81f70d4e0a940088e49068504be4cb8f33025d1fd679987fd12de04be3fa812e8ffb274479986e90ca6192c3fe47f993a23ccc329864b0f221fe44b786e90ffb1a9c88f47f993fa1964329864b053e1a9c4b086d90d8644623fac1f303ea039c4a947eb8b5a4442375c6eb21e900461f1801105491efe6989057200608d475d46ab8d561efc0ef89168f7f1aac3df81df125d1efe36181df12611aae35589ea8f7707cc0f89073208a08d477347b9846641ba3d9c1f303e241dc82382351dd5009601290408b9b17342e791628f4f17ac43f885a8b3f0d6c2cf479da396178a346c68d1b6a08cc6eb479b8d8644a23aec351073d1d5e08b8751809615023a7c1b5232d0ca642783288e6718143c547318b46496a390c7790f3d1bc632a86da81bb19fc06e46cf8016469a359c5eb0e3a1d74423469789e63602347c00f001605c207fc3f703b603fc53545b3813a06da1fac5a10b6502ee1fa80ba88f717dc23d4685823a1a12199c59d066503ae1e780ea896f17ec25b455d833e1572335c6051f4d081e335820683970e2c0e540db8d9e036a346c0331b2519766a68b6282731d9c09c4651879227122dcc69f1c1511d61db900888b7365c50743938726)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd8c31d447784be11da4bbc24d12c925d614f8a9492e7137465a49718e822c824adc95b114d1eae30487aa92df0f0c1e38aa092d31b1463349618c16313a4a7c9610c3210244a7496795121b1c576496587aa484a4b1c0e101ca009a4b0c95d1411257e1fc835324a12576150894e92b7231438149598d8a1c0a2f3c4eb0bcd04be374812e92a30ebc05c86c509d625444038fba92af0f244ab494f929e079c5284957843240024a7c94f12ab079c519495384820f3424486e9201925462f4888510723f924a7c92f03ce25345328a5b0dd2182c23980cb0c92462445f84eb126e0a8c513494d83ce077c509494b8b2a187a4a4c6c719b5251e2728caa8d771aec24a472f80fa061a106c72f025a08324a2c6c10d8a2a2a35dc6bb073924960798472915b0134456464b8346192a053c235014d23f61af892485db0bb447e479b879e1e6a0b2c3d702c91a5e20586968b130f1c2c4419382ee064a4a1c3c5078e2a4a4a0c3c3185d24f627584dd197924ee49d8c4709ba313249dc4e509d630fa49cc60b15a5092e124824b09291d468168750926f1b1437f49358746234a497c1e9125d24c61148fec925f079c52447d397361b045ce4251892609420ecd01703b11a1e1e7868683b31f4c6a981d88ae7103c23f45058a0a15ca419c3cf106524a60d1819f00a223723bec5dd0739131e3be86cd098d249e241847d0ce247ba357c6470d5d07663e98d1f03b124961a58357161d1416282874a8e531ca429e41058d3a0412491c53d0a7e1ca6394841e9243092405948ada3ae126c3c546bd8c0622cc3c586bd0149132600284c91d6208d482544c984723a92261c8ad0992130a3dcc7b9212d08ce0029083046641823dcc7b92081247e3218c108fe306f43f848ad89923a9a165c2cb0f5e22b248ec58f18b10fd630183f49237302460383ff180924660958dd8922f49948ea49158d3a1a44241445b883619ec22d49138d7a0b0a2c4c3c3155104e62c48138922315c42b6815d1fed0bfe0ac861905fe4962487c1bd1b392436021804d0365242e026813692131ae491048f991f20304013490782f63b9413a49058ce2108a058c0b109291aae48386ab1209241e355835d06a228d2482ca4106ae2f7a481cc5717da1c6c5f349018b923caa47fc2af066923e647c80268daf33ac36b48fd806634ca06ec0dd04e923ee51d8f2d0a751c3e3878ee091f304d491448f7849609d246ec15d11b9165e2c7859714bd23d61c58d4d026923ce2c78ab0861b0d2418648f18bd6182c477c6e911c7187c94d870091bb054c01347718b4e009c04a877091ab1ba452d46f18c8e1bc2467c5910e3e1d8a127c29d049e1b6a45bc6e9248d22ce36986cd011d22c63748648913f191c8fd48998b5e20b2448c5ab014112a61ff84a8911f0d14469487d881e05f23ddc3c50f751e8e92588b280d31e8c034486584be099c1ce48338ed2470a418c113004d1d761e3875c8ff3005c285406980d220ca320c0690c811e8e03487a28f770f0c5d447b385520c32097c3b1025d1eae3058cb48ebb0f0c551473b81063ad2379c5930e36143c13d46998e3628c2345c71d0eb913ce157807287e7405c114807718ed05fe44a914d0cb502a61eb816501524542010c61707a60edc3c6802102fe217a1f8c4e322690fbe207912687db18041b084151ded01a603481e913321a6403481e70bda0fb41f983ef07a6244487c89e709e6274c2c283f10e9a260c3a086f3217a1a2c71e8df51c2a223c736845510ca27ec11788910ca50fc6034869907a6079c48890f913ce16144e984f30bda445c11280cb12e227ec37483f08d3301a40ef893689e713cc034468b87da0fbc71e8df51c2a1a6422a84308b131ad48c3457d92463eea2a9c6e9079a404228cc4f51ba9076630c816703b114568ac82ce89e7182427944598c161162279c60b138d133e272861e87e30fbc1f884d709ca1a2a23dcce5062208140e8431181c60c42197d11703c20c4606f802683c3038c86f419184320c42034c9f308f6078430884cf09e601a409e891080d31eec0f084cf0c2213cc0a28983079e04ec0c885f300d20d9c1119035070227fc28a832e89e706442f987bb07da0fcc1f7855309e6222c3b2888113fe1ecc28c44cf8afe06420f0c19103c215f448f857f099d15f60c8857d126e133e2c487bb03220fbc1f888591d92032c09d87ab13a501a62c487bb0f1a064403481e113ce26a44ff857d04f6133c43e458983c226a44e984e313f514563b2873b0de5133e47088608323133c4cc89e100d2064428a85ab122216244ff802103b624da2c4c1910a2a15e40f089a900d216244f3451583c226a403489e70c621e344fd89d313fe161c3b285f9106106460f089a900d2279c2fd8515122216ac2c387f913fe1e3481a81910e9a260c49b89d30e820514290822f1fa51fe603489e703c226a42c385898eca17e44fd883113a514560f089a900d2279c2c484d909ee09e43fc89c10f1a14523fcc1e1135201a44f384f704f227044e985f7113220c2379c3f307de1bca23dc06913cd0c6e27b923280d30c6c2ce89e10f760c6c15188b10b4a15e403487f9023627fc4b1871b08f51fe63fc890a80d3227c45886150bfe01a426c862e916318544588309138122c618d859d13c2227e18d87bb0f1a15e43fc89fe90fb) (ReplayFast.packedGroup 6 0x4a1438b86bf14c6330c063829f0dea35f484f8f2903823eac091819f025206b418892a503a20dfc1c580dc86630f145eb417f86ae0a940bf834f06ea0d320bfccd7172e07940bf86671e49095e8a28257222d094e2f8884680bf2d64198805f020f0a8c5cb405f8662017c14f8b9680bf26340838253028e1e4c1ac909b06b2041c12981470f26017c6be909e931b041c0a381e518890cc60a382550dba2a3c19882a1131a2ffc0a38255151e1b740fd878f20892636108923d1afa2632198c14704aa2a3c36e8793066241140fd8bfe86630cc488c498d8662444a484c3531da11f1e1c087c69073003c0058174904316b43564807a11e41a411b8ed88fcb40e484782391db10d4e4c48449089e3af2129c35304a62cb23e5c00d0016052a3d0c00d25210d661ac810681270264049802686b305dc1b8435386a60d645f5436382164832195d017139203f202bc0570655051e1b182a3028d1e6e6cb898c8d97092c2f1436398ca07941b146b9836e0bac0d9418782b605440c3463da1ae42e4879843d1925157e03b81b6894f3eb44674363828e0d8c1518c6486c7129c1b144f3a21a222418844a7828e0c4c1ee879486c70f7408343578fca3192069ce250361033615a8123173101a606980cd00d10cd63d088210619095e0768cee84a70d3c58a4147828e335a0e6c7470669051e25382a117ae20bc0a384a704a60d8c1b48b59185636ac1a48ccf1fe218f20a3cbd7172e129c129836306d220bc37a83cf076e088c5ac82af039a13cc075876715d60d5c65c873301aa051c3958f5704ae21ec0798dec84af0abc1e78369207636342af89090f35051e15783cf06d207e412b855f244246ac35c81470f35095e84891130472095c76d80f51e410d8e5cb84a7076e0d8c1f48b950d962e8458481fb0dea20bc82346cb894e0edc1b183e9172a094c1b386f5105e2d645ff8241075207ec6ca87cb18550cf604e833c86c72e5c5ff8b5903f60d5437a882f21220cc47ff433d8b5a06e2129c4a70542129c19e8f7306c6201c30283d303760edc3b3883907d23dc43c386cb05b20e74057825308e6282c63b4839905e1bd45318b591b560d7c31e858a86c7129c19e83b706c603ac41786f514c6162c5ac46f18de21d2a348c691032a060c74b46919d6e06047e0458b86be42421abc83915d503ae1b182af24121a9c954869101d50cf625382a1172e129c7b9858b132618141db8fbf105e1bd41e9836d06ae298c0ec8bff185636ac19e90528b17129c4c98605076e3efc7b9912f06af1bd45318bff105e18141d483b716b233341ab811903f6162c4d88f751ffe40cc66183e90a661e1a4c9c4a70542201e5cb8bd71952201c65c483997ae32e44c98ca8900f1b1443985f70172201c41c86809363047438f8b8f0d0921ce1d79028905f34e45eb44a798ca335c5cb81e507ba041c302882f0fca039c029840909e2174c3338a6302aa053c1b0898110e626bc35f8f25185632e45ac8c8d0682138c25349af877635b2439c3dd069a26b45ff8b5903f621ca4d6c2171fd212fa4c0c09d09ea03f2439cccd1972323411784271fea3bfc0cf928c8ccf039c333437581ce445c1ba482f905e0e9460d88731076202c5eb8c2b19721ba44ab8b58905f0e9453187e507ae20bc45bc36509e520be88b80cb05fe21cc417883a90e7234c5eb482f90162f5c65c83c5116d1f960ee8aea8fbf1a14732899a8e13161c3b04667a22e298a324c0d50dd240bc3f1924686eb0d4451e42ff86a2260212ec5550fbe40ba122c09d19c5090e17f910c843b26940d84107820e32a210dc0bd030e237404881b6839b1de4593410784ba319201bc6e909be122436085f50eca184c1e686490c6a21cc43c83750486091443388e1105e1f9440986811c26362c0e68283006e199c38481070436087403448278e820d240a28555104e06424cdc3ab1de124b689591c48ca324b4473880501723eea2bec091004d097666b88c704ba0a7c1d281dd15d62f5c3ca899b1856223c41d880b103e19442be910c8ca330ac7338b591a7219424cdcbd7222e15f665c86f509be1ba407990fc859f0474167437981aa22c212eccd7118e32e42be8b970bee137c24486c5017212ac0ee886f108a202412e837915d608944cd8c2a9357211432dc3510cb515f626f848917ae2e5c1d186c50bee02e42be84aa935304ec0db49a786a2234a4d2c121024e009a167c71f059d268e2d09024932b0bec3bc892a93030d6c58a497da0f63af411c900a92a71a145c587c4924b17fc3c6862e918f254c4c08a6312fa299452889250f7a231a492c6150bfe1e34492862e92fb0a8c5328a510542284c51389951465254e4c082a31302298c4a98a5100421ef453288c794b628cc53384df076623544634953930229445328a1314c2289c3088a5b09be254c4be484789fa211a4d0c35b07bd26065288a4914ca298c4cc87bd14660e944c088d511a6210452d88c509be1c024cec8810d09205e307881693370d1432d44db89b21c0a254c5ef0912136c25449999426265e0ee8a48932b296c4c9c4df0c26254a4c8c3e123ba0db24c7c4f910e1263631f827493170ef4369866f0f15262685490e7089a3b2a4c2c6d30d51260e24a88cc93030d6c511497f890a1a4c23e497d854228ca359c7410d6525ee1dc896a92f3)) (q (ReplayFast.packedGroup 6 0x32c5db8961189e31646348c5f09ca0474374857b09fa187c2dd88a311921f5444086ff0f86146c35f80b50e31072e10e83ab176e072c88690f901960f044b08c4f181e31a45bd84e505521ba412080d883972edc4b08c4f18b231a462f84e50dd215ec47140c58962145c27880e7044a02fc0aa814f040a0d8406280fd09b207a462c87ab025a2fbc5988c0f187a2dec154811d075207ec19d82cb0b1904b62f6812c829b051417d40c5818a13d404c80fc825b04b40a6892e825b22dc15e821d09e2053c0aa84090b8e039c28b83d921f2053430d81cb017e0d8410289a5130203f43ca8459025a0b9430d85b11e3a07047d0412d82aa2694102814f0ba6171c2e882ff082a069c2a184bf235e0bbc09644598f2a0eec6b889af0f0e16c425781b905d246ba0e5c8b7029a072c172c1e90af20af410e84090baa171c2e8851707b243e40dd919110da04ac8a3853d0a7e0b6420982e5073a093423d41cb857a22dc10e822507b243e427881550812171c3d580e7029a186c0e585e711e211640f48c4891e307a45bd45e783d231aa22cc4590bce32f20e5c795077626bc3c381ed233e1c9439581cb015a0a72477c12b067922de0ef814d108f07a455d4597907249a48d180c88b070e8c4d0414d857a211c15e887f03be0da415e82a1029a165c2a385790b0647c48a3809d1925165e0ef8aef057a0a840a686090b2e077c45b861f114e23144088700916f1394569487f85420872275c6c509d6256c30f48478542147a2efc5e10bbd20a61e18aa68fa702441468e248f471f4c5c1477185ee00cc2e646d9909e02b434a84828cdf3b8484b8239208117361578d6b134a06fc4bb451789e210242e980e7012e173410244918a2e3162178c2f1202911c64bf84850d4e19bc336893e817f09340708491017e02ca00cd24d08e2006234cd19f05391a1e31f9204841b1114865405d8e9e01743df412d8b8e17441ec81bb025a08342a180510db20b746e446358db64ab42f145058a0a15ba2f4ca6509ca296a2e1c24d2451147e10e894c89db05148fe425d81aa0972261c3b50d0d05360a6821d03be2b920a6c51f0b2e087426181df0546170c24b894f06d20ed430d878f07d60e2427685e9029a2a245458a8309d6251434c414d8bd2090405c814d15da364456c414d817225440a68ada8b870a8c24b894f07ea2bbc5468add0b1e2542261c1df0a3e165c10e87a309862b2a276c5a1025618d2261c369076a186c261878f04460a8c30d878f0dea204484f8829154e0d2453b44c390220fd42f686050986324c577893909da165447144c386d222242e184f50b4e027409381b70ee2057c68a80bf092212f425c817315ba29e42c784c28afb025c2be482995de2a340978ad290232b4c3748aee8f470874941414d84821e8c0a6476184823f9a3abc0d5189d1c661fe917a8c1b025c013451f8b2e08740f4851f03be2ada28fc51f03be2aca28fc60d0e32077c28f403781aa00da28fc61d1412186c55c88f30b2a0ecc649891905ce147c557471983be2ae4557871911e1183650483f50c1a077c479460d83be18342f68aaf0e3223ba276c4e509da2af238ccab709ca2aba2cbc21d0b2d18d671291468b87169c09f459783be2a5210ec1e9043a165c2e18ba2864718245b58bdd06462f322e1c70b176e1fb41b4874d17a616145868bdb17562f1c1a4874109ca423484a8f6d210d165e10e895489e7193c5f0421d843a13cc2cb85c305462db22e1cbf718021ba4272860b0fda2ff42c28b190e0222fc464880b0b76255c065911717c5165e10e81e7147d13ce10e81e917dd0c8e2bd832285f71d041a4819110521d8213fc3490ec1036631a85c301b108760f4861b0b2e1c2c13f83d3076a1fb41b483eb05460fcc10e813b0e9a1e3c27986090bda0bec331cc1f185e161437484e511c50bee30488110cc61ba4272884702561cb471a82fb0d7e404c37f87570e322322423c60923b6187c45088a7101621d446289b312ae39845a846638cc62d72408c663169513ce37a8c2909ce2d4c1a4821920a51386374812f12ae2d7a1a6ccb519a22e440978cd2843b0da463b80df01c603bc10e427f8e16303c30d8c4f04fe1d3462f87410f2a31a437a887e862b204c46c427f989e25841e4861b06ae13cc45b910d0b4e025c62c80cb187a13845988315043231ac13f8b7b069a030c104884684ff17b4120827f102222144a5486d8b0a30da2ddc88510da16ec30f466386920864331498da37a222a4aec6e9189d165e2f681e9131a264c0f38a490c16299446a84e50e022324442894b0c3e29342cb85850e5a29846e0895c936744d45cd4993931a07a40f389931491252e30584e11295177e2ef8a4a9327299c53282a3025e289a4c6c1e714b50d3e1a2834e916f16841ab487f8dd244ca43ec6ad223d211e22d91ae90632e443a08b708fef328c3a08c188e170f5c45b466789ea038c188836110f90dd665f86e919b50d66124922886af13cc09384f302b2025c0d9434f8e821c2a1a6c6050daa26ba198c3cd16f90bfe300887e820f0c1c066836081bb025c0d4883080bf2ffc0a3805f0542335c06e810682ff494c4d640dd99b22f5c5ac83ab048222540fd86c30fed017e6328bff028e336417f817f053e0d5c02f83310742087c0f283df107a23840a387932292) (ReplayFast.packedGroup 6 0x306060835884771d9c26341f7877a1af20f1c4671091072e00783ec80631da40fb400180620002096c29f0439020621384508037020400d81df1519041e23e859b090902de04e85ad09ea102c23840858d8a078a040c1df0102006c5774081810202dc00d8af104b629e2040c2d300362a5404281070c060edc05b812d1f7e29e40fd80810c3a16540028ac301f213d437a8315159602e4784408194f20d540fd860301022aa41b38ffb10423fe2040c35503f609041db83a905520f2410c81cb04761c5c3ff878701020fa46c2424592fe1a9c242410783be0914083431590222a52186c4990f4a06e2177c839036109160ef801b15ba163c12242d3854202120e5c1cb1f5a4a7a122c1df00360214169812d153a0c341b3815f048a2b7453c8ac3023a0bba186c12d003617b454e8add15520cfc1548aef1336206c442810515a50b4e0ef830d00362b74572871f023a1a1444387af05a629e2186c01b025a077c54e42ffa08606dc085817485df1c7c1aa84a705a50b36363896883970ea40fd81ca84af145412b42cb8fae196a12bc3c32529078e65586c3195907861aa8b2e83970cec166417f821604da0abc1b7036216b409b4139a1da42a42528f18819b0544066408583be021400d8aba825f16b428c410780362a3205bc01b016d041630584ce810b006c04240b7825a2a72042c1e3108d01ce20985410a5a0142036c33f0e821c2200dc06d018a01cc09c8073020a0214036812d016e08740f486090bd604bc08381570036313a097cc1902ae3122083c6090bd62f8c60f8c190037137400d4073820e041405b8073043902de0f4808505422dec05b8c48820b01b40628105025e04e60f48c2902ae317a097c105010a01b40f4812f0272055c60c8b71175616144a88c2e82af445c0f0815706ce037c066860d0cb104e608281e9025e08741d585ed0c1202145bd8c49176e161405c8241189e2cc426e81fb0c3e200c12c412f844a0a846074105820a041e042806d018a07a45c88ca318be0a842738cd112e60c8c49b8dc510e5031688680e301be06d40ac85a110560312082c1e9025a04145b68b9d16f60eac1508138820b07a40428105020e087415483af0bda1824097813917ba32fc26e85850e82187c0e588a0827308742f683010a8e1d34036812d0c060edc37a82cb07e63efc19a412f8c12313c19f85850e82137412b4107843a07a42f683010a8e1d340428c4917861fdc2c28cab0dea326c1f9832e820b041415080b78bda1824627858509ba187c4518867016d04161508c48816f312463480b90d8a1a02042c06d025a021410e8107016e04140978bd3075a1d946148b9105de40da097c06d025a021410e8107016e04e40398c1f16e204bc617413980e62eaa083c601228a445c0f081570ba6037c08380cd02fe009c0da80971e7902de0368139016e334c082c61902b2168427f856f24b203140828dc0816f01b4096808502722f7430485ed0b0a02da0e5c81f061a2d7a05bc0b719b504e617f812d00da021410e861b03d20c5404286f502721fb41db84e718522e443358b5307e608440e541398f2a04e462f43158a8e1d3430481e9025a01b404286f5043a186c18a83b70cd60fcc10885ed0756198c19ac2a9079216143a0834d065e2e6c19a8b5c869b0f241548b8716960cd612081fb1b360cd2197c3c90552182427286e90c3e39b483a88a304322e4c58043158a8e1d343ca8c69189e0c5460741398ece18040dd8138862b1ba43a0913285ff04b403680850c3607a417f83150ece18040dd8bb10f2a04e2191cbb7062b1fb45e942ff80da04b404282cb8c1208745e38bab17b617b427285850e820cfc12bc61f23c6229209cc61921f205642d084ff0ade49646d9837f0d3a04e2042c601081213c428b80bf010a174c0aa814f040a06841b08415135a0142062c4ff0485021620484f1017e17440aa814f05fd01ce2c2808480db01cc0f4806d18b21fb4660406d80e601b42f686090a8e32845c691db09d6331a039c06d0bda07a403980c504ae1fb43d58b91194632d43e284dd0faa228c8ed861e84af1fb40968bfc818b21fc2bd87ed0f562674451861f127a251c64d4073825a31245bd8bef0f8a258462787d509ba228c48e861e80db17b4062807300d9021619f86b280db0c8c0368b8d1962331c0978cc880db0c8c150821d0fda047404291170fda0d342bd84fd00da032c3f687ab06ea336c65f84e50b76232437f86bf01e6095a042c11d010a15ec1a640858596336c0428cd085971eac05b806d0f4e13f42728cb4816f30c465f8b9d09ca187c450880b09c101ce3f683230542087430d80730dea0fcc165874d1982308c6588cc716a21d0437480b68597163c3d582cb1722139c6148b5312ae1c7c18a929e85970f041978b4b183e0cec16543c185ca30ba197c4e50c3e26744514323865e0a843f68bd317b62f1c2728322865f0a8410e87ed0c3601cc5e68bd305ca2eaa039c60505421fb41e99145222e0d9c0ab85d301e603bc0768073036e12e415a85b1081e0cba0e5c1fb04323fba062c0c5039608740f48bb70782316489781e9023a31ac62f857b01090f0610e83ab03d231646358c0f16f61d9442d82ef87920aa437b41cb818a07a40e542e585520cfc3ef42cb85521f7a0e5c21d0396451488b912f0ba6))) (q (q (ReplayFast.packedGroup 6 0x306a3acc01b14491d5e00d8b648e5b006c548471f803628ba38cc01b17a91c2e00d8c948dff006c60a46bd8036302a359c01b18f91a2e00d8ad68d13006c629468580362f2a340c01b198519ae00d8c848cc7006c56f465f8036316a0f5c01b03d5196e00d8abe8cb3006c562464980362a9230fc01b1569187600d8ae68c37006c52346198036318a308c01b1871183600d8c608c17006c531460980362a1a302c01b16ed17b600d8b088bd7006c57d45e980362c722f3c01b165916ee00d8b568b2b006c5aa458d803632da2c2c01b195d160600d8b468af7006c5d945438036295a255c01b159d11ce00d8ae888cf006c64543a18036335a1a8c01b19510c6e095872d0a7d0b960f28c6a8597109c27190c484ff184c23342578b46185441642258e8215fc7d888d704fd02062718080843f017c082411f845e469c9409043036501b62fe831a80bf006c08f805f00da051c5fd8ccb06a2457c46f88eb103e21140ee893515be2f3c11284f1184a087444b406d80be047c03687bd043e17fc19c8bfd17a63344644858f1969087e3de885317fa1cd41a887bb0746150c12089351076087c3e6876519a5087e613821f184101b62cd805f8036017c12b87bd10a6047c3a682cb05ca01b42c0837789f216bc435833880db1ef442992790cb620fc3d48841118a185c2fd88910672136427b8959183201b463942e590a615ec42983e30b5617ec19c91a70b090b2e12b88530e9a1ef41f18c0105ca0b2c2ff8339234e1632172c25710a61d341f185ab0bf60ce48d38be317ee14845fa42cb88e6300a12bc11f0b6216ec1a881dd04ae2b7434287df110e0ddc4d542578b5617ec5698257159613dc92488910c6217442e9853b1586161c27186ad21cd095e1d185f709be02e43628489095621bc42288090595047e00d811f199a047c12b8cd30b2a047c2cd87bd10a61eec2fc868a823f006c12b811f19b2047c2ca82570742214c30b87910f6e0b921d0c11f04ae0cd60ee8af0823f006c2ca811f22be23ac4228335172e0a7c5eb411f8b2a095c3c8915f11ca23ac44188450d0a0cd40ee85e70f7a047c1d045e792ea2a32172cc3105ca33222e6c01b00bd0e861a883a111a62f322cac25718062ff400d8bff04ae16ec429873508e515de27c92488a872f245e885771751095e00d81470bfe150c12b85950b77077454e459598022ff41f18853053e0ce48d3874d0b1b2f8c5d186f517ea2fdc3a086e9106d095e2c682570b62006c0a385ab057e0a7c2ca8335108223140ee8ad317b22b2a2d8c1dd15dd163612b858d0b370774572458d8b1a0a7c2cac1dd1529163619a883d11021a1423842578036051c2ff83e310a60a7c19c874d234e095c2d585850b1a32d46448bd30b1f0fc456683348b1b16345d58bbb0a422f1a2c6c351066a20ec420883f103e23143d4858d182e0fc460f458d8e8201b43d98b3c8b0b33446488c2f197a14863a0852084af0e842c08cc11852047412b45818b020cd45d582e51799160641e883f11021ea43428c2300da320a2bdccd1185e0b94663456f83ba2b622a1c54316d914ee205896d0ef214ea2a1c01b028e17fc2a183e310a60ce42b785ab17222dc41728b8c8adf469c5c38b910e9a2dfc41885208a870774546452d8a5a44148498759224114b690791070eb6425219fc909067e262422590ac8a3f006c646451b8a362d3c38e8b128a371c6c38f8b168a333f5c0e48f568a2b18542d2907089d7210c1ef44e58b5e197a270c6b1226e408a26ec57f0ec5133e3e086ee84a718443b28252898f006c66c44af80362d62253c01b15d5129600d8b9688e72fe41a78be2875715fc80d42b780362ffa12bc71f04ad087600d8ea283d31b0c3608b7283cf006c5eb4109821249720efc01b1971041600d8c6481b3312c00dc1e90036079c06c894d00a6041453040d98036253410e82a30036079c08281df075628cc5328a5b14c217a451388d50c1644bc23982411486032c06c421d83ce0872052c0a5056d11ee3748b4a85530f1c41442878b8e174451d82870a79036615483c901b111c60ee8adc87970f2c324446786f2468419841d18e82303a03ad1a7045e01d40e84459840a074a20ac83912190f0e0a88c6e86471ab488143138daa3c1a082c1e9003617b410e8a5b14ca17a42c28105114e23141508a3311aa1c0210ec01b1491077e0ef821c85a748dc530421d85a6087450240bb998e0474600401b80360a7c05d412d86462a5205dc01b0546077c05d801b025a211a05dc0bb062607a455d85ed18d6457c4748885189e31a462f8105018a2472189c1e90bda0f0c2c288e9110a313c0828c688177006c30d8795062602ec20a81e90c361e5405d86f5176e2aec6278c6918be1ba406285a7123a444220ac1e90b0a18242f686f51276187c4518881189e1a145db8c5918d21ba43f543f38eae2eda1f6c2050d110f0611d878a8177006c15180bb03d230f205dc3c1017507ce301853f115a14ea05dc0bb003607a40ef884718d604b40f98c4e8177006c30d8795062602ec30d879509f60f6635690f48787457c63543c18546006a1d6c3650b990ea61d589b086b31fec3cd40eb876a03aa0e5c00b0395000624e800086a70f243b0434d8be6160219fc57906a50cee0198864866b0e844d3432f844a1c2a169c2bd0a3d) (ReplayFast.packedGroup 6 0x7ac27b83610fd243bc79087b5088a00aa042c18b032a3e8c848804d00960c8485a903b20d6110411a8b3c8027022c3de803b10b2037c0718ec902760f4c0408229010a1a3c009809f018a1d3437a86ad02c6024a062c6e918f623542cc80c482c73e8c76d911d031648da049c6f509ce2d4c614821920d5021642c8617010a03cc44840859d9200ec04587bd07a601d437a813b09520204049808509ee01b42bc82a305f6058c6698c89172205c627188b482c70b2c3078b3d182e089464140938dd231ec06285911961021635682a30dba0214889408b8f7a1bd442c84a901021fb418191cf0116144c049408b8606473c3de83d3225e076442c80df058a3b240b187ed00761bd435680e3095202040dd802f02e217f403683610aca158c2ad86a3091e1bd435680ef05460fa41f385df056605f46e68fed0116287459a8b1b06961a0a045c08b16790ace356817b082e3fb4047926b0566146c5a586e9223505c618191cf0fda1ef437a885909520204049c76901de0a8c199403b892e13e442c80df09523b2404087bd0dea0a8c1a6813f02e205840b2809300761da4199c333067100ee42c80df012613e407184a90bfa199c1b0840f104212e43f9848f007611fa199c6e90dba021487b8ee309be06546508cad06662e0a1a6c2a30f7a1bd424b84f910b2037c2548ec901021fb40b187310b46024c2fe87690dba0ce437480852216065c771433999622d2c5c38cbf06be0cce1d78e0682e30a8c3de86f5092e13e4764813b0952020419981710a260ce20b8c333027e0a8c3de86f5092e13e4764813b095202040b8833986721ba436e874d010a43dc00184df0fed0ce6658859305f505c642c8ec901c605c43de86f50276020430b85fd00da15e419c86e9018b03142734339821e1a3c1e983e907ce39142ef88fd1bb61972199c85901c63b2409f81710f7a0a8c24b80810ed2144c3b485fd1d92043c3a686f502760f4c30b83330dd2298491b8e6f22b60f9c2ef413f89f2216406f80e31d92053c102857d0b5e449c1c7804d07d204fa199ccb1196a15fc06242fb996a03165a582fb183d022e37484e321dd02060628339092e00bc04084970bf6216406f80e30c2e06ec89791cf09fe13dc2f1849501161954326874b06650206062834d0672125c1e9885901021ef403a83e901de03cc3568425091228ac5dc8b0506be1cea244c6f50912132c27191ec89130b2c514858b1605109637a8a2d09ce162c583434d867203142fd88590c2e03cc3174339898a1d9404087bd069a1da419c84d3084a17c45e18bab09121ff489788df102e2f4a269c52117990d3604087bd1466109408d834c884b1ef45e6434d8f7a2f1c04087bd146613143de827b0e3610944728883069a139c89785211755109626283b30be201b42bc84f70bfa031442c80cb010209ec38d88df11ca23a48c488830f5a0d3428e8d89038a17042de83fd016a134c26b84b902fa138c212848f0a1a14861a586f28a1b01b427b84a910b2037c76487bd0a1a16d45d4816102ca024c2b982a30075143627b85fd0f7a44bc3988ba4898b031425487bd17b912a642c861701e6249224bc6170dbd0ce63de8bc6825b17fc2da9232818b02043de8a3303ca1ef45db4081818a1ef40e38bc70672151c2d2812d00da2f0c24b80811775125e3f6898e86731ef45e380c507c6125c5e184df091212a45dd84f9067216bc04e91270bfe0ff43fa8bdc89532f1c5e18bd30a1a214c21d83ff084e469c21d8bd317561d343a090d72316429a24bc7bd17a62f1c1f186171132469c5dd84e3084e125a062c7bd095213145e683e310a61ef42d580c5234e1d345d58bc70a422f4a262c4a90f7a2eea254c7bd0c2e13e439c8bcc892f1ef45e98853175613dc3a690c68103125c04082cf83ca1da2040c8530f7a0ffc1678bab10c223441a285910102233c5e9877117450b3e3de88e10d622f744408867102a0ffc27488530bee1ef42ff8bab178e12a470982cf0d7e2e8c91d8717038213123b8c5a506ad157e15787711e61055e691855f01590256013809502b6055a417c2a103cd18ee1d6863a905b02e478f482ba2a64a1234bc6970ba6495a414c65514a620ca410c6431b711e8e3d18b670d8e2efa3d1c6c30d822d8233cc4031eca19e22f6cb0309f217b2042c7a3010a2524655481b928a29fc3618ac89007259c56346c9a4e206bc364476f92ca20e4118450f8a1e1dba3f5cecd03023f32031c23500c50d76305835d02091f7e17483708faf137c06c47cd83ba11ca32dc65b03ba184237fc47303ba1862359c0c324e5187630e81dd0c1919ae2748a5888cf119c33586110dfe0d3c35947c58af61f0e10c86bc8f7743d488c8f2309460b9a3d9c6ad004a021a06ec1a301b91426284917e8f57006c2f7c3a71cc50f460a38793004a12ba12ec767247638d4466402187761e1c38b87ab18d215e41dd80210f661da41b490350b5e0fac1e88cc70bde334412e8aee8bdf2b4464b8c79196630742f783ff09fa26342aa47b380421ebe0ed8aee84bb2f6c12e8c2e8f570eec3c38717230e1afc30a85a50b461da431784d904f2313462a8c47187617bc1ff8e1310d2220c6c4401b80362f123d3c01b1af91e6e00d882e8f2b006c6d541478036051a3b4c01b118d1d8e00d8f248ec3006c6bc475b8036)) (q (ReplayFast.packedGroup 6 0x17642ee84ff124208bc102811f0772030208fc0090366044444880f901e61764490802702b606e4151836a818300bc0dc8715023e09d48cd85290181047e8eb80c18032324a051c009053e0a8c0a386ad037206cc15f86f5124617442ec81110a0213fc448822f01f203cc490802702b601dc3a6836b0d4622cc71a40098122025c04e80fb01ea03bc06082b90bfe0ef400485ab11220d2c15f85d1124207cc0da87288013030407d82b90bfe412415180a300be0022051c0c1057217fc15982b1013a025c051811f0356069417d411f8146030415c85ff05660ef407d80ef01ea027404b8091053e0a8c01d834b0ba2175c490857d051a08548bf815105ea0f6c19d40a3818203bc07a80fb035e0c0c1a589208013030415c85ff0566027435680fb01de03d4048829f0546028c004836b035e00ec1a585d1124215f415a80dc814702748248c93012e04dc08581ab0dea047c0518ab715660c541658aae856703ec15992328013025c04e82b9077a078406086ad01f617fc82480ef01ea0a8c00481a5066608bc1a5878b124244ac2be92bf02a20b26062863c8013025c04e82b9077a078406080fb0bfe412400482b083c33b9420e88af0e65002615183bd01f603bc07a831303c21c5c354842f00121ab45988bef05920d547bd41e18d5a0c8c3bc8c3d1892424c87884e903c2300217dc6ad077a03bc07a80fb054611dc4ca8907085e0e641918c9307ce0bec09c84e915dd0f9e0ee8aca86471ab4649832318910ae606080ef01ea03ec04e82a30d5a1e4431885a5035e06ac0d285ab06f624841ca83b905710e56370837322450dee2e5884a86e7017c481434d8bfa0c2467785d31ddd0d2e2e5920a86732404824433384de098c04e802f01de03d404b829f05460ce42e585cf124215f41028332867309bc131809d005e030407780f501f60a7c15192330c56174c2eb89210afa0cce0a8810f24b90c8e09c82fb09d22ada17dcf550272128c24e8f128573025c048857d051a142207bca6901ee422201bcc3b1866261c5558bad164600dc61a42b1818203ec31885ab034a06ac07780f50bfe0ef431791870f0e17442e986d304c602cc2be811322fe0ae439b40c1813a0ac435680c085f343ec36082e6856302041d040c1828e03ec04e82a30182058e3cb90f50c3a058c64940c18b9a0ee40a380ef01ea03ec04e809701220a8c47c80c102420ac4444830305f20bd4940865b085e0e640be852f0d5a1e5c17d43038afa222404b8091051a03ec04e82a306ca068c06e81af0d5a04942e485d10c56051c3cb846725020bee87a910908864362142c28515c10a4e0ee8285998e2bbc1d082850c2e0f741498c91058b13e42d7803a85272bbc1d0828510a625041d2829302760b142138cbc858b15fc27e8c2f068a1d0427585568527214c2a3874d0876185c3de83e303a6469c65e8427185e2f6c3a0901716ba086482f428583ca2992121c6150b4a217a0e8c5ff072902261bd837301120a120b8c8251046203c41f885c807b020401e879b0542024e30581e5020900f60a38085007a024c0ef84e3116a131a049c2a3094900f60408085007a1bd404981470f26138c87e80fb1dd605c430d80830bcd05c60f2860a812703640f28542807b00f40a38793010a13c4029822f21c2024c77580f50a8a0b12049c447088a444488f8f6d21f900f614f84f10812174c2e39171028e1e4c040808522ee024c035916b013e010c01e84bf09f6058c87a409389e210242b481470f260204042916b0e1e045c0498ea109b20a4c01285bb116a17aa049c0530b6d02060428081028e0744121832f01261b8c37a829f0a2e13c41508155034e1e4c8b5869b0e9e16ec2c081710bd5024e1218081028e024c1e98d348127090c04081470f26024c07180df01ce03b44d2879b058b3eac0e08f28812702040a3879304860cbc88680928567024404b81a5035603d4077816c848702042e6421f9db6435422090b483a30214040814703a21fb42588159221a090c3c9879b0dea038c06f8507222215f40138eeb121a113486041d1810207441e981470f1e40742e641d18102087c04081470f260cbc049416389c613a438540938e9a087435691248103024c2d28853010a064404083e30f7a1bd48d382b30b4a1d340b18c29196a0fc40e888ca82c7058c60f8427059618a487041638e82058a159c4e7038e0d143a0870911b2074642283a5111d024e042801301020f8c42987bd0c2e024c01d81d108f61ef437a832307c6024c8d3861700761ef437a86ad056643520e8d1a70dea08a435681d121aa440c159c0fb088e3b6a0e8c4e7038e08642c39066838f1ba460f41918126214c00980810f7a257437a874d018a058e356911c818b074462f40938b4a00aa045c4e309d230fa042c0850a3e0e940628c170102022c447883b103e024c60b834502760564644874103222cf2062c51f010a214c049c1e51499022e28f861703a6032c0ea83d70ca602040428c17074a223c41d880b0506086459e40858a3e004c61e403b8c62490c315402ba21a090c2e480f32465004e42c80810c2e00ec3568013228a00ac3748c7b11aa2d2c1af808301de3b841f48eb480571ef476488590076022c1e980750026185c8a280df02ca058437a86ad01c60f740e390d501de3b6c02d80850ed2) (q (ReplayFast.packedGroup 6 0x17c0f9835517dd07ce15180a30b4a017c2bc82a318be0a8c43b8bee837f028c01682a3037e31a20e5c17b1cb207820dfc5a50526334209ac2a30f2204d20c8c12f02e70e1c07e4135814616bc1518135187a04d401680a30b5e169409481598102324a09ac29f001200b405185af026a13dc063851301fa1e841a64135814616bc01682a3001204d435685a508b60e5209ac5af005e1ab42d286eb0e1e13dc31286212526469c327864d002a005c24a850b1ca6178a097d0cf025e112c21e8ec2825f3af422290a082530a4c64340a3853e0a8c0a380a30b4e1e5c35687a71f79028e2e6814700120a7c1518797023e028c0434123a2da1c42051c7a70dea3bac0518365055e427c11b911f041641da051c74d0145047e0a38797065e1d343d386f50147087489940378cde1d3c0bd8d3b0e1d00b6004829f054600b42d085ad0b561ab40a385cd0f2e0ee401b83a10b5616b4040865b0146077439640a38b56028c37481dd0955028e77085ab0b5a168488f91d90e1e4364297844511260e94380875b159a234a01bc60d0af6184406c865f0dd2109c88f91d921b100b6151802d0256173401b82bf2131023e4ae8bb6806f00b409582a3011e017c634802d0256173401b819f0252048c084808f0546017c55d802d025617342fd8037033e048c04780a3023e0a8c02f80090546257414f86f50a321ab42bb86ad131613e495486a701fa1a4c397411f854600b4095808f00be0a7c5db40a3854600b4095808f00be04a42e680a30bf60a7c06580f30c56174447d8bb705460a7c2e6805f18d20024627862b12ba1bd43038c491162137c43c80051d9a204c11a828282130c4494740a3805a04ac151808f00be2cc2047c02d006e067c09585cd0bf60a7c15191cf0e86185427f8a110ae213e434e836b005e1d1418c831f02c61bd43c881f70bc20d0a01bc02d025617342fd81230252002414f82a3036e04ec01b805f239e13fc10d815911ba05740af84d909ee13e412482290d5a23ec7f680a3011e29b45998b350bda10a459c408f8f621ab40958019234a023c27940a3897609d41de8c930146047c0848b491616163c58b411f83ba29ba084c6c109c1028e6558c0116b6250c1cf4037801200b409585cd036e0a7c151803710a6125c01581911fe603143a68b2f176a12046064037805a04ac2e682a3053e00240db813b006e31ac15f85fb011e028c27c86df0212262c14392a9166213246248c6909be313a084d22f090a10e429c852c814730ec6198bad186a09fc555408f877a1d9c2fd8123025204ac21d86ad115a0064117807911ba057c25b8135037e1c8c08440378b9a1db492484f709f203cc3568735006e023c6008b2f176a31340518ab6811f1db492484d9011e2e7c5d785f50e3a19aa047c08f164a2f945568c3f01470d5406a8f48811f1b04415402d801206e400481b3023e17ec30182a30b9a1e5c1b2812f0c02172c2e3808f00120a7c7f980a31242037c079802d020e10440b987bb04d60f420b9d1f31172268a083c54112fe471424240a3823e17ec2e68365066e04bc30085cb0b8e023c0518009053e0a8c46e8173020d04be08f85fb0c02180c2f2808f0146002414f82a3017a03e413881b90366081419b87970c3a1bfc0e582e6823f023c0518009053e0a8c08f80c704da02f407c826104e206e40d98205066e061c09781470f2e187437f82e70bf2072e17c86c10f561f5a097c6df0ba217542eb853f07b60e7416c836a823f023c0518009053e0a8c08f849709f21b7c0dc81b3239e03f42eb83ed005a09241cd831d0686492208fc11f011e04bc0518009053e0a8c2e688ef03660cdc1b281f30396491429f850302e6005449080df02e905ce0a387971fe60fb410280fd0c3a021c23486ff05ce00942fc86c102e61eac7af861f0af6085606a80d88397051c15185cd0f2e0a7c47783651fe60ee40048727047a072c1f6820501fa021c23480248397005400e824902ea09d4188891f039507ce2e6808f11de0d9400481b30772051c08f8411025e028c14f82a306ae13fc46e853f037e092411e82d904ea0f6c13741cb886a02ca08fc08f22ba14f42e885d9020f023c36f81470546150438b812f0146002406084d901e6248422c861d0dfe0b9c2fc8a588183041c07e40a380120a7c006800b0186104c35985cd0bf613e40a5408f80120a7c15180c10146002c061811f037206cc0e581f30ece0ef435686f5042a014420c80a5011e08a41b583f50e9a38d48d3852b0d4622ca047c32102be0c948d386a3011d02961de86cd11ed023e052808e842b1c5451d825f06d614f418b831d0ef9052e919814a839713dc0e541f3801206e406080a3042a1c540f9421585460304051800b023e00240dc81b30e6a1ab464980c3042a469c15882cb05c739ec0e08e8c8597111c15ccf1703823e42158cf1b03823e72137c26f0dad0856356861509fe057c1b5802f0772058c13a86bf123e1f448d286371c62111c70141f394761d4429e870d1ed5058e1cb86ca823f051c08f40c18c0617ec08f40a38146030408fc5cd00120a7c15181b903660d9435687971fe63e9408f84fb0e2a058c01280810b29047e06381c11e45030600481b90182174429f853d0cf6107c27b80c70cca0b8c31840c19e7e034400488910d5a03cc07c8f3f0366) (ReplayFast.packedGroup 6 0x4151819b0f220ef481586d504ea14bc1c88363009e04b40ac816906de006c1fc81931ef5013e01986170a26066c000806d05461e44815852f06c6031c36a83bd04ea0e440c880fd01be02242d1840f02ca0dbc00d802b83ca00aa019c61703760a7c151803304d209ac12f82670cfe013c51d863302e225ac919862f0656064496c80fd01be038c1888231039e1bd409284210c7e115406d87910e9a1a8c161408980020a8c3b480c70bfa13dc044803304d6097c1338f6f0ed63c1c25e8cef009e28ec2ec85e106f604d40c880fd01c60c441468231039e044c1798138826b00043b485fd09ee022413580c7097a0dec15181350fbe04e20b8d1cf0e62108209ac2a300021da427b85fd018e022413584bd06f60fdc783876b25b21e4481585591e1e0d6c524408980021da427b80890bfa031c25c837b062604d2044c0010ed213dc063829f054605ec30b806d0a264b640c880fd0196037c071819b027606fc2d1840f02ca08a41b78fed143a28545108a1b143e28641e286e90e820d140b88089061d06fe000876902f6288c0acc4f7018e185c036819101fa144c0cd81cf25b2000414f82a30f2240ac29785b502d207640ac419b818e0a8c0ea87910daa03520c8c0ef1e02074a0c3d01904723b0a0acc001054605641b787b91fda1e4493d902a82f70004151899882e73ddc0e08f0c82b313dc15182bf2491052e2a4854b1fb104e6815879081ab0dfc68340c18ed20b3c17281db0766381c558407983b62aea016c97116a500ae3a680c50d563ae40c58f8080370dbc17a4009831e065c7464001827203541dc80790036000401584f9069600b4004829f0bfe0afc82486f501820c14130827112fe244a060c2bf09f203f406087a1084649844c241398002006c01584f90c6204d6151879082531b0426087fc81ab01e400d802b000200b400482a3131e03541b582ff03710356151829f001200b4000802b0036263c27c80d524920ef415f81290366410c8938305009a22f40a54129857e0ef427c815b030e052c893800d049218fc21186d304e90356151802b0036171c1624079803600ac151837680370e842e68001053e0a8c00d8357023d006e0a3802d053e0a8c04380790af61c6400d868480f30a8c14f8087028e00b403c861f0d1611cc00dc01b006d01e61518087028e00b41e6807901b2163401b858480f30a8c2e68087028e000401680090dd203540ee86190d120ecc17088df0fb6202c03c828306ca1f0a03cc9a9066100de2f8859e805700040168009053e0a8c03c83a1006e32ac0158c3b18aa2cbc1ff86ad0b2242b40bd841d235a106c8ce800b121a06e432191c8805700b4015829f0012000403c83a1006e116c09a813907c6469c3568019025104e60168079026a0774142403780da00da09ac02b00f20e84000802d053e185479f845b06ae185479f8cab198e077456083ff0dea0c54058c6ad216900ae151800100f20e8402f802b0b6101e6000802d00120a7c151808100f2051c3cb86ad22123b84649844d088e42ec86c817b1a761eca03cc2a3053e020403c80b10d5a1bd418a8791223d02c603c829f001200b40008081006e05641de86f5062a1ab4881808b216a106c6cb80a38cf61aa203cc1dd00f1022e2268eda80f30a7c004802d0002020401b82a318920a8c14f8bb70546056414f8009005a00040408037011601e41518c4e80f31ba43098379231222fc380403789ee031c332928701fa1e847724001814616bc0df8081026a0ef42ff86ad005a002414f82a3039607cc0589187247618a401b845b0d6604bc09c80bd04d2000416c82df051a01e40d84037877a031c18981f701f9000605181350bfe0ef405891870c5205cc0f98037053e0a8c2d781bf01020f6c3b386ad005a00240bb845b03224a640308de91c42000467d419183e6002401680a30b5e04d42ff80b124761c941de91870c4618a40df80810ece169414f827501fa09240b187f901d102c60f98037053e0a8c05185af037e02041ed85a50e9a04d43b386ad005a002436a86cd04e209ac058877903361bd40c88e530f01064616c82df0362329495c86a281630ef42ff85a50f0e09cc3148623072602c407e4173839607cc09a83bd014617fc2d786ad0b4a00b4004817320561e1c354845b0c5209c40c8417383e600dc14f82a3014616bc0df808107b604d43b386ad001205cc36a86cd04c609ac046878105e20b646528fec82e7072c0f98135077a028c2ff85af005a461c314820b02e605ec0f0849b01862652105c1cb03e604d41de80a30bfe16bc356802d00120a7c17482d904160e5c23282751a76031c18286c88417028c09a85ff077a461c31481cb037e07cc01b829f054616bc04083db0ece00b4004929901fa04e418981f78f42078209cc6ad08b604e41f38c48827313a409c41cb814616bc0ac81be806f028c2d781bf0102324c01680a30b5e04d41de81f306ca0abc0e586ad00120a7c0fb81730c5200da0fbc0a30b5e06fc04081f7040b077453c41f785462cc401680a30b5e04d41de81f306ca0abc0e581bf010217fc3568009053e0a8c0b980f30c521bd48c3826b1fda3ab469d83f3062a087a0b9c0a30b5e1ab42d28009053e04bc69d8fed04d205ca0f9c0a30b4a0a8c02f8b310546028c2d2805f005a316415180a30b4a))))) (q (q (q (ReplayFast.packedGroup 6 0x68c04d8053065218541b78277105d014e1908077006a026c0d1811100a605aa050c03d11d900d645d803522c2031c24180c1010a458406384830182324a01ad161018e120c060851f0182458406384831926185c8b080c7090603041908337246602842ff80bd190e31fc01a8c8e818f0c840d1809b02de030e3de803d074103068b083210876192c00d40bd99121d0460b40b1826e06ca019c57d0a0e00ca054c82f0209029e1da8978806b1c6c2bf8ffc8067024406e401b803600cc01a409f8232076c53d40998c8e4aca047c5af0b65022e6008a7503f62a22044c5790a1d02062ff814680df033c04f406580ca01bc57f8b4280df1b0c3608af680cb32ac57e86c716b5018e20d8d970291016e88f90f50df6446202cc6250ab500f603281e50c1601642e6805b007a047a02dc1e500b601bc36185cd00c60e9c02c803d0e3e17e41e2835d1cc501be2e68063000207943ac40638102169c1ab403d807a0004252403d80b204140f2803d09e2039c02d81df0c16018c0aa814f06a20d844c0406580b2041202dc147098d01660a384c700b6173415e805880b70a8402d40638bf202e4094405b854612943d3889511be202c0f382410ec21e5414040598eda0adc3c784c2809f1a9c4bf86ac807f39fc7a282351e7500d601a8ed0800b001492a8eca806b006c01984431d8500ce227820c80373b2c87384472185000600d80010546024a014c37517b9006e151829f0112006c0f2808e8037006c30b804e80370a7c37a801b011200041518033006a41f401490ab01f603cc27c8ec101aa031c0cb90b11eda10cc10f4035831a060c0ca8f8b1f8a00fc760402980660a7c37a801b011200041518255006a3b040c58181032e3e2c7e290b12542042c82d805901aa1b7c2ae81330262403c15e8029046a08042b040598876111495c90a4806b00cc14f86f5003600d40584033853e1bd40448001054600cc07d805900b6018c06a843d00ca4244293908080cb06340c180650a8a3e8c2938f9280cb3f5c2938fc880c700cc0448059053e1bd400080990dbe03bc032806323aa074c0274065831e063484584792121018e7be81991f3e11e47d1405ba10a06340c18f991f9a00fe085803f0a8a1b7c0984059806603ec14f86f500b200d435690ee80b300cc14f86f501120a8c02c80d5089210f402d8527250201bc88184070ac63e8c0bc8fd680b71ab486a4059806600d604c86df066e03bc07a80fb00020a8c1b7803506f618bc18489210bfe05940604035854600041b883b906de03bc215804f251e058447a896a80670a7c37a801b01120004151805909b2022c05380d50076168c01a837106de0604019847f223e189c3c8842b06263f5c15783b9063a22ac1ce826304960972019c00105460a7c37a80590116022405380d509b200ec1b78371055e00d40c0818b0b461b7c230806507ca18bc2e78fab1fc243840198f392542016c94c904720ee018c794406580020a8c1b78371055e0a7c37a801b0112189c3c8842b0626262c8f992a90d4e193c01988ff2396058c1a1897b037a357c067813080670f5c019403584aa0dc41b782bd055e00d418e831f1d2e3ba40bc8e8f1db61184763806510aa3ce48d982071d3d00d615e8d051a06095416a92991d3e39f401a8206814f10ec22586ad1db5022e0448691011610ec224844b087a3b5495c8ec68117022434884d90036000414f82a301aa1b7c0458d3b00ee471c23f408b8d22022c0c581951efa414c08581310266030c1048f111ffe127c053408b8d2209547558eb7031a3a3c08581310266030c1048e7d1d3e127c1014059853e1bd400d80890546016405e808b09f20352045c6910876022a02cc29f0112006c37a80a90546095406d8ecd0fd6418c0c581971f3243a402c843b08824ae4862405980b203542d4855d085a001206dc29f0dea006c0448001054603cc27c80c701160356649808503ca30ea045c6ad0116087c2199102818f074c07f8c9301063a5c0c28ed51eda3b6a054cd3b015210ec356821e815302a495087eb01e613e487540a98d223fcc19380a9017b3b340ca9084815303cc27c87ce806b45f401a40a588c64a02047c08f18d101e62e48efa80db3b943b5401b8036013e15180890067079403c402b8f220c2200dc0010376185c00d80f901e613dc27c915103a6075c816838b01aa0f5c1ac91d70bf60034347859d09fe1d0c11d87d0801300248ce401b803602f40dd8001054600ac1b783d706e20ee41578ceb092a185c0ea888d0066059402682fd008644bc044829f0dea00ec06d853705ae23342368627004a0794597808f223d00ae00d80330c2e022400082a3017a01b413680f5018603b406380a922a2074c06d8389009e059c93082f7005501b605e801b0066185c0448001054601b407780c701b6029431385ff021203540ea804f1256038a084c79f09661a1c02680e392be3e0c0c58eba814b036c30b81bb0c5e1e443b380a5092a178c07182630cee365c39084230b461a1c007804d0a16257c3898403039e0d0a071c3bd0ece185c0dd80d50d5207542ad88cc81b7185c0dd85fb0a5e148c3178791077a0f02063c617007501b630b80fd00da074a05ec6170546003400e80bd01be042407e806d9e0200ea027c53106c5006e063861700da144c96c80330112) (ReplayFast.packedGroup 6 0x30401e82a1000203ec27b86210c4a1b740f68767076e00e433a86db0caa1adc35a8051098622741158b0d011a178c8e581991fda062416e80bd01a61da20ccc3e123b9016631291e100b2144403e4051800200f427b86dd007219d436d86b5018208843b3862101f603e41508fe9048e1edc29985250ed2014477c91e105a1030601e82a10002281c318838f0bb603e407d84f70d5a07040cc86dd03da1d9c1db803910be19d430a86db0272195435b91d70942106c0078149113a0f841ce82bb04460c5c060419990ae06620e0c76d03531e8c0d4419996d22f04362882c81d700f40008cbd170e03ac5fb8cbd16961ab412d8cbf026600e42d4892c81d700f41508b4b00260c5400080eb183e18e410c86ad0692068c3c683e9033236f482841a389f20e3c38385a9196a209c6584199997e1b0c5c3419581063b820c9c117058e040440e417d8d5a074c08f90c2828f00f40008103018607940ee8a1282070eec3b385fd09ee0abc1b28193075a06540818117097205f43bc837a82530ebc810410789be2e1a034c35305560ab4034403d828e131c01e83a081b3090442287d91012234c0e28259066e33da054c11501430eac17040879a7618e44e480fe8083002c04b8930807b000401e86c3094900f61d9803d008217c43ba82770f4e3f7201ec03d094e02a41e3882f000200f402085f105321b0c2f7835b010d02260d881b3066e0222049c1290e05010634085cd0002010441780a101260d940958033028e0e8401e80870f2e1bfc14c86c3033216b406c81b30dba0b9c7738fb711ce231488c870322c213648398107046a045c822419987421b0c356882b1dc2073c0de90bb21b2045c427802481b316b420584f5020d0286020882f0742028400085cd008220bc4778147074200f404387970d5a425c1ad8c6b0c0a1b0c41581d301b101062e6814704ee058c1da8199080a09dc0b185cd03320da4095833d0d5a00041da83a1028e32940d1878f0081068e2f585bb0bd2068c1e481f91a2e04c2020c36907f61ee4020874e83531b7488c41a38bd619f42dd4199874200f425381db0c1505a6865822f070e13ba078c84d0f1101162d28052806706bc019804507d21dca068cf8903823c4a021c043083a17ec0684045835e068c089809d012e03c4022816580a6000435687a5250205940a58099083e05a45bd8b31032f07ec5f74169a06240640cd900a82cb1ab46218c5d16ea04a405c80fb08b903c607d809d008a06bc019928102d20d9404b811301e206a403c816500ce1ab40ee816d8e9a0b22022c1af03460274022803282d3027401981a3035e05a4022c0fb0c2a01e4022819882d30d9404e80f1034606bc0b4409b8b96026a0b4d2810e9a1ab40a58ae482cb17ec8df412592c616e2089c033035e024404b809d034606a4089406d80da065a089cf3f0ba213dc924810506c245fc637836a820b13dc3188f3f0ba217f40cb876b0ef214fc77240f18066068c0d781a90c2e07541c4928f012e03c41888079022500ce01983650b9900ce01983690b9900ce00081650186051c25781a3066e0dac08287630066182423983a3006e0f7c345883d024a23842be8fb7017e1962019c09d02ca0dac0828033028e068c0b440338346030c0a38091012e03844b1828d006604943e681dd0c92198c1a7868a82d31ab43cb8f5b03923f6a0b2c091012e12bc0d181a9066e01fc0b486bd0c0a15ec3e2823f0ffe202c1a980cb02ca03d40b641698352068c2578091012e0cdc03f876302d203d4077816d074a079c0ee864883cf08641ef8841100208fa0b4c1470eae1c641d185f902d20e82042c45301090786228808483bf113404241d7880202120e9c4e3010907462c88084839f112c04241cb8b0e02120dfc447010906f6222808483771104042419b887e02120acc43d0109052e0a581588333169419c419789ee4a1a0cac3650c7502060408e5c82c311b40b0419386ca157a09fc7ed027d0646301831a831f02041614013802600f20c6c1d1028d0616040923a8307002c1f7417b835606bc3e94171819e493a0b5c4d50b7e13420b4c6c31cc5059e3f1833082630ecc3b286f7112903a63d080e90261059610a861e82c70004152401fa30e007c3c1414b82963f3c2a7910682c31da42d5918a82b33f1c865854d21ad055635d85e281af206c401405580aa035a03dc6a100f618548c7411d8caa1ad43ce406f96520474588406b80d601ba0a7d1031f9e432c7a9845f220d05260dc86730ed10066042856d22ea006209cc0850d4a10c400c40f781ee065c0c28e9681ef3f440c08ed481bb02743568085012201e406e81dd01ed017e2d4927b0a660214940805e809f013c0974135862a04f427340e9803a005c0744133901a051a097c33f090a0212096c0850d5a0cfa094c4e90109031e04280c711b61982051d1d70146107a08fc4270109046608b80fe8223185c67f92328213045c93a40838106021200dc4830036021207fc47f025e0212073c0190109038e1ff808481b70d7c70340d58c2a169401d40859926021464840c79d1a3e242258f968047469c00a8017004503063348768817b100c0c1867880bf017c7cb409b8ba618b202fcf91087a3e22029c3dd00bd00d601a805322c20c8403b88190db2006c28f861500f20ca2029c0350642)) (q (ReplayFast.packedGroup 6 0x14d40f68769254600cc3dc40598f1a004c374831511aa40d4121874d038e139c0d18827039613b42d58cb0807f00f43c680091df20a8437a885700720edc2ff8767007e3ebc3188059006216bc2d48265096a1da40e180870e9a0b4c4c8865680b31ab476d90ef039e06f485a90d5253a469a01fc03d05421bd43c684f910f9002601e88570d7e00e433a82a10dea1e341db802100260144000800909f203ec27b81ed0db61ad423d803f0e86227402c8769206a16ac09c841523ad01663b3805901ee01d42998ce080b305dc3b38171019e028c09c80750c6e062c6af403f80a2008401e847b10ae000401c8675001213dc36d86b501e603e435b80b30caa07b427c86ad01f60a8437a878d076e17fc3b3801308ea130c115803f0ed2022c0b79265122e1854487802700b2217a045c0f70d22499c6708198807f00f400084f708ea215c27c868d007219d436d86b50caa07b407d878d076e17fc3b38243203a0da409c8389071a18842f188cd0a1604840694009801200f43c685ff0042004c02880011f5e022c0498475098600fa049c03d10ae000404585350f1a18c42ff8faf0072008400985a90a5e16ac0bd809280bf05e402f408b807a1e3431880210026022c2d58a2303b629e2045c03d124a175c3c686310bfe3ebc028800910ae00e41db80210026070c01f404183a643ba01fca7916422d2c1e58b5280130004580803d10ae00e433a82a10f1a0edc2ff87670042004c0008ef9007e002407d842f1f5e18c41bd927b103a14d40f686db25461adc3dc803303321da423a809f00bd002601e82a10dea1e3442b8039076e00840098051000200241f583cf00621ab402084f703da08ac7f685591e1e05cc10c8237038e3b6a020c0fd06561e848098fec80630edc01e878d00120fac1e7838910ae00e401080130542000427c813301fa0cac2d785a90f4203a480982f5125a3fb2004c03d0f1a3be442b80390cea0edc2ff876707c2002427c813301fa16a4057800f833200c439b4009807a00e400088a907c21e3477c88570cea0edc2ff876705421ab402084f703da1b6c32a86b70d6a06641ce84750e8601d409c91d7115a003c00582bb045a40d4004876880eb188429240418d5a0f8401e8857007219d43c683b70bfe1d9c7d7863101fa02bc1c381990062050c07f403f807a1e3477c8857007219d415083b70bfe1d9c0108013000203b407a80f904ca0404318804107c20664018839d0e6e16a42d586ad06da07bc18b8005007e3f6c0e981c91501010608083eb079e010435684ad010e3fb2020c1010b5212d404387be804301d466d8041007a014415080010f1a12a40108a0680eb0104655805100ea09043638fb711ce2014094407580022e6a010c0210b560edc01085a9113a2e5404540218bfe0f740108474808300f42fe827902124124028800100822bbc6688b9b075e01d427285af013a1e341f48cdb037202dc08a80a1198d01d65cd83af0bfa41246688b5d197a1ab40e5811f029a05a461785ab206a331c66d82530142121c08a80b90175010601e85fd04f2042482482a10002185c42c8ec9027e0f4c08880df228a0acc1f686ad00ea2d7408c804082130424532803d10b2144c5ae83e901de0f4c25481890a8e32f466d83b306be046c6638497023e01d40418eae8237046c05041898542014401e88590a262d741f480ef07a617f413c8cd10e6244bc0ec8083068e30ba084c7af14c9022e37a81090d5a2044045903a8213076c53240c183f60ea205ed26901f9024e0f69277086203fa028c2a117b600f4028878d05422f7400982a1152a024c0ed8a328127014415080bd179a024c0008b6b0d8620ac05b81d3178d02f601e80930bfa0a840008b6b0d862c341d8825b17464a14472888311be21d441584d90bf2004c54a80db0e3628cc8248bd322aa094c2aa8115090e2eac05cc193014d024e150800116d60ec43618013152a0fa45e1928511d21eb447388c50bf200f405c809303b607143b481150b5e02740a44051854202f4028876d0002030444f882124561d245ed912516d62c345e9825b0e822e8c2618baa8183042401e84f706f60a8437a80c1058e4b6402d8bda821302f4028876d018200f415080010dba1e8c084801316d62c3412d911917461ab423c84c30b5e3b9c0b7876903023f7a084c2a117b502f6028876d01820a84000803d0c2a168c18486ad0351014601e82a100a2215c5ee4051818200f4150800100a21ab43a98535245613e438385af08f211b42d48513061220841bd83e5103a175c1db803904ca44ac0e1819902de28cc34881db062901461508bdb018200f41508001002602f41db803900a213e438385af0b5224942eb81090382070c51981350311070e01e837b0cea0a8400084c30e6e20a4419881d015e47d407e41c18ed211d409a84c3031305bc7ed410985423ef205ec2a117b9014601e82a100a20f941bd8013018200042ff8039124a3ebc33a85d7161a02f407a80ef038649ec40e86db0d6e02cc08485ab02f7017c3b4806b02f305e47ed4109807a00e41db82a1000211d42da84c3033201040bd40bd8542004c01e8051161a00e40608001017a34ec07f84ad0a5e1f2c45740bd817a3fa401240bd8bfe3ebc1db837b113a16d41b4901d0712042407f929303da064c7f68b0c80a3) (q (ReplayFast.packedGroup 6 0x1b7401080091e1e29a47aa81dd0071010e00480fb249200f2011c09d0d5a00240b18091012e03ec07a80ef007a00842ff802300f20d2c2dc91a70afa010c0b68053024246fc14680dc8087019c0da8042804700f404e85ab00ce06ac07d80f5013a1ab400480910042469c0b681dd14d23c3a001c011007a1da40108009000201a42d785ab00e21ab401180ff0c521894001800b107206c4093804b00a6005c00f80ad1fda00b65958b2516522bcc4a98b10802f014c00480010dba0dcc37080392229000e034803d0ed216bc3568021002216ac038802301fe18943148017005a000c056869f0245000e0008769002200f403485af0b56008c356802100e203fc3148625002e00b436e874d00ba000a016c6ad004201c407f80f30012058c000801f015a01940a08fed0e9a00b486b90b903763b7a032d1870f060dfc1c183bb099e0a7200fc64f0c8607b400f4017807a16bc35680210b5601c407f86250c5200240178163002e0a3c03b828903621d340329043077606348c382f1011a00b472740658e9a1ab400086dd00fa19bc001c065005a000a03ec00902c60a2414786ad00024a2c72982ec802f00f42d786ad004216ac03880ff0c4a18a431080f3001200bc0b1800100fa005c041c74f00c1005e00a808303da005c1c683970d31005e08e8017002a125431a4083a30e1e0c1c283bb0f82260a030c6dd00ca4462011c03d0ed201a42d786ad005e16ac00880010fde020c31086290c4a469c218800b0c9e190c32681ed0426007c0118fed00ca0182041c03d0ed201a42d780110d9e1da40088069007a16bc00091a7070e005406480fc80e310748d682ee80d31da4008803d036e00840a4810b02ea01dc03888390002165c07e84f90d5a01a47f6830d20260bcc16d8081100e01ce01c81dd01ad01a6010800900d5004601e87690042002400086150b4a058c034830d00be13e407d80f90d5a06dc0a98011001a04942ec832900e500460ae85a50292185400891ad00ea1694356830d0a5a44ac0ab807280eb1abc2b3856b003101a6004876902c600f42d2888900d203bc07a80fb0afa0d2c2dc4069911200240b1803d0b4a18540108001036e05240ae8127134a258c126805f09f203e435685b90bb2026c249832900d20a74235914101020bcc039cfed00d708145984069852e244416086ee80bf002406a803c80b706dc0a4812f0216242a02cc22f01fd015e0048c6880a3160c1ad86f8808300240b1403f85d6061201cc009000231ac0f48b790d860b3465540318b5a01ca014c365055e034c1bf80568027004c50980218012030c0b140138012265a007d107033642e2004c029001e00840098051001200e464d4029801e008400986c3076219440284013801200045c1800f00421b0400081071055002600080091602002400780210026014453c889511be202c2a98b4a8013003c01080290d8600041d9803d0bfa13dc004801300a20a8412d803100722b4c1e68bf71962225433e8131076a036c7ee81f9054e23548248369196a02a417a40398d861ba437e88c111c22252018c6f5239e00c437480390d2e102c2d488212456226a018c25b0d862b4c1e68bf7139e225433e813111be3f740fc81fd03fe202c37286e700d2076c0e388d50256029a014c001170e00040108013151a00f400080510042003c01486e905421bd427b803100731ab40204031827600f40008257172204f40a28a2716e20d9c04740298dd20cc43ee87e111c2231413d92850e022e3435f869703a5003e0048001173a014401080130012003c09d8cbf15e2059c2a9400f801e00a401e83e900120084009805100022e745788cbf0aa6202c0ed88bf14ce1c0404781d2805300241508028801f00240108051001e1ba465f400f801e0a8437a400f801200f40078a6704fa21f2007c03d00120084000800f01f603d4318837b10fa11e4237881d0dba016a007cfe103023baa004c03d05421d9c2ff83b70072215c3c686f50cea002477c803f00b2017c0358133006216a413280750d220f840074075807a01ac27c878d0e0e016401f82a10042004c02886e9026a03ac7ed406b80be016401f8009007a0a8437a878d0bfe008400986ad01063b6c74a8315026a07247d780f31cfd017e02c803f007a1e340048ef910ae00e433a82a1076e17fc3b3800101f603d42178faf0c620dec93d881d0a6a07b436d92a30d6e1ee40cc805f08e9016601f8177007a1e3401c85ff0042004c000805901f603d47d7863106f605bc035927b098616a440e847480b300fc0bb803d0f1a002477c8857007219d415086f5076e1d9c0108013000201d402c84f90e0e04cc01885a902de09941e78829021901d601f8177007a1e340048ef910ae00e41db80210026014415080010dd203ac03a84f90e0e04cc2d4816f0386070203ac0090042014401e86e901d600fc3c68194807f002401e82a10dea00840288075007e021c356805911aa40d4121874d038e3fcc27382190e8241b2043c03f007a1e340048ef910ae00e41db8021002613e438381330b5e16a43b481c302dd016601c86ad1db6016442f91030c2a06fc11790d480b34ae486a81bd037643bc85a84f7044100fe03a800900420144150803d00b200fa03ac009007a0a843c688570072000407d80f5085e18c41bd927b103a) (ReplayFast.packedGroup 6 0x115c3388049124e4aa452280c8802f002401e800f02c61ab404e80fd01c203944389127002e19c401380cd0845005e00b83370012003c0b186ad013a03f4072800100a6449c209801f805a2fbc62f8b7b0182316200bc009001e058c356809d01fa0394070870500be05241df8095009a449a007c37d0079001e3b48019001e005c004803d02c609dc2d786ad0c4a18a407980f901f616942d5800306020004029802319aa01940168037000e00cc0d081a7003e091c4be8f0f030e06ec76e84911d1900de01b8f4a800f072400387e703d500de73f81bb1e9900ce7e18fc703763a5200fc6ad034e1f945bd801f005330043628be4803f0d546534017807a16bc35686250c5216ac0f18016801f00f43b485ab0b5e0064001800f0052007c0b0841b1b2e19ec63a8016803f1da4007803d0b4a007c2d78059007a16bc3564029807a169402981a70342056c00f85ab0b5e002400086ad005203fc06387ef086e01bc32182111fd900a600f803d0b5616bc20d87fb1b2e19ec07e8023007a189c2d280090f1602641c0837f02c60a441964023807a16bc3568016801f1da40018019003e00f42d585af001e008c31386ad01fe106c3fd8d970cf603f40148017807a16ac2d28016805300f42d280090f1602640b182910f8d008e3b480030032003c00f803d0b5e008c35680fe804700f42d285ab0b5e0084004841d08361fec6cb80530cf603f43d0829101321f1c3c28373007244b2007c03d0b5e1694007801f807a03d40d585a50b5616bc03386ad014a489c068815905710066001803d0ed200041578365003e03ec04e8091004616ac2d281a50356019c06980290776006436e86ad008643b4859815921a5008e04880fb01ea03bc01e800100f20d2c011857d134a0f0a011c365055e02cc2dc838b070638940ce8d4e803f1da40018365003e06dc0a4914702be056c01980371176452c4d281270002006c29a869504a2063c0218023120a449a01bc03d09f2484411786ad01cd00ce1b281b702b605244d2812702a2057c004816307aa258c12691c122e60a7200fc76900060d9401e85af0b56169490882af001200f43568163005e006407f86290c4a007c02e83bb2352380c67d81bb1bd1007e004816307aa0abc00091c10106020400f92be80330f543f7901f2481003e0008032801b07140ee85f315b9000e3b48003001a003c00c803d0bfe06bc2d285ab034e16bc010800906d61ab41dd874d00c6031401b90b91fb23b7c0e481cf1eb203cc879403795ba2ab407190b8803300f42d285ab0b5e0084029859b00420eec3a6803d0d5a17fc03181dd15ba2b2c55480e30e8242e2007c7690006003401e85a50b5616bc2bc80210002003c01c801900761b1c01b802108e217d407184fd01e100de3ae8af9006e2e2201dc03900420cd200cc769001a000c0078039004200640ee8ac880331da401e800d0b56000c0078039004225bc0ee8add006e29ba007c1ad035e00f42d285ab034e16bc2bc800f0012077463583b3001231ac2fc80190076301c62085550e36293c445403b801231ac2fc8001007630240a286dd0d5a3f5201dc4fd01c61c6c42840198bf2002400c8c50801f06b40d7803d0b4a16ac0d38579066e008456e800f0042000401d82a915c629dc5458aa7007f1d04028403b8be6006638d8088801f00840048c6b15662a7c1d985f90e821c6c3af85c50eed0036006800f007a13e40048870801f003401e8769007617fc4cf904901f203ec30a8003001200040b1836b0d5a22241fa83bb00c600fc00781850e560bac1748019036646bc49485d90249003e0f687210a0a01d4007808b009642dc3aa90ac8097066c0dd8ed0807f00ec3b4800d007a000c004836b07ea17fc1dd8063209203e407d833700420004427803f0366413c17581850d7e07b437886ad01f60084004806b233a012c03e8e951dbe3af4754830b1235012e01083a50b120f7c42088c509b607442b7403f909e1da41b583f50776018c356815d033e46940f6818505d201ac8ce803f03ba074456e403f8d5a01f4171403b807a003430a80090076002401e80010dba03ec00687690d5a00fc021804b022e07c43c88060807f00fc2e48514807f185442783290ae90036001876900420004034800d01f600fc36e8087106a01cc3568076810f000400686dd01f600843568073009500fe3b4800300d200f400680fb00420024000803f011a021c356808b03ba2b9408f8ad2811b0dac1dd84150145021e00080090ed2000c034800d01f600fc043408ba142432c0ef8ec2810f0024356874d018a003e00790d6807f08bc21881b303da00fc1b5407d83be41648058235166101de76c9101037e434a019d1a7070e02f2006c009004200cc0068077083a04b2034c003007a1da400084f9013a01f4321808700d211f2043c07d0c8600f427c809d000219c4034801a80fb0024010803d09f202740068245084601de01e807900120dac0c89248801b00340058839036626941b540718c8601a68c787f30179019600f843080bb000436e802100e63b9c86e81bb217d012e76c90b303be4402011d1ad0045010e010800100e5008e0118ec51da6066c75f4023804642bc0df90a28047077c0dd90cc80230e0c8b8829c80071da40088003013a03d40778023008606940d586ad0002)))) (q (q (ReplayFast.packedGroup 5 0x2cc2006c00d007a13dc3188079001e004425a812f0cda013a006c03d09ee18c403c800f002200240064011807a13dc1a585fd01ea027404b81f4801f00240c8879080170024005800d82c600f427b866501fa02bc79f85d70baa17f48248021001202fc0728295134a06cc3b783bb2491002e010803d15ba002c05a800f074a17f427b904914f22b940088115001a00843ea883d002a06dc183858907be0d045544015866e0d942c483de802300240b1804701da00f427b8021036606e41838337006a16241ef9249053611ac41f83bb0f520bf438b84dc801f00840048aba8017008401e84f700022b741a585fd209229e400d88bb032646742bf8ae4800f000c0048163000e00f427b834b2492002c007840d0da20b1a005c09d007a17f427b904903063cfc2eb85d50c622604332877f0015003e01e85fd09ee18c4003807906960024924853b02c60274824818301da003c0db81b306d6410c008801b11761e648c7891522cd00468f992a923de459a007c30706d605fc0dc400b85160a544b1839d0fe2043c0d940078d5a00f427b86310012001c07780f5012e02440b1806d0b8606d40828790800f00f42fe84f72092002400d927f045e0e1c0db8163003e0daa001c0210012000401e876900060064003800f002e13e407d80f302c60054029800b0022007493f801e803b039c8eb807680230004107800902c6008401e80390022089c8a587ef01ce107c33d80990a5a01ac190814f0296007481e8b7503f62fa2008c3d5003e039c20f80110145007e37691d9045e459a005c3d50016469c0738217121a01340a48321004e01dc00f8022804f19dc900824e80472dd457981cb2339007e014801f233a07ec80c81bf1d39007e59786c5164900760e5875516ea065c81f401582be06cc00a800b009a039c93f91a51fee1d1c8b3401582be06cc24c83d5003a039c93f8015026e410c15a81cd23490056073927f02be06dc01786150bf61d0c27f84b724fa1d1c18c8791234a1dec00a815508ca01aa00ec15f07aa107c8d686450e864a9c90c927f0f220a741c180a2802f003c01e8001002e03d409780490192007400f815f239e02c200fc0170002003c07a812f00920324055801b24d203b402083d50f3222ec14e40178012058c01e834b0012005c07e85b9013a025c2be805f02a2059200bc00f007a002400080ef01c20394097801b002e0cdc011801f036624348d6842310e201c200fc0010012057c029801e8047039407080ef007a00048e780cd036a20d40188962802f016c0da8148801f003c00b800124d203d40768009007a058c1ea86ad004621c489340238d5a) (ReplayFast.packedGroup 3 0x36402a400d800a0084569803d000e004c2d7800309ee074c1ec400b800a008457880010042001c01e80130b5e00142d58add0012000c3c884f706f600ac2fe90490af229e4356819300164a0403d8024801717cc0058aaf150229c4361871b06b6143a005c1d302fa20ac3618a84800b077401e8013000617f427b90490012317c01e8007002616bc356800b03a6000c2fe84f7209200240be9281070e1fbc9498b3101fa190c43d8004801707740048c4e800b08cc0898004800f004c0018007008200f427b8f3f001a18c403c800f0022002c2fe9049001200049248103030a1ae40ee813b0c0e303c62c8c5f044a)) (q (ReplayFast.packedGroup 2 0x41242bc80210012000455d8ae512662a34022800f062a051c53c8aa90b1200fa007c021007a001c00985ab000a2b742f984fd0b5e047c3078001074a01140e98579000613dc38088bf1186232c8c4887510c613340b58551010a0784243848b091a032c39f873d00fe0ff40eb864101fa0b1c3e480b5240e) (q (ReplayFast.packedGroup 1 0x76c000c013000a000401e80070b560a4c000803d0026000c2fe84f720923342002c057000300140108ad3007a001c009800d0016001400185fd09ee) (ReplayFast.packedGroup 0 0x2079401080091576)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32133 : (runProg 6 (evenMask 217) (s32133,get4 s32133 0) p32133).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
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
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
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
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [54, 58] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h52 h60 h63 h64 h72 h80 h84 h88 h103 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s32133 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3512,Z7520,(R u1 Z3 1)⟩,⟨Z904,(R (R Z4732 u63 63) u127 127),Z904,Z904⟩,⟨Z1726,(R (R (R Z5649 u63 63) u120 120) u127 127),Z1726,Z1726⟩,⟨(R u109 Z2360 109),Z6576,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z155,Z3708,Z7701,Z155⟩,⟨(R Z1170 u24 24),(R Z5214 u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1868,Z5772,Z1868,Z1868⟩,⟨Z2575,Z6748,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z408 1),Z4094,(R Z7818 u52 52),(R u1 Z408 1)⟩,⟨Z1360,(R (R (R Z5326 u63 63) u84 84) u127 127),Z1360,Z1360⟩,⟨(R u109 Z2115 109),Z6012,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R (R Z2865 u24 24) u52 52) u64 64),Z6951,(R (R (R Z2865 u24 24) u52 52) u64 64),(R (R (R Z2865 u24 24) u52 52) u64 64)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4510 u63 63) u127 127),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1485 93),Z5476,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2246,Z6350,Z2246,Z2246⟩,⟨Z3202,Z7246,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3574,Z7537,(R u65 Z30 65)⟩,⟨Z959,(R (R Z4948 u84 84) u120 120),Z959,Z959⟩,⟨Z1762,Z5687,Z1762,Z1762⟩,⟨Z2466,(R Z6606 u52 52),Z2466,Z2466⟩⟩,⟨⟨Z194,Z3758,(R Z7735 u52 52),Z194⟩,⟨(R u88 (R u72 Z1235 72) 88),Z5249,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z1939,(R (R Z5801 u63 63) u127 127),Z1939,Z1939⟩,⟨(R u113 Z2617 113),(R Z6805 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z488,Z4218,(R Z7840 u52 52),Z488⟩,⟨Z1394,(R (R (R Z5362 u63 63) u84 84) u127 127),Z1394,Z1394⟩,⟨Z2162,Z6072,Z2162,Z2162⟩,⟨Z2965,(R Z7023 u52 52),Z2965,Z2965⟩⟩,⟨⟨Z595,(R Z4560 u103 103),Z595,Z595⟩,⟨(R u29 Z1501 29),Z5516,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2272,Z6406,Z2272,Z2272⟩,⟨Z3323,(R Z7277 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3617,(R (R Z7556 u52 52) u64 64),(R u65 Z64 65)⟩,⟨(R u29 Z1044 29),Z4991,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1822,Z5718,Z1822,Z1822⟩,⟨(R u49 Z2505 49),(R Z6650 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z283,Z3827,(R Z7765 u64 64),Z283⟩,⟨Z1318,(R Z5273 u120 120),Z1318,Z1318⟩,⟨Z1976,(R (R Z5842 u63 63) u127 127),Z1976,Z1976⟩,⟨Z2748,Z6844,Z2748,Z2748⟩⟩,⟨⟨Z525,(R Z4280 u84 84),Z525,Z525⟩,⟨Z1418,(R Z5383 u84 84),Z1418,Z1418⟩,⟨Z2186,(R Z6148 u52 52),Z2186,Z2186⟩,⟨(R u60 Z3009 60),Z7093,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R (R Z4619 u63 63) u127 127),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1553,Z5557,Z1553,Z1553⟩,⟨(R u45 Z2306 45),(R Z6446 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3382,Z7349,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3653,(R Z7606 u52 52),(R u1 Z101 1)⟩,⟨(R u88 Z1124 88),(R (R Z5046 u63 63) u127 127),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1852,(R Z5743 u120 120),Z1852,Z1852⟩,⟨Z2522,Z6682,Z2522,Z2522⟩⟩,⟨⟨(R u72 Z329 72),Z3874,(R Z7793 u64 64),(R u72 Z329 72)⟩,⟨Z1344,(R Z5299 u120 120),Z1344,Z1344⟩,⟨Z2035,Z5962,Z2035,Z2035⟩,⟨(R Z2786 u120 120),(R (R Z6873 u52 52) u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z550,(R (R Z4366 u63 63) u127 127),Z550,Z550⟩,⟨Z1434,Z5422,Z1434,Z1434⟩,⟨Z2223,Z6220,Z2223,Z2223⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),(R Z7172 u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4671 u63 63) u127 127),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u88 Z1637 88),Z5593,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u109 Z2326 109),(R Z6532 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3464,(R Z7394 u64 64),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3534,Z7524,(R u1 Z18 1)⟩,⟨Z926,Z4926,Z926,Z926⟩,⟨Z1736,Z5656,Z1736,Z1736⟩,⟨(R u45 Z2383 45),Z6584,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z164 u8 8),Z3716,(R Z7712 u52 52),(R Z164 u8 8)⟩,⟨(R u88 Z1175 88),(R Z5218 u120 120),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u45 Z1873 45),(R (R Z5778 u63 63) u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2589 49),Z6756,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z429 u13 13),Z4114,(R (R Z7822 u52 52) u64 64),(R Z429 u13 13)⟩,⟨Z1370,(R Z5335 u84 84),Z1370,Z1370⟩,⟨(R u109 Z2128 109),Z6020,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u49 Z2901 49),Z6955,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z574,Z4518,Z574,Z574⟩,⟨(R u93 Z1489 93),Z5488,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2251,Z6372,Z2251,Z2251⟩,⟨Z3208,(R Z7251 u52 52),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z35,Z3579,Z7542,Z35⟩,⟨(R Z983 u84 84),Z4969,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1787,(R (R Z5697 u63 63) u127 127),Z1787,Z1787⟩,⟨Z2478,Z6616,Z2478,Z2478⟩⟩,⟨⟨(R u65 Z221 65),Z3762,(R Z7742 u52 52),(R u65 Z221 65)⟩,⟨(R u29 Z1255 29),(R (R Z5257 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1946,(R (R Z5810 u63 63) u127 127),Z1946,Z1946⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6812 u52 52),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z500,Z4228,(R Z7845 u64 64),Z500⟩,⟨Z1406,(R Z5366 u84 84),Z1406,Z1406⟩,⟨Z2170,Z6084,Z2170,Z2170⟩,⟨Z2989,(R Z7033 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z605,(R (R Z4587 u63 63) u127 127),Z605,Z605⟩,⟨(R u29 Z1505 29),Z5526,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2279,Z6420,Z2279,Z2279⟩,⟨Z3333,(R Z7286 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,Z7564,(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),(R (R Z5011 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1829,(R (R Z5724 u63 63) u127 127),Z1829,Z1829⟩,⟨(R u113 Z2509 113),(R Z6658 u52 52),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3831,(R Z7775 u64 64),(R Z298 u78 78)⟩,⟨Z1327,Z5283,Z1327,Z1327⟩,⟨Z1987,(R (R Z5852 u63 63) u127 127),Z1987,Z1987⟩,⟨Z2757,(R Z6855 u64 64),Z2757,Z2757⟩⟩,⟨⟨Z534,(R (R (R Z4310 u63 63) u84 84) u127 127),Z534,Z534⟩,⟨(R u60 Z1422 60),(R (R Z5395 u84 84) u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2197,(R Z6168 u64 64),Z2197,Z2197⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7122 u52 52),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4632 u103 103),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1564 29),Z5566,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2314 109),Z6502,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3390,Z7366,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3674,(R Z7618 u52 52),(R u65 Z115 65)⟩,⟨(R u88 Z1133 88),(R Z5196 u84 84),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1856,(R (R (R Z5749 u63 63) u120 120) u127 127),Z1856,Z1856⟩,⟨(R u49 Z2531 49),(R Z6688 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3878,Z7799,(R Z352 u103 103)⟩,⟨Z1348,Z5305,Z1348,Z1348⟩,⟨Z2042,Z5980,Z2042,Z2042⟩,⟨Z2797,Z6879,Z2797,Z2797⟩⟩,⟨⟨Z557,(R Z4390 u103 103),Z557,Z557⟩,⟨Z1451,Z5429,Z1451,Z1451⟩,⟨Z2233,(R Z6232 u64 64),Z2233,Z2233⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7202,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R (R Z4692 u63 63) u127 127),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u88 Z1650 88),Z5602,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u45 Z2331 45),(R Z6546 u52 52),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3471,Z7493,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3542,Z7528,(R u65 Z22 65)⟩,⟨(R Z931 u84 84),(R Z4933 u120 120),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1752,(R Z5664 u103 103),Z1752,Z1752⟩,⟨(R u45 Z2395 45),Z6592,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u72 Z172 72),Z3722,(R Z7719 u52 52),(R u72 Z172 72)⟩,⟨(R u88 Z1180 88),Z5230,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u109 Z1906 109),(R (R (R Z5785 u63 63) u120 120) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2603 113),Z6768,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4119 u63 63) u127 127),(R Z7829 u64 64),(R u65 Z447 65)⟩,⟨Z1384,(R Z5341 u84 84),Z1384,Z1384⟩,⟨Z2145,(R Z6028 u64 64),Z2145,Z2145⟩,⟨(R u113 Z2933 113),Z6988,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z579,Z4534,Z579,Z579⟩,⟨(R u93 Z1493 93),(R (R Z5498 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2256 60),Z6382,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z7259 u52 52),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3593,(R Z7546 u52 52),(R u1 Z39 1)⟩,⟨Z988,(R Z4975 u120 120),Z988,Z988⟩,⟨(R Z1812 u103 103),(R (R Z5707 u63 63) u127 127),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2486 u80 80),(R Z6630 u52 52),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u65 Z233 65),Z3767,Z7750,(R u65 Z233 65)⟩,⟨(R u93 Z1286 93),Z5261,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1963,(R (R (R Z5822 u63 63) u103 103) u127 127),Z1963,Z1963⟩,⟨(R u49 Z2682 49),Z6831,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z507 u78 78),Z4246,(R Z7850 u64 64),(R Z507 u78 78)⟩,⟨Z1410,(R (R (R Z5372 u63 63) u84 84) u127 127),Z1410,Z1410⟩,⟨Z2177,Z6102,Z2177,Z2177⟩,⟨(R Z2993 u124 124),Z7084,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4592 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1509 29),Z5536,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2289 u124 124),(R Z6428 u52 52),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3351,Z7310,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z87,Z3641,Z7583,Z87⟩,⟨(R u93 Z1088 93),(R (R Z5028 u63 63) u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1839 u52 52),Z5732,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u113 Z2513 113),(R Z6668 u52 52),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z316,Z3859,(R Z7781 u64 64),Z316⟩,⟨Z1331,(R (R Z5288 u103 103) u120 120),Z1331,Z1331⟩,⟨Z2000,(R (R (R Z5859 u63 63) u120 120) u127 127),Z2000,Z2000⟩,⟨Z2777,(R Z6863 u52 52),Z2777,Z2777⟩⟩,⟨⟨Z541,Z4336,Z541,Z541⟩,⟨(R u60 Z1426 60),(R (R (R Z5402 u63 63) u84 84) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2210,Z6200,Z2210,Z2210⟩,⟨(R (R Z3050 u124 124) u127 127),Z7148,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z771 u80 80),(R (R (R Z4646 u63 63) u103 103) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1581 93),Z5575,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2318 109),(R Z6510 u52 52),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3422,Z7379,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3680,Z7625,(R u65 Z125 65)⟩,⟨(R u88 Z1137 88),(R (R Z5200 u84 84) u103 103),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1860,(R Z5757 u120 120),Z1860,Z1860⟩,⟨(R u113 Z2551 113),(R Z6700 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z386 72),Z4056,(R Z7805 u52 52),(R u72 Z386 72)⟩,⟨Z1352,(R (R Z5312 u63 63) u127 127),Z1352,Z1352⟩,⟨(R Z2055 u8 8),Z5996,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R (R Z2835 u120 120) u127 127),Z6896,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z562,(R (R Z4419 u63 63) u127 127),Z562,Z562⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5453 u63 63) u127 127),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2238,Z6258,Z2238,Z2238⟩,⟨(R Z3180 u64 64),Z7208,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4706 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5609 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2335 45),Z6556,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3496,(R Z7500 u64 64),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3568,(R Z7533 u52 52),(R u65 Z26 65)⟩,⟨Z941,(R Z4940 u84 84),Z941,Z941⟩,⟨Z1758,(R (R Z5679 u63 63) u127 127),Z1758,Z1758⟩,⟨(R u109 Z2421 109),(R Z6598 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u72 Z180 72),Z3737,Z7725,(R u72 Z180 72)⟩,⟨(R u88 Z1184 88),(R Z5239 u103 103),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1928,(R Z5794 u103 103),Z1928,Z1928⟩,⟨(R u113 Z2613 113),Z6798,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u14 Z471 14),Z4198,(R (R Z7836 u52 52) u64 64),(R u14 Z471 14)⟩,⟨Z1390,(R (R (R Z5351 u63 63) u84 84) u127 127),Z1390,Z1390⟩,⟨Z2157,Z6062,Z2157,Z2157⟩,⟨(R u60 Z2947 60),(R Z7010 u52 52),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4551 u63 63) u127 127),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1497 93),(R Z5504 u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u60 Z2262 60),Z6394,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3317,Z7268,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R Z7552 u52 52),(R u1 Z44 1)⟩,⟨Z1003,Z4981,Z1003,Z1003⟩,⟨(R Z1817 u103 103),Z5712,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2493 49),Z6640,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u14 Z267 14),Z3816,(R Z7757 u52 52),(R u14 Z267 14)⟩,⟨(R u93 Z1299 93),Z5266,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1972,(R (R (R Z5831 u63 63) u103 103) u127 127),Z1972,Z1972⟩,⟨(R u113 Z2720 113),Z6837,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4252 u63 63) u127 127),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1414,(R (R Z5378 u84 84) u120 120),Z1414,Z1414⟩,⟨Z2182,Z6134,Z2182,Z2182⟩,⟨(R Z2998 u124 124),Z7088,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4606 u120 120),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1531 93),(R Z5543 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2294 u124 124),Z6438,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3357,(R Z7314 u52 52),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3647,(R Z7591 u52 52),(R u1 Z91 1)⟩,⟨(R Z1116 u24 24),(R (R Z5032 u103 103) u120 120),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1848,(R (R Z5737 u63 63) u127 127),Z1848,Z1848⟩,⟨(R u113 Z2517 113),Z6674,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z322 u8 8),Z3864,(R (R Z7786 u52 52) u64 64),(R Z322 u8 8)⟩,⟨Z1337,(R Z5294 u120 120),Z1337,Z1337⟩,⟨Z2030,(R (R Z5868 u63 63) u127 127),Z2030,Z2030⟩,⟨(R Z2782 u120 120),(R Z6869 u52 52),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z545,Z4352,Z545,Z545⟩,⟨Z1430,(R (R (R Z5411 u63 63) u84 84) u127 127),Z1430,Z1430⟩,⟨Z2217,(R Z6212 u52 52),Z2217,Z2217⟩,⟨(R u60 Z3062 60),(R Z7161 u52 52),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z776,Z4656,Z776,Z776⟩,⟨(R u93 Z1593 93),(R Z5582 u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2322 109),Z6518,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3458,(R Z7386 u52 52),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3688,(R Z7632 u64 64),(R u65 Z129 65)⟩,⟨Z1160,(R (R (R Z5207 u63 63) u84 84) u127 127),Z1160,Z1160⟩,⟨Z1864,(R (R Z5764 u103 103) u120 120),Z1864,Z1864⟩,⟨(R u113 Z2555 113),(R Z6712 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4078,Z7810,(R u88 (R u72 Z395 72) 88)⟩,⟨Z1356,(R Z5321 u84 84),Z1356,Z1356⟩,⟨(R u72 Z2074 72),Z6004,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6946,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u16 Z566 16),Z4444,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1474 29),(R Z5460 u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2242,Z6274,Z2242,Z2242⟩,⟨Z3195,Z7241,Z3195,Z3195⟩⟩,⟨⟨Z883,(R (R (R Z4718 u63 63) u120 120) u127 127),Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5637 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6566 u64 64),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3503,Z7515,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3528,(R Z7521 u64 64),(R u1 Z4 1)⟩,⟨Z906,(R Z4921 u84 84),Z906,Z906⟩,⟨Z1733,(R (R Z5652 u63 63) u127 127),Z1733,Z1733⟩,⟨(R u109 Z2361 109),(R Z6578 u52 52),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z161,Z3710,(R Z7706 u52 52),Z161⟩,⟨(R Z1171 u24 24),Z5215,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1869,(R (R Z5773 u63 63) u127 127),Z1869,Z1869⟩,⟨(R u49 Z2586 49),Z6753,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4096,(R Z7819 u52 52),(R u1 Z415 1)⟩,⟨Z1362,(R Z5330 u84 84),Z1362,Z1362⟩,⟨(R u109 Z2116 109),Z6014,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R (R Z2866 u24 24) u52 52) u64 64),Z6952,(R (R (R Z2866 u24 24) u52 52) u64 64),(R (R (R Z2866 u24 24) u52 52) u64 64)⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4511 u63 63) u127 127),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1486 93),(R (R Z5480 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2247,Z6358,Z2247,Z2247⟩,⟨Z3205,(R Z7247 u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,Z7539,(R u65 Z31 65)⟩,⟨Z960,(R (R (R Z4951 u63 63) u84 84) u127 127),Z960,Z960⟩,⟨Z1763,(R (R Z5692 u63 63) u127 127),Z1763,Z1763⟩,⟨Z2467,(R Z6608 u52 52),Z2467,Z2467⟩⟩,⟨⟨(R u1 Z195 1),Z3759,Z7736,(R u1 Z195 1)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z5252,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z1940,(R (R Z5806 u63 63) u127 127),Z1940,Z1940⟩,⟨Z2626,Z6807,Z2626,Z2626⟩⟩,⟨⟨Z489,(R Z4222 u103 103),(R (R Z7841 u52 52) u64 64),Z489⟩,⟨Z1395,(R Z5363 u84 84),Z1395,Z1395⟩,⟨Z2164,(R Z6078 u52 52),Z2164,Z2164⟩,⟨Z2978,(R (R Z7026 u52 52) u64 64),Z2978,Z2978⟩⟩,⟨⟨Z599,(R Z4576 u120 120),Z599,Z599⟩,⟨(R u29 Z1502 29),(R (R Z5520 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2273,Z6408,Z2273,Z2273⟩,⟨Z3325,(R Z7279 u52 52),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3618,Z7559,(R u65 Z65 65)⟩,⟨(R u29 Z1056 29),(R (R Z5001 u63 63) u127 127),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1823,Z5719,Z1823,Z1823⟩,⟨(R u113 Z2506 113),(R Z6652 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3828,(R Z7770 u52 52),(R u72 Z285 72)⟩,⟨Z1321,(R (R Z5276 u63 63) u127 127),Z1321,Z1321⟩,⟨Z1983,(R (R Z5846 u63 63) u127 127),Z1983,Z1983⟩,⟨Z2749,(R Z6850 u52 52),Z2749,Z2749⟩⟩,⟨⟨Z528,(R (R Z4282 u84 84) u103 103),Z528,Z528⟩,⟨Z1419,(R Z5388 u84 84),Z1419,Z1419⟩,⟨Z2187,Z6150,Z2187,Z2187⟩,⟨(R Z3025 u63 63),Z7099,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R u14 Z688 14),(R (R Z4620 u63 63) u127 127),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u29 Z1554 29),(R (R Z5558 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2309 45),(R Z6448 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3384,(R Z7356 u52 52),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3654,Z7608,(R u1 Z102 1)⟩,⟨(R u88 Z1125 88),(R (R Z5050 u63 63) u127 127),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1853,Z5745,Z1853,Z1853⟩,⟨(R u49 Z2527 49),Z6683,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z331 72),Z3875,(R Z7795 u64 64),(R u72 Z331 72)⟩,⟨Z1345,Z5301,Z1345,Z1345⟩,⟨Z2036,Z5966,Z2036,Z2036⟩,⟨Z2787,Z6874,Z2787,Z2787⟩⟩,⟨⟨Z551,(R (R Z4367 u63 63) u127 127),Z551,Z551⟩,⟨Z1440,(R Z5423 u103 103),Z1440,Z1440⟩,⟨Z2224,Z6222,Z2224,Z2224⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),Z7174,(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4672 u63 63) u127 127),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u88 Z1641 88),(R (R Z5597 u63 63) u127 127),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u109 Z2328 109),Z6536,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3465,(R Z7397 u64 64),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3536,(R Z7525 u52 52),(R u65 Z19 65)⟩,⟨Z927,Z4928,Z927,Z927⟩,⟨Z1749,Z5658,Z1749,Z1749⟩,⟨(R u45 Z2384 45),Z6586,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z165,Z3718,Z7714,Z165⟩,⟨(R u88 Z1177 88),Z5220,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u45 Z1885 45),Z5781,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2590 49),Z6757,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4115,Z7823,(R u65 Z434 65)⟩,⟨Z1380,(R Z5338 u84 84),Z1380,Z1380⟩,⟨Z2133,Z6022,Z2133,Z2133⟩,⟨(R u113 Z2921 113),Z6957,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4522 u103 103),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1490 93),(R Z5490 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2252 60),Z6374,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3209,Z7253,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3585,Z7543,(R u1 Z36 1)⟩,⟨(R Z984 u84 84),(R Z4971 u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1788,(R (R Z5701 u63 63) u127 127),Z1788,Z1788⟩,⟨(R Z2483 u80 80),Z6620,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z226 65),Z3763,Z7744,(R u65 Z226 65)⟩,⟨(R u29 Z1266 29),Z5258,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1948,(R (R (R Z5813 u63 63) u120 120) u127 127),Z1948,Z1948⟩,⟨(R (R Z2678 u84 84) u124 124),Z6814,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z501,Z4234,Z7846,Z501⟩,⟨Z1407,(R Z5367 u84 84),Z1407,Z1407⟩,⟨Z2174,Z6088,Z2174,Z2174⟩,⟨Z2990,Z7039,Z2990,Z2990⟩⟩,⟨⟨Z606,(R (R Z4588 u63 63) u127 127),Z606,Z606⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5531 u63 63) u127 127),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2281,Z6422,Z2281,Z2281⟩,⟨Z3335,(R Z7289 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,Z7580,(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),(R Z5013 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1831,(R Z5727 u103 103),Z1831,Z1831⟩,⟨(R u113 Z2510 113),(R Z6660 u52 52),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z300,Z3832,(R Z7776 u52 52),Z300⟩,⟨Z1328,(R (R Z5284 u63 63) u127 127),Z1328,Z1328⟩,⟨Z1996,Z5855,Z1996,Z1996⟩,⟨Z2768,(R Z6857 u52 52),Z2768,Z2768⟩⟩,⟨⟨Z536,(R (R (R Z4312 u63 63) u84 84) u127 127),Z536,Z536⟩,⟨(R u60 Z1423 60),(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2198,Z6170,Z2198,Z2198⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7131 u52 52),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z741,(R (R Z4636 u103 103) u120 120),Z741,Z741⟩,⟨(R u29 Z1565 29),Z5567,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2315 109),Z6504,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3405,(R Z7371 u52 52),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3675,(R Z7619 u52 52),(R u65 Z116 65)⟩,⟨(R u88 Z1134 88),(R Z5197 u84 84),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1857,(R (R Z5752 u63 63) u127 127),Z1857,Z1857⟩,⟨(R u49 Z2532 49),Z6692,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 Z380 72),Z3879,(R Z7802 u64 64),(R u72 Z380 72)⟩,⟨Z1349,(R (R Z5306 u63 63) u127 127),Z1349,Z1349⟩,⟨Z2044,Z5986,Z2044,Z2044⟩,⟨Z2803,(R Z6880 u64 64),Z2803,Z2803⟩⟩,⟨⟨Z559,(R Z4392 u103 103),Z559,Z559⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5430 u63 63) u127 127),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2235,Z6242,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7205,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z4694 u120 120),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R Z1655 u80 80),Z5603,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 Z2332 45),(R Z6548 u52 52),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3488,Z7494,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3543,Z7529,(R u65 Z23 65)⟩,⟨(R Z932 u84 84),(R (R Z4936 u63 63) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1753,Z5666,Z1753,Z1753⟩,⟨(R u45 Z2397 45),Z6594,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u72 Z174 72),Z3729,(R Z7720 u52 52),(R u72 Z174 72)⟩,⟨(R u88 Z1181 88),(R Z5231 u120 120),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u109 Z1917 109),(R (R Z5788 u63 63) u127 127),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2604 113),Z6772,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z455,(R (R Z4120 u63 63) u127 127),(R Z7833 u52 52),Z455⟩,⟨Z1385,(R Z5345 u84 84),Z1385,Z1385⟩,⟨Z2150,Z6036,Z2150,Z2150⟩,⟨(R u113 Z2939 113),(R Z6995 u52 52),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z580,Z4536,Z580,Z580⟩,⟨(R u93 Z1494 93),(R Z5499 u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u60 Z2258 60),Z6384,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R Z3314 u120 120) u127 127),Z7261,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3594,Z7548,(R u1 Z40 1)⟩,⟨Z991,(R (R Z4978 u63 63) u127 127),Z991,Z991⟩,⟨(R Z1813 u103 103),Z5708,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2487 u80 80),(R Z6632 u52 52),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z244,Z3773,(R Z7754 u52 52),Z244⟩,⟨(R u93 Z1287 93),Z5262,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1967,(R (R Z5824 u103 103) u120 120),Z1967,Z1967⟩,⟨(R u113 Z2708 113),Z6832,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4249 u63 63) u127 127),(R Z7851 u64 64),(R Z508 u78 78)⟩,⟨Z1411,(R Z5373 u84 84),Z1411,Z1411⟩,⟨Z2178,Z6106,Z2178,Z2178⟩,⟨(R Z2994 u124 124),Z7085,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z613 u80 80),Z4593,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5537,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R Z2291 u124 124),Z6430,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3352,Z7311,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3642,Z7584,Z88⟩,⟨Z1091,(R Z5029 u103 103),Z1091,Z1091⟩,⟨(R Z1843 u52 52),Z5733,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2514 113),(R (R Z6670 u52 52) u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z317,Z3860,(R Z7782 u52 52),Z317⟩,⟨Z1333,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1333,Z1333⟩,⟨Z2001,(R (R Z5862 u63 63) u127 127),Z2001,Z2001⟩,⟨Z2778,Z6864,Z2778,Z2778⟩⟩,⟨⟨Z542,(R Z4338 u103 103),Z542,Z542⟩,⟨Z1427,(R (R (R Z5407 u63 63) u84 84) u127 127),Z1427,Z1427⟩,⟨Z2211,Z6202,Z2211,Z2211⟩,⟨(R Z3051 u127 127),(R Z7152 u52 52),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4647 u63 63) u103 103) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z5576 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2319 109),(R Z6512 u52 52),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3427,Z7381,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3682,(R Z7626 u64 64),(R u65 Z126 65)⟩,⟨Z1140,(R Z5203 u84 84),Z1140,Z1140⟩,⟨Z1861,(R (R Z5760 u63 63) u127 127),Z1861,Z1861⟩,⟨(R u113 Z2552 113),Z6704,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4064,(R Z7806 u52 52),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1353,(R Z5316 u84 84),Z1353,Z1353⟩,⟨Z2067,Z5998,Z2067,Z2067⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6911 u52 52),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z563,Z4422,Z563,Z563⟩,⟨(R u29 Z1469 29),Z5455,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2239,Z6264,Z2239,Z2239⟩,⟨(R Z3181 u64 64),(R Z7209 u52 52),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4707 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5610,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6560,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3498,Z7512,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3569,Z7534,(R u65 Z27 65)⟩,⟨Z942,(R Z4941 u84 84),Z942,Z942⟩,⟨Z1759,(R Z5681 u103 103),Z1759,Z1759⟩,⟨Z2435,(R Z6599 u64 64),Z2435,Z2435⟩⟩,⟨⟨Z182,Z3739,(R Z7726 u64 64),Z182⟩,⟨Z1187,Z5242,Z1187,Z1187⟩,⟨Z1935,(R (R (R Z5795 u63 63) u103 103) u127 127),Z1935,Z1935⟩,⟨(R u113 Z2614 113),Z6799,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u14 Z472 14),Z4210,(R Z7837 u52 52),(R u14 Z472 14)⟩,⟨Z1391,(R (R Z5355 u84 84) u103 103),Z1391,Z1391⟩,⟨Z2158,Z6064,Z2158,Z2158⟩,⟨(R u60 Z2958 60),(R Z7016 u52 52),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z585,(R (R Z4552 u63 63) u127 127),Z585,Z585⟩,⟨(R u93 Z1498 93),(R (R (R Z5505 u63 63) u120 120) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2264,Z6395,Z2264,Z2264⟩,⟨Z3318,(R Z7271 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,(R Z7553 u52 52),(R u1 Z45 1)⟩,⟨(R (R Z1011 u24 24) u52 52),Z4985,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨Z1818,(R Z5713 u120 120),Z1818,Z1818⟩,⟨(R u49 Z2494 49),Z6644,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3823,(R (R Z7758 u52 52) u64 64),(R Z270 u8 8)⟩,⟨Z1304,(R (R Z5267 u63 63) u127 127),Z1304,Z1304⟩,⟨Z1973,(R (R Z5833 u103 103) u120 120),Z1973,Z1973⟩,⟨(R u113 Z2726 113),(R Z6838 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z512,(R Z4254 u84 84),Z512,Z512⟩,⟨Z1415,(R Z5380 u84 84),Z1415,Z1415⟩,⟨Z2183,Z6138,Z2183,Z2183⟩,⟨Z2999,(R Z7089 u52 52),Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4608 u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1533 93),(R (R Z5550 u63 63) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2299 45),Z6440,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3359,Z7315,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,Z7593,(R u1 Z92 1)⟩,⟨(R Z1117 u24 24),(R (R (R Z5035 u63 63) u103 103) u127 127),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1849,Z5738,Z1849,Z1849⟩,⟨(R u113 Z2518 113),Z6676,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3866,Z7789,(R Z323 u8 8)⟩,⟨Z1341,Z5296,Z1341,Z1341⟩,⟨Z2031,(R (R (R Z5871 u63 63) u120 120) u127 127),Z2031,Z2031⟩,⟨(R Z2783 u120 120),(R Z6870 u52 52),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z546,(R Z4354 u120 120),Z546,Z546⟩,⟨(R u60 Z1431 60),(R (R Z5413 u84 84) u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2219,Z6214,Z2219,Z2219⟩,⟨(R u60 Z3068 60),(R (R Z7162 u52 52) u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z4666,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R Z1604 u127 127),(R (R (R Z5583 u63 63) u120 120) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2323 109),Z6520,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3460,(R (R Z7387 u52 52) u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3689,(R Z7691 u52 52),(R u65 Z130 65)⟩,⟨Z1165,Z5209,Z1165,Z1165⟩,⟨Z1865,(R (R (R Z5767 u63 63) u103 103) u127 127),Z1865,Z1865⟩,⟨(R u113 Z2556 113),(R Z6725 u52 52),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4080,(R Z7811 u64 64),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1357,(R Z5322 u84 84),Z1357,Z1357⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6006 u52 52),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2843,Z6948,Z2843,Z2843⟩⟩,⟨⟨Z567,Z4462,Z567,Z567⟩,⟨(R u29 Z1477 29),(R (R Z5463 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2243,Z6278,Z2243,Z2243⟩,⟨Z3197,(R Z7242 u52 52),Z3197,Z3197⟩⟩,⟨⟨Z894,(R (R (R Z4719 u63 63) u120 120) u127 127),Z894,Z894⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5638,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2356 109),(R Z6567 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3505,(R Z7516 u52 52),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3531,Z7522,(R u1 Z5 1)⟩,⟨Z907,Z4924,Z907,Z907⟩,⟨Z1734,Z5653,Z1734,Z1734⟩,⟨(R u109 Z2363 109),(R Z6580 u52 52),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z162 u8 8),Z3713,Z7708,(R Z162 u8 8)⟩,⟨(R Z1172 u24 24),Z5216,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1870,Z5774,Z1870,Z1870⟩,⟨(R u49 Z2587 49),Z6754,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z420 1),Z4102,(R Z7820 u52 52),(R u1 Z420 1)⟩,⟨Z1368,(R (R Z5332 u84 84) u103 103),Z1368,Z1368⟩,⟨(R u109 Z2121 109),Z6016,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2893,(R Z6953 u52 52),Z2893,Z2893⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4512 u63 63) u127 127),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1487 93),(R (R Z5484 u103 103) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 Z2248 60),Z6359,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3206,Z7248,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3577,(R Z7540 u52 52),(R u65 Z32 65)⟩,⟨Z962,Z4961,Z962,Z962⟩,⟨Z1765,Z5693,Z1765,Z1765⟩,⟨Z2472,Z6610,Z2472,Z2472⟩⟩,⟨⟨(R u1 Z206 1),Z3760,Z7737,(R u1 Z206 1)⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),Z5253,(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨Z1943,(R Z5807 u120 120),Z1943,Z1943⟩,⟨(R (R Z2675 u120 120) u124 124),Z6810,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z495,(R Z4224 u103 103),(R (R Z7842 u52 52) u64 64),Z495⟩,⟨Z1396,(R Z5364 u84 84),Z1396,Z1396⟩,⟨Z2165,(R Z6080 u52 52),Z2165,Z2165⟩,⟨Z2979,Z7029,Z2979,Z2979⟩⟩,⟨⟨Z600,Z4584,Z600,Z600⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5522,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2275,Z6412,Z2275,Z2275⟩,⟨Z3327,(R (R Z7282 u52 52) u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,(R Z7560 u64 64),(R u65 Z66 65)⟩,⟨(R u29 Z1057 29),(R Z5004 u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1825,Z5720,Z1825,Z1825⟩,⟨(R u113 Z2507 113),(R Z6654 u52 52),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3829,Z7772,(R u72 Z286 72)⟩,⟨Z1322,Z5280,Z1322,Z1322⟩,⟨Z1984,(R Z5848 u120 120),Z1984,Z1984⟩,⟨Z2750,Z6851,Z2750,Z2750⟩⟩,⟨⟨Z531,(R Z4294 u84 84),Z531,Z531⟩,⟨(R u60 Z1420 60),(R (R (R Z5389 u63 63) u84 84) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2188,Z6154,Z2188,Z2188⟩,⟨Z3041,(R Z7101 u52 52),Z3041,Z3041⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4625 u103 103),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1555 29),(R Z5560 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6498,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3385,Z7358,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3656,(R Z7611 u64 64),(R u1 Z103 1)⟩,⟨Z1131,(R (R (R Z5053 u63 63) u120 120) u127 127),Z1131,Z1131⟩,⟨Z1854,(R (R Z5746 u63 63) u127 127),Z1854,Z1854⟩,⟨(R u49 Z2528 49),Z6684,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z332 72),Z3876,(R Z7796 u64 64),(R u72 Z332 72)⟩,⟨Z1346,(R (R Z5302 u63 63) u127 127),Z1346,Z1346⟩,⟨Z2038,Z5974,Z2038,Z2038⟩,⟨Z2791,Z6876,Z2791,Z2791⟩⟩,⟨⟨Z555,(R (R Z4368 u63 63) u127 127),Z555,Z555⟩,⟨Z1442,Z5426,Z1442,Z1442⟩,⟨Z2225,Z6224,Z2225,Z2225⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7177,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R (R Z4690 u63 63) u127 127),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u88 Z1643 88),Z5599,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2329,Z6540,Z2329,Z2329⟩,⟨Z3467,Z7491,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3538,Z7526,(R u65 Z20 65)⟩,⟨Z929,(R Z4929 u103 103),Z929,Z929⟩,⟨Z1750,(R Z5659 u120 120),Z1750,Z1750⟩,⟨(R u45 Z2386 45),Z6587,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z166 u8 8),Z3719,Z7716,(R Z166 u8 8)⟩,⟨(R u88 Z1178 88),(R (R Z5221 u63 63) u127 127),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u45 Z1886 45),(R (R Z5782 u63 63) u127 127),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2591 49),(R Z6758 u52 52),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4116,Z7825,(R u65 Z440 65)⟩,⟨Z1382,(R (R (R Z5339 u63 63) u84 84) u127 127),Z1382,Z1382⟩,⟨Z2136,Z6024,Z2136,Z2136⟩,⟨(R u113 Z2927 113),(R Z6965 u52 52),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4524 u103 103),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1491 93),(R (R Z5493 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2253,(R Z6378 u52 52),Z2253,Z2253⟩,⟨Z3306,(R Z7256 u64 64),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,Z7544,(R u1 Z37 1)⟩,⟨(R Z985 u84 84),Z4973,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1789,(R Z5703 u120 120),Z1789,Z1789⟩,⟨(R Z2484 u80 80),Z6624,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u65 Z227 65),Z3764,(R Z7748 u52 52),(R u65 Z227 65)⟩,⟨(R u29 Z1267 29),Z5259,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1957,(R (R Z5816 u63 63) u127 127),Z1957,Z1957⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z6817 u64 64),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z505,Z4236,(R Z7847 u64 64),Z505⟩,⟨Z1408,(R Z5368 u84 84),Z1408,Z1408⟩,⟨Z2175,Z6092,Z2175,Z2175⟩,⟨Z2991,Z7054,Z2991,Z2991⟩⟩,⟨⟨Z607,(R Z4589 u103 103),Z607,Z607⟩,⟨(R u29 Z1507 29),Z5532,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2283,Z6424,Z2283,Z2283⟩,⟨Z3337,Z7307,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,Z7581,(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),(R (R Z5020 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1833,(R (R Z5728 u103 103) u120 120),Z1833,Z1833⟩,⟨(R u113 Z2511 113),(R Z6664 u52 52),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z314,Z3854,Z7777,Z314⟩,⟨Z1329,(R Z5286 u103 103),Z1329,Z1329⟩,⟨Z1998,(R (R Z5856 u63 63) u127 127),Z1998,Z1998⟩,⟨Z2769,Z6859,Z2769,Z2769⟩⟩,⟨⟨Z537,Z4332,Z537,Z537⟩,⟨Z1424,(R (R Z5399 u84 84) u120 120),Z1424,Z1424⟩,⟨Z2199,Z6194,Z2199,Z2199⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7139 u52 52),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z750 u13 13),(R Z4644 u103 103),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1567 29),(R (R Z5571 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2316 109),Z6506,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3413,Z7373,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3677,(R Z7621 u52 52),(R u65 Z117 65)⟩,⟨(R u88 Z1135 88),(R Z5198 u84 84),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1858,(R Z5753 u103 103),Z1858,Z1858⟩,⟨(R u113 Z2549 113),Z6695,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3881,(R Z7803 u52 52),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1350,(R Z5308 u120 120),Z1350,Z1350⟩,⟨Z2047,Z5988,Z2047,Z2047⟩,⟨Z2810,Z6887,Z2810,Z2810⟩⟩,⟨⟨Z560,Z4402,Z560,Z560⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5442 u63 63) u127 127),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2236,Z6250,Z2236,Z2236⟩,⟨Z3158,Z7206,Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4702,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5606,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6550,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3489,(R Z7495 u52 52),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3564,Z7531,(R u65 Z24 65)⟩,⟨(R Z933 u84 84),(R Z4938 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1756,Z5667,Z1756,Z1756⟩,⟨(R u109 Z2409 109),Z6595,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z176,Z3733,(R Z7721 u52 52),Z176⟩,⟨(R u88 Z1182 88),(R (R Z5234 u63 63) u127 127),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R Z1920 u103 103),(R Z5791 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2605 113),(R Z6773 u52 52),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z459,(R Z4190 u84 84),(R Z7834 u52 52),Z459⟩,⟨Z1388,(R Z5347 u84 84),Z1388,Z1388⟩,⟨Z2151,Z6046,Z2151,Z2151⟩,⟨Z2942,(R Z7000 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u16 Z582 16),(R Z4538 u120 120),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1495 93),Z5501,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u60 Z2259 60),Z6387,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z7264 u64 64),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3595,Z7550,(R u1 Z41 1)⟩,⟨Z992,Z4979,Z992,Z992⟩,⟨(R Z1814 u103 103),(R Z5709 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2490 49),Z6634,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z247,Z3774,(R Z7755 u52 52),Z247⟩,⟨(R u93 Z1292 93),Z5263,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1969,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1969,Z1969⟩,⟨(R u113 Z2713 113),(R Z6833 u52 52),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z509,(R (R Z4250 u63 63) u127 127),Z509,Z509⟩,⟨Z1412,(R (R Z5374 u84 84) u103 103),Z1412,Z1412⟩,⟨Z2179,Z6126,Z2179,Z2179⟩,⟨(R Z2995 u124 124),Z7086,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z614 u80 80),Z4596,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1527 93),(R Z5538 u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2292 u124 124),Z6432,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3353,Z7312,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3644,Z7586,(R u1 Z89 1)⟩,⟨Z1095,(R Z5030 u103 103),Z1095,Z1095⟩,⟨Z1846,(R Z5734 u120 120),Z1846,Z1846⟩,⟨(R u113 Z2515 113),(R (R Z6671 u52 52) u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z320,Z3861,(R Z7783 u52 52),Z320⟩,⟨Z1335,Z5292,Z1335,Z1335⟩,⟨Z2002,(R Z5864 u120 120),Z2002,Z2002⟩,⟨Z2780,Z6865,Z2780,Z2780⟩⟩,⟨⟨Z543,Z4344,Z543,Z543⟩,⟨(R u60 Z1428 60),(R (R Z5408 u84 84) u120 120),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2212,Z6204,Z2212,Z2212⟩,⟨(R u60 Z3055 60),(R Z7158 u52 52),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4648 u63 63) u103 103) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1590 93),Z5579,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2320 109),Z6514,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3452,(R Z7383 u52 52),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,Z7628,(R u65 Z127 65)⟩,⟨Z1146,(R (R Z5204 u84 84) u120 120),Z1146,Z1146⟩,⟨Z1862,(R Z5762 u103 103),Z1862,Z1862⟩,⟨(R u113 Z2553 113),(R Z6706 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4070,(R (R Z7807 u52 52) u64 64),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1354,(R Z5317 u84 84),Z1354,Z1354⟩,⟨(R u72 Z2069 72),Z6000,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z6916 u64 64),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z564,Z4426,Z564,Z564⟩,⟨(R u29 Z1470 29),Z5458,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2240,(R Z6270 u52 52),Z2240,Z2240⟩,⟨(R Z3182 u64 64),Z7211,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4708 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5616 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2337 45),Z6563,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3500,Z7513,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3570,Z7535,(R u65 Z28 65)⟩,⟨Z943,(R (R Z4944 u84 84) u103 103),Z943,Z943⟩,⟨Z1760,(R (R Z5683 u103 103) u120 120),Z1760,Z1760⟩,⟨(R u16 Z2453 16),(R Z6600 u64 64),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R u72 Z185 72),Z3741,Z7728,(R u72 Z185 72)⟩,⟨Z1200,(R (R Z5246 u63 63) u127 127),Z1200,Z1200⟩,⟨Z1936,Z5797,Z1936,Z1936⟩,⟨(R u113 Z2615 113),(R Z6800 u52 52),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u14 Z478 14),Z4212,(R Z7838 u52 52),(R u14 Z478 14)⟩,⟨Z1392,(R Z5358 u84 84),Z1392,Z1392⟩,⟨Z2159,Z6068,Z2159,Z2159⟩,⟨(R u60 Z2959 60),(R Z7021 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z593,Z4556,Z593,Z593⟩,⟨(R u93 Z1499 93),(R (R Z5508 u63 63) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2269,(R Z6398 u64 64),Z2269,Z2269⟩,⟨Z3319,(R Z7272 u52 52),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,(R Z7554 u52 52),(R u65 Z62 65)⟩,⟨(R Z1013 u52 52),Z4986,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1819,(R (R Z5716 u63 63) u127 127),Z1819,Z1819⟩,⟨(R u49 Z2497 49),Z6647,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3824,Z7761,(R u72 Z276 72)⟩,⟨Z1307,(R Z5269 u103 103),Z1307,Z1307⟩,⟨Z1974,(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),Z1974,Z1974⟩,⟨Z2731,(R Z6842 u52 52),Z2731,Z2731⟩⟩,⟨⟨Z519,(R Z4258 u84 84),Z519,Z519⟩,⟨Z1416,(R (R (R Z5381 u63 63) u84 84) u127 127),Z1416,Z1416⟩,⟨Z2184,Z6140,Z2184,Z2184⟩,⟨(R u60 Z3002 60),Z7091,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4614,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1535 93),(R Z5551 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2302 45),Z6442,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3373,Z7316,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3651,Z7601,(R u1 Z99 1)⟩,⟨(R Z1119 u24 24),Z5036,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1850,(R Z5739 u120 120),Z1850,Z1850⟩,⟨(R u113 Z2519 113),Z6678,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3868,(R Z7790 u64 64),(R Z325 u8 8)⟩,⟨Z1342,(R (R Z5297 u63 63) u127 127),Z1342,Z1342⟩,⟨Z2032,Z5956,Z2032,Z2032⟩,⟨(R Z2784 u120 120),(R Z6871 u52 52),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z547,(R Z4356 u120 120),Z547,Z547⟩,⟨(R u60 Z1432 60),(R (R (R (R Z5414 u63 63) u84 84) u120 120) u127 127),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2220,Z6216,Z2220,Z2220⟩,⟨(R (R u60 Z3075 60) u64 64),Z7165,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4668,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1606,(R (R Z5586 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u109 Z2324 109),Z6524,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3462,Z7390,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z139,Z3691,Z7693,Z139⟩,⟨Z1167,Z5211,Z1167,Z1167⟩,⟨Z1866,Z5769,Z1866,Z1866⟩,⟨(R u113 Z2557 113),Z6727,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4088,(R Z7814 u64 64),(R (R u72 Z401 72) u80 80)⟩,⟨Z1358,(R (R Z5323 u84 84) u120 120),Z1358,Z1358⟩,⟨(R u45 Z2084 45),(R Z6008 u52 52),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R (R Z2862 u24 24) u52 52) u64 64),Z6949,(R (R (R Z2862 u24 24) u52 52) u64 64),(R (R (R Z2862 u24 24) u52 52) u64 64)⟩⟩,⟨⟨Z568,(R (R Z4468 u63 63) u127 127),Z568,Z568⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5469 u120 120),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2244,(R Z6290 u64 64),Z2244,Z2244⟩,⟨Z3198,Z7244,Z3198,Z3198⟩⟩,⟨⟨Z895,(R (R Z4730 u63 63) u127 127),Z895,Z895⟩,⟨Z1712,(R (R Z5642 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u109 Z2357 109),(R Z6568 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3506,Z7517,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3533,Z7523,(R u1 Z12 1)⟩,⟨Z908,Z4925,Z908,Z908⟩,⟨Z1735,Z5654,Z1735,Z1735⟩,⟨Z2382,Z6582,Z2382,Z2382⟩⟩,⟨⟨(R Z163 u8 8),Z3715,Z7710,(R Z163 u8 8)⟩,⟨(R Z1173 u24 24),Z5217,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1871,(R Z5775 u120 120),Z1871,Z1871⟩,⟨(R u49 Z2588 49),Z6755,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z421 1),Z4104,(R Z7821 u52 52),(R u1 Z421 1)⟩,⟨Z1369,(R Z5334 u84 84),Z1369,Z1369⟩,⟨(R u109 Z2122 109),Z6018,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),Z6954,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z573,Z4513,Z573,Z573⟩,⟨(R u93 Z1488 93),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u60 Z2250 60),Z6370,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3207,Z7249,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3578,Z7541,(R u65 Z34 65)⟩,⟨Z979,(R (R Z4965 u63 63) u127 127),Z979,Z979⟩,⟨Z1770,Z5696,Z1770,Z1770⟩,⟨Z2473,Z6612,Z2473,Z2473⟩⟩,⟨⟨(R u1 Z207 1),Z3761,Z7739,(R u1 Z207 1)⟩,⟨Z1254,Z5256,Z1254,Z1254⟩,⟨Z1945,Z5809,Z1945,Z1945⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6811,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z499,Z4226,Z7844,Z499⟩,⟨Z1403,(R (R Z5365 u84 84) u103 103),Z1403,Z1403⟩,⟨Z2166,Z6082,Z2166,Z2166⟩,⟨Z2982,(R Z7030 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z601,(R (R Z4586 u63 63) u127 127),Z601,Z601⟩,⟨(R u29 Z1504 29),(R Z5524 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2277,Z6416,Z2277,Z2277⟩,⟨Z3328,Z7285,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R Z7563 u64 64),(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),Z5007,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1827,(R Z5721 u120 120),Z1827,Z1827⟩,⟨(R u113 Z2508 113),(R Z6656 u52 52),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3830,Z7774,(R u72 Z289 72)⟩,⟨Z1323,(R Z5281 u120 120),Z1323,Z1323⟩,⟨Z1986,(R (R (R Z5849 u63 63) u120 120) u127 127),Z1986,Z1986⟩,⟨Z2754,Z6852,Z2754,Z2754⟩⟩,⟨⟨Z533,(R Z4306 u84 84),Z533,Z533⟩,⟨Z1421,(R (R Z5392 u84 84) u103 103),Z1421,Z1421⟩,⟨Z2189,Z6156,Z2189,Z2189⟩,⟨Z3045,Z7103,Z3045,Z3045⟩⟩,⟨⟨Z724,(R Z4627 u103 103),Z724,Z724⟩,⟨(R u29 Z1556 29),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2313 109),Z6500,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3386,(R Z7364 u52 52),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3672,(R Z7612 u52 52),(R u1 Z104 1)⟩,⟨(R u88 Z1132 88),(R (R Z5056 u63 63) u127 127),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1855,(R Z5748 u120 120),Z1855,Z1855⟩,⟨(R u49 Z2530 49),(R Z6686 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u72 Z334 72),Z3877,(R Z7797 u52 52),(R u72 Z334 72)⟩,⟨Z1347,(R Z5303 u120 120),Z1347,Z1347⟩,⟨Z2041,Z5978,Z2041,Z2041⟩,⟨Z2794,(R Z6877 u64 64),Z2794,Z2794⟩⟩,⟨⟨Z556,Z4378,Z556,Z556⟩,⟨Z1445,(R Z5427 u120 120),Z1445,Z1445⟩,⟨Z2231,(R Z6230 u64 64),Z2231,Z2231⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7181,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R (R Z4691 u63 63) u127 127),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u88 Z1647 88),Z5601,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u45 Z2330 45),Z6544,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3469,Z7492,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,Z7527,(R u65 Z21 65)⟩,⟨(R Z930 u84 84),Z4932,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1751,(R (R Z5662 u63 63) u127 127),Z1751,Z1751⟩,⟨(R u45 Z2393 45),Z6588,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R Z167 u8 8),Z3721,(R Z7718 u52 52),(R Z167 u8 8)⟩,⟨(R u88 Z1179 88),(R Z5227 u103 103),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u109 Z1905 109),(R Z5784 u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2602 113),Z6760,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4118 u63 63) u127 127),(R Z7826 u64 64),(R u65 Z446 65)⟩,⟨Z1383,(R Z5340 u84 84),Z1383,Z1383⟩,⟨Z2138,(R Z6026 u64 64),Z2138,Z2138⟩,⟨(R u113 Z2928 113),(R Z6986 u52 52),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z578 16),Z4528,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1492 93),(R Z5495 u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u60 Z2254 60),(R Z6380 u52 52),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z7257,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,(R Z7545 u64 64),(R u1 Z38 1)⟩,⟨(R Z986 u84 84),Z4974,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1791,(R (R (R Z5704 u63 63) u120 120) u127 127),Z1791,Z1791⟩,⟨(R Z2485 u80 80),(R Z6628 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z232 65),Z3765,Z7749,(R u65 Z232 65)⟩,⟨(R u93 Z1281 93),(R Z5260 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1962,(R Z5818 u103 103),Z1962,Z1962⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6830,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4238 u120 120),(R Z7848 u64 64),(R Z506 u78 78)⟩,⟨Z1409,(R (R Z5369 u84 84) u120 120),Z1409,Z1409⟩,⟨Z2176,(R Z6100 u64 64),Z2176,Z2176⟩,⟨Z2992,Z7082,Z2992,Z2992⟩⟩,⟨⟨Z611,(R Z4590 u103 103),Z611,Z611⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5533,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2286,(R Z6426 u52 52),Z2286,Z2286⟩,⟨Z3339,Z7309,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,(R Z7582 u52 52),(R u65 Z71 65)⟩,⟨(R u93 Z1083 93),Z5024,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1836,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1836,Z1836⟩,⟨(R u113 Z2512 113),(R Z6666 u52 52),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z315,Z3856,Z7780,Z315⟩,⟨Z1330,(R Z5287 u103 103),Z1330,Z1330⟩,⟨Z1999,(R Z5858 u120 120),Z1999,Z1999⟩,⟨Z2770,(R Z6862 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z539,Z4334,Z539,Z539⟩,⟨Z1425,(R Z5401 u84 84),Z1425,Z1425⟩,⟨Z2209,Z6198,Z2209,Z2209⟩,⟨(R Z3049 u124 124),(R Z7146 u52 52),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z767,(R (R (R Z4645 u63 63) u103 103) u127 127),Z767,Z767⟩,⟨(R u93 Z1580 93),Z5572,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2317 109),Z6508,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3417,(R Z7377 u52 52),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3679,(R (R Z7622 u52 52) u64 64),(R u65 Z118 65)⟩,⟨(R u88 Z1136 88),(R Z5199 u84 84),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1859,Z5755,Z1859,Z1859⟩,⟨(R u113 Z2550 113),Z6696,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z4054,(R Z7804 u52 52),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1351,(R (R (R Z5309 u63 63) u120 120) u127 127),Z1351,Z1351⟩,⟨(R Z2052 u8 8),Z5994,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z6895 u52 52),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z561,(R (R Z4418 u63 63) u127 127),Z561,Z561⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5450 u120 120),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2237,Z6256,Z2237,Z2237⟩,⟨(R Z3179 u64 64),Z7207,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4704,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5607 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2334 45),Z6552,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3495,Z7497,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,Z7532,(R u65 Z25 65)⟩,⟨Z934,(R Z4939 u84 84),Z934,Z934⟩,⟨Z1757,(R (R Z5671 u63 63) u127 127),Z1757,Z1757⟩,⟨(R u109 Z2412 109),Z6596,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u72 Z178 72),Z3735,(R (R Z7722 u52 52) u64 64),(R u72 Z178 72)⟩,⟨(R u88 Z1183 88),Z5235,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1924,(R (R Z5792 u103 103) u120 120),Z1924,Z1924⟩,⟨(R u113 Z2612 113),Z6775,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u14 Z466 14),Z4194,(R Z7835 u52 52),(R u14 Z466 14)⟩,⟨Z1389,(R Z5350 u84 84),Z1389,Z1389⟩,⟨Z2156,Z6058,Z2156,Z2156⟩,⟨Z2946,(R Z7003 u52 52),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4550 u63 63) u127 127),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1496 93),(R (R Z5502 u63 63) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u60 Z2261 60),Z6390,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7266 u52 52),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,(R Z7551 u64 64),(R u1 Z42 1)⟩,⟨Z997,Z4980,Z997,Z997⟩,⟨Z1815,Z5711,Z1815,Z1815⟩,⟨(R u49 Z2492 49),Z6636,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u14 Z256 14),Z3813,(R Z7756 u52 52),(R u14 Z256 14)⟩,⟨(R u93 Z1293 93),(R Z5264 u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1971,(R Z5830 u103 103),Z1971,Z1971⟩,⟨(R u113 Z2714 113),Z6835,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4251 u63 63) u127 127),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1413,(R Z5375 u84 84),Z1413,Z1413⟩,⟨Z2180,Z6132,Z2180,Z2180⟩,⟨(R Z2996 u124 124),Z7087,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z616 u80 80),Z4604,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1530 93),(R (R Z5541 u63 63) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2293 u124 124),Z6436,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3355,Z7313,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3645,(R Z7587 u64 64),(R u1 Z90 1)⟩,⟨Z1114,(R Z5031 u103 103),Z1114,Z1114⟩,⟨Z1847,Z5736,Z1847,Z1847⟩,⟨(R u113 Z2516 113),(R (R Z6672 u52 52) u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3863,(R Z7785 u52 52),(R Z321 u8 8)⟩,⟨Z1336,Z5293,Z1336,Z1336⟩,⟨Z2003,(R (R (R Z5865 u63 63) u120 120) u127 127),Z2003,Z2003⟩,⟨(R Z2781 u120 120),(R Z6868 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z544,Z4350,Z544,Z544⟩,⟨(R u60 Z1429 60),(R Z5410 u84 84),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2213,(R Z6210 u52 52),Z2213,Z2213⟩,⟨(R u60 Z3056 60),(R Z7159 u52 52),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z774 u80 80),Z4652,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z5580 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2321 109),Z6516,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3456,(R Z7384 u52 52),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3686,(R Z7629 u64 64),(R u65 Z128 65)⟩,⟨Z1148,(R Z5206 u84 84),Z1148,Z1148⟩,⟨Z1863,(R Z5763 u103 103),Z1863,Z1863⟩,⟨(R u113 Z2554 113),(R Z6708 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z392 72),Z4074,Z7808,(R u72 Z392 72)⟩,⟨Z1355,(R Z5318 u84 84),Z1355,Z1355⟩,⟨(R u72 Z2071 72),Z6002,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6918,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z565,Z4442,Z565,Z565⟩,⟨(R u29 Z1473 29),Z5459,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2241,(R Z6272 u52 52),Z2241,Z2241⟩,⟨Z3183,(R Z7221 u52 52),Z3183,Z3183⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4714 u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6564,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3501,Z7514,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3572,Z7536,(R u65 Z29 65)⟩,⟨Z957,(R Z4946 u84 84),Z957,Z957⟩,⟨Z1761,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1761,Z1761⟩,⟨(R Z2456 u64 64),Z6604,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z191 u84 84),Z3756,(R Z7729 u64 64),(R Z191 u84 84)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z5247,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1937,Z5800,Z1937,Z1937⟩,⟨(R u113 Z2616 113),Z6802,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z483,Z4215,(R (R Z7839 u52 52) u64 64),Z483⟩,⟨Z1393,(R (R Z5359 u84 84) u120 120),Z1393,Z1393⟩,⟨Z2161,Z6070,Z2161,Z2161⟩,⟨(R u60 Z2962 60),(R Z7022 u52 52),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z594,(R Z4558 u103 103),Z594,Z594⟩,⟨Z1500,Z5510,Z1500,Z1500⟩,⟨Z2270,(R Z6400 u64 64),Z2270,Z2270⟩,⟨Z3320,Z7274,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,(R Z7555 u52 52),(R u65 Z63 65)⟩,⟨(R (R Z1014 u24 24) u52 52),(R (R Z4990 u63 63) u127 127),(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨Z1820,(R Z5717 u103 103),Z1820,Z1820⟩,⟨(R u49 Z2498 49),Z6648,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3826,(R Z7762 u64 64),(R u72 Z277 72)⟩,⟨Z1315,Z5272,Z1315,Z1315⟩,⟨Z1975,(R (R (R Z5837 u63 63) u103 103) u127 127),Z1975,Z1975⟩,⟨Z2734,Z6843,Z2734,Z2734⟩⟩,⟨⟨Z522,(R Z4260 u84 84),Z522,Z522⟩,⟨(R u60 Z1417 60),(R (R Z5382 u84 84) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2185,(R Z6146 u52 52),Z2185,Z2185⟩,⟨(R u60 Z3007 60),Z7092,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4616,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1552 u78 78),(R Z5555 u120 120),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2303 45),Z6444,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3375,Z7317,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3652,Z7603,(R u1 Z100 1)⟩,⟨(R u88 Z1122 88),(R (R Z5041 u63 63) u127 127),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1851,(R (R Z5742 u63 63) u127 127),Z1851,Z1851⟩,⟨(R u113 Z2521 113),Z6680,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3873,Z7792,(R u72 Z328 72)⟩,⟨Z1343,Z5298,Z1343,Z1343⟩,⟨Z2033,Z5958,Z2033,Z2033⟩,⟨Z2785,(R Z6872 u52 52),Z2785,Z2785⟩⟩,⟨⟨Z548,Z4362,Z548,Z548⟩,⟨(R u60 Z1433 60),(R (R (R Z5417 u63 63) u84 84) u127 127),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2222,Z6218,Z2222,Z2222⟩,⟨(R u60 (R Z3076 u52 52) 60),(R Z7166 u64 64),(R u60 (R Z3076 u52 52) 60),(R u60 (R Z3076 u52 52) 60)⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(R (R Z4670 u63 63) u127 127),(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5587,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2325 109),Z6528,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3463,(R Z7391 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z141,Z3696,(R Z7699 u52 52),Z141⟩,⟨(R Z1169 u24 24),Z5213,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1867,(R Z5770 u120 120),Z1867,Z1867⟩,⟨(R u113 Z2558 113),(R Z6742 u52 52),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z406,(R Z4092 u103 103),(R Z7816 u64 64),Z406⟩,⟨Z1359,(R Z5325 u84 84),Z1359,Z1359⟩,⟨(R u109 Z2110 109),Z6010,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6950,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z569,Z4470,Z569,Z569⟩,⟨(R u93 Z1484 93),(R (R Z5472 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2245 60),(R Z6292 u64 64),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3199,Z7245,Z3199,Z3199⟩⟩,⟨⟨Z896,(R (R Z4731 u63 63) u127 127),Z896,Z896⟩,⟨Z1723,(R (R Z5646 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u109 Z2358 109),Z6572,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3508,Z7518,Z3508,Z3508⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32133 ok32133)
