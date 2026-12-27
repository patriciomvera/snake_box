import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s36057 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 1130531064315183192) (lf 57349)) (node (lf 53328528793625) (lf 954870336271843392) (lf 7305703364793423233038) (lf 53328528793625)) (node (lf 12886417588) (lf 864777998195752990) (lf 891813886658396216) (lf 12886417588)) (node (lf 6510338135) (lf 698134917183275016) (lf 6510338135) (lf 6510338135))) (node (node (lf 2751537159) (lf 3424565) (lf 8781325793804024987656) (lf 2751537159)) (node (lf 57728186064937) (lf 86869740339224) (lf 9076843000750429503508) (lf 57728186064937)) (node (lf 106115624304816) (lf 112158642372648) (lf 106115624304816) (lf 106115624304816)) (node (lf 16443547813) (lf 698139315632504846) (lf 16443547813) (lf 16443547813))) (node (node (lf 5436088333) (lf 3211625) (lf 9076861008551869251592) (lf 5436088333)) (node (lf 105015240155279) (lf 1008922871206674456) (lf 1044926379994693664) (lf 105015240155279)) (node (lf 1062970472097464516) (lf 819750798149206062) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 61030076637231) (lf 96767425511456) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 13745439023113) (lf 85770363232284) (lf 8560181039900245147660) (lf 13745439023113)) (node (lf 134702591025317) (lf 864776898818342940) (lf 8781541981979301953572) (lf 134702591025317)) (node (lf 135804250415303) (lf 918839885556187200) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 96767425773616) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597579) (lf 3457297) (lf 1099009161364930670) (lf 1597579)) (node (lf 1368227) (lf 117653516173379) (lf 7969885230639977381902) (lf 1368227)) (node (lf 2056383) (lf 963857190132301854) (lf 8707836088069808390212) (lf 2056383)) (node (lf 53332287299617) (lf 828747552714588168) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 5167620109) (lf 3195205) (lf 6493992579054663139336) (lf 5167620109)) (node (lf 59926672416811) (lf 864785690750451736) (lf 6493992586751244533782) (lf 59926672416811)) (node (lf 97926681115943859833552900) (lf 123153624596520) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 137998239399950) (lf 15638257831) (lf 15638257831))) (node (node (lf 10134659219) (lf 3219847) (lf 9002677717688710758412) (lf 10134659219)) (node (lf 26941189365801) (lf 6641539521041959993372) (lf 107757508788256) (lf 26941189365801)) (node (lf 5436465229) (lf 954858786970566702) (lf 5436465229) (lf 5436465229)) (node (lf 7584211053) (lf 135250333057056) (lf 7584211053) (lf 7584211053))) (node (node (lf 48930482233353) (lf 107212987940894) (lf 666610815545278478) (lf 48930482233353)) (node (lf 65424633159703) (lf 954848891365916700) (lf 8707655927592038826022) (lf 65424633159703)) (node (lf 5973401625) (lf 963882476215320652) (lf 5973401625) (lf 5973401625)) (node (lf 974965) (lf 101165472284728) (lf 974965) (lf 974965)))) (node (node (node (lf 10000343173) (lf 3490077) (lf 9002641686692668473352) (lf 10000343173)) (node (lf 30239724216359) (lf 123158389555296) (lf 9076473705580984451092) (lf 30239724216359)) (node (lf 8389107757) (lf 94566456066088) (lf 9003074076237361938520) (lf 8389107757)) (node (lf 1990885) (lf 1098963530357309448) (lf 1990885) (lf 1990885))) (node (node (lf 1171471) (lf 3359055) (lf 7231916385199915925512) (lf 1171471)) (node (lf 130303739125925) (lf 95665833492504) (lf 8560081966206000955414) (lf 130303739125925)) (node (lf 15637995717) (lf 810742499382820908) (lf 15637995717) (lf 15637995717)) (node (lf 15906726059) (lf 1130500273425743892) (lf 15906726059) (lf 15906726059))) (node (node (lf 117108525670547) (lf 94568939094040) (lf 1062926485121400844) (lf 117108525670547)) (node (lf 132504104607917) (lf 954848888546983964) (lf 1108015258624950304) (lf 132504104607917)) (node (lf 64327135158341) (lf 954862082686828596) (lf 64327135158341) (lf 64327135158341)) (node (lf 7584161841) (lf 1062939682415673380) (lf 7584161841) (lf 7584161841))) (node (node (lf 1269899) (lf 13087244328) (lf 747675606019473422) (lf 1269899)) (node (lf 135801968418967) (lf 1080950779504033822) (lf 1044926379995037734) (lf 135801968418967)) (node (lf 1827037) (lf 963886874261880910) (lf 1827037) (lf 1827037)) (node (lf 860249) (lf 1044942876092203076) (lf 860249) (lf 860249)))) (node (node (node (lf 4764852231) (lf 3326247) (lf 666607513789169672) (lf 4764852231)) (node (lf 31338833174565) (lf 810733698323546136) (lf 8781397857995132813332) (lf 31338833174565)) (node (lf 8523341855) (lf 918834384642424872) (lf 8523341855) (lf 8523341855)) (node (lf 7852597349) (lf 1130504670935449612) (lf 7852597349) (lf 7852597349))) (node (node (lf 95668115988614) (lf 3359067) (lf 9076626821371245559816) (lf 95668115988614)) (node (lf 1433647) (lf 954868679756480536) (lf 747687700647411744) (lf 1433647)) (node (lf 15772262603) (lf 94566456344620) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823949) (lf 747682760361295894) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 84022336846697872777953286) (lf 878288799225069596) (lf 7305703363693911605260) (lf 84022336846697872777953286)) (node (lf 31339638464533) (lf 783712105525526556) (lf 8560081973902582349860) (lf 31339638464533)) (node (lf 8117540287063797563540) (lf 7896125297933001785398) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662547) (lf 1044926383417786406) (lf 16443662547) (lf 16443662547))) (node (node (lf 18144022421519) (lf 1080959579020197934) (lf 7305649321597894688782) (lf 18144022421519)) (node (lf 3825655849) (lf 783713205037154334) (lf 9076689893756261417008) (lf 3825655849)) (node (lf 6510321741) (lf 963886876946251860) (lf 6510321741) (lf 6510321741)) (node (lf 1040497) (lf 1071965573368102982) (lf 1040497) (lf 1040497))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 1130537661385048152) (lf 77978150488493595035746308)) (node (lf 35736342732825) (lf 105561438314560) (lf 8781442890692871716878) (lf 35736342732825)) (node (lf 516147) (lf 8265060166213724373022) (lf 9076689898154307928120) (lf 516147)) (node (lf 6376054863) (lf 698139315229851656) (lf 6376054863) (lf 6376054863))) (node (node (lf 1138699) (lf 3408183) (lf 747672307484590088) (lf 1138699)) (node (lf 89464347826474012186542088) (lf 98959536488472) (lf 747680004065984534) (lf 89464347826474012186542088)) (node (lf 581699) (lf 8322138152) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 738675560569667598) (lf 7986815079) (lf 7986815079))) (node (node (lf 5436219401) (lf 3244397) (lf 639588115048153100) (lf 5436219401)) (node (lf 131403384971431) (lf 1008923970718318616) (lf 96762392346656) (lf 131403384971431)) (node (lf 8707854107422429315212) (lf 8265006131814288850990) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110621361578709332567834670) (lf 138001057775648) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 31338296188951) (lf 783715955963707422) (lf 1071933684510752780) (lf 31338296188951)) (node (lf 134702322458773) (lf 8265060165114212745244) (lf 1071946878650286116) (lf 134702322458773)) (node (lf 9076798002144061571270) (lf 105561438404672) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800631) (lf 1044931880975925296) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1089541) (lf 3178773) (lf 1130538762775740532) (lf 1089541)) (node (lf 29140078370853) (lf 13087244366) (lf 1071934784022380558) (lf 29140078370853)) (node (lf 1400987) (lf 1080950780309930014) (lf 8781713137456840015942) (lf 1400987)) (node (lf 123709958095064) (lf 891797947497889800) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 112710479093899) (lf 3342661) (lf 8560027915313891016712) (lf 112710479093899)) (node (lf 59926672416781) (lf 1008900880973791256) (lf 8781388851895389683734) (lf 59926672416781)) (node (lf 117111747289221) (lf 8456732712) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781959) (lf 1062934733740933134) (lf 16577781959) (lf 16577781959))) (node (node (lf 7748434236364146507923) (lf 3506557) (lf 6789077436038792790028) (lf 7748434236364146507923)) (node (lf 3288719401) (lf 711654508266242076) (lf 972886377069330464) (lf 3288719401)) (node (lf 6510223437) (lf 1008901982364893230) (lf 6510223437) (lf 6510223437)) (node (lf 62129856913489) (lf 1130494776941264932) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 84628054144109948558278664) (lf 107214061027368) (lf 6051207674188580175886) (lf 84628054144109948558278664)) (node (lf 93696104730989123407757334) (lf 1008892086894460956) (lf 7305739406784581795878) (lf 93696104730989123407757334)) (node (lf 6510288921) (lf 112158642389068) (lf 6510288921) (lf 6510288921)) (node (lf 974953) (lf 1044936279022436408) (lf 974953) (lf 974953)))) (node (node (node (lf 11074117765) (lf 3440927) (lf 639585916024897544) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 123158389571680) (lf 891794094777696276) (lf 88859811120682653817520134)) (node (lf 12953559197) (lf 954858784151683112) (lf 9076897090125446414440) (lf 12953559197)) (node (lf 1990887) (lf 698136016963354636) (lf 1990887) (lf 1990887))) (node (node (lf 5301854223) (lf 3178833) (lf 8560081958509419560968) (lf 5301854223)) (node (lf 103915728511117) (lf 963869282075574296) (lf 828744800177422358) (lf 103915728511117)) (node (lf 15637995657) (lf 7527136367765052981292) (lf 15637995657) (lf 15637995657)) (node (lf 1941613) (lf 85222083919892) (lf 1941613) (lf 1941613))) (node (node (lf 810733704834072708) (lf 112161125400600) (lf 6493992581253686394892) (lf 810733704834072708)) (node (lf 131954281685164) (lf 85770363011100) (lf 6789149506826970382372) (lf 131954281685164)) (node (lf 64327403610133) (lf 98964502855732) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192107185) (lf 792724804284579878) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 85837127537679366701088780) (lf 819749701120606252) (lf 891790796242812942) (lf 85837127537679366701088780)) (node (lf 7010591510958326464662) (lf 7527046288075924013086) (lf 9003056034351061729318) (lf 7010591510958326464662)) (node (lf 1810587) (lf 1008923970718318670) (lf 1810587) (lf 1810587)) (node (lf 1024123) (lf 1130534361507938372) (lf 1024123) (lf 1024123)))) (node (node (node (lf 9597689991) (lf 3375405) (lf 7969660047360073564168) (lf 9597689991)) (node (lf 26940786663433) (lf 85767141687320) (lf 7969786154746709934100) (lf 26940786663433)) (node (lf 12819292335) (lf 105558351282216) (lf 12819292335) (lf 12819292335)) (node (lf 7315693637) (lf 85221547048972) (lf 7315693637) (lf 7315693637))) (node (node (lf 3288457229) (lf 3539291) (lf 8560181037701221892104) (lf 3288457229)) (node (lf 61026184060943) (lf 105561572507672) (lf 891802890870751264) (lf 61026184060943)) (node (lf 44535388872717) (lf 963864886579478572) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080994218402152652) (lf 1130512368188047382) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 100615985488019) (lf 819744752848519196) (lf 9002803818478277361676) (lf 100615985488019)) (node (lf 93091568025198314593337364) (lf 8264952078723155656732) (lf 9076590807967389319204) (lf 93091568025198314593337364)) (node (lf 9003002018649834291348) (lf 1080963973643878454) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007157) (lf 1071947981182058534) (lf 2007157) (lf 2007157))) (node (node (lf 86441664369572614550798358) (lf 107214061682734) (lf 8707601871202370748430) (lf 86441664369572614550798358)) (node (lf 31339638497305) (lf 810734802667208734) (lf 1071953475720052784) (lf 31339638497305)) (node (lf 8389369941) (lf 116556689277012) (lf 8389369941) (lf 8389369941)) (node (lf 8523620417) (lf 118757658394704) (lf 8523620417) (lf 8523620417))))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 1130534363923857512) (lf 1335429)) (node (lf 4362346521) (lf 107215269642304) (lf 7305739393590442262542) (lf 4362346521)) (node (lf 1564861) (lf 1008893184392675358) (lf 1071957873766563896) (lf 1564861)) (node (lf 6375989279) (lf 85221278220296) (lf 6375989279) (lf 6375989279))) (node (node (lf 11476770955) (lf 3391803) (lf 74772159660040) (lf 11476770955)) (node (lf 11745468587) (lf 117653515862040) (lf 891795194289324054) (lf 11745468587)) (node (lf 1630403) (lf 1080980466318344232) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 792718756098211854) (lf 7449927751) (lf 7449927751))) (node (node (lf 10035389090457404407816) (lf 3244399) (lf 7305550241306580729868) (lf 10035389090457404407816)) (node (lf 131403384938639) (lf 1080987063388209176) (lf 1098975073886666784) (lf 131403384938639)) (node (lf 44535523106831) (lf 8855355985369596788782) (lf 44535523106831) (lf 44535523106831)) (node (lf 131957436268774) (lf 10402529312) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 48932092846103) (lf 89620801503262) (lf 9002983962463372509196) (lf 48932092846103)) (node (lf 9002839869819446395028) (lf 1008892084881047580) (lf 8707836070477622345764) (lf 9002839869819446395028)) (node (lf 9076798002144061472918) (lf 963875881695756352) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113039213249465437307715638) (lf 1071953478740197424) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 4630585349) (lf 3277079) (lf 6051162634893771505672) (lf 4630585349)) (node (lf 99517413499013) (lf 116556554731587) (lf 8781713106670514438158) (lf 99517413499013)) (node (lf 1548349) (lf 819749693805658152) (lf 1071984262045827152) (lf 1548349)) (node (lf 15101296856) (lf 972862740790706184) (lf 15101296856) (lf 15101296856))) (node (node (lf 112711552835717) (lf 3260743) (lf 6494001586253917896712) (lf 112711552835717)) (node (lf 90673421238059478307651620) (lf 810743593928343576) (lf 747680006884605974) (lf 90673421238059478307651620)) (node (lf 12027664488512300269574) (lf 8264925065921484406828) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1908841) (lf 1098963530759962638) (lf 1908841) (lf 1908841))) (node (node (lf 46732801155093) (lf 3441023) (lf 738667307118886924) (lf 46732801155093)) (node (lf 4362477613) (lf 711654511353249820) (lf 129749620490272) (lf 4362477613)) (node (lf 5839167571) (lf 8264961099116549947444) (lf 5839167571) (lf 5839167571)) (node (lf 62129856716849) (lf 882795697320525860) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269787) (lf 112155286634531) (lf 7305586271203111387150) (lf 1269787)) (node (lf 105015777091751) (lf 774706000279437342) (lf 8781478932684030279718) (lf 105015777091751)) (node (lf 15101272279) (lf 954875279644983372) (lf 15101272279) (lf 15101272279)) (node (lf 7986815033) (lf 1130534360702631992) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 13221798021) (lf 3178789) (lf 6789041405042750504968) (lf 13221798021)) (node (lf 127005338427527) (lf 131954482593904) (lf 1071938082556870676) (lf 127005338427527)) (node (lf 1564735) (lf 95665967710248) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 85221546655756) (lf 1925315) (lf 1925315))) (node (node (lf 43433863536651) (lf 3424597) (lf 9076590792574226530312) (lf 43433863536651)) (node (lf 130304812884133) (lf 98964502642712) (lf 891795194960723990) (lf 130304812884133)) (node (lf 15638143113) (lf 864785694911365164) (lf 15638143113) (lf 15638143113)) (node (lf 62129722466349) (lf 1130531059751780372) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7822230220957683957892) (lf 117660831105048) (lf 7969732107153134878732) (lf 7822230220957683957892)) (node (lf 12282405043) (lf 774704906136551452) (lf 8560036937906308562980) (lf 12282405043)) (node (lf 102762089264516544363790356) (lf 963869284760207412) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1085498367919587504) (lf 882796796832153638) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 103914386137229) (lf 963864884028997667) (lf 1062927584633028622) (lf 103914386137229)) (node (lf 9076653869361651826838) (lf 774706005782396958) (lf 8560118009296671146032) (lf 9076653869361651826838)) (node (lf 1826971) (lf 123153624596558) (lf 1826971) (lf 1826971)) (node (lf 8389566573) (lf 1130538759554515012) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 10134610055) (lf 3506477) (lf 9076464691784659927048) (lf 10134610055)) (node (lf 57727112241161) (lf 85770362912792) (lf 7969822183543728963604) (lf 57727112241161)) (node (lf 35737953509409) (lf 105561438289960) (lf 35737953509409) (lf 35737953509409)) (node (lf 15906709733) (lf 1130531059214909452) (lf 15906709733) (lf 15906709733))) (node (node (lf 5435940873) (lf 3473761) (lf 1071931485487497224) (lf 5435940873)) (node (lf 91277957943850287122169870) (lf 112158642372632) (lf 1062939679260966944) (lf 91277957943850287122169870)) (node (lf 100344237589254090412032012) (lf 94566456721452) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1067481769849749676) (lf 1098963531296833558) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118209782145159) (lf 918841536836894748) (lf 828739302619283468) (lf 118209782145159)) (node (lf 101716973740181) (lf 7896026204447548293148) (lf 8560118002699601379364) (lf 101716973740181)) (node (lf 65426915254295) (lf 8855401025763917086774) (lf 65426915254295) (lf 65426915254295)) (node (lf 8389566517) (lf 1107976778201088038) (lf 8389566517) (lf 8389566517))) (node (node (lf 122606218043535) (lf 963877534855512118) (lf 6494001589552452780046) (lf 122606218043535)) (node (lf 4362543145) (lf 819741998834958366) (lf 9002983982254581809200) (lf 4362543145)) (node (lf 8389369885) (lf 1080981566769725526) (lf 8389369885) (lf 8389369885)) (node (lf 8389533793) (lf 129752774836304) (lf 8389533793) (lf 8389533793))))) (node (node (node (node (lf 1335431) (lf 3358987) (lf 1130538761970434152) (lf 1335431)) (node (lf 319523) (lf 1080976073842098252) (lf 8781478919489890746382) (lf 319523)) (node (lf 2056381) (lf 954849990743326750) (lf 9002983986652628320312) (lf 2056381)) (node (lf 14967038111) (lf 747682759421771784) (lf 14967038111) (lf 14967038111))) (node (node (lf 7453250302387237781643) (lf 3375425) (lf 1071931485487104008) (lf 7453250302387237781643)) (node (lf 15772016811) (lf 8456044568) (lf 1071939182068498454) (lf 15772016811)) (node (lf 11953940565911115702338) (lf 1080981565829988392) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 6912794663) (lf 1130511268139532302) (lf 6912794663) (lf 6912794663))) (node (node (lf 1204243) (lf 3252619) (lf 666609712812425228) (lf 1204243)) (node (lf 8781505959783715651726) (lf 131949851967512) (lf 972878680487821344) (lf 8781505959783715651726)) (node (lf 61028197523471) (lf 1080959575597367342) (lf 61028197523471) (lf 61028197523471)) (node (lf 131957436235950) (lf 129752774836256) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 31337759285257) (lf 89620801880094) (lf 9076861010750892507148) (lf 31337759285257)) (node (lf 31339772796967) (lf 7896161312436369653788) (lf 7231916401692590342182) (lf 31339772796967)) (node (lf 5973401685) (lf 1080969472007602240) (lf 5973401685) (lf 5973401685)) (node (lf 135805928128694) (lf 1107982275759226928) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 2483200005) (lf 3375389) (lf 7231754255613330292744) (lf 2483200005)) (node (lf 1026915284114751620) (lf 117656066375747) (lf 6493929535256949604372) (lf 1026915284114751620)) (node (lf 4094074925) (lf 963864884028997672) (lf 1108016358136594512) (lf 4094074925)) (node (lf 942187) (lf 1062934733338279944) (lf 942187) (lf 942187))) (node (node (lf 918828891447050372) (lf 3391821) (lf 8560036922513145774088) (lf 918828891447050372)) (node (lf 97318390292645) (lf 95662746484760) (lf 6789194535126662774806) (lf 97318390292645)) (node (lf 14430036103) (lf 7822230229749414133804) (lf 14430036103) (lf 14430036103)) (node (lf 16175145189) (lf 85222083526676) (lf 16175145189) (lf 16175145189))) (node (node (lf 83418980840616371656237074) (lf 89620666875928) (lf 882782497342226444) (lf 83418980840616371656237074)) (node (lf 7583834161) (lf 810733698323644444) (lf 1098997064119549984) (lf 7583834161)) (node (lf 16309215443) (lf 864790092957876276) (lf 16309215443) (lf 16309215443)) (node (lf 7584194641) (lf 137999715794980) (lf 7584194641) (lf 7584194641))) (node (node (lf 221195) (lf 123156241842216) (lf 8781325797102559870990) (lf 221195)) (node (lf 135802102669479) (lf 918821190502776862) (lf 9076680881059448520742) (lf 135802102669479)) (node (lf 761931) (lf 1008918475173527628) (lf 761931) (lf 761931)) (node (lf 958521) (lf 1130512371275055172) (lf 958521) (lf 958521)))) (node (node (node (lf 2617319431) (lf 3162407) (lf 8781289765007005958152) (lf 2617319431)) (node (lf 1035923583015338118) (lf 711654505045000216) (lf 6789140490831622602772) (lf 1035923583015338118)) (node (lf 4228309023) (lf 1008905279020367912) (lf 4228309023) (lf 4228309023)) (node (lf 1597603) (lf 1130494775330652172) (lf 1597603) (lf 1597603))) (node (node (lf 783713206178758790) (lf 3424599) (lf 8560117987306438590472) (lf 783713206178758790)) (node (lf 8707655931444491223180) (lf 1008906378532012056) (lf 1107967979624726550) (lf 8707655931444491223180)) (node (lf 1044953874094915720) (lf 8265060173910305767468) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 110016382146554406048989228) (lf 1107970730417373204) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 47830836387863) (lf 10939777048) (lf 7231871351402665394188) (lf 47830836387863)) (node (lf 16308953267) (lf 783712102304301084) (lf 7231916400593078714404) (lf 16308953267)) (node (lf 119311307415701) (lf 1080962875072053300) (lf 119311307415701) (lf 119311307415701)) (node (lf 1990771) (lf 91269867634726) (lf 1990771) (lf 1990771))) (node (node (lf 990895282651873428) (lf 95668451000366) (lf 6125057700878335901710) (lf 990895282651873428)) (node (lf 31339772813337) (lf 7895990176750040891422) (lf 8560172052492199690288) (lf 31339772813337)) (node (lf 2056395) (lf 8456732750) (lf 2056395) (lf 2056395)) (node (lf 1040509) (lf 1044943975603830854) (lf 1040509) (lf 1040509)))) (node (node (node (lf 13355901063) (lf 3457327) (lf 6789077433839769534472) (lf 13355901063)) (node (lf 31338833158153) (lf 918821190502694936) (lf 1098959680724140052) (lf 31338833158153)) (node (lf 106115557171377) (lf 963882476215304232) (lf 106115557171377) (lf 106115557171377)) (node (lf 16443613413) (lf 1098963530625744908) (lf 16443613413) (lf 16443613413))) (node (node (lf 2214699017) (lf 3162467) (lf 9076770936559321677832) (lf 2214699017)) (node (lf 131403519221931) (lf 131948912164888) (lf 792724797103849504) (lf 131403519221931)) (node (lf 130305886871693) (lf 7527091332868290822190) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826572574799) (lf 137999715434528) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 963870385950048390) (lf 89620667662364) (lf 9076626823570268815372) (lf 963870385950048390)) (node (lf 103916265447589) (lf 7822284264148849655836) (lf 8560172045895129923620) (lf 103916265447589)) (node (lf 103367511432038939215151126) (lf 1008906380545622070) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134706416615604) (lf 882802294390292528) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 8191210140077751713934) (lf 918839882200670272) (lf 8560036925811680657422) (lf 8191210140077751713934)) (node (lf 105565532897460) (lf 819742001921966110) (lf 8781713125362212110384) (lf 105565532897460)) (node (lf 14832804045) (lf 123153759043680) (lf 14832804045) (lf 14832804045)) (node (lf 794689) (lf 138005084799056) (lf 794689) (lf 794689)))))) (node (node (node (node (node (lf 155653) (lf 3260675) (lf 1130533263338471512) (lf 155653)) (node (lf 4362346527) (lf 963877535526600768) (lf 792711605111881742) (lf 4362346527)) (node (lf 516157) (lf 864777998329970718) (lf 7969885253729721565240) (lf 516157)) (node (lf 6510338127) (lf 1130480481410842632) (lf 6510338127) (lf 6510338127))) (node (node (lf 2751668233) (lf 3473717) (lf 9002686722688942260232) (lf 2751668233)) (node (lf 57727649128457) (lf 86869874556952) (lf 9076870022348193775636) (lf 57727649128457)) (node (lf 106115624272048) (lf 117653516173352) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369543845) (lf 698140415144149006) (lf 15369543845) (lf 15369543845))) (node (node (lf 5436219405) (lf 3309929) (lf 9076870015751124008968) (lf 5436219405)) (node (lf 131404458762415) (lf 1080980466318344216) (lf 1107976775717404704) (lf 131404458762415)) (node (lf 990904631520952460) (lf 7527136368864564609070) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826438291503) (lf 96765278027808) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 31337759301653) (lf 107212853723164) (lf 972854491232206860) (lf 31337759301653)) (node (lf 134702591025301) (lf 918820091125661724) (lf 972867685371740196) (lf 134702591025301)) (node (lf 119311441649815) (lf 954868679756595264) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800691) (lf 138000521101360) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 1335443) (lf 3490065) (lf 1130537662861443182) (lf 1335443)) (node (lf 1400995) (lf 123156241842254) (lf 9076689875064563744782) (lf 1400995)) (node (lf 1466539) (lf 8855446048566051340318) (lf 8707908145663846449220) (lf 1466539)) (node (lf 6510288929) (lf 1130504670667014152) (lf 6510288929) (lf 6510288929))) (node (node (lf 5167751181) (lf 3227973) (lf 6789140484234552836104) (lf 5167751181)) (node (lf 59926403964965) (lf 918828887084204056) (lf 6789140491931134230550) (lf 59926403964965)) (node (lf 14295867589) (lf 123153758814248) (lf 14295867589) (lf 14295867589)) (node (lf 16577847527) (lf 972862741193359374) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013707411) (lf 3416479) (lf 9076464693983683182604) (lf 12013707411)) (node (lf 35737416622125) (lf 6715326497336932417564) (lf 1062957271447273504) (lf 35737416622125)) (node (lf 62128917192783) (lf 8855401021365870575662) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946257) (lf 135248185573408) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 48932092911641) (lf 94568939094056) (lf 8559955861018387841038) (lf 48932092911641)) (node (lf 93694038668630720082395158) (lf 963856090486456348) (lf 8781442903887011250214) (lf 93694038668630720082395158)) (node (lf 6510288981) (lf 1008918473160114252) (lf 6510288981) (lf 6510288981)) (node (lf 7986913385) (lf 138001057972280) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 11074084997) (lf 3522845) (lf 9076428662987640897544) (lf 11074084997)) (node (lf 30239724199943) (lf 123153758814243) (lf 738671705165398036) (lf 30239724199943)) (node (lf 8389107741) (lf 864786790262095912) (lf 9076897081329353392216) (lf 8389107741)) (node (lf 1876163) (lf 1130537656016338952) (lf 1876163) (lf 1876163))) (node (node (lf 2080497675) (lf 3408207) (lf 7305703361494888349704) (lf 2080497675)) (node (lf 103915728511141) (lf 95665967710232) (lf 8781442895090918227990) (lf 103915728511141)) (node (lf 13356277897) (lf 7896026213243641315372) (lf 13356277897) (lf 13356277897)) (node (lf 16040943819) (lf 1130504671472320532) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516339626117) (lf 95668450738200) (lf 1071933684510359564) (lf 99516339626117)) (node (lf 105564995961004) (lf 1008892084880736284) (lf 1108016358136594464) (lf 105564995961004)) (node (lf 46734814781461) (lf 963869282075787316) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129454063665) (lf 1071946881670430756) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1286173) (lf 10939777064) (lf 792711602964267022) (lf 1286173)) (node (lf 105015642742935) (lf 86869740421150) (lf 1071947978161913894) (lf 105015642742935)) (node (lf 1810643) (lf 1080980466318344270) (lf 1810643) (lf 1810643)) (node (lf 860217) (lf 1130531062973005892) (lf 860217) (lf 860217)))) (node (node (node (lf 2617434119) (lf 3408169) (lf 6493920521460625080328) (lf 2617434119)) (node (lf 22542605918217) (lf 819740897712504856) (lf 9002758786880050085908) (lf 22542605918217)) (node (lf 12953575607) (lf 963870381587218472) (lf 12953575607) (lf 12953575607)) (node (lf 7047258181) (lf 882790748511567884) (lf 7047258181) (lf 7047258181))) (node (node (lf 783713206178758790) (lf 3391835) (lf 882780299124572168) (lf 783713206178758790)) (node (lf 26941189349415) (lf 1008911876090232856) (lf 792723697592205344) (lf 26941189349415)) (node (lf 13758980235) (lf 8855392013067104190508) (lf 13758980235) (lf 13758980235)) (node (lf 132507057823917) (lf 792718756635082774) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 84023517438318590189256710) (lf 89620666974236) (lf 792710505600253964) (lf 84023517438318590189256710)) (node (lf 64324987297813) (lf 7084360458003596869660) (lf 8707655926492527198244) (lf 64324987297813)) (node (lf 9003002018649834406036) (lf 954863182198456374) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880275) (lf 1130531060959739942) (lf 16577880275) (lf 16577880275))) (node (node (lf 34636696838159) (lf 1080971124630487086) (lf 738668409583337486) (lf 34636696838159)) (node (lf 3825655833) (lf 7084360459103108497438) (lf 972874282441506864) (lf 3825655833)) (node (lf 8389402717) (lf 1008922873085821012) (lf 8389402717) (lf 8389402717)) (node (lf 1040481) (lf 1130534361642156102) (lf 1040481) (lf 1040481))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1130538760896692312) (lf 1106053)) (node (lf 53328528777241) (lf 107215269625920) (lf 9002803819577788989454) (lf 53328528777241)) (node (lf 516139) (lf 918821193724297246) (lf 972878680488017976) (lf 516139)) (node (lf 8523604055) (lf 1130484879457419272) (lf 8523604055) (lf 8523604055))) (node (node (lf 1006739467) (lf 3424567) (lf 792708304429383688) (lf 1006739467)) (node (lf 89464347826477860678565896) (lf 100059182333976) (lf 792716001010778134) (lf 89464347826477860678565896)) (node (lf 614467) (lf 8456355880) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 1130493675953225742) (lf 7047274567) (lf 7047274567))) (node (node (lf 5436219425) (lf 3309933) (lf 6051171644292049518604) (lf 5436219425)) (node (lf 131403384971407) (lf 1080981565829988376) (lf 972874282441244704) (lf 131403384971407)) (node (lf 1062970472097415308) (lf 8855301942174068244526) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 110620845065368920025317422) (lf 138001863180320) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 48930482233367) (lf 878297595452440606) (lf 1098955282677628940) (lf 48930482233367)) (node (lf 6936804533563976614036) (lf 8855355975473992138780) (lf 1098968476817162276) (lf 6936804533563976614036)) (node (lf 8191327264458147414166) (lf 105561572622400) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986667575) (lf 1130531061630828592) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 872488965) (lf 3195157) (lf 5239505895649074839560) (lf 872488965)) (node (lf 88255274378863047984037892) (lf 13087260750) (lf 1107963581578215438) (lf 88255274378863047984037892)) (node (lf 2056363) (lf 1080950780444147742) (lf 1098997064119550032) (lf 2056363)) (node (lf 123709958095064) (lf 1130512367248523272) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 112711552835723) (lf 3162439) (lf 8707601867903835865096) (lf 112711552835723)) (node (lf 59927477723173) (lf 1080958476085461016) (lf 9076536757075279380502) (lf 59927477723173)) (node (lf 8412670172895966150788) (lf 7084333445201925619756) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 1130533258372415502) (lf 16577781927) (lf 16577781927))) (node (node (lf 1220629) (lf 3539325) (lf 675616915288408076) (lf 1220629)) (node (lf 4362477615) (lf 7895918118056491204636) (lf 1071965570347876384) (lf 4362477615)) (node (lf 7583965261) (lf 1008901982499110958) (lf 7583965261) (lf 7583965261)) (node (lf 62129856913457) (lf 792723704772952100) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 84628054252200188107210772) (lf 98966985670696) (lf 6124994650483552600078) (lf 84628054252200188107210772)) (node (lf 101717107957927) (lf 1080949680798302236) (lf 828753596270444582) (lf 101717107957927)) (node (lf 12691792317210438565912) (lf 8265096220299510841420) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 974937) (lf 1130531062167699512) (lf 974937) (lf 974937)))) (node (node (node (lf 13221601413) (lf 3473695) (lf 6051171642093026263048) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 131952335093872) (lf 81369229426708) (lf 88859811120685952352403462)) (node (lf 12685058221) (lf 1008901980485435432) (lf 12685058221) (lf 12685058221)) (node (lf 1892547) (lf 1130481581190922252) (lf 1892547) (lf 1892547))) (node (node (lf 5301985295) (lf 3211601) (lf 8707655911099364409352) (lf 5301985295)) (node (lf 130304812916909) (lf 1008905279020367896) (lf 7969822184643240591382) (lf 130304812916909)) (node (lf 15638143173) (lf 8265006130714777223212) (lf 15638143173) (lf 15638143173)) (node (lf 68727060930667) (lf 137998642053140) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 954848892909928580) (lf 112163272884248) (lf 6789140486433576091660) (lf 954848892909928580)) (node (lf 3691421747) (lf 6420241642551826022428) (lf 7305658340891777351716) (lf 3691421747)) (node (lf 51132995510293) (lf 8265096207105371308084) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192074417) (lf 1130500274633703462) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 85837127663781805736280084) (lf 864785697394393132) (lf 78070694543374) (lf 85837127663781805736280084)) (node (lf 9076653869361651925158) (lf 8264916051025648255006) (lf 7231952435987167510576) (lf 9076653869361651925158)) (node (lf 1827027) (lf 1080981565829988430) (lf 1827027) (lf 1827027)) (node (lf 1040507) (lf 1098986071620747332) (lf 1040507) (lf 1040507)))) (node (node (node (lf 10134560903) (lf 3391789) (lf 8559955857719852957704) (lf 10134560903)) (node (lf 57727649128487) (lf 1008892084880637976) (lf 9002803822876323872788) (lf 57727649128487)) (node (lf 12819292319) (lf 954868679756480552) (lf 12819292319) (lf 12819292319)) (node (lf 7315693605) (lf 137998105182220) (lf 7315693605) (lf 7315693605))) (node (node (lf 5435940877) (lf 3318163) (lf 972852292208951304) (lf 5435940877)) (node (lf 61027123585063) (lf 112155421147160) (lf 90165322481696) (lf 61027123585063)) (node (lf 59929625501773) (lf 963864886713696300) (lf 59929625501773) (lf 59929625501773)) (node (lf 1080994218402152620) (lf 972862741730230294) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 118209782145171) (lf 864780749122306076) (lf 9076590794773249785868) (lf 118209782145171)) (node (lf 93091568007182266614972436) (lf 810733703155580956) (lf 7305739405685070168100) (lf 93091568007182266614972436)) (node (lf 1761367) (lf 100063880265782) (lf 1761367) (lf 1761367)) (node (lf 8389566579) (lf 1130534359494672422) (lf 8389566579) (lf 8389566579))) (node (node (lf 86441664369572614550798350) (lf 864790095440904244) (lf 8781388847497343172622) (lf 86441664369572614550798350)) (node (lf 3825639465) (lf 810734802801426462) (lf 1098975073886928944) (lf 3825639465)) (node (lf 6241820701) (lf 1008923972597448790) (lf 6241820701) (lf 6241820701)) (node (lf 1024113) (lf 138003205521488) (lf 1024113) (lf 1024113))))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 1099005862830047336) (lf 1597573)) (node (lf 6509830169) (lf 112155421147171) (lf 828740402130911246) (lf 6509830169)) (node (lf 1548467) (lf 1080950779504345118) (lf 1098979471933440056) (lf 1548467)) (node (lf 8523603999) (lf 137997836353544) (lf 8523603999) (lf 8523603999))) (node (node (lf 13624254603) (lf 3473723) (lf 972852292208558088) (lf 13624254603)) (node (lf 11611234443) (lf 123151745089560) (lf 82468741054486) (lf 11611234443)) (node (lf 1663171) (lf 116556554731560) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 1130500273023090702) (lf 7449927719) (lf 7449927719))) (node (node (lf 10035389090458612383756) (lf 3285391) (lf 639588118269378572) (lf 10035389090458612383756)) (node (lf 7010555477762724118670) (lf 123153624596504) (lf 1107982273275625504) (lf 7010555477762724118670)) (node (lf 61028331806735) (lf 954858784151945262) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080995317913796782) (lf 138003205521440) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 18143619751945) (lf 107212987547678) (lf 8707908114877520871436) (lf 18143619751945)) (node (lf 9002857884217955877012) (lf 1080949679992717340) (lf 8781695104366632828964) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 963875881829974080) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805995245751) (lf 1130534360165761072) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1409392645) (lf 3408153) (lf 6124949611188743929864) (lf 1409392645)) (node (lf 125906229502117) (lf 116561319788628) (lf 9076861011850404134926) (lf 125906229502117)) (node (lf 4362575925) (lf 864785690750451752) (lf 1108013059601662032) (lf 4362575925)) (node (lf 843877) (lf 1130522262853320712) (lf 843877) (lf 843877))) (node (node (lf 112711552966797) (lf 3293511) (lf 6789149491433807593480) (lf 112711552966797)) (node (lf 90673421184014633310388236) (lf 819750793317302296) (lf 8560036930209727168534) (lf 90673421184014633310388236)) (node (lf 12027736546106338197510) (lf 783720901484331052) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584161833) (lf 1130537656418992142) (lf 7584161833) (lf 7584161833))) (node (node (lf 46732801187861) (lf 3473791) (lf 747674506507845644) (lf 46732801187861)) (node (lf 7583703085) (lf 711654511487467548) (lf 130849266335776) (lf 7583703085)) (node (lf 5704933395) (lf 7822284277342989189172) (lf 5704933395) (lf 5704933395)) (node (lf 7584194665) (lf 891802896575283236) (lf 7584194665) (lf 7584194665))) (node (node (lf 237595) (lf 112161125400616) (lf 675618014800035854) (lf 237595)) (node (lf 105015777091735) (lf 783713199668396062) (lf 882796791798988838) (lf 105015777091735)) (node (lf 15101272277) (lf 963882478765523020) (lf 15101272277) (lf 15101272277)) (node (lf 7986683961) (lf 1130537659237564472) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 1105927) (lf 3195173) (lf 639585919246123016) (lf 1105927)) (node (lf 127005875298439) (lf 10939777148) (lf 1098959680723746836) (lf 127005875298439)) (node (lf 4362592311) (lf 864790088797028392) (lf 4362592311) (lf 4362592311)) (node (lf 1925283) (lf 137998104789004) (lf 1925283) (lf 1925283))) (node (node (lf 43433863667727) (lf 3539285) (lf 7305739390291907379208) (lf 43433863667727)) (node (lf 130303739076749) (lf 864791188308672536) (lf 972859988790345750) (lf 130303739076749)) (node (lf 127557845958852) (lf 918828887218683948) (lf 127557845958852) (lf 127557845958852)) (node (lf 68726792429613) (lf 1130533258775068692) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 954862087519248516) (lf 10939760664) (lf 8707601870102859120652) (lf 954862087519248516)) (node (lf 12148170899) (lf 774704906270769180) (lf 9002758795676143108132) (lf 12148170899)) (node (lf 102762974726248130400632852) (lf 1008905280899776564) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507124990128) (lf 1130511269750145062) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 121506572181645) (lf 1008900885470511148) (lf 1071934784021987342) (lf 121506572181645)) (node (lf 9076653868811560468630) (lf 7084333437505344225310) (lf 8707691961886615994416) (lf 9076653868811560468630)) (node (lf 1728715) (lf 123153758814286) (lf 1728715) (lf 1728715)) (node (lf 114852565098911132447113276) (lf 108862053679174) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11208351879) (lf 3359023) (lf 675614713043927048) (lf 11208351879)) (node (lf 31339370061861) (lf 774706000279355416) (lf 8560117993903508357140) (lf 31339370061861)) (node (lf 4362543153) (lf 105561572507688) (lf 4362543153) (lf 4362543153)) (node (lf 16443580645) (lf 1062934733606715404) (lf 16443580645) (lf 16443580645))) (node (node (lf 3288604687) (lf 3490145) (lf 1098953083654373384) (lf 3288604687)) (node (lf 91277957943850287122137102) (lf 116553870327832) (lf 1071946878649925664) (lf 91277957943850287122137102)) (node (lf 100344827939109294114947084) (lf 7084360467899201519662) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080994217999302828) (lf 1130537656955863062) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 819742003734659206) (lf 963856087935901724) (lf 8560117989505461846028) (lf 819742003734659206)) (node (lf 134702591025331) (lf 8264961085922410414108) (lf 8707691955289546227748) (lf 134702591025331)) (node (lf 65426781003799) (lf 963870384137617462) (lf 65426781003799) (lf 65426781003799)) (node (lf 7852433461) (lf 1130538757541249062) (lf 7852433461) (lf 7852433461))) (node (node (lf 855771350710796430) (lf 100066497888310) (lf 6789149494732342476814) (lf 855771350710796430)) (node (lf 4362543129) (lf 7896026205547059920926) (lf 9076770958549554233392) (lf 4362543129)) (node (lf 15101305045) (lf 117656200904790) (lf 15101305045) (lf 15101305045)) (node (lf 8389402689) (lf 138004547862608) (lf 8389402689) (lf 8389402689))))) (node (node (node (node (lf 1597575) (lf 3375377) (lf 1071986464089030764) (lf 1597575)) (node (lf 352291) (lf 112163273277516) (lf 9002839848374808018958) (lf 352291)) (node (lf 1564851) (lf 954849990877544478) (lf 9076770962947600744504) (lf 1564851)) (node (lf 1843297) (lf 1130494775062216712) (lf 1843297) (lf 1843297))) (node (node (lf 1155085) (lf 3408193) (lf 1098953083653980168) (lf 1155085)) (node (lf 8633859947400709554314) (lf 783720896249823256) (lf 1098960780235374614) (lf 8633859947400709554314)) (node (lf 11953868503918561476612) (lf 117656066375720) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040927463) (lf 891797947900542990) (lf 16040927463) (lf 16040927463))) (node (node (lf 1543675923) (lf 3309943) (lf 6493920523659648335884) (lf 1543675923)) (node (lf 8781505959783715618958) (lf 8456732696) (lf 1044936275599491104) (lf 8781505959783715618958)) (node (lf 100949364644900102929465358) (lf 95665833754670) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131407344877742) (lf 138004682096672) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 48929945329673) (lf 86869740642334) (lf 666610812324053006) (lf 48929945329673)) (node (lf 31339772698647) (lf 8265096193911231774748) (lf 7305703377987562766374) (lf 31339772698647)) (node (lf 48934106603545) (lf 1080969472141819968) (lf 48934106603545) (lf 48934106603545)) (node (lf 1112522164304265398) (lf 1130538758212337712) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630683653) (lf 3391773) (lf 630578719991365640) (lf 4630683653)) (node (lf 1026919682161262724) (lf 117656200593443) (lf 6789077440436839301140) (lf 1026919682161262724)) (node (lf 4094074909) (lf 1008900880973791272) (lf 1108019656671526992) (lf 4094074909)) (node (lf 106994141370981130044981282) (lf 1130533257969762312) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 918828892453707914) (lf 3457357) (lf 9002758780282980319240) (lf 918828892453707914)) (node (lf 97318390292621) (lf 954858784151683096) (lf 7305703369191469744150) (lf 97318390292621)) (node (lf 15503777927) (lf 7896017206044386557996) (lf 15503777927) (lf 15503777927)) (node (lf 131957033582820) (lf 738675560972320788) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 83418980840614172431630340) (lf 107212852920344) (lf 891789696731185164) (lf 83418980840614172431630340)) (node (lf 106114751783085) (lf 864776894657396764) (lf 1108004263508508704) (lf 106114751783085)) (node (lf 14430134419) (lf 7822338320538517733428) (lf 14430134419) (lf 14430134419)) (node (lf 7584194609) (lf 972867689868099620) (lf 7584194609) (lf 7584194609))) (node (node (lf 1286299) (lf 131952334995496) (lf 9002686725987477143566) (lf 1286299)) (node (lf 135802102669463) (lf 86866653413406) (lf 891803991053746214) (lf 135802102669463)) (node (lf 778315) (lf 1080976069077368908) (lf 778315) (lf 778315)) (node (lf 7852597337) (lf 107762542051396) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 4764803079) (lf 3211559) (lf 9002650693891923230728) (lf 4764803079)) (node (lf 1035927981061849222) (lf 85764591550488) (lf 738671708118220820) (lf 1035927981061849222)) (node (lf 8523341879) (lf 98964368425000) (lf 8523341879) (lf 8523341879)) (node (lf 8929278100447367282850) (lf 792718755963994124) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 86871016292486) (lf 3490135) (lf 8707691939896383438856) (lf 86871016292486)) (node (lf 8707709976289488486540) (lf 1080963973643681816) (lf 8781695096670051434518) (lf 8707709976289488486540)) (node (lf 127557845958792) (lf 918828890305691692) (lf 127557845958792) (lf 127557845958792)) (node (lf 132507057873101) (lf 1130538756333289492) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 47832447000599) (lf 8456265752) (lf 747674509326467084) (lf 47832447000599)) (node (lf 8929043885775664726162) (lf 8264925057125391384604) (lf 7305703376888051138596) (lf 8929043885775664726162)) (node (lf 134704738771093) (lf 98964503232564) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986913395) (lf 137999850012710) (lf 7986913395) (lf 7986913395))) (node (node (lf 990895282651873420) (lf 107214061289518) (lf 6493992582353198022670) (lf 990895282651873420)) (node (lf 3825655861) (lf 8264925058224903012382) (lf 891809488611885104) (lf 3825655861)) (node (lf 1663131) (lf 8265105231896812109908) (lf 1663131) (lf 1663131)) (node (lf 8523849841) (lf 1130531063107223622) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 13356032135) (lf 3506479) (lf 675614716265152520) (lf 13356032135)) (node (lf 57728185999397) (lf 86866653331480) (lf 8707836061681529323540) (lf 57728185999397)) (node (lf 869299194305118384) (lf 1008918473160097832) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906676933) (lf 1130537656284774412) (lf 15906676933) (lf 15906676933))) (node (node (lf 3288440841) (lf 3195235) (lf 8707908112678497615880) (lf 3288440841)) (node (lf 105015240155303) (lf 8322138136) (lf 828753594659684384) (lf 105015240155303)) (node (lf 121509793800333) (lf 819750794927980590) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574767) (lf 91269867290656) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 963870386419851398) (lf 85770229014556) (lf 8560172032700990390284) (lf 963870386419851398)) (node (lf 103916265447573) (lf 8265006121918684200988) (lf 8707745998485074772004) (lf 103916265447573)) (node (lf 103367511432038939215052822) (lf 1080963974583681078) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 134706416484532) (lf 1130511270421233712) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 18144022470681) (lf 918841539252813888) (lf 8781397854696597929998) (lf 18144022470681)) (node (lf 105565532897460) (lf 819742002056183838) (lf 9076870037741356564528) (lf 105565532897460)) (node (lf 14832803997) (lf 131949852065904) (lf 14832803997) (lf 14832803997)) (node (lf 3162371) (lf 135250333057104) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 286725) (lf 3293443) (lf 1071975468972752984) (lf 286725)) (node (lf 6509830175) (lf 1008911876090257472) (lf 7969786151448175050766) (lf 6509830175)) (node (lf 499763) (lf 918821190637289502) (lf 8560181064089500958776) (lf 499763)) (node (lf 8523620447) (lf 698136016694919176) (lf 8523620447) (lf 8523620447))) (node (node (lf 9740061028098481635332) (lf 3522869) (lf 9076473698983914684424) (lf 9740061028098481635332)) (node (lf 57728185999369) (lf 94560953106456) (lf 9076897043945958047764) (lf 57728185999369)) (node (lf 106115490054320) (lf 123151745400872) (lf 106115490054320) (lf 106115490054320)) (node (lf 1892455) (lf 85221680873486) (lf 1892455) (lf 1892455))) (node (node (lf 3288604681) (lf 3342697) (lf 9076897037348888281096) (lf 3288604681)) (node (lf 131403519221903) (lf 116556554731544) (lf 828759092217905184) (lf 131403519221903)) (node (lf 1062962225558880396) (lf 864786791201767470) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69826438094895) (lf 138000520839200) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 48929945346069) (lf 89620801191966) (lf 1044912086343876620) (lf 48929945346069)) (node (lf 103915996881045) (lf 7822338307344378200092) (lf 1044925280483409956) (lf 103915996881045)) (node (lf 135804250415255) (lf 1008911876090347584) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986896983) (lf 972874286937866288) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 1597587) (lf 3522833) (lf 1108016360619688046) (lf 1597587)) (node (lf 1466531) (lf 131948912164899) (lf 972855590743834638) (lf 1466531)) (node (lf 1466523) (lf 1008893186271871006) (lf 972886377069412422) (lf 1466523)) (node (lf 106389051217826615441096736) (lf 882790748243132424) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 42334217805837) (lf 3260741) (lf 7305649318299359805448) (lf 42334217805837)) (node (lf 26941055082509) (lf 94563234840600) (lf 738672807629848598) (lf 26941055082509)) (node (lf 15369609413) (lf 131949717749800) (lf 15369609413) (lf 15369609413)) (node (lf 16040911047) (lf 1044920335231418382) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013723795) (lf 3441021) (lf 675616912067182604) (lf 12013723795)) (node (lf 3288719405) (lf 7084261378811794538524) (lf 1107993268392067104) (lf 3288719405)) (node (lf 6510223439) (lf 963865986091106350) (lf 6510223439) (lf 6510223439)) (node (lf 62129856946225) (lf 138005219033120) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 48932092846089) (lf 107213926793256) (lf 9002677718788222386190) (lf 48932092846089)) (node (lf 93696104730989123407855638) (lf 963856090620674076) (lf 9002803832771928522790) (lf 93696104730989123407855638)) (node (lf 53332287332377) (lf 1080976068271784012) (lf 53332287332377) (lf 53332287332377)) (node (lf 7986913369) (lf 972878684984377400) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 13221568645) (lf 3359007) (lf 5460875831733246869512) (lf 13221568645)) (node (lf 88858040197222780681601030) (lf 123156242088032) (lf 792714901499150356) (lf 88858040197222780681601030)) (node (lf 12953559221) (lf 918829986595848232) (lf 8781713156148537688168) (lf 12953559221)) (node (lf 1876131) (lf 1107970729612066824) (lf 1876131) (lf 1876131))) (node (node (lf 3154239499) (lf 3457359) (lf 792708306576998408) (lf 3154239499)) (node (lf 97318390243469) (lf 819754091852234776) (lf 9076590800270807924758) (lf 97318390243469)) (node (lf 15638143175) (lf 8264961094718503436332) (lf 15638143175) (lf 15638143175)) (node (lf 16040943787) (lf 1130511268542185492) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108525670533) (lf 98966985670680) (lf 1098955282677235724) (lf 117108525670533)) (node (lf 131953275027628) (lf 1080949679992406044) (lf 1108019656671526944) (lf 131953275027628)) (node (lf 64327403610181) (lf 1008905279020580916) (lf 64327403610181) (lf 64327403610181)) (node (lf 7583965233) (lf 1098968479434702884) (lf 7583965233) (lf 7583965233))) (node (node (lf 18143888187405) (lf 13087260712) (lf 828740400520101902) (lf 18143888187405)) (node (lf 135802505322663) (lf 86869874638878) (lf 1107976775717748774) (lf 135802505322663)) (node (lf 1810635) (lf 116556554731598) (lf 1810635) (lf 1810635)) (node (lf 729145) (lf 1062957274601717828) (lf 729145) (lf 729145)))) (node (node (node (lf 4764917767) (lf 3424553) (lf 6789068426640514777096) (lf 4764917767)) (node (lf 57727112241189) (lf 864776894657298456) (lf 6789194534027151147028) (lf 57727112241189)) (node (lf 12953575599) (lf 100064014286888) (lf 12953575599) (lf 12953575599)) (node (lf 7047258149) (lf 1130511268005314572) (lf 7047258149) (lf 7047258149))) (node (node (lf 1006739465) (lf 3440987) (lf 8707745983091911983112) (lf 1006739465)) (node (lf 26941189316623) (lf 1080969471201902616) (lf 828752495148040224) (lf 26941189316623)) (node (lf 1679437) (lf 954857687324721196) (lf 1679437) (lf 1679437)) (node (lf 132507057627309) (lf 882790749182656534) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 84023517546404981246148614) (lf 107212853018652) (lf 7969786150348663422988) (lf 84023517546404981246148614)) (node (lf 93089501971846011145191444) (lf 7527082315773431414812) (lf 8781442902787499622436) (lf 93089501971846011145191444)) (node (lf 9002984002601856041108) (lf 963870381587415094) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880243) (lf 1062940781927301158) (lf 16577880243) (lf 16577880243))) (node (node (lf 86440483642843358226989070) (lf 95668451377198) (lf 7969732108252646506510) (lf 86440483642843358226989070)) (node (lf 35737953542169) (lf 7822230222052832739358) (lf 1044931877553176624) (lf 35737953542169)) (node (lf 6510321693) (lf 1008922873220038740) (lf 6510321693) (lf 6510321693)) (node (lf 1040449) (lf 1130537660177088582) (lf 1040449) (lf 1040449))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1062977065811017832) (lf 1138821)) (node (lf 4362346525) (lf 105564056043584) (lf 9076590795872761413646) (lf 4362346525)) (node (lf 417835) (lf 918821193858514974) (lf 1044936275599687736) (lf 417835)) (node (lf 6376054815) (lf 698140414741495816) (lf 6376054815) (lf 6376054815))) (node (node (lf 80396297311661228071944203) (lf 3506487) (lf 828737101985218568) (lf 80396297311661228071944203)) (node (lf 1400875) (lf 105557411561496) (lf 828744798566613014) (lf 1400875)) (node (lf 680003) (lf 963886874261880872) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 747682759824424974) (lf 7047274535) (lf 7047274535))) (node (node (lf 10035244966473235529736) (lf 3342701) (lf 6493893502061884063756) (lf 10035244966473235529736)) (node (lf 105015105872015) (lf 117656066375704) (lf 1044931877552914464) (lf 105015105872015)) (node (lf 61028331806795) (lf 864786794288775214) (lf 61028331806795) (lf 61028331806795)) (node (lf 132507192090799) (lf 108862053597216) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 31337759301641) (lf 819744752982736926) (lf 1107962482066587660) (lf 31337759301641)) (node (lf 9002857885867424759972) (lf 918820094212669468) (lf 1107975676206120996) (lf 9002857885867424759972)) (node (lf 9076798002144061571222) (lf 954868682440998976) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975260727) (lf 1062946279485440048) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1409359877) (lf 3277077) (lf 5460866824533992112136) (lf 1409359877)) (node (lf 88255274414891845003001860) (lf 963886874261880867) (lf 8560262105793049591822) (lf 88255274414891845003001860)) (node (lf 2056347) (lf 86869875327006) (lf 1108004263508508752) (lf 2056347)) (node (lf 15101313244) (lf 85221278613512) (lf 15101313244) (lf 15101313244))) (node (node (lf 95118293049477) (lf 3211591) (lf 9002749773083725561864) (lf 95118293049477)) (node (lf 59926403915789) (lf 94566321848344) (lf 6494001593950499291158) (lf 59926403915789)) (node (lf 1630279) (lf 7527055302971760164908) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 1071941932995690510) (lf 15503777959) (lf 15503777959))) (node (node (lf 29139004497941) (lf 3383707) (lf 8559964867118130970636) (lf 29139004497941)) (node (lf 7583703087) (lf 8264852999531353325596) (lf 1107994367903711264) (lf 7583703087)) (node (lf 7584096337) (lf 95665968349230) (lf 7584096337) (lf 7584096337)) (node (lf 7584211025) (lf 1130500274499485732) (lf 7584211025) (lf 7584211025))) (node (node (lf 84628054252200188107210760) (lf 100066497314856) (lf 6493929531958414721038) (lf 84628054252200188107210760)) (node (lf 101717107957911) (lf 1080949680932519964) (lf 7969822193439333613606) (lf 101717107957911)) (node (lf 123709622509781) (lf 8855392030659290234956) (lf 123709622509781) (lf 123709622509781)) (node (lf 974905) (lf 1130533261190987832) (lf 974905) (lf 974905)))) (node (node (node (lf 11074183301) (lf 3490079) (lf 6124958618387998687240) (lf 11074183301)) (node (lf 100617059360903) (lf 131954482577520) (lf 972858889278324756) (lf 100617059360903)) (node (lf 12685058205) (lf 1080959575597105192) (lf 12685058205) (lf 12685058205)) (node (lf 1892515) (lf 698139315498287116) (lf 1892515) (lf 1892515))) (node (node (lf 25840603750411) (lf 3244369) (lf 8781442887394336833544) (lf 25840603750411)) (node (lf 130304007577741) (lf 1080962874132037656) (lf 8560117995003019984918) (lf 130304007577741)) (node (lf 14564237449) (lf 8855301941074556616748) (lf 14564237449) (lf 14564237449)) (node (lf 68727060930637) (lf 1130522263658627092) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 954862087519248530) (lf 116553870237720) (lf 7231862344203410636812) (lf 954862087519248530)) (node (lf 3691405331) (lf 7527046286976412385308) (lf 747687703466000420) (lf 3691405331)) (node (lf 64327135043605) (lf 954862085371232308) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856689) (lf 828753601303609382) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 85837127663781805736280076) (lf 918841537910636588) (lf 972855590743441422) (lf 85837127663781805736280076)) (node (lf 9076653869361651925142) (lf 8855211861385427648542) (lf 828759093828583472) (lf 9076653869361651925142)) (node (lf 1827019) (lf 117656066375758) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 1130537660042870852) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11208302727) (lf 3440941) (lf 8781316786604770230280) (lf 11208302727)) (node (lf 31338833174537) (lf 1080949679992307736) (lf 9076590799171296296980) (lf 31338833174537)) (node (lf 12819226783) (lf 1008911876090232872) (lf 12819226783) (lf 12819226783)) (node (lf 7852564549) (lf 972862741059141644) (lf 7852564549) (lf 7852564549))) (node (node (lf 2214715401) (lf 3375457) (lf 1044909887320621064) (lf 2214715401)) (node (lf 61026049777679) (lf 1080976068271767576) (lf 972867685371379744) (lf 61026049777679)) (node (lf 59928820162573) (lf 1008900882853265452) (lf 59928820162573) (lf 59928820162573)) (node (lf 8855504637150434525356) (lf 1044920335768289302) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 100615985488007) (lf 864776894858919964) (lf 7231952416195958210572) (lf 100615985488007)) (node (lf 93091568025198314593222676) (lf 810733703289798684) (lf 828752496758816804) (lf 93091568025198314593222676)) (node (lf 65426915254343) (lf 100064014483510) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727329415253) (lf 1098969578946330662) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 86441664369572064459407374) (lf 1008905283517022260) (lf 9002749776382260445198) (lf 86441664369572064459407374)) (node (lf 3825639449) (lf 7084369466302363254814) (lf 1107982273275887664) (lf 3825639449)) (node (lf 8389369933) (lf 1008923972731666518) (lf 8389369933) (lf 8389369933)) (node (lf 1024097) (lf 127553751547984) (lf 1024097) (lf 1024097))))) (node (node (node (node (lf 1138823) (lf 3293449) (lf 1130537662458789992) (lf 1138823)) (node (lf 6510092321) (lf 112163272900684) (lf 7969822180245194080270) (lf 6510092321)) (node (lf 1548459) (lf 86869740732446) (lf 1107986671322398776) (lf 1548459)) (node (lf 15101321431) (lf 738675560167014408) (lf 15101321431) (lf 15101321431))) (node (node (lf 11476787339) (lf 3506491) (lf 1044909887320227848) (lf 11476787339)) (node (lf 15772000427) (lf 131948911853592) (lf 972859988789952534) (lf 15772000427)) (node (lf 1728707) (lf 116556688949288) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 1130504671069667342) (lf 7986798663) (lf 7986798663))) (node (node (lf 10035389090458612383752) (lf 3309935) (lf 7969633027961332547596) (lf 10035389090458612383752)) (node (lf 8781505959783715651750) (lf 123153758814232) (lf 891813885987192864) (lf 8781505959783715651750)) (node (lf 61028197556295) (lf 963865983540903982) (lf 61028197556295) (lf 61028197556295)) (node (lf 1080995317913796782) (lf 127553751547936) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 31338296188949) (lf 963857187447529502) (lf 9076842996352382992396) (lf 31338296188949)) (node (lf 9002857885867424645268) (lf 85770229104668) (lf 9003056033251550101540) (lf 9002857885867424645268)) (node (lf 1777753) (lf 1008911877969543232) (lf 1777753) (lf 1777753)) (node (lf 135805928259798) (lf 1098975076504469552) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 2483134469) (lf 3424537) (lf 6493884492663606050824) (lf 2483134469)) (node (lf 810742502000967812) (lf 116556688949315) (lf 9076870019049658892302) (lf 810742502000967812)) (node (lf 4362575917) (lf 918828887084204072) (lf 1071986461069115472) (lf 4362575917)) (node (lf 827427) (lf 1044920334828765192) (lf 827427) (lf 827427))) (node (node (lf 774704907278172292) (lf 3342663) (lf 7305658325498614562824) (lf 774704907278172292)) (node (lf 90673421238059478307651596) (lf 864786790262095896) (lf 8781397859094644441110) (lf 90673421238059478307651596)) (node (lf 12027736550504384708614) (lf 783720901618548780) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282160193960349040680) (lf 1130538755930636302) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 83417800140907063963435012) (lf 3506559) (lf 792710503452639244) (lf 83417800140907063963435012)) (node (lf 4362477609) (lf 774704900767809564) (lf 135247849717792) (lf 4362477609)) (node (lf 14430150867) (lf 8265006135112823734324) (lf 14430150867) (lf 14430150867)) (node (lf 62129722695761) (lf 1130512369127571492) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 253979) (lf 112163272884264) (lf 7969669057857863204878) (lf 253979)) (node (lf 135802505339063) (lf 810734797835272222) (lf 8560172046994641551398) (lf 135802505339063)) (node (lf 123159866687700) (lf 963882478899740748) (lf 123159866687700) (lf 123159866687700)) (node (lf 958569) (lf 1130538758749208632) (lf 958569) (lf 958569)))) (node (node (node (lf 1006706695) (lf 3309861) (lf 7969633025762309292040) (lf 1006706695)) (node (lf 819750800901554310) (lf 8456732739) (lf 1107966880112705556) (lf 819750800901554310)) (node (lf 4362592303) (lf 918833285130780712) (lf 4362592303) (lf 4362592303)) (node (lf 1990851) (lf 738675560435449868) (lf 1990851) (lf 1990851))) (node (node (lf 96217938911371) (lf 3359063) (lf 828737103596027912) (lf 96217938911371)) (node (lf 6936768500368374268044) (lf 100060793061400) (lf 1044917583902015510) (lf 6936768500368374268044)) (node (lf 118760544960648) (lf 7822338316140471222316) (lf 118760544960648) (lf 118760544960648)) (node (lf 68726792233005) (lf 1130534358286712852) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1237015) (lf 8322048024) (lf 8781388846397831544844) (lf 1237015)) (node (lf 16308936883) (lf 7084333436405832597532) (lf 9076545771971115532324) (lf 16308936883)) (node (lf 134705007239381) (lf 1008905281033994292) (lf 134705007239381) (lf 134705007239381)) (node (lf 132507124957360) (lf 891803996086911014) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 846763051944411276) (lf 94568939749420) (lf 1098956382188863502) (lf 846763051944411276)) (node (lf 1515577) (lf 7527055295275178770462) (lf 9002839867066505691184) (lf 1515577)) (node (lf 2056403) (lf 131949717749838) (lf 2056403) (lf 2056403)) (node (lf 8523800687) (lf 138001997496390) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 13355835527) (lf 3408175) (lf 6124994647185017716744) (lf 13355835527)) (node (lf 26940786647049) (lf 783713199668314136) (lf 9002839851673342902292) (lf 26940786647049)) (node (lf 96716463925156082222497824) (lf 112155421147176) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15638241477) (lf 1130533258238197772) (lf 15638241477) (lf 15638241477))) (node (node (lf 5436088335) (lf 3514795) (lf 1107960283043332104) (lf 5436088335)) (node (lf 97318524510375) (lf 117653516173336) (lf 1098968476816801824) (lf 97318524510375)) (node (lf 130305886871749) (lf 7896017207143898185774) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 1107970730551590934) (lf 1957999) (lf 1957999))) (node (node (lf 963857191810515078) (lf 963877533110681628) (lf 8707691942095406694412) (lf 963857191810515078)) (node (lf 99517816152213) (lf 819740902544556060) (lf 8781478931584518651940) (lf 99517816152213)) (node (lf 65426780905495) (lf 963870384271835190) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329169461) (lf 828759098861748272) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 999903581552459926) (lf 100066497904694) (lf 7305658328797149446158) (lf 999903581552459926)) (node (lf 3825541145) (lf 8264961087021922041886) (lf 8707908134668730171440) (lf 3825541145)) (node (lf 15101305037) (lf 1080987064193646688) (lf 15101305037) (lf 15101305037)) (node (lf 925793) (lf 130852286480464) (lf 925793) (lf 925793))))) (node (node (node (node (lf 1204363) (lf 3408145) (lf 1130534364192292972) (lf 1204363)) (node (lf 417827) (lf 112163273293900) (lf 9076626824669780443150) (lf 417827)) (node (lf 1564843) (lf 8855401012569777553438) (lf 8781695115361749106744) (lf 1564843)) (node (lf 6510321745) (lf 792718755695558664) (lf 6510321745) (lf 6510321745))) (node (node (lf 42333143932939) (lf 3547567) (lf 1107960283042938888) (lf 42333143932939)) (node (lf 1417261) (lf 810742494416699416) (lf 1107967979624333334) (lf 1417261)) (node (lf 11953940561512599404548) (lf 117656200593448) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577798375) (lf 1130512367651176462) (lf 16577798375) (lf 16577798375))) (node (node (lf 3422740499) (lf 3449251) (lf 666609716033650700) (lf 3422740499)) (node (lf 8781505959233624260750) (lf 711654505716105244) (lf 1098979471933243424) (lf 8781505959233624260750)) (node (lf 53331750412365) (lf 95665967972398) (lf 53331750412365) (lf 53331750412365)) (node (lf 1974385) (lf 138005084799008) (lf 1974385) (lf 1974385))) (node (node (lf 48932092846101) (lf 89620801896478) (lf 6051198666989325418510) (lf 48932092846101)) (node (lf 65424767508519) (lf 8855392004271011168284) (lf 792724799251415078) (lf 65424767508519)) (node (lf 6510288983) (lf 105561572999232) (lf 6510288983) (lf 6510288983)) (node (lf 135805122822326) (lf 1130511270958104632) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 4630814725) (lf 3440925) (lf 8559919828922833928200) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 117660831432790) (lf 7969669061156398088212) (lf 8412526040113556504708)) (node (lf 8389107765) (lf 1080958476085461032) (lf 9003056061838852423768) (lf 8389107765)) (node (lf 1892581) (lf 1071941932593037320) (lf 1892581) (lf 1892581))) (node (node (lf 7527046286980775231620) (lf 3490125) (lf 9076545756577952743432) (lf 7527046286980775231620)) (node (lf 130304007577771) (lf 1008901980485435416) (lf 792716003158392854) (lf 130304007577771)) (node (lf 1035945575395639430) (lf 8855247897879028072492) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976939) (lf 747682760227078164) (lf 7449976939) (lf 7449976939))) (node (node (lf 83418980840616371656237060) (lf 107212987154456) (lf 76971182915596) (lf 83418980840616371656237060)) (node (lf 132503030849709) (lf 918820090991149084) (lf 1099005860212703264) (lf 132503030849709)) (node (lf 8929188018558074372242) (lf 8855355988668131672116) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129722499121) (lf 1044925283906158628) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1302683) (lf 131954482479144) (lf 9076473702282449567758) (lf 1302683)) (node (lf 100617327796375) (lf 963857187447570462) (lf 8560181054193896308774) (lf 100617327796375)) (node (lf 1007711) (lf 1080976069211586636) (lf 1007711) (lf 1007711)) (node (lf 7852597305) (lf 138001863278660) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1543626759) (lf 3260711) (lf 9076437670186895654920) (lf 1543626759)) (node (lf 8486322024707295297670) (lf 774704900767711256) (lf 8781388850795878055956) (lf 8486322024707295297670)) (node (lf 4228243487) (lf 98964502642728) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 1130500272888872972) (lf 1876069) (lf 1876069))) (node (node (lf 95667109314694) (lf 3539287) (lf 8781478916191355863048) (lf 95667109314694)) (node (lf 8707709974640019669132) (lf 100063880069144) (lf 9003056025554968707094) (lf 8707709974640019669132)) (node (lf 127557845942408) (lf 918828890439909420) (lf 127557845942408) (lf 127557845942408)) (node (lf 132507057873069) (lf 85222217744406) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 47832446984211) (lf 13087260696) (lf 8707610877302113878028) (lf 47832446984211)) (node (lf 1482805) (lf 8855220867485170778140) (lf 792723699739787300) (lf 1482805)) (node (lf 134704470204565) (lf 7896071254737473241142) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852679219) (lf 972868789379727398) (lf 7852679219) (lf 7852679219))) (node (node (lf 8117414155484147122316) (lf 954870335063883822) (lf 6789140487533087719438) (lf 8117414155484147122316)) (node (lf 4362543159) (lf 8855220868584682405918) (lf 7969885249331675054128) (lf 4362543159)) (node (lf 9224371956932425629850) (lf 8855401042256591503444) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523849825) (lf 1062958374113345606) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 7305658333200028598407) (lf 3522863) (lf 7969669054559328321544) (lf 7305658333200028598407)) (node (lf 57727112224777) (lf 1008893184392282136) (lf 9002983966861419020308) (lf 57727112224777)) (node (lf 869299194305118384) (lf 1080976068271767592) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906676901) (lf 1107970729880502284) (lf 15906676901) (lf 15906676901))) (node (node (lf 5435924489) (lf 3309923) (lf 9003056017858387312648) (lf 5435924489)) (node (lf 97318524477583) (lf 8456355864) (lf 91264834125856) (lf 97318524477583)) (node (lf 130305886822541) (lf 7896026214343152943150) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856700463) (lf 137999849668640) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7896026205551422750854) (lf 107212853706780) (lf 9076680866765797359628) (lf 7896026205551422750854)) (node (lf 134702859493557) (lf 8855301932278463594524) (lf 891802891542118436) (lf 134702859493557)) (node (lf 119311441748119) (lf 100064014860342) (lf 119311441748119) (lf 119311441748119)) (node (lf 1103514964915290292) (lf 891809493645049904) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 2214846493) (lf 105558351306816) (lf 9076545759876487626766) (lf 2214846493)) (node (lf 12416630964) (lf 864777995108745246) (lf 882806687403638840) (lf 12416630964)) (node (lf 14832738461) (lf 85221681618958) (lf 14832738461) (lf 14832738461)) (node (lf 3187075) (lf 138005219033168) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286739) (lf 3350935) (lf 1130534362850115672) (lf 286739)) (node (lf 2214830105) (lf 105564056027200) (lf 8560081961807954444302) (lf 2214830105)) (node (lf 499755) (lf 7896125284738862252062) (lf 8781541992974418231352) (lf 499755)) (node (lf 6510338079) (lf 1130481580922486792) (lf 6510338079) (lf 6510338079))) (node (node (lf 9195012228) (lf 3359031) (lf 738665108095631368) (lf 9195012228)) (node (lf 89462576903014139050622984) (lf 95660598951960) (lf 738672804677025814) (lf 89462576903014139050622984)) (node (lf 565315) (lf 131948912164904) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 137998239006734) (lf 7449944167) (lf 7449944167))) (node (node (lf 5436088329) (lf 3195245) (lf 5534662810227242549260) (lf 5436088329)) (node (lf 96218744414351) (lf 116556688949272) (lf 891809487940616224) (lf 96218744414351)) (node (lf 1062970472097464460) (lf 7822284274044454305838) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110621361578709332567834702) (lf 101165472088096) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 18143619768329) (lf 774708756708950046) (lf 1062926485121794060) (lf 18143619768329)) (node (lf 134702859460773) (lf 7896125283639350624284) (lf 1062939679261327396) (lf 134702859460773)) (node (lf 135804116066455) (lf 1080969471202017344) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800663) (lf 1130522265537675312) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 7158066364012550996100) (lf 3522835) (lf 1130538762373087342) (lf 7158066364012550996100)) (node (lf 1351717) (lf 131954482479182) (lf 1044913185855504398) (lf 1351717)) (node (lf 2056371) (lf 1008893186406088734) (lf 1107994367903793222) (lf 2056371)) (node (lf 123709958095064) (lf 1130511267736879112) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 95118293049483) (lf 3293509) (lf 738665111048454152) (lf 95118293049483)) (node (lf 59926672416805) (lf 954857684640038936) (lf 8560027923010472411158) (lf 59926672416805)) (node (lf 13758931077) (lf 131949851967528) (lf 13758931077) (lf 13758931077)) (node (lf 16040911015) (lf 1130531059349127182) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161207443) (lf 3473789) (lf 6493929530858903093260) (lf 14161207443)) (node (lf 35737416622121) (lf 7526983236581629083676) (lf 108857020432416) (lf 35737416622121)) (node (lf 7583965263) (lf 963865986225324078) (lf 7583965263) (lf 7583965263)) (node (lf 7584211049) (lf 747687708499165220) (lf 7584211049) (lf 7584211049))) (node (node (lf 84626873552489231146975240) (lf 95668450738216) (lf 675618011578810382) (lf 84626873552489231146975240)) (node (lf 93696104703966975552176150) (lf 1008892086760243228) (lf 9076590809066900946982) (lf 93696104703966975552176150)) (node (lf 5973385241) (lf 112158508171340) (lf 5973385241) (lf 5973385241)) (node (lf 7986913337) (lf 1130522266074546232) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 10000375941) (lf 3408159) (lf 5534662808028219293704) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 123153758814275) (lf 828743699054985236) (lf 88859811084653856798556166)) (node (lf 12953559213) (lf 95662746484776) (lf 9076870068527682142312) (lf 12953559213)) (node (lf 1925351) (lf 1130538755527983112) (lf 1925351) (lf 1925351))) (node (node (lf 3154370575) (lf 3539279) (lf 7969786148149640167432) (lf 3154370575)) (node (lf 130304007577765) (lf 864790088797028376) (lf 7305739397988488773654) (lf 130304007577765)) (node (lf 14564253833) (lf 819749698637578284) (lf 14564253833) (lf 14564253833)) (node (lf 9224444023324234301610) (lf 1130512368053829652) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136348821) (lf 107215269134360) (lf 1107962482066194444) (lf 117110136348821)) (node (lf 131954281685166) (lf 85770228793372) (lf 6494001601647080685604) (lf 131954281685166)) (node (lf 48933972254741) (lf 98964368638004) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192107241) (lf 1107975678689460260) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 85835946946058649289785356) (lf 783720904101576748) (lf 882783596853854222) (lf 85835946946058649289785356)) (node (lf 135801968320663) (lf 6420241643651337650206) (lf 8560262118987189125158) (lf 135801968320663)) (node (lf 2056413) (lf 116556688949326) (lf 2056413) (lf 2056413)) (node (lf 7047159865) (lf 1130533261996294212) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 4765048839) (lf 3457321) (lf 666607517010395144) (lf 4765048839)) (node (lf 31339370061863) (lf 918820090991050776) (lf 792714903646765076) (lf 31339370061863)) (node (lf 12953575583) (lf 918839882200645672) (lf 12953575583) (lf 12953575583)) (node (lf 7852630117) (lf 1130512367516958732) (lf 7852630117) (lf 7852630117))) (node (node (lf 2214715405) (lf 3473755) (lf 7969885227341442498568) (lf 2214715405)) (node (lf 61026184060967) (lf 105561438289944) (lf 882795691481792544) (lf 61026184060967)) (node (lf 59928820162629) (lf 8855401020266358947884) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307497500845) (lf 891797948437413910) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 84023517546408279848181766) (lf 783715955829489692) (lf 8560081960708442816524) (lf 84023517546408279848181766)) (node (lf 93091568025198314593337380) (lf 7822230220953321111580) (lf 9002803831672416895012) (lf 93091568025198314593337380)) (node (lf 9003002017000365523092) (lf 1008906378532208694) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056519836713138) (lf 1130533259983028262) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86441664234464075638292494) (lf 95668451393582) (lf 8560027918612425900046) (lf 86441664234464075638292494)) (node (lf 4362543157) (lf 8264952079822667284510) (lf 1062946276331094064) (lf 4362543157)) (node (lf 6241820749) (lf 1080980467123880020) (lf 6241820749) (lf 6241820749)) (node (lf 8523751521) (lf 1130538759688732742) (lf 8523751521) (lf 8523751521))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1130533264412213352) (lf 1204357)) (node (lf 6509830173) (lf 105561572532288) (lf 7231952417295469838350) (lf 6509830173)) (node (lf 94905178124558540946620442) (lf 963857187447881758) (lf 1062950674377605176) (lf 94905178124558540946620442)) (node (lf 8523604047) (lf 1130485978969063432) (lf 8523604047) (lf 8523604047))) (node (node (lf 9597722763) (lf 3359035) (lf 891787497707929608) (lf 9597722763)) (node (lf 3154485291) (lf 116553870016536) (lf 882787994900365334) (lf 3154485291)) (node (lf 1614019) (lf 1008922871206674472) (lf 1614019) (lf 1614019)) (node (lf 7986864231) (lf 1130494775464869902) (lf 7986864231) (lf 7986864231))) (node (node (lf 10035389081661311385608) (lf 3162479) (lf 6789041407241773760524) (lf 10035389081661311385608)) (node (lf 131404458746023) (lf 117656200593432) (lf 1071953475719790624) (lf 131404458746023)) (node (lf 61028331806791) (lf 918829986730311726) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507192058031) (lf 138001997414432) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 48929945346057) (lf 864777994370547742) (lf 8707836057283482812428) (lf 48929945346057)) (node (lf 9002857885867424759956) (lf 918820094346887196) (lf 8560262117887677497380) (lf 9002857885867424759956)) (node (lf 9076770979996205891734) (lf 954868682575216704) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975031351) (lf 1130533260654116912) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 2483101701) (lf 3162391) (lf 630578716770140168) (lf 2483101701)) (node (lf 88255274414894044026257412) (lf 963886874261880899) (lf 9076770939857856561166) (lf 88255274414894044026257412)) (node (lf 9224227824150015983770) (lf 783720896249823272) (lf 1062977062656868432) (lf 9224227824150015983770)) (node (lf 15101313240) (lf 137997836746760) (lf 15101313240) (lf 15101313240))) (node (node (lf 112710479093893) (lf 3227975) (lf 9076536749378697986056) (lf 112710479093893)) (node (lf 90671650296583557193433100) (lf 94566456066072) (lf 6789149499130388987926) (lf 90671650296583557193433100)) (node (lf 12027736550504854511682) (lf 783720898397323308) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9076870068535266164902) (lf 1130534357884059662) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46731190542357) (lf 3408255) (lf 9076473701182937939980) (lf 46731190542357)) (node (lf 3288703017) (lf 8855148809891132719132) (lf 127550328799264) (lf 3288703017)) (node (lf 12396716473473078771788) (lf 7084369478396991160372) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 7584210993) (lf 828752501791981604) (lf 7584210993) (lf 7584210993))) (node (node (lf 84628054252200188107194376) (lf 105564055535656) (lf 6789077437138304417806) (lf 84628054252200188107194376)) (node (lf 135802102669491) (lf 85770363699228) (lf 8560118003799113007142) (lf 135802102669491)) (node (lf 14564384981) (lf 954875279510765644) (lf 14564384981) (lf 14564384981)) (node (lf 7986815065) (lf 1071957876786708536) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 13221666949) (lf 3522847) (lf 6493893499862860808200) (lf 13221666949)) (node (lf 127005875364007) (lf 131952335110256) (lf 1044916484389994516) (lf 127005875364007)) (node (lf 12684992669) (lf 95665833492520) (lf 12684992669) (lf 12684992669)) (node (lf 1990891) (lf 1130484879725854732) (lf 1990891) (lf 1990891))) (node (node (lf 43432789794827) (lf 3391829) (lf 9002803816279254106120) (lf 43432789794827)) (node (lf 103915460010125) (lf 98964368424984) (lf 9076626829067826954262) (lf 103915460010125)) (node (lf 15637979273) (lf 864785694777147436) (lf 15637979273) (lf 15637979273)) (node (lf 68727060930605) (lf 1044920335634071572) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 954862087049461892) (lf 117653516083224) (lf 738667310071709708) (lf 954862087049461892)) (node (lf 7717969971) (lf 8855211860285916020764) (lf 7969741127546529169444) (lf 7717969971)) (node (lf 102762974726248130400632900) (lf 963869284625989684) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507124990184) (lf 1130504672680280102) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 85837127663780156267462668) (lf 94568939372588) (lf 1044913185855111182) (lf 85837127663780156267462668)) (node (lf 9076626847213796245654) (lf 774706005648179230) (lf 7969822198936891752496) (lf 9076626847213796245654)) (node (lf 2056415) (lf 117656200593486) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 1107993270875504708) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13355786375) (lf 3457325) (lf 9002677715489687502856) (lf 13355786375)) (node (lf 57728185999399) (lf 85770228695064) (lf 828743700665794580) (lf 57728185999399)) (node (lf 1581121) (lf 1080969471201902632) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 1044920335097200652) (lf 6778560549) (lf 6778560549))) (node (node (lf 3288457225) (lf 3408225) (lf 1062924286098538504) (lf 3288457225)) (node (lf 91276186993368266130636814) (lf 112158508154904) (lf 1044925280483049504) (lf 91276186993368266130636814)) (node (lf 59928551661581) (lf 1008900882987483180) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080994218401956012) (lf 1071941933532561430) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 118209782210711) (lf 878307490923020316) (lf 7305739392490930634764) (lf 118209782210711)) (node (lf 101716973740197) (lf 819740899323330588) (lf 7969822192339821985828) (lf 101716973740197)) (node (lf 48934106488855) (lf 8265105215404137693238) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566549) (lf 1130537658029604902) (lf 8389566549) (lf 8389566549))) (node (node (lf 105014031999119) (lf 98966986260532) (lf 9076536752677232869390) (lf 105014031999119)) (node (lf 35737953443865) (lf 7527091324072197799966) (lf 8707836077074692112432) (lf 35737953443865)) (node (lf 6241755165) (lf 1080981566635507798) (lf 6241755165) (lf 6241755165)) (node (lf 1024065) (lf 138004279394384) (lf 1024065) (lf 1024065))))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 1108013062084804712) (lf 1204359)) (node (lf 303139) (lf 954875284275494988) (lf 8560117990604973473806) (lf 303139)) (node (lf 1548443) (lf 86869874950174) (lf 8560262128882793775160) (lf 1548443)) (node (lf 15101321375) (lf 1130493675550572552) (lf 15101321375) (lf 15101321375))) (node (node (lf 13624270987) (lf 3350935) (lf 1062924286098145288) (lf 13624270987)) (node (lf 11745452171) (lf 8321826840) (lf 1044917583901622294) (lf 11745452171)) (node (lf 55531042086981) (lf 1008923970718318632) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986798631) (lf 882790748645785614) (lf 7986798631) (lf 7986798631))) (node (node (lf 10035389090458612367368) (lf 3482023) (lf 8707502790911056789516) (lf 10035389090458612367368)) (node (lf 8781442908838841073806) (lf 131949717749784) (lf 101160438923296) (lf 8781442908838841073806)) (node (lf 61029271330887) (lf 1008901980485697582) (lf 61029271330887) (lf 61029271330887)) (node (lf 131957436268718) (lf 138004279394336) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 48930482233365) (lf 1080971123556745246) (lf 9003074034455920082956) (lf 48930482233365)) (node (lf 1499191) (lf 85770363322396) (lf 6789194543922755797030) (lf 1499191)) (node (lf 53332287348821) (lf 1008911878103760960) (lf 53332287348821) (lf 53332287348821)) (node (lf 135805928259766) (lf 1130537658700693552) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 4630618117) (lf 3473689) (lf 6789032397843495747592) (lf 4630618117)) (node (lf 1026919682631049378) (lf 116561319805012) (lf 675621310113693716) (lf 1026919682631049378)) (node (lf 4362575901) (lf 94563234840616) (lf 1108015258624950352) (lf 4362575901)) (node (lf 843843) (lf 1130531058946473992) (lf 843843) (lf 843843))) (node (node (lf 918820095354028164) (lf 3375437) (lf 747672310303211528) (lf 918820095354028164)) (node (lf 90673421238059478307602444) (lf 918829986595848216) (lf 9076545764274534137878) (lf 90673421238059478307602444)) (node (lf 15503909063) (lf 7527082324569524437036) (lf 15503909063) (lf 15503909063)) (node (lf 16175145191) (lf 698140415546802196) (lf 16175145191) (lf 16175145191))) (node (node (lf 83418980732527781374738436) (lf 116561319460899) (lf 828739301008474124) (lf 83418980732527781374738436)) (node (lf 7583703081) (lf 783712100156768284) (lf 1062968266563715104) (lf 7583703081)) (node (lf 16309199059) (lf 864790092823658548) (lf 16309199059) (lf 16309199059)) (node (lf 62129722695729) (lf 90170356006948) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 221203) (lf 116561319460904) (lf 8559964868217642598414) (lf 221203)) (node (lf 101717107859607) (lf 864777994169024542) (lf 8707745999584586399782) (lf 101717107859607)) (node (lf 778333) (lf 1008918475039309900) (lf 778333) (lf 778333)) (node (lf 958553) (lf 891820488761327684) (lf 958553) (lf 958553)))) (node (node (node (lf 1543577607) (lf 3326245) (lf 8559928836122088685576) (lf 1543577607)) (node (lf 1035927981531652258) (lf 13087260796) (lf 6493992585651732906004) (lf 1035927981531652258)) (node (lf 4228309039) (lf 954862082686615592) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 747682759690207244) (lf 1990819) (lf 1990819))) (node (node (lf 96217938911367) (lf 3408215) (lf 7969822176946659196936) (lf 96217938911367)) (node (lf 8707709976289488486564) (lf 963870381587218456) (lf 1071939182068891670) (lf 8707709976289488486564)) (node (lf 127556637982856) (lf 7896125292435443646508) (lf 127556637982856) (lf 127556637982856)) (node (lf 110016824881924623630630988) (lf 1130537656821645332) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 30238650343447) (lf 13087244312) (lf 9002749775282748817420) (lf 30238650343447)) (node (lf 12282388627) (lf 7527055294175667142684) (lf 6789194542823244169252) (lf 12282388627)) (node (lf 134704738771141) (lf 1080962874937835572) (lf 134704738771141) (lf 134704738771141)) (node (lf 132506990739632) (lf 1130512369261789222) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 990878240020267148) (lf 94568939765804) (lf 1107963581577822222) (lf 990878240020267148)) (node (lf 31339772813353) (lf 783713201815928862) (lf 9076626843361478115376) (lf 31339772813353)) (node (lf 1728667) (lf 131949851967566) (lf 1728667) (lf 1728667)) (node (lf 115457101795695841518534718) (lf 1130522267014070342) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11208417415) (lf 3440943) (lf 6493929528659879837704) (lf 11208417415)) (node (lf 57727649128485) (lf 864777994168942616) (lf 1044916484390387732) (lf 57727649128485)) (node (lf 106115691389105) (lf 954875276826345512) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638241445) (lf 1130534357749841932) (lf 15638241445) (lf 15638241445))) (node (node (lf 5436219407) (lf 3539297) (lf 9002983960264349253640) (lf 5436219407)) (node (lf 97318524510351) (lf 123151745400856) (lf 1107975676205760544) (lf 97318524510351)) (node (lf 112713566560397) (lf 810743598894448686) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856929839) (lf 90170355646496) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 963870386419851410) (lf 1008895937198424092) (lf 9002839847275296391180) (lf 963870386419851410)) (node (lf 134702322573477) (lf 7527136358968959959068) (lf 882795692287361060) (lf 134702322573477)) (node (lf 103366625961301253300994070) (lf 1008906380411404342) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 134706416615636) (lf 1130504673351368752) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 999903581552459918) (lf 107214598553654) (lf 747675608838094862) (lf 999903581552459918)) (node (lf 106115288719541) (lf 8855256897381701435422) (lf 8781695110963702595632) (lf 106115288719541)) (node (lf 15101304989) (lf 1080987064327864416) (lf 15101304989) (lf 15101304989)) (node (lf 925761) (lf 138004682096720) (lf 925761) (lf 925761))))) (node (node (node (node (lf 1335435) (lf 3440913) (lf 1130537662727225452) (lf 1335435)) (node (lf 1351843) (lf 117653516173347) (lf 891790796914212878) (lf 1351843)) (node (lf 1564827) (lf 963857189998084126) (lf 1044942872669454404) (lf 1564827)) (node (lf 6510288977) (lf 1130500272620437512) (lf 6510288977) (lf 6510288977))) (node (node (lf 3020136461) (lf 3178821) (lf 6125057697579801018376) (lf 3020136461)) (node (lf 26941055131685) (lf 819749693805658136) (lf 6125057705276382412822) (lf 26941055131685)) (node (lf 11953940565910645915652) (lf 1080987063388209192) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257863) (lf 85221681266702) (lf 15638257863) (lf 15638257863))) (node (node (lf 82814444134824463330082835) (lf 3187075) (lf 8559955859918876213260) (lf 82814444134824463330082835)) (node (lf 1450033) (lf 6346391615862070296604) (lf 1107986671322202144) (lf 1450033)) (node (lf 62127843434573) (lf 8855392014166615818286) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946281) (lf 135247849324571) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 31338296188937) (lf 86869874860062) (lf 6493920524759159963662) (lf 31338296188937)) (node (lf 30239992635415) (lf 954848891231698972) (lf 8560081975002093977638) (lf 30239992635415)) (node (lf 53332287348761) (lf 954875276826361932) (lf 53332287348761) (lf 53332287348761)) (node (lf 1112522164304265398) (lf 1130512370469748792) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 9463472261) (lf 3473693) (lf 8707493781512778776584) (lf 9463472261)) (node (lf 1368103) (lf 123153624596547) (lf 9002686729286012026900) (lf 1368103)) (node (lf 4094009373) (lf 94566321848360) (lf 9076843038133824847960) (lf 4094009373)) (node (lf 1925349) (lf 1130534357481406472) (lf 1925349) (lf 1925349))) (node (node (lf 918828892453707908) (lf 3539277) (lf 6789194527430081380360) (lf 918828892453707908)) (node (lf 95119232770189) (lf 1080959575597105176) (lf 7969786155846221561878) (lf 95119232770189)) (node (lf 14564253893) (lf 810742499248603180) (lf 14564253893) (lf 14564253893)) (node (lf 16040960235) (lf 1130494775867523092) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339626131) (lf 10939072536) (lf 1044912086343483404) (lf 99516339626131)) (node (lf 132504104607919) (lf 85767141785628) (lf 1108013059601661984) (lf 132504104607919)) (node (lf 1744981) (lf 918833288352202804) (lf 1744981) (lf 1744981)) (node (lf 7584161873) (lf 1130531060825522212) (lf 7584161873) (lf 7584161873))) (node (node (lf 1269907) (lf 10939760680) (lf 738668406630514702) (lf 1269907)) (node (lf 135801968418983) (lf 1008893184392364062) (lf 8781541983078813581350) (lf 135801968418983)) (node (lf 104576584825608356753915930) (lf 112158642765900) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 7852466233) (lf 1130522266879852612) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 2617368583) (lf 3309863) (lf 5534689829625983565832) (lf 2617368583)) (node (lf 26940786663461) (lf 783712100156669976) (lf 6789149498030877360148) (lf 26940786663461)) (node (lf 8523341871) (lf 864791188308672552) (lf 8523341871) (lf 8523341871)) (node (lf 7315726437) (lf 828747552983023628) (lf 7315726437) (lf 7315726437))) (node (node (lf 95668115988618) (lf 3178841) (lf 9002839845076273135624) (lf 95668115988618)) (node (lf 8707709976289488437388) (lf 100064014286872) (lf 9076870023447705403414) (lf 8707709976289488437388)) (node (lf 5302231115) (lf 94566322126892) (lf 5302231115) (lf 5302231115)) (node (lf 130307900154029) (lf 738675561106538518) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47832447049751) (lf 734173611149213724) (lf 6789194529629104635916) (lf 47832447049751)) (node (lf 29140480991253) (lf 783712105391308828) (lf 7969786163542802956324) (lf 29140480991253)) (node (lf 9003002018649834406084) (lf 864791192469504054) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577896691) (lf 1130522264866586662) (lf 16577896691) (lf 16577896691))) (node (node (lf 1302559) (lf 1008901984982138926) (lf 7231862345302922264590) (lf 1302559)) (node (lf 31339772715033) (lf 783713204902936606) (lf 8560181059691454447664) (lf 31339772715033)) (node (lf 6510321749) (lf 963886876812034132) (lf 6510321749) (lf 6510321749)) (node (lf 8523849793) (lf 1130533262130511942) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 1122313) (lf 3391797) (lf 8559964864919107715080) (lf 1122313)) (node (lf 31339370061833) (lf 1080950779503951896) (lf 9003056024455457079316) (lf 31339370061833)) (node (lf 106115624304824) (lf 112158508154920) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547845) (lf 1130538755796418572) (lf 16443547845) (lf 16443547845))) (node (node (lf 3288604685) (lf 3178857) (lf 9076842994153359736840) (lf 3288604685)) (node (lf 131403519221927) (lf 963886874261880856) (lf 972868784883023904) (lf 131403519221927)) (node (lf 130306960629901) (lf 8264961095818015064110) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826438324271) (lf 96760244731931) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 18143619768341) (lf 89620667678748) (lf 891789697402585100) (lf 18143619768341)) (node (lf 101716973625493) (lf 864776898684125212) (lf 8560181053094384680996) (lf 101716973625493)) (node (lf 135804653084887) (lf 918839885421969472) (lf 135804653084887) (lf 135804653084887)) (node (lf 134705476960436) (lf 1130512369932877872) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 2214846489) (lf 954868679756505152) (lf 6789194530728616263694) (lf 2214846489)) (node (lf 12886417590) (lf 8265006123018195828766) (lf 8707746009480191049784) (lf 12886417590)) (node (lf 1826911) (lf 96767426125872) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 1044953871208480856) (lf 3195139) (lf 3195139)))))))
set_option maxRecDepth 524288 in
private def p36057 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc015914e82c7122425a8163072b0e54458559d8d2a15d425a559b9206566604283d191d620521e7c3cf08360f42acbc03f27d156563bb83550efd564e10c9586ab23003c0058172ab1f002c0ba558d843209b4123958b8a7a0212ac4c6570c920bf40398258ab0f1a340318248ab0b21741cac91310610e461ca84130721560e2f988db8c2a18a23f9c07b11b51fa6ac187f30fd232a2ac1cca10fbe328aac0c03f010e005405c557f82f6491c0cd931882f706640d2924c82ef05ec00b8176aafb55f4abf92ef04f24c6aabfc27d050a4b92abed095211a09ec843557b843e012411a557987ea0fc4563557782420522abac5f32ae716cc314477f8efe19043bd46f3803a02a447c46ef8de618fc3774927924e21be48b886eaae31dc43b98d8caadf23fc48f956d90b222ac12380cb2a7155ae14782f0aad31a0c11e5567811e02d2ab2c75f0ef1558e1da83af085d0976235846d04b9558623483c8aabf04840ba555d8a4e032c37e9228aab7119c23f53bb8d161a349dd554f8242053aaa2d5452a9e444c07f9202aab31afc3785557811e0372aaac08f01b14fa604780b88f3b1d7c3be47998f3219243ce53e7a7ce4fa438f93e49847119c24041f7837a17040fb4a77828229da588cc231622081453f4c2383fe084c61154f1a9e2081c53681fd14fd53e623294f8aaa3365ca77c7d91b292ba657387d915d118c6a7795508c5f18c42e0862e92630e94498888b923a222aaa9c78b0f0e2b7aaa8cbff14d607f453e4bff83fe081c5964a778bf6076210acbff2aa208541028a76aaa32ffc53e820315c52ffe0ff821304222ffa0fbc0dd03ed076e0dd81da82a7054c10a8213041e2992592cb250422080c1068a58964b2c9453281fd14ed2c960ff82071649553e07980e722c5553604780b6aa9707040dd80b6aa9314dc3b35547811e036aaa2c0f50202042c886554384460a4c0135541873a0922a9fc46508f554f61708714aa77006432d55398d3254de24484b2aa6b041c8c655338912019c25a553186a210baa97c0f520ad54b6027814a8afb0884353865a8a7b1c5c4084127824e15f429e552b8d4e01b412c55298206042482155279242204aa92c6b5048e548e38b88fe9193544c46455219156247c408551f802e007406d551d85220c4aa8dc76f1dad234648e88d0aa33196c3e687630bb9545e34d86baaa2b121c24e44af891212baa89c91f11555446a8895132602097c977551384ee09ac9705511a5c64c3413292f8aa1f17242ed85028457085c115550d81f2041c0829162aa17064c0c3819f24755426a848e0d02fe3822a84c193030e3ada3b0c7cd0ec1541e1b9842eaa0b121c331849c8ec31d842ee5503aa06040c07491caaa07442407b913c817f04840a540bb8176003405f55018a52081408954ff8bf2128c28154fd836a11640ab81e8a9f706d422e80d303d507d60de81f4a9f30a4419d8318a9ef18340da81ff02b2079ca7ac57929e7202442454f194da07fc5974df78fd61f646fb54ef8426083c1028a58a9db2c4458987db1629054e0a98a6b041a2b8a0a9c20704222dea0a6c14d001e054a242c21f00861a041c0823a8907121420884829003002440087fe897b01e425e54878676521a41ac91d106912f624885870d5212f2a75c665045553a611083b704b5539e350825aa9cb08843508258a9c719cc35d54e18d52537e3af83bb0f3553761ac842ea9b70d441e554d9803a05d2a6bc12102f15356247821f00a2009a487c91f121d534e7578ead0bb9534647588a690a7248442954cf8ebe1e6aa66c123085d532e0268389029d215e2c0879a900f201c42b40998382026217dc2fb05ea10baa64c09701b5531e35286ad062952eea4d8e90908b52ec42254c59016212aa61c6bf0e215306355825aa97f088412e54bd824205caa2ac5f728a952ee49688eca97305140a08026a96f17e42b054b58d5252ce24884bca963124435684bca94f06eca5354af88921202a52c1bb2949230649688c0a95b2294416c9131059242648c8908a9571d7c3bb48858bea140a407c80f110952a649088a091b71ab412d48d59212246445148c5925a2352405c80b118921ae491886a9013202446c488d91b623d444654a78bfa529622481daa947229c4758854a943111ca3f54578bfa515aa4fc881123a20f2a2cd459113d527645089211201526e0de81c101b55266a4786bf0dd52496440891d1249525e3518710a92b0a4418a54938c7a1e5aa48c6490c9e1c42a47c63d0c7e1c42a46d4531251522e3518796a9130cdc041908aa90f111c23d548588460c72a41c0af03b552061118225085d51fe14882daa8fb216448f889ea8f701c406d483b901620840894823924620ea406c80d104521fe491887ea8f3124c24a85dca8ef0d2c1b454758ebe1deaa39c5310af151c61a8946f8522112c217546d836617c40e548f983b6075c226814e8e33214438bc91f10b1038638b86470e31037e06f801501c121f6407887c8ffb1ff447c863aa8d70bc4a34c93310f3245c43c4873925a21caa33c121004d51960de81f6a8c701a406d5461925a2112a2fc935109b23d4426545d888a11eaa2dc44b05ad516648f88f8a8af06ec0599455889e076aa29c80d108151460d9809f039a513e089944d9076248c40e41d983760762a25c4e10a01) (ReplayFast.packedGroup 6 0x58a4b1254d9a29e03e49754637a9b24df427d95d1271a57e49a68697043213149c192eb0342021440a88eb10be091c124839d26da18dcafb9386ac5f478cb14c2fd29c956ce325864d004d536602d95d1271a57e49a6960d254a56ccae8938d00b657e49a6960d254a086434a8f391e6e588c9ae92eb01da03e48f1914f011e58ac042819f03264db492d80472b5e0484a6c96291165536624484b529b215ac0f780dd02f20bdcb16c3ad085d58ae10c88152c5323ac42f82472c4f0b8406e54d9891212d42b594d901b5583624483a12b3a578cae5d5cb116557e6b1294e52bdf0bf4af2d1e301da4baaae8c69d2ba219c41e29624aba34e1caf2934d00b257449be84c5270613ecafc92eb26da068431b808489f700c4af744f789f613dc2ee55f9898a57a2ae8d5e5269a01649c3869d0d3257e49c1962326ba574497580ed01f206848f1914f010a000c01895b126ee4a9433a856f02c657fe35d81df04060814aaa862f067e31b2afcd5e5269a01649c395d92c464d74ae8808525d6067c0c9818726da496c952960d2bf1574640a95d111d60e5caff55e58d3a0884af2937d098a4e0c12d84c107720f1c9bb936d254a121c01881a500ae021440989211142164424f938b0a7e19cca5555e584424e1c34e848900b6096412d839707720f1c9b692a5031a579404280032bb24e0c2b781651062244c45893bb096a4d7434880ef27120c448f155e580b6122434e8813102e20444908897123e23ec45a882f27764d7407780fb23c6453c18893890d7a1a4425a856b2a8e1e540ef875902c2001c31d53bba77657949c486912a6d58969ae9623820a4baab10c2f7057a025414d479189961e42b0fc66d27155876afa9382878b1d3435d43bf877e0f14217491b8b9a18b23c8c7ab27051c2649088fb0c7518e6b0d938d0d2a016c24486710d761c743a3874d27124d743ea827f04d24db49a694e90442096c12c92a5072e0b84ace8575116623ac48a891b0e1218e43c8561b8ce21a7435d874d26ba09fc134936d269a0ee4b0cc22104b5585eaf4936cac2b22cc38588eb122956d6ada9382ac271e849c556118aba0e0c3be560fa4b6064c975560d8776568c95255cf8c821d6435d863b0e96573ab05d38d0e964e2435e87850c7557deafb869f2c1319c435d560784320164aa0c6972a815816173870aac070ee412d5601890e00c424f55f78e8e1d34afb9388abff217caf155fd8e8e1a6c38a55fb8e8e530aaeec75f2bb957e62c294d68c6f204c49088a10c6e13049bb84870062127c24e85910a8e57ac29f84ef2716496c9c6914f07060e84023954f254957de173935cabd7121caf5463780b208644098815124223ac450885f049218dc34b938d09824ddcaf5c031093e16442a395eb27160e0c92d55f58f564e32af9c823108d57c614c842eabdf13049bb5527aa4e2282af6c0310b2157ae018849f0b2214fc9c586730f3957a63e29382abcf15ac3ca55e5a7760bf49c4851923c557763be853f0aae5772af1c2190d320922af0c6a129d1577e29f85592bbb127c9bb55db82c200240ef8089019e038c8f155d98062132c9bb55d7833e4baaae8c69d0d3208642448813102e2054ae88921112e23ac3a588fb116a217c9c495d30d7a1d6431d55d58f6e4e2aae9c48904321a6412484b5072e15ac3cd55d18d3208642448813102e2054490889711d623ec45a885f096a091c2b582e10f36193c3ac87150c76573e35e9388ab0f122434a856d09694eee17f94e482bb05749dd90a70f8213349c153bba5d64e1c02980ed23c601cc03a8071269a4eec9be82712b0e247c47f95c2ab0f122410c92a510b222acac395a1096a0e5c9c695cd8ad61e62ab6c2192ad9566e2ac814a82bb4e1c029937702ba429c01892eb01da478c039807500e24d349dd92a504e2570c0c3959aab8b0b2415d842e8aab52a4456415d82ba4ddc01d925b00a601b403793bb00d64a949a6800325d601a48f181e10aaa4db435884d32ade56163da938aaadf002c00b8b118ab60e0c0a74555843206241cd826f02c25614124415da6ee01bc9be806923c601b49a6806b254a4eec9c386b100a655bc137826b26da4d740ae914f09a61acc2aa877b8f524e322aac05300de4df403693bb00d601a4975934d090e002c00a8f391e6e573423c847703e61ed49c585550ad616c425a8b11115a0d0449095c48aab1dec2da86310aaa156c0ec477b8ebe16cc3cc83f70ef5573610c848700a6002c00a840107fe0e5c1a883b503e62c94226842f057602e41a184e505c21274a3e824aab9723ac42f55c98c5a571e2e6850082bb0864243808b09de1274453889f11d6247c42f87fb11560024a9b84b502ba032c12555c5914202e4272849caadf0864ab795c38e661ad2ae0c2cd0172139427e937700621272adfc00b002a197cadf55bd859a56f2adfd3870cc60b349bb95bd89fa02e2addc64f0e3556e6a8988feab6f0eec9c655b583424baaad9d2eb2b6300b492d812100624ddc247959f00523ce479b810501da4d748f1808f004e089411195af085e07bc1809554ab5f0b240e89566ab5b0b9c12355ab84321a3431d55a98c9e1dda2c8c4870cda151424f458f8b1e172c2c855a78a8e127a1cac48700ca15d4ace839502c9569602b816500060212ad1c18725d556861d09592ab3f)) (q (ReplayFast.packedGroup 6 0x4e142bf811c8f3b191c35d457fab6215fa2d5c3fd070657522bfd0a7254a568c27d92a526fa4d3434c90a70a7a1224029857f270615bc25a88ab123e237c975879d0b56496a3cec02d28b11e46059814a8aff13ec03e92a526fa4d3434c82190912014c2bf938d0aea56741d088b3116223ac489885f1062092caa081668aff4bac853810526ba03e48a795d909f601f4952937d269a1a6429e848900a6002c00b8f391e6e1e742b5857f096a22b4459892111d6228442f945924b656bc3c8814f06e256341ff8477085e07d417b80deab1b08641cb961307ee092c1708342a8b3122425a88b1122620c445689211056046c0b1816503fa0e5c09a835d07f91e7634e90a72bb24df427d934d0d32086429e848900163ce479b879d2b5e516400c801507fa0ffc3cd837108ee193cae2842f05ee0a6aa2cc019002a0ed41d79613085e0bdc14d864f0f291e7679c8f3724b65164b09956727d217f40ec8479089a1002311c75f0f2916aeafa93830c4616ac3db853f271619cc1c1879ca8b31a74a67879b2716190435d84cb0e9a4ddc9c3854d0cda573ca2c849eaa830b8431ac1df01bd13ee27d90a68a7b18d429e439b8ade0e6a29ed37d214e585c9b680530a7a01dc038934d23c65764aeb869904da1224ac6808505c20b941768817102a4d749c4889711d61d2c34d88b510be12d4aa095e30ad64e341cb87150c9e1e6a29ed5d926da014c952853d09f64d3229ec18d0a791e463c895de8187030c00455b58d221464a9b55b180e255b6af290a687371224136839a8a7b09b4042853d026d13ee03995e487371a64ad881378736578a08ed38509f6429c26484fb214e4e149be84890c6a13440439383099e003c0148041007e4ddc92d914f0a8e0474af08137269a019c34c956d096a4d7445689211142126c24f84ef0cba4e1c3a686bb0d3a57d208ec4fb214e4e1431a80870082496c267937709a24e0c9528185023955b601f914f01fe4baa31ac63526d9539e11087f295930884a7345698082021a2b2c5650b8615a2441c0672ad9219e0f091e286d7185c3164289a4b605fc97541378ad615b4adb8178823b4e0c27d90a726fa122495280650ade047410c8699096a22b449088a10ffe20ac0438029008200fc92d914f0236151c0048137013a126a08ed37d27064a942b78065270a13ec1ea8489269a0884350825b072e0ee49c6858f2b3a2a4445882890f4a244c433938b1062245c0b28883023a046c1b5925b07062b22ad8d5cb0969562e31f8714a9b31a7435d48a788460c4a31cd55523c518de20a83128c6b1344af444fba70a18e427d84c52b6913eeac586390c6e13ec26084c526ee4e0c33493872c3657d227dc4fb0c6a18cc453934d00b2021440a88eb10be091cafb94d8914f08843f983b9114d562e9b692eb0c6e18e4ae884fb01da04148f1935d2c1658a4042934d102a23ac42f95b12a824a94ac5938caba309fcae8935cab1713ec34f86350c66161c26093770cda4e2c3af879b072e0f1c9a680592b160922ae8c69f0cba0f14a6cc4c129b156c631a863327770e6c12446398c7256d431b95d726da4bac07c81870326453c952925b02421e4402384cb029e4ddc1c1961e8f2315642ad961f26ed18e631b93bb2c464d74afc934d04da4db497580ed01f2478c8a78639270657d49c1937d00b61974319807f0d3a586c9c384d50cce4e2c3af961124b6574495283bb0f2d18e6136936d26fa016c79c8f372b624e34b1892a50c721a6c9c4879107fe0ff423b84450faa2b7c3d0824127162b0c1b995ff85ee10ba3c8d55708d20eb417b95c5085e11e435b83488c7318e43c894d9a9b24e1aae8c56f023657440b155b1ac364e1c26594d98cd24dda9ddd37d00b618dc32e86332c4a4eec001959f2bb253649c1934d25d603b4ad891e3254a58c42b7938d02c61a74aff55a586f60dc421754d9abb24e0c01893772b4a1e449c653bb80b618dc319808529b2205c9a6889729ca22d49dd556dab0e572caa054d980b60214408891f2ada478cb15808f29b1582e02c80552c5e4d32aa0c2192a8157ae072914eab4b1a7402d822104b653941cb83c727764a9445588b10ade247c48988111062569231bc63729b1579e35e86d88c6f579c31b88a7898a587231bc6372bce13049bb95f9269a09a49ae826d26da020426293832bd6229c475885f2c165792b09c3af076a5712b05c69f1e723cdcb05847908ee555c17b842f075e58cab05c2192aae0b8418293890d26092c1cb83feabcf18dcafc934d04d24d74136936d0106020497580ed23c6579c9c68f391e6e582c1ff83fd08f211dcaab82f7085e0dccb09560ba6fa4e34b1892a50d32122410c8f391e6e0e5c1d683b32b8a555c17082f7049610bc42d886108f2248444b834911f622d43a684b52c164e1ab18c699091208641d085752b3a22cc45888eb1226217c418824b02ce0b840ef9554abcf4df4b0d93870d3a09a49ae826d26da3ce479b95e72c6211e423b955705ee10bcb19c7650f2d579e0478f391e6e0e5c1d783b52b8a579c23c842f05ee0372af3c69d0d32122410c95e6ac6309b49b683ff072e10041a88699091209a49ae82191e723cdc34e961b076a4e1cae295e786860b84125885b10c2248444b88fb116a573caf384b4aba3077caa346378c6e016402a934d23c6) (q (ReplayFast.packedGroup 6 0x13349bb803b019a09ac9ae809d0742287c9c6409d818613349bb803b0236086408e868b09120e549c68ad5075e0ed404e824b10b6218442e8921112e244c3ff88b51062002425981610112077c067946323c50276061821905c202749c482ed23c604d603488b0813b047406184cd26ee046c1ca938d0076198c34584891e723cdc351809d080211e421786c5105e54dc456892111421274aee90a70cf24e1a04ec11d02360e549c686a30076198c345848901863ce479b835d06fa10bc362882f2a6e22b449088a10ffe20ac24e8009026a139404e853c905f0b8408e866301861c543a49387214e127444f891f0ff620bc00495db01a2219a853c0c31e723cdc27284ef0a7b14f48a74ad5823a1a2c97595cd28b1033606184cd26ee00ec08d811d0d1658349c680cd143f4baca2c83972b990336b06938d0186047426693770cc61a2c24495931516033442d86b52b8624849c388a10cf257741fb87f7151922ae10c88aa92a34e0c46cc11d12a20474acf88d892a30eec3bd48d98186152e035854a91570b9c395952490b3548c35a40cd8432047434584890186240447f8921123e1ffc4178859115600240b0824b0966033417095db10cf01a48f1416582f2007406e4163ac460474061806d2b424e340b280c32c4601b4ad0938d0442496c08e937d0d163ce479b87a3271613349bb88d9254a046c2ba8163072a0e5c12a83fd07fe11141b98465085e4bac183886691b30474061806d2b424e343d1938b04424df479c8f37076e095412d83fd07fe1a9c222837308ca4e24217830723c6146457e878915a9152e0bc800f010d150e3e39382893f00ec244885b10c2248444b88a1116a127424f84b50966152c2a1860909be16fc46c85789163021c31ac00d01b914f6ae29580878f08841e394c082cf56e435a40c3823a429c0ae828526da030c02d95f926f9030e853811d02ba09c49a680c30a7a4d74110807b0d5a57bc12c40c3823a429c0ae8271269a0884142936d0a7a4d744a890a72b4604749be868b0912030c2b584b5115a24844508a1f214e04740ae937d0d161224061856b096a22c4489883104e24d3429e935d2bca15ac11082fd04aa0e5c31a8166943f0474853815d04e2575c9a64951a54a0edc03b825505fa55b2061c0c30a7a4d7408e90a702ba09c49a6807704420a149b683b72bde095227dc22107721aac12b40c3a14e04740ae8271269a13ec952811d214e0574138934d050a4db4ad0938d018605963d793828187429cad180c28233088412d825907560bea061d0a7023a0574142936d0186496c9be848904e24d34ad0938d2b3a22c448988310aea08843588f3712a2135c2ac804f143e096412a863d072e12ac0b28119004e052c379c5fd0de5287e9be811d214e0574138934d0a7a4d7417e82ff23c64e2428c8af481870474853815d04e24d3427d90a70302046c016811d26fa1a2c244815d04e24d34110828526da14f49ae95a1271a56742ba88ad1162058c49089130ffe20c40b2839704b6095435382fd2712478c28c8a1f0185568611095d4919f248c4674905890e198cad3415d82ba2056b0f93828fe71224b0d46f7859a0d22124c07b2961057608e82492c160572124c15d214e588cafc811d0ef609240ae86f7254a01e4b1190a707765704af5424982ba1bdc9528079214e047440988150fe62484475934d1142217c10c868d04920e5ca6b925b005a573c03c94d724b6047435494cf097e4e2c9bb86610a9a23ee243849e8def429c37b95a32bd51bde0ae811d1026205c40a8921112e23ac47d890510be1fcc9a682190d1a56841239593271a0e5c35494cf0f364e2c3ac86610d6a56c49c486f72b56121cb0147f3902e225c482962302ba14f49ae811d044201ec35687f304b212fc1dc82ff26ee4e349c486630d121c9c35a55eb82ba429c04280312c0556fe10c8248a777086434693ba82bb0474adf815d2b3f16143bd415d823a1dec95290a726fa016cb11811d0d161224adf856b096a22cc475885f115a248445095eb269a086412395a302b918e6360962082bb0b8408e868b0912429c02d84b51156247c40888ad1242228404280290006567c0b1815d03be031c31c55eba14e4df4244822107721aac12d95d7801601cc8f1815d2bd556feae795bf2c460eec3cc55c1a9ae583aadfd37d2c4656fc9a692a5214e568c95295c12c46429c02d811d010a00c401695d726ed570608e881511d6217cac983970f3156c608e86a32b6156fe1dc879882bb14f49ae90a7023a0054adf95c102b9588e08e87c326d9587e3e0811cabef0884afb561d805a066c042561b8ade12d2ad6c2192b5957e602c95f904424d32b08c5bf11b3236448e88e4ac1716043bd5603897e4ddaafcc05900ae4d3495295f7876e1fcaaf4c0752965577e33186870e561ad2aecc4450901575e92d95850ebe19fcb0855d58d56580aae8c7c30239573e9c695b78f520472ad8d4cf2b09550639b86b4a70b549c04249079242241a488c9191221223e154866909de579a2d5c01d01c515fe496888f081d14f6b1190a6823b047429e806f214e01d4af2453d823a014c9c2937d091214f42bf806b00da01a4952934d23c61a6426893830ade12d4458891310624bac0f0818b02c6059c08d83970b56496a46fc11b030a151c01d813a8aff) (ReplayFast.packedGroup 6 0x4b9c79c88eb22614a7e9c592e5253e13443e292eca53f4b943e192eea50f155445851ed8d8a47a6048829a9d170274ad58033013a03d497484c9072b4bbcac187af076a4bda019c09d00660e54a744a1f8d46287a6e4d48f2a2d0e56019945482c71a6cafd40338066476404e8dc923ca134426384cd23ce51c48f091df072a248447591e902c6247c3e191dd269a1f0c8ee91e911d601ac8d48015007e46fc7458e89233a05fc01d94592a0a15d444f91ef0e2e1a8c3da91ed299e584cac69581016a10042fe945082c7198c430873f02c547a627284e72b020b348f44dc9806646fc04e85950c4237248f09585235215bc0c5862f16113726264806f23ce1ebca5a91ee962315bc94f40338066134404e95a3013a2c44288803309921344ac280f526fa18bc30f8dc8962300cc26493bb0139058e45788cd115a52a424c852f0a7e186c2da4033813a5674acf95b12b260274ad394c1099a027446c88b5075e22b4030848901ea24849739287006600fc4758163002e4b9458887b525e900cea548033248600eca8284e509ce55a2adac4e72a0956c6ace809d2b57568c26393baab4f0274ad1c0f525d9567eac2809cab3b02743e094c0ab2703d4970558580d623ac4905583a5de1f1c972556f8e96545aab6c547093555a69789549859a5602aa0c2e1068954e660781571ac954ae1d68178aa4b018c0b155238706157aa7dc6a5296553ae3e29356a9d323f48df4ad580be2b529aed25b0e864d72a70c73f23c5530607a92eea92317d42805487872e05e279cc0371e71520e33688faa8eb527424c534daade4d32a2ad455013951c6346869926fd515607a80f725c5514622481d8a77703d4974539388ce07ca9bed37d25d14e3634e8622a71703d404e4917922e4dc49a4826b26ad4e2601b868b1e724e1e2aa84b4a7071734314538180da244a019c05f0432490c8989287023600cc0458800a6fb4bb42b792869e6b138c04c4f339e663cd42ee537789d25452490c921237e03ac898536da93a478a9aed52323c54d363da91eca5d7478c331803b120252a447d52a58d1654da92dc05f05ca1a3412351e38cc61ad28a7c7430e624e4a853d5cb11413ce62749504923324644304f37878e47ba5ffc91f23c2144c9c04ad591b21a641728918943f52443ca495188d624b630b9464924717dc0eb492181ea0404885491f8a22143c8f5491d8bea18b248cc8b5075e091a48bc91726c2099c9a8491784de0a049a3491385fe24163538258801320b400448fd81ea042c8ed48f980ce574a47ac1bb11f123ce21f945085131a34144425b8cbe096a1cdc067073523ae01f808691d301a4043488f8e4a223a1e2c6710789239e033960c91cb1224ace413780ce04da471c21729d523861098bfe82f7067c0bd41cb8366072a0f2c1b503c907ae0da81ea913b17f4a4147d38f921f4a117c217045d08b610b822c839b06cc0e641cf8366073a0e3c1b3038d07260d981c88933121c24c449b890e126a250c487094107b60da81ec83d306d40f441e7836a079a125c2190495091610c8244896b122425a42478432091a3ebc7cb0fad12c624484b0823f227408f484f913a213a421c89d1085209644e8824917b23d4479489791ea22f240bc897102d20164758804916723ac45948bb922e22ea410c9171041220648e888090cb247443248279246209a401c923100522e649188b8912324b4448408d925a0232443c92d110d233648c88cc8ff7247c3fd463b91fa18ea2dfc8e90b7d225647285be9127239c2df489191c216fa413c8e30b7d103e44a840e9033224c20748039122103a08fc827023d023640c808c8013200c00447fb8ff60022402c8050011236634c80670a2254da458c0612b6922ae2d695829143019caf1425d84420972433c21f2ad112563e69548824f1254093486180ce54e242ec61129f5205623294868ef701dca74476783765152094c1bf02511b1e3e687668537088c14d42598442096212bc22104ad07560dd81d483af06ec0eb41dd8376077211ec21f047908ee10f823a846f087c11b4239843e08e212ac22104a912ae24784aa8c731f3c363435b844a0d6a11ac21f046907e60de81f883e706f40f943c780ee0f1a2c3c0772bc1150e1118638893b01ccb14439580c2019c8ec40c3884610741e5409d81864df404e80670ef64d3216fc3fd088a0ffa08ec5350b11030e061811d098e4e0a08ec2df023a1f1c3d787bb26da4e349c5858729c10b7e08e839526da030c95282df00ca4df4263854285bf0e5442e42d985b2105416f4395872a030c24e9383254a0194263937c872b030c24e839527051276061849d076a57d224ed2a5269a2054031849c90bb1274b0b484180762412418c149105f007405a449d81860e56263809c851309ac455409d823a1274ae8936d11b2027495282892c3e0e549c1477b81860474ae8936d076a1dea415c087008a134a3ffc34728de0d2229ec46928e10c3e420840f11ea2252067c06d044254ac3538309061e033a259c35d029d027608e809d093b1f049c143b580da568204ec09d072b0474ae8936d2b6e4e341ca9584875f225c43043958ab60e0ca3a425b850255020b1c26f277505862718506819f096c066c3ab085d027608e87c12c464e0c0b1934d24b604749be8951254a5614061811d0d16)))) (q (q (ReplayFast.packedGroup 6 0x193c37856e780ce0a22afcc2772bf15b9635f857cadc709947955523837e06ec2e485d70296548c0a456e18b1a52cab6bce5b1e02526cb6b56df8cc619947bc80511e555b7613681a50109258e4d1809f12c556ce0df81c12b655b6e1768d0eadb3191c37856d781ce3a42b6ace9b1eaa0c4407156d3838a3c52485c90b29a25452b68d6d100a2011470a56d19c4a010c79856cf838206f407156cd837e070411c821f0c86009ab65d6c7099e5b26b64825f04ea3862b64cf2704d23852b63d6c704ee09ac79356c79e7a097c7b056c5ab06238ab61c15903cd5b06356807b2c195afe1c08236ad7b02940e656bb8db61b8432d56b98bca5962b5bc4a709b95ad629a85af0ac10c6e1c4831aad670a5c18c56b1891e124c28056af865e020c08b56ad88d618640b781f491ef192431e877c904b209447b56ab815e077215bc5d30b9a1632159c2b7080e0acab54c43f013e0732b53c6490c9619343be8a77004d5a96298859b0aa55a8eaca838aad2f2204b4b431b8d0208f218bc31b083a0c5ab50c5f70c59030e0618314ad3f1c14178546b8e0a51ac3eb569d8e9a132c280486990d221cc177567f8ee65a5cb3f82aead3711941a256918c2611843c79690ad3301cc12a5697887208a41f5836cad2b19f411c487d85e221f428d492b887e59143ba884312565a02b11c6792c461bb21b2c6b327e90a7e14f8364ad27111423f569182be517e3eb945f03d90ac62bf886905615a2eb4582f0ad1f01dc12a568d8cfa08dab45c84d10f55a2612082eead0f1c149184925924a0d9ab42c44908fd5a0e232833f09015a0636a85ed0fa559fe440886c86d310241b4567d89be13cab3dc5310b3215e2b3cc6150c5959de1269560900b201431d46dd8dc61b7432d56758b9a141ab39c4590c1a057c3c581ed074a59c64458848acdf17dc0ec566d80e60c62469c263273d203e469880f06d959ae42188d2acd319f411d564f888e0cecb2756678a6a162ab32c12b03b1598e26f851aacc34e0c283565f87061dfab2ece43030e3bca499d4c50a35231e231848091871a8c3ca457381a618443e587050a36230c463880b104e213c49981ed0ae61f5ab2dc7890fad596609681caacaf11ec20e82d6acab051c0ec56538daa2eaab28c8d10a9d593e2328480ac9b119418c4dbd8fb236f2b25c12b2c9317dca28564782b60e92b22c4390bce02940e7c133039d18ae2f9862aac871a8412b487d90fa231ab20c8bb107d58fe3408236968b2d1454a81fb178158f661487d9185558ee4118832a8bb118c1fb945cac73013411a56378cee08dab1ac5f7294958ce2fb81daaa03028c063832503d65404b18c8211095548602c8699010a548425a55a38cde568ab17c6772b6120660398818a8cf01c4a33562b8d32091ab14c12306b5532e2ad94ca8b5701c42d5817c90330c4406e450b8d1a016428595bf0696115c17888791031589603a9556ac37011c05c53858a4e14acb0d4591a70a1642a41c54d29053cde0398f36ac47193c3be5621805a5302b0fc0490471586ea8a96178aaa2182aeac04d2ba912ce33784b2ac271864a32560f8cee545ab06c68300a25162b05c2590a7a5862b01c04d0d020e2411d55f98cca568aafac68300a212aaaf7c29b085d57ae0188084abcb04841bf814eabc70e0411d55d78cc6575a0b3c6870e52143c0b355e18cde5302aeec66f2a2a08ac272829d27d1576e0289470abaf23eca8a85e70a62224e27988bb112556b634995acabab19dcae9c37f047557463379514a6ef19bc9bb543789c218e29a0c351079946661708918a20350dc8cc9101020e4d02ae7d5cd023218f411d823906de0ae417d842f07620952ae6c2c306f208d2ae5c6ad04b1570e15c842e859f0de416755c18e861ad2adbc44d03a956c6021823882cf059ca9b55abaa2a527435a55a780d2023c8d455a3806a0a94115436180760d84116559f8d0208eaacec35108d20f32ac9c5c10b195636225947eab0b19dc11c558390a6240435a556d8b9618a2ab4c03d0cde53041b094e99152201c11654c18a8e23ea167c2cf046952c6337822b290f528c47d54718d4219dca2cd61904b208ec29e8238a8ab1a0c11d53bb8d0608e29c5c2c504714df60218234801300ec243811b0012237a9b6c85307b608b29aec06d010d4d360358086a467214c1165199a68250dc8cc80f5246546669519199286d4a8e01f88e8a3df00f433286b5120252a442995150456139414e9596a33346640809340896700f447d822d0a7e12ca8f5c68d26b9142e3468271048d141628285c50a15479638b91a911420074a4351e18d32019c173850f1231477e01d956ca3531a6403387172c4e091a8cec6e50ea13cde1888904923f4db479c43958d16240447f94a92a2654142909536806700cc0368395123e52c48f0491f872a00cc036809d010e003c0148045007e01048ef910b233a13a408191db122647ac48f869123de479c26891e50a8e126c44f9513095e4bb42b68f37235147be3488f39113e544ca9b806523520f1c0bc92a323dd4bb603287f2a5470edc3d891dca3d315bc95146c18d8247a2974c7430e524d92973c35107154a7e35582589d170a6432d439580660274745929f076a4e2c97b839509a21eac97643958a2201841da92f70d2a54dc45694a900da4bbc1ca92ed099a) (ReplayFast.packedGroup 6 0x28b600487af1cdd002602a808b00123f043dd8fca905317442eb858d00525b447188e091c0238347028e45090e237c2a3811b011601742b88829145a1fea72ac84101ce3c1c72a8e3501ce3adc7348e049d6f039c3ce8e311d6e56843d78e449d6f002c77297031c0139560738f071caa3adc00580731e5e03947728e6e9d6f039c7838e551dce3cbc0788fec82fb06fc2e885d7037a01dc1e383b72bee16240be4e558f3a09f40738f0710823adc793800b009639540728ee71d113c9e3ce827d01ce3c1c4208eb7091e08840df81c1004e01cc79780e51dca3952777c55d0f763d1275bcf070ba2175c26c807b0d5a57dcad096e09083039c4208eef1d6e406a777ce211dde38d2420c0e70f3a089c33e8f65058e01340248029046e0d7479396d11c4238247008e351c6206744208547114a20b409e81c51c213c9e79382850f823e92793cfff0f8a3ea2778cef11c6a38641378e209c933c9c70a8e1904c238823cec0e71c923fc4338874d0d761a843ce82cd2e1e5c447aa479d8ce2058c3a686bb0d42132c21481bb083e07040de879d068a543c18e9199816a002caa34e499eca01247244ff19e0e39a47f88e2d1c2203d47024ff19e5e3fc407a91989dcb06ec0e08ee49fe3027413e8fec9f8b3da41318f429eab02741318f588f3b1d343ce8f549e9b013cacd4f079fe23c1c71a4f2f9d4a09f47444ef19de23f12793cf2f04f209b47934f2f9e9a098c79751999dee09f478a501b9f5209f47974eb7850a3ada7f8cff11ec2098c79e4ff184e209f47934fc59f5209c47a64f079c32099470a4ef1850a09b47b04eef84f60a1470a4eb79c6a09e479e40e79d6e039cb7f4ee7838206f417e80d881cf107c20b80e708fd3b9616680b49dc319f41698238878b1a841e24eb79dc23adc77d86a1078a3adc77d806d01ce3c04b6b8ff12df13ade0738f0704ce098475b4ee181ce3c1c78a827b05023ade77b8fdd1e01039e214841f0b92175c0738fc5203601a4036806f00d60c4c7708ee31d063b9c135825f05ca3bb476f81632baa121477784cf1d6e3bc42b385191dca344e2a68d12a0373f1447596d69fe30b4cb664fc5ae2a3f7407381bf037a3b74035817502e60eec1db8ef71f8a3fc27eec0431ec93f162e885d7099213442c44f558e9a19c437640e781ce00fc72440e781ce021a318c1bf03821944329802681cf17447aa88e900da3f14214841f0b923f743a6816309a20c743148345059a039c31897089fbb406c7ee8ff101ea3a941328e8ca037027474480f51ded3fc677d82651e293f767ac82651fd93d567e28ff1010e01a4036806f1fba406c26881550ba2175c2c595231eaa097c019501b82c619c4037806d00d206ec0e08e5b20361a7435d954b0dca02d27f8cfc523325bdc1108ff0a33301b47f8501b8ba205542eb8593083e10a41898f811d223df47a48f911f325c1c17685751a293f76b638fdc9fe3133cb658fdd9f125b8c7a44fc58cfa3d9411c82d31cb53e3635187149ecb0b1cb4a4f558bae17242b085d102aa162c7ae8f551ea23af42b78547030a2bfa38cc7191fe13d0610381ff0fd62cc278cd5272c393aa634095e2938f227c1708717048d259e4b3809f138d39ce21484170376070405b80bb00920b5a71cc31d06891c6638c8ea901ea3c624ddc1bf0382088403d80268e3353547a097131ce6176c2e481c1037a5c9c7c69723053a3f7403a89bb01b23f1428082e1060a0bf401e866f2a96406c7b2803f0d2638e413180590e3208aa7eed4d51e82526c0348e3900e63d9413197271f1a06f47ee900d860a037a7eecfdd0d32019c0de901b0a1e466406f49bbae2639cc025848f2e4e3e34b9194d51e8206fc0e081bd00ea0364013830505fa0cf480d8f6509824034132872913755c9ea6a97131ce610a420b831f2e4b0b5cb91c5db037617240e080bb016a012c28054d5ae2639cc2ed81bf0b92070402494d52e2639ccb918ea92e4a03dc7c65725809206ec0e09724ae475c4c739804903760704b918f8d2e4b0b1405a572380d2042471c54d5a9aa1404aa557218d3e1aeab89d71301fa38e2734c2fd1cd15c4e07597131d515c7e03b83b704a95c76af1823b06fe158ab8dc61303d55b3e03a96ceae33002c07157178cbe09c435a4e69838206f403980e29c93392473497152e263842b8ac5c90ba218b4318c1bb037a18c2b89c069293539a6b888e6901f23c42b88c0fd020e3942b87ce2d1c220404700570d9f023fd4ad68f58ae173e042878f7c9c933924073ce691e22039c74f4e499c925c2674280eb1ca1392607a81011c915c1e28985111fc1572e03d95caae0b56842c6570381d638b2acdc1bf0376566ab80c5d10b9218b2b7ec18f0ade548272dd6fd2dae5c0472d80f901ce38740348e90ae03041407f80f31c0201a472456fdadae3c0472880e901f63a140348e10ab4700f433796fd2b455bfe0dd81bd16495bf6a519514ab0757e43329582adf7028461a56cd80865b32b7ccef704e63c1aafec6bf2bf95bde0df81c1091e011401356d7adf25b5ca4d96f701ee3922b7bd6f72df15bd6214841f2de95be673496d701fe3c42b7bc1032dad5bd618a96ce9cc700ac0188e62ade71a8435d56f184ea09fc79747198e32091ab77c02f0056395218dc04d06355bb634d8710add7155c3da8e40add3)) (q (ReplayFast.packedGroup 6 0x1a6c3a386bf0e2a0b8434b8311096b042425a46978e32139402d800902123d6434b962b28fa57420aec07f0212057228bc01b2a7506c600487190376070405b80b509ca0a741698f2b0cde25ca0becf81074220a47be8055001205f434e88552b6505f672d805502fa132c7bc80310852107c0de81b11082145c748807313a20c5406f49d18032006c38c867100121afc3a3865b0ebe1ba43758f9509ca0a74169866d1e5625cea8a94a3045506c67c088291efa00240d888559f3203c4748807300e23d244738ee282fb20a403f84d51cb61c641d0817c9053210403a882887430e8400588408743002c02a8429083e0e84350897313a20c6412c436186c20664acc885493a3002c4cad6d7037a551a4b9c05507421a84afd871887430e8438c805502c6002cb7a80ef1d190e861d0871900aa00240b1897292331a6448c4973847e002cb7a80ef1d363a7c8f08eac8743002cb6b805507421314023804b12e626540848ec8932b016402480290012265440994a902120274af08fe8932b58740848fe892e704247dd43a192e6015400596d70092011c02580090e3217242eb84c50ac204247dd8ec91fd226542a3816307423fd47fd87d519290d863378360932b3eec764809d1f4255a47f4497382123d6228ac21f0092009a02ac0551f12041478a417d89fa552a02ac17d00aa25cc03a851492e705f47c0949b0969237e02c82889083526c414ce910a2f03b478045159f0212d60778e9e872b0a7405d417d82fa002c08481b181e252ea0bec17d1cb60e5438c81bb0382042405a81b12946145a1cad54b1cb505f602a8e5b0e3206ec0e08029006200bc016817d0cf613f425580bd097e0b4c79d8eef1d7505f61588f3080ab396c03f87190a2a05f402a8029006200bc01688290376070405e82d31e623aec33d84ab0ab2136a02ac07f00121c640dd81c100aa042405b80b5096a0a7416988a9072a057225ac4e52a0a1a5a02ac7190012002c02384b51082139402a94a92a0a042434b44b58092011c0058009053a015442988e3020a3bda02ac055037e06f440988ad010a03bc0828f0d0d1612d42b5949b02ea3a040c08e8280ab07040de805b00b20154b6a4841837602ea0bec17d1ef9145e27284fd2a0a3de20d8c0090e320a7416988e31e5505f602d8719037607040be80090e3206ec0e081b1016e02d427284fd053a0b4c7bc95051e5622a41cac80711c506c63458dff013600240d881bb00960124b6f8f791e560e5405d829d11c6214442a951329a254dc25a951509be182429095d6872b012c7bc96df0d16002427295151f02227c1ca951323c6149ca9b45159cb601fc38c85151efa3e4402d85170376070405b882989fa135a28bc0092dbe059c7c0451581de04247e98ff50d16002438c81bb0e56145434b954b017600a40258049053a3cc433296c48a2b1a2c02d809b001206c40de80312bbe198c48088ff2952544ca8a9537096a139428b85152a96575c00595471bf91a5e27e8fba82fb00a4018802f1ef23cac27e82d30179002638c800902fa20a434b88411f1209f47954841850609d479e482982fa039c72d8e1d1c6a0ac413b8e1482fb05f434bce5b05630124770417d81ce17442eb817d0562387470a82731c42161c70681631c7a0e847168e450faa20a42628e290b261a5a414ce450f5638c2158c0e702fa0ac479596f10b0e058c1d08f431e8e1f5441484c50f563cea414cf47013a3d0c76f85db0ba217242eb85931e661a5e2ba850f1b9d0ac613c82751eea058c15883a18852107c27d966d2b410ac67cc85870d4219c435d87471f221f5415884c50f563e12158cf911f323b8c2e885d71efa164cb8585751b9d05f6b648f491e56098c70e40098e321e74004817d078a0e84158869710521eac7b8482984c61eac7a346979eba098c79d458d9dee098c77d42b187420ac437a83c5058e3d94005874d0852107ca4d8e3887431d3433894d88563058c1e2817d0ce21e747b48fc5200a409413682c71f5e5afc3d29020843719c4b79417d8e9a19c4b7980e702fa383470c879d1c621d3433885d1083e10942eb94d90b1a0f4c72283a10ae235c40b18e3d1aea1be46b2417d81ce38640be821b1c9201347b2421b8f3a1d3433881bf0ba2175c0de94d90436548c00581752e4216220bec0e71c321e743a6817d0437039c33894d91c8a1a5c71885d10bae13040b18e290b1238f4033856d1c5a561c2878dcf116a372c37d83af0f12092a0f1c0511ec905f60738e090f3a38c43a685c90bae1584712854701ce38c433885d10bae536472286bb02c61a7c71e8e290b1215b43ea8de080131c643ce80e71082395433e8f65058e013402496bf0052014411b835d001205f471a8e310f7639020bec17d03c63b3c73790131f82066c2a3866d2c42229441696d30279078e1388e571d7a3db47a895ed0336151c452882d027a071477d417d9ffe09c47ae40098e32395433e82c7046e0d7442096bf0f3a3d94028804d0aca002c0248227063e039c2e885d702fa39a4ad0858d1052086c0048ea31d023ac474b81e32bd9086e7768eeb0f5e3bd2004c00901ca39b2004c0090ae2405c7e78ed90cc658840f1d4ad11bd00260d881bb037a002410d821d13a225cc4ca8a3b087e078c3e582b0801328b476c80091cf928b651687af1d9d) (q (ReplayFast.packedGroup 6 0x3b627c8c777071d3e3643988389f1304fc0a180269f0b22ec7464f8187e60f7456c4e918bda1b547484f7d8042036a7bcc083212d3dd62a692ea9ee318f4ac54791808e1e427b6c09b0e313da6211841508523a2a7b0c52702293d7606a80269eb30e341c78f55809a08e27a8c353004d3d26225946f29020d5432d4f478bf2128c734855e9e8b217422e968a873f0bbc1cf81e490ab01b442a4f438bfa077279ec13f004d3cee19a833118753cce18a8ef706313cc627084e305353cbe14b831c9e574cbc04e826525f93c9e8e091bf04ca473a78ac1d92c36076a745d4811d1610ba786c0492b093c0602495669df701ccad04ef780e6586277ac1db03b2011c9f44eef84820ca497c4eed84824702775d503226a4c2407591c29dcf03f489a4ee586aa10ba771c0c703d53a7e2258e9e9dc3470c76fcedf1a2e03245ed4edf818e032c6084ed983ea5194767c07101b93b26225836f2b853af602584aa9d7700740bc4eb7866a0cac62547638ec6196a758d08b25f23ab603682549d4b025414d4ea3819218440f54e9f85ae3a6e1b7842e9d2f051c0ee42dd86de0b724e8c5fb13a13a460518e8d8a4259f272bc6d51cad3a2614a94369d0718340f54e81889e02cc16d4e7d818e055c0f24e7988d610ba737cdf90fde365a736c049271538062268e009cd3174c2804e638be25aa272fc29128b51db63b687089caf028c15a4897912e21c272ac44d03b139262258e489c9b14847224e49867a08cc14882d69c8b028cb57470d8e1a1c3c32d4e4188ba540271ec68d2e2d38e602c96dc9c6b1a2cae046f3801a1bca718c05b2a6d082e10596b89c5b1834b614e298876596201ac03526ed389601e94b09c4300eca6041b9824a54aa0dbc04b2b79047e0db811e811b06e40464a3b887e28ea38cc4430e31387601e95d09c33019cb154e158d025afa706c03b29053826035955e9c0b1104b404e018bf65952167c049059d37fe135925a9bfb011cad748e580ca23926f0c46712591c2e28c87250d220ba435e870a913b06ec44e423d8cfa08f24ddc49113752d1602893ba90cf01444334a3b8bde5af24e8c1d903b6023ca5c49958bd204bc22181ca92e717d43134475886a0cc423a48598bd65aa2207c5ef081d21560348316908353d40f447f38c1a05640f445bf89be179c2df47198be2073234bc56d2369114e2fe81da881f02840e6432388a60c8c1478475081e0ea61cc82ee847b0124169823c874f0ea420483a684bb09740fa46898cfa0b4411c44b3a952214c25945d7807a19bc47d451580d6535a25ac4b50a2a0a0c13891f08a2b481c13491f8896b4134827826b20ad107e826825f20950e868ed91f104c6413a1cac1bf038214520d8c5810f3105f6352871082bb019c0b34151a9525412031c859048d00ae01581511c5a387403180f71c09018e0158151132a01d471480631c6201c470680731c321a642e885d70b16014c70e80091c5a47843f988e71c7a22d472283af0d4622841cb94cf0f6e39020a8c15d2dae06f4aa3815d2dae1a5c38c88412a9613f40d881c1037602d414e84e5001212d40a883a082bb1a5c03187190ba2175c037806d00d201ac2c58e5b2a96210427e8033038206ec05a829d2a96139438c8841001206c46f081518cde25ca031c063098e0542031c151092200ac00487190376396c70e84c5097e38b471a8e250e86198c03189bb0052011c0248e091c2a2744720867902ba2404aef86b51c7a1a2435f857d0ebe39120aed4a910a654140be84e50729018e25f8e25098a38d470e8e2d0e86386434691eb23c6381447f80750e2e057435296cf29660b842c1824700c638320aec0752de905460ae800902a228ec2668697083e3e247ec8fed10aa526c07b8ea490ab01b40348f6115aa3a9234bc00b007e5b5a20fc41f0e3206ec0e086971cb5107e72d80090e3210a40dd85d1083e175c0e080b5016e0a7427286df03622d14029806d00d201ac42a83131f1a164c019866512e637867db8fbb1ea22b5474b4b458376070405b84e5016a0a745a2866312e6526c1d04b45a93612d248cc067123125ce01e897283633cac7bc803d036128ee0a8815d005600240dd81bd1c3a38d47168743168a38424e8d48306c653a20a8c02b02a2057471a8e5b0e32135c33d804b09fa5bac25541518e32396c01f815082bb00ac004871909a238a4716815d0e8e38f4287821b99161f64644415d8056134470e8009043627440ae4a2d8d32019c38b953d048d274634d96090e31086e10d871890ab00244e887190376070405a82d310a927462ed85d10b92175c7b48ff51fc22b54a694855874212d40be88510e2e56b4b8680f71d1912d67dd80f71d2d0e8604e80f71d1105f601e866f045505767148e2d1c7a478470c41518376070405a80558dca02da015c02b02fa01540848fd280ab0154a4d84b502f901560be8075096900ae1d08055037e06ec0ae802b005a215473196ef1c9a132caea8e6d1cbe28b40a8838913a128b602a885502ba00ac0168e4d1cc6132c73696ef2baa397c2ae89d18f7e39e242ac15d005e05f442a81090139215638c83a1108306ec0e0869785a602d20aec15d1cb605f434b84b5037a20a603995468d2f10a420f81bd062a037c25a415d9cb605f438c80550ce2002435f87470dd21bac169815d0e32) (ReplayFast.packedGroup 6 0x9041ef8fecacdb0d3c121966cab17090c226955b15520c94ac556cd8fb2309a2dec0c72d7216f4b3a881b2d3f020c0865017ad7230946fc8ca11dc6031cb4f4fe9984a3fa409e9016ad3f020c684558b84862aa458a8a7d051e031c57b87051e893fee1478e049b0b1f646dc4b2d965a2c4a684d63102192816020814a913702ec8a0486f9f4a0ad2381c07102e51bfe1fa8083035d0abe14782ae8753171c2ec8500869f562c694421d875208745bd87e517510c8e0059566843b0ea4121969f1a123614737809f087e06cc1ae821d1cc60bc63f28d94843b117c3e5828f064a20e441f882328a621cc2bf882110de226c17882ef043a043415a82af0e061bfc02c82630cd600bc11688510e2e56fc1a78323140a1ff26c2c3a91a12032c6c28dd30fbe3742684cffb1a115a7e6658ced0fbe33bab49c45f01965a7aaccc4e71c393f662339464835320f441a81a89f530fd40d64e05888238144938e569dbf2cb40419598965b1f6458a43a9965a0ea25adc61902de07e2596c4672d250ea6222847f08c60ea45d388058fb22ea21d4cb5b2d725b1404f843f0366090c402828f064a2cb47ec82411dbe04347d4808314fa2c543e583a896b711141218b5b08fd5b2e22b845f1af116f6a3085bd1dc635e2b64c78b0a6216640af857887530ea477156c79f4a0aba1d4c8471096200c43c83a8ad8b090cb61cced0fb233ba5adc46316b55afe13d939ead7b027ca5d54e986a25644a7483cc9fb35ae46508c3b1686328c5df8fd91cc55ae622e845f184d3fd6676809f174d3f165d4809f19dd3d76859909f04f642e25adcd2919fe2f6c5ad8d1708b23f12596c81b28c22cb47fa8df8965b2074411881b28c22cb47718f5cad5717542e38560ad1703f482848059aee20146bc8bf52d0320e422f94611dc559f6147886f055d52b6a56908d25f609c498d5675ab323282658ccb12cdb0c941948c3a9963312c1978cb0acb3032c0895655a89a045ab1dd63b035d57ee2f59654a4b723ac01f925a91a757ec9b088d3219157eeafd827104fa4d1aae1d34d11d601b41e94f819f02570c63644378bd610dcb2ac12f039558ae034806d06253ade75b8c6d06523422b0dc2d303b9561e225836f2b0d57ee85082652161578e09796a4abc312acafa804b05a9408622582312041575e32586510e21574600980250295570e1f083f515b1570604190cc8e271a9c38954a3883611faa39c69d29461e5a6cbc0a10391090e7e09473048611946cb55018886103aa3ec27f050609a49d7546da8fa2122777c0df234d3b86221946c84873f046cb94730486118c233950108ee5664ac583291dde5a647704eef84865404a3984632b3211dcade8eef2b1556f63ec8d78aa03120ca8082429ddb031c77655b38f1e056c84248418a6221027b0c0c91ec156be2e38e54ab371e1c6b755998fb2328aac8c351079151f641a81aca8e751f4a39558b8fb234aaac3c2c1085d543e86787d1219551f6a87947c80ab015416a555583ea01c4a325203810e23ac02081d4a21b0b9c9a1504fa09e443407e9202aa9754f471182811c6d54ae1fa952aaa7b387c7bb82851f1554ee827903501d64312a95c083217d549e0358172aa47242436c550f84865404a81c7d91cdd54061a08df6a9eb412c828827b20ad20de4108836a9d31aac0398258a9ab01a4043800d01b1533e0349556a98356449a654bb8e32513408654b1a96209e413692e0a96342241309086a95b52b4137826d212952b698082852111528e32086baa9370d4c2175483826a07caa34c7050c1e0bcca3487d6a8e73f046cbc2430fb2365a758c06b02f1090e7e08d9504860fdc5898ca1010651cca4184651d61520e7e08d9528e651f622584809d6334a409e83291d6151ce1a093779bea1f846fc42439f82365422582431f77118c23f4243a6ee30947dd8fc11b2a20546bb8ca11a5204f4063832907c2090a7ddd3771aee32847e08d9506760f847dd4833919e20caa2dc24f062950de036929ea6ef3f049bb8d94a77701b4b0c538b87c24bea9bbc467089611fa92dc015016d46d60208390a04b11b4a374e498dc63922810c0ad05a9406e2cd9472a02f212c063887905dd0bce38282f2a0271f946fc500582ae0e9274bc5fb1d2d3ffe30994fc85e7032c1794ffb8fde34a27facee318493fc60ad878f074d3f860958fe09fdb0bbc20683a29fd32c4c6948c251cfa35da09ec13d1aed3f8604d81c69fb357cc7714fd38d461e7a7e0c7e51f813f3e37282d89f97149c75180c9107516f6a3080c7073f0e7c2de81ea9f8b57cc7514fc18fde37e27ddcd29184a04f40638fa8827b32841208d28827312e42c74003827a000c09c4fb7844a3d427d7c4ef27f9290e2e09674873f06d4a308873073e15fa046ca4714862ea40468dd29dc7184c7714f5d99de398c5d44f4381663d0a41dc83b10952dce4068870965b2f2c7318b2c96b732c47318b5a900b2dcc66246d388ba07aa286c1bf06a651ba1a6c0d71eb9050e0a196aa848747fcb4c9396811b032c22b828f064a11043e481b30be2027c4798e63107220fc439857f104221bc17782f1069a0d3c08682b5055e1a4c12187010a1a1b4c017808d10093a0e063845d1d053ea68e2969925f53e96437883e9f431b943a74b739cc62dca7ccd55500164fa27cad465011e))))) (q (q (q (ReplayFast.packedGroup 6 0x40ba773d3091dce422abb4d769272e4e7c14290b0aed35da4864826f217d5da6138826d27a15d6e03880732b2132aebad8caa9ea311340dd94811ea210babb3c0ef01ee43aa655ccab06520c946194cab99560cbc62157658c9218f43bb5763aec60cac19a8bb2aec72f4c1948bb6aec34594156935eaebf178c2f085df1b5d3e467378f90aebb0cac19a8a86aeb70cc41958335185d3aee00a8eba83db18340af81ecaeb311241ea847eaeaf2d14b46957b0a095d562d081592cea1fcaba9c34b2e915d46abd963903a90eae21783ab06255cee71685a128db0564a364de38d021de2399c7331bc6354a399c7710e650d8601883608bf717ec0ed54f5ae7653d432d574fa1be1ed486c574d80e205d2900c56f240157c600e800f2be11c0e06c870286b70f041ad40ffaa1a40ec07f90c4ae8b5d140808107206d5d168b880f921a904f6034813d01b5553601f954c84870034121570d801a002c06d56b58086021a06cc01d002e03623b1d4790ec61772a7ac5170042036292fd4f5050a5c3290bd1dd242e09f4a7a5259a4be49cc1329258a3e747cc8ee8265242d5a6e9af87c126c10a2e04f828a86b704943b2835aab17183c0659744839f10ec2f581ce9e8746a44284ee3889e3d0a0f2c1a72d6a0792145c229066e020c1f4828a97370e5c125487181425954207486584ca43b240fc45f1dc520360968b9a8ba758e42e947338ede352a1d1d69b08fd0aceac581e885170e8c159886d10e22194406828b0e7e5aba1d1c7330e720a2c40f96ae85c70b8c1d155198d525462ba5c1312d4940167ff884911161e248025749851e10e440157478892308a740c6e51d0140161a583d920095d16382851aae8710f43e957418c9256ea3bec67f0ef95cfe33e86e8ae7b57cc741573b803e006406c549f803a005c06e490d875e24321d2c3d907491e6e29b879a9bc71dcc6f14fe9a93e38a2498c45b1fd21e3c0ad8930ae7344dc98b81032609566e3c4959aae6f007400780b6ae6b007405b4fe98c163fa2b99c09505b52e6e0988b9a8a37137c290851aae6305340979246ae5f0d5c1e6572d88ce111c24053779bee4ddab95c0c91c593a362f78e8cae531a7c32d4b5b88d62d6aa77d4ef107920c60238830ae4f1f646aa57118cfa5c42b91c24d06255c86148947f2e370b5cb8bc0492e2b19dc11d481f90ca207ab89c27d27a15c46021823aad7b0cbcb5e570f8ce61aec3248778ae1b09e48f34ef78d423bda0e5c43b0bd604cc0e5570b80820522b84c63d0ef15c1e0289454a8a719cc3bc49299252514c7145703801e005c04356ff8092567ab7cc049008e0e2ab7bc7890f1637b2b7ac0f121155bc68b890d501ca484ab77c6bf0d4e1c42b75d0c50e7e4322b71d54700ea01a426b56e18016052ab6fc0bf28d120a618c882906295b7600a800b01715b5601080130169540e309846103d10c8e191954685e31184b8d408daa064ddca81808d1bf20bc4a81cdf7011a540ab69c4452d055b4623696d08ba717e428485d30acd5b4690180d700d607cab67d46900860e2ab66c4452d970fdc23f408d888a5a0c0464f2f8c961a8c7978026ad8b440c289905cad870a5c0548f34abe302e40ee4ccbabe2332ab5ac835109159c62d78535296f128ca5b55f1865e31b2adec6ab0f35554603b8316aa77088c1108314a9774f4c9ab82ad22bd520eb3883a2a8d30e2c7378238a02f01a4aa34ff58cfa1baa7f4c78f0fad3f163e795f09e630324293883b19613b963388edf8d76379632386ea9b0b05b40b480268d831b0403b83129963116475148058f9a3b92360c319062608763539618811b087404683f71f8116f684a908904ca421a121c00b01b904f60068086811b02342228fc0811b3f040468243196216f423396c31bca1704aaa9465018204f405186c10bfa36146db413d84aa3b7c8179133240604f4a5d88049bcb076c6f286c18d823fd26f2cedf205e3ab4a419133269a01ac09e800f008201140bc91192d6a1f646f245bd848632c42de96c3069e028c14796cb1fd23614a5386c18fb23f12046c09b0b7a02347e085c108ce3e52046c08d1f810dce475803f002a02d2046c09b0b7a119c5968373011a38047ca86190f3216d4aa885a726721e8499d408d84865b0c1a78cb12b7a5b2c0468df9027a37443c49468811b1f640464373813616f410e8edf0486119c1c1837303b21b0276fcb2d1dbe3cc2360c1bd2a7610bc3609016aa77173c709955511d5405e05d8091016a0a6c025944a8b7b090c658834f2d862cb41479017088216f4b66504faa76413c07280f122c5376e2d38ddaad731dac3fe41438bfa11340a14de597522c540978de4a9271d7ca498776ab7b56f46bb55519bc61f646f24fc19f825542b23c78b2c8d59d642494ef906a06aa79ece01089a06ec2fe889d0de63cf472a4e6f87161a041c74d9588d60f2a10ec21d1cde0874a7787df1b2953be10e94eea027117c06587050c1e148426f887c924f110415a89270fa539e61a88e789b2b404c6ca48418c1a166c420546b8c1e51aab36c09b294d562e4248835034d3fb649a87d69e63020c6504e7d9e6210ba10ec21d089a556c73e96cd184939f6b62834f2cda0874ac5844d2ab63eec063828f2d7239f4b3a884b109221e44458fed1af25a4c6b34e7d9dc639f46bc4fed82ae) (ReplayFast.packedGroup 6 0x3dce2b68f728fd31fa4636584f99021f6463f584d80b600b4c25c1990109611e3f587e119515ae61348f8a8e033f0c33698491ec6019c34c82190912171c2ea812b0a9a38342b3889f0e2e544cc23890b10c21a8c2b590110f320e5c12587050e025ae46f458498f9a1aac1dc8796b08f1f343ca87970ad60ee44858f62b08b1ed48045843808661061bf983fae06053ac1bc681306d31b66398c6d0fba31c2c1ec7b11f8560ee3e890148e271f3c17f8712aba70134ae947adb04a378c3d658258f526092c1cd6b9113d581e1369606b06f1f34b0196ab0eed14062ec85c70a060ac428058358f46391ac19c2e91a3160c62158419046a08ec33e82dab05f0b9c626582d838a3c5ac01d729300560ae2ec85c703c65efc28347ad8f5a3eaac08c7b520513efe3e68fbf0f6260447e847b18f621e8c7ce8de31f991b6635e871f0db160a63d18e42b04f0ebc1255729843e19dcb9458258f42405242bc7cd0d52215a7bacfab1f3a3ecc76187351ee9608e01895b4af331f3c3e684912f31241e7ce8fc30f7a3f323b6c9070eda1b5ac10c7430e523e4ac0fc389047960763e6981b8d561e52af2c04d2bc9605ec0b8f5f1bc63dbcc0c87a31ee560663e69810b02f12443e785d9085a173c2e3821f0f5e3dcca8c86810f763dbac0acde31c85604e3da8e42b0231aa42c08794b01f3f343dd8fbeb01b1ed47e6580b9fca1e8c7f358098f46409abf7c7cf2fdd378e3e68de2b00f3e6c3ad8f969bc70e046f158059ec63e2c3e7842b08420c4c753871b15aa1a947ed58039f1604247f7580181f63e2a67ec74919f925763e687950f2e15ac1cb90a692af25743ec8956a14f429c48557298f9e1f342489728afff012416293e8affb1f3c2ec842d0b9e171c7e88fb909225462bfdc7cd0eed5fe63de8ff89feb1a0c3e68ff4afef13bca8a4ff58aae1dda67ec7cf058e3fd24fbccfd0f0e34024f8c9f70f0e27c2bfacffd0f623e8a7dac7c30f523ed2beed7dd1f4d5fce3408776afe319f43ab57ef8d4a1c6abf6c63d0f295fae3e787cd043e123c341865aafd3199c2a284e709315f9e170871a82fb1f3cbf38f4f1f3a1a34aef91e31f621c740be57e789221f3c2ec87cd085a173c2e3821f2fce546432d86a52fd21ec47e857e9abbe1ec481357e78cfa1a04bf2868d0f7a3dbabf2c25b2fc71ef480f57e18d161a347ab57df8f8e1ebc7da57dd8f62402abedcefd1e0a37fc74357d984d6019c031422b854e08aabebc05f04d60b940315151854e454212ec3b704b95f5622481d4afa71f6436b57d189ce19a4a9b80012a295f3e33b82c7046d018e3468062af9b16f413e827125c13fb6309845f10ba1c144268fecaf9704bca7795faaf93111c1a08480af8f1b943a957c58c2e119c0fa57c3806219a447d56ff87025bfabe0c39711415efe1628b44af7b0b14786490b8d3254ca447c4ef006e242c447418ba1ae062c83c52fba5ca4bec131908c845f00f41174dad889217ea671cce30daa36b2bddc5f32ada157abdcc27f04f24d8a12cc06d04b15b8600b96e0acaf111cb2b57b78bea571c313524fa4864934922924f04ea134483042dd8896108c16e55f39dc257cc0f456c99c5257cc3f9525f80e653922bdc7870af5485e92f9216ac3706ecac385c72c35551630696c89b2f17bc6cb4eebaa8a3baa8f5c26b23d51bce0dd86f283db11640f657b58892556a105c43b04155ece214802b0d92105c16d450b84e2142ab53c63d2d4d479603891e4abbb00f4aee457388c215caad7c1bb06fe56bc74d57b184ee097c9e057af803a052abd6c43f03995eae140827f04e642a2bd4c41107995e9e86282632739181630286070c02308233fc67f09555e9608380f520b95e8e87a80ed24555e8603b955e8da7031c369579fa09e03bc07480f720755e76084810320555e6e00a800b01695e66356865aaef35b740ed4ebd89fa3af29a8d3512ef2412408491caaecf09f413193c0a0ab5d9cbcc810920a9586e225837f2c355e66bb39224af2f007400780b8af2b13bc89e579384be09d485b578b843e5e2abc8c4d7091e129432d554b91a63a6c7c58e1f04e23d2aa9ed54b2a795e160399784aa7f1114a9f578f812a10ba74bc44d1d2d5e36845930d04e24be273cc1bd1cf1552eaa5827f05063eaabb4cf8903b151f6a3e9768af17088c16b57898cfa1bc2bc3c6c900555e16b4c929f26815e0ea55838caf034314136939cab5319e4ad486f0aed719cc33b838c96e31e245b8550da06e42fc08190d4a1c740ec87784ef21c53b9e77380ff81fe5434080810b20693b9ebb58ee6a8fb51f4bc0826b050242cabc0d47d2172099c86c577f829651a2b74c6412dd15df60508b1eaef719f4ad856d98c7a5b62bbcd35101de03dc8485719801a5c627d7cfaf281d3af633d8ebcad47112cb51435386a60e4abbbc04107255dd6208838aaee7471498b80eb226d5bd6b7a97712ee644f22cec5a90b395dce0729090aee303ac078902eadeb472c88480fd20914d468e196f526112bfe051809f164d16762ce85a315fd3a6e1bc8e9a95172a2c1ee8a8c9ebb4d44bb9977104ca09f47ae5773a6a20a141378f5caee3428c1389348a6a34d44bb8826104f23d72bb8d3af04c643629a8d37126a209b4854576f8cfe1ddabb6c6870d695daebb5913d01f64242bb5c1030212)) (q (ReplayFast.packedGroup 6 0x96c7134783838a096c71382711ea601cc365d5a10f05096e02188e8838b096c7de81c51ef6042c785439d80c2144495241c584b6071473285012fc9071612d81c51d8a580c7e6804d1f7a14041ce8f7b1eca3f1c276951a873b026c1ce825b038a3b14b01804d063e60c41bf8906873b096c28087cf043e19dc1ce8fc7138a1ba20e2c25b0832171c09586cb1f8e0ac473281dd0f1a1f640e28b468f1b2d240e2c1c51e151b2e12d839d1f861a2c7de84ad09ae1b2c31e86810f1a3f444d8895d1ea526c67e68fc302560ed43de8f748f1b096c1ce983c8d970e7412d8fc30d961e0e3d88fd08d97096c1ce8fc30cbe3ef43e787cd043e1b2c32d86ab0d463d4c0ae8fc88d970e7412d8fc31f7a1cd43648501136a26f42768e651cda1d5a1cec25b0a021f3c3e6821f0cee27141ce8fd10d3a196c4e089b50d9a26f21cec21f04b619dc4e28fbd0a02613c2768e651cda3dec39e8ca72de61e243c390a71ea5096e28084890f9e1f3410f825b00760e74334878d0cee26dc2738c7f136a26c464095150cb6227c342869b0d3a1adc63e87230d96409c3c187fc936f1e3433b839d0cd2096c01d812b0a02087c4db97fb0a7e5aac47d8de311523e8c40b8c55190713447174c5580b6612a4dbc12b0f9e1f342e385d50ace3fe42a697e3192626dc366865b0d6e32423c6c39d04b600ec09585010b8e17543c686810ace31543458c831ff215346498c770d9a4baa641d5b5293a3b5a62acfef202a139c2a68c768f1b0e74334825b0076140424487cf0f9a087c7058c551fde139c63f89b513623204a8a8c7d0d96196c44f87230d0a1c5c80887fd0afa1a8c7b190190f1a228262ace0b073a140462a84e70e6a31f262ac68b073a19a412d803b0a0212243e787cd043e31547368c831cd61c7c2778e611fee31fc4da89b11902227c365865b0ffa1a8c3c18ffc98ab1a2c1ce825b0f9a3e0c39b8c549c171c741ce86c904b600ec28087571cda320cc218fee990719a434586b5120252a4ada8e611cd50e7612d85010f9e1f3410f839d1fe619f4374871d138a3fbc3458c55a5d614fc2a687771ff127163e787cd0a471adc32d89c10fb227121cec39d306e0e7425685230d62134a291c25b02560e74b558501095a320c73d854d136e13542698cfd28e90e7612d8501073a148c62a8c831cf615344db8cfd201e39d4a3a80491d8533f63e787cd043e0ac433e8e710cb61adc3744c8389d231dc2a6901f1c16058c80a4c558a020e74291825b0d163154274891f18ee1d0c394854d1f2e408c67e901e98ab096c280839d0a461a2c73d854d18ee14ac97545238f9a5fca1cec25b025614042e385d50ace0e742d7852318aa393c2d98c970a3a320a727c7870b66328c28e8c8a98ab32043c38c788a471a043e7852305621bc41638c551cfe040c7cd4c558f9a4e34c0e87951f163d8c35191e12021148e807938d22010e7629f868b0e7e4baa12dc5010b8e175412d960318aa14fc2af8e4f1cde00dc27489b51902126c2d785b3113e52a463c8c7b0e2e24043c3839d30aa5f04345891f0a4631d2c2ac7cf0f9a087c33b865b0d3a1adc3749100873b580c76b97c12baa0e72be0d019303a1e64be08f629cdf393c12d96030baa171c62a855f0a0239bcc21c4e7309d3b5e345873523c539beb018ed7308614fc73795d306fe19f4b1c8e75201e0b147c78e35120223fca54951311f612640008521254939beb018e7b1dae61541588e6eb0ab3eb43de900e9cf7407c1588e7ab087198c33690149daf580c02695d5073a1344761439d89ce31fc3e8839c9c9f096cb018ff91c9e610c7f74e4f84b6580c7fc8c550a02393c7f98ed71f06615473597e5afee5f92c2ac4ef2a371f4463f4ed78a7e393c7f9868b2c063fe4336804d0e6e1ad448088ff29521c5cb008ed71c5d315612d84ad18aa546c26b96031ff2610eaea87b8afcb12b4736867709ad546e62a825b0a02546c7c197e51cd65fde1629580afcb3154280825b1c9e3fccb018ff909de5f8e63f876f18ed546e02698412c063fe47d1951b0f7e3faaa8dce4f2c060134a8d84d11fdd546e7d1868b2fca23fc38b8ed7863e021c034806d1d4203ccbed4e61806e5fda727d6031ff219f4ae987b98f723e8a62ac25b2c06013428087cf0832108462a84e709d2393c33b95d51dae51d41588f650dd2398472e87471cee11f4287847318d151d633b87cf0f9a087c80f8e751cda3e3ca3a865b0d421a6c7b391e1203951d64db84d10a8a400a76bc04d1d8719dc76182b11cda38ec0848f8e9d87380c73a8f6502123972727c4e909ce580c7278e6f2c060ac47d697e3201d39be7308e7b0f7a39c2727c4ad3086135a705d0230a1e31d21cecfb3136a1f3c3e68421084e087c33b865b0d421a741e58f6f20520e746304c558a02613a12dc5011d96393c12d8c5518ee31fc6f1951a84b73b2c72785010b8e175429f85672d561a047058de31da2096c7614e4f89ce13a476982b11c9d382e64085af18f24e343c38eda84b71f3c345825b1c9e247c38e87350dd23b4a12dc663056239b47698ec109ce51d412d4c558a023b2c62a87cd0eee3b2c20c8427071e08ec02180491c1603f47274c558832171c21385d50cfa1a047378ed31dae159c2738c7718fe1dd462a58518f766142c29ce3b05063e3ac28c7c71f65) (q (ReplayFast.packedGroup 6 0x5ffc31e86811c0e390c28987bb1c661c4ca59807b1c360c74b6d47138b0260d2174c473136e389c2738e370e461bd436485010856108418f87130ea2344463e82e9062a54f403a95a11bc660a472349b780862772174cc7d063e1bd421584210632572c68882e9136d27760378086926f1a1434d869d0d423f8c7f38f570d7a1d6c10c87fc8f731eec80347b184e2016403147859bc61ac4c12471385c20b9cae58e1a8e030ed4242980a8d975bb47f14567a03e1e8cc0c91008a2f1ec4bfe4473838a3f54b948fef08e607147ea97291fde12443e785d9085a173c2e3821f0d0254646f197f489371f3cbc444739ff21e8c3dd8ffd30323faa0e2c501038a1b2c24d84731fde145c3da8ff88a2f198c3e786810ace3e0c4838e6d1fe639ac2778e6111462424380829d0db23fdc7278f5b04e209bc28b47018d0208e470a80431f460a14717456785060a0428bce2f090a3e8a239c49b038a140433b8473120e3e0c28b96032ff65aac6f18fa304fe320a28bc49b0a0211cc4838f83056239ac0748ea11ff2145c3dc8efb0f423ff228bc49b1ff2140433b84730e263fdc4838f830d921b2c0e2842b0842171c2ea8f5b062a0b9c1338fa32baa3b2c2b3854d1a4227743ea985488e719dc24d86cb038a1f3c21587cd0842171c2ea821f1fe611cc7fb86910d7a145c32d869d0d423ff47ad87011cd63c341628f83062a0b9c13482671c5e3e8c12d84852baa3a847fc8ecb0ace14646894701843219a42448e61113e544c3fe87851215145e24d8ff308e63fdc35e86cb0cd219dc28080132b0a0a7428b8e6d1cd613bc7308a1d142a228c37c95228a2f004cac2849b1fe611cc7fb86bd0d221b2c33481c5091210ac20c85c70baa0b6c28b8fa32baa5bfc76585671ff215347068a33126e60e228bcf83003610ac210827f04ce38bc7ad825b06325392239c49b1fe619dc3e7842b0f9a1064210821f0d36196c00995850a2e1d2c7c182db0e023e8c23e8473122b282c3ec8a108e03126c36585c70baa5754b7f8ecb0ace3fe42a687d11465145e3e796ec89371b2c0e285010f9e1f3410f849b0e0219dc34d85170cb6004cac287130e2210ac20c874b05b624542738782922b1d2c7c789151e6e3d9c13488eb1c752456755851113611c4e3e787470dd11c06365870109ce13a4389900f056239c2389c71309361b2c38084e91cf624541588e5d01ee392a48ac7130d961c0427381c51f1e614c140826b1f5a3d9c1da848522021e8c80f47138d961c0427384e90a02241c8078e751cda1a043da901e8e03126c36581c50a0212b438089bd122a403c3898e651f163cdc39e8f631b76099c26b8fab090a60ea389c9bd201e1c4c737c30501c11c4e3898f630cd23a9ca4788d91cda22b473894a91cc1245625684d7008623a438085010e7e126c737948f1b4a39b428889151c9539be380849b1cf639963e7842b08421c4407086a706251c0624d85010e3a1c0473282b1120e39c47378e4b1cf7071479b8e7b1e960a0c12d8e1a9cf70714138826b04b6387a732c7010e3a126c0e285010f9e1d5c7278e651cde39ecbff8e5904e2096c7014e7b885610847478e4b04de0b1474a957b2b5e02ea737c511073a36a445788cd0fc614ba732d00f1ce201241628e6d27d21a0475390150a221f446d34701895a03ac3808757122a3a9c12d84d6922b1f3c24d8e4f0d9603ac79c889f2a262452727c2ff18ab1a9c38d49158f9a382c485856b122a230c7da4915838a382c1388de3122a096cc0949158f6a3aca380c501120e19f424d81c5122a382c38082712d711c0670581c518aa09ac3808e369c173d8c3da87c31ede378c7a74701838a09ac1338fab090a574c80a98251da21c0480c4c559f163d2c70f826f0f6a3ddc2428f96936f3a9c749826b1d1d24563e696e50f0728743ec8a1a8937126c3c18e3f122a26dc0848f92936f19dc73680fd1ced245625684d68f07126c2ec85cf0b8e175412d94d301ea3c6a24dc6cb0a02143c24d89b7122a26f480787291b4a140436584ad0936143c4db8915137a135c2748e752fee1e0c4e2c06d11d526f63e7973e936f1404365849b136e241c3aa49b78a021b2c3a7849b8a1e1f3c3e6821f0cee26dc33b850f0f9e1f3435086b70dd224547b38861115a1e0ca548e6d1cea00dc274849b2a2a14fc3368777203d1e0e2158421062a1e0a48ac4e70e4636923c1cf671f1e1cc41738d188d9714043e787cd043e3ef43658fc30cee1e0c7e386e90e8e3f2428789b10f191e0e3658fc31f7a1f3c3c1871d0e465bb47e447839f7a1e0c7e4850f0f063f2434889bd122a22cca9b805300b627123c1c7830d921b2c7e186771f7a14043e7842b0f9a106410f869b0cb6004c11c8c551cca0b6c276874b143131563658fc30cee1f343e7869b1e6e3d4c28b81c51cda3dec13489c5ad6a389a4dec6cb1f8619dc7de85010f9e1f3410f895d09da39947368f7b137a1a1434d86a11f923d4c35e9604937b1f3c3e689b78cb626c651487d9145525766d28a150f1b1adc32d47838d963f0c33b8fbd1d3203dc0758f7b1cda3992365cfbd038a1e0c74c86cb1ef61ec47e880eb1cca39b43408fcd0f7a3e743c698491c4e09c47a949078f9e19f416386f08f1b1214c0646cb85020a0c1358f9d1c4e3d4c03686ca8f0707143c18f9d050a) (ReplayFast.packedGroup 6 0x5f4265849a885b01fc215842d084254f4141954a88e7173c2e3862c88e305f4bf581c50d4e132c36486850bb2173c21085c70e3a1c3c23885b32bea141cc158f9501be11cc7c58f6304d26012239c65f08e638f435a82831e9511ce47f8717020e5f6a238c17d09961b24238982b0ead11c60be97eb038a1a9c26586c9168a5c1cafa82e92f7e1d5a174c42b08320b6c74b834102a63bf478b82710fd107160be84cb0d920714c1595f50b660a243a7825a85131cd4391901084b7096c6fd87e31be9096e3f68df6838b04240be84cb0d921d445a2842b08320b6c25f807f2fd61a14b83842d08423dfc7c98f8b0912016c28786bd0e46197c0b39537144a54f4aa588ad2dfe1aacc03870882fb087c239850104b601fc1749729038a05f4ae586ad00f65e6432e86810512244c17e94b309ba16042ca84711f7e139c28b85672046144c75945678ace144cc0445678f463ad228bcc7501062baa238cfc3202a40447539019090e00c427395150d7a1a3c289875b29a2284c31d428985d25ca412d84730936087c174817d2f321a04b94825b00fe11cc0848f970f461374c0c8f9a82fb0714174972904b611cc238849b0e6a197c0be8f7b1ea601643d8828905c25fbc7e4417d88e6071412d82e92e5211c424d8735304652a44808e3d1e960a0cc0b817c893704247c5447188e20ba4b94825b08e6140407880fd1d4e5ffc738447188e20ba4b94825b00fe13742ca8fbe88e3096c0e284730e6a608ca5489011c7a0ba4b948e0a838b096c239850108e207147e384e91cea04247c797ff01e23aaa0e2c47105d25ca4248825b08e614043e6821f056219f448389bd09361b74bcc86a5038a13a47388e771cba396433188de838b087c174867d2e52071428b8fc288e30ba4280842b0842087c2b38fc70f7219f448386f52f323dec23883151ea60b9c622456785d25ca4248825b0a02159c8078907300233f22b3c25b006201fc174972909ba14043319505113e52a438b89010c4232042b389bd13ba1c74bb645678c420ba412d85671ece1a3402c95bf072e1e2442b91008acf0ba410f97990d02159a310c2e904b614042388285120e3eb46f1856688e311c4174972904b6087c7c58f8f04e219f4bcc8f4a88e30ba4b94849104b614043e6821f050609a48078f63137a126c35686dc85d3096c03f84d704b607147dc803108e6140410f86770d963f7c33484e72a2a228c48482e9053a11c43898fe288e31c8caf342e9838a3ee423986cb1fbe139c12d80310cd2545444f87170cee121c3e787cd043e58dcac280130cb61a7435089371fce3d5c7f2960707023e7a12dc4730a0207143e787cd043e0ba433b97291f7238ac23886cb1fbe139c3898fe312ba096c31047138f9e1f3434d87830cb51b2e0e297291f7219dc23985010f9e1f3410f82b1137a399c27487830f1911c60e282e92e5211c47bf84730a021c7439e89bd1fbd11c617481c52e5238acb17829d1f7219dc23985010f9e087c4838e6d1fbe399c33484e71cc2228c48484710e3a1c8c36544718f9e1f34af38fe30d361d2c50c865a85d311cc0e282e91c5611c473381011e1d11c623885012fed11c623981c51f723f6c0218f7f08e23d5c8f5870191d23a72310c5131d3911c60e284731f723f6c3108fdf1efe139c280841908421c047cf828108e23c3a380c1c50e0118860e28fb908e614041588907137a399c7bf871d1e7252a448080e91d3a188479b8fe32bbe0a043808f9e8c433d5cbf089b685d311cc280821f05d218843898e3b1c4e0ac433e8907137a277470197991c3e1c7434389b71c35277624884730a021f3c3e6821f056219f448389bd2f32196c38e86850d4a39dc7c98f6b136f09ac48f47b989221f3c3e6821f1f8e3f2433e86a50cb51c4e26384910a021f3410f98370e261eec3d7901f205226f424d86a90db91c4e24887cf0bb210b42e785c7043e400c804867d0f465464805462185d211cc280900f0562241c73881031f150ba624884730a021f3c3e685c70baa087c17487130f723f0c80884e70d4a196c3409015098e40042af85452002173c2e38f170c5218846d547b98f723f24263821f0f9a1f3c24886a50cb61a04c0747b980de087c4db97990d02131c4ee89130f72408a4eec21f136e5e64340847309ce27747cb90231e6e087cbcc86811d66402423985010b9e10842e386291e3a51943108c7b18120a040f08fb32bee3bca4eec21f136e5e6434085d50b8e157c23984e70a0201bc02189dd0a9a151476698411e263e1c20c842114163e9c238c47b08e2319a4eec6ad18ee52cc4ee87bb14173e1c1408fa693bb173c2ea95f72e0926de23984e70e6a1b2424885010f9e1f3410f89b713ba1a9432d868114163dbc26387bb1ebd282e505826b1f2e1eec2638f8694171a3435287350cbe1f3c35a8901295256d400097e700c527767b58f930ea209ac63e49b7936e11cc2808f1b01ea040475797ff1ced26de10f87cd0f9e1244352865b0d02131c3e098448e270ba424887cf0f9a087c71b8e3f0d4a196c3408e430f461eec72398191c650ba623986bd0e4626dc71b8e270cbe1a1c27382e91c3e1c4c701891f1e72227c45189090dae03ac70389dd1c360bf4ae549dd9c4e121c10c826f0ffa388c3b598148e2711cc71384e70dea140421584211cda)))) (q (q (ReplayFast.packedGroup 6 0x3fe43dd87a504350a263d987c704373ff434e8fee83c7086c0e28fef03c607147d197f91fea05f20f1c17d05125fac0f186ab2e0e0e04c088785051305f4bf581e30d4207147f741e3838a05f40f184cb1fdd078e0f181c502fa3ff4b8383810f463fe212dc56b23c9086e265817c83c705f40e297eb0d3a3fbc0be97070702086cbf586a30d3a05f40f197bf038a5c1c5a28f5b1fee60ac7f9871f099a57d471785b304e20ba424d421b82fa5fac351869d0d5207147c18fd51ff23d6c7f78ff70cc25b9a0e2c17d04b6133414481c502fa5fac21684710d56086c28081e30a2d086e0be83270436128c0be97eb08e21a8c35482890d6207142a481e30eaa26f22a4cfdf0a1e407228bc5571e9609bc7bb45019ece09bc7d64471851210b4bef82892fba10b6193825b02fa1a0c2e385d5090a10b2193c2890d62096c0be8b452fd61a0c24787cf0f9a173c2ea84c32bea1334c1584710afa1aacc10919d0b120c9c6488c871932140428785991fad0c9e2e7817d0d06096c26184cd0baa5fac23886ab0b122d1414486b12bea60ac3e7848f0f9a15f48ce982100a20c9c28b8ddd0ac63e4c80382811f621214ae990230a923b522b1c17d04b6130c26697eb08e21aac14483270a1e3f5c3d78fe68a2f14042878fd71fce15c49a68ee88a033f8c813856d200d0c9e144817d0d06096c26184cd2bea60acbf584710d561f3c24787cd0afa173c2ea858930422d14358919d1b9614046eb8dc32e0e0c9c1278d690f1e166480543279d5a3464193945d1b0d14067bf8f9b0ada3e1a238c17d2bea60ac341825b099a130c14486b12fd62d14215842108e2608418a86af233a145c2808f7f1e963e4c7c3826f0a1e3ddc6e184852ba63e5c2a48ec08a2f329c6438c4d0e0a401ca5587bb204514060be8b4505121ac4afa982b08e24674c10868304b6130c266826b0aae3d5c7af8f6b090a574c2878f6f0ace3afa238c17d2bea60ac12d84cd09860a240e297eb168a173c2ea86a30b1211c48018f871ebe402c372874304d632643c38ca688e3173c0be868304b6130c26685d52fd61a8c2c495f530560a240e28b4508e2145c28096032ba66142238c5cf02fa1a0c12d84c3099a1754bf586a30b1257d4c158289038a2d143e6877708e1145e2e7817d0d06096c26184cd0baa1624afa982b051207145a287cd0a921ddc28b455784d60a047a745019d8e3b047698edb0a023afa28bcfe5203e3e5c8148f6f0a031b943a1856d04d63262238c7bb203e3e5c3728743192237741358f731ead0a2612d81c502fa5facb838683168a123c2e784210b8e17542c084cf099a403c7ed90010562078c7388289090a574cb0d90150ac63b44afa85490dca11c428086a3203216242b6982d173114067b18f8b0856108418a90110e620b9c68f4471a0023f6c3e787cd0b9e17542be86ab202240642c4850f0ada3702144c25b02fa133c0e2900f03c63e2c26690010b023f6cbf58fab05123d8c35587b320310a26133888323c24064351901084b707140be825b2f7e078c71d80fd1ce9096e12d81c51c76387c15881031c05096e0e2810901fa3e3c1588e5c838b05f4bf58683043e1b240e2825b0a2e0a2471b87350a0211c471545019c3e38dc21584212f321a9470d87511c7e0c54135982e88e305f45a286c90856106412d82db091e1a0cbf581c50a2e0a2471b87350cbe14040478e1f0d0a12b42ab8e1b08e209acbec86a305c2391c4738ecf1c1d155e28b81c5051238dc39a817d168a1b24215841904b60b6cbf58683091e1f3c3e6857d0d561d4471f8e470a1e321ca9e96ff3051140670f8e370f9e10ac3e684211c0e5f5c70d86ad0afa38ac3a88e3f06321404c19428985121b2412d85170c421d5c73242898d9210ac12d851708420a243a885570c420c642808d19190e0ca474980f51e0918860be805111d1155e2c085571fc51606261817c8aaf096c28b86c90ea20a240be86830b8e175426184cd1fb63dfc7eb8557190e0a047cf84852ba63f9476385630acf15246e1455782fa130c02885130e01145e0be825b038a5fac34286b12e521a6c3508557099e11c2280c5110a1e3aba238ce2b1c3e38fc70d86bd0a1e0b9cb0a886084b707140be97eb0d061f3c3e6821f2f7e60ac12d84cf2e521a6c7158e031c7e13b4391850f12b9096e0be982b2bea173c2e3957308e21ce412d447182fa5c1cbdf982b2bea3a5c0e28b45068211c426685b302a6384a238c17d0d925fac23886a30e9d11c60be982b2bea11c47da87ad20310716364817d2fd601fc0e285010d6e136c352874e8a03071403f817d2fd6140428b98030aae136c2e785d50d361a7435085890ace04247c38f7f1f36143c2b68dca8acf173c2ea85891f263f8c81390071ed609a42b68c988aaf1cf43918f8b0d363e4a28bc1c500fe05f4bf5982b2bea11c428b87230aae136c35282888aaf1a6c34e9027200e1ecc7d84517838a173c2e3862904b514060e285cf0b8e18a439a825a88e305f434180510b8e1754b8e442daba6158a0e2c17d2fd6132c0e286a708e210b4bdf982b2bea16cc2ab8739093614041388e0a8a031ce4738901509da1f446dd449b994e32943ee8c9e885b11c40be97eb038a1a9c25f84cb0d0a5c1c239849b0e6a197c21686b5193e23fca8981090a4a3dfc4308f4a8937) (ReplayFast.packedGroup 6 0x984b5f40bd8746120a012c51923950086334888e803710ac67e40138c5e038c2fb85f30036008400984830f1a0cfc06e8de10049004e00984770c5e038c2fb85f3003600843c6833f01ba07dc012c5b1136225f40f080250c95004e07185f50bee008400980b7017a006c010964f01ba3baa05ec0bd0ca2190c37887530f191246248873f0e4e50e2248d4330e5a511a071c9b10c5a18541b580e30a4600942488493127607fc4b04491817a124499391c90cab144c995464b892214fc4ab812f2ba2081c924452386d619aa0f0ca330fb228da012c025003605d405e81e10a22143c8dc852323a50786012801b02ea07848d991cb0a472574249c20703fa24f20f0c025003605d405e851925ae4ccc4ae81e1040e24f2071c6510c86038c24986eb0dd1124eb1a80130042192c24980e3017a006c01080dd1bc2148c5288a2713c61ebc38287b92452148450c45238042006c06e8de10a4627a451587ad0dfa1952291c01b004203746f0868f0a46195406580c91315195605e87392451148e3ed8a288927038c00d80210a46195406e8de109261962347c6fb0df2276a249c7db092628a232cc0210036037405e8a2713c61ebcb434655ac6a004c010864a8a47038cb1a801300422944291864bac9e1a3c05c452393d202f400d80211456037437e80cb2461124e05e84910fd21be438289e281c7006c01085010376239ca3c861701c618bc30a9635017a192c32a849306825f243aa875308c6134416994bf0f3e27c42918659129626c2291c49127c2488c07b9426892706ec47394790c2e18bc30a85010892076405e84930eaa120c24084d12baa118c29146598036008407180bd0cb24fec91a80f72871196600d802101c61964906922b23c247f232cc5191416264a291c01b0042038c32c86510c8619544d885231297006c32594bf122a02f4248894b17fe02f4248826304ea220c9cd494b8c9619543ca80bd13e25b1248ac09d2f265e9a249c62f2c6a004c01080b909265a740099635004202e432c86510c96124400d865511d65e42473c5cf0c5902f6328864b2bae02f468f848e91bf11ac0fa448f91ce245205ec7010e1202f4aeb868f0dca123c24985f52daa140a05ec7010e12575c46f80bd12e225941a089cd013e252c2f98982929726d40108013016e25c400d894b12ea574404380832059259646f80bd0042004c05b89711436110c38087090c5e16544c184831dce17cc1ea807f142e252c1038a4c928f106424040bd91be1944325896f0179249e13a825f04ee42e205ec97d128e575c46f86510c86006c009848f004202f437889fb063e1d2c19f8913047202844938d2109ce26a450e49278026190c11c86510de2008405e848f230e259449349fbabae1c04384862f0eae13447734983abae1c0438488df0ca2192c009802106d61c6c19f964f017a006c01080db1dd525f64c187d912f925beb27871a928f251c2f685ef12f9251e38087090c5e25c42f585b3142d237e38087090c5e192c00986550042237c4fd896f016e028450889470b6616c450095d114061e54097878722453706b08901a9b5705f416a4d69a6924d5c13490a293834e5c13293d0935345ec8ac8265229925964b289a904ca4dec27491529353508c4d2c4e9232525969db84e922b9249e0098021017a26d44d4896513822694052828f124e1ed48c94d218026190c11c809d091e287469082ad139a13bc9d98265283d34868ad8265230928764da89c10daa269246fc013004202dc3f288df143a44f43f78d20943b1f9450e85211455348650d80a112f9347e280871a9a2713a427391409a2304bc88c4a3da6425e5499849f193e21e243c58a3c99fb05f416b4c9fb04e22d2643c17d0856106419d82d69907032428d4c7d88ba2e6641d81ea8eb70cec3ad4b39833248f252bc35128d12936afd812f2c7523ce2f2820f11e52926131809c908b21143124a418776120a512c45d2d91285609681aa942751843694a0b818e276a4eec17d28b1072e0e5966b0aa526f614780d31e890e3e222838e936f4d9c9a98269215926862739100871f0d441fb838e932f0d441fb8463079125d650b812f1295257649d897502b2258249bc51b118220e2483d4b125f5239e3f287ef14ad237e10689829107220c28c850f23ed220e9e1851123f515ce26f85210ae5215e19d94a08f1b215c3c68a4c90af1f843c68a568fd350d4a14851124611ee632886430d1e1baea2b86ea8b1318542c447b3819644223d7c997018e278a3d6c9a1018e27a23c6c7eb0fb229423c2c2e92529159e2b393dc8b1718542c5478388ce584a3adc4652a3919ae00d8f7c845719ac1154713854a463a384ca410fb22922380c7ed0fc6295a365c6f926651a3e2fa96b08cc304bc926465d867a5632310c0c905e1175623681f48aa320f446885508b0313b4991457d8a1e086a250c54d0941159e9f98575257d03361d880cc8ac704c40968b408aaf315c59c812f1511145e02b85168a93199435a4517805e063413c80848a031124b41449ba0aa481486380ed261511c622489d0885b13a4ad143278cd23982174c2e9252215c499642e98ade15b494e428985124c3413d9304851309dc139931a8437585cacc41e3807a23ea0e2c05102fa26ecb60417d83c607147f5817d2fd65c1c1448fa30702)) (q (ReplayFast.packedGroup 6 0x6400f843513960cd46ee834308d2250404380830802384c4f8435f934611544b589a30442006410f857c8103114c111822508ea02047298e510afe26bc231842f088a0d7a2bfc4751a7d020623a80810022007c05a8d8508c65a1223ac08108a611541108019043e11d42bec8eb296111d61108019043e23ac97d44558442087c898913304c244da040c4530442087c0408e53226244cc7288455065e377413282631c060d2489f902f0992133c3a6874b227644e489e91410afa450a22ac9bf08aa0fdc6e1445588a602041afc9ab137e191432b87790ee24512040c011003e02d421a8d850022007c05a8455089a10d405c84e506be006410f8397065e37741a48475010223ac8434081843e0884970871d0c8a195c040827125de1d343a5877925e24bcc97a86670fa21a4c35e824b121a1b5a23ac011003e02d421a8455089a08a44f587ef13dd1156008801f016a10d40dd864d0c8a088400c8657044a087c22a832f1bba0d0c23489cd1df23bf413188eb1c2511566c284358376191411080110446006432b8225043e10d21afc4530c8a088400882230032195c112821f003e0b841928939016a06ec1af843588c611241fb842f010e3be477e8e130ef2098c78e89ab0ee226fa1afc011003e114c1708325127202d40dd828f07aa088c11283431bba3bfc7828f03135e10d422a8475113251842bf835f085e11ac4e1881f13090d7e10f92e303a21134922835f135524e67298e51226a380c1a1445392722924051896308a611246c24dc38fde26ba4c8c0c7019626426c2c9af1a7f270c3ef89be9a7b05648d34a499272268a4d9c1912125114e04d896308a626ca4e7c411079124e66e189cf065e37744e7893912d708840088019043e37d24a4ca4925f924e605180110032021c4b5840108c611e449c80831c263844a404939813624e4a53894892d7027c04d83f71a7e34f44b549cf8136004400c8de3139e361404389410106384c7088e03139634fc2004e0388c637de23c9480939f08840088019043e273c6fac08725f5273e23596ad037a193411080110032087c04389410106384c2de948108f20d243a594b3139e424484c850f211d378e0088019010e3b9a6eec22125f2087c97180110032098c043908a9b8708840088019043e021ca584d858136006400f80db2ee534fe23783351a7e08840088019043e021c84585bd210e0d243a687ef212e0ab44ea4d3d889a58cc69e808c9a7f026c0418939128211340ed80a30bfa252249cc939013e250269ec7f90fda281a1d2c34b0749147e28f96629a47413cbcf979d20a603ec8894d21814602845a94d1f863226c41894cfd863254ec1a640b7802a002c05b4cbfa9de3b820f0c54303c132f61a89676991f1f242f48826991b11b44964937926e103a528c46d14a115ce0da8572951f11242fb9633151e076262ad4652aaa26d2629c09b021d2a3ebe28a291bc128deb528a370fe51c06148831328fe1c0416a4a8983fe207a528c617125a004c0fa41e9acea07a20e5c5eb0266072a420c159108128de468884894670edc75642d185820b442174a2b84d256b2464c52f11924a92514c08f008e004a513cb452ef6141250ec0390d6a4bac48081312465078e337854703c5286e35f86a50cb5286699a91d701e2427250bd7a52f450736086944d039928460fe95009417129c0578502823b185408e48f98d46227c38b9513145a193c47c4a038d4e0bfc06682568027004ca334471802611c2500c0132ed127ee0098fb693e3004c7a849e980263e224f1c0131b09276e0098f3c869b004c1a649d180263d224e6c0131d1527060098f68936b004c4e8439580260e524d8c0132dc91b7600986dc8e1b004c38649a980265aea4c9c0132971262e00995428cb7004c32d40278026009a4c1c68d00b209e401789832b7e262c1f18084931719949b68812930701643328279005e216c42f885307a208b41f6808492fb0b349f446f78e9a1bda4bac04d28e125c678c962092df1f3c62a4965a53e0f3412a496182fa3be24aec95d12c232dc3668cbc92c31b543678d3c92bb34fc65f86d11aad255e60584411791252e35093ba927b05f413b826b1e5124ee0be82770506385a176c17d04e209f4794405f85da017c031491784ee097c7b1488f930a26241908986904b1a2c2a447e984be09d470d47b982fa3d2c79682631c3d1ebe3d787b91a461be469347b98e0a1bf46f847af9b9e345437d8dca8f5b1f343cfc69d0f29072609781c88f1b004c234829106a214f428681c12f665be4013975b2e451ce6211841507151c260288b452b1a51522d2c5a5251a42340c092468b4b542c832817f20f1158e2b18a8d07ce2a222b1c3ed07e6314a2abc5630aad165e2cb85a5191e167c64645a58b4a166c64b4597951e2a4c2cb8a908e03004c33e96e48de3004c1ca96d68dd7003cac746e9af1a1ba484a826926011ba6141826b2111123e2ba9328804b4ccc012932686c309e41b040138026123a347c575260d045619b80830229148e23185228cd70fdca6d465988ca0ceca4a465188ce5f22325c4632f91004e00987010e11190e41286248a470fdc9a0449389264d8c9b9827f2155124e24990db04ea4f4a249d7b904e6432a1d1c4610fe507860dc842e81c7245c071827304ee097c9d740e39382) (q (ReplayFast.packedGroup 6 0x1fc50c42aba3ae5ef40729146805b00b40348073213a4c0c28592f70ed62352016c2ab0f624bdc260932d099e427401688d5a6262146bde87bda28e16ae07e9334805b1ec497b84cf213a3c84527930304d249540cd802d00b25bf4a90929d0ad60214408871714564d0c1348059010a204438b88a1072e386417085ab03e207bcafe831f00a21c5c70c82e12b0a5c5422591a91f2a5cca3d8d3350f624c0c24e9313099e37723d8c2a32669142e267909d04c600bc0388075253a4cb4b7e82ab89964cea151c15d267e133c84e826309824cb4151856b121622d41d78e1901fa0b84aab914685470ddc989815d267e133c84e8263005e130499684cb26765bf494e82a324aa048402c8f211e4a0aac40880fd010a451c6fa8dfd2abe05e423594808557057499f84cf213a098c01784c1265a132c99d96fd23ca4a72151c3772626057499f84cf213a098c99d80590cea5874408951310c2143cab7934282bb0ddc98987bd228e023c0db91010e6a057484e82650d1a199435a88ff2b4e1db20aec7bd228e0ddc989808f036e440439a82650cca030478f8f23005e38f43d8890111fe0b84429871711c608b415582a30a160574b12932c8f7b1ef407e909c8f7b0114474442d8f7a4d121bbc42d264a1dac84e83770edb130c996442da66a1db48eb876b213a0ddc996825f099210b499f91470d1a1d0c8f7476d81ee4cd21bbc76b06ee42723b5c109266918ee07d914686ef0ddc99a43878e2e569c6ff91d686ef1a6412f8ad523ae0e1c99f86651c6a0ddc47f95a7228d0e1e12f8ad523ae040c8a3803f2b4e214444f95dd099e4c921bbc7431b09001e3b69255000e4d1470a963f070e0ddc98f96cf02770a1484e400780761a1c33184870ede1dac3dd87710f7a18ec99d931f0432001c981813b2bee4a740c084c721391db6b019639268a0dfc383c7bd263d001627386bd0e521a1c33184870a1e1c1cbe895b51c3a1264456800500764bdc3b692550f8f580c9a247078a1e1af444f88a3121e2424be987068db34e049a1931f04f64bdc0218fdd22021f1c2669325266a139c3de93452c06567c1c3837724aa5b3c01d829d2b6a235436c47c78f8e4cea70dc7c12675385e3e3931e9c174c4c703c49d1431380e07e8361228e28a492a4df58336063c92a8a292539378e2688ddd821242722e5c5cd0b9653fc7f094b69b870cf4a3f4591806216426cac00f001605e26c2c2772b0535a616c97070a0931ce6b48c730fde32a26b4c7d90fca31c269fd2710302435a2bdc60b0af523ce29288f285a305f41684a0b8bfa282a0e4c5eb039125d60be897494a706f481244a18076128236cc65f0db1272630389c8949f05f4aed4a2b80b228aa21bc041269904762d6811c8413082421b466b88c619aa117c66f045d292e339956488571074215401b8832006a524c6df1d11281e0be8f28940305f470b49f582fa3cfa4f9c17d1e5927c601f95c2875711a41d549ef8d563cba4f5c44d1401279e22c900493cb0f8cb2349e182fa561a4ebc4411cad27560be8ec885e7117c17949cb88be51aa4e4c2051c812706bf5960c937f05f4ae749b782fa3a6a4d7c0f52ee110ae21589c0934f1fd43f18ca68d8f0d64363498585223a0249cc32512710d7e1af8a4b0fb2293a1afc7eb06bd25a64f289e10fb6279a4b1cd6904be09d4859490d921a008a4a3c5252cb123ce19280cb11e5250e4b4809f1391250621d840e927f11a41e9493d88ee471249cc779018e20ea48bd0b504ca43a2112c4470442196419d84652f1624340b18224911f1f943f78a5285cf099470d42e58b6218ba111c09f038d008e48b822308ca118c233801900460b944eb899d13ce0c940b982211386251c4ac42e58cae088c231864d0f2e245c232846708a2088400c802302e624e44478613127a269c49f878902ae4adc17282e728bd24f6110821f0f1224f44a181572556097c95b493d84420c84120894102ae4ada49cc9390f1224f24a3c24102ae4ab249ec221274e4b14120898902ae250a49cc985127e1e240ab92c4922f088c23189f50fb227ca3e8c70501a65a423bcc607040a1b4a187c30f2c890d7e3f08a52844b088410f82251f163cb41328f4a844b088410f893d122e3cfa111c9470c8a195c4b189cb0446111422487790022087c00f8225137e0d7c3e8821f13de25e40968207135d089605a89b68447088c1128939085d272e4e589d493b3081c92949cb8fb2275a4dfc011004605224dbc9b7055a0aa49b349b7a2ae0a9c8b449a3934626fa4d7d245054e490a4d5c26b215122664db8899274a098c86749a38fb2270a4c8d26324d609ac93f42a5a6e64f4c152917492d735a485f8263272d258e01594810892004400f80b51bc525160088019010d24e60088019003e06ec05a96d6921b088c11284472f165e1c217489984ea097c85d4197832a417a0bdc17b032e06840d1906482f705ec86b819520d105ee0bd819324e1199e0cf81872595015622380110446087c00f834100aa5e2a2dec2210032008c11281751b2a05e22bfc5f52cc115f6be685bd2602098c9774573810641ba23ac5e70ae5114e4c889890192276221aca070fca294a1afc9450ee2254a040c4530442004400c821f003e02044d1835f016a44c48998263010e40ba1afc45301020d7c4d180110446) (ReplayFast.packedGroup 6 0x20449a28717070228acbe7931281a34d0c99a808500b64c0c02c802d264a19bc4b8925506ee4c4c3a6869301fa451c1668167138e0d12042c05b260600b4992933b010a4bdc1bb826326264cd407e914701a24d0c262932d0a1e246410d82e122021d34072c2cd0689034699d805b2606021497b837726264cd4131802d264a1a6c0b1874b2ade440431f9599098a227c516932c810b034494e8089263e016c9818059005a4c9401895d524aa0604428931304d2021440994a91c1a4d14b7f863a81a34cec06880e525ee21449898de32669039602d9303098a4cb4044931f005a4c94018866f04c622841cb933507fa03f4078835d228e475c116808f00e23d0a068d33b098a4cb402d9303005a4c9442d885f295222cc43080d125ee3874290933481a3216ca54805b26064cec262932d0d320554044931f00b200b49928f1f1e46575492a8e0d093e4d1433496ff1c2a44048a382c701f64c4a044c05b26060164016932500623c7c791826d01ca4bdc044885b10be52a41e888b31c72021499d8199031a495494e8121098a532c99693451216218433686092a2a580426f85e70a823702044c05b260609b402c802d264a00c4044889f1152544c40b8e39010a4cec0c6850b253a1314996825b1215022607292f700b64c0c1368059005a4c940188089265a131499d95ed266a4d1409b86330cd2091c88082e12bfa03449a183891456495498991df2f7a13a48a34137805a4c94a8a8e2109ce13a492a9101303e451a044c0e525ee016c981826d005a4c940188f211e4a04dc70c88a1253a0b841cb8089116a205c71c984d26764954026812129964d1433696010a7e053c1ba83850a16047e03881ef0e05022602d930304da22841cc8e1905c204dc07292f71216218404491012bfa4d0c51587050dfa4c4c3a68ca68113182402c802d264a00c410c8f1f1e4619a4be195150a62179c26f8089112a204c4048e390af10346170805b26065f3cafe910d2625022626f8609253a087c0169325090e3c7c7918531092e179c44a88090af2388492a811f009a200404480d10026475a072c05b26060164016932506c2495407288132952059c99a411f8a66047c2df4167805a4c9470e84e500b64c0c1bb931301fa56648a39101008e25f446a40e580b64c0c02c802d264a0d8492a826d07aa00c403f8e390a2e4cec94e8121098a4cb499a8a191c0600442de84b30ad622b4485405b80b64cd484e81091c15016e4e2914700b6475c075933480b727148a3849d2626040c99a403989a24cea017d381268500b6016933f005e1ec2016c02f213a00b421b803902ce4c0a01cc039005e4274266933b05d24a7407288b5075e016c97b932d005a0994a9290a70f764c7c1cb934507060ff20b3c02f213a00b4027935c81cb00bc84e84cd267600e4996868b005a4bb421b929c80b700b43e3802f213a13340ae4039805e130c84e402f805a00bc97b8039253a087c48791d714521ef201cc02d00724cfc265933b005e4bdcaea931f034a3c840aa805b265a163c174839b260625d403982ab152209fc989405b8072130499f402f80724cfc01784c1265900be01c933f00fe00bc13a82632626381c981402f80724cfc265933b00b612b401780e52606059c94e82e9031e0214409881110a6544c97684b10d224d0c11591d70a224cd2115c49d06224c4cafe822b2201059e0729303005a00e499f807f266a2864110849d145254a498940e5a66a00bc01c933f09964cecb7e929d01e2475c03882a280734cd401c930301e2475c039816702124c4a01cc07f0072039497b4039863600e4016431b805a4c7c3b5898326264bdc2d59147058a0c6c2164167805a013c7908167050a09f498f89bf25ed059e0b389132685059e332932d00fe1ac426d805b005a156499a816701fa197c8a38ebd2201199625f8e1a82bb1eec99d40e5a66a057450c40398d06574a016c039263e00b43e1933e80a31a2c40c932c80731db401c93131e42209498184cd213a199497b80510d0626fc7368073228e03948eb46658eda209498180392626133484e802d267e199413e89dd12264d0c25f932d266a016c0b349dd80e6142a487c0f12669209641292f7121e4274016933f266a057446a490f899a1db2412c0511d524d1401687b5267d2066346868726064d0c03d89128edb4cec016870b8f824cfa01cc549099a00e20f7c0dd03de5e3a01cc02d267e152499d803925ee1db4242870a8edb243c99f470b8f764d122a4c76b213907163e1931e807307148eb802d267e495401c82770eda1524880870b1202214cafc88e3228e0a7402584fd27d11c2e84e837726064cfc13b870b265a209407d872b228e4d0c04788188e170ddc981933f04ee1c2c35683110d7e1c6a2a4c37726064cfc13b80390e6e08ac42989010a921a1c488cf3726851db699f891110a6240413b8665266a38d43b6491184ee57e4471822b228e0a7488084fd2b2d0716016933f038a4bdc332827701de4274261932d266a0e74adc8e348e174d0c343872b0a9107163418051005a4cfc79080ef213a293c03681c513ba4cb435380612686146495280e9115e451c48882b10e164402527c0ef213a00b499f93031bfe217c45984c3265a0e7499a490f9c2e4cea46ac0f123ad00b601687b1899e4272016c02d0a17)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb4010931300a24cd4992800729c24cfa010c549000b4cd4017910100424c4c002930306ee4bdc021821f00064cfc3468007005a4c943a1891f00b647ac8a3932d23ae023c11e82d300de565cab384ff13d500be001933f000a4c0c34680212626001c01693250cc61cdc35a97d71202475ca548069064e451c04793352b6a0004b138062800b000c99f80050d164cb4263933b00061c2a002c0212626000c99f8741000a001c016932500064cfc33186b52b5623fc2729513266a139c48f9101228e00bc263932d073a475c8f7959705a64bda017c02d264a001c001933f000a198c35a9335123e451c48094a900424c4c99d87bb268a04dc97b91ef01ee475a002c003267e00b49928037007600f48a3925525ee580c1589345220200143834021800e00b49928003267e198c0109101266a1cd4273802f0d6a56ac48f88ff005200ec01e91470e2e495497b82c526fa10dc1bf929d263e549401a402f80064cfc3468687005e4c0a010d3351fba4bdc010934327024c0c01c8003267e1a343a48059268a1eec99d84c7265a0e7473791d680b31d2435f802d264a00f4001933f0cf21cfc003802d264a000c99f86632b56247c2729147059a1bb2010c02d264a3f7497b800700064cfc331868700424cd448f9147007e47bc8eb805f006b4d74981402180061c9c99f4007800e440401a8021213900d602c930300064cfc7908f2505060a1413e9313263e021497b4021800e440402c930300424d0c001933f005a4c94036808925ee09dc13d9313263e386c263932d266a23ac2879147006a03ac44f91d72a260bf49528a3300ca4a72044c007220201649818003267e3c847928fdd056219f4021977b2626451c11d868905820a0498f89e1019a03a4756830d23ad0166001933f04e20994135909d25ee3f74989402180064cfc010931300b24c0c1388265213a3f7497b405980424c4c001933f1e423c94068808527024bdc13e909c8043000c99f8f211e4a0a0c13582770502427498192f7263e010c34480ce800f000c99f802d264a001c989828304d609dc140909d26064bdc98f8005228e03a4010891123ad0016242934500064cfc7908f25059e033c9a18005265a131c0ae4005a66a000c99f802d000a4c92003c02d264a000c99f8663000e4c0c138826504de427497b931f1c36010c24284c711d24d14996933523ae139c1ce80eb115a451ca5482c52af612841bf9254800f00b49928003267e001c97b827d213a386c9c084c726864cb40029334800f0344016932500064cfc3318f210112244c9a1871f0d7a26fc0249147064e13bc44f88a3114a5344a898909105a579c36b829d000e016499640d180064cfc98f86d902750226001933f005a4c947908f25002a002c039806d00f6475c84e932d050a4c7cae68089058a0ae48a38a0301a20c9a044d5cd046a08e41b7863d0c7e0bec12b829b0199021633e82c71eca08dc006800b06f20dbc08c82fb0c8e0a6c066825480af00b49928003267e198c02b97ff12fa57ac97b8047143a495202ccf211162475c17e80730c6a26fa02bc05900ae4c0cafb929c80a3000c028933e80b7000c99f868d005a4c943318e350e8623fc48f8387228d00e60169325007a000c99f82650d1a198c45688b32952214c48195050bae238c11691e309ca14fc14e86d106ba1dcc38e91012c464d12001c05b2606022497b83772626000c84e803924aa010447491d7005a4c942649335265a236428888ad043652a48808e1d006a1394aa491468073016c981808925ee000c84e802d264a021498f82612ad200e2042c05b2606022497b83772626000c84e802d264a021499d81e3113e544c2649335265a2364485886123ae15ac174850f00d24d0c9a697030a9605d4182800d076607c476c408980064274044803881a34a1c9a1408980064274264932d0086016c981802d264a0224aea848524aa4d14706889f2a26242c9a682e881131f1498f40858006134484e400380b64c0c0169325010a000c044925501a24bdc33b816704d255bc9894167805a4c9402d9303010a022492a800300b225c433481d281a30164337826312e10226001808501124c7c02d93032baa4bdc1bb93130e96059c06881d382c644020b3c6732add03461bb931304c600b4992866f0b2a01640188f211e4a4d142a295ed0b22389444f88a9031e0a741568717100e4a748a3822d0242011c1ae8149029e0d140e881d305c20c0c17c855f048a10bc29b83972c51000e016932500064404334816701a24c4a0b3c08501124c7c02d930300b200b4992826906ee25c497b95d524a903469a1800322021af401693250cd2016c9818693010a022498f8059006208642438f1f1e460344aea92f704c6059c9a285452bda1644712889f1152063c38b87fd100e091cadf875d045a0bacba481ef91120e920b3c05b2606022498f80d12baa4bdc9a1800322021af401693250cd21a4c10c848702ce1d643fe889f2b324cd20b3c38328a5034602d9303010a00b49928003220219a492a805912e2098c42892f6800702142ca8089263e016c981802d264a0344131826925ee4c4caea82b12f9e0b1c92a914706ba0e042a3819b268a159470688a5105a000c04f8aa681a34d0c0428089263e016c9818059005a4c9406892f72baa49544b8961d0cda) (ReplayFast.packedGroup 6 0x35922bbcd751962373a2b2cbd91842562c607405180a228f22acc7d917491556192828f13ad154623681bd0dca112c148833d1c921974402801b016203442868cfc8a93513c38c4517892e17dc28b85152c9204ac2a085010c5e18b42ca85ff0a8a1f640ff8d270da6212441a86ff1939151e29091ca8a8b1f6461045418fd61f646f84537818e032468a453385e258c4087451f90760bc228bc497045614563ec8d928a17113423844ff8be238a2278c33d130912ce0598fce8963026c74b44a19ade1e64b7b8002893f1dfc99c413781ae04da24ec8050f290f761ee8d72892f12346f687d91bd512363f6848b8fc637ca171c2e3235912263c48bf2890f5a6412a80772725121629197a10cd511c62fb963303b2011c23582a3011e24b222ac11905a50b8e42388491006222c17144538c221bf4069885d298a147a21ac4df10ba034c3828932883f17d41b543bd877a049420f442d88020f3a20fc07702f10f763cc805a87a31ae43ab43c3825a0fb4a3b43a588ce18641d28782815f02a40578026874b00440fa4209874a082452382090fb228fa116c44908ce08b21d3c1c50a290e963f183a4803f119c00f9450874b082452a87ed148d0e8612083a6873707ec3f9439988c65b321c4c4632d950e1e30a96a0870b17d4b3c4235889e1d9c05381d9015a08d21b6c39707090d863cc8002841318bc1b685950b660d843f2820912b50e063b981ca84130db451a8487091a17ac097855104110d861b08381133e01944c043858f321e3c00143818fca0db21bbc8231ed90dd6b3595fa86db0d84246848909160db41ba899b14aa08acbe286170f9625ec0aa9575036628c42f5862f0b2a16c451c860b2c2215ea1bac377070218bc2f88487091a16543ec895b0ede081c1ba899487030e0430b957507090e061b087d9133d0dde1b087d9133e08ac4c0436d86c22824507898f13fa0db4032896c86db183c3e48487091a122c0d985f1112222dc1b689f90a420dda1b6c5f103660d844c786170bea18a4aba859506da27fa1bbc0a109e10d861b0862e86eb594441e4361836a16542d885b306c2253c4a6860d12aa17a41b643618b6216cc1ba88cf06ee1654306836111ba213c0ac838114620e163ec8a34870306d4246848b191e07fca818a5486ef1654243848d145e28e43b785e90a9d0dd62d985b10b2a235c1ba85b706c228bc2f48a3886eb16cc2d883750c221834510437591ae16540da8361145e28e41b6c487091a122c3e4876f2ca222521b0c48d091205642bb435f81060fa40d7434d888a54c2193c3270196031c60943279a3203245ee431b9f821fe47e087ed0fc63672186c2bf136d045e04181ad106e045a175c3512c3e0e4a169c29108260d5c16b8dc30092009a156c45704820ca4177405787ba0f8c1ed8ac680a3014402b42ab808e5cd40a542a38c2e07140fa42858dca215a140c28f064a404a139c325051e3a4444b89d684db09a413a935484d715c42b692c681330a5c04c4149804e05240a780a70bf50136026971484b7106ca424257993e2182123d2c7259e15b4965424587760ff2008c011145108f60088a1a846b0044528422d80223152115c011151d0896008878c802700440094221802211c210fc01113d5086e008979083c700443b141d3802227a20e2c01113c5059e00889ee82bb00444ed413b80220d3209bc0111369046600886dc81a3004438640cf802226a2044c01113250156008865a804f004401340398656083452f4023a55a0994960401f8b8207d200cc70513790046008801f0072008c22389a30ca6193432282210032195c10f822500aa5d1c90194f508a6107c134827523b1015600f80390046268c008822500aa268c19489688023007c4d182210022006410f8089010e234a044c64d0c8a1aec00f80390046111c4d1978b0ca6193432282210cae087c3a38659128a1ee4486846729ea114c1d0408584ce09cc84f4081830a067495c40658c2e5a82031c0c72211017e3c5800280bb08a41b6405989a218ba02bcd132271014651e8d130b0100de2d3927c806b020c826401f86be00e41a0833f0ca6193432282210022195c00f805129ea268c02c8081006a02d402b803712863bb44b340379ca200dc23b845480af020411089871312257c02b898c806b0d7c01c805900a2195c3228653067e1934a7a89a30892114c110821f238246fc01a8261127901660288059133a07fc4ac405980a21f644cc81ff12a501461af80390682193432b8051010201644e189ad0f2e016e3c4800280b30d7c01c834100a2020423381bd067e0884008801f00b202d401b894312ce090477e948108f24e2a02cc467037a088400884492902173c4b08efd03ea098c9a68e1280af027c120913280a300e41af8341067e119c0de86530c9a004400c821f003e037476c871b125a173ca408445089202d402889df1372274c5118a4513da25dc3828229013e4552028c20f12f21f744bf4039886a223c3ec8a0c806f394c6fb8454806b3a147439480806306440c69092805f1d5435f8756805b08c44fd402187860ef4217400789d238742aa88e4800b046c02e87fa8007000c99f81c5000600b400284d7266a00849899325213a00c4003933f00a200bc480890329520f44a8298231e72139488091470a56015c50c402f8006)) (q (ReplayFast.packedGroup 6 0x23b4a3088c129fa20b46418cfa8ec7522c35195ba8a37195c3038763104a1db43bc884b1016146c422c7e315f920ee8ed920704ca47c241bd39d04ca4f92417c463046920b6303877929fa33e2412caef0fb22bc22d1c7e30b451bc6323834101c10d6612683590de210ba40cc02b1cb611563648e7286b30d641278454902f1dcc60c481381962eea408c9b705a9201e37c8ab89003063496947fd8b82571a3fdc0c924591fe690993cd01de43523f9ca770b211fc66df89411ab5158602280410ac11b1e035806f2ccd14e629c87930d8d1f568ea931101de426a385c7d5018e1c2a3eacc1701962f821f3d71b05b5099e1f3978104fe099a3e3d0eb230603ec9f147c3813a1f0c13d826127811f0ea06826527551ef6abf9061211a0674849472ba7ce1cdca17872b28691cde392873728611eee0df94cc8f6319349a8475981061d623c6c755005e1c6a3b6c0c7019629ea3b5c607108a1de23b1cac30fba2b023aec93b1c6d1d6646989271356427a38fd269279e060c95f426784ce42da06cc0d92e32053a386c2db0cfa0b52385c0c91a391c1e21e843b16fd1c0e49297428dbb1c0c36e8bfc8e0703240658bd28dff134c02284da8ddb170c73446e78d521a7426d46df86720cac19a8c4c8dbb031c68246d9895202c428246d7816235a2336c66d0156009a35ec4db09aa19d425543e7a1aa4eac13493cc80af0f9c02b86bc87cf015c1f346c582e205ac01346bf9a3603245ef43e787e60f9c56246bd95a60fb469746b5aae234dc3b78d328d270f8c62f468d8b86564a344c35107a51a1e37386df00a919b633680268d07132c28245538ede154a296c52d0a4a14a46d246638a4a198a336c98b1e6919961ab83c88b23029c2c845a38b4616a458346638a5236a232fc291067a0b5232ec41d2aaa262a32dc119190d193632682050caf1f8c3f68c2c8ca712e426a464d8c8e119c10997c90c9a2c643f88b1a8c9b1f743f38b168c8f186c18d46458c9e191c3ca40cd819a08d406883148c77005c005814e8c6b0104c1f4633803a048caf7459d8b3a376c584462b81a21d4a314d1890faa46322fdc24f127d175e25185b309a916fe1ab95c48b2302b401342b581461b4415a45819b261e246ae45779be21e246b845178a2e33aa2b2c56518720ccc64c4565866e0cbc673455998c61e2464e454591723a421dfc3bf0eca56f229bc0b72a8d14ce05794a68a2f1e24661449796e22e9224ac53717b2032c60742c385720b0c21744899a4e1e244fb43dd89123082142c5c11de908fe24b851707ba08fc6f982850fca3642142cb0d0a8a37bc2ac8d251be60c7c2998501083e2e8c60f8dcd0c42211c4118577088e0a443728285102a0b5c3ab8753013602c435c8ea92baa5c5c06881c9071e0dbc6ef87990929151619b8c9a847f145c2b284970a2e2c34299823f07ba1514280833f083e2e8c6f98c1f1b9a118430980c90c42212c424884d104220d449a85810dea1f5c3d587891ae6517464d8d4f025a1bfa2c0c7530dca33a464d809f2d3d151628b85808a6708442a28d90847f145c299823e85e7132c3a7423f8a2e34941ee8d910b22307c6f9881f109621e42df8dcd00323fb4b4982f319d21e04146823f088e1b941a0875705b60b5c35c80b104761e243358d728b7f145c2c88d251bde37342d5c0df01c255722c8c497083e0f722c0cdef0fc237ca1eec51707ba15966c885338fca37ca1eec5171b662c3424b8581183e0f745d18df3014215146e685210192159429945598652326a1eec4970a2e2c342a28559063e1124240846307b9160624b8517161a15142ac831f08ce1204223857799d20cbc64d45598a2e36cc2ac8c1f0aee34946f98581174602846e6851f8a42032428f45818a2e36cc58684972c6a1404b2796dd1bde23ac67486ef0da23de464d45779be6207c425880b2b1637322acc5171b66125c1158ba30bde02846f080c1161a37cc2ac8ce9087e07342b2c0831935156623385172f921f846f743dd87ba37ca2a2c20703fe2e8c1158c1e8a8303242c084031f95145e3f78368846b1f34a6e42098bee08d2002c20900091456104880088e31e246b24377889e11c21b4c3690fb22c3a1b4c4970a2e14542ac8443040e15942a0841f06ee0cfc2df85450b56398c41c883d28c222042bb87d928ba373c6a885911d4604b41f683688b7f0cfc10384470dca0a44142875705ae026c05887192e2a151441c945d28c215da2c8c7d90ee235422bdc82f02e90dde2b284970a82107c2ac8207088617c41bb85450b561644731809f107251842bd45ab8fb233aa1bbc41f040e111c1a086e50ea61d5c34d85450e3614dc36285ab05b60ddc42345bd88ca111c148962d102916ae1788d2710ba373a2b2c5790a82125c2ac8565040e5404050883f104216ac2a287d91b9e327406485210106043a2d5c2072a0220fc45d80a1067e119430b97c502aa5f24b418483017611141ea85ab025a446465f814d0b2a18aa2d5cd431d2232ea2b2c5650af31f646da4565840e5404050883928c223042bc8565088617c42bd85918fb2349a2bdc207018e2a242bd8c9c8b03184449b457b81060ca40e64579840e540441c88c1014206f430b84671bc25f14be480bb1ca63b6400680951d760d34abb9119025a350c6a8958b19e915de2bb8fff0c42) (q (ReplayFast.packedGroup 6 0xab454b40a59272253c51d883910e610fc2f7845f051e0c9443780a50daa2a046f080c1039a0bbc1318a96886b077c30984350c2625344a7c7d9158125363698847104621ac51d855514dd252649f822b129229cc53a828114f52526115893f0c26252421aca9b154a148421a49498fb2250e560828115f524fe4a481df127e58d457e870b0136250c5578ac30a42184422883251731244652e8a5f122229ba4a4c945127f2abc5618a71163610fc36a893e928b08ac541494383be58d42248afd0e16026c2408ac30a42184418f8c7c927f0a3c192886e927b1f64540493b8fb22ab249cc7d914dd24de3c38b0c92572abc58d8ad114e224ac58341cb8eea072a499c76f0fa5249e2908afa924b243c5744919882a0a5c78a4913963629c457e8a3b2c823a42487c7ef121d24461398a68921f1f9458d40a5814a5b1c51d490b86a20e4a44dc40111ba0ffa44ac3391519201e44a88071585225e5328ae102662b1a2b1c56307d655e244ac6fd0df62bf2405d3cb279a13a48af454fa9da225c40588950a9e1bbc44b87eb15561b54051889b14fe242c2fb84491dea4744486c0c915f1242e05d9141118b028c0508a5c8a9f153c44b880b8fd62bb22a7c8bb0a9e08acb278a7f16322afc40f884b1016562c57c454f912e22ec2f6844714da5404050883d11a2231453f81bd08ce185c6f097c52aaa0304240847f063e152431784730c5a16542f985b116062c2c0dc876f0a6210bcae2854f0a86344a462c8bb112e29b4a80883928c2593c55f885d15f122ee3f58896913708ac44d489796361f8458b4895912a1fbc3f58ae4912b2c5c3fb8ae6910f16443b3487790ee222c44a47ed8fda38a23f8c15b02b22fba312c62516ca04c45c24625825a04bc69d451b8c4a20e2100c2010a351fb609683ed29dd146e3f1851a8c87032c8d34625918a406a100c2010cc518160e981dc8c03056c0ac8bec8bc321043d08a368a530c84b3e42af86420aba28ec15b0f1e406a246c3cb06ae05d2100c201022e1784452848d0b3e180429682130a52190c722448b8eea5d2a169c33d08d6113c0de829105a5080610085e1022e186c18d8341047e5d1c300859f042614a431288ed11de221c41187e3112e1fc4a2e88ba8403045c30286570fda122c486859f0402178428e8625121623b2451c7e3114524363f18dd892175184b954909889639e2481c3f725cd24060418fa891ff100c20748f199c6379a0b3c29702ce1272472c29711b9238e22582911b56294a169c2d3046a1b8c08c80d128b50d663dd814e85a70cf4148846b089e06ec6e182d70036029c1ac842f0626035c16948bb881e5404201840513ca35f23f8d5010fe122e63c58bfa8b77056c0ac878717f513ce0419090822f1f8c28d85290cc620b4323821311c6045c47287e307ce0cfcba38d210bc2225c51d883f104622ec47788b90bc216ec30184f30daa3762472c3e7114901761f6843900b9238e41682130cae0f9c45285290c0e17842968e45104223c445c48a58fc6229246ec4692a61217e387885e91b305f41ac48458ac60fa4abc470d87ee2112066c2910cbe5ecc386817d0199045e4168213022d23563f18896822f045c467c7ed0fc634b2463c6d12ca522e62d48624822f1f8c28d86470fc622e41f3882d114a195c29483250146119c30c88c7112e5ed411681f507aa168c0aa81170a59231e0518529147620fc41096af0a5922e63f183e713922292459c15707c607a2437ca3b014a21ba458c6030c4922a63f68d7c914b1fb467848a38fda356a44bc7ed175d10d6552843514e522561ef83a09123117c3e59752911f028cbbe4889900e2afa430c7ed1bb1217e35b875490b70fb450a48538142028c5a5485195fa2b0c42e8a828fe72e4c5ae870517591ef65eb86f917c10ad619982b48073084401c47378e7a1cda0bdc17b0f790f0e22787f286db10ec1e1434d88c60d32151c46b054506262b5836c80630624018470788661c1a427c3e7047d211619d953e90232054148846506765ecc2238810906f006c74f47f5840a24e2112c44b04491ec60fd8a248ec704bc699430f887e06cc1a5830e86b30a441ac445580561154bd946c78ed602722b0c6c70ac2021a3aec24125fd0f9e323964f07cd163e3ae8e1e87cf0f9c3fa8647088e308c06f43e78fea0f9c32387630cc61b94b9687570ea61344264864b0b1d1d8e3fa87b08b1f53043b1858e8feb191c1a086638fea1f8c3f68dfa8c9b129c26b43e78c8e111c32683e70902119c06f84470902119c33191cb0fc61c2a3f3c5a9108914b63f187ed19510f9e32383410a5a19341f3813523961e0c3f343e78c8e0d0429683e7088e19347889333106e037c23396ad08fe5a641fe89d50de2269a41bc34123961e0cb7a8327059a1c8499847e7864e1f9c38546f1929242421f3c64707ce037c378972c8ed75ec441b451b8fda36fa1f3c6f10c8e111c28d95fd0d361daca2e871b052a0f9a3b5c51b0d3657f437888190c8e111c3b1871b052a0b5c16d97170d4a119c3d884d1298213242c746a58036111c74f847c8a371bc43238447118e1bc437a80e10ec6213c352851b24b63baa28dc6470c9a5d1ca60858f0b2a16bcbaf86570ed6146a427c6f10f6120b63f687e316351dae3b586638fc6198a352c6a50f191dae30386250ed6) (ReplayFast.packedGroup 6 0xcf4a4a493786861d520ebd57b2c72075a495c4132f510f9e5388a5914c60f9c52f47dd955e1f7455641ed848207b23decb1f04522c723b1c8970a4a1d8a2f4c7870f16357a292c12d02622de20e5c5310395116629287bd17b907b622c81ec873f17e41cf40c388d2030a26fc44509bd0bbe2f482ee877f60741df487988ae21e2433c5eb2bc50f4637083d0858705f4161463383fe5caa245c5e909150e9622483a4852702ac14943bf88460efa0dfc1bf0c65174e4338e152d1a55ec2e949278bfa59923dec5250f791c4e389976105524542389d3910e264fba489d42124f61534a20491197d208a45e148f7a85e507c277918487b70d2c1ed967291db1aa4af448e5a57a4f8c2b793da91af4b64a16856f284d23163c3878b16e922f6b56823e91731e1c45c46a58bb61a92447c88f15fe2f2245dd4ab1eb122c60389550915350042ba94148383070447248a7adb21d3a449c469049a1a22303c46108b22b7a02dc6070f322b5c02d8b0e90ff13343fe4711a8961c42427d51f2e991fd623295d88fcf0ccc62047d18f0e3192027d5f5009d1b0687c907d0aea439a315c46d0d8207ca30fc3311879010e02197768c3b021cb5a91b4809f013c1c946078ad61e64aa980028bc7217c06783d10c55177e96985752849168e1a8844505f6265a08bc35d022e191c22296830cc512c60e981d487cf1f445344117822e20b21c4cb3920f9045e323844507120f9c46781170cae15ac0bb815901be031c8d3445f82fa0b0ca3443e7847e21ec10288cf08be0f9c2d186070bca187425888a48b470f9c30f88a50fce23cc258c7f50962235222fc3e70b46181c2f185df109e339422f8de88c0f181c369946111da2094430487d864a55aa43dc1170cad149629287050dfa30aa292c87b182d117e22f87050a4921ee37d8c1290f30a3c1909688909f178c2ef8dc48fc725944cb42c185820afc2824117822e233a3aec6492e11180e050809f196d045e08b88a28b731dbc5b343a7874e1606a6793928a4b0c94147860301961494ab5887d10f616e445e8824890f1e1c2c0420f8ede2d0208bc20f0c8e20b43f188d5088a186c70081172f6a0fdc2d185b50a5a121c45482130eb90ab614783250559045e08b83a58bfa51441d281da8d4b176473e459f8f1635f2107c86104021f8c10742ad8f1e272a107c82d11e6083c2f28663019606f430d831b114a119c42783410dca167c296945d0d4a2094454828d11da21cc1564201840220b2430c7e310c112263cc800313ee1e2c24445178a2e1e2c66348418d361c6a413cdd90dfa37ea149c2931e69209629288b090072b6458a878f16111db613891d883db057ca4181ec8cd719ac856939504e24d4a335c66b04ca09f485d466ba792098c87e460980f205d21d0cbcb07422f9a2f3c1212a591476305851c8b3b11843c388408a9f0a3c3c389ca8a8f104c4e7429f887221fc14f880289bf0fdc1a8976b0d765bcc34e866a8953345c1208c84894334ac6bc82411945017e25084a90f32017c6bc44a98f32566c00144758b42167220dc01700165dfa14cc299292d0e861148bbe873f141428384a909c6009a1c0c8a707a50da6aa294f303d90c3e20d842306aa347a171c78b07c2057caa2888d07410a8647b94e2839f51841cf41b58a6216641c040a5814a2cb4492882505c608ac2038651017606d445596ad06d21f643e588c515f629bc56e8aad160a17bc22d8943067e5a0c222814d159e04cc0e7830f223620fc1508f8486d308ac32888ab155e24ac57e8b1b04e61114b418ac285c70b8c2a787d9105d0b8e1c381b5904a0da423781b50a9e1f641b482e308df185caba42e3905e06d60da87d905c510d63b68ab9019229d2171c1b50456101c28082e32f92118c21a42e3836a101c2808943155906d620383690a0208ac06f8e01047e25143858afd15862b440da845d16361f24139843d155e0d04be4848308c60f540bb8adf02be0d2c17181ec86d3209420384750fb2179c2a786510a8e23142378369122206cc26f8af3157609cc55344df8bda1f242988afd09be148430488930daa2aba2f3c46f06d21f641158501128a2bf43858ac3160e06d430684df04e614c46478aaf108e5f240f6846315bd11d623a8b1b047e2c14537882f2f8a05540d985e70a62182c3e589372cf6235c41384df15f511d62038501045608fc58d8b0515f62b0423a8a8090a329640af8a62905f2a040fe8a6e880f22ec2038b188cb71f84a7845538906118c1fe454f94e207f45414547ada624aa22ac60b0c1e2bd221acafb161a2a0456087d115b9101e3ec8b1687571fac58d42ef8a62154a052c54f165a2494052964f05dd03361a084550522119422380cd105e14dc41483ab0e1e196a177c8250682194421a8407127a1f6417744078ca22a0c1a082ef14e2077c508883928c22142177cafb0c2229bc56086d3018e211c425882310f2103c4a08407159e51741778adc886b08ac21a893d01be21bc29080c9239510d611580df0e16151c57e40a5904a029449d8aae814b2494596854f014a140446280bb086a1f64493913c90df1f6457d4435924a2cb42a780a50a02244a052c0a515462adc1478325086a299c578886f10ea5a4c575486f9046398c577443584562bac53c801915e1029649f8949127610d446280a485df)))) (q (q (ReplayFast.packedGroup 6 0x32c3ec89a283e3024411587d914350496224846709020c7c115823f027e024423a8035803e088475d813f024a0244233822b08923b642e081f1294a514478a89850c8e0e9c09083bf019601dc250803513550886ba39393018204fc048801f04560c7c1428221143a26644f481170cc6288a142d393027e0304048801f045628344ce8a1513be0a3c51689ca844308fc0ad831f2726119c04881f50b825294aab80730b02030400f822b2f6a0f541428221060e272404187992b650886250822113550c1e3c78705139610344984285933612a4110c08320e904fe11581378ca2186a048c0912e8d049600f84670892365444e9393050a07d2048c33f0441007e233822b089202449c9801f03ea1704a528047011e08842ad82d3026e04ec19f96d10b6a049409f957b060e1ccc3bf889913aa165c479849e8ab7088423397c9045608fc048939308ce07d42e094a5011e03740398997003e18ec2f285810b9e030422481bb2dba0a6c21184812f6a0c7cab185d308ea27a44c189eb11b226ac2d08771010608a4360855b215911d63ec87871346286c33189dc853710bc1e9864505350886115861a8123119c22481bb02da08847ec85c10b9e5294a288047038a024421781b908fd08860b4816d0a66029411582210cf65f542c895970b6a11d40bd83f7093e1ccc3bf90f7032649f233dc16d044205a429980a50456112400881db0b8e28bc3a1867b03a528be1fb85b508ea1ccc3bf856921ee464407e942a8e8711d42da954f093e1ccc3bf804121ee067ca0c449f8b6a11d4399849e824b119c22481bb0e863f640fa8125002610bc2e394508e87119c22485c10b9e1eeca28467b812a39e233ac6750cf61d5a39bc7370e561cc43a1944490fb070cb984803818e11744bf8f8d10f9045e08b8802901b045c4064a2d822e566a254c1170951128608b84a0814b045c052405f822e017a464c11711911cce08b87329457045c7c04a29822e3ada512c11714f9288e08b8aa89443045c5ed4a1d822e2af250dc1171a51286608b8ba6942f045c6d14a15822e33fa508c1171a61283e08b8d76941b045c6bc4a09822e2c02501c117181127fe08b8bf493fb045c5f349fb822e2b8a4fcc117159527de08b8d4a93df045c69a49ed822e354a4f5c1171aa927a608b8b1493c7045c53549e1822e2c4a4efc1171989277608b8cec93b7045c5e549d7822e33624eac1171525274e08b8c96939f045c62c49c9822e312a4e3c1171875270e08b8bbe937f045c65049bd822e2dea4dcc117175126d608b8b88935b045c5b449ab822e328a4d4c1171685269e08b8c7a8a5f045c29749a3822e37424cfc1171721267608b8d669337045c6424999822e2bda4c9c1171821263e08b8d44931b045c6124989822e309a4c3c1171b71261608b8d2a9307045c677498193023562111c43f044526063ec8d5692ff07f4b54497b96fe02846bf497792ee25e44bd8265259a15bca02497d80f201ac26b497ba75215bc9574979a82e09949d64977a6de47a49b5497592ea09dc13e8e1e92eb38dc13a8f8a92e3166c52642a381aa0a8a4b6c7d916fd25a60e2947a92cf1f943f78bae88571b24371802b02310c6621583189167169c45941c983f607223e7c7cd0f9e01524adc95b166a028c59e495b813e5bea4a3c6770d750aa64a3895a854f037c77542a5863e0a9415382a9229525962fb8e54891f01d4a7d42e985d2123c0014961822e36dc6e88df9050234a24afc6b50406205e40b8be50ede2fa240bc771102d256e867920b01da1f521dfc5fd015e009c1df81da92b3045c79d4955a17e4f3407e915e8743045c1d04953822e332a3fcc7f901ee0424828494f929e324c3b88c56929f1dbc3b98c5a928f0414079905a927347fc9e680f5260923ce9f8810521ed23be6ab87e11ab5233e3f788ce90c31ed4a1f47f78fee1fbc43047f78fee1f843f28d988fef36743fb8dfa91c70c6c280861a8e0710f42f686d51c0a103438142b590d60ad246cc1171bf123563ec8d38919f1f946ad434f822e0d3a462c1172e4d023608b808c914b338c36786cd19a9228e3ec8d8e90f7045c06480c71a2d21863f587d91b350bbe2cc82ee905b057c3c791bc904b285c00147dd8df61c146ea46bf864a198e14789ca8c8f045c6e9461b822e4dda2f2c07500f24e4a016c2910896238c01682d48b53020c8514119852211a411a80d1067a0a4423482351272093c46c811905ad14b6098812d17410efe20a8f3484270fb4095975484171afc06580c7182908161fe8482822f045c3234201877e096a08bc6630402082c08b96d310f5045e1058205022d082e45182018cc60804109882c8403186c18d82010a02082c323964f0401082e46a882d10c2082c41188ef0bca16a441242018402191a294c529107d125e4628496840314b41004657851e5b1a296c6570a5a233a32bd45711e514b647986572e8e529c18f809b114a14b4430843904520abc5b989468caf195c47947798032322232bc8a50a5a195c21c82290fba1de24a6d57b2c7207723eec84710d659b4157420b8bca5aa410587dc91e72354467894d0cae235432888a511e621824a6c779108e208c105882c929315b40014945907a20d41af4943a45646cc2ba921e83cf0324089963103cd24fe03581749277489c13d92129273) (ReplayFast.packedGroup 6 0x4dd20cec3370652342a0cbc06b1d6225440ba4191833a06440cb47438e8642620cec19d1a7e06140c79064834b23240d28800941f1ab435084d6941b11640ac87ae93fb56441f04191830606440c69068919713b47d7452d8a5a2db2464d0eb032241ea397c8c90e821cba464d2c30e4e4b020a8c2492bd20c4a000c52f1192232c000815090b7168442d442b85221b8c21580d51a3d27e6103808d13da081c04688c493d704b40978cb893cf49d498e819321bd276e33a84aa939f1dfc2ab894f24e926e651b88ce93571f6443c47638ec6000a4d1c7d914e1264e8bc810328291c2608480fb22e11a4e3ec89aa87e31c2416c43e18d260fd41f883e115a51a4e3498a8a924f03c4075903690c701e4a7d47038df645b427391708c0b11343024287850e0abc435886280bb0e644d189db13fa270c1d0898d064210e4231844913260abc436888108fe0f5451287710e0601744938a0293471124b418a209327026ca5380a292b301a48e2451b8a3657ea4a9c5112655059622284670c2e55546f097c52d060e640b2492faeca1f0248dc0a11d19218637287568f831f043db87a110c11f063e094490f5650f23e0c7a90f82510a481c9030f421ed49404903a4fe1ea494241a98b3604bc0d495fa9123242c5b2488d92162e1404f8cd4901b093c1a143efa222441c2b7911487cb0f941f783e913dd0f9663683e5139d04ce40689e313f204cc504480d901a246c4d6487b88160bdc73c8d948fc7021c03784d28f930cec223972102c619c452247638ec6041408393ec8ec7434408590f48c1f0d4423187e286db023430789eb1372283402f85f10ee20db44f446199312183e3ec805e8a3b1114481445b945e2602219c433087626f21ecc87b1442032c4c9405f80be278214fc95912a507be485876313ad017e02f831a836714744468ff080bf279c30d898d141e29444f6801f143206cc32889dd11b2017c50d860f1345017e328889114a20cfc50788d908b61f244ee89ed07b20d2c00f8a19025a06cc233805f0f1218640fa883102aa0a7c0f74891803e1f2a307c60f08b61c14448892f2cb5294600f87cb01190db67f4836c949f276c00f8474948f27f400f89ac81471d8c051801f1405279e46c8a0f03fe02344f389ec8ccb071433280268717422c1c59244906304b404f9245106244d232ec46b1cf207d40b4865c948b5bcc32c45bb8b76554a2cfc7870b3d16062c087250e464fb2397c72f25b51fc60ac815b17e11b0636087f11ac128fe3f087eb185928f640b81fb0ee228ee3b98b9e947348fc0c3906e946f04b4098852d146b1f645cf4a338c825fb2518d2e926c11d763ae8622945f1dc43b98de685330c4c14c8316939b1f3c4e6428985124b9250eca1d145b0fb41f589d4943b273c1fa89f8940f27f44e183e9144927ce50389f304d2280250ad3f50e464fda4fbc981178208a45e649df8fb22a0a4e4c7d913d126763ec8c1a93331f644dc42a5854a52ea4c2c9dd128b1f644c1438188d20e023b1c0a3013e26d238fcd7f0fb23602040c71f010248e40c892648a4b1d8c2928b6286b71dfc98b835b2825171e4c0812d0b8d24c61038b8d0fb22e3a1adc2110d6904762d6811d06b6599a48dc12f13ed242e05080a308e91f2e50c820713c11f263e587c911b121e64dc820713d121de43b88788303242c13192b503024982485d2a9030249723b6d2c921aa063ca05427d84fa415c8fc826323cd09f613e904d04ca412a13ec27d0ed909c613893bd04c64dfa138c27d04e24d2a361c6c30a0d219604e976710ca42da479d41d04ca4ec2463cf712add21c6a89839c90d3170cab648538802214a349c3f30d25214e42285a4885b1a2421647d18896242a3c1c39306a20ffa135c26b28111d0e94c818124a11cce3cc80030ab31564388c78b0fa11bee9ff940f09d245d2360c7f102ae301a33dc1a5252917162e2891a8c8f17149c1402180425a3a322c4ed09ce45ea2f2c12d03f657ca2e9cdbd1b75171e4c081311739170629a853b029d16d6778834c8b2f0714b9780268b231bec37e8d6c890f121c2f48d928b034fec39e943888e31e1c2384205abb208122adc7eb1b7d15363f58dd889531fac3f08dd889431f6468d449f825a081c4a28ee088eb2d443ec8b5288531dc43b78cb8881b2294672434f881a0d3a20bc9a9003e270a206c33f0c35102e0de82f7293604ea1dfc90729ca55f21d3c52b10e10e96923908d07175c0cb8542b5903a102c20182b48713214c04f8b56860f18f46f24285a5aa50340c19276832f1694142819720e50a160cc950b246d06761428389034a067482f4285a0f24b2c0cd923a8487530c388422d969a1b3c5c6422b969e231c5c541f182b2056c5fb413f83e204fa110d5091d7238440c08edc83e30cfcb80861a83af07fc5e2413f88ca105c240413798c231dc1b48bb8805710a420b802b0d925c9201ac42702fa0e2a00fc22b026e00d400f878301820e94b5684670456112430d84812d060c7c4c38a0d130623644c284a108ae0a3c4348554806b00d40f84117a0c615348604091a12e40fc08090ee806b0b8400f878308ce18640fa822d089206ec1218ed91f2a02540ea81db2a9e171cad2847e803f08ac00f8091027e00d450e899913d2045c51180cb0d7d04961bf81d6806b00d4092822b03e2)) (q (ReplayFast.packedGroup 6 0x594046834f00320cfc18f80a3018e07bc140808313350a0600f810d01365f546d6863501b25bd20f7c34f0682206c40e946110d6207c4c1855511b1028e0768165011a0d3c00f81c306820c7c527805d0146105c5038a47074227fc041843904820a1a0b2c01f067e05940ebc70b0fb2082a0b2c165014a0d04b1a96dd2f2e0cfc00f8f990bee03b43d98083177659e411f81751a7905960b28341067e007cb1a8f9901da006429080cb2395059605283412c6a0cfc00f8f9901da006418f816503ae2ecc5e38e4d17be151440e41d78136147c0648a1518a1059619f84a11a3903b607680a503fe007c60b81118fb23052076c01f00320d040768111014a07fc5d8828103ad044600f833f176607fc05240ed81da02940ff833f003e2f843ec8bde81db029400f81c300320d040ff808301da293c02e827300bd03b6065801f003214841a0831f2c6a026c088881b103a2304435958b17a21554616401986820cfc18f85b7014a12540658165003e037c00c81ff14062f245dc9635051e020c606809b2dba5604b49870510ea416443587dd120a03b44ab904d04ca0aba00cc495067e059400f80df0b6e032c0528341063e07bc04187b313ae006450147b3942658d200cc0a5063e0d042db849502ca007c0f780830196217400c884b1042043404d9635130d07be61a81ef1771059624a80a50b6e0d0418f8165167a30d44d3820703de2ee430b8c7f1cc655d4172883d18ee31e446882ef825e0bba0f7c0191901059618f83410b6e125406580a5010607bc0b2833f01be1ecc44780a509fe41241729703143624fc69e47b3814a059427f8495067e037c1a080bb0f6616da27fc20703fe2c9a0b2c165126202920b2c3410b6e02940f797c502aa0cfc6f08135010602ec81789b502ca20f441a862f0b2a24020b2c34119b6246423a80a52bf613fc4468cb7115605924dac33f068216dc05281ef1bc204d405d8083205e119c30b8ed92f8a027c5c682e52aea3aec446876f07321dfc84d4495814a16dc1a0833f063e285c63a8cd3010626d405d8b83087e027c1038495180a378409a902e936b31d400f963501be30140638a1483df275c0f789b5087e27e41038529825a08a4294822294372e1c6da8cd71b4207f400c45b786820cfc1a78c450b6e2d5c00f963517aa037c68780c900b6285604181ff1427560482445b7838602941c4c20707111256063810d039a206c2db8a1287130d0419f838901760d3c172862f227a02944e88083205e04d426397031bc2442489d893f092a1444892815917ad27466228521188d0e8e1d188471046272c1a0833f13a2020c50a833f13961f645af4a15874628543ec8cb2942b212c41088471046077c18f809f1cc6082c08649d1989e2cdc7318c2e93970cfc02d96490256118424484632d0a0f54baa499d867e037a4aac99d1831251eae596431d5a135a327c64f1d492466221844108e924363f28c1a91ff23fc751420384062c72463d17f230615bc895420384062cea44bd165224e15bc8b0486f90de06741968c4290df0674637482d9a0e0ca46354827a76a4f6412f9378884b1a4c4df41e78c22079a100c42504010546a6381509027453c518466588d61992307c3f70c1d1f763a588c68b2f11ac2cb4793852224623c7c525112d1e163ee8826823b185408e44b1889a12c2151c2a31919115e3508946806b106401a41cf88ae073a0f1c7cf03c51db63e789d08ec31f943f78dbe8e6f1f943f78dd88e6b481490091ac8d8b515c05241a5834a1db235fc2150119159e0769095265e03c48e740ed8ace489c07690ec8acf041ca9743ab8cee3d521b4c5670ade15b496242e985d21e12156d2bb0ace15c49f0429b8522111c232842e828f051c4098bb2828f031c0648c4680b7051c3f0805b028e0a6c1cb801f055a29fc1c3823f02ee1e3c0af879925b10ab602d814705360e5c0529457003e17dc280967901be10d411f817723661e3c0af8a7b14e61afc53a405b803e112402d84352d06243453f405b828e0a6c0529457003e17dc02d8a7f14f629cc280967914ea0ab411f405b828e0a6c1cb9635003e17dcb3c823f02ee016c3cc955302be041c41690172109051e14d801f0bee2a0c0a38b190a0259e421a862f047e16cc1b44147828e149c57e436986d22c1a0a3cb1b15320294a2b8aaf0892051c5689751045202720a3d649028e2c1c00f8a83053617dc3f58b190a0259e421a8369047d0a6e05483ab0fc202a6054828d90de2bf2054c0a915b62a5414d828d08c65924b1a804708920e6431784730b660d6214dd635014a515c555832f0136592409583990c5e2b342d98439045259fc58140a9814a515c00f85f70a0259e421a823f01522b7c54f8ab3051e0c94aa989ca81530294a2b844907325d4400f8501086a037c2fb967901522abc54c8ad1045202748df8033020e412a054c39908c60294239862f2c6a17dcb3c823f003e140406f80a928ae5924023844903761e1c2d9863b029e18d4aa78123104a4a7c14d43898712242c65642b78a721e4c3b082b709c61b12395c7370e56285439587290e6a4fe24a8c6ad00f61854a594939820a4d423fcc7f91271224607b90468e132554384950c8c07180c4484927ade2249cb45910e91e7418c83380f7208923262dd9078833b0cd40ce480191e6) (q (ReplayFast.packedGroup 6 0xfb40f0414580ba11740a2805b2c9207fc10941458ee20d740a28a5b03c3486c2d0877f0b6648520e6c60d185e30c4542845d08c60564b4285e508e90166031833f0682014c0768165026608fc11487d9196a0164231968508ea17c43d88aae837f031c0a380c9045232ba0b2c01900a60e1400c834106ba5d5c0b241b381be02a20b2c01900a6107c4ce80a8828b0fb41f58a87150a017452d413380320e1402940ed80c600641a0805306ba5d5c20f833f070a037c05480ed021b1f645e840ed845203663ec8bc48153027401980a9020e03c48df40a9a10e03d482540638032014c20f806315020cfc00c8053083e082c06f80a906820d74bab831f070a46fc11f80d90452313c3bc8ca881b332cc6788cdf0f0e3fb2054c0630032014c20f8341067e0c7c38e8385047e082c04881fd07b62b04054847507b603640548bae81b30f6c3c380a90cc62e52048cbdf179e30b42a78c1480c700641a0805306ba5d5c20f833f00c607fc1c28bc3179e037c1058083122200cc825406380320d04029835d2eae107c19f8063179e244406f820b237d018e1ae809100320d04029841f067e082c03180af870a08fa031c1591c5a211c4248823106a018c5a385a11201024600c8053083e0cfc2249649113a26741c2862f041608fc0ac91a70b66553a031c12d044630fc04183e9034d01762f881fd2e7a25fa02cc05907d20f5c54f40598c1a031c22e8059153e07fc0ac85e501060accb25847480b30d2c0f64053803202442fe945106820244031801900b204ac02989d5144608a41a7843d294e026c157886d0ee25a5a029c091003e018c1ae833f00a6036431d86350682112400c85fd129a0d3c07680af08ee529c44e85332a9e043402e83fc821b031c0ff90491d0e469c0df87bb031e1b6c8f691cd05e6512a076ca2d00c502be08680c703fe4712029c12b06820244224806306ba00642fe894d003e0d3c19f81450282287402980ed021a11740ff80af2eaa08fa057c4a30b5e135406f84b9015e249a086c9c3074216a2076c12b012205140a0805300c60d7400c8a1d068211242fe894d003e0cfca6a80ed07420f648ee40ed812215a409581450282014c031835d143a0d3c06381ff12b1014e031835d0122006450e84a30a7e0d0422485fd129a007c1a783fd1b5a14cc02e805308ba031c0ff80ed00fe4a8c9ae806f03ca471c8df91c123920564337803d11f61a649c340ed83fe128cbaa823f0b5e194a048c0590d260244031805904520d044a2409181220164031843d06ba0d3c00c8341067e0c7cbab809d01da421cb81970b248604ccb388135006503b607e80ed1352271c32b8e6281db020c51189e3055e3e94731409193560162031c063011a024443c8063011a024400f80a393d207fc4c440918fb20162031c8c500b300641a089dd137e0d3c18f89e10106016400f898d018e07fc04689ed045210e4b36810d16e60aba02cc9e114321f2c04f89f9087e14a200cc059069e028c00c834100c6023405287cb040e11d4139899e80c7016400c834100c60d3c18f89451ff609cc3b8898e80c701641a0833f12c2277202cc05908ce0d0400c80a3121602ec19f831f0c2e5f14aaa836b0be60244031822705ca0294076820702ca45143bf95a9073201446ca867e82cb1da44a78445073205e4a6b835280c70c7c19f83410032028c05d80591216018c1b585f30122059423997c51bc20b9405281b3033e041c0c99745013a579488e41b3a2622d1402896952d1a150c6ca84451cf10596485902f014a081c076c475166e2d1c147820f1c09024602c847300320d0405180bb1216018c23386172aaa5f146f081bd067e032c81d82e501da40c45a290390482139c81b809108f20782076c05900320d0405180bb1216018c06582e5205e18bc239836b08ce185caaa97c51bc20cfc07681652e8a132c12040ed88ce06f423c81b9085e02540fb40639bc20cfc09a40598682006405180bb067e01640e680630366242c0a380ed22163f74b17874e80c707341a080190146242c05d833f01be051c031902a839b0d0400c80a3121602ec19f80cb039a2d140f79039205e40ec07a84e720560244b8c9694848340e481d84e7207e1d3481e84d704de572c81941ef839a0d04ad8863f0c7a58bc7ee833f0e361d3a0e6c0cb00b20d0400c80a3121602ec81881b3124202720d9c33f29a903b60a3890b0dea1d2488b911309d627442908b3f1776200c61b405980b20d0400c80a3121602ec19f831f01be051c03191130a422cfc5dd8c370bde10fc0fe81cc80c7051c06f890b0176444c485810713a2148459f8c8b177630dc2f796812f59016600c833f0682028c05d890b00c6032c02c81b30a4203b405280a3067e0e245ac41b3a0764614a6a826504f6444c8ad9171076a4e04314870a80b3032c1a080190146242c05d874d00b240ec81f84e72072132c3174165a06e09ec81e40ed81da018c1a080a3014a081c0ff87bd16420e64591824107be18bc17285b3165625540d98b3281db018c06583410032028c48580bb067e0294817970329aa18bc89e91090b6614840638955140a344459440cb81060292031c3410032028c48580bb067e0d3c052808311c2023481783a129aa018a051c0ed02ca0d3c00f8019067e028c29080cb01be472a051c0a501da) (ReplayFast.packedGroup 6 0x5a40d482190db20e7c0e2808f0cd900e60088105145232ac1bb803904d6081c1ef41058022041414f815305a6186a082c617020a247405241058422081c0828b81040e08444b641058022185c085850b2aea1004422835a81ff2cec19b8b7c80230044514829f14560a4407f83a1042a0fac8e280f7262d03fe0088a29053e0a4418f80ff07f20fac082902102a503fe07f92a307ad041607f92a300220a7c51483f907d61afc082810b08da04ec717850c81ff0044515829f14520c7c0bd88e90e1203fc1f5417b852228ac006800b2e1a0ebcb5a802d05aa0fe422781532e71004600882e502f623ac212417b87fe05ea159c2b3244906960d280f711ae177c2b8856d25a1069620d81a50ae215d491041a58d2e46c20bdc01100d20b9411f83e1082d004621c85b108ba0ffc1d1831f07b606940bd80111dcd117621c85b10c2a25cc052443987fe10e2220c441066a0cdc572443987b608fc1f084388883225454a43d787c20f6c1eb9316882f1e6420b921d01ee505221cc799082e5052212c3e107fe08fc3cc84171325106e911922f0ade46f220bc711066a17a21f5c08d07f10f9ebae83df951a0ca455a43db8212042c1f0908c87af041408590d4875f1c2401683f887470c7c1c6935101e6042c82943a1863e18aa1cec89120f50e3618f807f12710e2666887d9199d09ce1398c0286a7362c1a5c7d91b110ace90f856f23650abe4c2832f08490a1e06f808f2c9e4662140c0df26a109ce3ec8c0084d72cec1948b5484a71f946204247852e0a4405a42418eca1e52111c7ef189d0866416832b066a3122109c6df10dd083e3c587871af507de0fb8335066e0cbc66641f783ee0ccc19c8c3283ef187c637411ba0e615d4847404b8096135a06ec20f018b037426780c481bb00ec06e84c92d3503769ad811b01ba02740fb93650a1e12bc45788cd25c64d64396809d0a5e13a410c88fc83ef4d6c01d84d302364d6406e809d26be058c9b181f726ce1efc3d297e926ae4da444f83b52a2654cc9a341f7a6b2027401d84d302c64d8c273866926b6046c06e935f0ce61f143d5935726d20ed4a5593470a7e019c9c38498823700ec9af86950d324da49a383b529d5037601d969b00764d7c2d085990ad6046c10784c9099e4d6c2b6856f26d24a8434e8a09014a17e406e411b807618ba06ed4eb29be0eec3cd855e818b5a6c01dc03b041d01c606f80dd00e25f1201dc03b0b6200cc04e92a322920404971403b80764d6c263820e8077084c9ac809d03ee12b426b803b0066031408d8219a546452208dc1f726c213a408d8f3725d24d942878000823707dc9b08f39113e1c5c345934701c6019c0808135011a0b845cd83fc818b0274109935903ee12b426b803b00664d8434589d3018a452479c891f113e1c7440987171e6e4d1c45088f90f164da2062c03b042607dc25684d7254600ca01dc5af0ad6084c0fb84ad09ae4d843459359013a088c8ed8061073a4e2445688b522920ebc01f935d268e0864043970301ea0234035814f143a4a8492b93570076046c1fe8515072e031412542238ad607dc9b0868b2546452479c9389113e019ca899347095e3cdc287936484271334107c1ef214107de0f784d1214107be04e810725c507b63f28cdc83cb28cc45d41e197f61f6c5fc41cd888208a41f481310eea203c24541bf88ee541a0d9c2470366500c2ba941a836715bc13541aba11a4c640c7928c82cb1f6454b415f8cea523a0a2c4e909de43ba099c4e72071024687684ed207901763f184dc80b31dfc92940198032014c2fa805d0c5a02440ff80590192031c029833f0c2a34741d1823e80bb016400c8053083e0cfc21a40598032014c1c280af0122016400c8053083e0d0419f823f026607fc0fe805d07320f9a099c019047e02bc048805900a6107c1a0833f02660514231805d06a211141fb86a502be043403180ed083614741c6855d1109057e0578341067e183cbcd833f0c1e265c129852307ee1114231805300320d041a885f50d4a141c1a886e10c463d6202ecacf1562298402e8a9c828b04cc0488019047e02bc029841f06820cfc0bb8eef02be214456e8ab300ba2a7a099c019047e02440ac8053083e0cfc7778019015e014c20f8341067e03b431785c501be221426696f481db1bacbcd857a815f024400c8053083e016cb2481ff025626741c2862f047e16540ac80af1c5a469c4248177106a118cbac81aa815f00640298385047e024402d81ff083e0cfc06389cb0e150246048801900a6107c19f820b0fb2024400c8053083e0cfc38540918032014c0578385047e016c02c841f06820cfc18f80d901da1f6404840ed97a22f845f5839917f61e2c0ad887681b303645e140af8032014c057801900a6107c19f834101d904360bb86eb2abe295a076c31f012204344ef813301da0362099c7d9166503b610396bd1cc6020c41c8a7514f62a0c439828f2d25018e5a294910562221202cc0ed00320d04029835d2eae107c19f805907aa0e14317823f036606fc2ca806300b659240ff81591c5a04acb3a4063867e0d0400c8053083e03b41ae9757070a06cc0df80df0c5e018c2d9877f0ee247540ff81fd1345016600c8053083e0cfc06f833f06820064029841f01da05940df8133047e018c1ae877107b601640e68145150e))))) (q (q (q (ReplayFast.packedGroup 6 0xe8e0ff845883d307fc0f443a1874212440f892de8743083c2dd872e873f1dcc9f84389a9f25bbc3ad4097812e023c4424377887e0e9a14ec7610e3d085649487d2838f006452097c4821f006424040cd819a2052057c29d106100c601890d6814716c40f58924809f013c255405f80be02340328215014a07fc051945d021d028e10a80af0c35017e046806528ae085402f80af038d017e0468065042a517402f87d901450da68af93cd01d647fa156c36905590d7eb8f88df04a90196032835e86cf0d9c0cf819520c50d9e85f819324c90d7e00f831a845308a41134359816e5cdc0ba41618bea05821a7d423134a50ba1a0c3ed16c50cfe2fa8071012e023c284433184161fbc36e432baa8e53242844329ac9e1fda192d6dd1a4507b60f68cc8864317d4ae442ef8a26143c8e442db8f06100216bc4bd04920f2a16ac4750daa2dda169ca3b16d50aa63c7814d0d6a49d2107c20f0aed0a8e37d88cb0e0508b6881818703264b7c94196e129ad08ae11584750da208b214fc12f02622c8214acb9f025a0a3e6a6812f16d50a364f584748123024487d426b8fde1f946f44253906a216a114c12d13f1089e4cc8a188447186c10cc0190905084e15487d483eb27e44d641eb814a101c0e58019083e016c0a98455051a07ac230823f0f0e07d4537882f0c42211c4268823126a1f5c37a97c7155a10fc42c8b052aea16cc2e541f58fb2054a0f5c153014a072c20f893c839f006430d41cb939227820e3d541069d07164f987e90f7106a614884690a7a0d6209fc33b08ca0a4422394f9105204fcb86947f05aa26dcb3441a7814a515c0d3964f1249069e0a980df086a196c070815323a622243ec878482a72494069cb1b038e2b0c0d48aaf014a069c58c801901a62b7ca2e8ad115325d5c190815281a727a402d8a710be2071c5618afd038a2a0c06981a9155e0a3c21f897f03fa0c940e78838838f06a45578afd13d2016c53880a5163617c40e28a830c22071c4bf81fd01922c6441c833f28c207ac303945d15a22a64bab832f02a506a60d481c5150506a60fa833b0396111c14882d7044e215c04d89e900b629c458d844315fa18440fe80c90e3220e441e881528c222041ea81eb0812181c38681a906ce2b420fac21315fa071454186111586072c05289e91636111c02d8a7103fa1b4c42388230e32026c16d829503ea5f1c420875684272bf40e28ac3068216ac58c41f581c22c645618afd01a6077c40380df065a48220e5c0a50dca2c640d3c1c513d2016c5388a8303fa1c7457e81c701922abcb2781a6838f27a402d8a7103fa149c064809f0666152458d41c593d2107c05241a996361c343b88ad0834f037c070880723a505ee208863682d3143c288921882a708a406e413b8636043e00f861881ff03fc86880f721e903fe07780f127d9035e23482912c55016606b8c73065e33443ec805881af016419883350fbe310202cc05906620cd4129405998e20cbc667403998e60cd4197838918e60cd409d80d70a7e041401c8011037a0c7c104815301fe043c5bf853d029a2d8c3c787750a7e01620a9c15318e6020c19a80d7020a00e40de8011063e069c0bd801b0a7a34dc1f4843b02d105ee0d3813b020a08246398335007206f4008831f0352043c6c4853d02f61c1c69b41a9834e31cc19b83351b31069e08281bd00220c7c0d3853d021e1fda0d3c0d70072054c639833511aa265441e8835025e169c1af415382a62a3454c87df152d054e09d810508820294008831f066a0cbc55086e50aa21b5c151413b8276275419a89fa827700e4046829f01ae14fc082801107ca04ec30d82d31352100443e413b811a0cd4041861b13de0b4c21989bd2d5a25c411f40d7820a00e40088c73066a035c14f808d13f6186c16983e513de020c4de812d08020e9206bcc73066a035c23788a2821f11ac20c87cd0275035e639832f066a333c6398337066a041401c801108d606f418f82911b1a36640a98d8915ce020c1048b7f1a6e0fa4383812d02f6035c20781c71afe026c1f8850481af08245bf8d891a6e1c1c0bd8ae7025a185c235883f107a208441a81af034e16540aa81f90182035c06a810f0db210042cb86651e6e3d1c525919c821f35fc4bd8521021d05ee36486e51afe103cb20891a82db05344e741538a7a112c402813b8856006a082c105066a0cac1114105802222f45148cab027631c4008837704d60f9c30b8039020a03ec38c883d11a20bbcaba8218820b28a4008861708d651945148cab027631c4008837704d600e4060810518ce0284a80883f1042043c2908c68820b28a40088cab06ee09ac09d8c710886185c235810503e904ee514801119560ddc13583e70c2e00e419480831a1a04ec68180a12a0220fc410816d047e054c10c95751451054e221846b035205540a981f882db2d6c060810f0a42341209dca29002232ac1bb826b0652343422183e7010600e409d823f07ea22ac10c81698b4e293209dccab04261b94514801106ee09ac1948d0d08860f9c0418617007211ac08281f902a6086436c813a82a7110c2cd897103960f54a748cf2827728a430b801108d632ac1bb826b07ce020c10983291a1a110c08281f911d20c7c372801b293e168424f8cf31212262c03a85d6820b32ac10986e507ce00e4008815502da) (ReplayFast.packedGroup 6 0x65c0294417a922014a204c5c500a50fee434805287f3191c02943eb92ca014a1f3c41f00a50b96172805287cb59e402943e38afe014a1efcc8d00a50f66bdb805287af5eec02943cdac92014a1e1d7c500a50f066f08052875f25cc029436b86d6014a1d2d63500a50e2e4968052870f248c029436d9156014a19cd57500a50c864428052855f1854029424b8b66014a121c5f300a508f630b8052845318b402942098c4e014a0f2c5f700a5076e2fa805283b318bc02941a980a61a9c2fa89b10d8601520a4d5e904920c5a0a0c32100a5048e86190b10243019c34c824a815b014c2fa869b0485029e2c4805281134b6496280f72379015e103822a803708440ff8272802711cc029400f80a617dc22781d900a6003c090844f0522004c23487bb110d004e0078121089e480c009829103765864324962905f6014c31e844f0bee515c0ed83c32bc2283a007c0532c9e1004104800f0242557c2279203002606ec2138421303a006c1e680a7016602b4b0c80570112029478496a712be0792090c053047a18ecb278013049a015c1fc807b001e08242d98226801f014c22785f703b2014c009800f001601ec03b863b0b8216b42c5400f80a6003c443401b852210bc0be81a8801f004cb27844f0376003c00b853b024605040908149003506a632f87f68293014c30a86ab0d5a164a00dc2912c3211a411a81a9139a1fdc371833d00350136114823e80271b14009964f07f60524157833903221fdc19e8c7328fa0134042433980a6052400982090bee236c0bb4329acde014a18dc5b100a50526029844f0bee076402980132c9e0fec02b8149055e08242d9863b0e12551c3fc42af80a6113c2fb82af0b6618d40ec42af80a6113c13f80132c9e08241fc920300de0aba173c06f29f50abe02b822684ff0e1c029423d80a6113cb3742298f3205dc11492cf27ae180419c81f0845305dc243820f0b760ce495c4227847e05dc3cc81b28347157426c401380a6113c2fb801303b106362b8818520e1047618a848f062500c608e818d006104760c6811d03460f7a0fac97704f6098495941ab94020b9c71b401380a6004c05687668317175c0294013ac9e10040098149867a0ca208ec1ab031a062a009c053089e17dc0ed80a703760a442348235062a0c4c00983cf0792109c1ab81a9029201d408e88c283cb597478e4085810a03740f2896a810b258c13f808483cb098413c90b083c301b448241cf81c65c44a3e41cb85623c343ab41af8eae1ba4bbd9510827720cc0d740c789ce13b48be408da732098c860405f8eaa08f426b40538c360c6c029864b00bd014e157805280bf031c02f836c80a7017c0e58229018e02340fa82270c360c6c02988310716020c4e340c780be089c10381ca80bf017c18d801f11c60f6406f80c70276073c0e5413b818e04ea0e7c1ff07ae0ff48e240c7874a0c6a018c03120f902f651f963c80fb073c2fb9679017a073cb1a807d00b659240238019020e007c0dd823f07ca16cc06381e50efe053c31a88170246420c72195c508c607820f2c019039e01f4b1a82c507ca16cc063823f017a0aec19d805b2c92011c2fb8107003e0e640f0879911ce079423b83e726ba23a426880a901c20eba0f2d64903765694b4240c7ac9258d4023801f02ee0e64aa740bd839e016cb1a807d058a0cec04d85f72c920c7c0838449003e02f4700967903fe08fc0638489090a0d441fb8a332f0502f60e7805b03fe01f419d963501360c7c08380bd07c608fc0638488817b073c02d963500fa59242fb8107003e06ec231967903fe011c11f8159017a41cc70981212a9e1824ae285b3211e0f044a49092817b05640ff84370c6a16cc1ed407d839e016cb1a9649020e007c1f1823f00fa02f40ff815903ca0fac31a85b30c5d0fae02390730242557caa786090bae5b720f2c449003e3804242835107ee0792100ca1f040102f60e7862f003e112408381cf2c9217dc03e80190b6602f41fb81250efe18d440b90ad147e27da05ec0190179031e06381ff1a123a0a0f0c15b03c207c21f3d079210a0fd4388407d87c6073c1f2879900320d14232801f02ee08fc02d96492c6a011c2fb8107089206ecb42812507fa0dc41f384732b4a0bec17b82f9015201f426883af03e216ec24843af8f320ebc1f592d925ae4b54393820e87d71e641f582650ab2000c1f8c0f523790fae94b80f5236d0ebe958928901ea46aa03ec7990b6605dc11f801900fa20941d784c50b76083c432872d21010f9e1fe8465020e112400f81bb240605743c995a51c1e16ec72343e58c5e073a1f1c387039d0f7e83989b303550f6e2d0929487af0fb41f18a10834301d4a6441078342041c1d2419b833603be1eb80ef01e2499a1ebd1a10212467a111d64f01bd068608381a100be0ff20d0c223020f016c2fb96790342020cb1a9649008e01fc00f81bb047e041c3cc862f0b660ebc388876287974d4410981ff102d0ebe23b8473075e547c06f814f05ee56921d7c799047e1c4441243a7864e082c3ed870a820f068400f81770f3208fc04181070e22000a083c107030e067c96441a1810658d4b2480470892007c231862f0b6616c411f847f07ee1dfc4a7954f01b207fc0ac929a831b06340d08666831b01fc0d5818d0cf50e962318449039e12021cec39d20ed)) (q (ReplayFast.packedGroup 6 0x106e13f84ee86970a7427683c108fe1bd40eb80190eae1b2405284ff069636fc23086130fae24d4426862102210d2e3ec8b8f1b620d2c2218995291a24ca0ebcc0d0fb2302a087c29d09da1f0418d83c100320294775925b0a020f3422481d71c12043c20d84630f6a1b048dd44ef8f32192c25644ed86b601a42b483f1053a23a400c970d0786119c172854b2bb2088e3bf829d014a0f34312970d038e240a047cee7011e5c3411180b889cf139c2e944eb8dde36bc44688a52281139e3f0855a89bb1e6410790848337066c24d44c3866e14ac05096551b2d080e101873288e3125c0fe83dd91720f72209c4132945110623282470639025604a82f700e103e607c800286a70b4c0fe881685a70b4c3b885b885c71ebc3c58787041e164468041cd822215346eb41118222110400c835b1b8e07346a4945d1ada0b946e795d90fea119c68e8c8b05c6305a0e6c11103b2073418d8dce839b0d7422080190aa60444645835b1b8e054c22097c919c207346ec42f18fe254e2088c44106a60db4261847103b200641f386510786119cb5681110b0a576426e878916de0bc46b14353898611c41a9801907ce19441b58467022208fc12195d90f0e13740e3879889bb1dfc05d943b01fa46321a9c7e506a5136611e84ae8987130c05281db07ca130c0f58440898711c422781d905ca092c26c87d91b9911c6238805b124911c60328441003209fc224810f08c6130c0bb879908e208fc3f892d902164b1226cc4d90fb2371226cc7d90b3a3052261c47106c110ee0ff80bc85ab02ec16a42d99692028464042d585aa1094817415b82b2056c21d41ed85b207b2202c8cf025a259a152c511235d07b615281ec830f061c0bf9070832742140c99240870f0c141ef4341898e092c18d85950202158c11f86352e0624fc0519137262e4c541c39247251a03ac2ba878f080a0564486410183920d04080821103fe0fb45f1410182020d6e12581d882030d04200877f12be0d6c08091768683100411e8339095e01943bf820704220d02257c0a501460eba256d6d92dd21e52255c513242112662878519242511468d792130d8214843f8443181763baa207d11f0f6a4482202c531025e04c4a7b8b2087e313440ec43ef873a020c1c6814723590d061a082a8842b17c410a439f883252cc03c83d287370d0c3c6434b8be217b45c742b3ab4a0532138c8ed11d2136a074cd2304e2130c07488c701ee0fba074c0e902060aca138cd230986239444b80eb0e69063e38788a6831b063c0c6422f8cde521c11740f981f254d4821426784e212620f8c1f1000507a63fe82088313099c14e8521088103e608080f921e904ce276813282571e6435187950eca0f22088c7e50312127c09581e90696006408882f18786119c24181d902aa12041ea85950862029410397ca83d306240f48c0505e2367a0f4c12b0bde1f940c481e917fa360c178c23d067107a60958189093e00640528207022208f41e1846706720764aec81550b2a1fb46a041c9814607620c4c4410256127c0528189047e0c6c1b681fd0032118430987d91b4e371405085a7025e072445988391ad65184a2e82f10efe351c07b839e831302940fe801908c20e6c42388491046222c3ec8da7081e25042028d4713ca51746b5412b82561f645ca412b83ca0f94052849f047e110400f84490432043c28081d907aa114423180df0b2a05dc3cc87f102562fc43c383f1031104ae11f801f0fe20f34095860b03d110ae290842a893f127c290852b1baa1f646eb44a1841e000a24fc5d30a4e1fac6d34499922e42920f8c68f2515055e0f88d7102ae307224ac2fd07bd0f5e2e3828f0d9e0a3214ac46702ed0a3e147835d02620a52116c7f3045a1f845cb422d8df21bf45b041fb8fd6167a0c8c817147a07ec5b3876f16d506063cc824b0e8608b42ac8181210205fc8364081ae1e020412584a307ad020604084cb03b1020606d8447093e3eec05981db07ca08fc24f814d2e2e1f24b87947302ee590c04084d1092a037c042849881030f640c880df059a13240d28080893f0ff4231844702820b342404495892a050224cc14d028e155c4a791a4892b0b3406dc409064101ce03980da886b2c94abe83b70af906660cc8434892300643ab448b87fe0f844934487868e0b343a7447f80321d5216ac211040e0b545bf4477948608a21c0c0e1143e0e020f6c2a303d911ce21087ad087d11be0ed822888bb1dfc22d906e886b435421a909083330664937819f249506660c98199262d11663bf856300ca41e486f8159102d11562528504889f07fc1038b2888831cdc1a9429988d20a6221fc4010d120ffa21dcbf90fb22fea21ac19520cd08360c9817f2105080e101820d086910e610882070f0e2e0221ac1fd176d058615781608837473c913810b240d058620d85c3041102ae5a295f501560582049c0b50176024c20b40f381e64cba219d3a104c6432a215c5270ba5109e48d88b7117e518442188fe884b242c14e441f90ca09f407580f1207a40c4132903281fb22343b98602812f025c07e918b01f643ca07ec1090206410204bd16927d603f48674053812e014a0e3c1c700a505860b08052867f0cfc02940a38146014a031c06300a5106e2c5805280e301c4029441992a2014a1c2c38500a5016e02d8052832f) (q (ReplayFast.packedGroup 6 0x5c0c49f802d009203cc01f88eb26ba04841a482cd0281048611f811102421d3c181812b079e0f840928129054a4b22094c5751152144490e4125a58e16eca044121819e1d24357825b2cee1e62079c06b099a036a035c02300d6133c079829503b61bdc0f440f3899e00b4011833b08ca0fe4190968506e5039e1078dcb02ae307406491bc80d70124011802d2e0624fc26986ff26ba129411f81291fba39b41f1402d83b2008c0ed84cd005a0cec11485cd064201a603e8372805b008c26680ad07fe1004016806b049e01a2056c5db0f3a105a035c35108d2004ca3740698c7a008c26684d10092076c1a495b102221c3c051840904520c8411e92a30036014e7958f270a221952016c40107fe0d44234831b099a00b41a480cf0f2a27c4282402da8de1a1c1d4402380460114024935d010e23a426684a5062e01ac0688385047e014c01682ac80a70c5c11f81a5005b0a647e94023858200b42f18049015a134c18d802300d2014c13b80332d6a56c4a47885480d3119414894f9088e58ac475870080a75c0c1e0893f03d60cdc197804d0aca2f340ac91b6809b03dc07940238bc6076c011885511d60a5a011c049005a02b4269831b00460e24a4c4023ae060f0449f81eb08ca076c282823f007e23ac9ae88552c561d6c0bd82470a020f3423d8381024a056c0118032805b076c11c8049015a0b840738101009a4a8c034805304c25ad401680e307fe0e5c0d3837d0bc613940fb80c504de387444f8717024209943da93a4824304849ef41a7809202b426980e7009a01a4b5a80e30ad2092c14482da81af4e6c28793a2809b012405684d301ce040418d84e502f60c5c02683ff08d20d4418982912ef61b1c01980d7010e23ac021867901a207dc137883b1c3a03ac44f916110e2459a06bc049015a134c18d80e7009a0ffc18b810112fa230c449404d81ce0c5c0bd8049015a134c18d80e32ef60ac4b5a80d70dca1c041f0846d009a069a080c401039d039e0738049015a134c18d823f00da23ac19085cd0bb209740fc80ad00da5ad4475810083f301b42b496b503f20e4439c86791a3e0c3cbba41f9a6ba050c1da83ff08d2093c1db853d019e07e40fb81f1964a07c212ec06d11d60c842e6935d001a15a4b5a8049015a134c125807302020a6c1ff824f04b90a6e1c882898cf21dda080c4010ac60404144412182424e7a137c29b104d02b6267826f015a0b0418b894b0d4211a418c42c183b64a8c14bc3210b9a08a2137c1db0ce208e2056c0d101590986029946283eb0c5c234831508460a5ca3d85fa825325dc094827b04de4d3c588934a825304a40fa8261278e15bc9de4129a71e4dfc2b792a6809304a402442ab8b8e101a024c04901b50a6e1329398852b0fe4190423b898e0762024c04900de23aa024c23b0092076418d824910ca12fc0ed8229047a15f4b7180f504f909d60ed82748477130434f81db047609d602a944b0db61aea11dc4c5098219c41ec42398ffa08a20d5c1ab05da27d41318f6284672c942be4049809204a625f81d880930a6c13a82330c7a12dc25d80490562036a024d5d30a0a105c3768049072a138c11d8239004e0dbc186812905070ecc14a83fe84670a0c14d827502fa076c02a867d0a0a1ff420b82cf0bb6082418d94b32bd208cc12482ab05821d6c44d42ab8cfa141416782aa8467076c14d82750506015433e85050ffa082418d95e92966131c16795cb04660aaebab837f06525e6a119c67d050609b4119840110c20f0425a87150e560c9a141c1db05050a6e0ed869f098219dc02a828389c2512c158832084f32324870427583b2131c25f831b049209d4a3e40938126141213ac26d0812018a136c2c7058a1412049c0490125091602a8a490471084e3ac8406841b25d42c7803b050627d20ebc1d72f56037413c827b2191075e0eb90a301ba0a0c9b841d783ae436413b90be83af09d4b89419b8106148486a41939132116ca448191840e0b4a0c6c14d129e155c837926b021249e20c3c191041a28e20c2c187032503be077815709b905ce2c18176821f023c27340efadd61d143a090ec811f0a740528019021e023c23f8757309e020c0c28d2307820ac40eb817307ea1d6407787f90d4e05643bd839c830b006423f8f370eae02943ac82b10309023ec27829d011e194400c84672bb258dc00f823d0672053405286250efe120c1e18587021e2264169818d040e41820c6c08f047a0ce414e801908ce57643bf810f09060f0c2c386512c6e2264122801f029a029431287a104da49b2077c5791b65023e087829d0032023c077418580323b9a077c10f053a00640c280ef03b2092c241965f104a1e8410940ef853a043c0b9823f0032348c05283cd06b203bc125849b033606341ce40ef853a043c00c8d2302e60f341ac80a501de08fc31281d728ba05641ce80cb071a15649624185853a043c0b98019014a1e649c6945d03b2092c1e540ef81de23ca0b9c0191a46029413f831b06da0aac05b97370936066c47981850c4a0e74a2e8172821f0fc414e8019103211fc3ab834b021e19e4aac841b2b2a1ddc3e6829b2e81106e20d84ed0496044414e83c103ae1eac3d487fa88370d2c14e84ed078202940eb81ff00050d2e14e80190eae11fc27683c10f021a8c20d834b06da1e6425680cd0f19) (ReplayFast.packedGroup 6 0x8f41e1812709ee3b9a033c0050012015418d803303d61294109947d168a5c1cae9837906de3b8c1fb879900ce06f41e183c114a6047a033c1770dd20186238818480770fac0f840338fee0f9c2528009000a0124088803b00663d740d58f070466099c43283ff08021134288827d01be034446e82f70ea900ce00480610eaa0184004803280c300ec1f384a50012092c00280d1136206a448280170eae0d0c05982c90f221ddc59282db2af900ee1f384a50012092c5a297070dca112c055803b00e601840d48e6d10c1018618d803b30361b940be8111047e002402481db0ea239b415c833d0a0e515c2ed8331164a00844a191c90a1e474a01dc6e502fa001400480490c9a0c6c01d8751048a0ae403486af28ae1e645929563295900ee004800501a2037c01d8331096900ee37281db1cda11da019c00500661d3c17e84fd0076122a02ac17d041900ee00c86e5101a033a011c0c9102d002601187f70636132c0048005009213940f5806109be1e646e480550076251c5648ef711620f0411f815b01060e7201dc9150076020c85e90af04be434201dc20f066e020c86687230075018612582a100d63b94033831b047e015403081eb099600240028049010205340c9858701061d8c1e1818702350206125800503b6007c1e6863b06560f2a035c7c900ce015412582a1063607ac004800528ae064c2c3925f07860f2a033c055099600240028085141e5824b2b84cb000a01540048085141e582420b84e309260c6c12582a103d61ac4033801f00e60f2a033c24b0b2a05341eb8199249e042c1b3406186361e7a02ac31b0f3e0c6c0f584cb03b60154114823d0ffa5824040830680ab137c6e4831b03d6132c004800503b601f411485cd047a1ff41908177078a0b34143834508822094023820f08e2060439686f0805b05dc11f83f504f1002633b802309961aec00497bd04da0c1c3414009805a019c33b80232a2e115c265802d056201ac19084e300120014030808b00aa0672045c65900e2348a035c67700463b7a016c6c9005a5ef4341402d8d9219dc002802309961aec22b9517005a141418d869d00d65c5c78685810fee07ac26f865905c65702011c4cb004500b633b800509961aec22b95170a0a0c6c34e87f72e2e3c3426f8659041e0cfc01680ff20b901ae33b871d0e4a1cf422b951721e209a49e140678cee05f400484cb00461414a6c97bd2e2e3c3488082bf00c20cdc18d820f069a1fda030c02d000a432c15880051dcd00ee38e84d509ae018401d808d0cde387401e889f2a2610ccb04868500ce430c9c290b080cf098c9cd80d71c6101860b1951721964e8433b826303dd015602a800500c210041ff8469038a0d44a37804909ae019c2828f0d05c213541cb84e503ee00ec0468e1d113e1c5c016812280cf036c00280490316135403083ff08020d4423484d70ce253641e9812702c60154b0481c503b613e42ee823d03e9015603083ff08020d4400281db068e0d24234805500d21ffc03385d906420b3420b4069800a076c0de81bb0bb6002459286c91c22141c162858c80cf0d1c23483510ffe173c0d584cb04110156234800500920bfc17e824f049a2924149868700aa115425280b109aa02b420b80270bb216fa030c02d00c20fd4203406180d20e5c002804921aa434c03090dd00ce143c85f8731066a361a030d0d321aa01840358f370ff101aea3e960f010901861a3830505fe0b8403090512166144434c825680d30f840348347069201ac00282ff011637247ae408b800a0c14162892680d70f84002804900d600b4869406b80d20f84002802d00cf0d1c27290d521ba143c34880612a6e22bc466872d0a5d0186033806121660bf4828406987c2004400290bf005b020c2034007a4b226e4492400583b60dac1c28007005a001402481db2e0604d449f823f00d201ac1a186e528ae2c9404588c305d221fc114408b800a001c016813500d201ac1a19457164a1b940888049011609b428289c500a5022e0028007005a04d4034806b0686515c59286e50222012402284cd26ba0f8cbdf805280d70014003802d026a01a401983d110c207840d795b119561b1c07a883a80d311fc00c81e110c20f440d795b10d8e03d4085883a806711fc7d08936805b133c011400783b20fc400284cd000e076c11484090ffa0c8401f82b126ba0394a884007899a00140ed822908121ff419080e5000a076c114838507e204d426687fd08120c84158803f26ba00b40f583a30066038402486c700d2113c00380d704ca4fda034c1eb099a076c11487fd2e0624fc125823f079a515c31a830728ba1e541d0402d868e06741d3883a80531e1c38540238d6e1ae413a400797fe097c44191f50a264efa002c1db07ca00141ef92a311d2129c06d4005827a5c0c49f802d09ca01ac26884cd01e607ac011806d26ba5ad44758569005200cc10b981b000e24ec142827b24de45c496493fd0116001444f8e1c800f07ac024823f00d203ac003827b2346060c8db4007a43a483c8d78007242101a6034827b225245bc2ba917880d3465489685752301008e07980230676006403584d12e0624fc016804900d2289c3e180e7079e55842a3820081cf07ac3cc83f523e6048407380eb0e7e45ca090c12501d61444178912881e7008c03584cd09a2)))) (q (q (ReplayFast.packedGroup 6 0x314363804904de13a48b387a922d5001e0678925015a009c014823d067201940489703140a1334019874f05960b1c15e86e3000e50dc4a382592eca240c3e88068800f24946398065000e0ffc0689259072201a2003c065037a11ac11a87770fa20b6c00382a8806702b404884cd006600a411e833900ca5c0c50280cf18e60c6c01381bd27021d24282808f00aa0a8c3d483ff08020b74235844b05860b6c0249101011a031c04e4033819e31cc014806524b600cc2434091819e31cc4928083015a0c6c014823d067206f4058846b01ce0d4404884872b8a25bc0d54091805206f4067831b015a31cc4928083016211ac11e833901ce0d44161844b047e009c03280e509ae024407787a90f6a03cc97389270bce5e12079c46b076e13ec0f991052b125dba077d0d921d20edc27d907f0aea43fa048c029037a033c18d80ad18e6249404180b108d608f419c80e706a20b0c0d58909057a1d3c07780910066043a077c0cf18e602b418d87a90f6a19ac02480f881cb033c014823d067202b463989250106039c18d80b12b960392073c02708021dfcba740e5835611ac0de835112120b0c15e841f091e1d3a058c02707fe1e6486c87a921c102b635b86b909a2132c3e780d701ca02b40588110815b029406b80830052019405d80cf068632ac056808e8163029401380cf005206f4047805b020a020c0cd90c507fe10043a6846b06a2571405840e587ce00a206dd0c52186143c86640d7819e31ca068d6a30efd033e014801908ce08140ec836b048657643bf8065029a071c241823d2aaa0d7c1f380a50ca202ec77384d11206155c14781af0fb2081c2964089848614d42b0405b8a420a72014c0cf05ca07ac0ec80290032120c06f8111047e016c224848108c60a0c244815b0c85016e00c93511dd6134492d886106e500a60678019090607641258029079a016c13f8449047e597c240846305061e640ad80df01ae1c2c8de87a1237500a60ec802903b60c6c0444029819e00641f2823f03d600a4068945d0f3205dc06bc78701be1f640ad820b2379034606783e503d6076400c8483049605341fe877f08c65f2406880ed06e6061a068c019054d022606780190906037c04483fd08c65f242184089819e07ac00c80df28ba05dc3cc8029047e1e1c0ad8088819f033c06882730fca08440a940d183fe2492067c409019e076406f8111124a31cc19880832386472c82483430a42133408786e5082d033e18f8cab019e1b9463980330ea5033e0889763063e076406f80a501920c6c11f8159234e4d44b818196816b4c248e18513261d02ce1ff83e10f3205dc04182788163438c099903f028a4392056d035218a13a486040ab839607541d597f11ea9029e125877f108a4f5485f8083129d02662008340811b09943d493c513424ee2045c1d52b6e10042a340818c1a05642d0812f0bd61784201802b2f961e9c28d407788d252cca5a8151084617ea039c799094101ae1fd80a680d326e429240678ac60186088806128021264a08406182d212aca03405591ee19141a740498d46188a023cc1d0f0e30aa01dc0472f5e02d2019d741000900b6a368e2c804f0f54019802d02a60864013402d80660f5410c87d9005a009c57340338fee00cc3f080d307ea611a019c40707ea00b401987d9194900ce6cd80d307ea329a016c3f3121d00ae1ba8866804f0fd463940098fee009c0028009063608fc12481d71dce135c20083ff07720ec41db87cd005613f43a897410612397cad280590075002626d96b70011009e46987f7046612cc02c400983b6106412494e713760ada002c1d9000a0124004802709ad00a610381ff1665009e004800503b60c6c01981eb005a006402a8027005208a411e843b0af900a60d58b452e0e0ae41fb85b4804f0c6cc0d803300aa118c016831b03d61294002800900921934125802905fa0bd419d824f049a0bfc5a2821b0f9e138431c8631069a13f41d28099029a009c1ab89cd08f2485c4d78198805300cc18d81eb094a092c0ed823f0eee00a41b580de8053002400283c10106159c41287a30052416a02ac033005a006418d81eb001200143cc805500ce0cec070969900c1019e0198055005a00641a282fd05fe0c6c3cc81eb00120014030c0830032159c412806121224264394820e80c30f0403e847110490156019831b0f3200b400c80050012012432681ab00aa119419d8b451eba0b7c1fe857d00c2102c1c54061887607aa02ac34501c22924357821a805b00cc0048005005a0f9c2f180df092213f4691402d800a002402a831b006607ac25280490c9a092c033806900d600b47a6806100ee08fc379945700e62d140eb815b07de11241fe837108ca2734128815c80ef54b4b70951f043a0954b2682471a450186231945d295e0532016c0050496002418d803300ce0154034806b03d60f3401680610a3a1df403b8f37030e4d4203bc033049600b4030851d000a00241e6831b03d6020c03b872b0b8e117203bc00509fa3b9a030c0050012092c18d803300ce0154034806b03d6020c077402d80660f34002824b00120c6c033805500d201ac0f584a5168a5c1c3bb838f0f320184016836f05021194110946e805b0c6c3cc81eb000a020c016406b82ee01dc1de83b72abe075c5a29707088e3e42034c24b037a) (q (ReplayFast.packedGroup 6 0x3e0058111001e2c940ec84d10036005c3a593508037003c0ec84d10016028c18d80550996092c59286b90d6e1f3c08880072e1a547c427814b10a6088429e956708120c84639805b09e5005e01282ef12a6474a007c00f000e005c3a583110e8e006c0ec84d10996002c003892518e600e4053808503121544049401b8d72001c00b8747001e0c2c188874b047a0ce423681bd0d6e1f3c0058401056626dc44d883706fa01644928c730106076426884cb1132543c08b826b1b19005e11e800b0222001c0ec80a30452134463981db002e020c02d833d0e9a0b5487740178222249463980390106036a008c3d513fa158a007c3df000d002e005801108021134003800f067a006c0f29778801700441ff840106a21134003800f067a002c00d806503ca09fca5994b50bf6013c3044011801601940f2801107ca0056003846904920054427886304b60b5a00ac249000e11a421695610d520902008c00b00360294032811107c20044263831b036205cc11f80b30e22505496785210d81004600594e7002a004403281e5000e04f40379203082a0c741f282e6802b002c208801100de480a008c01b014a019413f8030801f079400783e50021003e00381e50016005400783e5049252d4a7d80c2802b003c005800700f212ec03d84b902920044234812b0859003e005801b03ca001c1ff8469001e01ec25c87930239003e1ff8401089a001c005801b00ca07941f28469003a01da005c01b000e09fc00a800b002e00a40078401089a480c01f844d10be07943028e97001a07044ed80330f9d00fe0078401089a00a4003827f002a005c0f2800b24060194aa3821f10be5acc0e087cf02be00ce35c84d6803b079442786eb02ea557c1db8313003a077414880b8801f001c014885f04fe005c00a800b00ca00fc025805f0ac6003c495884f0dd6021c3fc400f800e005400b80650096017c007823f00360794901805d0ac6006c05280330365017e03281bb089a4d04aaf810d006a582a01fc0070052217c13f80171466188c12087cf007e11341128f58807f001c13f802910be09043ca8a33002e0054005823f003602940dd800f0ac608dc25687530eae00fcab08311061208d402f958103a2169202fc1ed099603a201fc06503ca001c42781752abe0f1c0bd95f0805309fc00b80150016006c0328007067a00a401f84010ac6018417f804b02561bac0ba80872f2e249a025c48d085900fe003833d002e005400d806503ca1134901803f009601760ba804faabe57c2025c351089a006c05281bb0222001c21682fb18e6016c0418e2e807f11340dd8a33007e074c25882eb01724e34025403f801a00740b3402984fe005c00a800b003601940dd80072e1a547c09e82f705fa213caa3842d011628cc014840106e256941bd8e970706013c23984d68053001cab095910482053c12586e6802f08fc00d80a500ca04441ff83e102ee1e6401481250496005c060813d01661c4409b85212829005e09484510a224b2200ac1bb000e104420e842108d2226c1f0801106020c0c030400b801609fc00d8065000e005419e96dd007e005c1258e97005210042b1824d085a59dc095806104821adc13840178036001c00a833d2dba079400b800b11e900fe00d8007002a0cf4b6e800b002e09fc032884f127e00fc00d96dd03ca005c005824b11e900fe00d84db0d7a1d2c74b840100cd00560ec800704fe0044126801b007e217c0f281bb04960054216812b08021e4c226849c802b006c00589db000e09fc008824d002e005403281bb109e24fc4be817b0d7204641924011847e01941ff83e102ee1e6400893d70b764ae201fc00710be002c00d8855007e0ffc1f08f3301221c2414893e8807f079412687930629006e00d80650222017402f81d9013a02ac09e84c718e602b49ae803f02860262056c0dd0ed620ec288939b04ca4f7a055c01b013a01940048c72813b001c2789757089a02aa02fc00709e2016202ec1e5000e13c400d81d90452132c26284d1022201643fe80a302c6036c0418c728037076400384f100be1734031805d2d86019450580a3013a31cc00d805305fe10649ae874f09ae06dcb7a4053822215f426684c70ffa1d24029409d8e9a132c3fe409187fe0f84030408d9cda19040028c7280eb107c639405f83ca08a202ec1e504520174032900d0ffa0bcc0ec405d800e0bf41808065027a5c343a68f6500be0abc03a805d04e2136caf484a3125d01d6032951f2e1a079412588f509fa5b8a02fc3af06360ebc37086db00ca04f40f281bb109e017c26b84f518e600147ae864903c610fa02fc1a100ea12fcaa3850280ab08fc0598202809302ec00382fd1dcd00ce200824b18e6020c22c403182ee00c2014c3ff07c2089a003c1d9019e001c6558343009202b43ab977b098e00a403283730066044409a80d70d8e20ec075851122c1012601980ad019e001c1a1875719560124324863d00be2d144698c72809302b40678007073500ce05680cf000e0d0c3aa86a70735001e056831b005208f419c80cf037a31cc49281050106001c3ab80330162039c864952b08d60d443d482d121a20ee43ac4033815a001c4308757021e1d5401480cf020a31cc18d8027047a0ce403281bd2e06281426681e124b60404405844b07fe11ac1a882d10726) (ReplayFast.packedGroup 6 0x441ea83f70046005c06482af001607ac01481072e7608fa011c3370fcd003e11e800b055e006c00380170e3a17442e7831f00fa008c0148445001e168c26f835107ee28cc37584bd00625b7c7ac8a570496068a00dc527055e002c0f58017019200e4319884b1042045411e800b055e1e0400b801b005e00e401d817703d618cc423882302b2149c012859f257a03ec38c403b855e002c0f5800f0032317201cc2af047d0096012801b002e0abc11f800b088e0324157855900670abc00581eb08c600441ea973a805f002c00b80c90a4e0abc0f5823f0c66212c410811516920e940838c52804b005c0648527055e002c0f58025047e18cc4258821022a31041998f61005b041c5a44025802e1e04157800b03d600941998ceb0a2e00640078cc0804b070c00d80170f02149c157800b03d600b40078025003202bc675402d8a4e0abc005802d03d5006e00b87810a4e0abc00581eb063e01f400d8029001e125c016c517013e3cc40f381591ae900a606482af001607ac014823f16922db42d0808307d200b2014c527004a0abc00581eb003233ac1458c9c804b0abc00581eb1982354404f815903cd008e38e83448037002c03e801701921e0438e82af047a0cec06f80e123a608b437e82e30036003c67b401b855e002c0f5823f003318cc0ac82531091005e38e8015847a02f2008c47d0015003e0058463055e08f42e88523090a0d4422283f70dd64b9c22f847a801700143fb400986660dda003c00703d6056c11f400783d6001c1b0800900fa3d02004c01900fa53c2003c79902ee4b649628109020603dc842912f202e46f2002c0070012593c0048019000a001c2328204800b002400c945d00160f9c1ad80070a0204443bf800f002a00140088539019207ac14f8954802b00241ad80070a02155c0b280d28023002400c945d0022003c1ad800b0efe0f9c0038501000a14e40f58083051a0cbc905813d219d0046004801928ba0d6c005877f07ce001c280811106a6205c4a78023000a14e40f5823f07ea020cb9d400f80120064a2e835b00161dfc0038501029a0f9c088800f06a6205c169894f0046001429c801103d608fc214808119c9004604f832f22360c8c8cf400f8012002c1f3801924d649e407b8109234a04f4837400b8016001c00484650a02006405d80b70522205432880cd027e0874aa383128017001c004850106b6029423280190016003c00883c30ca2120c3fa81d9040a3b9c1db895b1216053407e862509a22642008c007001214040088815019a20441fe4011800e0024280800b1216023a005c00700120d6c00c800b001f1fd43bf400b800e0024280835b014a0064088800b001e043c69180970a425c34a8f87a10f6e1f1c81d814b231a0c6c065911d0f3251742ab400f8016002400c8111027a043c29091632316444c3da87b7009a13448c1400b8012001c280835b014a119400c811107820f0c32884830fea07641028ee701aa25a41db814d09a24df420782230aae14843634009801211bc00b8007001e004420083ff08d2002400a81bd005e002c05d811100b6109489e4017800e003c008840107fe11a40048015037a00bc00580bb014a04442ea82e5077608fc02d84250872463200ac01108020ffc1a8800708d2003c0058111164a0b9411485c903b600bc02c8017003a31cc00a8379136e3f1417c97890e9d00560058b25001e044402d8f2a8013004420083ff06a2001c234800f001604442e685cf0ba208f4157946f164a01640ec801500c6006c639802500520022012c2af0222001c029801d85fe009200dc00b001e001c09e8c7300120bf41194015801608f459280110802001c1ff84690ba20d442e7946f001e044400b8015027a0bdc024801d18e5005e02d9308802b001c007801107fe11a420083510ba2173ca37800b047a2c940c78015017607643a482f905fe26dc00b84cd00a2023a00bc00f00e9005615781110e9e005c256839e802331cc008823d002a0fd42574015802a31cc0418924802b31cc003800f002206f42368015005e002c08880330036435401c874921ba144c82882fd1eba3c04ba2908c8073006c003800f02221d3c18282ff00b6249c0468f5c8037001c007801100360e1c3a7401b8022001c00781bd08da005401781112ef61d2400d87c31002143c11d936b280a09949d4401b800e0044236806d05fa07cc030801b049100ce0088039000e003c0de846d002a00bc00587550eae42fcbbd837301c60c441b4402f867a392442f802f0ed900560198563002208f419c800f00160052019c4d9002100563bf82a9029a101493987b524e900460058b2503b2092c05180110ac6053403492468023002c0ec80a304960b94592800f022200440bb884f0dd602fc00a80310332135c02d8c73094a10d4b7a8e6d26a100c6b81893e8023002c0ec82e5164a0444008813d098e00c41f09317262a14448e240118076002c0ec80a305ca003c00380550b4a11a400a959d197a004426b86ab0c4600ca01dc00b03b2028c125801305ca2c9400780072dc215a402a801509ae3d34a96853d2a3e00ecb7a4033844227041c84031800e11a4ace8cbd2b22606c3af861c80534c248e180b50a220b9c983402585fa092400b401d936e08ca00dc31b02de539c007882b09b5003e00784c503b1))) (q (ReplayFast.packedGroup 6 0x6f423c81b9002657fc01d40058022000c0058009079a003416282c72e0e14140028018801b002c00483c1079a3c0401480050019004600580032d5a0f0c1e081bd001211141fb851d06a200d4a2e834d002e00e43278f90800700444aa800b00120f340008003002a006c0198b21163a1acc3b9808320de008c835401b802200542d380090002081c926906101060c6c5da81b517790056008800b00120f3414f4009801200b41ad814c80130044005801506b6002c22296e10012006caad83992979006eb70800b088a0fdca5e81bd0782119c6118013012a0aca004c01100160f0c02d400186b65c0c00580010012007c00e801b071e001ca93831b0049006e0088009001600044aa85a7003e0f3400d88170056134418d803100421acc06c4021a5ba4cf40bf927e803b004400489550016007c1e68021047e00bc40b80110b4e006c004807f004e1fac00e8b30805f007c01080090002002c1c780068057004400583cd001225542d3800100550086008800b003e0f3400489550b4e000418d80210057205c14f927c80435c0c004800b003e00041c79527088a0c6c010804306aa1e5c25b816080430024b8195270636021c0378160803f5c0c020802d02950006005801f00420c6c0158001005e10dc020935d132e524a017c0210636000400f802b001652ac340851d292500ae010831b00021dfa010c01f0eba002c00f87990ebe0024c0d8031132d007e004801f00620d6c0058009003e001c291877e803f0d6c00f831b0042009634683e480430024a60401f8016118c015877f088a148c1fb816b08f6002c1fb844500fa5ad450292e6800f001c00883dc80370044004807f0066012401f8443005d00260058009003e00a41ad8004801300a400480190016119c02583c30496000421b96b50a3a152a006c00b0efe007c023801a8013002c1e0801f2a9a23a4006804700121dfc00dc04d0c0645040c891968013002c1e0801f2a9a0f0c21b88e908ce012cb5a8045001a01fc28e8d95063604d400480210992006c03540098016007c02b804f006e013c029806300120162010c047004a081c99b932325e245042d3809f0041009600580470782007c0de8475007a169c8c7927b0e264e444899003266e256c0ca8095092a00944bc403d946a2e82006c00d00160f0400c881100e100e6225817d0462014201bc5a70cc100be0138a4c803b1684103812f0276219a008c03703fa0044064801d239600a402e401d8052077c008801d006e07f40e1805f005e14dc050913c803b0074014810e803b00dc0fe801101420074390873b0a8100de01b802d83ca00b201bc03d006e1f6401c403d8022032429387e102a607fc01e884b104204545a4403d8fc2002c0088153007a2e3c3198385047d00f60a981ff0022149c064861108a62d84b2784751a420ccc5cc82b50225006603387eb0079004625480190fb2004200ac01f00b500160028014801f0014007400180020222034c0050325019e00288ee80cb00141554063800a13aa030c00507ad017e002842a80bb001424f405b800a02f202bc00500ad0166002840c80ab00141074053800a23c2028c0010cb9013e002822a809b00144ae404b80025552024c00529e1011e00286ee807f0014614403d800a260201dc005068900e60028baa806f00145d64033800a2cba017c0050ba500b6000822880570c6c0b88138805300042374025888a06fa011c0050541008601e822e803b07f4213401b800a51ca00cc1111ba9005e236887a802b005400b8bab0fc22eba00bc01706ba0054147877f029a1dcc4ec401786ba00541478daf1bce2e7c64982070106130a00ac35d0efe053400a8017025a00643b8810f01421b348908c9124b615ca00cc207087a1dc410a4017802a1fac5ce4015802a1fac3ec8bac802b1dd4098843d06ba1dfc0a68207005608fc18d8036801f0a3419985c680030abc00581eb000207fc002801480070e640054001855e08fc002800f055e002c0f5823d0002056400b80210032000c3f0804680330554005800f055e07ac11e8a1f0036006406f8a0d064e474a00cc00f00160abc50f801b0732118cb27801908260f2400e8482803308f41578a33077253645e089f7046e02a400c857c8043003c11e87e11825006e29386ca802f002c157823d0b76001a000c00f00160abc11e80010f0e001a000c00b055e08f42e885cf08c6005c000884f00364124b7a935100fa03b422385bd2b8a0aec162814700420eb4483401b855e08f40184001802e00048394019847a04f2000d293093e139411e8019098e4a4409e84d1099a469c94b928f0a221cfc0004017802e076200cc2af00160f6c0f54017855e002c0f58083020e092c1cc814d0aae0abc11e924b246e03c4427919a801f0abc00581eb047a003c00881d90b2a00e40028c2b00e6056431983991092260441a83ed003206b40838bac802304446eb400f839a0abc00581eb0bfe1734293801b002e032401c863302b2003c425884903ce2084404809b022a406c1d28c9529fe0b62007c337063e002c0078447002e032400d801100160abc11e8007005a00ca008c2af0016005c00d832d066e0c7c00784470e3a08f4003803b08c6287c008813f18a1003e00b800b001e111422480230051003e007800b047a0abc00d800708c6) (q (ReplayFast.packedGroup 3 0x14233804b078605e411f8009079a0004b9b80f903f60152002c1d90006002c18d800680070d6c005800509060034002800b000600443bf83c300120f3400083b70776003c034818c801f1dfc0058009079a5a34b1b890300ca003c03083650aad0036002800b2e5a000a002c0110016000c231804b2d5a0f0c1e081bd000a0034223833b002a06e40098095085d005600b877f001600241e68001002a279c0c883be802f0f541fa8014801b00140018011001a009c3bf800b00120f3400089e705a6081c92392e506c6006200ac77f001600241e680010aae05b44a7906f033e494a006c00b08c6012cb5683c30782) (ReplayFast.packedGroup 0 0xe4802903b20c6c00187990016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36057 : (runProg 6 (evenMask 217) (s36057,get4 s36057 0) p36057).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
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
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h8 h60 h64 h72 h76 h80 h84 h100 h103 h104 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36057 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3320,Z6632,(R u1 Z3 1)⟩,⟨Z784,Z4528,Z7109,Z784⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5266 u126 126),(R Z7697 u104 104),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2383 45),Z5954,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u8 Z147 8),Z3566,Z6775,(R u8 Z147 8)⟩,⟨Z1007,(R (R Z4935 u76 76) u126 126),Z7281,Z1007⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5389 u84 84) u127 127),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2557 113),Z6102,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z368 8),Z3794,Z6876,(R u8 Z368 8)⟩,⟨Z1182,(R Z5037 u76 76),(R Z7417 u80 80),Z1182⟩,⟨(R Z1971 u104 104),(R Z5531 u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2803,(R Z6302 u80 80),Z2803,Z2803⟩⟩,⟨⟨Z567,(R Z4187 u127 127),Z7003,Z567⟩,⟨Z1348,(R Z5147 u127 127),Z7535,Z1348⟩,⟨Z2223,(R Z5724 u127 127),Z2223,Z2223⟩,⟨Z2999,(R Z6462 u104 104),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3395,Z6690,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4627 u103 103),Z7138,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1492 93),(R Z5302 u127 127),Z7749,(R u93 Z1492 93)⟩,⟨Z2453,Z5986,Z2453,Z2453⟩⟩,⟨⟨(R u8 Z262 8),Z3633,Z6794,(R u8 Z262 8)⟩,⟨Z1099,(R Z4955 u76 76),Z7308,Z1099⟩,⟨Z1737,(R (R Z5410 u84 84) u126 126),Z1737,Z1737⟩,⟨(R u113 Z2605 113),(R Z6140 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3868,Z6914,(R u65 Z434 65)⟩,⟨Z1202,Z5060,(R (R Z7445 u80 80) u104 104),Z1202⟩,⟨(R u8 Z2034 8),(R Z5571 u127 127),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u64 Z2842 64),(R Z6342 u80 80),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z583,(R Z4252 u127 127),(R Z7045 u104 104),Z583⟩,⟨Z1380,(R Z5177 u127 127),Z7573,Z1380⟩,⟨(R u60 Z2252 60),(R Z5790 u103 103),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z6502 u104 104),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3456,Z6728,(R u65 Z63 65)⟩,⟨Z941,(R Z4704 u126 126),Z7186,Z941⟩,⟨(R u29 Z1509 29),(R (R Z5326 u84 84) u127 127),Z7824,(R u29 Z1509 29)⟩,⟨(R u113 Z2508 113),Z6018,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z300,Z3680,Z6819,Z300⟩,⟨Z1128,(R (R Z4977 u76 76) u126 126),Z7337,Z1128⟩,⟨(R u100 Z1847 100),(R Z5442 u127 127),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2714 113),Z6188,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z492,(R Z4062 u76 76),(R Z6941 u80 80),Z492⟩,⟨Z1242,(R Z5081 u84 84),(R Z7481 u80 80),Z1242⟩,⟨Z2144,(R Z5625 u103 103),Z2144,Z2144⟩,⟨(R u64 Z2858 64),Z6382,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4308 u84 84) u126 126),(R Z7069 u80 80),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1402,(R Z5204 u84 84),(R Z7606 u104 104),Z1402⟩,⟨(R u109 Z2313 109),(R Z5817 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z6546,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3506,(R Z6749 u80 80),(R u1 Z101 1)⟩,⟨Z991,(R Z4908 u76 76),Z7223,Z991⟩,⟨(R u29 Z1569 29),(R Z5354 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2524 49),Z6060,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3733,Z6837,(R (R Z351 u72 72) u103 103)⟩,⟨Z1148,(R Z5005 u76 76),(R Z7398 u80 80),Z1148⟩,⟨(R u109 Z1905 109),(R (R Z5487 u103 103) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2772,Z6242,Z2772,Z2772⟩⟩,⟨⟨Z533,Z4124,Z6973,Z533⟩,⟨Z1321,(R Z5114 u127 127),Z7506,Z1321⟩,⟨Z2184,Z5674,Z2184,Z2184⟩,⟨(R u113 Z2927 113),Z6426,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z729,Z4406,Z7086,Z729⟩,⟨(R u60 Z1422 60),(R Z5234 u127 127),Z7658,(R u60 Z1422 60)⟩,⟨(R u45 Z2331 45),(R Z5842 u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 (R u60 Z3269 60) 64),Z6586,(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3333,Z6644,(R u1 Z18 1)⟩,⟨Z789,(R Z4547 u126 126),Z7114,Z789⟩,⟨(R u29 Z1473 29),Z5280,Z7703,(R u29 Z1473 29)⟩,⟨(R u45 Z2393 45),Z5962,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z194,Z3574,(R Z6780 u80 80),Z194⟩,⟨Z1013,(R (R Z4939 u76 76) u84 84),(R Z7294 u80 80),Z1013⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5395 u84 84) u103 103) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2577 49),Z6114,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u8 Z372 8),Z3813,(R Z6886 u80 80),(R u8 Z372 8)⟩,⟨Z1187,(R Z5042 u76 76),(R (R Z7426 u80 80) u104 104),Z1187⟩,⟨Z1975,Z5537,Z1975,Z1975⟩,⟨Z2809,(R Z6308 u80 80),Z2809,Z2809⟩⟩,⟨⟨Z571,Z4198,(R Z7012 u104 104),Z571⟩,⟨Z1353,Z5160,(R Z7542 u104 104),Z1353⟩,⟨Z2236,(R (R Z5730 u103 103) u126 126),Z2236,Z2236⟩,⟨(R u60 Z3006 60),Z6470,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨Z35,Z3412,Z6704,Z35⟩,⟨Z894,(R (R Z4644 u103 103) u126 126),(R Z7148 u104 104),Z894⟩,⟨(R u93 Z1496 93),(R Z5308 u126 126),Z7787,(R u93 Z1496 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z5994,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z282,Z3641,Z6800,Z282⟩,⟨Z1111,(R Z4961 u76 76),Z7316,Z1111⟩,⟨Z1756,(R (R (R Z5417 u84 84) u126 126) u127 127),Z1756,Z1756⟩,⟨(R u113 Z2615 113),Z6150,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z455,Z3878,Z6921,Z455⟩,⟨(R u8 Z1207 8),(R Z5065 u103 103),(R Z7454 u80 80),(R u8 Z1207 8)⟩,⟨(R u8 Z2045 8),(R Z5579 u126 126),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2846,Z6352,Z2846,Z2846⟩⟩,⟨⟨Z587,(R Z4260 u84 84),Z7054,Z587⟩,⟨Z1385,(R Z5186 u127 127),Z7579,Z1385⟩,⟨(R u60 Z2261 60),(R (R Z5795 u103 103) u127 127),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z6510,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3463,(R Z6733 u80 80),(R u65 Z67 65)⟩,⟨Z960,(R Z4708 u127 127),(R Z7193 u80 80),Z960⟩,⟨(R u93 Z1529 93),(R Z5333 u84 84),Z7840,(R u93 Z1529 93)⟩,⟨(R u113 Z2512 113),Z6030,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3689,Z6823,(R u8 Z309 8)⟩,⟨Z1135,(R Z4985 u76 76),(R Z7345 u104 104),Z1135⟩,⟨(R u100 Z1854 100),Z5455,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2734,(R Z6202 u104 104),Z2734,Z2734⟩⟩,⟨⟨(R Z506 u76 76),(R Z4086 u76 76),Z6947,(R Z506 u76 76)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5087 u84 84) u127 127),Z7490,(R (R Z1253 u72 72) u84 84)⟩,⟨Z2152,(R (R Z5631 u103 103) u127 127),Z2152,Z2152⟩,⟨Z2870,Z6402,Z2870,Z2870⟩⟩,⟨⟨Z693,Z4322,(R Z7073 u80 80),Z693⟩,⟨Z1407,Z5213,Z7620,Z1407⟩,⟨(R u109 Z2317 109),(R Z5823 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6556,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3527,Z6757,(R u65 Z115 65)⟩,⟨Z995,(R (R Z4913 u76 76) u103 103),Z7231,Z995⟩,⟨(R u93 Z1590 93),(R (R Z5365 u84 84) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2528 49),(R Z6070 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z356 8),Z3741,Z6850,(R u8 Z356 8)⟩,⟨Z1158,(R (R Z5011 u76 76) u127 127),(R Z7402 u80 80),Z1158⟩,⟨Z1937,(R Z5497 u126 126),Z1937,Z1937⟩,⟨(R Z2781 u126 126),Z6260,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z550,Z4142,Z6979,Z550⟩,⟨Z1330,Z5122,Z7510,Z1330⟩,⟨Z2188,(R Z5683 u103 103),Z2188,Z2188⟩,⟨Z2946,Z6434,Z2946,Z2946⟩⟩,⟨⟨Z747,(R Z4420 u127 127),Z7090,Z747⟩,⟨Z1427,(R Z5245 u126 126),(R Z7663 u104 104),Z1427⟩,⟨(R u45 Z2335 45),(R (R Z5852 u126 126) u127 127),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3274 64),(R Z6602 u104 104),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,Z6660,(R u65 Z22 65)⟩,⟨(R u8 Z794 8),(R Z4552 u127 127),Z7119,(R u8 Z794 8)⟩,⟨(R u93 Z1484 93),(R Z5287 u103 103),(R Z7708 u104 104),(R u93 Z1484 93)⟩,⟨(R u45 Z2397 45),(R Z5970 u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3591,(R (R Z6785 u80 80) u104 104),(R u65 Z226 65)⟩,⟨(R u93 Z1070 93),(R (R Z4946 u76 76) u84 84),(R Z7298 u80 80),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5399 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2587 49),Z6122,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z376 8),Z3821,Z6892,(R u8 Z376 8)⟩,⟨Z1193,(R Z5047 u76 76),(R Z7431 u80 80),Z1193⟩,⟨Z1984,Z5555,Z1984,Z1984⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z6318 u80 80) u104 104),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z575,(R Z4222 u103 103),Z7019,Z575⟩,⟨Z1357,(R Z5167 u103 103),Z7547,Z1357⟩,⟨Z2240,(R Z5741 u126 126),Z2240,Z2240⟩,⟨Z3025,Z6478,Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3427,Z6717,(R u1 Z39 1)⟩,⟨Z926,(R Z4667 u126 126),Z7163,Z926⟩,⟨Z1500,(R Z5315 u84 84),(R Z7804 u104 104),Z1500⟩,⟨(R (R (R Z2487 u80 80) u104 104) u128 128),Z6002,(R (R (R Z2487 u80 80) u104 104) u128 128),(R (R (R Z2487 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z292,Z3647,Z6806,Z292⟩,⟨Z1117,(R Z4966 u76 76),(R Z7324 u104 104),Z1117⟩,⟨(R Z1787 u36 36),Z5426,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2628,Z6158,Z2628,Z2628⟩⟩,⟨⟨Z475,Z3883,(R Z6932 u80 80),Z475⟩,⟨(R u8 Z1215 8),(R Z5071 u126 126),(R (R Z7463 u80 80) u104 104),(R u8 Z1215 8)⟩,⟨(R u45 Z2084 45),Z5593,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2850,Z6362,Z2850,Z2850⟩⟩,⟨⟨Z618,(R Z4277 u84 84),Z7059,Z618⟩,⟨Z1391,(R Z5193 u84 84),Z7584,Z1391⟩,⟨(R u100 Z2273 100),(R Z5801 u127 127),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u60 Z3061 60),Z6520,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3488,Z6737,(R u65 Z71 65)⟩,⟨Z981,(R Z4720 u127 127),(R Z7198 u80 80),Z981⟩,⟨Z1553,(R (R Z5339 u84 84) u127 127),Z1553,Z1553⟩,⟨(R u113 Z2516 113),(R Z6042 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z316,Z3710,Z6827,Z316⟩,⟨Z1139,(R (R Z4990 u76 76) u127 127),(R Z7362 u104 104),Z1139⟩,⟨(R u100 Z1864 100),(R Z5463 u127 127),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2750,Z6212,Z2750,Z2750⟩⟩,⟨⟨Z510,(R Z4100 u76 76),Z6952,Z510⟩,⟨(R u93 Z1281 93),(R Z5100 u126 126),Z7495,(R u93 Z1281 93)⟩,⟨Z2158,(R Z5642 u127 127),Z2158,Z2158⟩,⟨(R Z2889 u104 104),Z6410,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z714,Z4345,(R Z7077 u80 80),Z714⟩,⟨Z1411,(R Z5221 u127 127),Z7637,Z1411⟩,⟨(R u109 Z2321 109),(R (R Z5830 u103 103) u126 126),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3169 64),Z6564,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3533,Z6762,(R u65 Z125 65)⟩,⟨Z999,(R (R Z4920 u76 76) u127 127),Z7241,Z999⟩,⟨Z1623,(R (R Z5371 u84 84) u126 126),Z1623,Z1623⟩,⟨(R u113 Z2549 113),Z6080,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3761,(R Z6859 u104 104),(R u8 Z360 8)⟩,⟨Z1172,(R (R Z5028 u76 76) u127 127),(R Z7406 u80 80),Z1172⟩,⟨Z1946,(R (R Z5508 u126 126) u127 127),Z1946,Z1946⟩,⟨(R Z2785 u126 126),Z6282,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z558,Z4156,(R Z6984 u104 104),Z558⟩,⟨Z1336,Z5132,Z7516,Z1336⟩,⟨Z2199,Z5694,Z2199,Z2199⟩,⟨(R u60 Z2959 60),Z6442,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z768,Z4492,Z7095,Z768⟩,⟨(R u60 Z1431 60),(R Z5250 u103 103),Z7670,(R u60 Z1431 60)⟩,⟨(R u45 Z2339 45),(R Z5859 u127 127),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3278 64),(R Z6610 u104 104),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3361,Z6668,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4608,Z7124,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1488 93),(R Z5296 u126 126),Z7715,(R u93 Z1488 93)⟩,⟨(R u109 Z2421 109),Z5978,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z244,Z3614,(R Z6789 u80 80),Z244⟩,⟨(R u93 Z1083 93),(R (R (R Z4951 u76 76) u84 84) u127 127),(R Z7303 u80 80),(R u93 Z1083 93)⟩,⟨(R Z1733 u36 36),(R Z5404 u84 84),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2591 49),Z6132,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z406,Z3854,(R Z6902 u80 80),Z406⟩,⟨Z1198,(R (R Z5053 u76 76) u127 127),(R Z7437 u80 80),Z1198⟩,⟨Z1996,(R Z5562 u103 103),Z1996,Z1996⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6330 u80 80),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z579,(R Z4246 u126 126),Z7029,Z579⟩,⟨Z1362,Z5172,Z7568,Z1362⟩,⟨(R u60 Z2245 60),(R Z5748 u126 126),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6486,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3451,Z6721,(R u1 Z43 1)⟩,⟨(R Z932 u84 84),(R Z4687 u126 126),Z7176,(R Z932 u84 84)⟩,⟨(R u29 Z1505 29),(R Z5321 u84 84),(R Z7813 u104 104),(R u29 Z1505 29)⟩,⟨(R u49 Z2499 49),Z6010,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3672,Z6812,(R Z296 u72 72)⟩,⟨Z1122,(R (R Z4971 u76 76) u103 103),Z7332,Z1122⟩,⟨(R u100 Z1800 100),Z5436,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2666 100),(R Z6174 u80 80),(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨Z482,(R Z4050 u76 76),(R Z6936 u80 80),Z482⟩,⟨(R u8 Z1221 8),(R Z5075 u84 84),(R Z7471 u80 80),(R u8 Z1221 8)⟩,⟨(R u109 Z2121 109),(R Z5607 u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 Z2854 64),(R Z6372 u104 104),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4294 u84 84),Z7064,(R u45 (R u29 Z638 29) 45)⟩,⟨Z1395,(R Z5199 u84 84),Z7595,Z1395⟩,⟨(R u45 Z2299 45),(R Z5810 u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 (R u60 Z3065 60) 64),Z6536,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3498,Z6744,(R u1 Z91 1)⟩,⟨(R Z985 u84 84),(R Z4904 u76 76),Z7204,(R Z985 u84 84)⟩,⟨(R u29 Z1565 29),(R Z5347 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2520 113),Z6052,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3719,Z6833,(R Z347 u72 72)⟩,⟨Z1144,(R Z4997 u76 76),(R Z7375 u104 104),Z1144⟩,⟨(R u100 Z1868 100),Z5476,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2757,Z6226,Z2757,Z2757⟩⟩,⟨⟨Z519,(R (R Z4118 u76 76) u127 127),Z6961,Z519⟩,⟨(R u93 Z1293 93),(R Z5107 u103 103),Z7502,(R u93 Z1293 93)⟩,⟨Z2177,(R Z5649 u127 127),Z2177,Z2177⟩,⟨Z2893,(R Z6418 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R Z720 u80 80),(R Z4390 u103 103),Z7082,(R Z720 u80 80)⟩,⟨Z1416,Z5229,Z7646,Z1416⟩,⟨(R u109 Z2325 109),(R (R (R Z5837 u103 103) u126 126) u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 (R u60 Z3265 60) 64),Z6578,(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3540,Z6768,(R u65 Z129 65)⟩,⟨Z1003,(R Z4928 u76 76),(R Z7269 u104 104),Z1003⟩,⟨Z1643,(R Z5384 u84 84),Z1643,Z1643⟩,⟨(R u113 Z2553 113),Z6090,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z364 8),Z3765,Z6867,(R u8 Z364 8)⟩,⟨Z1178,(R (R Z5032 u76 76) u103 103),(R Z7411 u80 80),Z1178⟩,⟨Z1960,Z5523,Z1960,Z1960⟩,⟨Z2795,(R Z6296 u80 80),Z2795,Z2795⟩⟩,⟨⟨(R Z562 u76 76),(R Z4182 u126 126),Z6990,(R Z562 u76 76)⟩,⟨Z1344,Z5141,Z7525,Z1344⟩,⟨Z2212,(R Z5701 u127 127),Z2212,Z2212⟩,⟨(R (R Z2994 u124 124) u126 126),Z6454,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z776,Z4519,Z7101,Z776⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5256 u126 126),Z7678,(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2360 109),(R (R Z5868 u126 126) u127 127),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 (R u60 Z3283 60) 64),(R Z6620 u104 104),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3323,Z6636,(R u1 Z5 1)⟩,⟨(R u8 Z785 8),Z4532,(R Z7110 u104 104),(R u8 Z785 8)⟩,⟨(R u29 Z1468 29),(R Z5267 u127 127),Z7698,(R u29 Z1468 29)⟩,⟨(R u45 Z2384 45),Z5956,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u8 Z158 8),Z3568,Z6776,(R u8 Z158 8)⟩,⟨Z1008,(R (R Z4936 u76 76) u127 127),Z7288,Z1008⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5391 u84 84) u103 103),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2558 113),Z6106,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z369 8),Z3799,Z6879,(R u8 Z369 8)⟩,⟨Z1183,(R Z5038 u76 76),(R Z7421 u80 80),Z1183⟩,⟨(R Z1972 u104 104),Z5533,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2805,(R Z6303 u80 80),Z2805,Z2805⟩⟩,⟨⟨Z568,(R Z4188 u127 127),(R Z7009 u104 104),Z568⟩,⟨Z1349,(R Z5157 u103 103),(R Z7539 u104 104),Z1349⟩,⟨Z2224,(R Z5725 u103 103),Z2224,Z2224⟩,⟨(R u60 Z3000 60),(R Z6464 u104 104),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3397,Z6692,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4630 u103 103),Z7143,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1493 93),Z5303,Z7754,(R u93 Z1493 93)⟩,⟨(R u64 Z2454 64),Z5988,(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨(R u8 Z263 8),Z3635,Z6795,(R u8 Z263 8)⟩,⟨Z1102,(R Z4957 u76 76),Z7309,Z1102⟩,⟨(R u100 Z1749 100),(R (R Z5411 u84 84) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2612 113),Z6142,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3875,Z6915,(R u65 Z440 65)⟩,⟨Z1203,Z5061,(R Z7448 u80 80),Z1203⟩,⟨Z2038,Z5573,Z2038,Z2038⟩,⟨Z2843,(R Z6343 u80 80),Z2843,Z2843⟩⟩,⟨⟨Z584,(R Z4254 u84 84),Z7047,Z584⟩,⟨Z1381,(R Z5181 u126 126),Z7574,Z1381⟩,⟨(R u60 Z2254 60),(R Z5791 u103 103),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3054 60),(R Z6504 u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3458,Z6729,(R u65 Z64 65)⟩,⟨Z953,(R Z4705 u127 127),(R Z7188 u80 80),Z953⟩,⟨(R u29 Z1510 29),(R Z5329 u84 84),Z7830,(R u29 Z1510 29)⟩,⟨(R u113 Z2509 113),Z6020,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3682,Z6820,(R u8 Z302 8)⟩,⟨Z1132,(R (R Z4978 u76 76) u127 127),Z7339,Z1132⟩,⟨(R u100 Z1848 100),Z5448,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2719 113),Z6192,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z502,(R Z4066 u76 76),(R Z6942 u80 80),Z502⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z5083 u84 84),(R Z7484 u80 80),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2145,(R Z5626 u103 103),Z2145,Z2145⟩,⟨Z2859,Z6386,Z2859,Z2859⟩⟩,⟨⟨Z671,(R (R Z4310 u84 84) u127 127),(R Z7070 u80 80),Z671⟩,⟨Z1403,(R (R Z5206 u84 84) u126 126),(R Z7608 u104 104),Z1403⟩,⟨(R u109 Z2314 109),(R Z5819 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z6548,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3509,Z6752,(R u1 Z102 1)⟩,⟨Z992,(R Z4909 u76 76),Z7224,Z992⟩,⟨(R u93 Z1580 93),(R Z5357 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2525 49),Z6062,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3735,(R Z6840 u104 104),(R Z352 u103 103)⟩,⟨Z1149,(R Z5007 u76 76),(R Z7399 u80 80),Z1149⟩,⟨(R u109 Z1906 109),Z5490,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2773,Z6246,Z2773,Z2773⟩⟩,⟨⟨Z534,(R Z4126 u84 84),(R Z6974 u104 104),Z534⟩,⟨Z1327,Z5116,Z7507,Z1327⟩,⟨Z2185,(R Z5680 u103 103),Z2185,Z2185⟩,⟨(R u113 Z2933 113),Z6428,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z741,Z4408,(R Z7087 u104 104),Z741⟩,⟨(R u60 Z1423 60),Z5236,(R Z7660 u104 104),(R u60 Z1423 60)⟩,⟨(R u45 Z2332 45),(R Z5845 u126 126),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 (R u60 Z3270 60) 64),Z6588,(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3335,Z6648,(R u65 Z19 65)⟩,⟨Z790,(R Z4548 u126 126),Z7115,Z790⟩,⟨(R u29 Z1474 29),(R Z5283 u126 126),(R Z7705 u104 104),(R u29 Z1474 29)⟩,⟨(R u45 Z2394 45),Z5964,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3575,(R Z6781 u80 80),(R u1 Z195 1)⟩,⟨Z1015,(R (R Z4940 u76 76) u84 84),(R Z7295 u80 80),Z1015⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5396 u84 84) u103 103) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2578 49),Z6116,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z373 8),Z3816,Z6887,(R u8 Z373 8)⟩,⟨Z1190,(R Z5043 u76 76),(R Z7427 u80 80),Z1190⟩,⟨(R Z1976 u104 104),Z5538,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2810,(R Z6312 u80 80),Z2810,Z2810⟩⟩,⟨⟨Z572,Z4200,(R Z7013 u104 104),Z572⟩,⟨Z1354,Z5161,(R Z7543 u104 104),Z1354⟩,⟨Z2237,(R (R Z5731 u103 103) u127 127),Z2237,Z2237⟩,⟨(R u60 Z3009 60),Z6472,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3413,Z6713,(R u1 Z36 1)⟩,⟨Z906,(R (R Z4648 u103 103) u127 127),(R Z7150 u104 104),Z906⟩,⟨(R u93 Z1497 93),(R Z5309 u127 127),(R Z7800 u104 104),(R u93 Z1497 93)⟩,⟨(R (R Z2484 u80 80) u128 128),Z5996,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z283,Z3642,Z6801,Z283⟩,⟨Z1113,(R Z4962 u76 76),Z7318,Z1113⟩,⟨Z1763,Z5420,Z1763,Z1763⟩,⟨(R u113 Z2616 113),Z6152,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z459,Z3879,(R Z6924 u104 104),Z459⟩,⟨(R u8 Z1209 8),Z5067,(R Z7457 u80 80),(R u8 Z1209 8)⟩,⟨(R u8 Z2046 8),(R Z5580 u127 127),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2847,Z6354,Z2847,Z2847⟩⟩,⟨⟨Z588,(R Z4262 u84 84),Z7055,Z588⟩,⟨Z1388,(R Z5188 u126 126),(R Z7580 u104 104),Z1388⟩,⟨(R Z2264 u36 36),Z5797,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z6512,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3464,Z6734,(R u65 Z68 65)⟩,⟨Z962,(R Z4714 u126 126),(R (R Z7194 u80 80) u104 104),Z962⟩,⟨(R u93 Z1531 93),(R Z5335 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2513 113),Z6032,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3690,Z6824,(R u8 Z310 8)⟩,⟨Z1136,(R Z4986 u76 76),Z7346,Z1136⟩,⟨(R u100 Z1858 100),Z5459,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2736,(R Z6204 u104 104),Z2736,Z2736⟩⟩,⟨⟨(R Z507 u76 76),(R Z4088 u76 76),Z6948,(R Z507 u76 76)⟩,⟨(R u29 Z1255 29),Z5088,Z7492,(R u29 Z1255 29)⟩,⟨Z2154,Z5633,Z2154,Z2154⟩,⟨Z2873,Z6404,Z2873,Z2873⟩⟩,⟨⟨Z694,Z4326,(R (R Z7074 u80 80) u104 104),Z694⟩,⟨Z1408,Z5217,Z7633,Z1408⟩,⟨(R u109 Z2318 109),(R Z5824 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6558,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3528,Z6758,(R u65 Z116 65)⟩,⟨Z996,(R Z4916 u76 76),Z7235,Z996⟩,⟨(R u93 Z1591 93),(R Z5366 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2529 49),(R Z6072 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3756,(R Z6856 u104 104),(R u8 Z357 8)⟩,⟨Z1166,(R (R Z5021 u76 76) u103 103),(R (R Z7403 u80 80) u104 104),Z1166⟩,⟨Z1938,(R Z5498 u127 127),Z1938,Z1938⟩,⟨(R Z2782 u126 126),Z6266,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z554,Z4146,Z6980,Z554⟩,⟨Z1331,(R Z5125 u126 126),Z7513,Z1331⟩,⟨Z2189,(R (R Z5685 u103 103) u126 126),Z2189,Z2189⟩,⟨(R u60 Z2947 60),Z6436,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z748,Z4426,Z7091,Z748⟩,⟨(R u60 Z1428 60),(R Z5246 u127 127),(R Z7664 u104 104),(R u60 Z1428 60)⟩,⟨(R u45 Z2336 45),(R Z5855 u126 126),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 (R u60 Z3275 60) 64),(R Z6604 u104 104),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,Z6662,(R u65 Z23 65)⟩,⟨(R u8 Z795 8),(R Z4589 u103 103),(R Z7120 u104 104),(R u8 Z795 8)⟩,⟨(R u93 Z1485 93),(R Z5288 u103 103),(R Z7709 u104 104),(R u93 Z1485 93)⟩,⟨(R u45 Z2398 45),(R Z5972 u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3594,(R Z6786 u80 80),(R u65 Z227 65)⟩,⟨(R u93 Z1076 93),(R (R Z4947 u76 76) u84 84),(R (R Z7299 u80 80) u104 104),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5401 u84 84) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2588 49),Z6124,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z377 8),Z3823,(R Z6893 u104 104),(R u8 Z377 8)⟩,⟨Z1195,(R (R Z5049 u76 76) u126 126),(R Z7432 u80 80),Z1195⟩,⟨Z1987,(R Z5559 u103 103),Z1987,Z1987⟩,⟨(R Z2835 u127 127),(R Z6324 u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z576,(R Z4224 u103 103),Z7022,Z576⟩,⟨Z1358,(R Z5168 u103 103),Z7553,Z1358⟩,⟨Z2241,(R Z5742 u127 127),Z2241,Z2241⟩,⟨Z3041,Z6480,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3433,Z6718,(R u1 Z40 1)⟩,⟨Z927,(R Z4668 u126 126),Z7165,Z927⟩,⟨(R u29 Z1501 29),(R Z5316 u84 84),(R Z7806 u104 104),(R u29 Z1501 29)⟩,⟨(R u49 Z2490 49),Z6004,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z293,Z3649,Z6807,Z293⟩,⟨Z1118,(R Z4967 u76 76),Z7326,Z1118⟩,⟨(R Z1788 u36 36),(R Z5429 u126 126),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u60 Z2646 60),Z6160,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z478,Z3884,(R Z6933 u80 80),Z478⟩,⟨(R u8 Z1217 8),(R Z5072 u127 127),(R (R Z7464 u80 80) u104 104),(R u8 Z1217 8)⟩,⟨(R u45 Z2090 45),Z5601,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u64 Z2851 64),Z6366,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4278 u84 84),(R Z7060 u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1392,(R Z5194 u84 84),(R Z7589 u104 104),Z1392⟩,⟨(R u100 Z2279 100),(R Z5805 u126 126),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u60 Z3062 60),Z6524,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨Z88,Z3489,(R Z6740 u104 104),Z88⟩,⟨Z982,(R (R Z4730 u126 126) u127 127),(R Z7199 u80 80),Z982⟩,⟨(R u29 Z1554 29),(R Z5341 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2517 113),(R Z6044 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z320,Z3715,Z6830,Z320⟩,⟨Z1140,(R Z4991 u76 76),(R Z7370 u104 104),Z1140⟩,⟨(R (R u100 Z1865 100) u104 104),(R Z5473 u103 103),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2752,Z6216,Z2752,Z2752⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4114 u76 76) u126 126),Z6954,(R Z511 u76 76)⟩,⟨(R u93 Z1286 93),(R Z5101 u127 127),Z7498,(R u93 Z1286 93)⟩,⟨Z2159,(R Z5645 u126 126),Z2159,Z2159⟩,⟨(R (R Z2890 u104 104) u128 128),Z6412,(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨Z715,Z4350,(R Z7078 u80 80),Z715⟩,⟨Z1412,Z5224,Z7638,Z1412⟩,⟨(R u109 Z2322 109),(R (R Z5831 u103 103) u127 127),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3183,(R Z6570 u104 104),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3536,(R Z6764 u80 80),(R u65 Z126 65)⟩,⟨Z1000,(R Z4922 u76 76),Z7242,Z1000⟩,⟨(R u64 Z1624 64),(R (R Z5372 u84 84) u127 127),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2550 113),Z6082,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z361 8),Z3762,(R Z6860 u104 104),(R u8 Z361 8)⟩,⟨Z1173,(R (R Z5029 u76 76) u103 103),(R Z7407 u80 80),Z1173⟩,⟨Z1948,Z5510,Z1948,Z1948⟩,⟨(R Z2786 u126 126),Z6284,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z559 u76 76),Z4165,Z6986,(R Z559 u76 76)⟩,⟨Z1337,Z5133,Z7517,Z1337⟩,⟨Z2205,(R Z5696 u126 126),Z2205,Z2205⟩,⟨(R u60 Z2962 60),Z6444,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4506 u126 126),Z7096,(R Z771 u80 80)⟩,⟨(R u60 Z1432 60),Z5252,Z7671,(R u60 Z1432 60)⟩,⟨(R u109 Z2356 109),(R (R Z5862 u126 126) u127 127),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3280 64),(R Z6612 u104 104),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3392,Z6674,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4616 u126 126),Z7125,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1489 93),(R Z5297 u127 127),Z7716,(R u93 Z1489 93)⟩,⟨Z2435,Z5980,Z2435,Z2435⟩⟩,⟨⟨Z247,Z3615,(R Z6790 u80 80),Z247⟩,⟨Z1091,(R Z4952 u76 76),(R Z7304 u80 80),Z1091⟩,⟨(R Z1734 u36 36),(R (R Z5406 u84 84) u126 126),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2602 113),Z6134,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3856,Z6905,(R u1 Z408 1)⟩,⟨Z1199,(R (R (R Z5056 u76 76) u126 126) u127 127),(R Z7438 u80 80),Z1199⟩,⟨Z2001,(R (R Z5564 u103 103) u126 126),Z2001,Z2001⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6336 u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z580,(R Z4247 u126 126),(R Z7038 u80 80),Z580⟩,⟨Z1368,Z5173,Z7569,Z1368⟩,⟨Z2246,(R Z5749 u127 127),Z2246,Z2246⟩,⟨(R Z3049 u124 124),Z6488,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3452,(R Z6723 u104 104),(R u1 Z44 1)⟩,⟨(R Z933 u84 84),(R Z4689 u127 127),Z7177,(R Z933 u84 84)⟩,⟨(R u29 Z1506 29),(R Z5322 u84 84),(R Z7815 u104 104),(R u29 Z1506 29)⟩,⟨(R u49 Z2505 49),Z6012,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3675,Z6815,(R Z297 u72 72)⟩,⟨Z1124,(R Z4972 u76 76),Z7334,Z1124⟩,⟨(R u100 Z1801 100),Z5437,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6178,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z483,(R Z4052 u76 76),(R Z6937 u80 80),Z483⟩,⟨Z1229,(R Z5077 u84 84),(R Z7472 u80 80),Z1229⟩,⟨(R u109 Z2122 109),Z5618,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 Z2855 64),Z6374,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4298 u84 84),Z7065,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1396,(R (R Z5200 u84 84) u103 103),(R Z7597 u104 104),Z1396⟩,⟨(R u45 Z2303 45),(R Z5812 u126 126),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3066 60),(R Z6538 u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3500,Z6745,(R u1 Z92 1)⟩,⟨(R Z986 u84 84),(R (R Z4905 u76 76) u84 84),(R Z7207 u104 104),(R Z986 u84 84)⟩,⟨(R u29 Z1566 29),(R (R Z5350 u84 84) u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2521 113),Z6054,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3722,Z6834,(R (R Z348 u72 72) u103 103)⟩,⟨Z1145,(R Z4998 u76 76),Z7384,Z1145⟩,⟨(R (R u100 Z1869 100) u104 104),(R Z5479 u126 126),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2763,Z6228,Z2763,Z2763⟩⟩,⟨⟨Z522,(R (R Z4119 u76 76) u127 127),(R Z6963 u104 104),Z522⟩,⟨Z1304,Z5110,Z7503,Z1304⟩,⟨Z2178,(R (R Z5652 u126 126) u127 127),Z2178,Z2178⟩,⟨(R u49 Z2895 49),(R Z6420 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4392 u103 103),Z7083,(R Z721 u80 80)⟩,⟨(R u60 Z1417 60),Z5230,(R Z7652 u104 104),(R u60 Z1417 60)⟩,⟨(R u109 Z2326 109),Z5838,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3266 64),Z6580,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3542,(R Z6771 u104 104),(R u65 Z130 65)⟩,⟨Z1004,(R (R Z4929 u76 76) u103 103),Z7273,Z1004⟩,⟨(R Z1653 u80 80),(R Z5385 u84 84),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2554 113),Z6092,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3767,Z6869,(R u8 Z365 8)⟩,⟨Z1179,(R (R (R Z5034 u76 76) u103 103) u126 126),(R Z7412 u80 80),Z1179⟩,⟨Z1968,(R Z5524 u103 103),Z1968,Z1968⟩,⟨Z2796,(R Z6298 u80 80),Z2796,Z2796⟩⟩,⟨⟨(R Z563 u76 76),(R Z4183 u126 126),Z6995,(R Z563 u76 76)⟩,⟨Z1345,Z5143,Z7526,Z1345⟩,⟨Z2214,(R Z5704 u127 127),Z2214,Z2214⟩,⟨(R (R Z2995 u124 124) u126 126),Z6456,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z778,Z4520,Z7103,Z778⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5257 u127 127),Z7683,(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2362 109),(R (R Z5871 u126 126) u127 127),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3317,(R Z6622 u104 104),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3325,Z6638,(R u1 Z6 1)⟩,⟨(R u8 Z786 8),Z4535,Z7111,(R u8 Z786 8)⟩,⟨(R u29 Z1469 29),(R Z5277 u103 103),Z7699,(R u29 Z1469 29)⟩,⟨(R u45 Z2385 45),Z5958,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R Z165 u36 36),Z3570,Z6777,(R Z165 u36 36)⟩,⟨Z1009,(R (R Z4937 u76 76) u84 84),Z7290,Z1009⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5392 u84 84) u103 103),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2575,(R Z6110 u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u8 Z370 8),Z3800,Z6881,(R u8 Z370 8)⟩,⟨Z1184,(R (R Z5040 u76 76) u126 126),(R Z7423 u80 80),Z1184⟩,⟨(R Z1973 u104 104),(R Z5534 u103 103),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2807,(R Z6304 u80 80),Z2807,Z2807⟩⟩,⟨⟨Z569,(R Z4190 u84 84),(R Z7010 u104 104),Z569⟩,⟨Z1350,Z5158,(R Z7540 u104 104),Z1350⟩,⟨Z2225,(R Z5727 u103 103),Z2225,Z2225⟩,⟨(R u60 Z3002 60),Z6466,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3399,Z6694,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4633 u103 103),(R Z7145 u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1494 93),(R Z5305 u126 126),(R Z7769 u104 104),(R u93 Z1494 93)⟩,⟨Z2457,Z5990,Z2457,Z2457⟩⟩,⟨⟨Z267,Z3637,Z6797,Z267⟩,⟨Z1107,(R (R Z4958 u76 76) u103 103),(R Z7312 u104 104),Z1107⟩,⟨(R u100 Z1750 100),(R (R Z5413 u84 84) u126 126),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2613 113),Z6146,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3876,(R Z6917 u80 80),(R u65 Z446 65)⟩,⟨(R u8 Z1204 8),Z5062,(R Z7451 u80 80),(R u8 Z1204 8)⟩,⟨(R u8 Z2039 8),(R Z5575 u126 126),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2844,(R Z6344 u80 80),Z2844,Z2844⟩⟩,⟨⟨Z585,(R Z4256 u84 84),Z7050,Z585⟩,⟨Z1383,(R Z5182 u127 127),Z7575,Z1383⟩,⟨Z2255,(R Z5792 u103 103),Z2255,Z2255⟩,⟨(R u60 Z3055 60),Z6506,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3460,Z6731,(R u65 Z65 65)⟩,⟨Z957,(R Z4706 u127 127),(R Z7190 u80 80),Z957⟩,⟨(R u93 Z1527 93),(R Z5331 u84 84),Z7833,(R u93 Z1527 93)⟩,⟨(R u113 Z2510 113),Z6022,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z303 8),Z3684,(R Z6821 u104 104),(R u8 Z303 8)⟩,⟨Z1133,(R Z4979 u76 76),Z7341,Z1133⟩,⟨(R u100 Z1852 100),Z5449,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2720 113),Z6196,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z503,(R Z4070 u76 76),(R Z6943 u80 80),Z503⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z5084 u84 84),(R Z7486 u80 80),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2150,(R Z5627 u103 103),Z2150,Z2150⟩,⟨(R u64 Z2860 64),Z6390,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z682,(R (R Z4312 u84 84) u127 127),(R Z7071 u80 80),Z682⟩,⟨Z1404,(R (R Z5207 u84 84) u127 127),(R Z7610 u104 104),Z1404⟩,⟨(R u109 Z2315 109),(R (R Z5821 u103 103) u126 126),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z6550,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3510,Z6753,(R u1 Z103 1)⟩,⟨Z993,(R Z4910 u76 76),Z7227,Z993⟩,⟨(R u93 Z1581 93),(R (R Z5362 u84 84) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2526 49),Z6064,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3737,Z6843,(R u8 Z354 8)⟩,⟨Z1154,(R Z5008 u76 76),(R Z7400 u80 80),Z1154⟩,⟨Z1924,(R Z5492 u126 126),Z1924,Z1924⟩,⟨Z2776,Z6254,Z2776,Z2776⟩⟩,⟨⟨Z536,(R Z4128 u84 84),Z6975,Z536⟩,⟨Z1328,Z5118,Z7508,Z1328⟩,⟨Z2186,(R Z5681 u103 103),Z2186,Z2186⟩,⟨(R u113 Z2934 113),Z6430,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z745,(R Z4414 u126 126),Z7088,Z745⟩,⟨Z1425,Z5240,(R Z7661 u104 104),Z1425⟩,⟨(R u45 Z2333 45),(R Z5846 u127 127),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 (R u60 Z3271 60) 64),Z6592,(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3337,Z6654,(R u65 Z20 65)⟩,⟨(R u8 Z791 8),(R Z4550 u127 127),Z7116,(R u8 Z791 8)⟩,⟨(R u29 Z1477 29),(R Z5284 u127 127),(R Z7706 u104 104),(R u29 Z1477 29)⟩,⟨(R u45 Z2395 45),Z5966,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z218,Z3578,(R Z6782 u80 80),Z218⟩,⟨Z1042,(R (R Z4941 u76 76) u84 84),(R Z7296 u80 80),Z1042⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5397 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2579 49),Z6118,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z374 8),Z3817,Z6889,(R u8 Z374 8)⟩,⟨Z1191,(R (R Z5045 u76 76) u126 126),(R Z7428 u80 80),Z1191⟩,⟨Z1980,(R Z5540 u126 126),Z1980,Z1980⟩,⟨Z2817,(R Z6314 u80 80),Z2817,Z2817⟩⟩,⟨⟨Z573,Z4206,(R Z7014 u104 104),Z573⟩,⟨Z1355,(R Z5163 u126 126),(R Z7544 u104 104),Z1355⟩,⟨Z2238,(R Z5736 u126 126),Z2238,Z2238⟩,⟨Z3012,Z6474,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3417,Z6714,(R u1 Z37 1)⟩,⟨Z907,Z4649,Z7152,Z907⟩,⟨(R u93 Z1498 93),(R (R Z5312 u126 126) u127 127),(R Z7801 u104 104),(R u93 Z1498 93)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),(R Z5998 u104 104),(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z290,Z3644,Z6803,Z290⟩,⟨Z1114,(R (R Z4964 u76 76) u126 126),Z7320,Z1114⟩,⟨Z1765,Z5422,Z1765,Z1765⟩,⟨(R u113 Z2617 113),Z6154,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z471,Z3881,Z6926,Z471⟩,⟨(R u8 Z1211 8),Z5068,(R Z7459 u80 80),(R u8 Z1211 8)⟩,⟨(R u8 Z2050 8),(R (R Z5586 u126 126) u127 127),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u64 Z2848 64),Z6356,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z590,(R Z4266 u84 84),Z7056,Z590⟩,⟨Z1389,(R Z5189 u127 127),Z7581,Z1389⟩,⟨Z2269,Z5798,Z2269,Z2269⟩,⟨(R u64 (R u60 Z3059 60) 64),Z6516,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3465,Z6735,(R u65 Z69 65)⟩,⟨Z979,(R Z4716 u126 126),(R Z7195 u80 80),Z979⟩,⟨(R u93 Z1532 93),(R Z5336 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2514 113),Z6034,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z314,Z3691,Z6825,Z314⟩,⟨Z1137,(R Z4987 u76 76),Z7347,Z1137⟩,⟨(R u100 Z1859 100),Z5460,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2748,Z6208,Z2748,Z2748⟩⟩,⟨⟨(R Z508 u76 76),(R Z4095 u76 76),Z6949,(R Z508 u76 76)⟩,⟨(R u29 Z1266 29),Z5093,(R Z7493 u104 104),(R u29 Z1266 29)⟩,⟨Z2156,(R Z5636 u126 126),Z2156,Z2156⟩,⟨Z2879,Z6406,Z2879,Z2879⟩⟩,⟨⟨Z695,Z4336,(R Z7075 u80 80),Z695⟩,⟨Z1409,Z5218,(R Z7635 u104 104),Z1409⟩,⟨(R u109 Z2319 109),(R (R Z5826 u103 103) u126 126),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6560,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3530,Z6760,(R u65 Z117 65)⟩,⟨Z997,(R Z4917 u76 76),Z7236,Z997⟩,⟨(R u93 Z1593 93),(R Z5368 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2530 49),Z6074,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z358 8),Z3758,(R Z6857 u104 104),(R u8 Z358 8)⟩,⟨Z1167,(R Z5025 u76 76),(R Z7404 u80 80),Z1167⟩,⟨Z1940,(R Z5501 u126 126),Z1940,Z1940⟩,⟨Z2783,Z6270,Z2783,Z2783⟩⟩,⟨⟨Z555,Z4147,Z6982,Z555⟩,⟨Z1333,(R Z5126 u127 127),(R Z7514 u104 104),Z1333⟩,⟨Z2197,(R (R Z5686 u103 103) u127 127),Z2197,Z2197⟩,⟨Z2952,Z6438,Z2952,Z2952⟩⟩,⟨⟨Z750,Z4450,Z7092,Z750⟩,⟨(R u60 Z1429 60),Z5247,(R Z7665 u104 104),(R u60 Z1429 60)⟩,⟨(R u45 Z2337 45),(R Z5856 u127 127),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z6606 u104 104),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3357,Z6664,(R u65 Z24 65)⟩,⟨(R u8 Z797 8),(R Z4592 u103 103),Z7121,(R u8 Z797 8)⟩,⟨(R u93 Z1486 93),(R (R Z5290 u103 103) u126 126),(R Z7710 u104 104),(R u93 Z1486 93)⟩,⟨(R u109 Z2409 109),Z5974,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3595,(R Z6787 u80 80),(R u65 Z232 65)⟩,⟨(R u93 Z1077 93),(R (R Z4948 u76 76) u84 84),(R Z7300 u80 80),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5402 u84 84) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2589 49),Z6128,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z378 8),Z3824,Z6894,(R u8 Z378 8)⟩,⟨Z1196,(R (R Z5050 u76 76) u127 127),(R Z7435 u80 80),Z1196⟩,⟨Z1989,(R Z5560 u103 103),Z1989,Z1989⟩,⟨(R Z2836 u103 103),(R Z6326 u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z577,Z4229,Z7025,Z577⟩,⟨Z1359,(R (R Z5170 u103 103) u126 126),Z7554,Z1359⟩,⟨Z2242,(R Z5745 u126 126),Z2242,Z2242⟩,⟨(R (R Z3046 u124 124) u127 127),Z6482,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3434,Z6719,(R u1 Z41 1)⟩,⟨(R Z930 u84 84),(R Z4671 u127 127),Z7168,(R Z930 u84 84)⟩,⟨(R u29 Z1502 29),(R Z5318 u84 84),(R Z7808 u104 104),(R u29 Z1502 29)⟩,⟨(R u49 Z2494 49),Z6006,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3651,Z6809,(R Z294 u72 72)⟩,⟨Z1119,(R Z4968 u76 76),Z7328,Z1119⟩,⟨(R Z1789 u36 36),(R Z5430 u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2651 u36 36),Z6164,(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨Z480,Z3885,(R Z6934 u80 80),Z480⟩,⟨(R u8 Z1218 8),(R Z5073 u84 84),(R (R Z7466 u80 80) u104 104),(R u8 Z1218 8)⟩,⟨(R u109 Z2110 109),Z5603,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2852,Z6368,Z2852,Z2852⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4280 u84 84),Z7061,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1393,(R Z5195 u84 84),Z7591,Z1393⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5806 u127 127),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3063 60) 64),Z6528,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3495,Z6741,(R u1 Z89 1)⟩,⟨(R Z983 u84 84),(R (R Z4731 u126 126) u127 127),(R Z7200 u80 80),(R Z983 u84 84)⟩,⟨(R u29 Z1555 29),(R Z5343 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2518 113),Z6046,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z340,Z3716,(R Z6831 u104 104),Z340⟩,⟨Z1142,(R (R Z4994 u76 76) u103 103),(R Z7371 u104 104),Z1142⟩,⟨(R (R u100 Z1866 100) u104 104),Z5474,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2754,Z6220,Z2754,Z2754⟩⟩,⟨⟨Z512,(R (R Z4115 u76 76) u126 126),Z6955,Z512⟩,⟨(R u93 Z1287 93),Z5104,Z7499,(R u93 Z1287 93)⟩,⟨Z2174,(R Z5646 u127 127),Z2174,Z2174⟩,⟨(R (R Z2891 u104 104) u128 128),Z6414,(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4362 u126 126),(R Z7079 u80 80),(R Z718 u80 80)⟩,⟨Z1413,Z5226,Z7640,Z1413⟩,⟨(R u109 Z2323 109),(R (R Z5833 u103 103) u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3216 64),(R Z6572 u104 104),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3538,Z6766,(R u65 Z127 65)⟩,⟨Z1001,(R Z4923 u76 76),Z7245,Z1001⟩,⟨Z1627,(R (R Z5382 u84 84) u103 103),Z1627,Z1627⟩,⟨(R u113 Z2551 113),Z6084,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z362 8),Z3763,(R Z6861 u104 104),(R u8 Z362 8)⟩,⟨Z1175,(R (R Z5030 u76 76) u103 103),(R Z7408 u80 80),Z1175⟩,⟨Z1956,Z5515,Z1956,Z1956⟩,⟨Z2787,Z6286,Z2787,Z2787⟩⟩,⟨⟨(R Z560 u76 76),Z4168,Z6987,(R Z560 u76 76)⟩,⟨Z1341,(R Z5137 u127 127),Z7518,Z1341⟩,⟨Z2209,(R Z5697 u127 127),Z2209,Z2209⟩,⟨Z2965,Z6450,Z2965,Z2965⟩⟩,⟨⟨(R Z773 u80 80),(R Z4510 u127 127),Z7098,(R Z773 u80 80)⟩,⟨(R u60 Z1433 60),Z5253,Z7673,(R u60 Z1433 60)⟩,⟨(R u109 Z2357 109),(R Z5864 u126 126),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 (R u60 Z3281 60) 64),(R Z6614 u104 104),(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3393,Z6676,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4620 u127 127),Z7126,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1490 93),Z5299,Z7719,(R u93 Z1490 93)⟩,⟨(R u64 Z2449 64),Z5982,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z256,Z3620,(R Z6791 u80 80),Z256⟩,⟨Z1095,(R Z4953 u76 76),(R Z7305 u80 80),Z1095⟩,⟨(R Z1735 u36 36),(R (R Z5407 u84 84) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2603 113),Z6136,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3861,(R Z6909 u104 104),(R u1 Z420 1)⟩,⟨Z1200,(R Z5057 u84 84),(R Z7441 u80 80),Z1200⟩,⟨Z2032,(R (R Z5565 u103 103) u127 127),Z2032,Z2032⟩,⟨Z2840,(R Z6340 u80 80),Z2840,Z2840⟩⟩,⟨⟨Z581,(R Z4250 u127 127),Z7039,Z581⟩,⟨Z1369,Z5174,(R Z7570 u104 104),Z1369⟩,⟨(R u60 Z2248 60),(R (R Z5752 u126 126) u127 127),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6496,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3454,Z6725,(R u1 Z45 1)⟩,⟨Z934,(R Z4692 u127 127),Z7181,Z934⟩,⟨(R u29 Z1507 29),(R Z5323 u84 84),Z7820,(R u29 Z1507 29)⟩,⟨(R u113 Z2506 113),Z6014,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z298,Z3677,Z6816,Z298⟩,⟨Z1125,(R Z4974 u76 76),(R Z7335 u104 104),Z1125⟩,⟨(R Z1817 u103 103),Z5439,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2682 49),Z6182,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z485,(R Z4056 u76 76),(R (R Z6938 u80 80) u104 104),Z485⟩,⟨Z1231,(R Z5079 u84 84),(R Z7476 u80 80),Z1231⟩,⟨Z2133,Z5621,Z2133,Z2133⟩,⟨Z2856,Z6378,Z2856,Z2856⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4300 u84 84),Z7066,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1400,(R Z5202 u84 84),Z7599,Z1400⟩,⟨(R u45 Z2304 45),(R Z5813 u127 127),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u60 Z3067 60),(R Z6540 u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3503,Z6746,(R u1 Z99 1)⟩,⟨Z988,(R Z4906 u76 76),Z7211,Z988⟩,⟨(R u29 Z1567 29),(R (R Z5351 u84 84) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2522,Z6056,Z2522,Z2522⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3724,Z6835,(R (R Z349 u72 72) u103 103)⟩,⟨Z1146,(R (R Z5000 u76 76) u126 126),Z7385,Z1146⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z5480 u127 127),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2764,(R Z6234 u80 80),Z2764,Z2764⟩⟩,⟨⟨Z528,(R (R Z4120 u76 76) u127 127),Z6966,Z528⟩,⟨Z1307,Z5111,(R Z7504 u104 104),Z1307⟩,⟨Z2182,Z5657,Z2182,Z2182⟩,⟨(R u49 Z2902 49),Z6422,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z722,Z4396,Z7084,Z722⟩,⟨(R u60 Z1420 60),Z5231,Z7653,(R u60 Z1420 60)⟩,⟨(R u109 Z2328 109),Z5839,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3267 64),Z6582,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨Z139,Z3543,Z6772,Z139⟩,⟨Z1005,(R Z4932 u76 76),Z7275,Z1005⟩,⟨(R Z1654 u128 128),(R Z5386 u84 84),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2555 113),Z6094,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3773,Z6871,(R u8 Z366 8)⟩,⟨Z1180,(R (R (R Z5035 u76 76) u103 103) u127 127),(R (R Z7415 u80 80) u104 104),Z1180⟩,⟨Z1969,Z5526,Z1969,Z1969⟩,⟨Z2797,(R Z6300 u80 80),Z2797,Z2797⟩⟩,⟨⟨Z564,(R Z4184 u126 126),Z6999,Z564⟩,⟨Z1346,Z5144,(R Z7531 u104 104),Z1346⟩,⟨Z2219,(R (R Z5707 u126 126) u127 127),Z2219,Z2219⟩,⟨(R Z2996 u124 124),Z6458,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u8 Z779 8),(R Z4523 u103 103),Z7105,(R u8 Z779 8)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5260 u103 103),(R Z7689 u104 104),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2364 109),Z5883,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3318,(R Z6624 u104 104),Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3328,Z6640,(R u1 Z15 1)⟩,⟨(R u8 Z788 8),(R Z4546 u126 126),Z7112,(R u8 Z788 8)⟩,⟨(R u29 Z1470 29),Z5279,Z7701,(R u29 Z1470 29)⟩,⟨(R u45 Z2386 45),Z5960,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3572,(R Z6779 u80 80),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1010,(R (R Z4938 u76 76) u84 84),(R Z7293 u80 80),Z1010⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5393 u84 84) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2576 49),(R Z6112 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z371 8),Z3811,Z6885,(R u8 Z371 8)⟩,⟨Z1186,(R (R Z5041 u76 76) u127 127),(R Z7425 u80 80),Z1186⟩,⟨(R Z1974 u104 104),Z5535,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2808,(R Z6306 u80 80),Z2808,Z2808⟩⟩,⟨⟨Z570,Z4194,(R Z7011 u104 104),Z570⟩,⟨Z1351,Z5159,(R Z7541 u104 104),Z1351⟩,⟨Z2235,(R Z5728 u103 103),Z2235,Z2235⟩,⟨(R u60 Z3005 60),Z6468,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3410,Z6696,(R u65 Z34 65)⟩,⟨Z883,(R Z4636 u103 103),(R Z7146 u104 104),Z883⟩,⟨(R u93 Z1495 93),(R Z5306 u127 127),(R Z7774 u104 104),(R u93 Z1495 93)⟩,⟨(R (R Z2482 u104 104) u128 128),Z5992,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨Z281,Z3639,(R Z6798 u104 104),Z281⟩,⟨Z1108,(R Z4959 u76 76),Z7314,Z1108⟩,⟨(R u100 Z1751 100),(R (R Z5414 u84 84) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2614 113),Z6148,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3877,Z6920,(R u65 Z447 65)⟩,⟨Z1206,Z5064,(R (R Z7453 u80 80) u104 104),Z1206⟩,⟨(R u8 Z2040 8),(R Z5576 u127 127),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u64 Z2845 64),Z6350,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z586,(R Z4258 u84 84),(R Z7053 u80 80),Z586⟩,⟨Z1384,(R Z5185 u126 126),Z7576,Z1384⟩,⟨(R u60 Z2258 60),(R (R Z5794 u103 103) u126 126),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3056 60),Z6508,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3462,Z6732,(R u65 Z66 65)⟩,⟨Z959,(R Z4707 u127 127),(R Z7191 u80 80),Z959⟩,⟨(R u93 Z1528 93),(R (R Z5332 u84 84) u103 103),Z7838,(R u93 Z1528 93)⟩,⟨(R u113 Z2511 113),Z6024,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3688,Z6822,(R u8 Z308 8)⟩,⟨Z1134,(R Z4980 u76 76),Z7344,Z1134⟩,⟨(R u100 Z1853 100),(R Z5453 u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2731,Z6200,Z2731,Z2731⟩⟩,⟨⟨Z504,(R Z4080 u76 76),(R Z6944 u80 80),Z504⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z5086 u84 84) u126 126),Z7489,(R (R Z1252 u72 72) u84 84)⟩,⟨Z2151,(R (R Z5630 u103 103) u126 126),Z2151,Z2151⟩,⟨Z2867,Z6394,Z2867,Z2867⟩⟩,⟨⟨Z692,Z4314,(R Z7072 u80 80),Z692⟩,⟨Z1406,Z5208,Z7612,Z1406⟩,⟨(R u109 Z2316 109),(R (R Z5822 u103 103) u127 127),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u60 Z3072 60),Z6552,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3512,(R Z6756 u104 104),(R u1 Z104 1)⟩,⟨Z994,(R Z4912 u76 76),(R Z7230 u104 104),Z994⟩,⟨(R u93 Z1582 93),(R Z5364 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2527 49),Z6068,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u8 Z355 8),Z3738,Z6849,(R u8 Z355 8)⟩,⟨Z1155,(R (R Z5010 u76 76) u126 126),(R Z7401 u80 80),Z1155⟩,⟨Z1936,Z5495,Z1936,Z1936⟩,⟨Z2779,Z6258,Z2779,Z2779⟩⟩,⟨⟨Z537,Z4134,Z6976,Z537⟩,⟨Z1329,Z5120,Z7509,Z1329⟩,⟨Z2187,(R Z5682 u103 103),Z2187,Z2187⟩,⟨Z2942,Z6432,Z2942,Z2942⟩⟩,⟨⟨Z746,(R Z4418 u127 127),Z7089,Z746⟩,⟨(R u60 Z1426 60),Z5242,(R Z7662 u104 104),(R u60 Z1426 60)⟩,⟨(R u45 Z2334 45),(R Z5848 u126 126),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3272 64),Z6596,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,Z6656,(R u65 Z21 65)⟩,⟨(R u8 Z792 8),(R Z4551 u127 127),Z7118,(R u8 Z792 8)⟩,⟨(R u29 Z1483 29),(R Z5286 u103 103),(R Z7707 u104 104),(R u29 Z1483 29)⟩,⟨(R u45 Z2396 45),Z5968,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3589,(R Z6784 u80 80),(R u65 Z221 65)⟩,⟨(R u29 Z1044 29),(R (R Z4945 u76 76) u84 84),(R Z7297 u80 80),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5398 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2586 49),Z6120,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u8 Z375 8),Z3818,Z6890,(R u8 Z375 8)⟩,⟨Z1192,(R (R Z5046 u76 76) u127 127),(R Z7430 u80 80),Z1192⟩,⟨Z1983,(R Z5551 u103 103),Z1983,Z1983⟩,⟨Z2820,(R Z6316 u80 80),Z2820,Z2820⟩⟩,⟨⟨Z574,Z4211,Z7017,Z574⟩,⟨Z1356,(R Z5164 u127 127),Z7546,Z1356⟩,⟨Z2239,(R Z5737 u127 127),Z2239,Z2239⟩,⟨Z3018,Z6476,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3422,(R Z6716 u80 80),(R u1 Z38 1)⟩,⟨Z908,Z4651,Z7156,Z908⟩,⟨(R u93 Z1499 93),(R Z5313 u84 84),(R Z7803 u104 104),(R u93 Z1499 93)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u128 128),(R Z6000 u104 104),(R (R (R Z2486 u80 80) u104 104) u128 128),(R (R (R Z2486 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z291,Z3645,Z6804,Z291⟩,⟨Z1116,(R (R Z4965 u76 76) u127 127),Z7321,Z1116⟩,⟨(R Z1786 u36 36),(R Z5423 u103 103),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2626,Z6156,Z2626,Z2626⟩⟩,⟨⟨Z472,Z3882,Z6930,Z472⟩,⟨(R u8 Z1213 8),Z5069,(R (R Z7462 u80 80) u104 104),(R u8 Z1213 8)⟩,⟨(R Z2051 u36 36),Z5587,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u64 Z2849 64),Z6358,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z591,(R Z4270 u84 84),Z7057,Z591⟩,⟨Z1390,(R (R Z5192 u126 126) u127 127),Z7582,Z1390⟩,⟨(R u100 Z2270 100),(R Z5800 u126 126),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u60 Z3060 60),Z6518,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3467,Z6736,(R u65 Z70 65)⟩,⟨Z980,(R Z4718 u127 127),(R Z7196 u80 80),Z980⟩,⟨(R u93 Z1534 93),(R (R Z5338 u84 84) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2515 113),Z6036,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z315,Z3708,Z6826,Z315⟩,⟨Z1138,(R (R Z4989 u76 76) u126 126),Z7351,Z1138⟩,⟨(R u100 Z1860 100),(R Z5462 u126 126),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2749,Z6210,Z2749,Z2749⟩⟩,⟨⟨(R Z509 u76 76),(R Z4099 u76 76),(R Z6951 u104 104),(R Z509 u76 76)⟩,⟨(R u29 Z1267 29),Z5098,Z7494,(R u29 Z1267 29)⟩,⟨Z2157,(R Z5641 u126 126),Z2157,Z2157⟩,⟨(R (R Z2887 u104 104) u128 128),Z6408,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨Z696,(R Z4338 u103 103),(R Z7076 u80 80),Z696⟩,⟨Z1410,(R Z5220 u126 126),Z7636,Z1410⟩,⟨(R u109 Z2320 109),(R (R Z5827 u103 103) u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6562,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3531,Z6761,(R u65 Z118 65)⟩,⟨Z998,(R (R Z4919 u76 76) u126 126),(R Z7240 u104 104),Z998⟩,⟨Z1606,(R Z5369 u84 84),Z1606,Z1606⟩,⟨(R u49 Z2532 49),Z6078,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3759,(R Z6858 u104 104),(R u8 Z359 8)⟩,⟨Z1169,(R (R Z5027 u76 76) u126 126),(R Z7405 u80 80),Z1169⟩,⟨Z1943,(R Z5502 u127 127),Z1943,Z1943⟩,⟨(R Z2784 u126 126),Z6278,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z557,Z4148,Z6983,Z557⟩,⟨Z1335,(R Z5130 u103 103),Z7515,Z1335⟩,⟨Z2198,Z5693,Z2198,Z2198⟩,⟨(R u60 Z2958 60),Z6440,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z767,(R Z4462 u126 126),Z7093,Z767⟩,⟨Z1430,Z5249,Z7668,Z1430⟩,⟨(R u45 Z2338 45),(R Z5858 u126 126),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 (R u60 Z3277 60) 64),(R Z6608 u104 104),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,Z6666,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4596,Z7122,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1487 93),(R (R Z5291 u103 103) u127 127),Z7712,(R u93 Z1487 93)⟩,⟨(R u109 Z2412 109),Z5976,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3613,(R Z6788 u80 80),(R u65 Z233 65)⟩,⟨(R u93 Z1082 93),(R (R (R Z4950 u76 76) u84 84) u126 126),(R Z7301 u80 80),(R u93 Z1082 93)⟩,⟨Z1729,(R Z5403 u84 84),Z1729,Z1729⟩,⟨(R u49 Z2590 49),Z6130,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z379 8),Z3830,Z6896,(R u8 Z379 8)⟩,⟨Z1197,(R (R Z5052 u76 76) u126 126),(R (R Z7436 u80 80) u104 104),Z1197⟩,⟨Z1994,(R Z5561 u103 103),Z1994,Z1994⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z6328 u80 80),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z578,Z4240,Z7028,Z578⟩,⟨Z1360,(R (R Z5171 u103 103) u127 127),Z7567,Z1360⟩,⟨Z2243,(R Z5746 u127 127),Z2243,Z2243⟩,⟨(R (R Z3047 u124 124) u127 127),Z6484,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3436,Z6720,(R u1 Z42 1)⟩,⟨(R Z931 u84 84),(R Z4672 u127 127),(R Z7173 u80 80),(R Z931 u84 84)⟩,⟨(R u29 Z1503 29),(R (R Z5319 u84 84) u103 103),(R Z7810 u104 104),(R u29 Z1503 29)⟩,⟨(R u49 Z2497 49),Z6008,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3671,(R Z6810 u104 104),(R Z295 u72 72)⟩,⟨Z1121,(R Z4970 u76 76),Z7330,Z1121⟩,⟨(R u100 Z1799 100),Z5434,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2660 100),Z6170,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z481,Z3946,(R Z6935 u80 80),Z481⟩,⟨(R u8 Z1220 8),(R Z5074 u84 84),(R Z7469 u80 80),(R u8 Z1220 8)⟩,⟨(R u109 Z2115 109),(R Z5606 u126 126),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2853,(R Z6370 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4288 u84 84),Z7062,(R u45 (R u29 Z637 29) 45)⟩,⟨Z1394,(R Z5197 u84 84),Z7592,Z1394⟩,⟨(R u45 Z2297 45),(R Z5809 u126 126),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 (R u60 Z3064 60) 64),Z6534,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3496,Z6742,(R u1 Z90 1)⟩,⟨(R Z984 u84 84),(R (R Z4732 u126 126) u127 127),Z7203,(R Z984 u84 84)⟩,⟨(R u29 Z1564 29),(R Z5345 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),Z6050,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z343,Z3718,Z6832,Z343⟩,⟨Z1143,(R Z4996 u76 76),(R Z7373 u104 104),Z1143⟩,⟨(R (R u100 Z1867 100) u104 104),Z5475,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2755,Z6224,Z2755,Z2755⟩⟩,⟨⟨Z518,(R (R Z4116 u76 76) u126 126),Z6956,Z518⟩,⟨(R u93 Z1292 93),Z5106,Z7501,(R u93 Z1292 93)⟩,⟨Z2176,(R Z5648 u126 126),Z2176,Z2176⟩,⟨(R (R Z2892 u104 104) u128 128),Z6416,(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4366 u127 127),(R Z7080 u80 80),(R Z719 u80 80)⟩,⟨Z1415,(R Z5227 u103 103),Z7641,Z1415⟩,⟨(R u109 Z2324 109),(R (R Z5834 u103 103) u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3237,Z6576,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3539,Z6767,(R u65 Z128 65)⟩,⟨Z1002,(R Z4926 u76 76),(R Z7266 u104 104),Z1002⟩,⟨Z1637,(R Z5383 u84 84),Z1637,Z1637⟩,⟨(R u113 Z2552 113),Z6088,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3764,Z6866,(R u8 Z363 8)⟩,⟨Z1177,(R (R Z5031 u76 76) u103 103),(R Z7409 u80 80),Z1177⟩,⟨Z1957,(R Z5520 u127 127),Z1957,Z1957⟩,⟨Z2791,(R Z6294 u80 80),Z2791,Z2791⟩⟩,⟨⟨(R Z561 u76 76),Z4170,Z6989,(R Z561 u76 76)⟩,⟨Z1342,Z5139,(R Z7523 u104 104),Z1342⟩,⟨Z2211,(R Z5700 u126 126),Z2211,Z2211⟩,⟨(R (R Z2993 u124 124) u126 126),Z6452,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4512 u127 127),(R Z7099 u104 104),(R Z774 u80 80)⟩,⟨Z1440,Z5254,Z7674,Z1440⟩,⟨(R u109 Z2359 109),(R Z5865 u127 127),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 (R u60 Z3282 60) 64),(R Z6616 u104 104),(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3394,Z6680,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4625 u103 103),(R Z7137 u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1491 93),(R Z5301 u126 126),(R Z7742 u104 104),(R u93 Z1491 93)⟩,⟨(R u64 Z2452 64),Z5984,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R u8 Z261 8),Z3632,Z6793,(R u8 Z261 8)⟩,⟨Z1096,(R Z4954 u76 76),Z7307,Z1096⟩,⟨(R Z1736 u36 36),(R Z5408 u84 84),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2604 113),(R Z6138 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z429,Z3866,Z6911,Z429⟩,⟨Z1201,Z5058,(R Z7442 u80 80),Z1201⟩,⟨Z2033,Z5568,Z2033,Z2033⟩,⟨Z2841,(R Z6341 u80 80),Z2841,Z2841⟩⟩,⟨⟨Z582,(R Z4251 u127 127),Z7041,Z582⟩,⟨Z1374,(R Z5176 u126 126),Z7572,Z1374⟩,⟨Z2249,(R Z5789 u103 103),Z2249,Z2249⟩,⟨(R Z3051 u127 127),Z6500,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3455,Z6726,(R u65 Z62 65)⟩,⟨Z936,(R Z4703 u126 126),Z7185,Z936⟩,⟨(R u29 Z1508 29),(R (R Z5325 u84 84) u126 126),Z7821,(R u29 Z1508 29)⟩,⟨(R u113 Z2507 113),Z6016,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3679,Z6818,(R Z299 u72 72)⟩,⟨Z1127,(R Z4975 u76 76),Z7336,Z1127⟩,⟨(R u100 Z1846 100),(R Z5441 u126 126),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2708 113),Z6184,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z491,(R (R Z4058 u76 76) u84 84),(R Z6940 u80 80),Z491⟩,⟨Z1236,(R (R Z5080 u84 84) u103 103),(R Z7477 u80 80),Z1236⟩,⟨Z2136,(R Z5623 u126 126),Z2136,Z2136⟩,⟨(R u64 Z2857 64),Z6380,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4306 u84 84) u126 126),(R Z7068 u80 80),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1401,(R Z5203 u84 84),Z7601,Z1401⟩,⟨(R u45 Z2312 45),(R (R Z5816 u126 126) u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u60 Z3068 60),Z6544,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3505,Z6748,(R u1 Z100 1)⟩,⟨Z990,(R Z4907 u76 76),Z7216,Z990⟩,⟨(R u29 Z1568 29),(R Z5352 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2523 49),Z6058,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3725,Z6836,(R (R Z350 u72 72) u103 103)⟩,⟨Z1147,(R (R Z5001 u76 76) u127 127),Z7393,Z1147⟩,⟨(R u45 Z1873 45),(R (R Z5486 u103 103) u126 126),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2770,Z6238,Z2770,Z2770⟩⟩,⟨⟨Z531,Z4122,Z6971,Z531⟩,⟨Z1315,(R Z5113 u126 126),Z7505,Z1315⟩,⟨Z2183,(R Z5662 u127 127),Z2183,Z2183⟩,⟨(R u113 Z2921 113),Z6424,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z724,Z4402,Z7085,Z724⟩,⟨Z1421,(R Z5233 u126 126),Z7654,Z1421⟩,⟨(R u45 Z2330 45),(R Z5841 u126 126),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3268 64),Z6584,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨Z141,Z3564,Z6773,Z141⟩,⟨Z1006,(R Z4933 u76 76),Z7280,Z1006⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5388 u84 84) u126 126),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2556 113),Z6096,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z367 8),Z3793,Z6872,(R u8 Z367 8)⟩,⟨Z1181,(R Z5036 u76 76),(R Z7416 u80 80),Z1181⟩,⟨Z1970,Z5527,Z1970,Z1970⟩,⟨Z2802,(R Z6301 u80 80),Z2802,Z2802⟩⟩,⟨⟨Z566,(R Z4186 u127 127),(R Z7001 u104 104),Z566⟩,⟨Z1347,(R Z5146 u126 126),Z7533,Z1347⟩,⟨Z2221,(R Z5723 u126 126),Z2221,Z2221⟩,⟨(R (R Z2998 u124 124) u126 126),Z6460,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u8 Z782 8),Z4527,Z7107,(R u8 Z782 8)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5263,Z7692,(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨Z2382,Z5907,Z2382,Z2382⟩,⟨Z3319,Z6630,Z3319,Z3319⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36057 ok36057)
