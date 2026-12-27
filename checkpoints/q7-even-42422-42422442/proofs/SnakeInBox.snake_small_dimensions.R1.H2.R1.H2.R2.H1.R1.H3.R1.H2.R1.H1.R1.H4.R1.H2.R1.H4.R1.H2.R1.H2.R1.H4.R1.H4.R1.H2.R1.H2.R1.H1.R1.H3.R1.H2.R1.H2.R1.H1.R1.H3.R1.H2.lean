import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s30610 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 8560081958509419560968) (lf 57349)) (node (lf 88255274414894044026257412) (lf 1144037461594194016) (lf 1071947979370119206) (lf 88255274414894044026257412)) (node (lf 17114325167) (lf 8265006130714777223212) (lf 17114325167) (lf 17114325167)) (node (lf 15906709733) (lf 1044920334828765192) (lf 15906709733) (lf 15906709733))) (node (node (lf 10201669764) (lf 3252619) (lf 9076536751577721241612) (lf 10201669764)) (node (lf 97318390292621) (lf 8265060162915189489688) (lf 1062957272789778500) (lf 97318390292621)) (node (lf 7047028745) (lf 8855446057362144362542) (lf 7047028745) (lf 7047028745)) (node (lf 9298240007368016167116) (lf 891797948303196180) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14161207443) (lf 864780749256523806) (lf 8781695092272004923406) (lf 14161207443)) (node (lf 131954281685166) (lf 864776895194464284) (lf 131954281685166) (lf 131954281685166)) (node (lf 990909030104334484) (lf 138550679928886) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9224480056519836713138) (lf 1107982275759226928) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1677893641) (lf 918839882200670272) (lf 792723702961012772) (lf 1677893641)) (node (lf 516157) (lf 8855247890182446678046) (lf 516157) (lf 516157)) (node (lf 8389369885) (lf 1144046255204073544) (lf 8389369885) (lf 8389369885)) (node (lf 1148555359906676926) (lf 5239505895649074839560) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1335443) (lf 3195205) (lf 8707745983091911983112) (lf 1335443)) (node (lf 819750800901554310) (lf 6346391613663047041048) (lf 8560181059691454447664) (lf 819750800901554310)) (node (lf 614467) (lf 8855355984270085161004) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 738675560435449868) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552835723) (lf 3473791) (lf 1062926485121597452) (lf 112711552835723)) (node (lf 61026184060967) (lf 9298239960631389061144) (lf 1071965571556163654) (lf 61026184060967)) (node (lf 100344827939109294114897932) (lf 918833285130944564) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773485231) (lf 1130537656955863062) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 99516339658901) (lf 1144001175226966046) (lf 936830091722686484) (lf 99516339658901)) (node (lf 64324987412501) (lf 7896125283639350624284) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108007568553951382) (lf 1080969471201968192) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443416757) (lf 16845373496) (lf 16443416757) (lf 16443416757))) (node (node (lf 1269907) (lf 1144019869408149568) (lf 891802894763343908) (lf 1269907)) (node (lf 1564827) (lf 918821190503039006) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 123159530176596) (lf 6376054815) (lf 6376054815)) (node (lf 3318163) (lf 7305550239107557474312) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 3211609) (lf 8707908112678497615880) (lf 11074117765)) (node (lf 3288637449) (lf 7822194189957278826520) (lf 1098986069003108408) (lf 3288637449)) (node (lf 1026937276964839618) (lf 98967723868206) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13282160193960349040712) (lf 1130531059214909452) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 783713206178758790) (lf 954852741401444376) (lf 9076861010750892507148) (lf 783713206178758790)) (node (lf 8781505959783715651750) (lf 7084324429206577840156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510223437) (lf 131953475846196) (lf 6510223437) (lf 6510223437)) (node (lf 62129856716849) (lf 91269867438118) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 47832447000599) (lf 864786796906020910) (lf 747680010105831446) (lf 47832447000599)) (node (lf 1499191) (lf 8855446047466539712540) (lf 1499191) (lf 1499191)) (node (lf 1549291054145536024) (lf 8855392024062220468288) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 16510779624) (lf 1044943975603830854) (lf 16510779624) (lf 16510779624))) (node (node (lf 999886538786652302) (lf 954875276826345539) (lf 7231916401692590342182) (lf 999886538786652302)) (node (lf 8389107757) (lf 131951999451166) (lf 8389107757) (lf 8389107757)) (node (lf 123709958095056) (lf 9298239993616737894484) (lf 123709958095056) (lf 123709958095056)) (node (lf 3473693) (lf 666607520231620616) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355786375) (lf 3228009) (lf 639588116658765836) (lf 13355786375)) (node (lf 11745452171) (lf 7896026202248525037592) (lf 1108015258624950328) (lf 11745452171)) (node (lf 4899528773) (lf 1008901980485648430) (lf 4899528773) (lf 4899528773)) (node (lf 68726792233005) (lf 137998239203342) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 106505) (lf 878307490923020316) (lf 8781442890692871716878) (lf 106505)) (node (lf 401453) (lf 8855220867485170778140) (lf 401453) (lf 401453)) (node (lf 14295916691) (lf 105565330604086) (lf 14295916691) (lf 14295916691)) (node (lf 132507191877809) (lf 137999850405926) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 100615985488019) (lf 1135006073083625524) (lf 9076861016248450646038) (lf 100615985488019)) (node (lf 135801968320663) (lf 6715398556030482104350) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826971) (lf 15033172040) (lf 1826971) (lf 1826971)) (node (lf 114852675792889672658288700) (lf 138002668978256) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 794653) (lf 963886874261880899) (lf 9002893904764476096550) (lf 794653)) (node (lf 4362592287) (lf 9372080983420424912926) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 1130485978969063432) (lf 1990887) (lf 1990887)) (node (lf 3424553) (lf 9002749773083725561864) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 882780298319167496) (lf 1106053)) (node (lf 810742502000967812) (lf 1144052856904466556) (lf 891809487940681776) (lf 810742502000967812)) (node (lf 70922862534705) (lf 918828887084433452) (lf 70922862534705) (lf 70922862534705)) (node (lf 16443613413) (lf 1071941932593037320) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476770955) (lf 3219847) (lf 8560036924712169029644) (lf 11476770955)) (node (lf 130304007577765) (lf 123155503644696) (lf 1098986069808808004) (lf 130304007577765)) (node (lf 15772246155) (lf 819754093060210740) (lf 15772246155) (lf 15772246155)) (node (lf 9298226494919463764140) (lf 1130533258775068692) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 29139004497941) (lf 918821190502998046) (lf 7674521155976508391444) (lf 29139004497941)) (node (lf 3557187603) (lf 8855301932278463594524) (lf 3557187603) (lf 3557187603)) (node (lf 1098999269653250196) (lf 9298113876334496874550) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13724936101522781798484) (lf 138001863180344) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3825410057) (lf 954868685058244672) (lf 1062939679261130788) (lf 3825410057)) (node (lf 1007677) (lf 7896026205547059920926) (lf 1007677) (lf 1007677)) (node (lf 15101304989) (lf 123158993305676) (lf 15101304989) (lf 15101304989)) (node (lf 70927023841345) (lf 630578718380752904) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 882780302345797640) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 7084261376612771282968) (lf 8707800048277673082928) (lf 8486322024707295297670)) (node (lf 1663171) (lf 131952938975276) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 1130494775330652172) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552966797) (lf 734173610880778264) (lf 7305793435686459179020) (lf 112711552966797)) (node (lf 91276186993368266130636814) (lf 7084261378811794538524) (lf 1062963869859545168) (lf 91276186993368266130636814)) (node (lf 130306155323533) (lf 1008905279020531764) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080995317913796782) (lf 792723704772952100) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117110136316053) (lf 864785697394393132) (lf 7305793440084505690132) (lf 117110136316053)) (node (lf 64324987297813) (lf 116558702215196) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510272597) (lf 8265060184905422045248) (lf 6510272597) (lf 6510272597)) (node (lf 13798700558169410289718) (lf 1130517868833275972) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 85837127663780156267462668) (lf 1597512) (lf 9076734923155465437220) (lf 85837127663780156267462668)) (node (lf 2056371) (lf 1134993975838048286) (lf 2056371) (lf 2056371)) (node (lf 15101321375) (lf 123159664394326) (lf 15101321375) (lf 15101321375)) (node (lf 3547567) (lf 639585922467348488) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3359067) (lf 9003074032256896827400) (lf 13221798021)) (node (lf 7046733833) (lf 8264925054926368129048) (lf 1098987168514752568) (lf 7046733833)) (node (lf 8412670172895966150788) (lf 100067235512366) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449976939) (lf 1130534357749841932) (lf 7449976939) (lf 7449976939))) (node (node (lf 95668115988614) (lf 1080953530968047640) (lf 7305586271203111387150) (lf 95668115988614)) (node (lf 8781505959233624260750) (lf 7822194192156302082076) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965257) (lf 8265096207105371308084) (lf 7583965257) (lf 7583965257)) (node (lf 70926084186193) (lf 891803996086911014) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 84023517546408279848181778) (lf 1080959579020197934) (lf 891795194289520662) (lf 84023517546408279848181778)) (node (lf 65424767508503) (lf 9372080982320913285148) (lf 65424767508503) (lf 65424767508503)) (node (lf 778315) (lf 8855446067257749012544) (lf 778315) (lf 778315)) (node (lf 2015464) (lf 1130534361642156102) (lf 2015464) (lf 2015464))) (node (node (lf 2080612377) (lf 14227767363) (lf 9002803832771928522790) (lf 2080612377)) (node (lf 12953559197) (lf 8265096195010743402526) (lf 12953559197) (lf 12953559197)) (node (lf 15101296848) (lf 9298167937122211463254) (lf 15101296848) (lf 15101296848)) (node (lf 3408159) (lf 8707538817509052563464) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208417415) (lf 3260781) (lf 8559928838321111941132) (lf 11208417415)) (node (lf 24741897609229) (lf 864774696171208728) (lf 7674737355146901635140) (lf 24741897609229)) (node (lf 44535120453641) (lf 112161863598126) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507057873069) (lf 1130517865209397262) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 663565) (lf 13087506460) (lf 1044913185855307790) (lf 663565)) (node (lf 7583703085) (lf 98966515908636) (lf 7583703085) (lf 7583703085)) (node (lf 1744981) (lf 954863182198407222) (lf 1744981) (lf 1744981)) (node (lf 132506789224625) (lf 1130511270421233712) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7895918115861830975622) (lf 864791194952532022) (lf 7674593222366639472676) (lf 7895918115861830975622)) (node (lf 1107986125593821334) (lf 95668115193886) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056395) (lf 963886874261880904) (lf 2056395) (lf 2056395)) (node (lf 1139548161054703804) (lf 1130537662458789992) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 6510092313) (lf 1135023665269669972) (lf 9076689888258703278118) (lf 6510092313)) (node (lf 8523341879) (lf 8264925065921484406828) (lf 8523341879) (lf 8523341879)) (node (lf 1925283) (lf 747682759421771784) (lf 1925283) (lf 1925283)) (node (lf 3440941) (lf 7231871349203642138632) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 1062924286098341896) (lf 1597573)) (node (lf 8412526040113556504708) (lf 6641530511643681980440) (lf 1098975073886732336) (lf 8412526040113556504708)) (node (lf 106115624304816) (lf 1008900880974020652) (lf 106115624304816) (lf 106115624304816)) (node (lf 16443547813) (lf 1107970729612066824) (lf 16443547813) (lf 16443547813))) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 7305703363693911605260) (lf 7453250302387237781643)) (node (lf 6936768500368374268044) (lf 8855392002071987912728) (lf 936857582734803014) (lf 6936768500368374268044)) (node (lf 59928820162629) (lf 864790089333997620) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826572574767) (lf 1130500273559961622) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 83418980840616371656237074) (lf 954849988058832926) (lf 8707601874500905631764) (lf 83418980840616371656237074)) (node (lf 16308936883) (lf 954848888547246108) (lf 16308936883) (lf 16308936883)) (node (lf 5839052823) (lf 9298167919530025418806) (lf 5839052823) (lf 5839052823)) (node (lf 16980549875) (lf 127553751547960) (lf 16980549875) (lf 16980549875))) (node (node (lf 10268885140) (lf 963875879145463872) (lf 7674728330355460833316) (lf 10268885140)) (node (lf 94905178124558540946620442) (lf 9371765731446508404766) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353229) (lf 8265096220299510841420) (lf 16980353229) (lf 16980353229)) (node (lf 70926889525345) (lf 8559919828922833928200) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 4630618117) (lf 3342663) (lf 8781541966586139164680) (lf 4630618117)) (node (lf 7046750245) (lf 7895918115857467949080) (lf 1062946277673500720) (lf 7046750245)) (node (lf 55531042086981) (lf 8265096202707324796972) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577847527) (lf 137998104985612) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828892453707914) (lf 819744752580083736) (lf 9076680866765797359628) (lf 918828892453707914)) (node (lf 91277957943850287122137102) (lf 7895918118056491204636) (lf 9076870070726705397868) (lf 91277957943850287122137102)) (node (lf 8707800064226900869260) (lf 112162266251316) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1974385) (lf 882795697320525860) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283269) (lf 11544059948) (lf 9003074038853966594068) (lf 117110136283269)) (node (lf 93091568025196665124454420) (lf 138548935098396) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510272537) (lf 116561118134336) (lf 6510272537) (lf 6510272537)) (node (lf 17114783975) (lf 1130533261996294212) (lf 17114783975) (lf 17114783975))) (node (node (lf 990878240020267148) (lf 117653516124227) (lf 1044925282094219300) (lf 990878240020267148)) (node (lf 1548349) (lf 7896125284738862252062) (lf 1548349) (lf 1548349)) (node (lf 1144037465621446814) (lf 131956428636256) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3490065) (lf 6493920521460625080328) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 9076870015751124008968) (lf 2617368583)) (node (lf 7046897673) (lf 810731500642664472) (lf 1062963868517138488) (lf 7046897673)) (node (lf 98531217821732469624815622) (lf 9371765740242601426990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224444023324234301610) (lf 85221547442188) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3288457229) (lf 1143997876692082712) (lf 7305649321597894688782) (lf 3288457229)) (node (lf 3288719405) (lf 9371720694350722990108) (lf 3288719405) (lf 3288719405)) (node (lf 15034097868) (lf 8855401024664405458996) (lf 15034097868) (lf 15034097868)) (node (lf 111225898279995991998988336) (lf 1044926383417786406) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 100615582834835) (lf 819754099167117364) (lf 1098960780235571222) (lf 100615582834835)) (node (lf 93694038668630720082395158) (lf 7527046288075924013086) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827037) (lf 9372081002112122585152) (lf 1827037) (lf 1827037)) (node (lf 2072827) (lf 1044949473161969744) (lf 2072827) (lf 2072827))) (node (node (lf 253977) (lf 15033983072) (lf 891803990382542886) (lf 253977)) (node (lf 16980091061) (lf 8855401012569777553438) (lf 16980091061) (lf 16980091061)) (node (lf 942187) (lf 9372026976508780085344) (lf 942187) (lf 942187)) (node (lf 3178789) (lf 6493992579054663139336) (lf 3178789) (lf 3178789)))) (node (node (node (lf 204809) (lf 3309935) (lf 6125057699778824273932) (lf 204809)) (node (lf 59926672416781) (lf 10201137176) (lf 891820486949388356) (lf 59926672416781)) (node (lf 5436416069) (lf 116559910174766) (lf 5436416069) (lf 5436416069)) (node (lf 132507057823949) (lf 1130533258372415502) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5436219401) (lf 1080953531236483100) (lf 8560172033800502018062) (lf 5436219401)) (node (lf 7583834161) (lf 8855247889082935050268) (lf 7583834161) (lf 7583834161)) (node (lf 64327135043605) (lf 1135007169977581622) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919390896) (lf 1130517867491098672) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7896026205551422750854) (lf 1080963977066709046) (lf 747687706687225892) (lf 7896026205551422750854)) (node (lf 3825655861) (lf 8855220868584682405918) (lf 3825655861) (lf 3825655861)) (node (lf 6510321741) (lf 1144030862041055304) (lf 6510321741) (lf 6510321741)) (node (lf 70927023792239) (lf 1130537662727225452) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 1351843) (lf 1080981565829988419) (lf 936839990548758566) (lf 1351843)) (node (lf 12953575607) (lf 8264952087519248678956) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 85221278416904) (lf 1876069) (lf 1876069)) (node (lf 3408175) (lf 8707610875103090622472) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597575) (lf 3473729) (lf 74775381082120) (lf 1597575)) (node (lf 6912663591) (lf 85772107743256) (lf 8560172052492199690288) (lf 6912663591)) (node (lf 12953567408) (lf 112161729380396) (lf 12953567408) (lf 12953567408)) (node (lf 7449944167) (lf 698136016963354636) (lf 7449944167) (lf 7449944167))) (node (node (lf 5167751181) (lf 3359103) (lf 9002803818478277361676) (lf 5167751181)) (node (lf 8707709974640019669132) (lf 9298122867041077215256) (lf 9076861042636729712710) (lf 8707709974640019669132)) (node (lf 100344827939109294114947140) (lf 8265006135112823734324) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507192090799) (lf 1130517865746268182) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516071190675) (lf 1080953531370700830) (lf 792714902036152340) (lf 99516071190675)) (node (lf 1482805) (lf 1134992876326420508) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 918839882200711232) (lf 135804653068487) (lf 135804653068487)) (node (lf 16980549845) (lf 130852286480440) (lf 16980549845) (lf 16980549845))) (node (node (lf 237595) (lf 1080969474624847936) (lf 7674737337554715590692) (lf 237595)) (node (lf 1548443) (lf 8265006123018195828766) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 9371909871923351961676) (lf 6510338135) (lf 6510338135)) (node (lf 3187075) (lf 6051171642093026263048) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3490125) (lf 8560226073697495678984) (lf 10000343173)) (node (lf 3825524745) (lf 9371657641756916432920) (lf 891820483057057848) (lf 3825524745)) (node (lf 97926681115941660810297348) (lf 9298167914032467279916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 1130512367516958732) (lf 16577781927) (lf 16577781927))) (node (node (lf 3154239499) (lf 918823944382414872) (lf 891789700623810572) (lf 3154239499)) (node (lf 96218744414351) (lf 9371657643955939688476) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712209) (lf 8855355988668131672116) (lf 1712209) (lf 1712209)) (node (lf 62129856946225) (lf 1062939682415673380) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7822230220957683957892) (lf 1080971124496269356) (lf 7674584207470803320854) (lf 7822230220957683957892)) (node (lf 1098981675319574692) (lf 8855392004271011168284) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5704851481) (lf 138551351017536) (lf 5704851481) (lf 5704851481)) (node (lf 16577781943) (lf 107760730013723) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302559) (lf 139651063988296) (lf 1062939680603734052) (lf 1302559)) (node (lf 4094074925) (lf 9371864810638310735902) (lf 4094074925) (lf 4094074925)) (node (lf 794705) (lf 139654889193596) (lf 794705) (lf 794705)) (node (lf 3326231) (lf 7674512142180183867400) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4765048839) (lf 3309923) (lf 5534662810227242549260) (lf 4765048839)) (node (lf 3154485291) (lf 9371756720948718764056) (lf 1062977062656868408) (lf 3154485291)) (node (lf 117661100425350) (lf 8855301942174068244526) (lf 117661100425350) (lf 117661100425350)) (node (lf 68727060930637) (lf 1130494775464869902) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5435940873) (lf 783715955829489692) (lf 747675607227482126) (lf 5435940873)) (node (lf 4362477615) (lf 95667980976156) (lf 4362477615) (lf 4362477615)) (node (lf 131956429430988) (lf 9371954894725486215220) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192107217) (lf 1071947981182058534) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 118208171548823) (lf 12080144436) (lf 882787998927192086) (lf 118208171548823)) (node (lf 93696104730989123407757334) (lf 8264916051025648255006) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810587) (lf 1080976068271767624) (lf 1810587) (lf 1810587)) (node (lf 2072701) (lf 1130534362313244752) (lf 2072701) (lf 2072701))) (node (node (lf 6510092319) (lf 16912449603) (lf 1098969576328593446) (lf 6510092319)) (node (lf 9298023808193998979228) (lf 9298167906335885885470) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1990885) (lf 698136016694919176) (lf 1990885) (lf 1990885)) (node (lf 3260711) (lf 7674584199774221926408) (lf 3260711) (lf 3260711)))) (node (node (node (lf 83572078723204) (lf 3482023) (lf 8560027917512914272268) (lf 83572078723204)) (node (lf 90673421184014633310388236) (lf 1134990677303164952) (lf 8707908145663846449220) (lf 90673421184014633310388236)) (node (lf 4899512329) (lf 138550143057966) (lf 4899512329) (lf 4899512329)) (node (lf 132507057627309) (lf 792714901499109396) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10134659219) (lf 774706001822973982) (lf 8781541969884674048014) (lf 10134659219)) (node (lf 132504104607917) (lf 100066027552796) (lf 132504104607917) (lf 132504104607917)) (node (lf 134705007206597) (lf 8855355989767643299894) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577896691) (lf 1130533260654116912) (lf 16577896691) (lf 16577896691))) (node (node (lf 1677910025) (lf 105564055601216) (lf 7674638258362913259556) (lf 1677910025)) (node (lf 4362543157) (lf 7527082316872943042590) (lf 4362543157) (lf 4362543157)) (node (lf 8389369941) (lf 1080987063388209224) (lf 8389369941) (lf 8389369941)) (node (lf 115457101795695841518534718) (lf 1130537662861443182) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1351717) (lf 1080987066810892384) (lf 8781713119864653971494) (lf 1351717)) (node (lf 12819292335) (lf 864785691287486508) (lf 12819292335) (lf 12819292335)) (node (lf 7852630117) (lf 891797947497889800) (lf 7852630117) (lf 7852630117)) (node (lf 3375413) (lf 792708304966385672) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 8707655911099364409352) (lf 155653)) (node (lf 99517413499013) (lf 1135039058432458864) (lf 1098969577134391334) (lf 99517413499013)) (node (lf 17114325151) (lf 8855301941074556616748) (lf 17114325151) (lf 17114325151)) (node (lf 16443580645) (lf 1130531058946473992) (lf 16443580645) (lf 16443580645))) (node (node (lf 1138699) (lf 3309943) (lf 738667313292935180) (lf 1138699)) (node (lf 130303739125901) (lf 8855355973274968883224) (lf 9003083072441500418116) (lf 130303739125901)) (node (lf 7181279307) (lf 9298167915131978907694) (lf 7181279307) (lf 7181279307)) (node (lf 9298240007368016167084) (lf 1130512368053829652) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7748434236364146507923) (lf 864777994370547742) (lf 1044913187466313742) (lf 7748434236364146507923)) (node (lf 131954281685164) (lf 7527136358968959959068) (lf 131954281685164) (lf 131954281685164)) (node (lf 1098999269653364884) (lf 139650191573046) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007157) (lf 1130538758212337712) (lf 2007157) (lf 2007157))) (node (node (lf 3825410069) (lf 12886237248) (lf 882795691481956388) (lf 3825410069)) (node (lf 499763) (lf 9297969747952281223198) (lf 499763) (lf 499763)) (node (lf 15101305045) (lf 1144052852273938504) (lf 15101305045) (lf 15101305045)) (node (lf 9408965512754617893054) (lf 6051162634893771505672) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597587) (lf 3227973) (lf 8781532959386884407304) (lf 1597587)) (node (lf 1035927981531652258) (lf 6420178589958019465240) (lf 8707755012281399296048) (lf 1035927981531652258)) (node (lf 680003) (lf 9371864818334892130348) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 738667312957390860) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293049477) (lf 3506559) (lf 1071933684510556172) (lf 95118293049477)) (node (lf 61026184060943) (lf 9372026936926361485336) (lf 1098987169320435782) (lf 61026184060943)) (node (lf 114912724082885) (lf 12080185396) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773452463) (lf 747687700647411739) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108525703317) (lf 783720904101576748) (lf 1062930883168108564) (lf 117108525703317)) (node (lf 31339638464533) (lf 8265060165114212745244) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108003719927611542) (lf 1135012667535720512) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9298262528114529304756) (lf 891820488761327684) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1269899) (lf 1144019866924638272) (lf 8560226089090658467876) (lf 1269899)) (node (lf 2056383) (lf 10603790366) (lf 2056383) (lf 2056383)) (node (lf 8523603999) (lf 131955623329876) (lf 8523603999) (lf 8523603999)) (node (lf 3326211) (lf 7674485120582419595272) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221601413) (lf 3277145) (lf 8781695088973470040072) (lf 13221601413)) (node (lf 7046832165) (lf 8264916047727113371672) (lf 107760730013752) (lf 7046832165)) (node (lf 954875284410613892) (lf 8264952088618760306734) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16175145191) (lf 1062934733606715404) (lf 16175145191) (lf 16175145191))) (node (node (lf 86871016292486) (lf 954846689523949592) (lf 1062926486464200716) (lf 86871016292486)) (node (lf 8781442908838841073806) (lf 774704902646890524) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7583965261) (lf 138550545711156) (lf 7583965261) (lf 7583965261)) (node (lf 70926084186217) (lf 137999849816102) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 47830836371463) (lf 11678277678) (lf 792716001547780118) (lf 47830836371463)) (node (lf 31339772796951) (lf 9298167905236374257692) (lf 31339772796951) (lf 31339772796951)) (node (lf 1549291054011318296) (lf 9371900858127027437632) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 16510779624) (lf 1130531063107223622) (lf 16510779624) (lf 16510779624))) (node (node (lf 999903581552459926) (lf 1008918479804039244) (lf 7305703377987562766374) (lf 999903581552459926)) (node (lf 8389107741) (lf 138549069316126) (lf 8389107741) (lf 8389107741)) (node (lf 15101313244) (lf 9372026969911710318676) (lf 15101313244) (lf 15101313244)) (node (lf 3490077) (lf 6124994647185017716744) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134610055) (lf 3309929) (lf 7231763265011608305676) (lf 10134610055)) (node (lf 15772016811) (lf 8264961083723387158552) (lf 129750962896952) (lf 15772016811)) (node (lf 57729259987013) (lf 1080959575597318190) (lf 57729259987013) (lf 57729259987013)) (node (lf 110016382146554406048989228) (lf 1130511268139532302) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3288440841) (lf 89620667236380) (lf 792711608333107214) (lf 3288440841)) (node (lf 7583703085) (lf 6715425576528734748700) (lf 7583703085) (lf 7583703085)) (node (lf 16309215443) (lf 8265006136212335362102) (lf 16309215443) (lf 16309215443)) (node (lf 132507057856721) (lf 96767425577008) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 118208171532435) (lf 1135014320561684532) (lf 1062931984022339606) (lf 118208171532435)) (node (lf 855784546461073558) (lf 7084333437505344225310) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728715) (lf 16107044936) (lf 1728715) (lf 1728715)) (node (lf 114852675792889672121417788) (lf 1062977065811017832) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6510092317) (lf 963886881576763476) (lf 882796795020214310) (lf 6510092317)) (node (lf 8523358271) (lf 7084333445201925619756) (lf 8523358271) (lf 8523358271)) (node (lf 1892547) (lf 738675560167014408) (lf 1892547) (lf 1892547)) (node (lf 3457321) (lf 738665114269679624) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 891787497708126216) (lf 1138821)) (node (lf 1026919682631049378) (lf 5829873772398985314328) (lf 936845484885475376) (lf 1026919682631049378)) (node (lf 8657575993) (lf 11543314476) (lf 8657575993) (lf 8657575993)) (node (lf 15906676933) (lf 1130534357481406472) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624254603) (lf 3375485) (lf 8707610877302113878028) (lf 13624254603)) (node (lf 103915728511117) (lf 131951596797976) (lf 1107993269063565380) (lf 103915728511117)) (node (lf 1053954476615417994) (lf 8264961099116549947444) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9298240007367613317292) (lf 1130534358286712852) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 46732801155093) (lf 10940039198) (lf 6493992585651732906004) (lf 46732801155093)) (node (lf 7717953587) (lf 9371810766343270563868) (lf 7717953587) (lf 7717953587)) (node (lf 1761367) (lf 8855401025763917086774) (lf 1761367) (lf 1761367)) (node (lf 13724936101522781667380) (lf 138001997414456) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 84122774184073) (lf 954868679756505152) (lf 1098968476816965668) (lf 84122774184073)) (node (lf 516147) (lf 8264961087021922041886) (lf 516147) (lf 516147)) (node (lf 14832804045) (lf 131955086458956) (lf 14832804045) (lf 14832804045)) (node (lf 70927023743073) (lf 7231754255613330292744) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 7674737322161552801800) (lf 4630585349)) (node (lf 3288653861) (lf 7526983234382605828120) (lf 936845488106897456) (lf 3288653861)) (node (lf 1728707) (lf 138550008840236) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 792718755963994124) (lf 16577798375) (lf 16577798375))) (node (node (lf 774704907278172292) (lf 711652308504789016) (lf 7674728317161321299980) (lf 774704907278172292)) (node (lf 91277957943850287122169894) (lf 7526983236581629083676) (lf 1071971069114302544) (lf 91277957943850287122169894)) (node (lf 130305886822541) (lf 1080962874132201524) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144046262788374702) (lf 90163711868955) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 99516339626117) (lf 864785690951942188) (lf 7674728321559367811092) (lf 99516339626117)) (node (lf 93089501971846011145191444) (lf 117658213859356) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839167561) (lf 8855355995265201438784) (lf 5839167561) (lf 5839167561)) (node (lf 17114783987) (lf 1044942876092203076) (lf 17114783987) (lf 17114783987))) (node (node (lf 103914386137229) (lf 116559171977288) (lf 936838891037130788) (lf 103914386137229)) (node (lf 1400987) (lf 1144001175227007006) (lf 1400987) (lf 1400987)) (node (lf 17114587351) (lf 131955757547606) (lf 17114587351) (lf 17114587351)) (node (lf 3375377) (lf 5534689829625983565832) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1105927) (lf 3391835) (lf 9076861008551869251592) (lf 1105927)) (node (lf 3825606665) (lf 9371729699350954491928) (lf 1107994367903711288) (lf 3825606665)) (node (lf 1630279) (lf 7822239238048180518958) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 1098963530625744908) (lf 16040960235) (lf 16040960235))) (node (node (lf 783713206178758790) (lf 1134996726496591896) (lf 6125057700878335901710) (lf 783713206178758790)) (node (lf 1450033) (lf 7895981168451274506268) (lf 1450033) (lf 1450033)) (node (lf 7584096337) (lf 8855392017465150701620) (lf 7584096337) (lf 7584096337)) (node (lf 70926084186161) (lf 1130512369261789222) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 84023517546404981246148614) (lf 1135002774548742190) (lf 1044917583901818902) (lf 84023517546404981246148614)) (node (lf 65424633258023) (lf 6420241643651337650206) (lf 65424633258023) (lf 65424633258023)) (node (lf 778267) (lf 9298167925027583557696) (lf 778267) (lf 778267)) (node (lf 1999080) (lf 1130537660177088582) (lf 1999080) (lf 1999080))) (node (node (lf 253981) (lf 14362001475) (lf 9076590809066900946982) (lf 253981)) (node (lf 16980123837) (lf 8855392005370522796062) (lf 16980123837) (lf 16980123837)) (node (lf 942181) (lf 9298239994716249522262) (lf 942181) (lf 942181)) (node (lf 3440927) (lf 9002686722688942260232) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355901063) (lf 3309933) (lf 8707502790911056789516) (lf 13355901063)) (node (lf 59926403964965) (lf 105563317338136) (lf 8560181070686570725444) (lf 59926403964965)) (node (lf 7047028807) (lf 7896125293534955274286) (lf 7047028807) (lf 7047028807)) (node (lf 139104127639757) (lf 1044920335231418382) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5436219405) (lf 954852741669879836) (lf 78073915965454) (lf 5436219405)) (node (lf 532529) (lf 7822230220953321111580) (lf 532529) (lf 532529)) (node (lf 7852433477) (lf 963870381587365942) (lf 7852433477) (lf 7852433477)) (node (lf 1085498367919587536) (lf 891809493645049904) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7896026205551489900690) (lf 1008906378532012067) (lf 8560036937906308562980) (lf 7896026205551489900690)) (node (lf 1107989974220062870) (lf 7822203200455068467230) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1663131) (lf 1008922871206674504) (lf 1663131) (lf 1663131)) (node (lf 1139548161054572732) (lf 1130538761970434152) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 794689) (lf 1135023667417153620) (lf 891803994274971686) (lf 794689)) (node (lf 4228243487) (lf 8855220876281263800364) (lf 4228243487) (lf 4228243487)) (node (lf 1990851) (lf 1130494775062216712) (lf 1990851) (lf 1990851)) (node (lf 3457325) (lf 7305658325498614562824) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1071931485487300616) (lf 1138823)) (node (lf 3691372583) (lf 6715317487938654404632) (lf 1107982273275691056) (lf 3691372583)) (node (lf 106115624304816) (lf 1080958476085690412) (lf 106115624304816) (lf 106115624304816)) (node (lf 15369543845) (lf 1130538755527983112) (lf 15369543845) (lf 15369543845))) (node (node (lf 1155085) (lf 3473789) (lf 7674638245168773726220) (lf 1155085)) (node (lf 8707709976289488486564) (lf 9298113859841822457880) (lf 8707908146763358076998) (lf 8707709976289488486564)) (node (lf 44535388872717) (lf 7527136372163099492404) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438291503) (lf 137998776074262) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 83418980840614172431630340) (lf 963857187447791646) (lf 9002749779680795328532) (lf 83418980840614172431630340)) (node (lf 12282388627) (lf 963856087936204828) (lf 12282388627) (lf 12282388627)) (node (lf 7986667543) (lf 9371954895824997842998) (lf 7986667543) (lf 7986667543)) (node (lf 16443662549) (lf 138004279394360) (lf 16443662549) (lf 16443662549))) (node (node (lf 84122707067016) (lf 1008911876090232867) (lf 8707745998485074772004) (lf 84122707067016)) (node (lf 1564861) (lf 7527136360068471586846) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 8855392030659290234956) (lf 14832738461) (lf 14832738461)) (node (lf 70926889525313) (lf 8707493781512778776584) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 4630683653) (lf 3375437) (lf 9002902895471056437256) (lf 4630683653)) (node (lf 3825606695) (lf 8264852997332330070040) (lf 1071953476928258096) (lf 3825606695)) (node (lf 46734412128261) (lf 8855392013067104190508) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040911047) (lf 882790748511567884) (lf 16040911047) (lf 16040911047))) (node (node (lf 7527046286980775231620) (lf 864780748853870616) (lf 882782501369053196) (lf 7527046286980775231620)) (node (lf 97318524477583) (lf 8264852999531353325596) (lf 1099008060041363564) (lf 97318524477583)) (node (lf 8707854109071898132620) (lf 7822338320538517733428) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856946281) (lf 891802896575283236) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7822122132367603810436) (lf 13087637548) (lf 9076861015148939018260) (lf 7822122132367603810436)) (node (lf 134702322573461) (lf 139648446742556) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839069209) (lf 117660629778496) (lf 5839069209) (lf 5839069209)) (node (lf 17114783959) (lf 1130534361507938372) (lf 17114783959) (lf 17114783959))) (node (node (lf 990895282651873428) (lf 138549404860488) (lf 8781713118765142343716) (lf 990895282651873428)) (node (lf 4362575925) (lf 8265060166213724373022) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 138553498501216) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 666607515399782408) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764852231) (lf 3514795) (lf 1071931486695702536) (lf 4764852231)) (node (lf 10920724719606016802824) (lf 98966247473176) (lf 1071971067906097208) (lf 10920724719606016802824)) (node (lf 12027736550504384708614) (lf 105564793733166) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1941613) (lf 137998105575436) (lf 1941613) (lf 1941613))) (node (node (lf 5435940877) (lf 734173611149213724) (lf 7674584203072756809742) (lf 5435940877)) (node (lf 62125695688749) (lf 6715398554930970476572) (lf 62125695688749) (lf 62125695688749)) (node (lf 16107839692) (lf 9298122882434240004148) (lf 16107839692) (lf 16107839692)) (node (lf 111225898279995991730552880) (lf 1130531060959739942) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 118207768879251) (lf 864790095440904244) (lf 1107967979624529942) (lf 118207768879251)) (node (lf 93696104730989123407855654) (lf 94568603549726) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810643) (lf 13690830920) (lf 1810643) (lf 1810643)) (node (lf 2089211) (lf 1130531063778312272) (lf 2089211) (lf 2089211))) (node (node (lf 6509813785) (lf 16107462768) (lf 936839987327336486) (lf 6509813785)) (node (lf 12684992669) (lf 9298122870339612098590) (lf 12684992669) (lf 12684992669)) (node (lf 106994141370981130044981282) (lf 9372081019704308629600) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260709) (lf 738665109437841416) (lf 3260709) (lf 3260709)))) (node (node (node (lf 598025) (lf 3375473) (lf 6493992581253686394892) (lf 598025)) (node (lf 59926403915789) (lf 954846689523990552) (lf 8560226106682844512324) (lf 59926403915789)) (node (lf 57729796874309) (lf 117659421818926) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507057823917) (lf 1071941932995690510) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 663601) (lf 1134996726765027356) (lf 882783600880680974) (lf 663601)) (node (lf 106114751783085) (lf 9297969746852769595420) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762974726246480931749908) (lf 1144014369366540342) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1085497268139327664) (lf 1044931880975925296) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1253401) (lf 1135007172595253302) (lf 792723698129174564) (lf 1253401)) (node (lf 31339772813337) (lf 9297942726354516951070) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389402717) (lf 1080981565829988424) (lf 8389402717) (lf 8389402717)) (node (lf 115457138711704186634747966) (lf 1108015261108060268) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1368227) (lf 1080981571400237142) (lf 8707908129171172032550) (lf 1368227)) (node (lf 12953575599) (lf 8855247897879028072492) (lf 12953575599) (lf 12953575599)) (node (lf 7315726437) (lf 137997836550152) (lf 7315726437) (lf 7315726437)) (node (lf 3440943) (lf 8781397851398063046664) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204363) (lf 3522881) (lf 7305793433487435923464) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 8264843990133075312664) (lf 8707746005082144538672) (lf 88859811120685952352403462)) (node (lf 12953551024) (lf 7822338316140471222316) (lf 12953551024) (lf 12953551024)) (node (lf 7047274567) (lf 1130481581190922252) (lf 7047274567) (lf 7047274567))) (node (node (lf 42334217805837) (lf 3383707) (lf 9076590794773249785868) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 8855446045267516456984) (lf 1062958372301406278) (lf 8707709976289488437388)) (node (lf 100344237589254090412032012) (lf 8855301945472603127860) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203907735783) (lf 1130531059885998102) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117108257235091) (lf 1134996726899245086) (lf 8707655917696434176020) (lf 117108257235091)) (node (lf 31339638579237) (lf 1144000075715379228) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116066455) (lf 12885491776) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549813) (lf 138004682096696) (lf 16980549813) (lf 16980549813))) (node (node (lf 253979) (lf 1080971125838446656) (lf 8707755005684329529380) (lf 253979)) (node (lf 2056381) (lf 8855301933377975222302) (lf 2056381) (lf 2056381)) (node (lf 8523620447) (lf 8855446073854818779212) (lf 8523620447) (lf 8523620447)) (node (lf 3260675) (lf 6124958618387998687240) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074084997) (lf 3375445) (lf 8707800026287440527368) (lf 11074084997)) (node (lf 7046897703) (lf 6715389545532692463640) (lf 936856480001851448) (lf 7046897703)) (node (lf 97926681115943859833552900) (lf 9371954890327439704108) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 936833944040112140) (lf 15503777959) (lf 15503777959))) (node (node (lf 3154370575) (lf 918817891968114712) (lf 8560226075896518934540) (lf 3154370575)) (node (lf 131403384971407) (lf 6420241642551826022428) (lf 131403384971407) (lf 131403384971407)) (node (lf 62127843418185) (lf 116560312827956) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 137999716188196) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7822230220957885309060) (lf 1135014320024813612) (lf 9076536757075279380502) (lf 7822230220957885309060)) (node (lf 1098981675319574676) (lf 9371900838335818137628) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510157849) (lf 139650862661696) (lf 6510157849) (lf 6510157849)) (node (lf 16577650871) (lf 107762542444612) (lf 16577650871) (lf 16577650871))) (node (node (lf 2080563215) (lf 13691543628) (lf 1071946879858491428) (lf 2080563215)) (node (lf 4094074909) (lf 116558836432926) (lf 4094074909) (lf 4094074909)) (node (lf 1056865) (lf 8855401042256591503444) (lf 1056865) (lf 1056865)) (node (lf 3375389) (lf 8707529810309797806088) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9597689991) (lf 3342691) (lf 6051171644292049518604) (lf 9597689991)) (node (lf 11745468587) (lf 819738699897421848) (lf 127551939608632) (lf 11745468587)) (node (lf 126457193447558) (lf 9371810776238875213870) (lf 126457193447558) (lf 126457193447558)) (node (lf 68727060930605) (lf 792718756098211854) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 401423) (lf 810737553593761820) (lf 747675612059320334) (lf 401423)) (node (lf 62126769446959) (lf 7822203199355556839452) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839167571) (lf 9298239976024551850036) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107185) (lf 1130534359494672422) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 100615582834823) (lf 954862087988478004) (lf 7674737329858134196246) (lf 100615582834823)) (node (lf 93696104730988573316399126) (lf 8855211861385427648542) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827027) (lf 1135019264605519944) (lf 1827027) (lf 1827027)) (node (lf 70926889558125) (lf 1130537660848177232) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 237593) (lf 17046986878) (lf 91268055498790) (lf 237593)) (node (lf 1564735) (lf 9371954882630858309662) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 698139315229851656) (lf 1876163) (lf 1876163)) (node (lf 3309863) (lf 8560027915313891016712) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9195012228) (lf 3195253) (lf 8707601870102859120652) (lf 9195012228)) (node (lf 90673421238059478307651596) (lf 1143997876692123672) (lf 1044942874280263748) (lf 90673421238059478307651596)) (node (lf 57729259970569) (lf 139649654702126) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127590605) (lf 792718756500865044) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013707411) (lf 783715955963707422) (lf 8560226076996030562318) (lf 12013707411)) (node (lf 105564995961004) (lf 7822239228152575868956) (lf 105564995961004) (lf 105564995961004)) (node (lf 121510330671253) (lf 117659958689846) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662515) (lf 1071953478740197424) (lf 16443662515) (lf 16443662515))) (node (node (lf 3825410071) (lf 105557948653632) (lf 8560081973902582349860) (lf 3825410071)) (node (lf 3825639449) (lf 98966650126366) (lf 3825639449) (lf 3825639449)) (node (lf 6241820701) (lf 1135030259721961544) (lf 6241820701) (lf 6241820701)) (node (lf 1148555360443678942) (lf 1130538762373087342) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 3557138469) (lf 1080987068958376032) (lf 9003074048749571244070) (lf 3557138469)) (node (lf 12819292319) (lf 7527136367765052981292) (lf 12819292319) (lf 12819292319)) (node (lf 7315693637) (lf 1130512367248523272) (lf 7315693637) (lf 7315693637)) (node (lf 3391797) (lf 7231916385199915925512) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 155655) (lf 3473719) (lf 9002803816279254106120) (lf 155655)) (node (lf 125906229502117) (lf 1144046257687216240) (lf 1107976776389148710) (lf 125906229502117)) (node (lf 9371810785588483047582) (lf 9298023798844391161900) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15638241477) (lf 1062934733338279944) (lf 15638241477) (lf 15638241477))) (node (node (lf 1006739467) (lf 3449251) (lf 6494001588452941152268) (lf 1006739467)) (node (lf 103915728511141) (lf 116558433779736) (lf 9076870048736472842308) (lf 103915728511141)) (node (lf 15772262603) (lf 9371954891426951331886) (lf 15772262603) (lf 15772262603)) (node (lf 8855504637150434525356) (lf 1130517865612050452) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1220629) (lf 878307491057238046) (lf 9076861011850404134926) (lf 1220629)) (node (lf 1466419) (lf 105563585773596) (lf 1466419) (lf 1466419)) (node (lf 1098995421161226388) (lf 8265096208204882935862) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329415221) (lf 96767426166832) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 204809) (lf 12885450816) (lf 936838887815708708) (lf 204809)) (node (lf 499755) (lf 9371756724247253647390) (lf 499755) (lf 499755)) (node (lf 15101305037) (lf 116561923440716) (lf 15101305037) (lf 15101305037)) (node (lf 70927023841393) (lf 6124949611188743929864) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 7158066364012550996100) (lf 3260741) (lf 9002893888271801679880) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 6641539518842936737816) (lf 9002902917461288992816) (lf 1035923583015338118)) (node (lf 1614019) (lf 117659287601196) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 747674506507804684) (lf 7986798631) (lf 7986798631))) (node (node (lf 112710479093893) (lf 3539327) (lf 1098955282677432332) (lf 112710479093893)) (node (lf 61026049810471) (lf 9372080980121890029592) (lf 1107994368575193158) (lf 61026049810471)) (node (lf 130306155323589) (lf 954862082686779444) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144046262788374758) (lf 747687708499165220) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 99516071190661) (lf 878297596391964716) (lf 1098959680723943444) (lf 99516071190661)) (node (lf 64325255864357) (lf 9298077833243826683932) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553853078) (lf 112163071557696) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023543) (lf 1130512371275055172) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 112163272884296) (lf 8781587017975575740452) (lf 1286173)) (node (lf 1466539) (lf 1008893184392626206) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 138552693194836) (lf 15101321431) (lf 15101321431)) (node (lf 3482023) (lf 8707502788712033533960) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 3293529) (lf 9003056017858387312648) (lf 11074183301)) (node (lf 3825508361) (lf 9371720692151699734552) (lf 1044943972181000248) (lf 3825508361)) (node (lf 1026932878448541828) (lf 7084369475098456277038) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175145189) (lf 1130533258238197772) (lf 16175145189) (lf 16175145189))) (node (node (lf 95667109314694) (lf 963853888912908312) (lf 1071933685718958092) (lf 95667109314694)) (node (lf 8781505959783715651726) (lf 7527046286976412385308) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192777) (lf 139650057355316) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695761) (lf 882796796832153638) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 47832447049751) (lf 13087653934) (lf 9076590800270807924758) (lf 47832447049751)) (node (lf 31339772698647) (lf 9371954881531346681884) (lf 31339772698647) (lf 31339772698647)) (node (lf 761931) (lf 8855401031261475225664) (lf 761931) (lf 761931)) (node (lf 2015476) (lf 1062958374113345606) (lf 2015476) (lf 2015476))) (node (node (lf 999903581552459918) (lf 1080976073842098252) (lf 8560081975002093977638) (lf 999903581552459918)) (node (lf 12953559221) (lf 139648580960286) (lf 12953559221) (lf 12953559221)) (node (lf 123709958095056) (lf 9372081013107238862932) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522845) (lf 675614714654539784) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208351879) (lf 3195245) (lf 7305550241306580729868) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 8855256894083166552088) (lf 130850474541112) (lf 8633859947400709554314)) (node (lf 40136939708425) (lf 1135002771931070510) (lf 40136939708425) (lf 40136939708425)) (node (lf 110016824868412175078228012) (lf 1130512367651176462) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 5435924489) (lf 10940022812) (lf 891790796243009550) (lf 5435924489)) (node (lf 4362477613) (lf 7084360458003596869660) (lf 4362477613) (lf 4362477613)) (node (lf 14430134419) (lf 8855301946572114755638) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856689) (lf 138000520904752) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 100615985488007) (lf 1144013272338382900) (lf 6494001601647080685604) (lf 100615985488007)) (node (lf 1107989974220161190) (lf 783713201413275678) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056403) (lf 16912449608) (lf 2056403) (lf 2056403)) (node (lf 114852565098911132447113276) (lf 1130533264412213352) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 532505) (lf 1008922877850550356) (lf 8707755006783841157158) (lf 532505)) (node (lf 4228309039) (lf 783720897994670124) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 1130493675550572552) (lf 1892515) (lf 1892515)) (node (lf 3375405) (lf 6494001586253917896712) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 936823494652919816) (lf 1204357)) (node (lf 1026915284114751620) (lf 6346382606463792283672) (lf 1044931877552980016) (lf 1026915284114751620)) (node (lf 8657575985) (lf 954857684640268332) (lf 8657575985) (lf 8657575985)) (node (lf 15906676901) (lf 1098963530357309448) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476787339) (lf 3391869) (lf 792710503989641228) (lf 11476787339)) (node (lf 130304007577741) (lf 138548666662936) (lf 8560226107782356140102) (lf 130304007577741)) (node (lf 1679437) (lf 8855256909476329340980) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 137998642446356) (lf 1957999) (lf 1957999))) (node (node (lf 29139004465157) (lf 10603749406) (lf 738671706507608084) (lf 29139004465157)) (node (lf 12282405043) (lf 918820090991411228) (lf 12282405043) (lf 12282405043)) (node (lf 6376054807) (lf 9298122883533751631926) (lf 6376054807) (lf 6376054807)) (node (lf 13724904574675183108148) (lf 114359611818040) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 84122707067016) (lf 954870336271843392) (lf 90168543871012) (lf 84122707067016)) (node (lf 516139) (lf 8855256897381701435422) (lf 516139) (lf 516139)) (node (lf 16980353237) (lf 138552156323916) (lf 16980353237) (lf 16980353237)) (node (lf 70927023743041) (lf 7305541231908302716936) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1409392645) (lf 3260743) (lf 8560181037701221892104) (lf 1409392645)) (node (lf 3825524773) (lf 86871619387416) (lf 9003074054247129382960) (lf 3825524773)) (node (lf 1613893) (lf 139649520484396) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 1130500272888872972) (lf 15638257863) (lf 15638257863))) (node (node (lf 918820095354028164) (lf 783715955561054232) (lf 8560172032700990390284) (lf 918820095354028164)) (node (lf 91277957880799342247591950) (lf 86871887822876) (lf 1098992666878574672) (lf 91277957880799342247591950)) (node (lf 8707854109071898132676) (lf 1135006070465953844) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1144046262788341934) (lf 90170355810340) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 117108525670533) (lf 918828892922937388) (lf 7674737328758622568468) (lf 117108525670533)) (node (lf 93091568025198314593337380) (lf 123155772080156) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167513) (lf 9298077853035035983936) (lf 5839167513) (lf 5839167513)) (node (lf 16577880279) (lf 1130531062973005892) (lf 16577880279) (lf 16577880279))) (node (node (lf 121506572181645) (lf 116553870278723) (lf 8707908128071660404772) (lf 121506572181645)) (node (lf 2056363) (lf 112160789856286) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 138552827412566) (lf 14967038111) (lf 14967038111)) (node (lf 3408145) (lf 6051198663690790535176) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764803079) (lf 3473755) (lf 1062924287440945160) (lf 4764803079)) (node (lf 7046897713) (lf 6715425574329711493144) (lf 108860241657912) (lf 7046897713)) (node (lf 12027736550504451858498) (lf 7896026214343152943150) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906726059) (lf 1130537656284774412) (lf 15906726059) (lf 15906726059))) (node (node (lf 1006739465) (lf 1135014318682636312) (lf 6493992582353198022670) (lf 1006739465)) (node (lf 3288719405) (lf 8264916049926136627228) (lf 3288719405) (lf 3288719405)) (node (lf 132506252353741) (lf 9298113875234985246772) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722499121) (lf 936839992360697894) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 84023517546408279848181766) (lf 1135014320159031342) (lf 1062931982679736342) (lf 84023517546408279848181766)) (node (lf 65424633258007) (lf 6715389548831227346974) (lf 65424633258007) (lf 65424633258007)) (node (lf 614427) (lf 9371954901322555981888) (lf 614427) (lf 614427)) (node (lf 1024123) (lf 1130538759688732742) (lf 1024123) (lf 1024123))) (node (node (lf 4362330141) (lf 15033720928) (lf 792724802472640550) (lf 4362330141)) (node (lf 12685058221) (lf 9298113863140357341214) (lf 12685058221) (lf 12685058221)) (node (lf 876647) (lf 9372026971011221946454) (lf 876647) (lf 876647)) (node (lf 3473695) (lf 675614719486377992) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13356032135) (lf 3162479) (lf 6493920523659648335884) (lf 13356032135)) (node (lf 26941055082509) (lf 8265006119719660945432) (lf 8707755023276515573828) (lf 26941055082509)) (node (lf 4899528713) (lf 8265060175009817395246) (lf 4899528713) (lf 4899528713)) (node (lf 139104127639725) (lf 1130531059349127182) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 401417) (lf 1008895937198424092) (lf 7305793436785970806798) (lf 401417)) (node (lf 7583834161) (lf 7896017197248293535772) (lf 7583834161) (lf 7583834161)) (node (lf 5704818709) (lf 1008906378532159542) (lf 5704818709) (lf 5704818709)) (node (lf 1085498367919587504) (lf 1130512369932877872) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7896026202252887867526) (lf 1008906383028650038) (lf 8707610890496253411364) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 7895990176750040891422) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956932425629850) (lf 1080980466318344264) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1139548160517701820) (lf 138004279591016) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 303139) (lf 1144030862041055299) (lf 8560226090190170095654) (lf 303139)) (node (lf 8523341871) (lf 810742495758942252) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 792718755695558664) (lf 1990819) (lf 1990819)) (node (lf 3506477) (lf 7674593206973476683784) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 1098953083654176776) (lf 1204359)) (node (lf 3154436103) (lf 7084252369413516525592) (lf 96765613637680) (lf 3154436103)) (node (lf 12953567420) (lf 1135001672419442732) (lf 12953567420) (lf 12953567420)) (node (lf 9003074085041038983332) (lf 85221279006728) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 3020136461) (lf 3506557) (lf 8560081960708442816524) (lf 3020136461)) (node (lf 8707655931444491223180) (lf 9371900836136794882072) (lf 1044943973791891526) (lf 8707655931444491223180)) (node (lf 59928820162573) (lf 105565196386356) (lf 59928820162573) (lf 59928820162573)) (node (lf 13503521126143666995246) (lf 1130511268676403222) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 83418980840616371656237060) (lf 1008895937332641822) (lf 6494001592850987663380) (lf 83418980840616371656237060)) (node (lf 16308953267) (lf 1008892084880998428) (lf 16308953267) (lf 16308953267)) (node (lf 65426780905495) (lf 9298239977124063477814) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662517) (lf 129752774836280) (lf 16443662517) (lf 16443662517))) (node (node (lf 10268885128) (lf 1008911880586788928) (lf 9002893903664964468772) (lf 10268885128)) (node (lf 1548467) (lf 105563719991326) (lf 1548467) (lf 1548467)) (node (lf 16980353181) (lf 9298113888429124780108) (lf 16980353181) (lf 16980353181)) (node (lf 70926889394241) (lf 9076428662987640897544) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4630814725) (lf 3391821) (lf 9076689871766028861448) (lf 4630814725)) (node (lf 3288653833) (lf 8855148807692109463576) (lf 1098975074692530224) (lf 3288653833)) (node (lf 97926681115943860034904130) (lf 8265105209906579554348) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040911015) (lf 1130511268005314572) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828892453707908) (lf 864774695835664408) (lf 8560181039900245147660) (lf 918828892453707908)) (node (lf 131403519221927) (lf 8855148809891132719132) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854107422429315212) (lf 7896125296833490157620) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 70926084202605) (lf 1130512369127571492) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 7822230220957885309074) (lf 954857684640227372) (lf 6493992586751244533782) (lf 7822230220957885309074)) (node (lf 134702322458773) (lf 7896161312436369653788) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510256201) (lf 123158187999296) (lf 6510256201) (lf 6510256201)) (node (lf 17114783927) (lf 1130537660042870852) (lf 17114783927) (lf 17114783927))) (node (node (lf 990895282651873420) (lf 138551552344136) (lf 9003074047650059616292) (lf 990895282651873420)) (node (lf 4362575917) (lf 8855355976573503766558) (lf 4362575917) (lf 4362575917)) (node (lf 794719) (lf 139653010145376) (lf 794719) (lf 794719)) (node (lf 3277077) (lf 7231790284410349322248) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617434119) (lf 3162467) (lf 1098953084459974664) (lf 2617434119)) (node (lf 10920940896786848202788) (lf 8264952076524132401176) (lf 1098992666072973368) (lf 10920940896786848202788)) (node (lf 127008023044231) (lf 7822284274044454305838) (lf 127008023044231) (lf 127008023044231)) (node (lf 68727060930667) (lf 1130485979371716622) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 122889) (lf 774708756574732316) (lf 738668412804562958) (lf 122889)) (node (lf 4362477615) (lf 7084333436405832597532) (lf 4362477615) (lf 4362477615)) (node (lf 131956429430988) (lf 8855446060660679245876) (lf 131956429430988) (lf 131956429430988)) (node (lf 111225898279994892218925104) (lf 1062940781927301158) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 87421443301511) (lf 864790088998453300) (lf 82471962476566) (lf 87421443301511)) (node (lf 93696104730989123407855638) (lf 7822194193255813709854) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810635) (lf 954875276826345544) (lf 1810635) (lf 1810635)) (node (lf 2056435) (lf 1062963871671484496) (lf 2056435) (lf 2056435))) (node (node (lf 532511) (lf 16107044931) (lf 1044926379994841126) (lf 532511)) (node (lf 16980091053) (lf 9371909846634584522782) (lf 16980091053) (lf 16980091053)) (node (lf 1892581) (lf 698134917183275016) (lf 1892581) (lf 1892581)) (node (lf 3309861) (lf 7231862342004387381256) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4899151881) (lf 3408241) (lf 738667308461096972) (lf 4899151881)) (node (lf 90671650296583557193433100) (lf 963853888912949272) (lf 8707800059272789360708) (lf 90671650296583557193433100)) (node (lf 44535120437257) (lf 123156980039726) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104396091597) (lf 1130534357884059662) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10035389090457404407816) (lf 1144003926019784732) (lf 7674737325460087685134) (lf 10035389090457404407816)) (node (lf 132503030849709) (lf 9371756723147742019612) (lf 132503030849709) (lf 132503030849709)) (node (lf 134704470319301) (lf 112162400469046) (lf 134704470319301) (lf 134704470319301)) (node (lf 1990771) (lf 1130531061630828592) (lf 1990771) (lf 1990771))) (node (node (lf 1677910037) (lf 1135014320695902262) (lf 7231916400593078714404) (lf 1677910037)) (node (lf 4362543159) (lf 9371729702649489375262) (lf 4362543159) (lf 4362543159)) (node (lf 6510321693) (lf 1135024762163740744) (lf 6510321693) (lf 6510321693)) (node (lf 115457138711704186634616894) (lf 1130538762238869612) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1400995) (lf 1135024766928781398) (lf 9003056034351061729318) (lf 1400995)) (node (lf 12953575583) (lf 819749695013699628) (lf 12953575583) (lf 12953575583)) (node (lf 7852597349) (lf 882790748243132424) (lf 7852597349) (lf 7852597349)) (node (lf 3457327) (lf 9002758780282980319240) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335435) (lf 3547567) (lf 7674728314962298044424) (lf 1335435)) (node (lf 100617059360903) (lf 8855139800492854706200) (lf 9002893910262034235440) (lf 100617059360903)) (node (lf 565315) (lf 7896125292435443646508) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 698139315498287116) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293049483) (lf 3408255) (lf 792710508821479436) (lf 95118293049483)) (node (lf 1433647) (lf 9298167903037351002136) (lf 9003083073541012045894) (lf 1433647)) (node (lf 100344827885064449117683724) (lf 9298023803242437673012) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507192058031) (lf 1130533258909286422) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108525670547) (lf 1134993975838007326) (lf 882786895388934164) (lf 117108525670547)) (node (lf 31339638579221) (lf 112160655638556) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108007568553951430) (lf 954868679756546112) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443547861) (lf 138005084799032) (lf 16443547861) (lf 16443547861))) (node (node (lf 1286299) (lf 1135012670153392192) (lf 9002902910864219226148) (lf 1286299)) (node (lf 1564851) (lf 9298023791147809767454) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 9298167931624653324364) (lf 6510338079) (lf 6510338079)) (node (lf 3285391) (lf 6493893499862860808200) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221568645) (lf 3424597) (lf 9002947931467330224136) (lf 13221568645)) (node (lf 7046750217) (lf 774702703623634968) (lf 1044942872669356088) (lf 7046750217)) (node (lf 125908377247941) (lf 9298239971626505338924) (lf 125908377247941) (lf 125908377247941)) (node (lf 1908841) (lf 1130517865075179532) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911371) (lf 10939990040) (lf 8707800028486463782924) (lf 96217938911371)) (node (lf 131403384938639) (lf 6641602571436743295004) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436448841) (lf 117659824472116) (lf 5436448841) (lf 5436448841)) (node (lf 70926084202577) (lf 792724804284579878) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1237015) (lf 1144008871808360492) (lf 738672810851074070) (lf 1237015)) (node (lf 1098977826827436180) (lf 8855401011470265925660) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1549291054145634376) (lf 7896161332227578953792) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 9372058511608756486326) (lf 138001863671876) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 86441664369572064459407374) (lf 13690830915) (lf 1098968477622763556) (lf 86441664369572064459407374)) (node (lf 8389107765) (lf 117658348077086) (lf 8389107765) (lf 8389107765)) (node (lf 8657838161) (lf 9298122900026426048596) (lf 8657838161) (lf 8657838161)) (node (lf 3391773) (lf 9002677715489687502856) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134560903) (lf 3178857) (lf 6124958620587021942796) (lf 10134560903)) (node (lf 11611234443) (lf 100065759117336) (lf 1071986461069115448) (lf 11611234443)) (node (lf 1035945575395639430) (lf 11677532206) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129722466349) (lf 1130500273023090702) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 663567) (lf 864780749122306076) (lf 792711603501269006) (lf 663567)) (node (lf 7583703087) (lf 7895990175650529263644) (lf 7583703087) (lf 7583703087)) (node (lf 14430150867) (lf 9372026952319524274228) (lf 14430150867) (lf 14430150867)) (node (lf 132507192074449) (lf 1130537658029604902) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118207768879239) (lf 963869282075697204) (lf 8560181045397803286550) (lf 118207768879239)) (node (lf 100617327796375) (lf 9297933719155262193694) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827019) (lf 1144026463994478664) (lf 1827019) (lf 1827019)) (node (lf 114852675792889672658419804) (lf 1130538760359821392) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 4362313753) (lf 17046683715) (lf 7305793449980110340134) (lf 4362313753)) (node (lf 4362592311) (lf 9298239963929923944478) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 1130484879457419272) (lf 1876131) (lf 1876131)) (node (lf 3375401) (lf 8707601867903835865096) (lf 3375401) (lf 3375401)))) (node (node (node (lf 83572078723204) (lf 3277173) (lf 8781388846397831544844) (lf 83572078723204)) (node (lf 90673421238059478307602444) (lf 112160387203096) (lf 9003074065242245660740) (lf 90673421238059478307602444)) (node (lf 7047094345) (lf 7896161322331974303790) (lf 7047094345) (lf 7047094345)) (node (lf 139104127590573) (lf 1130500273425743892) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161191059) (lf 810734798842003486) (lf 9002947934765865107470) (lf 14161191059)) (node (lf 131953275027628) (lf 8264961085922410414108) (lf 131953275027628) (lf 131953275027628)) (node (lf 134704470204565) (lf 123157516910646) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880275) (lf 1130534360165761072) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677893641) (lf 107215269199936) (lf 8707655926492527198244) (lf 1677893641)) (node (lf 4362543129) (lf 7896017198347805163550) (lf 4362543129) (lf 4362543129)) (node (lf 8389369933) (lf 1144037459110920264) (lf 8389369933) (lf 8389369933)) (node (lf 1148555360443678910) (lf 130850474541083) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 3020201989) (lf 1135030262339436640) (lf 9076861025044543668262) (lf 3020201989)) (node (lf 17114325175) (lf 105564659515436) (lf 17114325175) (lf 17114325175)) (node (lf 7852564549) (lf 936833943771676680) (lf 7852564549) (lf 7852564549)) (node (lf 3424565) (lf 7305703361494888349704) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3277113) (lf 792708309798223880) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 1144052854756982908) (lf 882802288551723056) (lf 125905692565637)) (node (lf 1581121) (lf 9371810775139363586092) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 1130533257969762312) (lf 15638241445) (lf 15638241445))) (node (node (lf 9597722763) (lf 3187075) (lf 747674507715854348) (lf 9597722763)) (node (lf 97318390243469) (lf 117657945423896) (lf 1071964472044535876) (lf 97318390243469)) (node (lf 13758980235) (lf 9298239972726016966702) (lf 13758980235) (lf 13758980235)) (node (lf 9298240007368015970476) (lf 1130531059751780372) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 29139004465171) (lf 86866250981406) (lf 1071934785230585870) (lf 29139004465171)) (node (lf 3691421747) (lf 8265006121918684200988) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 8855392018564662329398) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329169461) (lf 138000521494576) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 466969) (lf 13087801408) (lf 1044925280483213348) (lf 466969)) (node (lf 499739) (lf 100066161770526) (lf 499739) (lf 499739)) (node (lf 16980386013) (lf 117661435084876) (lf 16980386013) (lf 16980386013)) (node (lf 70927023841377) (lf 6493884492663606050824) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1089541) (lf 3293509) (lf 9076680864566774104072) (lf 1089541)) (node (lf 1035927981061849222) (lf 6715326495137909162008) (lf 891809491833110576) (lf 1035927981061849222)) (node (lf 1630403) (lf 123156845821996) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 747682759690207244) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552835717) (lf 734172511369134104) (lf 76974404337676) (lf 112711552835717)) (node (lf 61026049777679) (lf 6346391615862070296604) (lf 9076861048134287851600) (lf 61026049777679)) (node (lf 114912724033677) (lf 963869282075738164) (lf 114912724033677) (lf 114912724033677)) (node (lf 9372026984762366017710) (lf 747687706351681572) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117108257235077) (lf 810742495423397932) (lf 81372450848788) (lf 117108257235077)) (node (lf 64325255864341) (lf 9371864809538799108124) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798001593970114710) (lf 7822338327135587500096) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975031351) (lf 936856485035114564) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1946329101) (lf 589891) (lf 9002947946860493013028) (lf 1946329101)) (node (lf 1466523) (lf 1080950779504295966) (lf 1466523) (lf 1466523)) (node (lf 17114603743) (lf 139652204838996) (lf 17114603743) (lf 17114603743)) (node (lf 3514795) (lf 9002650693891923230728) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 3342681) (lf 1044909888931430408) (lf 13221666949)) (node (lf 7046897701) (lf 95667712540696) (lf 1062958370958917688) (lf 7046897701)) (node (lf 1026937276495052932) (lf 819750794525327406) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131957033582820) (lf 1071941932861472780) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 95668115988618) (lf 1008895936929988632) (lf 6124994650483552600078) (lf 95668115988618)) (node (lf 8781505959783715618958) (lf 94568469331996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510223433) (lf 7896161325630509187124) (lf 6510223433) (lf 6510223433)) (node (lf 62129722695729) (lf 1130511269750145062) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 84023517438318590189256710) (lf 1008901984982138926) (lf 882787994900561942) (lf 84023517438318590189256710)) (node (lf 65424767508519) (lf 9298239962830412316700) (lf 65424767508519) (lf 65424767508519)) (node (lf 761883) (lf 9371909865326282195008) (lf 761883) (lf 761883)) (node (lf 16510779624) (lf 1130533262130511942) (lf 16510779624) (lf 16510779624))) (node (node (lf 8191210140077751713934) (lf 1144026466477916236) (lf 8707655927592038826022) (lf 8191210140077751713934)) (node (lf 12953559213) (lf 7896161313535881281566) (lf 12953559213) (lf 12953559213)) (node (lf 15101313232) (lf 8855446079352376918102) (lf 15101313232) (lf 15101313232)) (node (lf 3359007) (lf 7674521149379438624776) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355835527) (lf 3244397) (lf 7674485122781442850828) (lf 13355835527)) (node (lf 1417261) (lf 9297978751853001097240) (lf 134149009473592) (lf 1417261)) (node (lf 5436416071) (lf 1144009971320029230) (lf 5436416071) (lf 5436416071)) (node (lf 139104396091627) (lf 936833944174329870) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 401421) (lf 10469531676) (lf 936826793187803150) (lf 401421)) (node (lf 62126769446957) (lf 7527082315773431414812) (lf 62126769446957) (lf 62126769446957)) (node (lf 8929188018558074372242) (lf 12214403126) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057660081) (lf 882802294390292528) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 118209782210711) (lf 1144013269854871604) (lf 747687701855387684) (lf 118209782210711)) (node (lf 1107989974220161174) (lf 7527055295275178770462) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728667) (lf 17046683720) (lf 1728667) (lf 1728667)) (node (lf 1139548161054703836) (lf 1130534363923857512) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 794649) (lf 1080980466318344259) (lf 9002902911963730853926) (lf 794649)) (node (lf 4228309023) (lf 95669054717996) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 747672307484549128) (lf 1990891) (lf 1990891)) (node (lf 3391789) (lf 747672308692598792) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335429) (lf 3473723) (lf 1044909887320424456) (lf 1335429)) (node (lf 1026919682161262724) (lf 6420169582758764707864) (lf 1062946276330897456) (lf 1026919682161262724)) (node (lf 96718788228421268288241712) (lf 963864884029227052) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16443547845) (lf 1130537656016338952) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624270987) (lf 3416479) (lf 7231916387398939181068) (lf 13624270987)) (node (lf 130303739076749) (lf 139648178307096) (lf 8707800060372300988486) (lf 130303739076749)) (node (lf 59928551710789) (lf 9297978767246163886132) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826572574823) (lf 1130494776001740822) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 46732801187861) (lf 13087522846) (lf 7674584206371291693076) (lf 46732801187861)) (node (lf 12148170899) (lf 10469572636) (lf 12148170899) (lf 12148170899)) (node (lf 7986667591) (lf 8855446061760190873654) (lf 7986667591) (lf 7986667591)) (node (lf 13724936101521842143284) (lf 138002668585016) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 84122707067016) (lf 963875884313002048) (lf 7305793448880598712356) (lf 84122707067016)) (node (lf 417835) (lf 9297978755151535980574) (lf 417835) (lf 417835)) (node (lf 14832803997) (lf 7896161338824648720460) (lf 14832803997) (lf 14832803997)) (node (lf 70927023611969) (lf 7674476113383164837896) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2483134469) (lf 3293511) (lf 8707754990291166740488) (lf 2483134469)) (node (lf 2617548809) (lf 7822131139562495524888) (lf 9076861030542101807152) (lf 2617548809)) (node (lf 46734412161093) (lf 7896161321232462676012) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 85221546852364) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828891447050372) (lf 810737553325326360) (lf 8707745985290935238668) (lf 918828891447050372)) (node (lf 91277957943850287122169870) (lf 7822131141761518780444) (lf 9076861061328427384936) (lf 91277957943850287122169870)) (node (lf 8117504253868195217548) (lf 1144013269854912564) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144045712696983726) (lf 90168208326692) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117110136348821) (lf 918841537910636588) (lf 936830094944108564) (lf 117110136348821)) (node (lf 93091568025198314593337364) (lf 131951865233436) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510272585) (lf 9371864829330008408128) (lf 6510272585) (lf 6510272585)) (node (lf 16577880247) (lf 1062957274601717828) (lf 16577880247) (lf 16577880247))) (node (node (lf 846763051944411276) (lf 117653516124195) (lf 9003056033251550101540) (lf 846763051944411276)) (node (lf 9224227824150015983770) (lf 7822338308443889827870) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114587295) (lf 139652339056726) (lf 17114587295) (lf 17114587295)) (node (lf 3457297) (lf 6124985639985762959368) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1543626759) (lf 3490139) (lf 9003083039456151584776) (lf 1543626759)) (node (lf 7046832137) (lf 7084360455804573614104) (lf 1044949469739221048) (lf 7046832137)) (node (lf 12027736542807803314182) (lf 8264961095818015064110) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040943787) (lf 1107970729880502284) (lf 16040943787) (lf 16040943787))) (node (node (lf 122893) (lf 1144003925751349272) (lf 738668407972724750) (lf 122893)) (node (lf 35737416622125) (lf 9297933718055750565916) (lf 35737416622125) (lf 35737416622125)) (node (lf 131956429430988) (lf 8265105214304626065460) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129454063665) (lf 1130517866820010022) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 87421443301523) (lf 1144009973803499566) (lf 1071939182068695062) (lf 87421443301523)) (node (lf 65424633159703) (lf 7084324430306089467934) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608356753915930) (lf 9298239982621621616704) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1040507) (lf 138001997889606) (lf 1040507) (lf 1040507))) (node (node (lf 6509813789) (lf 15033172035) (lf 882796790993584166) (lf 6509813789)) (node (lf 12685058205) (lf 9371900839435329765406) (lf 12685058205) (lf 12685058205)) (node (lf 942183) (lf 9298240000213807661152) (lf 942183) (lf 942183)) (node (lf 3490079) (lf 6125057697579801018376) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1122313) (lf 3285391) (lf 6493929530858903093260) (lf 1122313)) (node (lf 59926672416805) (lf 8855301930079440338968) (lf 8781541999571487998020) (lf 59926672416805)) (node (lf 57729259986953) (lf 8855355985369596788782) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104396091621) (lf 1062934733740933134) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 663561) (lf 1008913529384468508) (lf 7674728318260832927758) (lf 663561)) (node (lf 925745) (lf 8264952078723155656732) (lf 925745) (lf 925745)) (node (lf 7852433429) (lf 1080963973643829302) (lf 7852433429) (lf 7852433429)) (node (lf 8892402629997261095088) (lf 936845489918836784) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7896026205551489900678) (lf 1008913531129298998) (lf 9002758795676143108132) (lf 7896026205551489900678)) (node (lf 35737953558581) (lf 8264925058224903012382) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810525) (lf 1135023662652096584) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 1130534364192292972) (lf 2089087) (lf 2089087))) (node (node (lf 319523) (lf 1008923977362178134) (lf 8707800042780114944038) (lf 319523)) (node (lf 8523341855) (lf 7527082324569524437036) (lf 8523341855) (lf 8523341855)) (node (lf 8929278100447367282850) (lf 1130500272620437512) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359023) (lf 8560036922513145774088) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 1107960283043135496) (lf 1335431)) (node (lf 6912598055) (lf 702645109585575960) (lf 7305793455477668479024) (lf 6912598055)) (node (lf 106115624304816) (lf 1144008871808401452) (lf 106115624304816) (lf 106115624304816)) (node (lf 1892455) (lf 137997837139976) (lf 1892455) (lf 1892455))) (node (node (lf 5167620109) (lf 3539325) (lf 8707655913298387664908) (lf 5167620109)) (node (lf 8707709976289488486540) (lf 8855401009271242670104) (lf 9003074066341757288518) (lf 8707709976289488486540)) (node (lf 59928551661581) (lf 7822284277342989189172) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203907735787) (lf 1130512368188047382) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 86321931657363) (lf 1008913529518686238) (lf 9002758786880050085908) (lf 86321931657363)) (node (lf 8929043885775664726162) (lf 1080949679992668188) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116164807) (lf 9372080996614564446262) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980549861) (lf 138004547862584) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268868744) (lf 1008913531800387648) (lf 882795695508586532) (lf 10268868744)) (node (lf 1548459) (lf 7822284265248361283614) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 8855401037858544992332) (lf 1826911) (lf 1826911)) (node (lf 70926084087873) (lf 630578723212591112) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 9463472261) (lf 3457357) (lf 891787501600555016) (lf 9463472261)) (node (lf 7046832167) (lf 9297870665461944008728) (lf 1107982273947287600) (lf 7046832167)) (node (lf 97926681079912863791333380) (lf 8855446056262632734764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 891797947766325260) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 89620398800920) (lf 9076689873965052117004) (lf 1171471)) (node (lf 131403519221903) (lf 9297870667660967264284) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898083468) (lf 8265060178308352278580) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856946257) (lf 1044925283906158628) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7822230218758660702340) (lf 963864884029186092) (lf 7305649325995941199894) (lf 7822230218758660702340)) (node (lf 846776247694688404) (lf 8265096193911231774748) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510256153) (lf 131954281152576) (lf 6510256153) (lf 6510256153)) (node (lf 16577781975) (lf 1130538759554515012) (lf 16577781975) (lf 16577781975))) (node (node (lf 8117414155484147122316) (lf 139646433034307) (lf 9076861023945032040484) (lf 8117414155484147122316)) (node (lf 8389140541) (lf 9298077834343338311710) (lf 8389140541) (lf 8389140541)) (node (lf 8657838161) (lf 138554572243056) (lf 8657838161) (lf 8657838161)) (node (lf 3277079) (lf 7305577260705321746440) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4764917767) (lf 3195235) (lf 1107960283714732040) (lf 4764917767)) (node (lf 10920940896786848202760) (lf 8855247886883911794712) (lf 114357799878712) (lf 10920940896786848202760)) (node (lf 126458200121538) (lf 8265006131814288850990) (lf 126458200121538) (lf 126458200121538)) (node (lf 68726792478765) (lf 747682759824424974) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3288457225) (lf 878296495806578716) (lf 6494001589552452780046) (lf 3288457225)) (node (lf 401455) (lf 783712101901647900) (lf 401455) (lf 401455)) (node (lf 16107962577) (lf 9298167918430513791028) (lf 16107962577) (lf 16107962577)) (node (lf 132507192107241) (lf 1130533259983028262) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 100615985504407) (lf 12080930868) (lf 8707745990788493377558) (lf 100615985504407)) (node (lf 93696104703966975552176150) (lf 7895981169550786134046) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056413) (lf 1008918473160097864) (lf 2056413) (lf 2056413)) (node (lf 2056427) (lf 1130533262801600592) (lf 2056427) (lf 2056427))) (node (node (lf 794655) (lf 16912769148) (lf 1062940778772758566) (lf 794655)) (node (lf 16980091037) (lf 8855446048566051340318) (lf 16980091037) (lf 16980091037)) (node (lf 1925349) (lf 1130480481410842632) (lf 1925349) (lf 1925349)) (node (lf 3162407) (lf 7305649318299359805448) (lf 3162407) (lf 3162407)))) (node (node (node (lf 83572078723204) (lf 3457393) (lf 7674584201973245181964) (lf 83572078723204)) (node (lf 90673421238059478307651620) (lf 1080947480969412632) (lf 936856483223175236) (lf 90673421238059478307651620)) (node (lf 7047028805) (lf 131953073193006) (lf 7047028805) (lf 7047028805)) (node (lf 139104396091565) (lf 1130494775867523092) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1543675923) (lf 1144000075715338268) (lf 8560181040999756775438) (lf 1543675923)) (node (lf 132504104607919) (lf 819740898920677404) (lf 132504104607919) (lf 132504104607919)) (node (lf 117112149942421) (lf 8265060179407863906358) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986913395) (lf 1062946279485440048) (lf 7986913395) (lf 7986913395))) (node (node (lf 204823) (lf 1144014371850010678) (lf 7305703376888051138596) (lf 204823)) (node (lf 3825655833) (lf 7084360459103108497438) (lf 3825655833) (lf 3825655833)) (node (lf 6241820749) (lf 1144031961552699464) (lf 6241820749) (lf 6241820749)) (node (lf 115457138711704186097745982) (lf 138004548026476) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1466531) (lf 1144031961552699459) (lf 1044926381605847078) (lf 1466531)) (node (lf 17114341567) (lf 8264961094718503436332) (lf 17114341567) (lf 17114341567)) (node (lf 7047258181) (lf 1130511267736879112) (lf 7047258181) (lf 7047258181)) (node (lf 3506479) (lf 747672313524437000) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1597579) (lf 3178821) (lf 8560172030501967134728) (lf 1597579)) (node (lf 127005875364007) (lf 9371648634557661675544) (lf 882802292578353200) (lf 127005875364007)) (node (lf 581699) (lf 8265060173910305767468) (lf 581699) (lf 581699)) (node (lf 7449927751) (lf 1130484879725854732) (lf 7449927751) (lf 7449927751))) (node (node (lf 112710479093899) (lf 3441023) (lf 882782497342423052) (lf 112710479093899)) (node (lf 26941189316623) (lf 9371954879332323426328) (lf 9076870049835984470086) (lf 26941189316623)) (node (lf 100344827939109294114947084) (lf 9371810779537410097204) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203907735727) (lf 1130534358420930582) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 86321931657349) (lf 1144003926154002462) (lf 891794094777892884) (lf 86321931657349)) (node (lf 64325255864371) (lf 7822338307344378200092) (lf 64325255864371) (lf 64325255864371)) (node (lf 999917328870719638) (lf 1008911876090298432) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16443547829) (lf 138005219033144) (lf 16443547829) (lf 16443547829))) (node (node (lf 1302683) (lf 1135014321366990912) (lf 9076689887159191650340) (lf 1302683)) (node (lf 1564843) (lf 9371810767442782191646) (lf 1564843) (lf 1564843)) (node (lf 8523604055) (lf 9371954907919625748556) (lf 8523604055) (lf 8523604055)) (node (lf 3293443) (lf 7231763262812585050120) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000375941) (lf 3178841) (lf 936823497874341896) (lf 10000375941)) (node (lf 3825606693) (lf 94568200896536) (lf 1062957271447273528) (lf 3825606693)) (node (lf 117111747289221) (lf 9372026947921477763116) (lf 117111747289221) (lf 117111747289221)) (node (lf 7584161865) (lf 1044920335097200652) (lf 7584161865) (lf 7584161865))) (node (node (lf 96217938911367) (lf 10201096216) (lf 936825696897597452) (lf 96217938911367)) (node (lf 7010555477762724118670) (lf 6715389547731715719196) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62128917192781) (lf 123157382692916) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926084202545) (lf 1130500274633703462) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 47830836387863) (lf 1144021519279570988) (lf 6494001593950499291158) (lf 47830836387863)) (node (lf 1098981675319459988) (lf 9371909845535072895004) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1549285556453179416) (lf 8265096213702441074752) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 16577896681) (lf 1130517868967493702) (lf 16577896681) (lf 16577896681))) (node (node (lf 855771350710796430) (lf 13691805772) (lf 792724797640802342) (lf 855771350710796430)) (node (lf 4094009373) (lf 123155906297886) (lf 4094009373) (lf 4094009373)) (node (lf 123709958095056) (lf 8855446078252865290324) (lf 123709958095056) (lf 123709958095056)) (node (lf 3440925) (lf 9076464691784659927048) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208302727) (lf 3211625) (lf 6493893502061884063756) (lf 11208302727)) (node (lf 15772000427) (lf 7822239225953552613400) (lf 1099008059235991608) (lf 15772000427)) (node (lf 44535120453701) (lf 963865983540854830) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792429613) (lf 85221681070094) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5436219407) (lf 864776894858919964) (lf 7674638246268285353998) (lf 5436219407)) (node (lf 4362477613) (lf 8264925057125391384604) (lf 4362477613) (lf 4362477613)) (node (lf 16309199059) (lf 9372080995515052818484) (lf 16309199059) (lf 16309199059)) (node (lf 132507192074417) (lf 1130538757541249062) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 118209782161559) (lf 1008905283517022260) (lf 8560226081394077073430) (lf 118209782161559)) (node (lf 135801968418967) (lf 9371720695450234617886) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056415) (lf 14362001480) (lf 2056415) (lf 2056415)) (node (lf 114852675792889672658419772) (lf 114359612211280) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 532509) (lf 17047249022) (lf 8707745999584586399782) (lf 532509)) (node (lf 4362592303) (lf 9372026940224896368670) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 698140414741495816) (lf 1925351) (lf 1925351)) (node (lf 3408169) (lf 8781388844198808289288) (lf 3408169) (lf 3408169)))) (node (node (node (lf 10201669766) (lf 3309941) (lf 9002749775282748817420) (lf 10201669766)) (node (lf 97318390292645) (lf 7822338305145354944536) (lf 9076861041537218084932) (lf 97318390292645)) (node (lf 5436416009) (lf 8265096203806836424750) (lf 5436416009) (lf 5436416009)) (node (lf 139104127393965) (lf 137998641856532) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12013723795) (lf 819744752982736926) (lf 936826796409225230) (lf 12013723795)) (node (lf 1080969475564880044) (lf 8855256896282189807644) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1098999269653364932) (lf 131953610063926) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880243) (lf 1130537658700693552) (lf 16577880243) (lf 16577880243))) (node (node (lf 204821) (lf 918839888039215168) (lf 9002803831672416895012) (lf 204821)) (node (lf 11511056563710617616408) (lf 8264952079822667284510) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 6241755165) (lf 1135039055815114824) (lf 6241755165) (lf 6241755165)) (node (lf 1148555360443547838) (lf 134149009473563) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 3557072901) (lf 1135030264486920288) (lf 1062940780115361830) (lf 3557072901)) (node (lf 12819226783) (lf 7822284272944942678060) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 1130517864806744072) (lf 6778560549) (lf 6778560549)) (node (lf 3473717) (lf 7674638242969750470664) (lf 3473717) (lf 3473717)))))))
set_option maxRecDepth 524288 in
private def p30610 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7cc1134623883e188c2878450a7cb100c2d781c28fb721443ed53e1905e4f8432053e38aba12b29f0c85110c5149620e85fd09d610e2291c5230ab614929efc06d266d4f76276843886d70dac9ee814a8d5b10943564147883e11440a393dda7b220b21b5c6230a2a11421b4c369073a0daa9edc0372751115e2138456a7b321bc3db433f80ce116a19ec33f072a0cf29ebc5830b4a1702990c06d26414f560ac85ad0a414f4e091858f0a054f462ab855107fa1dfa0b7c03700ee004c057416b82de00540b553518e6a4d42345c1f100820822343c68b0bae1a1a9e7c74d0afa02642a2866104f64f3644987eb90f21faa9e5c259055d4e7e0f3939ea793184c10844f789ee15b29e3c087015522a69e388b303aa22a29e3c1d103ca24029e2c1d1278707945ca53c194d64efe0ea8a2ca77b0fe41b153bb81f205a29dcc1d714454ede9c093b583ce4ece0eb8a2ca7034e0454453b18996130c6c4538183a22efa849c0991645419e9c0909320ce039c86f53af83ca2a229d6c08701894eae04380c0a753021c05753a7a7464e969cf8a88a74707ac9d0c1e714d54e7e0f28d34a73b157c1d7538b948607445ac4101833e04042b6411d823a4e2a9cdd39b1536075c51a539b83a2079c5eb42298c7208a29ccc1df14314e5e21285830b0a11229c7c1e7116517266e8938e8b8f17242a885c690230e4440e8810a72b0d549c9c89f100722144015391884a183c224858f09fa4ada9c7d38d1436072c519538d83a2076c559538b8b1e4ada514d38b271a07ac0eb8a28a71b4e2c51981d514d94e2e0e881e703ca2e620dac19d036928561f986a68edb1db40f581e703c22852849c0db019e424a9c4c08701594e1e0d1819d01594e16415887b911221ea9c1c08701854e0606e80e901e6417a9bfc1f504ba00929bec3f308214dee00b85eea6f3189c227c41f089d1f4e3e9887d90de21f29bbc1f30c6a17ba9bac0150036030a448c891107b221441e53739682072c5eb531983da4c64100537187be103a21bc41d086d113620f844ca6df221c414536d8ab215ac257536b834e28623afc74d0ebd4da607080ef01da424a3aec74d0eb94d9e3a683bd0ebd11ce20e85f708e610da05ac5af08061e02058c0b1001602d242ac3fb10a915161e086610ec5070e0cf81c28943169c9b2449d893a151425052c78afa196496353658ea60fdc3c04dd183ce282e0f081d7141535366e88d4d1a921e146a54dd1a6ca37443c48dcea6cb1e343c98dd2a6c72a6c54e879314d91db63b68a1b03be29b23b6c1db03ca2c1a20dc5910ed904ee3a8876b0eda1be430485ee826b04d4006813a8833106c1c9841881030204004807ea6c3017403f535f808e110a9aec4e500460054290851f0c6e116a22ec06b08b94bee3a9872b0efe156c380451b85e64bea22ec4270a3618dc22e535b88021e0a9acc60508814d5e3038646a6ab07cc112535383e618ec112535187fa1df227cc6e10d5513d627a84f90ad94d3e0f9862f0449210e39087468f3b1e74421853e8f071d4c3c1480790de201a9a6c1f304414c4e21281f10092009243fc4dd0ad90006002800126251ece44487b290db221c43647a18f4221fa739ce751ce615b29a5c613009211129a4c851104d4c4e08993130a7d4d1e3169340a68b13b45394091834602429a1c86f108511662138458a683109c22d533f8c6618ec1605337884e4cda99ec60d0d094cee1e58b18a6731d4c11486350c721e0a99bc63b08b54cd631c8226a66707cc11452b98b124ae2998c3d3036504b6096811d00494cbe08d812700494cb612d82c48367163c0d9532b884e1172994c4270c76117298ec19d26394c9e0f9863b04514c6e1e384149103067498d47b590de1ed2433c88110cd2c962c3858916494c4e98987b2a64b1d443b6532391122082990c63b044d4c7e433888110451f9e44787e6a61b0674986531d8b264c6e1e481b4a633209c42887d4a62f14fc98ac8212627222442052bb8b264aea986c59526191df63a9877ca6232084444885ea61f067c0d180c2a61b0f5c0da530b8c961a0a43bc8770da14c263fe888511214c1e12d82c0a60b17842f386a4a60717542eb86a491331f0c44a48779132226c43947a58f4a21da972c3bf25c94c060e58ba2a5ff4b0c44552fd83962eaa97dc3c708214be61d282c8a5ef02940da52f583ea07dc1d752f384b60a5a3ebc7d7110e207a978c39705914b4e3a692d2a5df016c03d800b01854b561ee92d48f7b223c3de47b1a5be103a3d3c7a70f614bb61db83b51829071605f81c4820304040e147fb911e1fea975c429085615b2974c0a704060a62973c65b04f54b962c0865b0ec54b8e18692e184b60f341d752df911a205a96ec3cf25b7048495b52d9879a0c0414b52d783ca077c50b52d5860e0d52969c5810ec121560cf815703851ab630784468d571aac2ef86ac818f031c00980c89037229420787a98f52206a3ccc79910aa174a968c8a10feb21e43fa52cf855e21cc3f7c89b0fdd4b3607c8024a597067c0e252c989ba140a963c6d10ec621d4446c88f11194b1602d80c28f8f226c3e348a391461f3e42987cea587226c44c52c1878a104295fc3cd05254af644c889b10294aee0ce80a925730f4c0da47c38f4e1f0a0d9c19d024606ca95bc19d03654ad632883ab0ad9) (ReplayFast.packedGroup 6 0x6a60cc81a8886b107421a443b883a10ea426c36f25a906f60cd81bc843707bc10d4451883e11420e2c3ff03891dce3a787728ef31d3c3bc47758e9e1dd241cc74d25c91d863a6876088a7107c22947638e9a1d8a3bbc74f0eed207623b88868f8b20743e2480f90a6203a409c85310711e8e40987a28f3f21443cf482f90a220ba41bc879106d1f8e43c87e28f5f21e43d747fd910a1ff23f0c8850fc12036447880c8f37223c3cd4835911e20d2424c89b1091200644d88008ba7216c2e9484b90b2174a2a7c84d0a9d2126424854e901f213c2a7480d9096153a1c8c80d0721202e40783908f37202c1c840078f36001a3cfc79f000d1e8e3d18006a6970674a0b53358c66115a993c0532801215e2368856867f109c19f52d383e24f2295cc05926f1106e3a8841aa33310949af451b87e6146a8c2c42526b145e63179356964b067495c47818b0a2c92081c1a102051c063aa870084cb07d4132477b8ea61dea3bfc7530efd122e3a98780844707cc11144298852122a0d7c19d035d06c60ce81b0836f06740db421183e20842107c1f1041d082e0f8820a841b07c41064443884a110a224c425089119463ab86508ed71d443b547698ea21da23b3c7510ecd0c5e0fb831689cf10ac273420983e208220e0c19f0381071e0cf81c6837f067c0df516987864b4a222c425088911062128440a27301a499a50d380ca503205ac75301693f660369326853710949a54227894e111203fcfd9053601fc9b0422189ba147203fd1392332089c02c916900a6434c7ec829b00ba01fc8c2824d22f20acc064c1f30192055c11051a9829e00928d3c6b10d4944e67ec829b00ba4cdc8d3510f8df21cf214dd1392352015c8cc8fd9234e013c869863b221e089602f81f30566089214ac295072e0a6a9f4c73b0e8d4c5629293150a854f763598640a5c711dc9ee51a980fe4614a118fd9044e018499b510f80fe46141269178910f00cc9ee486f803602aa41fc061105318cc9a04227844e506441491391fb200e402e822702e601da414c177044d1ede305940486d70fe4971422780fe4614a119185044e507c8bc42279fb2017c0f9807f2332186c20f846b06d6443c0c591390a221144416886f0f6e20a431c8227044a0d0415993e9029920a67ec807f233211ac1b5910f031644e4288861b083e11444148887107e1504416886f0f6e46148d4834903ae0532887d10f22d23f6402f942106d54ffe0b6801b01890dae1b591a7a2d2443e03f823b23090dae8cc807f230a11ac887861b083e3f640f9805f27fe44e407b851106d611448d4882d0c72469a9ffcfd900be466403f846b266a4ffaa11c23b22d14fc6318864b0bdd469e43787b727e2469aa0fc24d00fd504e00580c4a66b07cc1b0933486d7107c1b54fd980fe3f641289184a7bb10742fb93dca80f107ca0344fb80da4ca227bc4fb09ed10e620e8438a813186c227422980d207cc1b08228a80f1444228540380ce4caa8d3c0f702ea052a8d2c5192805468e2c58502a32318b422dc42708b501fe03f91a30c5a109c8c8845b80c2116a8c8d191234e45a28c8d1a300fe2226316842700da116a03fc07f23091f6e36f864680ff4664a0494071fb2017c8b4862703de016c869805d2272012c20f91a3068a01fc314862b234a46a415385150fb501fea0494071fb2017c8b4805d22720d148cc862703de016c869804b083e01fc8d184610a2222248c891790c0a191c36f91a5054e1f6aa03d19908da01fa444d40900be501a432c88910c95026a0491988fb7086c3ed8452a81301fc230919108da4c847ec5407846645a2990c03d00f546ae2fe84f10e19220e13885fb092e503a404c89b10120e4203fc07f110601b48b48061234f3f6411c91849107220c03f507787ee105a089c0f702ea13b401981129107466420f804b230a220c02e805f00b644e48b490d3068a189c0bd851108a220b443787b703760532441d1851fb2504c7ec8065280d211e300864b0dae1a123dcc5e70d510dae28a834906d501fe8d1934700fd1ca620e81830e5101fea048fd9234601fc8cc81730f7244e40c5807b006e41dc07380cf22f2434ca069169234e211a3dcc17300ae01ec007803d00724644887941f22d21444317822706821ee2422c1f32641208639d83688a13062c03e45058a0a154c284472989da00cc29f8841108a22244288821110610e42e58728908f46a402c850f108e188a8d3d10f230a1cfc8d585c7234e0cf42dd83271951508601c8076908f20a4443883f0a8216ec8d547b981ee13b40a5853f0f72204c423541fa30a0d143138057083e1444228882d10de1edc0a580f7221e507601c807aa8371cec291541982fe443a223c425088d505e2c781b0a82b0e9415f5409a812468a9ffd1ab27fe46a2a09c23922d15016212804328094ffe311850f1052221c41f93fea813461411c824b22d250248bc5411904213b444488410a85503e3248662a81b0acc9a7540b8bc6179401247db8fb620baa04d34f0566501e06a90d2a80b12ac22254038a2e15b2a00c61f089d4ffe2dd8540a7fb1a949fdc72b0bdd215e0268622904f222442b85d28f431e8441353f9905e1a544288870a7ef006c05953f585421a529f9c64b0d514fc61a08226a7df098c1d753ed835604e29f5c02b0a494fa60dd90d2a7cf)) (q (ReplayFast.packedGroup 6 0x52c626194b0a99b137428f54c9a98a5322a65c21306a553260eb94c71af15316a5e94c503962c5ca63c2f908315316a5e83c728f2168c1f781cb15ee106428d82cb15ae1a4410980bb05621fdc3fa87cf114206f43bb81450f0a2c4c58c94c38b0e525aa60c065004952fe3488876a97b106495d82f92977134c2e354b98986223aa5bc7f5100952d60e88a70a96719dc99254b18cb221de43b8776a95f20d424f54ad87e21042a55c5a910a952a631b8456a6134c2419754a789ba13faa52c39f0525528e09792b6a9431c6c3b5549f8e321daaa4ec589284d526e3938774a9330c1c40454978b4a170aa4ac3b90aee026ca49c10f035152462c185c2a91f4c0ca32548d8c5e088aa45c63708b552264098894a6f3011c9bc548787e24b02a42c0450411520e1f781bd0eea04f43928366a903181c105547f8b122202a3ec589036951ee0358458a8f30fc420a547789da150c9a18033104a45829ddc18b27754c5e0c184ed00664c5c21c54758c0e51ce01d820c835b00fc09c819d035a15b2966c063259951c607d8316a6670194999546f855e1fd4405542d8b4e1dfa278c4f128594b5603292d4a8db20243f2827a8f7317843dc546b8dba191aa34c0410419519e308820aa8cb18a432354638c0a191a957c613255d51862d692caa8bf0024107545d8df60c5a9f6c03f27d90216309804901090cd60228611066a083aa2dc04308854f3e3098049089109963278264a6230acc17e52af8092111a930d311086d48be3028226a3fb011c9e742278086089a8dbc8370a9d430603593468bff17fc21b504b8c5a0cfa7bac4850ca13dce3168646800f001c8258f731eea4304020945ca20b1ba41814f75800e03848254f73a8b64304003904b019a44147b992af04a249827b9c00720963dcc91790d323fa08e49304f73800e412c7ba8f73046a09048fe91b700ca044aa2dc0072096516ca2ed1b7045e47f4120922f04924abc8699105000e0354825545ba4c2001c825824b04a248bc95782872531504ea098078a8a3184410753298aa21482971c3cd25e54ac60a98102a54f00ec02f8112a533181c106527f8ab617028b0c4ed087144ce02e9320896f1c842824007896e430401b8007284247f2003c007245e08cc9304d5f8a22119c22844b7800e039c91741138c5e181c042d3e726aa083c1b5820c80a3184c107402d873e0a5a003d451220a357c899805123fa017c003932100f6020493f803b006e46dc86081ed010a118494c88452652057c8b09261009e0c8c0894007a8a2441495390c1096e01448fe805f264249fc6af9133254e43040169451220a5014958800725324c9c415932309da4b8c21c92af0be218bca2ac6e90c8d4a9e02891fd0297017ca0c40f78c260832003c05123fa017c00394192181001e02891fd108a0d0402f8d5f226651448828085005a4ca403d80810a1600f401d817302be49fc8db9161083a07b402780f7000e052a25bc0d3254d051e143820c80a3014402e807b0076498411691b680a312dc957916128aa357c899817501ee0144a2891050c4e14440dd8146a58f501c288879d8f3a20b2418c03b0411014602892af08d611dc94c927f00c24c82028d451220a014493f84612532018403d8037019e4302089c033083a03dc963811280a3516c95386e928a2441402881ef1abe44cc01e86052642089c323806100ba430430b929922c20214016841f01ee14443d1883108a5516e23e846728aa4abaa29c05f00ed357e01c8d5f22c201742844d5f827a00e4a2891050376514c95394592532148c2888d5f255e1ba4a1091fd24c20da41a28b892802135a6afd4592532144409e852308d6357aa2cc03928af018403d5455a3224a62a29d45101ba4412064c2b301911ed63da8824a8a3016c03d803b236e4984123822d255e434c8fe47b58f6a069c08a544f82420f3c2c992b6896f08ec93044b18962155425b5333857a18d499952d5857a4b5289dc511227551362fb943d2719501e02b9406a33f1c442f74283850619348cf544b8fd6202aa24c30d066d511e31c9354a88b098c2f75443878a0ce2a20c85f0c8150fe9f0844ea33f02241325137a33e44daa1ed3110c8150ee1fa8416a873156c2804473892211ca2a0c6230a1e1502a1bc5870ecd50d62f986c50c815046a08881ca867160c2805431880650be2d792caa71b00c49c6542d8bfa10e2a15c03d28531814222542787924adaa12c3f5037d44ee287913a8a8320b49a18540a84731cc0a28c48a843017c03d541f8626040aa0cc03700f54b9e973918722ce08dc8b954178b1614042b184aea81b15742e0540580be4b928cfc5110a26467aa00c5a903814f3e27e86aca793018422c489b80c2226a75ac48701213ace7598eb50ad9001e9ec8006a71b124c23946f98e961be43a453798c1611120e7c1cf161d4d8602e807aa6bf0fec9acc5a925954d5e2c481b0a6730374074905aa5ef156c28152e7a5ce45ec119916aa5cf08ec1269164a5cb0ad496ac63526a94b1e3da8006a56b072c58a489b8c5a4caa064c0630191051e02b8146911f1d34963488787824f3a442c1f32671220e3ab92b490f30f049734227884a089a42dc03700ed216602d80768fb718a43ed48538d72220a428c1e7271915163a68544909f164c97b47658e9a1d92100c1ed0401) (ReplayFast.packedGroup 6 0xeac14b8938aabf389c70c8e21053e09bc49149398342068caaf492f92720e641d582970342068c497826f04e23884aafc20d03e2176c012492f87320eac14b955e925b06840d1892d125e0092ab0d561092a124471955619c76125c793555f8342068c498893392660092aadc42512620092aacd559045609046f455599d4a08d46f15555aaaa090c11b8ea4aaab3adc1158ed092730e641d582970342068c7218939004a07c475c826d126124e61cc83ab052e24e476a955504563ae249cc56b034215640d181f3004a10942ed84b51272390caac820d1d7155662128f2f0bb618d4136892f09263d54121946b1ec524e62ac856b084a12d4aac826f125e556c49c955d848638fa49cc5590ad6109425a826f125e556c71984911c761b7449c86cb1ca1556e1378425092e125479382431e561b7449c86cb1e7555662ed84252ab209c44978497041a3ac2492c39907560a5c71581a1034624940f980250486176caacc20d1c41249671582371c4d248e0d081a3124a248c012555784de3882aaac5db04191e76287879d0c452aa60f58aa8aa7f0f5c2ca953f264a1c44aa844b783ea07cc15f4131826212daaa9d30d007e355aaa8c66f0cce17ba0b3c3fb0b5a059c0e1554f87f6055c0df554d8b5a05640e0554b8b5a05640e1427d8ac61574290427984fa0e1413c4aa983c2075c554554989ae12c2aa3d20708f23fe2aa2c58f0e3254fa6abc5951aad550e090833caa831654a9fc3d70ed554f67ee91ad047a45b2a9dc6090d0654e62f38722aa0f1654a83552f8c2208426b2c5951ac90b1e39985ab0efd0b0e163839f05854d2e091934aa9df0f3ca9754b58d3e4af2980c7a906f2103a95ec40109153abe2c492dc9acb04846abc3d7256d2e8e1eb930d0952106a2a2c40f257a1dd20e7c1cf29de2e8a0e7c1cf07921512630c3f72a4921d640087f8869b161c99241cf8a8a21d45d194b5069a073c2c492b7022e047ca3f8419082a525c2e3947907e60bf426680af002601ec405c1710329073e0e783c90832202c0eb8c1090173184049880b035d3186165880b256e16542c981d71af235ec6ab82f707821984630947907d6096405d8ced04f6084c3f287ef0551202e08f81210412075c1658d7919520bdc1dc81fb18c251e412c8ced060e084c1b88eaf1015317e31c8222910f09641688886869b2e8c1a68c5e99d30fcc17e4c5f83ae35821a6c6b1069a311ea6d85c717cb1614269434d9ace0d341f8950f0a891e061e59478869b2e8c1f78875296a2f941a681cb05d22bdc1e481b30b1251fc95b8ce90126048464483b90f0233c45fa8653082a0fcc62382590d2202eca8582af0fde1f923c0c3b90cb61e142bc876311261fac0fd827c869b2e8c1a68691039631746538b0e8a8b4c04587434d90ea2e8c5f2834d0a8a1e043c281cb29c6359462f8bf4a9c71624a71552187e64cee1e5841498bf1ac4a5d85c709524c345874bf587964c923c0cbe51626168c1f781cb01ba21dc329865b0cba1e045fa83c926752fd69928d6496270b2c20c45458396228c2d183ef0a8a22743e48779037a1c9409e8b130b4a2fd22a2c88d18be16942e1856f0b1216142c38b19161a1e142a24c5f91462c4e62f8b13194f0f24a90434d9746168c1f7874f10ea52d45f2819b05a60964a9c953b11460abc3f887f70fea072c3e788a1162606f43bc83c90b124adc1a681210f360ee4653553b81762e8aa9cc25905a602ec2d285a307de0abc3fb87f50f9e22840de8779027a1c945fac5c30aa614825f2c1cb15860f242c49537182e51e420a8bf507e62f9405d86911146525c60748a38b460fbc39388a2aa6f1624a6d553580ca4d32a99c3ef0b461ddaa98c7fd065954be09081aeaa5b1964a95c4bf10ed5256306820c8f8b0efca4a87070f8a225ca8455298afa1d8aa93c25928d954961e28414914705143bc88a30379548e40487e504ed54861f98414aa3f1834105551d8e6a1dfa6bec21310170f9c0cd83911016200c3fa8d7caa37200c1c854b5a96a2e8aa8cc2130551545e1e49478aa2b542444c81a8aa27160ca4b5511820a06baa87c3c9082953f632d83c110720254a7e550d87e60bdc20b550b84b20b4c13d55098cc215f43b2550787ae4c92a82c57d0a89540e1eb81b2a9ef0ed4a7b8817081e0e341c5950184f60cbca7fc7fd0fd153de3f387fb29ed53f69e6827ca9f7133c03f54f98d3e4d42a7bc27b071e0cba339c21d277919a633986690bdd53d61f18774a95f0de49b84b15877a1c1c3b04875962a2e8a2a4c8770da21524a578874a9e70f1ca688418a9e31a44447507785f241da58acb1529df075468d54d587aa5352a76c37905da103aa75c6910eed53a6186833aa9cf157425954e58f621d82a71c5871631538620792df0ec5537ea448498a9bb04a428154d98b125362a6dc5a70b85536659292b7007e027408b8024a6130ef49848760a9af200c3e554d58b0e52caa69c60f0889532631a8222a98b138408154bd845e471297ec88d0ec135f61a881bb05512c561e38b1516370fdc20a4b15962a35f497e94bd163535f66be92b587ee4c6a6bec1d71af92c561e394c52992146c20c8b1529a2073e0e792b4a9a34c342ca828d26492c560eb8d7b0f0a2c52a67c12106752c562d183ef0396075c58a8c611af64aec34882dd1aae))) (q (q (ReplayFast.packedGroup 6 0x68c136860d0076083c727802527ce521c0ce819f11d2243c0e6898684db248c4168945126609b40f9898d07560e64148856b0ab212bc60c89390926389a49ccf2b04863ac2136c267127209b40758e27aaba3882499c94507560e840d1819f0c5e24cc9aa426d9c7609b403f4e0d807206424c6c1a10346109401e8024928b25144918e0d131a03ac4914e0d9c4e08ac7104945931a20b449183ab03420e840d181f10076009498782bf01d6389c70c829f12892636766892304663c3249cc03b127120b6491882d131a3bcc6fe498d931a248c0758dd49c131c443b54c7d8e221c024c6c82d1de6248a416ce7b131a20b449188d707560e6430086e31c1a0a4477586471c12068c0d0931307560e84317862d0c56393c6f482c1008a0a846ed8e111bf237d42b085590ace147428084ed0a1e31f2706ce0d1dd74c3c77589229c3b09041258eac9c1b20b46ea88d70dc618044918e0d0d06177c1d583a11c3a4c3c16293549c3b0eac1d082c12ab63872706ccc707320e9ca4089390e36011419d4cc79bc608fc6f8482d91ae192c36c882d1c1a331a75ec46d08f23c8a70ad51d0d49383630086830c520e642b083a10ab21a943b5873f0efd331e73d898d924638041258f10905b39ec491882d131a038c71f49f38c521a924c6c62911ae192c36c856107423b9c31488d70c961b641cc83ab052218340d181a1262615641d38567033e1cfc27f898d041e0cec75e86a5032a1ccc39a8170931b18a40f8801127f920b64918e7b11ae192c36c839907560a443068efb0346068498981f10ab2159c6fa8e010c524d1c41680250bde01141018ddb0a0213b44c68f011bd126366fc819d0ac2159c9f392d50e5e3764708851d00a6143c3ce8cc702122cd2416d3471bf218a40d181a1262637d430686d907320e842ac856700223c046f493e7041e4b5418c8dd91be2014c416873f1c2a104c27f8e0d081213ac4c6482d9be20d046fc81a10ac20e841d38567033e384428e83670a1e188c0b489f3105a05cc176880706fd3c061198df09df7068c0d0931310523beca328e009df73bec23294651e813beea328f2a9de703c40718e3a9dd7035c0718e189dcf1dfc3524e7b9246093c73d4ebd8342067402281329cf709346f8492392463bcc7718e7b04a237b273dc9231de6235c49684771cf611dc23e8ee71dde3a063058e509cf700f47734e51894a1112491ce2b0ad606842ac81a31246394401284251dce39ec77784af09263bbc2b085591e0a16fc2db89c29cf7248c72788d70c0238da728c1f31d7a07c4754822d1dc5393e0d081a32815248e71589231bda4c3c0668e5a9c671dc46ae4923924638cc46b4e4b8bbe1a22719cee7007600e473d839907560a44715819d0ab2159c27685011c9e3bbc9b684931c9638ca727c6010ac2159c37186470c5a18ac7758f010a3a11846b4c50f1ad138de37186469247235c1d5839900920a4401e8ded008e15642b389230dc612948c286870e32140a491ceef08fe24b246bc8d7124638dc773803d1bda012475482451dc538de4918e2b1dee235c2b5819d0ab2159c2168497096a38dc1398ea9008a39ec28084ed1c97025458f4e378ab215ac21684b5124638ac77b849711ae0e641d582971c6603846f64e33833a2b1401c81a71cf5306e98c84369247248c72180d118134c3c737493f9586025c604492d833e073a491c8d707320eac14b8923127e38cc2ac803d007215ac25a8c1b04e2392c24b892d1c6e20a47404e4b807a24bc72580eb1e4d392e1218f2b1c8f1b742694e378ad615642168461096a3022719c8d7124624fc1cc83ab052e306c9878e1d81a23762496c19d1259306e2b585591baa00f401d8039096a555c71082431c7e38dcab08e1d1c6615642b3850109da306a71bce1d1c6615642b386dd268e38dc72885010d9611842768d6c927f038c1258e2e927721ac9a484369247068c0cf83ab0742248c499c0c3058924be4978049007a378a497cdf500763ac2492c82f10e1248e4918925125e378caac824f26aa18bc75b492f924a248caac824104864d543178e00924b248c4928e21048608ac71f934f1c4d24962ac856b11ae00f425a839907560a5c4919557007a24bc4928eb0925f00f4121822b1832125c795934f1d8924b60d38ac4924715642b581a303424c4c25a88d700760e641d582971246375411a8e2726aa18bc1278e3e924709c44918925892e3062491cdf5046a3b149aa862f049e3caa46bc39907560a5c49c892f07320eac14b81a10ac20e842ac81a31df6557caab892d12460b040f980251266235c72389251c7e39442459325127e24ec3b8875b1c9e1cfc72548d7833a025c46b4933aaae067446b80971c85248eaab89230346067c06581a10346558c0f98932aaaf5594aab8e42aabf3bec497839907560a5c2b581a1074215640d184b5084a00940f982c12ab6558c49195652abe390aab2c26d04e23ae2ab1d56305460a7c76c55638ad615842ac85671cae0a84739555b8346067c0654efb925e0e641d582970ad606841d085590346067c77b8e2b1df63aa4ab28273096a109401281f305823af449182a70196396a497c39907560a5c2b581a10ab2068c4978ef71c56558c75482732aca556c25a55659d5209cc0d081a3125a125c7738425004a177422255638732) (ReplayFast.packedGroup 6 0x12407b434d87960d32717c04925a538ae1fb936527e21dfa710c3f52a9538762d485c28f6f0a6c3db82909c3306d4aa980ae825b4adc0da8087025938561f787749c23167ca4d4e058b4e0ff43bf4e018b0a16fe26685be9bf31c842814df587a653622a5c69f01690d2e96187770ee6152c1a58808998f073c2018cc69be30f8c34882db10ed37b62d784030efd37a639094dc9bc7055c1fd83629bbf1c6c3b44ddb879637561fa8414998f4b2c0e74c4985820b1404394c08cff19fc20d499b88021a7c3be49398e2a17ba1c5c73127f50d6620185af016a1dfc34d93fa86af0d641c5835687130e241c3854e925f00fc0d593f727d903ee07d945c925b17dca1e93ea91af17cc9ee482d80ba03e40c5816c810b017c31c80848f6b433486b822f1f39159e00493408ac31ccca5445598812266a1d3c34f18910e8600c937a851f06049a241a3894a0a6a013c46f004e068c470826d80820a3a0d1c1a304da331c6f6426d84da3874754426d848a0904771402788de068c013856b1bc60e9c136868d0ad60a2446b80090dca0eac1d0930f1c410e9e2b581a31bc61cfc46b80450f6909b63728561074209b432586291dcd09b62b5826d1db208e478c426d8ad6068c1d08559074e159c6f4826d1bbe20b46ed81751be2378c1b18193045a0d1446b8625125e14042768a5e905b068c416426d834609b4416cde30e53011446b426d834609b46f186258092235a136c1a31bb637d413687b51bc6235c004873f1be237a40d083a1074e067c1b28e1102e20d1c312850b0e511ed60d18399074e378c19d8289290109b60d18461121e37e2013c46f0346009c3da826d1c091ed66f8882d1c01009e0d1892d03f2183446b8289008a0104013820b063224e437393111c2a24bc6f88ddb1baa38040c1881d09da1ed270ace151c32033471f4e1984a203347174939925a386449c492d925a38046f4823b1be1385673582511cbd378e70a8de31bd208b46f8498d8f4246aa496c92d1319385670a824504723a9270acec1045e3ab2702cf1104923ab2136c25104d92636788823d1d8124b612882391da120b612382511bc509b670082451d6d068e0cf826d039e068c2b581f300be263499b882c8ad71b9431789328347067c0e781a304da24b470a8e2b121e15ac764846708c23b3416f8ec48ad71584136892d03463854715890f033e073c2b585590ace08b4759846708c201fc16f8eb08347068c0cf8e05258a397a702c26d033a068c0678e2f006e0a34055426d84da016c7028ee301b6397a702c26d00be016c0048e3b11c2037406d8e051ddd38ee72b82331cb50a3e306828f041909b6a0c826c9c573adc1168ed09c2b3854123823b1d49385675682311d8138162549386922b23b40e5891499f714441a78cfa98130a9ca118b68925b00ec46b490f8dca18047b948e98c621aa246bc289292911be237892d11ae39bc033805b121d235e46b8f2f11d23d5471580cf1c85243e7a2846d1c09235e0cf81cf11ae11e470248d788de01842308f4488f71ba4269446f91ae3d8c2378f2f08ee24b2237c46f1c0a11ec03d446f981211bc0668e4288f7068c0d093131d72235c7b1803d04923812237c8d71ec623a47aa819f1c563cbc23780371c0a11ec0e7446f91ae3d8c2378f45084e06840d1890f004a3b540f88e1488df235c7b1819f08de073a715c0431c5511be4748f5508de118c7028f2f006e38ae25393869c4f0eac1cc819d034602b405880410525235e4748f5511ae38149a38f45033e11b40e74e2185920bf246bc56b0ab2506446b86e9264212d426948e991d203747374e1584623ae2487c1a1034607cc036802491d323a475c930f00b638140328e2091d3385472184b90ad606842ac81a3008223a4989890e91d3385472188e91cde389c06f8ef69c4f01040ce81a31c4d23a670a8e43008206740d188e91dee389e14380aa91d3016c70288e9046a3b52487c4ad270d23a670a8e43097223a402f8e05121e0a1c77b824b1e29243e020856b033a15640d180b301ee12b2474c1a3034207c470a8e43008200942b584b9033e243c0ce88e90ab24c4c25680b3050e176c727820f27ce0734a4389869c2b38540728e049c330acc70c4e21845e3b5270ac0d31c2a39ba70cc1a3033e01940654e1580b64c3a6fec58107861d8a6ecc90b130607644e64b8980da4d4a4a2c7eb103124e649c8945019a034c6fe49459baa036471d49399bb238640728e669267180432349238e661472482cb8901763132470c26d11c238ac07080cf1bda016c72d48e181da039c06d8dd500b63862416c8e108ee20b2470cf2308d63caa416c4611e810b7e305803d1ca109b61368923126620b4470803b05be248c1218e2101ce248a470c26d124606840ce81a3033e00942ed82eb127223840e589049273393c1cc83a1258252b410793e72aa924ce0f881f32aa90b7e1368e3f12464c3c0688e6a84db09b4416892311ae0eac1cc83a10c021b8c32386290c5e393c160803b2ab60a44ab183ab07420b045f3839907420b8c16f841718b109b646b894504da18d44998e151ea224e49f34e159266248c1268f0c9267248c0758932927318d4325856107421b5c70a49339246251413692d501be3862136c26d1c76248c0d1819f01a2030c733426d905a25140f988d70342)) (q (ReplayFast.packedGroup 6 0x3582aebc3cf2b9d55ceab980bf00ba06faaeac5512ba74b2cae8d3db032d56deadb803b066d573e090946929dd522624e94892a09539ea738ce306ee29b2766cecd1b354ec69d88db0ab9b08ec7fb55cb9c1e1d6c70355c9911645a2ae3c6611b355716130809f1d6909ae135875eab87181c301833c9dab3b5460082e91a91569632d95a4ab83353490a55bf8c121a0a8bdc64322f556f64ca8789140156ee0fa81f3058156e61e082e90cb621e4a6bd3cd0ebd0d46a6b8350896f030c25b55b7866e569c10655b58c1a1a0a9f7c7270ef14ef6186871f0e2a3aca15cc75727dd059615c93bc82c305940b08024ab670b1415f863527cd21fe2c5887eab63100c9a255af80120312132c08d04c956b60058ef2827716540ce95070276192c05a55ab8b22106c335813aa127025484955a9813219742bb8548938706749758593138551a6ad39469066d569e19b8611067556961e0827b2b3b4f343b24ec5861a3b12791cf232b3a315aad1c7030eca15e43908c7e808b0ce43068044ab4302643308278ab3f39bc1ce95248a9b0964727449f84f651b43f6854d1026127aacec2d905a230021a5c3ed0fde0d2aacdc25904e956661f68691055d565e1fa92caab2b162c2564e4f8782393c9e68eacab270f941f68d12ab230fd496051c5848e4712a08d41106cd563e7f38fcf048e3fbaa5ec5650aae1402930c49724c145ee31c87428a93130c16e83ed0d2215228b2c2eb05de35227f2cfe522f652f48004fe59fca08f4124916490c3219c430558d850e0cda339c15b0ce504ee3a88ded016a16bc318813aab170bac16b8c56a94b52942095589a00e473411791809fcb3f441188fe4ab0f18d43535585879a1c6c6ef82890671560e2ae809d012156061198fe8aaff190c3a4557d89c61cb438a8310aaf71cfc0c5833aaaf301c41bb900ca1c70c341b14fa9a00e016c8714fa79f4e3ea2abbd005200e1d6c80155758386018c965412b879a04ac05181aeaae701dc42d8039035d55c644592c31c214eb69d681beaadf16b49a2556daad637cc1268e02aad737bc77282511de955a67728ebf047237baab3c03f052955967908f6d048e3aeaa08c6392821558e02d807b00160302ab0c05b2759557e3ad90149f4f3e9c3ad8fa4aabb476c7fb824522e1556e02e816caab300340b6555780be511a988c5af2621555602f93e6a6a702749a94f4588023d12a94c7351bd954762759242aa1301c480c54eb8b3e39ea7eccc5f1fb24d340348522a9cf0df41ba8a62a8cb519468854dd8e3655029fec7ed097a4ff2a6cc3d12929534633b8ddea99f0e749a254c182b20642a51c72102520cf249cd3dd12720cf27a2c6a30d423d1234bc65d1b390d6605a869706b104ee975813a910b100c2d78884a9370e7c14c54958cea106aa32c2131905518e20185af26f5045602d8063031d04463928744800704540018110a88b0dd44b6542f879a0ffca7792db013a028c2a88557038a068401254238aa2539a94cc2f5253150460329354a8171d5c12f83aea7ff0f34102871f06714ff6217881309394b861e7944f29de4b6c2a8856f0ec21c0c7379543073a4b821a5c34b05554fee3c48db4a35305548d453f780b601ea9f8c65b04b209da9f5c21321b14f76102871f06794eee0a794c4a6c3065c9b08190a75713749e952e1a59601049d441a183420c3c970435b85520e3c1ad4f9d817e3e729c3c203024a0cf29bdd34529dd4db61019388a6cb4eac00493a8a6a7028c0125345a596021c7795337a41e48543ad9210a63f16bc42a5311875e4b2c987c08d1de54b4e98f8662a58b03dc282529993361cc434f93510802096c79751ab87be0f845b74f41890e3bca442c88500ca50ba766ceb9183e3b347a0516180d24d52775cded0e6a3baa86bc3a5072e0eac79550cd874a0e5c19c4f9d817a0092380c11900490c461888700931b2634278404586720cec022820c9ee727e44fd85ee9ec7196c60f4f558e061c843b091690af22cda7a8cbd71d722eca4b7c37512dd3d161e692e125ea0c442f74f419b2254146184f2f85823c541624f11a56e3c440da4f2ba5ea51141d74f2787c20f745c54f2385b20b945f44f1980824a62782c3df1e093c5603293e69e2300fc0574f0d836a4adc01f93a89e0b0f746274f01875e4bd477dc25f0bdd3bde63a80bb177d3bce0e192cb00c60312777c04308913bae2d784031bda070c965873300c64ffa773c01b02d91bf637e85ee9dc7017c9a64ed989aa4ec49154ed585e20b9461b4ed19bda23a405a47838b5e100c3c14ecd8af2196c3b14ec98d4617ba096c58f02593ab63308eac81530f4c05482969d8b0fec1d74ec184be19420a3c041028d390e1e78e429d731964a944eb782521412759c5ef1d62087e10f83649d631cbc39c85ee9d5b026413d4ea9879e4ada34cc6990d3a17ba6f8c78d1be124b6240892c851f11e41474ea588ee504273dc3ed29d5235e30c88d69cdf0f3ca674e6b87aa5342733c60528a9357e02b8d5e806700cc8b04e158b463852708c3e91c21377e1e88dde9cbf0184a0c45ff806a17fa58ac5791629396e31694629caf11e49f544f1806613c2728c05d2775393e1e095089c87163ca514e3f87ea4d6271dc6b90c3e0a8c3248694909f067442741c5833e0712199c3c9036503ee19980fa81ef) (ReplayFast.packedGroup 6 0x4bfc97047f787c633f46d48c390f9f206c70842b18f7a044476a87792a9e215405e85511a6a077c59692dd13a21f3c1ca82b11e211f3e6f195c106f232fa158c1f705611ef60888ed51a9a0bfc7b1477982224e921a5c3b706de2c5496f937085630e54189884f1f3904461a5851b078e36c420c841505960f6c1fa83f102222f646888c8328ca168c05d869111460ab46e487f70fea1f3c4508fd9037a1de409e87250692148c3a4904b21b104461e3841507e20fd41ed839d08320b2c28d88390562044495d8e150f7a310c540c1212b1a53ba3dec7850d22084c3de8b7f15022eca70ac7851916313c67b8a81a9de15f432c80930a9104463c28ccf29fa1a44109948302221ef605d953325a20ab2088c6910f0a2acc1e1858115023d5419d81050f7a04443b947bd913a22843de87f50352033c1564a818d22222c44992c30fde1e943b982ad0e4a0374369863d0e910ac628d841905960f1c20a83db07ea0fc441c8785077a2a0495d83331c2a0c1c1b882b118fe31b42bc87070cb24c249318105051a06ba70ac785189e579c67b4a81999e53f41b882b184260ac241cc78514921724b35869104264aec158837714662a042d194b085631e1415894c923b50d2e41c841906962f640e58b430ebf0f24674434b88320b2c41c93811b621e141a58b5903960fbc2d18acd07920ccc20a8c3107e62fa434880bb1cf62274450888d0fea2c541578bf1070a513ca5c8ecc869720e49c08db11c2a1d7c1a583f32a4a10545bf83c926cd0d2e32d83c10f0a106416595fb07920ccc20a839d2b520d2c621812129de567c19b80932b4607e4b3355a99916313c682944f2b5233daafdc3c10f0a333c1a594fd95fa072c5c5475f9c2a36c432d878508320b2c18c82fd07e610541e481fb0ebe53f41b88afc9c2b20e41f894792a4a0f2470a948396fe4d9e0e58aee9c2b51e41e4839507e236c43c28419059620e40fd94fd1566168c3c2865b2c0a09e407480cf26ce3854afd9482a6cf2274450888d0f4a4d9c36a87030c7a1d2ab33d3cd04f1333e5b781cb15bd20e66d983f5082a0f24b3393812a4a38846d887852cda322c6678bf110722bbab36cdb107ea599ca928c270f0a196c67e81fb06e21d7a41cd5711071599e9c0947908320e546f182fca703599c9c04a5596fe074452a4a4996de0744524566b971607445315667acce59a61e48dd4accf2cb40ed8a8890e729540ed8aee86971a443a7865b04b20d2c3f288732a1603a436856659486076c5665663953a076c5a1566195be076c524565f95fa076c531565d82ba596e02d8194902300dc0c6431d8332204418e81a8acb3539c90a5607878e51e2849c1fb186d141ea33951f0d1638bca428506841707ec8c09607041619ec8494ce999d210523afd2632a3e4632134c3b904d20c9418d875eacaf519ca8f87689bc7378c159954eacab0f2ca5656538796527ab28c3b3065d3d8e3559619246530e6b108cbe8d2f3d8c34b8c38ac9f02940d8564d87660ed45f8564baaa63e72b24c1570321591e14682feac8b0edca5c5643876e1d8a271c72d09c61472b20d00108d63ff2b1fc72d0e6e19a27a0c55d1e8158f63e4963b84b20ee43cd5639879250ea054c679015158de3838bc8ac6b0ef43b2563386e60cba2d8c5b10ad958c66ab9553026d58be05181b6ab8f196c1e0888d27e2151c3b1449f860e127a9f8c25907821d343f3879b06364fc26cecf631b3a30e432e8dce9ec7571c32c8f62ab8f571c61b467f87aa19fa704c3d51c1112de00e8017096d008e4ff802307aa0ebab16c20f052958ae2c584d709654e569ca8d10ac5318343405627803a005c060562580360054062562386e60d52a4cc3e5293158861b78cfcac3f0c541b2432d860e0cb2b01c7891b654fbe3a4910fa21e1d2a2f5c5e50bd21a92011c5eb00460c5a0a6c01b015905262cf93ee800b05340028148a2d3580c8b4561d877a3ae2b0dc73b0e9156f6ade89fca6370fd498d549f8b1a527ab0ccc750d2236c2b0bc31306cd585633a8766aa6319ec1c54391aa620e4233dc5910cf5584e1cb95deac231c643a242b7816a0adca18560f8ca62fd233dc67b233f1c5c3b3441b8b22106c3b5866b0cf6467aa25c62d0bdd4fb638c8766863b0c8c18e944b04e921be01f886f27d920461dc8810ac1b564c62783e919094e5667187931a1d0aee62b87931901099615d826490231eec3e088090fd61e8e1c7831b04e904361f48727272a3842083c107021a1e8a3afc811112e1d7aa08d54f02ae50446f1560b85260104b04c607041d581e84e868b230157ee3e48725111a57ec9b356058fca1fac96188931c2a4d9cb01c7252bf5580601d820e85631e143489264855b0ac41c682ac90431cec0af88211712148aaffc607052957f677b80c721b957ee3818744abf3135c03f55f78e3a1c4c76455f5a41e1b0c90655f38e3a1d2aaf8c793242901460248050abdf18043a555ed80b60312af5d5eb19160de467155eb86e20dd464c55e9801a005403b55e7898653c2af2c29705260104a284883803a003c056470f91060e82385c3d10829172e38785cb0e153b263508ec8aab35774aac80aeabc70ed413d55e1801204caaefc2c5058201949c155dd8026002405755db808a1da2ab9c3ff2ae5141e2c584b50ac6141aaeccdb10992)))) (q (q (q (ReplayFast.packedGroup 6 0x39ac15d87f322ca05f469a81d507663c9c5ec87b11ea11a5e4b7817d0fe6081c51481110ea605340ce82b707a64bd439a93d10d2e4adc08b893292df0adc0a683d302fa1fcc514820702221d4c0ce92f50602096c1d7831312670f4c39a93d1132e4d4c0da46978fe645940be80c71dee1a5a15bc7f322ca05f40a68111060636c44b783d7145227e44fd81fb126657ac15b881b041245ca499c735126527fe0fd8c9893f730040ea8b5893f332640ea8b7e93871fcc8b2817d2bf925be0a689170fe60c0c8b2896e932f056c10e8368926724cc4b7cd35197e309c1bc8f629267519ca408742922f1a2ca4281ae91df18043048742908f163c0da47f38222053437dc3c91635007eb13801f0bdd1a5e26b95d921bd0aee3278d3503aa0aea327cd4903aa2f5a1abc0ff075d0aee3c98bd8840f245c0ea899682fb04443a9814d0b5e02d4346813b040e58e48b286fb0806070ca18819d02fa0aec1e7812129de4bd404391a9006e065a15dc1112a520534103963922ca0aecaf592148577053408887531bda02d420194310b5e1a3409d82072c72459437d817d0386053c07f864f07a654a409e80b70e4a0aec3508357103623a44b789fd0f2627e21abc2b70d0e366c9d884d51b9e30dc330922885774e548b2869705760ab43f988032bd60d5a15dc2bb19051a5e9ca946504260aea327c19d25ea0ebc32788ef04c905f60888403058e54a40a685af0276081cb1c9165038655d41af884701f2539cb2c8ff9223205f49b1413b880606743a983d725ea04ea15bc6870d2e13549d89228840f044410382b691df23a4476c0a3023e06ba37dc9c313fe27ec4cb964513fe27ec3c9899686bf100ca9482c702d903fe1af80fe840f59a40a6c111029a1bec3b687bd11de23b476691650b5e215405a9431266637b43188403038655d4395893300163bcc1038ec89267053c31891a91f3a23a49bf808727e6175c96c962c840f081c7aa8fe51266559c0cb4f55840e00dc14a86092bdd3b569b48f8f01ce3ffa766c6fb0f7a0adc0884dc9864644ba476c8ed03be2652477c8ef03be265a37dc14d256a044233ec707021e3ef225bc00b2b5d008e25b825b0eb21d4c14982910ca619f433695df004e1a8c1d780230bde1bfc37d877f0aa21daa5a0c00b0012030a439c0732c81211eaf4955a8dfb00ec03b464ba5d61bf42b6401f8742007c06042b7856e0c02157d0d9219e08c4874420b8cfa1c5c3b4414d855e04443de8ecd0eda16bc42a8403016a21cc76a814d108e082c1e88ddf1b92192c99e420b96823d54af5951f290257d410548478f7a50c405a876d0b5e2154999840303862d0485183d10e36377c19e8dc90316211c7f250a39eaa57ac7b1c1fb22e523a67ce88e89eab2bbc0ef8c989d9b0adc17f4dc9833e1d4c97a95aa8cd719aca9840ff81fe1fda0a6c2af0f7a0abc6a58111029a0abc2d7885510e60c0c76a8dc9160e3b34af84dc983be34d26a5cb4303be352a5a0cc0103be2b324b7c997132a3e72439cd4903be2d023fbc6ff062d0abe15787f716590abe08882af08311fde0e58bbe855f0adc17e414d8eda17240889663029a06b615b8418829b0534b32811107ee16bc0e1813d286202dcb3082fd035a105c1e28872835b0ba41e0874d016a1a346f6872504b254a4b2f830707ca51bc15781990fe6286c4019622829b2d040ed8a9a822336d408881ad1b92053433f8e6b1b620bc43c68ed8829b04446e4930d012625bc6ab81052a0e194caa087031aca06b40ea814d1daa36c43c68f550fee2d645bf837929ed1fde6b283d7033a1d441ff92f52a96274461386c9076a1fda7aac2ff0f1a3d8a6e4cf55035925be9d781ac82930fa439381492726532a3bcd49f2c61095e1dd82568d93355c08b964b2a9d095e2bd9492835b34d40a6c11107961de44b794792612146cb068dc929e6146c66782dd0d220f2ca3c94fd267610641ce95852906084c1b88307029a06b414686c901c2033c15687f30fc2200c12b94cb0c7a1c943a446c9a10e532485141ada4ba53248eb414da6760e7420c9585073e0f2ca4f851b0cfe51e43a8865317ea1da42a985510aaa05349b391db0d9206b29b3d34d1dc601a40c641ad89b2474a0a6c335053206b401f814ca6130444970d52125570bf420c4e158332066c5594dc99bb604424b7c77912de044252ac2fd082d292617e963892df0f2c3a78419082a0b2c1ed83f507e20fcc52485c92cd65504a838e6b1aae4c34381865327160414049896f0e3629524b7c259060e0ee4a36950b03361fa451987fd2c651de608883cb0e9e1de4a3c8d0f07d20f2ca3c8d0f0832105416583f507e64dcc5eb8c812a0e39ac9868d650336194c61b809319aa09641dc830728d91de61e58dd527350ac6a7f8278822336cc08888391b91044615887791b6204446a6819f1c2a096c1ff954b1b920edc1788f5507a64aec9d884d51ec2495c97a83af255625bca1787f6a557067c1ff8f6125ea553c42a83130aa24adc08f89d11f393d560ef8b2c9d9b0dd457e4e15856204446a686ab2c3237240ef8b2d25764ec426a92aa9b93044469a42b182220ac461ccd35107307545df481b8b26047cb2747bd8f7a077c0ea8ab28f7b2c1c0e58b988563044476a87791a9a1ef41ff954b056234d40ef83b7165a33f46d487f71c22) (ReplayFast.packedGroup 6 0x14149be8cd52a42020401c950f299650848fc92ad09b242848d955219956335426384d7207553fe39f86070c8a180430286bd195617643158ccb29ee53f429c8a56a9fb4eeca5d54f78c8a1af4655853519a952e660993498a6a30ca956d187283116de2db807ea4a30f148978412a3f316ec8dc4d9ba47e366c93150a1a4ba47bc6cdd251214216dc2498d9aa3df5294116832523de16dc66a514d832a44e47eed14d1fba40441168ff0a29b4534122823922d945368c4822f23ad2d56125824522f91af630286010c0e1cfc5aa914d2926020420c873f0c0e18043028b55229a524c9c9862b0bae19148fc85d928ca46cc3c886bd07e60bcc9dd80228d7b0bf49c084d70d791f5601a822d29ee480c3ea84eb23ff4d2421d4b558c5617642eb864523f21cfc2f886070c0218148ff865b16aa4e0424687f329721e4426292aca9ef080411683252405539e9b991eb045a4932a5cc62b0e7e17c42ec86070c8a180430291f90bae47fc5aa9395878e303a617c6050c0e465c921822d048a478ca329028981f37540e74b558cb64eec3f98b55272a303c2948c0d066607845614b558cb61fcc246852f0a6a52e4a658c2f1c42075c5aa54cb8a0a0ccc0939549230e01ea98cc58b09fd47fe246808123fe4c64a5cc65b05de01ccabb82fd209e40a47f1901920aa4f4601a84eb064a52e2827c75b0d6a40548278fe0a633020432d8a3d05de4c6403895770eb61ad480a8fe105fa413e827822d056a3fd28ffc0810cb64fb417991ff27a2532a956c4d72559532e2468a71263301c498c53d18f221e143ad86b50fe64f443548a7b00e2413a8ffc2f301024e048ff94cb08f253268cb8245248547e630286450c0e17c439f94c923f14c668148fe32032415401a84eb086a0dec98c54cba0523f8c80c8461045a40dc5c48ff6a993196c32c94bb09b21fcc3c884cb255b01fc93b92ad296200d427594b9a63210eaa58c07f255a0c9492b51f98c8a134c8fc513189d613b4a529131294f00e4a1054a5a4be08b48fd525da47e08b48ef51f98e7e181c30086050c8a52942e391f9236647fe3c887f2a3f3181c300873f0c0a4534a1794928d7b1af402f93548d7b1af48d9d263237208b48ff46bd8d5247e48d9822d24a21af492e51b380fe1af48d951f9a3f21af48f754a5a29a0204a49514da29a46e48c99189236a1e4423c802b03124c528a6c245045e00a491f925f24c6475c23c879122724c540bc914ca927413482490211fba40443c88035045a3fc489c8fc902f64c54230902f290713eca37c73b10894c562759314a8cb18ac02f94470c0a180432286070bb21cfc0a582f30962517e9dd84d6a85f44e4706ce0d2841506e00a95e0a777161420c82fd26fa4e4ca4b85c307e64eec2ae950f096a461c4379419032d4e062c283c727a24e0420a53ed878e52929c0c3f127014f461e383f70942104c17986a89f9b3f340c4847924853f36814901908c205ec81b845d1f994eeea6d94790e794ec62759280a75f1cf49d2d4ab039d4e5671081cea72744bca92538b8b06529a9bec58326f94e06a4b873ca6fb13fc2ad85c2a6e746842309196a6db0f2c3b453698b064b229b3c3ff0b5e50c40e1814f1f3919ae2c6866b1bd94d8e33a858ca6a70f2ca4a533d86de103a984c4010ef94bae3168456a5b7088c9a685d528bd082e1ea820a8d430f9c35043ab82364eea1ccc5831c39009e1d580270ca60e6414b4c49ab763122622c3e9188931461f183df07ba314296cc3c10ec14b160af941aa57b04a439092c5294536f629785351b79278e297853513c50c3e08c830ea5634ac48e7823520114ac61259580a4533fec8e08239240d101620283ae80d701ac995518780260024055516b8c7617ba76cc043088912ae2558ed8a2cb44e428e45038ac61554281512f873a0e4c19c50df8036003405750a381fa04ca7b1c1f11ec5403e1e6829326da0a5a7ffc23d1d7d3f6e7ed956a9fcb0f149be4ec5833e3b127edd56d0496093c7894f6383ea0a4a4e1c2eb13853d563068688861f13941874f51853611048cc860f06793c062ca930d010e386277bc605088d2c2e58580971a5d3b5676a936901d203cc7c34eef888a003c2f74bd396ae2f4c3308bb0861f0c3c9584e4b8baa392a060c00b00120302773c3cd1e011c0601f87008c17182c2204ed98c163bba766c0390e0201f25f1c06116c700ec03d4b1b80764fda560cac116c62c6c11882492b1d2d8e56082510476563a58dcfd3047a459a560cac1163608b4122958e96374754117900e9583461c8b582391fb50196031806521c52a0604b8ac094530bac16b82e117c527ee17582d716c527e617282d91695270e1708b4e92df0f94a6549398b6628a2499c0131dcd1a8e00a800902711a862d08145037916362c693ec8d2f0e4c3bf464f833e0d5c0e342bb81ee547c34584b0856f4cbc0cb420783f60b8c8c0417d9cf64bfc75c414da5fe1d8a088c2b702fa1fcc514814d289e3594327916502220aec76c4111856e05f43f98a29029a0f3c96d8551024253bc103811106020c0c5408287257a07dc35086a312710ade3f9916502fa044401183fd08020c04af595fc80471fcc8b2817d029a044415b83d30c9e4aec34b95eb12663b6415d820b2aa6083c01189c292671fcc0be86972bd60adc0a692bb13f2)) (q (ReplayFast.packedGroup 6 0x34541b886bc987b16dc322873f0c024db40118d7f0c56181c30280730bb2321c6e5873b187a336c42293e700be305266dd1d91fce473c27584611b824744282812728ad321e297852b1b9e4df46e04c3da6da35fc0398d150426321c1f9950f168e53dc61e809519b640247c484710162517c8064cdba726336c5a392ad187a07ec04a90749f97145c706c58309fd081e89c8e0d0329008e103862b0e7e17642eb86070c8a18043028fcb004530be2309249223e13ac6174fcb8b8e52e49dd84d2988f47ac23091e2804718ac30386450c0a1cfc30085b70bb2008c0398207188e4db404093031b7a3f2c5468fcd02f61ad47ee91391f913f2e8118fdf08c208b481893df1fe536f680c90110d6a404a6b9c22d1fd9356e35494a917e630541168a99056a3fec67cc4611ff93056804846120152a667f584611fd11fce5f294da840f18ac39f85d90c0e191430086050b6e008c264936d0fe6081c39a8733182a14bc29d8dbd15323434a51837119a530563228c150fe530be1948ccc840f181c32286010c0a16dc315873f0bb2008c26487f3040e30bc60ac5bb182930be9b6939319be0dc468b83f12a1e07845a442078c8a1fcc315873f0bb2181c30086050b6e008c26480730f163054103808109ae40fa60ac4d724ad081e39f86070c0a18042db862b0c8a176401184c92bf21cfc30386050c0216dc31586450bb2008c03987f30f161064264822d2726081ca58832509b24154a329202840f1cfc300936d0b6e19143f981e103ae2bccb348b8280474db4177802327da494460a8cad03f6081c8be91730cba0dec1b88d5b14f233c49dd87351af61e2c6c14023a6da008c53c81cf03b659a458c4023a6da008c9ca8c1480474db49c98cad04ce07ec17e83f32a1e2c6404a8c2f255a41d40f081cf06e2008ca558cf0985f4db4133914d0cba356c9dd81e11af52fbe24b827317dd2fce7ea84611fad2a0e1bd86bda726336a2dbcd730c561cfc2ec85d70c0e191430086050d7a16dc83f8a8301022fcc29a957897e741fc6b9873f0c0e191430086050d7a18ac2ec85d70b6e2a0c5f98cf9085e30ba67cc081232a4904116942f23c130be5f9873f0c0e18ac2ec85d70c8a1af483f8d73272632e429a852b0fe6365ca5c873b184233e40fd837123152fce39f86070c5617642eb86450c02181435e85b720fe2a0c04093931ae61d6c3838c2f1972198421784bd17e649dca5c84d8985f16dc3ad907f09d630bc20c4d738e7e181c32286bd20fe35cc9c98707195535ce315873f0bb2175c30386450c02181435e85b720fe4e4c6558fcb0fe614a4ab58d7324ce1cec1b88cee9f972a0c040938124f92a0ea6584eb1506557c7e594fd2ada55acabcc7f327034e049dd556da37a09149334fcbaa6240541168ff522723f2c0bd819514ed55ae29487872acd557e275846108f240cca989015045a4f7c7fa4a83a99613ac93e8539085e118423c8a83206611740ca54cba9921d6c8129195048a490293ecd590cc24e54609507f8b6e1af430286010c8a181c2eb85d90e7e18ac83f927ca9935324814527da4fa532c199937d0fe6557c0f08b16aacf36043998d72aabf532c9be87f3032a117489c95492a4254c426e84ff0b1613646cd8fed045a4032aa4c47908da48e4122918eaa435484a98822d2a67557c80c55319fc61d6c7f05521aa421d6caae902909f6118481b5521a04a3fd423084fb2065532ea6594fd2a6254cc54b852f2a4154ce7e6875b1fc24054116817b1fea44e47e5553194ee35cc2989521a6fa1fcaa7fc73519dd53f6038807314ed532e39d873309ba13fc2c1858b0fe613646cd94cb14ee55e467754cb8a762a8c0398787207d49f66b6807324fa2a442998fcd1b761d6c39d901506ee341a93ecd6d29961fcc2978dbb1c4249f2a65d4b9299541fe2db86bd0c0a180432286070bae176439f862b20fe02043f994b926fa532e9dd8c32908f0f2442351318ac6155427f4c33986619846c9507f8b6e1af430086450c0e1cfc9c9913107e6543ca658ccb20fe53de17993eca0ff2ce461992ad03f6025483f875b2105532e04083f32a1e1af430286450e7e1414093818b27ee06fc0eb93b183c22ad2898c645256649f489893b0a5673754898c419078e0bf22dbc6bd0c8a175c2ec862b0b6e0f1c9598dd5276252e43f9913124f952e69c094baa763020430285d90e7e18ac28281270316515ca5c94cd09ba154427f527d83ae2f2a898d2b30e7e181c3008605276246d4898927ca9731054a3c83f70e794ec639f860727261c1ca7b4cdd99ba1c1c6e152b38c0e180420c85b705e60f1c7ee947918bd42862c1927f09fd16de2db873f0c0e4e4a6cdc4c709823562687d3b1256516de39f86070c8a180430286bd0832176431590a11a1e366c3f994b903f646e426b85b69b37106417e83f32a1e366ca7e8080a94b1a8ca0e51efa94a46d26cdd14d026a366c1bd8a77143a2a44039867c9b3748fc891828f2021343e302873f26fa181439f864505fa0fcc30086071a1e1fcc6cd858b09fe158c26b95949b3713646cd81fb0b6e46e26cdcc2118261304039903a9a1f181439f85050c0219143038081031600e4a8794cb2842105495684d923660e546cd836306e247bc8fc8d0ea143191439f86070c02181435e841905fa0fcc655807329fe) (ReplayFast.packedGroup 6 0x17fc3b9881f0d1e1e62247c62b0e7e181c32286010c0a008c03e81311a360f8c3928ca3076e1e4c2cf94f5114a1ea4a7641318262346a103c8e9286104c618c85f10e4a1e4c09881cd06ea0df452d873b0e6a0c3453a8a7b27fe0ce41f1859f147a0f3c3ba865b142e22744468dfc839b3454931918d0cb2196c01a8c1a82630cf489785d70bba176c2ec81192a860494a5181310682073caa5873d286223a405a41318f2604c40e682070cb6078c5618af7065f0c349ff4305860a1cec39a8d76860b33ac3998cf2840f343c0f18b10839b33b46b5830d1a1e4ffc32d8c10826304c439d8ce68263175c2ee85db0262169c24581cf11d2331a098c5d9275d01f601186450c0e1cfc197807d026234841be837514ee33bcaa18b1703c64e946bc413180fa0cbc39f86070c8a1814011830502620df41ba81cd0ff214bc1038a9126fa2a6a103c73f0c021814303864500462a842db848f065e0c1403e87bb02620df41ba81cd0ff214bc19e94a30316341c6df82070e6a0c346e193ff0f1230cc94047f99b76528c54b41cd8a6a14ac6e38a971a16550ca558b3d039a2f42098cfcd02610c1639f86070c8a18140118601154216dc197807d091e1eec866833d0bba176c39d8305026214d429c8d4914de16940c585c30aa6155428f80612096397c0488ecc860b44bc1ba83052a862bfcaa581cd17191eeea659193048a4082247c07d0c0e1cfc197833d0c8a18043028023154216dc247846108f213ac3dd903320923f84a90822d0e7621147fa47bba83a017c03091e7045a46722a1c585292d14362c294da840f1cfc303912f0bb218ac2c294db292e081c871873c891f118423c86070c8a008c197807d02620dd42478d0729460c12247c73f0c0e1914300860500462a842db832f00fa04c41be833d0e761cd418683391506123c3c48dc329462a8a247c6050c0e539ca539036860b0df453241319a82528c537837719ca1cec2998d4480fb04c439f86010c0a181c3228023154216dc68a832f0e4a348403e8d6d03ba55ac3c48d792ace3604a7f852d14ee550c58b83dd03ba1e246c085a709b615e41db833d020a13ac92f83051ab216142e1430583321d34330848f092e304c0d493ff0f760c1440088490a1a0d520eed51d24cd04c639f86050c5604c47eb8cdc8263490c097c46108f2370203ec605065e04c439f8607067a04bca5186450a8649040ee846108f2492403e90148a87181419781310e7e181c19e812f294618043228023154216dc66d85431fae07722a1c54303bb29dc0ee8b168a87118423c924d203201f6030807c865f1cfc322860500460cbc64d87f914ae2d1c2a14a578a0a0df452b812315e2078c9be8cd4968f1cfc30287f9226219141978cab0046181c3008aa10b6e336c7eb846108f2498c9268c872032397c65c858b09691fe6322832f0046326c39f86070c02181455085b719962d1c3fc84eb19b51fe666587f919552d1e322832f1956008c64d85430ff30dd4646873b0a5633422a1c645065e373c655432f8e7e181c32286010c0a008c55085b70be21c941de8b471a420de42a18d6d0e0e49048c5926709da1e246c095670e6a1ccc67783dd060e0cbc3fc8801109a0d4c288822f2492226c35e454386f20ef439284e90a0a041461e92412316499c0ff87950f1210e46c09567104a1cd49a18cef0a860c1c0a0832f10ea213261ec4e906f23f7c6e5875b231a07fc2928825268630f429e81e90a7d30f62828c3d0a6229dc09181e3162d372e1bc92630f2a30f69be8d78968f1cfc30386450c0218140118aa10b6e2d1c2828fd5187a3f7c6e58fdd08c211e492394592021372e30386010c0a1cfc3228023154216dc7ef862b0eb6372c39f86070c8a18043028023154216dc1b8832519ca1cec7e54fdf99b60c948cb875b232530f661e8fdd86e2339439d8d450a5e4df46a44c3da26230f49208d2b08c211e42c59249202a397c25a4fd58e7e18141bc8cdd0e7e180430386450c0a008c55085b706f218ac7ea8fd78e7e180430386450c0a008c55085b70c561d6c91f846108f2491c22d90109fab490c9318dcb88c211e46e54fcb8c0a1804303919726e646e423c889b2a61373e302873f19bb490423084791b9d2d1e39f86070c8a18043028023154216dc3158b4719ba35043838fcb06e2339439d8fcd8a5635127e5c46108f2492422d86bc99bb1cfc32286010c0a008c3038aa10b6e2d1c315837908c211e46e78dcb24c6491c808878911361ccc66e4dcf8e7e18ac924845b2029372e3ad8dc1a03235fe22d924c968f2d1c6a083791a2b490466dd2430eb648fa643c75b092e40649268e5f214d30f692f924108c211e424b9249202a397c8524b478e0e4904295837906e2351439d8ce49543541c6ef858d04161da433d87670b0e2a846a48d210a6a3502550caa1162e32ac6b68c131ab20de408781fb01364434497907495432a841bc8c8719a92a8661e8aa1168e321e29a8cca987b462c8c6918309d616ec6df4b47a1263352550c1fb2692424a541c393072a117427d83628d7b402427590148b6f19146db40238c0a180432286070e7e4db42db80231afe01cc35e808115422a0c60a853b0a6614e46e78dcb1f96370235ec0230b6e1cfc300936d0c8a181c61e86bd07e2543c5a381e11b9e52ac0e58bdc8d7b))) (q (q (ReplayFast.packedGroup 6 0x325a0fec0230c0a191439f889b0e66145c6a68e0d1a8507b6098802900fa181430086070e7e345423c81ed03fa00a439f86010c0a3454230862b1afd07f639f86070c02181403e81310052345423c81ed08c218ac0fe845b248d07f63ad9191249107b6a999492826303f409880231a7104c609880fd005201f430286070be21cfc61581ff043207f40f684c9247611e480641ed86f20dd417690a1060a07b43c6828b0e6a1ccc2958d0c860b33341978d0883fb1e5c29a81fc85db335c1978d10843307fc07e802900fa181432286070e7e0bb410c95c30a0a33341bc8304843300e4a2b85c704321e5c0884305899201fc92a832922410bb6322802903fe14d42e3811083ff1cfc30386450c02181403e802901fa04c4615862b03fe0bb48c8830503ba078c1bc8375045a0d4c01c9421188d0d4e01495c3191e1cec2958cd2860b01f407e86450f1a1e5c088830506a610e695d94ba86a7077c5a443058c8a1fca176c1ed05da0c120f6c1dd03c609140f642ed8f1a158422e82ed051610e403a819515490a2e1bc837519be0cbc68b41ff8e7e181c3228605005203f409885f103fe0a2c0fe830508ba0d4a21cc5d71b7a4c0c3998d5a86a70654205835300ea05dc7e2435395264df454e43058816552460a428b8e7e1914302807d005203f40ff919102224df410c878d0fe6371210cc6050c0e4dcc10c80392842539c6238461045a490a10cc6070c0a4dccae18505199a0de4617924283ff16cc26b41fda99211e47f1901920aa00d41bc85cb0fa60802098c07d05da00a401186050c8a181c133813103fe0c0c014807d0c0a180430385f10e7e07f490d920f16aa118411690032446471c103d46f113507f60fe81fb0cba09cc1039547048a3fec802843b0f42172a103c207240e423c116803728424702103c4610876209443e85cb244a397c84c41ff85da0c0c8ba846108f245dc8c88fd083c7465c27591bc826301f417680230c0a191439f813103c648d4275921e83db5324275905482631cfc3228605004601f4176840b0262078e133830282634844275920681fb00a403e80230c0a180432286070e7e541c6ef858d041619ec3b3858701fa0bb409881e30a6a07fc1bc81ec83ff32dc25d842f0cba49d4882921a83c70bb40f18cb3199212ec32e87972552441491841e386f207ec8c4918d0cba1e5c6c8413182622b240f18c30826304c429a8c1e826304c41bc853517e104c621784bb099e48ea07ec0fd17fe14d460040fd81fa325c69f8d2703f619748fc40fd81fa19746498d2903f61314a7d40fd81fa10bc29a8d2881fb464c29a89fe805301f401186010c0e1cfc07e80291a46541c6ef858d04161da433d8b01192234745fc8d19021e07ec04d865d222224bc83d40298e7e181c32286010c0a01f407e81310be20de4014820703fe0a2c0fd830504321e340ee430584161d9c2c38c1083ff1cfc2f886070c8a1804302807d01fa04c4103802906f207fc8c6878d043216343b385871ad507fe39f85f10c0e1914300860500fa03f4098820700520de40fd830504321e340ff43058b1a082c606421999e21cd46c141ff83fe181439f926724864c540b980812a11081e1bc85b30f2e499c9219263231a077401a81fb0872208c412886710fa1c242e88665091a12fc26c94b0805318ac39f86070c8a1804302807d01fa04c41bc82ed076617c439283dd060e00a43cb840f24ce490c8c6881503ba00d419488010872449c4268353103e0864117936f2032501c01c9457249900a61bc85d90052163410587670b0e35ac60881ed83f60a2a014c34106f235ec014873d1b061e340ee938b1add00a66bd83790e66536c6bd858329c635bc0878029223a13ac89240299af6160c6b7828b1aea169c1a0852d005204f40a28ba9039b100c0e141318bae17742ed81cd0f1a1e5c0f687350262081c65694371951081e1ba87330e6a377c19e912f1af635d42d3848b26fa35bc2968a79023204941458029028a081c5d4428ba31613ac8c14029851620b435e822f005244e48ec9315239d0a2e8a384eb22a107b66c18ddf195d07362f881ed05160bb41ba81cd02610a2e9339243231a077401a85cb0f4210e20e6cddf0e4a1cec39a830d1aea07346c193ff0b3e0df41f192ed0a8907b6656858d041619ec6528bed1942197468741cd9bbe29e4aa18b1903c64e946bd413199e2377c64440fd80fa008c30286010c8a181c2f8873f0c5604c468d879301fa07b40e68375191107b639f86070c021814011807d1a360edc3c985f10e4a0de41458d1524ce498c8c683e3083a1c1432c865503da53b42ff8815103e4b0c3cc868f0ee50a2e07e807d0c561cfc30386010c0a008c68d87930be20bb41bc93371a2a499c931918d083a1c1432c865503da17fc40f936f0f32123c8ed82190516142c182448f9e2a211462f90eb249a0ad49939264851708bc31390190503226c92640fd80fa18ac39f86070c8a180430280230262346c3c985dd0bb61cd40e783fb1946123c1768379266e499c9318f21231a077432c865b065235c46ae8c17224e44c42c584b509fe00fc140828b0602156c07e8f9d0c9d123e392873f0be2181c300860500fa18ac32280230262346c39d8ca3076e1e4c1f1848f135e26c41bc94ed1a2a499c931918d102a1c1432c86552586) (ReplayFast.packedGroup 6 0x2632140c3c705f2105a10cc7531e8900a6014862b0c8d081e1e88587294108061fb877e83ff16a41fa81c2800b144400241fda58e14442e7853f0e1a21ec420413180ba00e4284408582620a0481b40358a3252a2017c0230e7e18ac323808500220024007802f008e00f401a948326aa4f9c0fe8eb10dc61b741318f750ca2140c8c24035806a0214017803d0092078a0fec1fd08da11fc94841fda07e119c81b41e3aaba08e4103402f810a002431581e3268200bc948847124e1078e04280230c56191c01a86e903c600ec0fe948326e608fc10041fd810a078c01d8009006a07fc0fe93728403489c230921e83ff18ac9a041e38c560214004813104324d041404085804618ac323808503c60804374873f006a07fc10c8281290611e4958921e850311e49384219804618ac32386e9006a40dc80393df04663fda100c201205211c481f420188fe11e493b41e380461114315873f006a02140ff81e308fe080410c84a5252248ac444823523e108661008023088e11142c5862b0c8e00d410c86dd09460a0412592268503008c31594a9268e1cb428b85190e1d0866125922a840318ac01a8e672522222411c91f083c7008c22384450b1618ac01a903711123fdc1008e67121e078c0278207845a3f8a100c8891fee00d4119900683ff191c3588131084a111c22284e9091a119c2369055207e48bc7408e670dba3e5c826900720a609c42fc86490cc621a443e823f1fc607c4b04820d06320f3438682970dea3bea098c46108da40a2042c0230c5600d40428131005e51542308f3d1e76487c11f8233232e4a9c8f1402f8896119c01741fd845a311a098c085004618ac01a813108b649c4238802f28aa5064913805f046647aa098c085004618ac323873f03fa49c495190b90bfa11c42758031005e515437186dd244e4a6c9508853092e04be8ff886a81a351144ca4085810a04bc0118445088e18ac323803528ae508404091eb01a251d4116813081a300d42c5862b0cf208b41198131244e582473380d0825f0214097803483db08b48e64131a3224682097d457284247ac11682332342013c9134085806a07b491784671ec23d7c097807f010a013c09891f0825f48bc09741ed80461114223806f0c56191c39f846722665084990808127ee005c0f6945505be1b7425188e1058607fc094820f08320a545148fa9019e42720ffc58b23464b242ad856509be192c7ba83a5073e0d8c245873c83db42fc06790fe826308cc915412f845a50848f840d18966158c6f44035804618ac01a812f026207b480c9191249a119c92b9455245e485485393f701a243aa0f6c62b08fe11b492b924d1cce222490a823523b504c6004803d203211b49a3924c825f00d4097901923224934011873f24ce04c401e942123b6189c0f69155258e05cc04041ed806a04bc8999018825f00d4315812f214e039407192571cce4852097c035245e04ba0f1c0230c5612cca549347090a1cb41d0413189d213bc2238047224d04be0779256809f0a1c07b4035806a406402780ed242903f60bc85110a7d013e01a9019009e495c06c80e521d6429c86991db045e463402ac2871e31013e011862b28a900d6027873f03ba490c93380230c56015490a803528aa495a01ac5fd01fa142c44d924d0a22455489c91db025e20ac99184350a4a00cc2488035224e498c394918c825f226c95c924c81fb03f42dc853c81fb17f44209323086a14942488493006a498c853826d2319015602a925701fa03ac85340fd80aa495c027873f248600dc07e926324ce09b48c680350456476c89c91550b7205dc98a40fd80aa495c027873f24ce490c2fe81dd0d9a124421a8823104a219c43e80fd0cc617443868319025e58248c6412f8e7e077493392430bfa013c02a9257092210d441188670d9a03f433185cd103e4dbc315822b23b644e4aaa91550e76357c14040fd84ce09bca3a918c80ab013c39f9267248617f4011862b0c8e1b8c36e926324ca01f402a90a680fb125c018893b10a5015601b8e5f27ee49348759327124a38ea027d2430c5604ba017d27708c24a42011c02900fa181430086070e7e18ac09881ed00461eec23c846129265484a98873b047e08b4abb802f2aba40dc03693e6805f1d6c8278fd91fe9008e0f6813100fa181430086070be21cfc315802301fa196c02a9289232e3f7c11f822d243e478c869814b280a44e4aaa90f321664a1c8ac873b009e00bc44d820124e21f44288861f26de114a02ac13100fa03f432d8659004607b401486050c0e17c439f862b08c207fc39d955529ce1f548b8845d00c2397c825882903c6420c86a913d00aa46ec0188345054e188421d87d7043507fe23085f111363f2c9e892a281fb008c01486050c02181c31592812366118402f93e725361cec44d402383da04c403e80230c0a1804303873f0c561e143c980fd03fe464c92e913900be4f9c8ab873b0e6a351c44d851124d907fe3ad86b50d96465490e9283045a50148f040fd826201f40f680290c0e1cfc23080fd0eb61ad436581fd233a489494e822d280a479a0fec62b08b503f601484610c02181c39f80fd252e081c8f740fd80521184098807d0f261e143c881ed01fa008c30286010c8a181c39f84eb03fa466c11f822d064a488c8f2942101020c0c01c93870a0a)) (q (ReplayFast.packedGroup 6 0xe8c1d483671caa0acc77146558c36001431c91390caa501c749824d1d2250141128e9f264e395232ac61b000a20bc43186410c96199429e84eb0ca914f67848f31049a14f2332c61b0d661b1c32a84eb1e665014774464ba2723a4c126864b1d221acca028e9e8cab05dc963464b9d2212ec74e462182f64b1a2ffc6e10a4d17c631c82391da51746114861b27c1173642f88d68a833b1c11d8f0880a739c479880530bee50fa293c7570ea60ad4ac345199c0e12ec6f740559e2e094470340298a32149c02a86070a5a00141d683a30ea21d4c2a0802922f20b042e68c6718ca318c17787851e0d173603787530b9a360417795688b9b0b5c78187710b99150632185408b9b3b8411a8f068a83181c00287570eaa0e6c1d187510ea607c42f789b51372104c4be82eb0f123c1a293c5190c0e14b40768efd00ab1ba402a84d28a33150401d85190dc62c6c040807b0096017429345418a321b8c25d8def0c0e00141d683a30ea21d4c29691791c1637ac16082a118ce318c63287851c2d14662a085191c0d150630387570eaa00ec58d808100f6012c02e85270c860e82293c1730abe112c303852d000a0eb41d18565005245e416484d309ae149c02a85b30ba2150478145199bee17ec28c8e0f1bee181c3ab87550aae1d442b281f10b9a384c31585ef1c2e13fcae584eb13d517367078df7089600142af85570aca1c9427f851d09d635a228ccdf7000a0cd46ee873f1be6384c2879316853f1b8c3404005853e173415e862b0c5e014495780050a32157c1d183a90aca114409483650a3a17c42ff846d1c2517fe2368df31bd6143c0c3834714c117c66fd8ecb04723c2a2e6c0050a32123a296c62928d5015625785690aae12ec02a84b4895f15a42ab84af04da12b2228c5570aca37e214fc29f000a1464701846d1e850a7e28c8005090211ac6fd40058a3200ec002960900a20a7c2288f42853f0014028803b2c122d8c02f829f08c2071c796429f8a320014028803b2c1208245b1805b050e0a7c2318e6d019e390214fc4511e59001628c8005053e14b4242c54505350a7e002829f090a119c778448596c6017c002829f0be2016c24285cc8be3119c76745cd88ce39a2242c00501be0e9e1198f0e853f14645b1800500b63cfc73280df1dd9086e36082a118ed081677882371d9d00160028080838f3b1c11b8ee8800b0e8c5b1805b00ba017c00c85190eae0eb43aa83a903e200147328ecb1d2e071c7a186070b9a17bc15f8eed0c560a7c1b683a71e99071e5b1851900be3b2c11d81c6800b11ac00241c78a321212002cb6300b6017402f804b0a3208142e68e6d1da63a6c0e3829d1e26189c0b9834504361f649ec81bb0009071e74d8ed31cda0e8c2af81c70eae1d4c1d485650be21b84353863106da3dac2938f130a2a0d1c48245f19d363b4c73683a30abe071c7b382a703762da22e6cb6300be016c1d6839b0746181c3ed86e905921054180420596c60e8c02d855f00ba071c02f8519075a0ea42b282bf040a1734315862906da149c2e88efd1cba3afc6048e908ba30e8c1d4836d0abe071c2e88e8f04663a4a2e8c5d11cb208cc73045d18ba23b0c76f8edb0a2a0d241518c4c8ba330241198f1a8b9b3bd476982331e2508161d183ad16c6016c02f82bf00321d5c3aa81f10bde181c1028ef5258228a2296c52d08e2118479f452d9e4a119c79445198a322f8c29645b78a1207c430984ef0ac33b4c11a8ef48a8b15a42ab8625009e12ca28cc5450a12146479681f10c2613bc76982391e25151628c8251047a15149ef8ec68a8b07c430984ef1d8514fe32486b30cc514f625d8ee88a5b07c428c8df70c2613bc6f585091c0608ec6f9451988ee1462292cdeb046e37ba28cc50908f2145e5f18e028a1307c430384ce8a071b84352428b9ed23cb47b58e870dee0a2a239c02b08e513be3ab8755084e45aa226c50f0899133e3ab8755084e512a262c041050e4ea225dc6e7097512fe24b843689771d5c3a882892b69123e2478df708da3c92247c46108f237ea242c46b1e15114e55487bc88a311ac23b8f24865f3b3c02c8f3e857b1d5c3aa81f1084a184c2f7426f8bf213ac2488434845317dc2fa8f3481af133437086dd016208a484a80d701b641a206bc6dd0452133405880d71f221b8415e8b1b2112425411590788453035c19784cd0162035c11486d9107e114422980b1090a08dc1378b1b20e1121602d932108d611dc854445388a2133405880d704521334058845284df09bc845445381b608dc82e4451899a02c406b8229057a105c12180db20b510ee029940884df09bc605441780be2d8a114c6e11f0e20fc848846b0dc220fc84886b1099a1b7436c90970be6105c84282bd20be014c21d86350c361ac4320885d26de1144311850b213608a41b0869f221d0af602f9333057a031ca5594128877186c21d4417882e20fc848861d08a616cc320885d26de501c83781cf0b52170c2c1848500f2110c0b9818b211e51dc8364485807608c4839445380ba10ee83793e1280d105e41f846b2121035e26680b10dba1b8406b80ed212a08f484243538c1e4da206bc4cd01621b7437092d506a641a406b909486a7093c128908c865f133405886e11f0e036c7c086dd1f224b54182c2371f090bb6a92813885bf0f240d7428b864e) (q (ReplayFast.packedGroup 6 0x39140a384c50c2239c42e8843a843700a4257875306fe3d94722821b2606051a10dc1930eae0eb41d187530d4a1aac31a82be83274b54069804103263afc12793f71bd5064e020823d046e4fdc6f740d39c5a08dc7144059856a18d435740579cda397411b8e588057012c01484af000a1d5c3a881f100ae0164358802b1ede09b430686891c92124c0698f670c365132069c755134a190c334402b80ae012c00285fb0922034c705802b086e4c8c42f8193043603c477e421b8c0e051c0728e4883273d9c30d943481a7015c2b4855f0aae159458d80dd1ce5016602b8029009612bc002837f1ede12440c98f6700b23bf43668d5880b3181c1bf8f6f0bf600140a38e490192207c9b7805901ca382a02cc607028e39242b4855f0aae159402c80d31ce5016601d9609000a0e6c1d490d300b63b6c37e862700b2188c6af8f7b2af63a7a0c9c04b00ae00a4257837f1ede12443628d8a80af00a4257804b00ae086c002819306fe3d9435d8d6287430a1c0bd820925ba02c21bfc7570ea258a210dc029095e012c02b821b009609b401484af051203ac14784931c5a0934718428f805212bc0028d5281d739040758ef4843700a4257804b00ae1bbc0258029095e001410d82258922354a10dc04b005212bc0028f6504361ac430f8029095e001402082872752014a02bc0050eae1d540f886070516181c00287570ea218bc32186810326015c0a3821b9c8a124c6a94057875a0e8c16080568327124435b8d8a80af3b5c10d8ef8809700a425780050eae1d543a8875303e2064c796860700963cc434086d71e663cf44d485ef0c563cdc3b88d668097064c79680291e521d5c3a9804b0d621adc4f98f3280970dfc799861f005208940c98f2d1e5212bc0028d53051e12544388e35105e021c95c844f1d8e012c02680570c5e3c546fb8e950dfa055c061437f844a194c0c98f2d0c0e00a479484af0eae0eb43aa839b03e218a42f78011041a0dfc71a8297092a1b7c4e2437f83263cb430381f10eaa1d5c31485ef0022083c10692d51d8e0e8401484af075a155c0a38ee9046a37dc37e92dd201d0a3e0c98f2d0c0e00a479484af000a07c46a984951c6a051c774828f0c2e18a43178f331d8e19249fa428f8eae1d54145c9a90bdd08960c98f2d0c0e00a47948e6301be034c77481471c69064e0148f29095e001430d81931cc610ec4178863044a3ba414494351e610a263ab87510c1a0a243444193832608a67748225849a3c220c9c55f1e12094411d8df71d8e016c15986fd1dc62154063417b850e05ba07ec1210161032601884be806712442498e8904da387a014c029000a00cc0648f2d1c06013407e8335297a3a1c147818109da064c3ce8f131ed608e489c8ed281fb00a40648f2d0066380c00285570ea2159427f8f6909d6395c6b7881f104a4dbc9a1885701fa3dac74d91391da608d477a84bb1eda1d6c7b240c98c3600cc00280c91bee08f41278ec71dd217fc25d8f331e62235c42e936f10ae501c79b91391d290326064861b005200cc0bd41fdab96385a0bdcfdb1be612ec11e80551d8605ec78e892d0d621acc2938f1a82f700142b485570c220cd40a394bd1cfe12d40bd8e308193186c0148033000a15a42ab8251047609347ed8df71bd6146425d80c90c220cd40a394bd1bba12d46eb817b89da125c6aa40c99bee383c27586211bc244e43a340338052001401d80330c220cd4106817b019217dc0fe8e7f0476093473b8e7d097650141438e891d16387c46b803124c103260028029007600cc19a817b0c363c2429e823b049a3b1c774940528a63ccc46b885d26de501c9938e950192398a0fec005005200cc19a817b0c3617dc40e881f26464dbc42f94070c8207f4112864b1d863c8411b86c30d1e3b92112c44d1e3d07f60028029007600cc19a861128a20c640bd85f70c362074991885f0c821ac440f936f280e13b410685690aae09340c180011d4a16cc0fe8f0309760a1c25a84d483fb093411d864b1d7e3b8425d86c31dad05eea5e8f2d1d0e13b40bd40018306143c000879c82f73c4c1cd855f0746155c7b684150b8616ec2058d3e806700ec01480050eaa0e6c2ab87530752159427f82251e5a3da42fe8f1302f63a6c0fe833b1d0e0a2c107803303064c5c19385d5104a51dc285873d100e0d040f5837e83fb01740c586fc82f73c4c27585fd08960e6c2af83a30aca04f4288862102f6147c313861f03fa3b4c7b38379280a104469e42258452001430d8663280e3a8401d8f1d0476093476e8eff227212eca028f7128a608947bc4663800a20bc4318f1d0476093476e8eff097650147b888d71ef108a611486630cca001430d9407105e218c2b2844b0abe04f428f875507461d4c1d483630e7a18c433c823b046e3c6c77288d70d1f12ec78b46799d863b1c27586208ccb08a42b2855709fe00ec1cd83a90cca19e402e868f1d86093475f807703160cec95b8e7704120c9c1438aeb034e38a2347c05d007615a41cd8557075208ec11b8f091dca12ec78b807703160cec73f92b704120a1c25a8e31092e069c58f46799d1e08ec749466589d6150232ac50f1dbd08a611486550cc700a43a04225845200ec002839b0752235c35993270c92217c432866503160cec10782090baa099c14382250cc6386c24b8e628ccb) (ReplayFast.packedGroup 6 0x3bfa0a3cedb046e3bf2071c0e3008212e425780dd01d239d42628e4881c7010424886c50be6109c25c84af0eae1d540f886330bde184403e8edd0aae1d442b284ff09d636543ad8ee080fb187411d8005287a001421a84eb082d015e0258427008200143ab875503e2380c7058df70c6617bc3088e0f00ae01b6a1a885f264609ba02bce030c3a37ac03692e51fb5012e02080050096380c6fb861900ae37bc03e8dd7074e4e3203ec0411bee00140a38611051e383a02bc04b05963f6a025c0410d6e1a343298427097212bc002839b0aae07c401d8061009617cc07182cb0dde0834248807d00ae09c41bf8611051e393202bc2cb0d1a0eb41d182c5171231bc1518056841b0b2c03086b70d1a109c1d6839b0746155c1068271058a2e2411b8ec684e3021c9c48077004a045c95b420d8596194c1d6839b052e38d424a82711841038e025861900821adc32484b9095e0014106861101c60acc46b885d10da0a9c73184c501d238d2153c695053a0a9c5c48ec68567001402084b9095e083430880e300961864159800500820a3c24885f300761adc25c84af07522194991940f271a099c726820902f639bc058428f851e09ba1d3d3230565038e35b868d0ca612e42ab85651dd21bbc77f849101c50836025803b00821adc3468653097212bc106837f050e3ba437784911b150dfe01d820d04ce17cc020800506fe38d424a88d710c214fa1bfc03b041a099c30c85f300820014248853f10ca0ace42f9434809700ec02086b70c92194c0028f2d0bf612440258ef5056608340a3826706fe3902159c6111ed2010479684910d6e1a3432984b9095e155c2b284ff09d61bac6c9428b8b723642025c68d008212e416586ef0095038e27f84eb1b25012e0028041097212bc6ac40418052010402580e30516145c7a1428b8c0e14246fd852d05163d22071c04b0052038c7a1824b80523c2c3038029049608e47768ecb21a6051c73280cd1c71086e785862f04723b2a071c04b0a12038c78982391da614245c482b301aa39b2071c509019301bc7ed404b80960104064863d0052038c7a48f0b049a08ec1d340e397c6382c0718fda8193032410d43a79dda17fc765421b805210220fec24f1ffd032602580410192038c1288f1a81c71d5c3a986330a050326037821a8097010431e80e3074e3f6c02080e3074e186402586b3019207f4991841304a2105e7848f1d103a0cd473f44138082012c07186b30c320e9c06481fd2646094472b8f0883fb186435985f3000a5102064c04b0be60014a208df7009617cc3298005264621ec0648dd7050e051c34586110632383c27581fd0b9510261288f0a874f012c2f98029000a2f8c7928eed11ae217c991887b0192207471c8e83050e0cd43458f4b063213ac2e5875b1e9d0a3e99185cc851700ec3468005075a0e8c20b93f71d96399416482a718b9038e0718be30596086e31e8fda81c700a4102404b8052012c7a384bb1dda038c7a18205849a3c2a0c9c2371d9503f61278eec81c712ec776826d1c72183437180fd01c637ea07eceed000a0eb41d1803b284214b47658f4905820a8463186bf1e9d012e0f8850900963d9430684bb09de3bd476982350a2d012e02584bb17c60152025d3df00963afc11e8be30a31012e11b824f17c637aa020c02903e212bc79f85091ea601047ab860d051213bc102404180823ca40148f3f0a123d4c2fb80051e1e012c7ac88d710be4c8c0648e3d050e014e1268ef080973c3c0148f3f0a1203f47a9404180523cfc2848f53095e010471e80531eae012c10d8f5a81fb0934128823b1de237fca028ece80a71d5c3a88f5480973ca424b804b0e063ca42ab87510aca13fc2758d9480971d6c7b0404180523cfc2848f53095e0102015c5f709e2263499185cf288100a601484af0056014c7a981930516012c71e804180820834345839b07523c3cad38251049a37fc77880fd02f5012e01484af009600ac0298f5303263d5c2fb80050eae1d4c064932310be3c3c11d824d1d9e3bc446b80591eb1064e14481928517099c02580290056014c7a985f7000a3d5c1458f590c921acc1478e3d092e0dfe96980c8851f00ac0148053051e3d4a145c02b0052014c7a9828b1c7a0a3e143819383263bc2145c02b0052014c7a98757075a0e6c3a98093052e0164767823d1bfe2c6c0678e6884371844106803b1e1e09446ff4193849a3c3a029c02900560014257860700a60a243ab875503e2086c31785ef1ec23bc41cd83a30325086e0158029095e014c1448ef1074e3b3a029c6070056012c014844b000a1d5c3aa81f11eae014c2f7862b0c5e3d74767832f043638f478c8287074e3bc210dc5fb0192207c9b7862280a700ac0148f570096181c2578053028e38f424b89be80a700ac0148f61005600a47ab80531eb23bc435c839b07461bc478784130ab1014e01580290c0e00143ab875507360e8c0f886290bde014c36f8ef11ec2064e7878413081225f2029c7570c521d4c352402b800a1d5c3aa81f10056014c30386290515037e3ab87510dae1a02029c04b051e124424980531eca09b4720405386fe00ac025828f0926064c029826d1c5a037c70d405380560dfc025828f0926064c30d849104361ac4002805286ff00ac025828f0922124c10d86b1005212bc00282891eca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x154230846b08da407c323842500aa11b4230803b08d6407c3748ffb099a109400c801101b6039c7cf80291f1501b680d805988ee40b202ac055007601642138425090211e493586e901da485a02cc427084a00ec02a901b08ee40b43748ffd084e133400c801101b6039c7d08f8d005300a49c44055884a109c2f185db00aa406c02bc4770c8e40b202ac425084e178c2ed848108f2191c935403b8076109c21280532036119c80e405388e21184815403b88f200ea027c2f525c501361e2950c80970ffc0e14049884e10ac4914041a56248a201dc427084a11fc2369268806717542ef868480570f24a8640298b1238749c140058782196c2b987628007000c233847d22ba06ec87b4003800606ec87d846b21e9000e8af846b22b50006014802b00823c3c00084e9279e15147788003049a3d4a001c041005600a400084e9279e15147788f0f057a18bc1198ece800301040158f0f00520af430b8051063200142af83a3075215940018f530a1218ac3178f3f1eba14741b2832f0c421e740008e9903123a144168dfe800701040158f0f00520af40028033066a3a140c180031eb218cc31a86311e7e0cbc3ce8f5c800700ac0208f0f00a600ac0208f0f00660cd474281830052014418c8005009e189471e8f5711ae217c3d981a7000500ce020802b1e1e00a415e8051063200147ad85f500663d6402488d7049a00ec7ab40498056010401482bd00a20c647ad85f51e1e217c43d870d0dee3d7431c823b1d9d00ce31986350c623cfc19780331eb90106014805100821c84957404180524abc014805107360ea419d8129057a020402480410096210c040825100520af431c823b1bd5012e1cd83a9067604a404080411be6210c31c823d1d850126014805107360ea419d81290346020427482bd0c2e001428486290c5618bc0248df31e163c5c78d8f1f1d86107c324885703de20ac78e85f90dee209a024c3a9074618ac31783650092157c2b2851d1bd6384c6fd83470a1e33aa024c62f0c56086c11c804d1dbe06243ce40419e26380c2f888428077189477840338dee188c9c2870c805700ac014805900a100ae0158029057a00cc3128e071e2e015411c8f650c5e3b5a019c029057a00cc3178fda806700ac01482bd000a00cc01d80411df209b40728e2c8083001401482bd006600ec01582351dae09b40728e2880770eb41d18def1bd6380c31482c11c160a8462e40338c7a0324292402b809600ec020802b1c0637bc0198041007600ac70186c50052194c02584b90c26109400287570eaa4ddc3778d6280570104014804b057a2f8c015863500923d0c0c98eec809300a415e802b0c6218d407b8653075a0e6c025829717c601241d183ad057e12e41cd855f0aae15949a2851d0b8201b4079805680db394420892b708a5015e1d183a906da3afc7818cfb1d2100ae01480f70ca60eb41cd804b052e010425c83a300561bbc02482c518ee0b5c06e8e5c809300a40288049084a0ea42b281f100b6021c9c18077262646a43808102808300a4025803b057a185c02880050c7a1424314862f00ae010402cd2af010204a422840419bf637bc7058deb0c920a849fc92b8807712e4014803b090a00a415e8643019100ee03784b900520af4020804b0b6e015c01d855f0aca18ac317851d00b208d47768f030a1e36aa02cc55f0aca147476586551b55015e36686b71dea18a477e404b805212e4242404180de12e431e803b805212147ed402b8d8a1adc7b3402980524f7c01580290a1200ec0fe8560807700ec01485090056010425c84af01b2039473684c51c8100ee015823d04a23b0a014c02b008212e4257802900763d0c0258f47051203f2025c0291e4a00ec7a18041005600143ab875308e64c8c127823d10be3bb4765805911ae3d2201dc24b0057010425c84af0052001401585091e4a00ec1128f46807700a42848f250c0e010425c84af000a1d5c3aa875303e209b406f8e391e92124c7a789a50bde18ac7198f4c80570104014802b1bf600ec0748e388077012c01d8041097212bc2ab83a0809700a47a182051dd900ae02084b9095e07c402580570056381c306828909de1492019c2371bd500ae03680eb00563be41268f16805701b406980eb01c639140a381f10eaa1d5c2138f6f0c6617bc3088f710bee018401d8041097212bc00292e502f60a1c76b8209016201f418c8121005600ca0a3c03b008212e425785570d9e0e8477c40e380da034c07587571ede18cc2fb80410ea64e34991885f234e018400286410c3a038c76b40eb884e010425c84af0eae1d540f8860d051213bc2f78633028d034e21387570eaa07c47988f330c1a18cc2f7406d808212e425781f100da3cc4306828909de071a036c0050c32010435d85f70c82217c991938d00c200ec21384b9095e07c4036826d0c1a0a2427780d280db0e6c2ab8e4504e2037473840578096010425c84af1eca09b414480ea8097109c02084b9095e1d5c3aa85570aca07c4025805700da3cb47b384910c6617bc3088f6909fe13ac25c855f0aae1704145406d80da3ccc2a09405045101b6036806101c707c42778611108a18ec9f4932a80db010424886c50ca6109c25c84af000a1d5c3aa85570aca07c407181470c6617bc308806d1dba13fc27586f31b2501b630e823700da) (ReplayFast.packedGroup 6 0x742c48e1d01861794a4b932b039217b40758073028e4cc41e9872303ba01cc0f981f11ec61b8c5f9827110e50776374874a828f07cc00781f5003a3c4405783930792051c17d86e10591051e0f981f503e20afc5148f87019e1ed2072c5dd001e005c0a385c701ca13342db807b088a0214075858911c503960a381c903e6003c00b81f103ba039449882e10b9a0c0c03d95888b9b0f2414740e58bd2177434181f111b623c407288d503f646e20eec14711ca07242f285dd0bda162495d953726620f4ca4b81dd0e4651e439e874483bb260c0ea89d705d6255c4e983b703ba247c4e394ab1d724b7c2e641dd876e0f8ca768817111a173a0a3c1df03ba051c4a941dd839607242ee800f0bda051c48094ab1c3a0e642e593970e4607744c441478b8e07242f285dd03e6005c2f681f1083217bca6d85c3292e156c2f88ac10e961d2499087230e7a14040c581468be317942ee94548bdf10642e381c90bca17742f685510a4e51543a545cd92ca17344bb83dd081d0396479865b11a9038e07280e28bd7003c01085830b1204e22f1c37512a1176e2c194da8b9f3ae44dd45c18f2611a4a9b88f0828f07cc0fb81468b6f179400b934088eb100435444698f121e4c502446583b6236a22fc45f08ca44b423a912888cb1194234912a88bf3edc7da845f1f7107262c381f3002e00740e483d72a0e194c70e94db0b86171c0da8597097212a42db80c31c3217ac73582c30832170448c891f11f637c448045c187ae161c00e8e191cd610640ea89828b6f003c00e94d5292a02ba0e4c5b70b9e17040e488bc8b8316dc45381d10b9d16de2e785c10f0216da2e0c587292e3874a6d85c08ba344ec89b45cf8b0e387448545cd93420dbc4bb45cb86e20de44b445c18bca003c00b80210bda05c439e81912c2204e22dbc1d5039623722b5c97f085e25e219cc00f004207dc0f88339066e1c84099456983e607dc39d83648acb06743a883d725e9158648580bb128515660ce855886c70e4c1b1455987e20f2497a448b8cce156424585510aba4c941cb86508ab30e4c1cf93250aaa19422a2c099012e2b422a0c4cb1515014e02680530a7f012480d453d80260024056421b84360a6ca514527a9221c8a292c3ff26b1064e2d781928a330b3c9b844e587921624a3e8519256d04b696595750259058e27281630a4114660ff80111c7d145e2d382008a131624a4b43498c561bfc1d043478b4e1aaa1a2c349068a472a01fd145068e44fa008c087007e0042281c3d10e36576a278c3d51c12082c992866d074113be39a8e0482031d4c20181008443169411044c5a5ee5242008c011259912fe008866a897700449b344af80223bba24ac0111dcd0ade00882b682c300440b04493802246a2247c0112c7d106e008841a890b0044364447380224ef2228c0111d91113e00895f6889b00447ce42198022086221dc0111e5510de00890d686b300441ac412d802204b221ac01118910e2e008838a885700446fa4427802219a2212c0111d65105e0088698882700447584411802238aa204c011265d0ea6008953e874f0044aa843a380224dfa1d0c0110bdd0096008802487374d042ef842886ff16ac399877a86db4b5c53481db16010d7e01e8442867712949bc432f9b5e31cc3488daa847f000475d8f21047e091470b423f9e42000475d832f047e3c1a197cf2100023aec1d685690736155c1d4832f2aca08b474683371dc20c8c0a5805f0ad6394c9908f77053212d45f78f3c865f000475d8f21048a08b470b94a71dc10af61e1809b2a290ace31580230c8d09e60fd8278854f0bc436a42a38b4e1dea150c2dd07da52fa136c59b1cf5090e973826d047e090c11591d484db09b411691c4851f33a420c428b87ee1df2144c3c9295909c6120822b04863fba137d16722e608d47e9426da37e08c4906424d85ee1062119c3d70465092ea6e9630846f0be41e3943a839b0d7c0e64233a9ba1de2114c403058d08963748ac084371c8475b420f8cee541a106c6752a0d07be2ca83d72a0e52540f7420587aa19dc3b441fd87aa52ca0f7c6771c31071e33b8bf4834f0f5c0db41a38806552a0c9c4031de506261db94e482f70ef43d88b14828f0fc41b140fd8dc202d2075ce1d039d039606780d51f25038e7d280e120d5037e03d8ac081b31c8c3a540d38b4a147a008c011135101f61fa946080db16a402bc5890b8501569108477242d00a61ff954a8033154495b40118022006403d802880770f1c83b4029884a109c014804d0bc6176c323802908f211b42128427009a3af401d848f003200443749217046a09048ee8113231d0136236848108f249aa014c029084e109402b803b0bb6004402686e30dd2377c1078bf3182a0154230823f1ff5015611f8ffc809b109c212806d00931184235901e805300a44e88427084a0214026878713be01f402b803b0052178c2ed80190022012402a80c90e961d243908735041e4f9c560407d884e10940428795130d01362138425010a01344cf878f141214bc03e40c98dd21062026c0570bc6109c00c84250a5e14ec4fa88cd258a4f9c4ba8c1515320dc41098963009a253203ec04913e9015e2ed85e3084e01f4230805680fb109421385e30bb6406c2358647203d01564f189ef0a562792024c5ab009100a621285e30bb6)) (q (ReplayFast.packedGroup 6 0x17a42f285dd0bda0d3c4ca8a010f1a3dca157c5e90bca17742f682af132a27f43c98f7283c7078c8ed918d045e40621c6c22d23ed0d1692d91db0462463204dc92911ba026c4bf43398b4a3802157c2af13321e444ce42af8f2a1e5c501422b86ea0df44584225845656f203cc33900ed007e00f838d0bde0d140f9800f002e07c42e3807b0449007e1a28079071a0bdc00f88fb03ae07442fc401f855e01e41e48345071a0bdca3c88ff0426158403c83450bda17742f482f70bca007c0f981f12196164486c42af80f20f241a2838d0bda17742f482f70bca007c0f981f103ae074405d9479055e432c109896d0bee22c2157c34500f217b42ee85e905ee179400f82af0b2307cc0078017048a08b403d8f9a855f07cc0f890d9055e084c37485c712d90e3603c834505ee0fd40cf8017003a031477993590abe4bd41e489cd03c2239203cc07903d6260a03cc9cd068a02b403c80771d5e11d446e83450bba003c0f894a30b8e26242238979099a1ba42db897f110610bc04b90ad08d642a21a2c9d3068a02b44eb4345868a164405683450b7e17042f485dd033a0f4c95d8681071a04440f5811112fe19647bb85eb25e90e3603b8eaf071917063c989828b7f0c0c1a2c345078e0f1405685c10bd2177434181f303e216fc8d945c18f2201dc08845bf8cb624c21a2c415068a17cc1f883f707ea0fcc2df811103ae17c448f45bf868a17b42ee85e907ea17941f9801f07ee0fc42f985bf0b8217c60f988ff0be223ea2e0c5c101761a4488345c183ee07c403b83370396074446c8121115916fe0f98977123e253c05d821321b50d1605685e90bca17740f985ed03ee07c43c28791022210541f883f707ea0fcc4bb891f0bea007c05d8077066e084c86c83770b820484467426f8b5216fa115c34513421e1c4ce413783e607c4137822b026d19064229164803300640e143678e5e0c541b3463b804657ca31ac661291100be3a2802f0e95189e26685c68c4b0bd49794623801a00240b641ab835621ba115c2cb045504062d78100857b15fc15e4621878a3752024c46d0091044e000811284db1e2c136434983ee0d220b1c5ad02c50eb61cf83ac8c3f181cb00427380023792002c791000909a61398268863b0efc18e461d85a64fc230dc2d32b8d0d6e1f2835a884b0fe4212461792665562239c3f908e50e0e1c187a2886f0f0475643ad875a10da309c3f7058d17fe9a2934a8153096c05445fd83ee07cc1b245f9915a17dc4a3438d8b120e3470e88a8871b0e349c789948bef3abc03b45f5929625243c2894e8be717a42f283f7142909064b889690f2625ca115c1f303e209bc11582411fcd17c63488213240117ae2f58dd8815b17c405645eb9332132c1ff84030bd517c62e681eb139915961b783072ca102b60568982858307cc0fa82c0815b173400e80ad0aca17c42f7c5ef122917c69a983cb0b2a071c78845658b9a02b42f8856502220fcc1fb83db0b2a075c48f88fb1232166c348878b09960b74b0788768be302b42e68915015a17be0f081d711a517ae4d089411332178e2cd82a0869f178c1a789988bc71e5c3c589a08b97172c2f189528b9f07cc0f89073210a08b484645cd840e01da2e0c91f039623d2056c19f0ea202b22c8c47513050b0620082c08ab31e1c70844af83ee07c41e6833688eb077c47244658b4e52d222fc2311bd50e360f281eb118d09c60cf827086db1644b0a42c18d3e0b021a7c78f14090d163ca878f140d09c63a9840325e9069e2ca81a6807f09c41a2803f22850d161a78345237d09c69098345228907b60f981f1230207b490a41cd8f0a39ea0e4c5730f0e4b6209bcff9045e46fa056c3f507964bd203bc5dd001e00842f681c9015a09c40e68723026e01dc1b6838d293a11d422f846488eb09c40078021015a073409b949d039217742f6872300ee0db41c689e912b626ac4758075021207cc0f88fbd1f823eb47d7875b04563eec7d884698dce171a22fc10b0a7207cc0f889b30e0e11a47de438d8bba003c2238021026e17b439181f303e222bc46588c1116e1c1c1c688b9085e40948f0822f23290e3645b85e5002e161426694272682117c08788a686db02b413885dd0bda07240e6872300ee003c010813706da22bc46088cb0e0e07cc0f8838d0b0a509c453867d021e11a6889822f222d0e3646488cb0bd217740f981f10d0222e432c91fb236a08bc8244077801e005c03b436d815a07340078021026e003c00b807702ff05fc0c281871f65073605694910b5222f40e8890a828f05fc0c281771f55021644988970fd61ea4af1838d081d01e62f485e50bba17b42e384cd0b6e12bc007801700f222a42d4814700ae07341b688cb1166233c3c4808484e302b445e81e5130507360f281db11b903962f485e501c9051e00b80210b520732072c77f08ea1dea061c5c108d2275a056c14701ca171c0e485e50bba07cc007801703e200742ac8e1d292e09c499584cd018601ec22280ad15821ba42968e3708320b0c020829501d628a423c8cf88ab3003c00b85eb00f6065a138d4db13b6275c3c289d2828f03940e48017004206942c495371c3a170ca4b855f028e07741388559101509c613881d50b8326744cc8785134109c648085c112350776007801700f5051e00785c7099a1774222801700f6) (ReplayFast.packedGroup 6 0x24c9a594ef099e3ce4272d34b279e1392267c9ed12ce133c49e44e5a9de066c2b984e509de23e447e84cf87a6544426744ef8a52100caa5895d13e2032c383860f1efd13969a5893512220f4c14c93e5035e097408f81ec899f10742118707162a224427944af92ba1ccc3a04499893212bc0d184cf0b3a184c48144cf834616ac2b9874d083a108c2108613131626044818593289e066c4aa88490e661c1c41d84f3020a1a5c95b44af93da14d44db4499895e1bec4fb852913d907a60f484988977272c29489c88933272c298852f0a5207ac45f89ad066625ea1c4c41d0846108424c883711260e243b144af932214a44c541e983d21e1c2cd85730e9a108c21084bb03664eac1c983b10e06552c2578760897707a43c3859b1392133c71081592a9655341c983db07fe11d42728067018a021c0da855327aa1c943ba889d111a12ea272c7870b36148c3928775113a223458a81eb12a90456043818f022a00dc00e44cf8a6a075c48344af895e222a25fc1d711f912ee58a8958895f21240cd890c83d322fc29d853703d2272222cc537139107a60e981e908b224320f4c1e912f50dde3308376892707a44c5448f807e1cdcabf448585f258e223ac15908e704840c844598b5a04b222bc1eb1315005e0f6801688a3048c0d9881b26960e5404f83ab03da00741c98115037d113e1ff80d1037d113604f842b83da4f92213c5af025b0f241fa812c802f0fd400b9426881307a44c24359939e0d3e1ac834f0a56269a1c5c52b01d50d3e1a789c90bb627721a7c38b08120d3c19989c8869f0d3c473440986b222fc29989a686b30d644e5434f86b20d3c2cb859f292227821a7c38b0b8e10244e4874f2ca60d3c21383ef13b206643a7842308421604406880f113a22548b48774884f06642118421120e247401785810e06109a1a7c4b90e9e27643c289d5099a0d3c4de44098b521d3c1ac85c72922387425c89e10b0a167c4e0834f8afe0d3a1c5c38b13090d3e20e84230842066404b834e86b3169402b835886ef1074210857d29be54121acc38b130a0d642d285430856239c0cc81db0396113404b874f083a108c21083770a9e171c41b84b909350dde1bb8408889b242471088ba86b30e2c226861311ee0d640e58e211241113646f89a303b6072c45a81a3120510ae2b785c286b30d6447b442790925722212c041003a10fc280441b8e22026a1d0c0430d590e2e1c583a0882f161470e441388ae11642ea800908891046222938a8813168c48643fd8c6e0cfa1d4d3d50a3e1cdc19f43a78a56073a1d0c1d51219092e98690df04950e2e0ef806d11cd0dfe16c937086ef388445f426f8b0a09ba1b2c5871c390d660ed88d0869f46dc24d434386861e6a19ecc7701762f0219bd25b208e08e48fb432984b60bd4af242c187ca084c16b82a8856f129430542af87ae3c0214fc6532a0d09c6289850f2291090e1e981b484830e7497c4011a292143c8a9400f801e0042115c00f09e104b6007812c844b003c27241f7801e12fa0fac00f097507ce00784ce83e3003c15b4161801e05820f6c00f09250776007848e8307003c20d4137801e1212099c00f08e504a6007845081cb003c22740d1801e1132065c00f06b1030e007838a8167003c21340ad801e109204dc00f082d01e6007841280ef003c2084041801e102201fc00f0751009600783a68043003c215401f801e0e8200ec00f0049005e2a881c2801f02b400f8419001e0bac4c1400f802e00fc00f85dd03e6003c0f68021044a0d3c2d28e01088a0774020813700ee00742b483930a1201e203bc0770b7e04a42b589888043005c04d85ab0e66039400f81f303e2090c1bf86dd0b8e376200ec22b016625a200bc5e5002e4cac04d801f03da04cc0c1801d044a0ff40688982803b007c0f98017004207c400e80c309de05c41208375131e144489a822d227d007600f81dd003a0b044c1837d0b7e232c3c488ce803b007c0f9801703e2007406581f68307007c0ee8136813700fc00f81ed013608941fe898301a204dc09893e48267007c0f981f122ee470c1169208813700fc00780210b52026ca48806d026502ce1bb88b2813716a400f807703e607c412185e90bba07d42df8eaf0b86171c2c2809b053e4afa01fc0170042164401f8183055e08941fe80b307260b1c0b88ded003e07cc0f882430e7e0cf42e5917306524462059c3fd003e07cc00b802103e209c40b8837f0166172c12186dd139a16e490541f78ac21ed2059c1f703e20cda04dc01f0bd21774007801d0d1202cc04d89290b82425a0c1c077007e164400f81f3002e00840fb81f104860cdc19e84af07260f3c39f836508ea50b41a781831c0216a42d281708307007c007801d0166026c2e7403f807e07c40f9801f048500fe00f81f303e200fc8859115045a446201fc591030607c400f913502ea45cc01f833d22fe0c9c2f641838b22007c194803f02ea060c8a1432983e20cf42f783290bdb01dc2f6403f803e07cc39f8369007e22c44b489730b7e1e544b645ef803e07cc8e4822d242117b64a989610f2a257a2c8c01f03d90ff61fe85908bd754f42f591f3045e41022f5c24904623fc22e6c6e52a0d03461ba80d10f2a25ca2e0c99d0cc225fa2dfc0771d5e11d22dbc2592b310d3e1a785cd0185164639a85fc869f))) (q (q (ReplayFast.packedGroup 6 0x15a400c844f01a207b4ac192ca8033053c08b8018802f36b404f8457049a123404f8457065e005c1c384ab0b0a0fcc0d281d30b8e106420a85c32a4a0e541cb855b0aba13bca3383c3230e12a49568195032e03e40d581710e3a1c4c05685df1eea191c15a8ac087871c0c1e1858103a6149c27e8501096a04143298765112a1f0c0d481cb093513f621f84fd26c1149ea9d84b50d5a47f401e819689df1d14159874a8957027c28d8456889b14f49c14387891a027c22b83f3065e069400b851b2a4a02c429d8687089a13bc86181cb070d113628d85a729221132246c457013e093400b85c717ca387222bc32f08ae123224dc09516ad12360e58bbc88af005c20b832f034a005c0e9809f0b8e106422b82f90dc21b9c37480b10a7612843a587490df21234063849b20d6072c5e9448d8b5252ac310873d0baa149a22bc09f002e171c25c832f2566115c2a1848d0f0a12aa2a1c1cb17a112ae1e1848d03962db4a788bb0891b072c5ea4457a5660fdc2d38c61082a52441e3844d83962ec45e38b7d0f8a2d5a197c09f065e0fcca878b2a865f005c04f844d082e16142e3841929b6133427c80c709360cbc8838457167e1e1459e4457899a0f2495d828e889b005c0e9809f089a115c59584190b8e0ccc1e4947f293a51e408f8117018e126c24684ab05f213b6aee94191015123627c9107065e1ba46078443220611dc87944578b5208941fa8add16421054a489525078e2cd4576854315951136a9b8b2a813f34cc0ef8d33002e2cac03684be802f36a40f08b2b0b2215ac20381d7002e074c1e4844d013e54341998bc717a2146c2658b57000a196c44987eb0f4a1b5422b931d289e024c13c8b7c88af2f445ab865b17621a1c04c86352b4209e4276824716fa0484891444d8056113204fc56b080e005c1e4950d03a615ac2038017013e0f241f9851b09aa1584246891708ae01fa2c8c56b03c21bec595457f889e156c08b941e8ad736a40f58d328ad30f4c4764561a9de4b7409095d4802f34cc00b8da88a6f4f3443c401783c22cac0eb80170a6d153e052931c8a6314c418b453783a60ccc37d966916da2d5c5e38bd5078209643c38537263a513c0498b7d162a224c3f581fb04e913be2778daa802f005c5b692bb17621bec5ea8427298e2f42213c787098219642f1401783a64aec00b83330df61214226842718d6365c6c78d99196a12ee13692ff1629005e27294ef0242027400b4427865e31cc6d58daf07da109a22cc4590975027e2c9931d1036509c04f811703da113a111c2230bc21754391917a8937126c5de428584a2573213fc27f050a0eba2a1c7070a9914ee29d8099012e2b2a29dcc1d012a2c8229bcb6d1762221c5ab45318bc2179c292c6a90f0513c63c8811089df196432d8c1c89cb047c05182de899f020456041d383a62a1a25fc1d51779074e0f28380820f074c08344bb83a6212a257c1d30ba511660e9879e87032a1c22c8380895712bc6d5438797a21e145ea4385878e0e1a1c0c1db16550b76348865909860b7444786d1070a0e04967443785a2096421b445988b212aa257c7851b5d12ae0e88bbc893702ec639445988b2089469940a985ea02a224cc0d12b89124e183896e88b311646d4448d8982361a0b0d31d109e047404f8161089d11a6a05864f2c4a0c5a22cc1e7150d115e61281fb197911363c387911b9911260eb81e7146110ae1868de2884f166c3c8952c8847476c96d918c884354d49a680692849107e0fd8371231910761ff85250386053c06844098b2a071a1d8c46908310e261798fe4870f0be4a56437787aa19fc220860b0c1e1da21acc60f08810d3e321802483a7074c0f08358862b0c5463e42c7aafa377c38d80250e6e1d120f4c15b0149074e1a789cf11ce07a41bb81e90976074c0f489d9058e075c0e7853512210b1e6ab81172aa64c34aa68087003a019c163437788b222fa163d507083a107c98684ab0b7649c2052c09f014a00720f4c1d313b207a4a8188be83d3594c20441d983660e4caa541d383d20b1c0e981d906ee14dc29889ed0c2627821bbc8d11186184c29488c483b3074c1bb88d1116a230c29488c50452076445543778a6e124a0e9c37703a6234430988c52cd214bc0e741d38a7614c40e983871226184c4904387884e26da1bbc40903d622d2163c1eb0ae61084211874d0b6a07a41bb888b1092066c163849906664d2c1c389811206206c22643778b7615cc1bb833303660ec43b08703275607ac4c8852f12f50e1e0f589a286ef0b1c0f58498858f16e42dd85b50ae61d3420e8423084212341bb83890ca6196427784bf070e2124419849b01264d2ca7793cf099e115c2948b1512ba249c16383d329350e1e25f85b50b7616e42778573071219643298377091a066c278854f0a86066c27893cf0b761394021809d089218141c3842b12210e1e2b985bb070e1d843818529162a550c257454f926a24f447c8529034624da278d331066607ac49544bf8b6a16ec2dc85730e9a10742118421097e024c24d883309e221222a1c9ed124214a458a89f708ea259a278c41d1e7112fe2da85bb0b7213bc2b983890cb20ddc9a594ef099e115c2948b1512ba068c25f4457a69624d44f3803b08ad13be2b983890cb2194c1bb848d0e9a107421184211116224c42488370936) (ReplayFast.packedGroup 6 0x1a22034c069032917e6a5b884c8acb18cc9a04363872a0d8a189c3130236531228cd1cd18be48da259c3cb0e161c6c2fc44b185a6549a24fcc850426344a1f4ce2f2a3e12d21f1c4b1096610fc243801c876b1c4497d43a9876a1462167c3a92a990a7e2b28259059e1ffc3f5829f04f50e8e1fd941087030f8c3e742db8d220b6c919437586f205ea114c375171506962be94e0824b0c34aeb41198232049400e402b9512198c53e81a5044a08a411b802b2a26059c1fa86350702530c54686210b8e035c1d182f72a1a0e5c32a43a38cd20fa433584bd0e9e18d424f4381844a08dc31a8a8f0942035c2e3422994fa069471f80b70056089411494c3151a2a2c32c82dd0f0a19b45234229844a530ca898229292e188450f8aa3154a2a542b78a59012e196433c41a58cfa1424015ca7d07020e6433e94bb070251fc01583c9044a390c049864b034a531c1d1874f28f2073c25e849f8afa291c51f8a5314ba0b4412c83c10cc2127a1c0ca7d29761a041c08685150a08dc31086648d0b19f41c0c407070208940e7852b15090e8e1f783a28d03069454683650cfb28640e58a2c834b52ec0d28a8c8cf31c1cb1a889904ad19b628d8687016218d4861466b947a29e450b8a730f8a2942334ca671476297c52687c51425199650c8a3f0f8a294a331ca6b15124e6403693be834b53540d24519aa16251428c46559e5e392c32186ec8c9f15f432c82dd019e1522325d537151d19261cb82611e2118e69398479207114fe026853e8c6718cc9ef82c28c6b026404b8a0c8c1b2a345358793151510ce2be843284f3196c00293cd04f1176e6ef871b07a253442ed870a8c030f14a3c45fd859a566a022c3d10e36377c18680448bf3176c6ef438f8b5e100c98794308657152c77542e3871e0caa13cc2e304f117de0f393b503d607845359669143117d60f08a188be7079c51645f183ae079c51545ef8b664e6a2f6c1e1142117a60eb8a208bcb075c51c45e381762f0a2eec6590cba2d722edc39d0089173e04b8099158d0e8e1f68a2282fb1e140be40918746024216ec78505b910ce3c98432834f173c2ed4033834e00ca125c5df049516de16985b68ad71e2c2b5459187c216420d5d4d1035513c635884f0862b1cbc18a42698e9a09a2042c3b5010913162c184c488b30f7c1f183e116e910ce32c9642886310cc21884588a330ed428c45db97fa0b441748c588ba71a4469b45cf85e20b641728bea8b9720847ec432f8fee0cba2e0c29b0f6e0a4a2dfc6012bfd16d62a893e28b6300f401c85008b5702ec63c438d978a02ec63d43458b56148214bd60b052d0916122900d045e474a122c2451ae50cde1a2838d0476091c8b84285866e0a1480c823d23b516b603f85ad048e08b48f645ada49e08c48e9438d871a46c22d5d0c10a39169e2a8855d0969158629e885a862f291c05d8a2c81b31be406c4305860a3e42148c2970c1a0a42048c01d0306024212ec25d062d080e24084772039044e2b08b94809f0bd412d83cd009e0a4c80786ed0a7a080c08945a3879a4ba22cec71f0c8a1d2a2c8c3e307ba2e422b5c4cb0bc5158605d8c528a87190c36e8f2e8a774abc14a43a982b216b41d444c7898e132c6b1451f817631c20a9c15d02a6147a293c2f105b22dc228fc183261913f62a99328897f194400f4285850a0cda25dc4cb1b3512569ff849489570f8c1f68c4489371b9c26c448d877a1d821e1c15d0785060e04e818289170ef497e44579a5a349c58a8c9288930e7caba83a282c7223458a8d3080fb01f40b1843b83c20c3e0eb8aac82c70c3c28d81628787054c00e430f80fa058c18794c703ae184ca798387870e2f7c3c88be0870f1e1c3c58bdc8653054c08b8190861f058c03e81e703ae0ca41878a232576075c0f38a2b0b66184ca6e8a39146e109ca63939a861f04ac187432f87460eba194c1d703ce01f4516816329e6058ca6383330c26075c95d807d06522edc5b38bb517722de425d8bae865301f40b18613298e075c5e181d716d22f042138bc4861f048418794ef013a00740ae819082c7075c0f58b9500fb058c1fa807d07a6105218bc09d012215541214163a74601f4043c5692a9a05642d694c1032a597408b801d010e090c2a994570a3d019e2b4954d02b2148c0b193d500ce154c00e808704850ad6033801c80fb01f41ff954b03c20a060f38a1880fb01f4105c1e1038f07ac582407d82ce388403e83f50c2654d40f081e71426283c50f821305022874348878b0d564802045c0170b2a08140e3888117ea55046ab81170666082c0ce875108321bec38884e7056a07bc373808b0b8e16c215ac017040a0a2e20c8e6b25c1071e00b8595040a0a2c9a981c703490a2e00b8595040a2204105965329ba2fd4b18828b21be12a42e3844902210a2e10294f3002d092e061869b051500ce2ca8032841759a4102c205097e34ca102c56b06ca005a0e9c3d5293d06ae1ea8677065208120d3c69f091652d42a8899b0e621cac0d38025233d044e08982c2834f030c98441a5aa8a092a0c1c0a3003900ce0d5840107ae06743a894dd03065504a8387110e2e00cc094843b26a203ec18b90df034d060e1eb95410cf6060c38881a48357082c1158e09034b04a43989308815b18e439e4017802e2c4c00b82eb1a65027e1ff825b07a6)) (q (ReplayFast.packedGroup 6 0x4ea142c30706e204320c6c1e703ae28ba02cc2e700b24e8a0b8c18d159502be1d6865080b310ac057944f29de4b742a8831901420ffc02c92ca815f10aca278319015e0a14a7795dd21be0484092850b02e102be215944f29de4b742a8855302420f3c0998197006e4f6c057826103220464abe83e9085616e4a278d6505ce075c2d9868709aa4aa40f58b9d169e196c5cd417182e206421f4d5cf0c820e741f4442ba57a0b9c18c8aa901420ffcaa582050a5215aa173c2e70bed0c8e0f38a2685cf0f1418c82e706460fd4050954b258254342158c61257a10ec09092dd289e0b7c2a8959700b34f6c02c443b8eb2005c21d846903c22cba234c759002e001444592c30a52078459d8e1115f510ee29481e115910c8e136843a85cf09b41738ddb06450b9e0eb84b305cd11260f08ace869f142c1a743e98592167404d413382420f3c0ce830d07f204cca74434f82420b7ca2795dd21be04940b8847286230f4438d876b0aa61da43a18311069d0f562b98575159d0466a77944f21be57740b840bf860656ca05ec71507a9016605e80bf0231013696582612739012629f804d009201621eac71f025202d2099c2b902650e3e1308eb4870f0a1405081d703ce37447218529145d0cde2ec85d50e790b1e3268682858315cc5984285850a02840eb8bbc850b0a1413f80a105820cdc0eb8c6104fe028403e82c707d20b9c224878703c20f5219bc1d700fa0cdc30993b1070e1e2c224438783c20e3a19bc07d0bee15c46b294ef070e024c309833717ba2f842ee85488893078455c43e980fa09b42fb43879aca1bec1c343d5954e221c55b438f954e2ae455a83ed07d10cde4438b5b084e2d7a160c1d705810c6e16893ca85830a1405082c100fa0c6c0f0826d15550c6ea2782d285cf078455b42d383c22ab2150c2a117890b0605085f285570964169853700090a863488bc0851309641669518850b07ac05081d7172909fe05081d716d109b61e281212a1e0b7c1ce946884bf4b742ab8121033a0f141f8830d051209fca2441198232065a022d4d1008904ee55d82e715c102863428621188204ec29281eb014209b4155931b1bda07ac2d98c9b2a521cac2788c9d07aa097a136c26d26360b02136c2371929028609d86790a4a07ac050826d192a0f1c98f93e5029e100c2d7957528621d4c0cf838f096e0ebc197853084db028409d803b0d09029e0cf856907a6006442a95752b62112419781af075e1e0ca3885d901961ee2050c525198a04ec03e867903d614941558c951bb6005c2cc826d0b6619b466082a10ca60a1405081e115e6109c57340a187ea3d04b1580a7014207b4156c5ed03290a1629481e115d509b633c813b03d614941558c95078e16cc95d8285016e1aac26a943b059633143368cc10d2209b492988a10fea1e94156823b0da50aae09d852503d6531c64a428589ca09740f694248277149414282ab02760c6a160cc9b0f16327a09dc1eb0b66292464d878b09e2327c09d8c9c85570a1433c852503d632541559431096e4c7ca1880b52666032c20c864501fa08242d642ab850a07ac2928c951bb6179a142c2850cf207ac292833708d21a246ed8e21002e16bc20185b3040202d431893451de61aa415584890d1e58ac160468f8a5232ea344c1e115c911a6142852503d61bec64a43378a4a19e4142931f110a50c425b80cb0c8a082419b42858d0a14941428a490637078457442858d0a376c1fa85252a1e0a14160c1e1157a2bcc4438ae6850b19e434283f51baa0e5420c94110842543c29282c10aa2157418d8285066e1ba437292ad28450b0633c868507ea37541ca94112a1e38846ed80170a4a4b2c05b81e1157a2bd457182591c224b44160425f8b5e100c3a9819f1da2097c23446858a4a1a060f58c948cf314940f585bd2cd23252336c4cb1981186625b88588bdb5584a1245bd83ce17b22d6c5bd0b59179e662878719850a160f194810509146610985188ad7078459443e985a60fa2292c52503d60784310856a8bc34b74a27812129de028c2a895d12b2d15ae58281211d5215441e780a326f60e74ae7452583d618849d044e78cb615aa258c26d165d09961ec8264884b079c52943e98b361a4432e952a86a300dc9e341c1896e4ea20c9d3e5029e50c40d185af0ea6067c2c984510326023c2b684e70bb217842f3872b019614920c6cad11c222afa051c12129de3aa4051809d0aa207b40e095ed03190c8e0f08b30863f446c191832722fa54bc9164265833e1d4c20180b51bda50c413293e484d70c1c1dc881704d61fec19643058b161092127c305046a093c844426b8e9a205440b8809111a09aa13bd59d04ed0c6e34583e885574fcc2ea930a84d305141a886a084ab0544b0b423d84b2196c3a6823d063609a4258423d8e9a548c18f823c842f085c155861904a908f6a6b8276846308c411e8fe082070e54081466bac0636d21abc00d001205c2132c26506ad092636d80b4846319ac11882491fe919ae8fa822f208908f68b7823d235d18e631c866b048e08b48f9466ba35a08ec8b64639a4b2462411891d684a319ac31c823b04a23fc231cd1f304724102101c66d040618e2336c47108fa11fc80f466ba4b2404411e91d68cd340e4235902a8ccb011c222466383f62d6232acb5903f62dfa31ac6092a72) (q (ReplayFast.packedGroup 6 0xcb6196831306550cb61898dd0864b16ec01d8058862716ec01d80048573531c13641c7838e0fdc34f82f729f20ae4a86401b803607ba10fca8117f501e603c821e85c7036419b874885bb084c1b89086836f1a2ca4281b68467379c4188ea28037006c11942db80f21d2200cc19f07a655d42b48019065d0a7eaa08703053d0b5617a930685a70dc424942cd860e09640fd821306e23a9c1c840bf877202fa163c2cd03f609643a683e5060e0dc4a91875b07210b0612a81fb14410ae61cb8f2e853f0ecc9868d570126041414f404d809a4d2a13fc20d1a7109a602c8a5284cb0f7c1ba42558082028451240c38ca2030a125cb7116e610cc5b342118ba634ea105c5d318a508061d982d5295d07d6183837103e907de32c836f29c10526183814883eb0f9c13441f18b160f8a0f6c78d05b507263c2864e82530ecc09441c78baa092a0dfc27f1885010618c8386800b075c0028041037e0ccc16941bf837e00140eb8bba837f001429a81ce82e32ac42948aae82ab075c5cb40bf84b20b3405f411b877207ec08d415185c609d209dc3df16e504a61ee933c82370dc419640ff894e1402072c3932c2501060eb81eb0081032e1508b68817f0c1c1b88d7c80ef05441894041800a2e5200ac99707f2095400e4005800a10ec00a80bf1bd900560028041286216bc03b84b701424f9400a843b1c424c7c02c85b309aa12ec19980b1040242fc31d925701c2084481f807f105a372203bc005035a010600284030b5e10ec02085ff04150106002843b0082048c0fa934b0086032a020c04100ed032e072850480ef0994002404188760014201949f072a02d46f683b50c7604a200ac005008210ec02c85b3033e1d4c2d784032aea4f940a7801509be158c0658201035a18ec03b93452c55010621d80050b5e100c020934b02064d12065c0cb0e3a191421e86710c2a521428240e581ca02d205fc63b0195010602080050236016405f83d927ca100c3a9819f01fe4c42020c005023602fc2d794b500b20f6400284030b5e1d4c21d85b327ca162c0cf8155029e03fc00a82b9075e158c130804103da10fc28295bf0911046e6f68004817f00140fb843a802b162c2b684870609001600280151c4210aa00ac43b000a08140ec820a800b001400a805908760ccc34081232c9207ac670934b024606cc1c98395075602fc08ac13d050902fe08a81be809b048c2c793d30a021c7476c4015800a10ec19981eb1a7500361ca9410800b078456381e10416001402c83f508320bdc6ea80a1072a50442978af715ae07ec1b882130845001621d85b3001a0014a8183330d0e135400a804d03d6300a026c687002a013426092a903d619846a7404d83d634aa00ac4cb255207ac00a8bfb0cb2301200ac4cb2552197426592a903d6196c696400583c22cbc006820b07ea4cec21d8b330976013457c815710aa553c0ca855b0aa202dc0378015000a2b1422482dd1575001617480050f5a03d42e78b1c809b2ccc2398e11113a22340028ac52c3a1122002c88d000a2cc200ac1950b620052006c43b08a207840e383f5267610ec00680590b66013405f8af902ae2154aa780150aba4f1cb15865316660b0456383b916621d8c44592c305cd02fe0508ae302ae0052006c1e1087616cc239800d15b2046c1fa933b1e822ccc0268e11113a228444687f502764b2c2ad8171284a1c0c0f691a3031602fa0b8c17107aa1234567417183922cc209dc0b7079d02fe2c585b32596156c27f80bf087a58ac1638eb482370d0409d8b04801b10ec2d9804d002a07c41ff85b3087600340268015029e0344965855b03da0e3c99d84730682142c08d80bf02e20f545678703091622720f8c15500f5046e2d9843b009a0ffc2398059032a053c0f680d1071e4b2c2ad80bf2a5e107a05fc059263238bc25384c700fe02fc19290e701aa403205fd03d01aa43f2026c00b0012049c21f81f109ae00dca0b400d88760d0402c80bf0e320f64006804d002b113c00a811b00f6063a026c3ff033e053c0f680d128ba0132006c05908761c641ec871d07fe162c0cf85b300160034004843f060a51742b182b90d06122626b84ac817f10ec1a0850b091202fc255844f023613848d144ab87fe053c41680d12346156c96540bf8876122405f844f0236063a05fc43b09120ffc1a08155029e07b40688261017d1226093843f0a0905261b8814888d30ecc234443b887612ac21d8489034612c20c9c1030325122621d8489095759a40f58d308933040c1ff819f0ea2355c2ca813707ae045c7888261075e5174aa04489887613942598499091214a4045843b2a9a552c1c98f0d0aa6059c71084ab0142166c9ea87250eea22744468b1503d634e2244c43b09660abcaa684b0836321540ab84890aa2047c40881b0893310ec01484b08207206c081814f093207b2081c3ff089e070c08b80190ab6040a272c43b096607ac2728e212a9a00a46978c0718b60abc4438d5089cb12c421d44b38876164c258954d2a9600a4b128393036a597405244b18a52022a244c85502ae15fa21dc56b03c207ac21d8b0488e70164574446986de0e02132c05904c910ee1fa8e210a524cec00b442b9bb6005a1f4c1eb15c90a261f28288879f2cbc2db8ac682770ecc6288b3302760b9c98088a485cf12c456c413b85aa) (ReplayFast.packedGroup 6 0x146d9408380a200ee00288388067020c63c8051010604ec01d859f03aa2f74348878d00661dda01dc051010600ec00281d517b1020e028840707ae020c086947d2a6e31ec0ea8b710a4e1e3402b9507068e591c0659232821b001463a408387ae16540288407014251f40ea80830ede167c16c95070ca6591c06f8057068e031c150833d21c1037e6f881ed09720d1c2e2408380a202840ea83d728fa101c16c95072a6e591c02b8347018e0e3406590e080a3020c08680df18f20144041810d01be2f0c1e4947907da1d3c0cd85ab298e340418386a12c7a30aa06fc3c928f24c349a984092bba4d3498693530812577418c9553041210642e680de821b020c1458c7900a2020c14583c9021a2f74348947902922e3a086c05101060a2c1e480bb28f204344518d00821b1a446db408380a2020c13f80fba576069c17f80898ede031c355820b02264382041c051017a34e43b783190b2a0f5ca81930d1aae020ca6a8f1101120346a8386672a8218241eb8751033a00fc388864305b6029a041c0051aae041498680930b2a167c3a78993173234a462b8d3f03360fbc05d84db0aee5504a8381ef03fa1c0c329808318020ee4168825928da09ec18583090fca1fa43e387ef109220f40de831b090613cc0a18693086102f6a5d80a0814f51c42024059818e1aac10890e080a3014402c8051079251e40ce87512a82541c9868d5701f60a0c1d783f705160ec403e40a1800a044203ec00517b6321424f8d13017607d202cc6fb1b71014669d95370083001469a403baa6e36e2002c1eb000900ce45287a9040100160f08005050200140b88041071e0f24a8681e70b76014495d805914a6014498e80930792213c95d803b0eb205b400b85bb0a5200cc03e80a102c20474227813d04f20a1467f40a184f22a4203ec3c9109e4aec2dd8a4102c2047451d8115089d00ce0198aa304f22912028c5bb00a209a41c48a5280a300ec2d984d50a821d640b68017079255cc1f9819d063214a428d891700fe2a142c7812d0c923c44786855f284a0ebc499835d048900ee0f38051035a0e2401d40518bde1d640e380170a520634423809304f2146c18b4041800a05c41c781e7148e03441f680a1276601443ac816d002e010495d83bd0e9a545c2108a3f04b229745388559060e084c03981fb113a08cc3cd405180fa014452381c70eb2005c1e485bb0a52029c2c78847090a545c78686172849029e53f8887090a2902050c1d704a9014602893b9038e1d6400b85bb03ae02f417c8385038a0c8a03ec1e700fa05b405092bb263a024c0538a470eb2005c2978a3d09ce29da053c03314962a8c1558a44814303445238a8b039229f203ec1e70bde1d649dc8313257617c40e4805180661792002c5bb000a0dac28d836b0b7600140b88155298e0c3c05080a7070e16ec002875900fa005c028829915b62b4c1838371021a04f4a128191032a049c9fb4299814e014418780a10b7600143ac807d002e0a6467f85590e4e227c40182d2853316ec002830f0eb201f400b80a1014e1a44297814915ed014618782e70b7600141d183a510aa15442ad954f2c4a12dc0ab80a1077a0c641e38573113a22343b087630e06194c0c88195027217b427f8051053105561b585bb02e21d64002807d002e4cc495d82c106ea028429482ad1b0a16ec3ac800500fa005ca6385bb02aa2274446961d1b4505560aa8da30ab2072462542ad86ea055c42a8551055a2202160c36b05820dac0b881d70b76001495d93310eb201f400b83910a522eba1c8c1d70b7600149988033070e2f3c5b58427298e2f2a1c3c5bb0eb2001403e8529002d0dae0b88b050b760014998875900fa0e1c00b417182e22cc41b581e715190dae2dd8005266201f404585291b4905c60f3838f06d628646ed81d70b76001403e965302e10dae1c7836b1bb64ed21c7cb0503ce29ac2dd8005266201f404583878a5234c21bac5bb013e00121b5c5bb29e60012192c2e5187d05861e48160858316ec28d8004838b0b5c393851882db38842fb41558066369a068c033151d02f62dd81e71456221c16040a7966600ce05387530b760dd402c8033033e16bc20180a127ca50c40e281a106d6034403e816d017a4e1a019c375006607ac2d984530b76016403e8205079a0c940aa437583d616ec0538033070e0dd41c7800503ce293a1c7c0a70142027c2124375814e00cc1ba438783c20fa21bac1eb03ae2dda053c1eb03c200cc0538b04865b0b941788b5a864b06cc49c40a783d600cc053807d0b7600149d040a780660c9405393a0864b00cc10285bb1272001499881558a520552053c4030b5e0c643a985bb000a027c05342c18b76001451041c78b7617dc03e800482770f8409d4033838e146c16085bb000a016401996690b790b0601981e7035b16ec00280590077075c5124033806606b40e34033838e16ec01d851b000a00cc6e8403b83ce0c640e3803b0b7616cc28d80050bde374416085410792245c18b827903f6024c03f931d09a90c5e2dd80050bd1071e0f392b5038e59a42dd80050be90c4e2dd80050582075c5108a350556221c049931d0be10b060eb8a36838f00ec1fb81c7079229520e3c5bb000a282a01dc03b038e079c19683c906260c94b348917018e16ec18b90d503ae0b02197c5e318f1))))) (q (q (q (ReplayFast.packedGroup 6 0x14042804100a20ef4006807d00be040c0548f2701122e2c5ac836f05ca05ec041838117921c0c5ed81232346156ca5a408983aa010202fc00501120754051805f19ee367c60f82e508d1017e002805f17ee30ec17584688147152c0964089800a0ef404f929903aa2f6c5c58bb30afa0524998963680fb0014006807d020602240ea8bd7065a2e2c5ac81290cb620643d28ba5099218fc1534089a57601f6002800d00fa027c0448d8900bf0014b10805e811300143ac8d9d077a30dc5fb8c1f05e20dbc1ee81a480fb00141de8f2703aa2f5c5c58bb305e201f2042c00d036200ca041c3bd081e06242a3826a80bf0b943308099010a5412028c0051b660014020800d00a2017c24c80a1041a5504a8387030ca607545ac8b8b1766270c33180990562046a02fc005001a06ac0884051800a003409b8c38801b00340288eaf188200860288eaf001a142ca9b8021011208941e4947f293a10542e38419022e0fc427c80c700be020ca6384cd09d9020e5bd80bb01063302044c0510b1238740288eaf001a02240ea8b7a81133abc64a405f80a254dc757800d198900860288eaf001a0084661858917ea0ec4145402180a23abc006802106ca330a010c0512a6e1624757800d00be0f4c5928021256e02d41e98589033a1d4470495070506029a02fc0a30b3e0144757800d016a54dc2c48eaf1aae4c34a838653050603440d382ff0112037c0ea8b8080431624757802102b6065402f83690e7208ac05acb8303aa3272051c0512a6e3abc0068b8503aa327a028c005001a01440df8d65289e4b746418c6d0aa215bc05a8b6f10aa17840519463189e315c5f48c850e4e3c141db86610b3e1e240a68774816b00147218c7f25ba15bca278c6d29de024c6b28c8303aa315c37d82b9190a32042788659098604746278e11113a20d4446849d09d61d72028c00d00a202d409285e1005d049637d812505720282092c00519162dfc66c80bb0d42228c3e686910fea3354a63828917e102d60288033024a513ca7780a325ba15442b79463027a010405a8703299e39ba05ac3b705b202d43c48127029355c43b0413d800a35946d94125801a00ba028d51700a1047612f812480a3003401988550aa24b740174033800a30e2017c005197d00661c98f0c801b00bc036800518ea0014006811d05b200cc00c878900a1006600280191b6902d60028d9f0a9a30ea006c0050032047416c8033005e003422893fb000a09946d0400d805e02d442a85512a9e0fec0068f0c816b21542a8954f2c4a055c121965b03050066002811d006600bc18c875303264c7c9f294310b5e100c05a813d016e4d143468ded26961c9400c8da1000a0b641ef870702760964727831b0bf233da09dc005184d049e0028cf7110e2fda08ec005005e59a469a407d8afa07da019c02f00da001463a802f00da001401780331b6600bc2ca83d7014208341078f0d2a9e00141078c27053e33f2028c46919f900ce0028db31bb60102017c03300a201f4093813b2a6e015c2e3855b099a013408e8789005e2dac2958b64823b2f3c2958baa805f00cc028807d027654dc09380570ab6171c266804d005e2ebc2958ba0805f11640e7857d05b200bc381811c827701f4096c005177d049e03e8051080e00cc3ac8319024e048c096953726ae4cc422c8143012627e417f813b16ea2dc45a584690cb62d8407d819704961a1c01b831f010904eea9b8143266204ec5ef8b5b08d2221c5c680fb176904eea9b814326620ef45e2846929d6227445287a906fe186c09d80fb169904b60028123080e0ef48d58b6f17ae0b643c9933126962d6417f809304b2196cadc83a9064e39e411e412780fa014401981272a6e050c0968b6882871e4c3c48bde825b0144019807d024e54dc0968200827704ec0a18bb5110e2d6a0a1d4eb0392227430d8b5082772d7c4438bb8825b205440b92c3111a2c545e794eb1795049e00291ab17922dbc5eb87070af20b643c9811d86f2062207dc12301f64d5a03ec1d500a101660bd8bce80a300cc3ac83190a16014402c807d07920ccca9b94790832171c37482e280fb016402880570b8e156c266804d074e34c202cc00500a200cc1de8759063201041e48333298e1064a8786fb28f20b2c1ed891700fa088c02c8b6f17922d645c586630e0e0dc475582cc80b3001408e870718fe341405d8058823b04740028c4f17d20514183872706e2046c43a8354823b001405d805919f9045600280bb18e903ee03b81e9032101661f5819b077a1d340a283070e4e1a8445187c90f9a1f2c3cd87f510060a941ad40518142014421c92aa80a3314c050805100b20ccc07d8bcb0a562e9a07dc4392a6e0f240198057082a165c1a383db05422f140e68785113a49947be861d16a5016602880a100660ef45cd9537173e167c07d817d1725014605080330e9a066c05d83eb00a20f24199947f2a6e024c20c805705960d1ca3c80c70872016467f83070d421f24b1d8c2880b3020c6d387070af2016461640838d221e14883405984b25692028c0a1006654dc02882ff034e02ec02c40519a6e4aec99885a1063234ec3ac81c9039a1e1497f8456806700cc041811500a2015c2e38ba90ab61334026852b179901460ea8050822b020c0198051080e0c64a9b930d1aae541c14180d08227) (ReplayFast.packedGroup 6 0x4ae2e78211025504ce0e88133020605ccb34814c8267074404385db02e605941e5950d26a6076c09996690292047408c8ac70162047c04c842103e904ce099816d02c2058c0b3819304b20b4404c83b92a0e55046ab830706e6194c38181052a01059620482370b9105461d28164821f0bd4996408382a6043c094801d010602540a882570f821efc3f587fd07060cc2115c76d10aa114a0a0c63308b504d609a8004827f04fc0a08b868453160ca1c9490826b04d40bf42258076088a0a8c3b902a206a2111c041043f077c03e421d8e360c44333866f0a060d243a54219801a11d410242118132025408f41b584ce06d2107c2670b9e0254586410b82161042105c5cf043e0254581410ba716011c9b44109998204240854201897a13246c541f787a658ba053c6430c8a029a0fad657042607ec838414d831a076c09e40fb8e9e1d3407d41498306076c0a641218242076c0a441ef813219849fe843683db07b423f847d08ce40b20f6c669090211b494641eb830e404a0bbc18702ee453a0f4c2712495079e2d2851d0aa6525a0f0c1cb165d042e660810b16710776305853a83b31e1463c41d783b62b1a0e6c1630396060a0bec11b039605f20e4c1d1025904360e4810c824b04cc0e5812480bf017c0e5812503f604720e4c2f70141071e0b381cb023d071603e81cb025905463e087bf0fd61ff40a841bfa8f20e541d141bda3d6450428a9204836b151404a8b26836700340d8c5c30b4a022a01cc039006e0b7a0c2c187030a405a0d7d2bb0ed900ae11280a8800b001401541ad800a38520d5c0051b39069e002958a834b0014ac941a3800a25aa0d0c005146506760028a42832700145b7418d800a2d0a0c4c0051b11060e0028afc82fb00145e4417b800a34120b8c0051a7d05b60028ab282cf00145d94163800a2e2a0b0c00516fd057e0028a6c82b700146944155800a2fc20a9c005193105360028a628293001454f4143800a286a09ec005153904de0028bf6826700145ac412b800a307a094c0051801049e0028c30824b00145664123800a2c1a090c0051689047e0028b22823b0014577411b800a2cda08cc00515bd04460028a88820700145ec40ff800a35ea07dc0051ba5037e0028c3a81a3001465440c3800a304205ac53d283102a62c492dd0075029e3aa8757003d02960e58ad8813f1004a16402d872600b204ec0051a9502460028cce811300145fb87271869021e0028db080fb001459640678cea0db42da83a1284500ee006808b0a12001401d8d3480330034045954d0032552a01dc00d01161424002800d011600ec0d188388077000c006808b007600a403e81d902ce0224043806702250226001800d01160224aa6803a81130014157820d0221021e002866a810b129ca2d4083800a27fc600407d800a3c8a02fc0050ca90146002964c803b00141708c00802b00146b04003801a022c28480050006531c0884003801a022c2848005001a022c02f8015013e096c2b492bb07a6007439b811103ba0bd43128293013a0014006808b07860654268845b27ee187caf5800305d6437406e920a800700145cc80031a3d0076002800d0116017c028856904b60f4c0d98329003a027412181af09fa062c08882f50c4a0a4476a86e301b100761e1801d0a46065422a845a80a3054c6ab930d0a46045c0288182802b15a41e9873b02be005427e809d0369019e002806680bf0034045808700bd019e63a8cbf1b420d2c67e405f801a022c284800d0116017c39d8569018e0974002800d01160f0c06381951dc657ac01d807c80bf00340458067018e0034045856904ba0f0c29184fd04fa0f4c95b805f00c2065203ec00518ae2e6467180bb27d5017e08f8117012101462ca845504550136760801e801b0034026812100a20fcca2792dd07120b7c2a895d300b30034026805107120d3a028c04d0242003402894ef289e4b742a8805907fe574a02cc051009a003409981210a1604640c84051800a0144026800d02663abc090819d27ba027ca7792dd025615442aa855700b2017c1db81d505d62e2c1148bdb0f120e0202fc005009a3abc69a405984b6100410c81a1086a4d6c14680c280a30014028804d1d5e36ca028cd65009b0034653804d00b201442c481d51c3a2dea02ccc95009b0034653805900be014402b855b0b8e133402685891c3a0e2c0ea8bba80bf014402c80570ab6171c266804d1a6214ac68d405980a254dc2c4805f1c3a015c2e3855b00fa4aec5d1808500b2020a042c589024603fc9a540839a7634e467080a5014d016602c80890109016604180a900b102263c4878d011102a60ea8142814b1e1469b4085814a0212053ce1102c6227202ccd3b0b22020c681805905e20c9202cc36f03aa0162052c1d5065a11a2051c5a9083902260ea8bdc810b07545c3405f80a2162402b855b00be048c07d9331269614040cb95dd2641017e02880570aba171c2c4800d00fa4aec40d8ba30606017c9fb8197032a003c27791fd2a7612d2041c1d517c101f6a5d805080bf54dc02f808300fa0e5ca3e408387f2017c15f82c5260a4c0ca4787230e8e0d840c88195023e01ea03ec81b014a01ec08b819680bf0fe410e94150ce501460028cbf00a2329c0064051800a0034028804100be1e240ea8db5000a04442a58bbe80bf)) (q (ReplayFast.packedGroup 6 0x59a40964139a8b60772010c29d004104d61e0827682674f2497580d082631814332412b840a594c00b412988e20052091c5390029047e1028bf5002d047658481cb1735046e5c981cb1605027606581cb165e2ccc34881d880cb00142e384cd15161424325947f000a171c254834d151a1e1495d8a3f0cb659a451680650682022c0b5814522c50196a8b8a5c80ab0154136805500660194006801729de553401481c080ab086c08e806502461ac400a812b01623d4404e8055023e046c25e842f09a242aa02ad591290e071c02a817d03de014204ecf51023a04ac05880650252005408f811b013a12f421786612156126c8574129823a019400a810d0c42071c0be81ef0291048e00a812b01621a1c0d584d9040242f208ecac7024a077c3108128822706d461140ff85d60bbc16b8c5881f70174aad935f02d103ae0cb817f000900960c7802481af035c0ba81811f8d035e88481791f71034610180148003000414d92af094621fa062c4fb28060afa056cac703b60672048c9330c4602aa03ac075002902360f6801480a7014c00a404980920052032c06501220232049c1e50221024631093a6811b0194a6e85c880cb0f443a8809101260fec762954f02ae023403281510189024e3ac80510d620282048cd650389023e217801480fb023c15a405b84a617f43f387de80ab04347f28090808b433c1a89074807f04740fd83b910620a740378ee3010e060c11982c722e100e601c81cb00f900e601c931d09a100e6040810d053a04ec17e86b100aa0034045803900f6018402e83c928f2044c02d81b907d61ba425c82cb00de024c07a87ab0f5a1fbc40085230e4a030c0568045007d030e09b82d302a902b63f3825907820aa4116827480b7043414e808102760bf41e2829d0372558c1f5819b0d6204ec0e5860118c2015420a8ee3022603ec1ce95d72b6e054c0e6813104b20a241e080870fe243641a190c6808b0054086806100b602ec23590e4807f01748a5805b21d206ec0964015802a346c0228a71007e059a03cc1db0009019e1a28748808b00fc0228419039e0fd40ff8e3f0732053c03382f7096e0bb49b04067808a171c5f280ea808b073c05086b100aa03fc3a683f52a4a034401f8b0f008a0efc0cc8095049a3754099839504b207ec1d185fd0246339a02ac759079651e402840458276030a01fc03f2cd2073a01fc0151a35006e25b93f6802b00540e785a900ae077c5874019808a1d64358801900a2161c00d836529aa081c06b94db02c2525c2e3803f0df21d2c3a48717295202b422080670dce0ec4102800d01d6012402a94a505862d049b040678eb21ac400c8051007e535406b834d0dda0bec3ac86b1003201442c39325072e0e4ca83801b007e1be4a4b94db0e9202b40b08365040e035c1648b4126ea04e49b0405996d6072c56d403f8eb21ac400c80510b0e170c2ae85c701ae191432186e30b0e00fa022c7590d6200640289363099a019c700403fa86e4c943888397097d00960a380048037006c012803f0eb21ac400c8051040e133409a403f8e321634371874a804b1d6435880190b8e014200cc0790cde199c16d80190b0e01e43718643004a49fc18a40198f02011401f86430032006c02c961b0409006602280790b2a19dc33a801900350116022816480f3541c03c94d502c501e60c9817101ae05b49a9867b292a0e541c983971eea01e400f416d82da07d438b817305b501e603c82fa83eb035c0b986eb286e13420b6c16d2a0e161c2a88781045505b606b9507264a2fd41cb86510aba08ac06b9325072e05b20d6d0650a2241620b9c19302e2541c06b86450dd2190c00f878105f605cc1d68587281a19420c9c711062a154c3b3417385f6098c328855d045505c6a8380452caa059406b86ed0c8619142c39437264a1c441cb801f02db19440adc55d0b85035e3ac86b102b6014402280d70c861b7c01f965502cb08943b640d78eb21ac40ad805101ae19bc33382da81af1d64358815b00a2541c06b8163827605940fe40d781ae056c3ac86b100a21bcc3a581630f020bea0b3c1db161d056e2e380d78db2541c3ac86b102da014426694d501ae056c2c3858d02ce1c5c220834d02c61b74370817082db059c38b81630db2541c2c686dd0dc259540b68587099a535406b844102b605c60b88055945201520b8d4972669056e107893e80ab056c02a4135810204d20b6c6e12caa1b64a83822282cf1b64a8387590d624db4a1b876700a205962a8822a82c71c5c20d41618e321634262937d0676171a0afc44506a6110a0adc46108d648620a9c1250277531c0504133821a106208cc1fb0275021e0c182130231018e9f280632861020e9cf800480a3021c099811300a20014041820d0285020e002935303be057a028c113010e01440a994c7010e044c02881530106000c11141538106089420c8153001a123c0454153810602c4095822505960f2c08696571bb602fe09281ad00be388c0a9816d030602fc08e415384b2072c1df816302c209d4091d4990fc9020ea68821d1bbd0146043811326a6536401d86750b1a19fc1b6811b00a21c0c10f81230af6020a08dc11b03be05c2028c05102460eec0a94115822a04b208fc15b03be047a0a4c18d0396040a099c08702e604cc089876d02e6006a00ec2eb0039) (ReplayFast.packedGroup 6 0x18e2c184dd299a01f42b64061859610640d3802980520b2c20c805080b70bac17782e1180500a60148059859610641758040805300a407380ed07fe0b2c2d494ab0146016423281c304b6535411b80c5002e171c1758ce11a761c9c02d833722720b5434e852d27dd016e02d80370086017e81a814f204d016e7ca803d279242c40a790b680b30b2c20c805385d60b845fe405185d60bbc69b4045831e047417881df156900fe3138139007e38742a982cf02c6081201fc11b011e3e7c2268f8a8073169443f4011802214440f4402f83a20192010c0530c4e0be4165810d005e0c6402c805f007209640108e2100f2022409b80c306e2084c40287e300e6094a010c10d0072096417c812505f20bdc029802f00be008402c403980be0164017805305f20bdc01c80790042016401c8079038900e602f805900a200bc18c805305f20bdc0228021007220c4a8f820928ce12dc03981151f4d00e617c810d00a200bc02c805f06320bdc1658039024a01cc02d803f012a4ab405f405b9f9e084c0e640399dc601a49a64021821a008404583190b26509c08b854f02ba0f240db812d032a02ecab1803900c201fc0a990d0808b017c017831905f20bdcb348421008a066404382331d4603843458e24808b01647108051005e0ef43a6810d05f2011409b808907ca0c1ca8d82d2808b59a402f8051005e0ef43a6810d05ee0b2c022808703060f941838371293258ec3ee87e50fe2094c2fe80cd0511011602982f707ea3d04b34805f00a200bc1de874d021a0b2c04a82750fca1fb4a4c87c304ae05ec2c58045034a16bc03180fd049204049a281f0808b0be4029802f063201441de810d0e9a0b2c02f809504ea1f94a4c87ed0f86095c0bd85070b0206a40d187e90fc21fbc18e8809042e0c2c19081350cbe195c257807300b6085408380b9008a3f4a044c725011237b406f407985ee06fa02fc2f9023200ba02cc10d00b259a402f81a1017600bc17c819d03f60f2418c80530b2606dc17b808100e6031c7cc405f82d20166028802f0632043402982f905ee0b2c2e483f5065604841f68059015a07ec02f86e7010201cc7e980f70d1608242d395ac80bf0aec03f80e901ba011403f80ef1fa501663a6837b033a050c12c80950b020c72017c02f0c02017c02c82f905ee01e4b3483f5230e4eb4ab7809080f301649db405f805e0164029931d0c42172202cc05900a6513c0174059805e54941fa81c480a31ac402883f12a1e0bdc029935300b21ac402881bf0291016609e814d2cd20744081405380a6016404c82f70d62006402f8051031a06fc03c405f85ee0be404c80b10312173c02c8053021a030402f81710cc210dc3f68813093a134485e86e502e642ea060c62100b1017e0eb8155000a06fc21082dd026d014e2e3818905f2026405885cf00b2017c17b86e900e6014c0b78f8280a703dc029405f9c7e0bdc00d405985f2062404c85cf01620bdc039805901ee0304029cf891f16014c3748f910476054402f8f8480a73e2c7c784911f261b947c8805304762e247c240c185f20164a3a94730c221d2a02cc07300b20be40c480990b9e02c47c18105018241d2082c2f72ac5030602c82f9031202642e780b1018201cc7c1908305ee416c99c807f0dc21ba483e84a120f20e3411d877120e2555c84040c18132071202fcb891f1901660608059000a026417b81db15b1016602f80590dd2171a02cc18900be026417c85cf00e603040fc80b105ee05bc02c95130b060bdcab182f9031202642e780b100320ec43a49557291618e4a48811f0ab616c49b0818b035a2f9c330832e80b301641af808f024d030602f82f9031202642e780b105ee171c37480c7018202ec834824720c1030602f82f703120be404c80730182171c373834d0dd204ec2c19513023e160c2e1855b2a26031c2e780b10e961d24381871d295204fc114810502de062c0d68aad065e0af45a9416f9f12091c7c8413f888a47f42d880ea8277017c0c482f9013202c42e785c70dd22eec047874b06b2049e84f82472159030604c800503b60744556405f8132214400282f900aa017c04cd66905ee0264086819b148e07445b44099831204fc0b7800506660be402a813b0176008404583c92cd20bdc16586b1003220842e58051013204dc093815504260dc438390d923b24d9406093910c6a421c8e7849723ad026604c84370fda1e9c0b880f580e603d20b7c13f02d359a40e4413facd20be417b947f0356437caee816f000a07440388509011605a4a8b8b87269a04fc1098fc2833716240d94189831200140cd81db1639066eb3481d1175906260c4819b03560be417b81b129560e6471f836507ea108425b952504122c7460c8cf51b0a36346588199077e0f9438382cc83632eb40cd81ab03962c720d5c589004206c20cdc2f718d1043e17a802d021d034ea4b855309fa522c069415b8aaa056a0c9c1d503962c120c7c1d5023b0bbc08e4181972a077c556417fa432053c910417d82ae485a0bcc2d718a905d6952814f2515005623c801482e711dc00a407380e600520b8c4bd002905b6264801482cf11fc00a41658a6600520b1c52b00290586236801482af11ac00a415388ce00520a8c4630029053e2308014828f120400a414588fa0052089c5450225031699f80c48277))) (q (q (ReplayFast.packedGroup 6 0x11bc04f80c527be033407880010bd5033608f947b0a263f2204fc63d0536027a009c013233102b600b80cd023d02a607780c528b5024ea0d80d680cb024c0b0806481273ff40ab900080fb024c03e4099826a2cca041c127025901ee0f28b0a80b3011c0608412808f4614220835f088617542b3808c802b020c0544003827a030c26980c5001e0c0c001810c8023129406691fd0ecd003e007813d018613bc3158115020a011c317862908f6046c97781410cfe146cb038017002a064419a8010802b01741ab807a8023016400885d1065e0e3419e8785045a06f2007c13d018613bc315811502120414023862f0c52177c0cb833509a6003c00a851b07e64cec05640158186134c08d84ef032e0cd417e80c70cfe005c0f1850f002a1dc4039838d1f41003e08d80c5032e06540908117011e047c25a800f0282146c0f1850f002a032c35a81e0802b026400a903080bf072c0654047808e017c084c13d0117022c084410d820e00fa084c4ef013b47f40cb408b807a4d848fe84ee808f18ac061805f027a04fc31485d50102414404e83030102415c023808b018a110204ec115030a0222023c08120ae0c04181825b01160adc77b844106ee001c02385a303ee183435a81091f7d022e081812b03a60594306405f827a030c269862b027e017c040813d026e003431480c5011604343178175020e4bbc01f81410cfe146c04e414185fa0a3c1f992f08117022c942413f8c5e18ac0b091e90472492a09ec6e9018504ee06280de824f049c0a7923c824f112c0a88126815f02bc0614137818a03ea09ac69115b104b60969244815f03ec04dc0c509a5007e00f809b015d04b60b99238825305cc94a412782ae48e2092c15724f5008e30180230e89034e307874a8067034c0194003800600ca090c19b00650476a198032807300e4019406380c600ca08dc4170065046619c8032822f056c019411583ce00ca088c15f0065042e085803280af015c019410d854600ca083ce1d0065041628b80328207088401941019c0200ca07fc399006503eea4b803281f3524401940f7a95600ca07ad401006503ce9ab803281e3169401940ef8b0600ca074c5a900650386266803281bf170c01940dd8b1200ca066c587006503162c280328187171c01940c1a7ae00ca05fc62d27be0cfc16140bba9b600ca05cc0330abe155c2e140ad91de1a0a050c27308be380a03fc0a100fe485a050c07f002a3ff2038c72f2c3d00ce050803280cb051c910402f815a1624a4b802f015a02ec17980b900ca5274a9b802100e259a405f402f815a02e401740bf8d56031c065817701f203ec0f540bb80421d7a05cc19b015901c603880a1809a0282056c021014101c6038819b00c9029ea3c942106c5024e0a3801524f5020e0b381530252406a036c1d10009010602d91850159009ea46934f0012582418680270dc618bc053802d22c20d9c24a40039d5e000a019c223006600ee0368041010659a401d8092810701b4b3480b92576020a020d669008102e6b348219000502de950814f250d02ce90f814f244d02b60568161002a49c2056d037029e40a2055d207029e4822054c0a9203a058493440a9802a053c81540a3a34a52a2045c14f253d004e33284f70baa022c00993408033006469c409fa7be17aa04cd26f02c2408a04ac09502ae051c8174095a08205849494091812240840b99040812300540a39278811f023c817814f2041023e00a816124d9022e2eb843d0851019e2a8855300cd02260028089022209bc0454089822202240ff808a81130444045808f147e0f1ca3c851b0111023e1b28a8d00ca2864545865b011e37f43c28086811f019450c80951516224c17487af1c7e02dc0b680f48117019433e408982d624cc1fa85a91de5021e54781110a1a001203fc161029e3fea030c17f02e605f2026c02108310116059804c803b006c00e801b00c20014137804480c307940ed806d1609007600e81af01050166289850f2191011617582ef14dd010e0408059162602a400d82cb008603b406d80e7008a0bac030807f099a021c7c08b41011201447c5904b02e63e42044c0e701b603b47c08045099a11142ea86051e2a093a043d2ef028241940ab814f20d250ac831407fa0ce4bbc76a407da08e05cc8144079a04605cc82140519f16053c7c6404380b22c4c054801b0086113402c8b130152006c02884cd008901462e380588087016458980a9008600dc03d853d0c4e0142034c06921da05cc87b4069829e055c878405ba08e055c81b404381b6016458980a900d203c402d8043099a14f403c801502c2051c876934721e101e691782270baa4d040b0814721ed010e00a8161028e43bc87a90fb008650a419c92ea80b703c4165805b01fe01e400a8161028e43bc87a8e5b21f501e603c801502c2051c87690f1108a0acc161809f291d01e612d84a70b8214f41c995b280d3016458980a900360b2c079804505d63e8c2668061016214f42b2825b1f4256cc0a783930b823e7a02ac055216a053c856405582ae05cc854400d801a022a01dc03b289e0152030c9fb03960b5c56a403f83260602014c26104b602aa00dc02b00c200a401f801b1c7d00fe175802905ae314a015c06100d20b2c20c802914520e6401580ed01b6039c175803f02f101a60148b1301fd) (ReplayFast.packedGroup 5 0x4c01380e901f203ec0cf80e10092019402080a9027200b4206820a802703ec00980b9004e03a40cf80e1002203d4025935d07fa186425b80630a42428c012401d804e03a420c80e101be045c0779185003a011408a862b0dc60384723802701d2191400f8042808b009c860904b01e9010e008808109c601fc0228a28803b038401380e901be03bc8c2841900224bac040801d00fd00d603080e700a900b67c88dd702ae05cc7c6800b1f15007e07880e11c8e02fc322864309c6007a015c00b00b5009e0268027002203849e18004804f0044070806c8037034402c808c8023030c00880350dc602b4061803501c2006ca158131032d006e06180350192006c0138011018600d437486dd0dc6003407080510162013c12d80f707fe150a00dc02b004e004406180350dba1b8c00680e1016a006c02992ef021d00ae0268072804f030c01a811700de1ba436e86e3005601440268073008628a42df8295005a190c0138071008901ce00880c3006a4bac37480b30156102c0b18011001a00fc07f8d3080a301bc00880c3006a4bac374807f01ce0142015c011018600d497586e9001a038405a807f0056031c06d8f9f029e3e82027ce270162096c02780e5052d01be0618011006a1ba4975806f01da01fa01ac011006a019e3a4874b295202740244035818603843a58035007a534a01ac0112792020c01a840b007204a49384039829e049201ac0c300224f24026800d01c22c146928097016a0152019c197007a4d82009c45d00cd0046008815901e2015c026803e802300cc0ca40098972030a003c007065e0cf41c687850d56030c0068009019e0354862905309a64f2425380b6800f594c003400981961a4405240078a3e2eea000c00902c20024000800702ce4a3a004c001000e40bc0a9903a800f01cc80881870012021c80881870002023c04a800701c20024545922f0026004454687852099004e7c98fbb01e64daa004c001011e025400380e10115001e09880ea80030004216809125d618b419f934701c603ec06e80c50a7900069ef8251006a004c000803908de4bac9a38009000e3bda01ac00124f218b401a93df23be004c04f80e10c8e181c1179192813f027c01a4013800200e401a846f27be002c93c91df0026027e0b392748027134c37482352435002e20980f100260444005800926820e6c2ea844109ea042a01ccf651e6218140f940358002408482086050c5a00d42b38444806b1814703846f25d64d1c0048447000f00e425180c08003051c81081452076381c2378001000e00d404f86372952004c9a080090221027e06284a3014500060a2903b0c7a)) (q (ReplayFast.packedGroup 4 0xc97784e900264f240068011000e007c0ab86ab0012440200fc6ab001243e200ec00f003603140018013002a041c97793ef01be180400e855b01b216c403b80a700ba062c182811d044e3ad200ec39f072e1052007c4190006004c44d8023001e515200dc01109a5006603480cf00a90056008809b0175000e001801300cd000e00a80110832008c00186468013017c00440158c5a004c035819480270044057400b871a0cbc3c2833c801302645974001800204cc0054005800200440608119000a011c004800b0026020400d4013800200449a391912182024a005c0010022020400a400181c20004008807500090006000803b004d0006008808101c2004c00880050002079401080188003000400980210022038400281db160900060708027033e004c374801d0dce00043ad8021002200140b2820501fa1e240058049003e0bd4012807b00590096070829b0a7a021476c81030c1e511c118401f8162044c016400b81c2009c0cf80130dd200743c486e700020044002812301fa1b849ef800b00f2007c01680b1050e133a00fc011000a1ac40da837d201217ec0188497025e503a005d3df0142002a00ec23f005601f2009c41900220384002801302ca0812009c01d004e03a400880e101f2004c00f856106be00d200fc419003a) (q (ReplayFast.packedGroup 3 0x2ab2002c0f1000a00340034005800a03a49e2400581d24f02000c005000246141ac874a8007000c044400781d200fa001c0c30022000c1e5828f0cfe02f2001c01b018a041c008800f0036005400393030026000c9e4800d25de005c00c80690012002c01c92a08033003c069401780220054981801300064f240078419001a0bcc9568019007a10f4957860f264200cca1086a30482510a003c01d0026000c007801b2792031400b8015001a004400f810725de0064034803702961d24318802102c6001a010c3f300520b2200fc003007a111c08d8003083200f4a10800f002a0044977801f05e61d243188140803f) (ReplayFast.packedGroup 1 0x301f20014001805702020002002c0bd0276000e0018005005e1062001c0f1000a000c0ed81d101d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30610 : (runProg 6 (evenMask 217) (s30610,get4 s30610 0) p30610).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h39 h44 h72 h80 h84 h92 h100 h103 h108 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30610 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,Z6823,(R u1 Z3 1)⟩,⟨Z908,Z4706,(R Z7629 u128 128),Z908⟩,⟨(R u93 Z1594 93),Z5459,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2549 113),Z6006,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),Z3854,Z6957,(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨Z1124,Z5024,(R Z7762 u128 128),Z1124⟩,⟨(R u44 Z1838 44),Z5577,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2781,Z6198,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z447 65),Z4210,Z7159,(R u65 Z447 65)⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z5138 u100 100),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R Z2184 u108 108),(R (R Z5685 u39 39) u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2942,Z6486,Z2942,Z2942⟩⟩,⟨⟨(R u44 Z580 44),Z4519,(R Z7511 u128 128),(R u44 Z580 44)⟩,⟨(R u29 Z1468 29),Z5243,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2339 45),(R Z5785 u100 100),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3261 u128 128),Z6713,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,Z6843,(R u65 Z31 65)⟩,⟨(R Z983 u84 84),Z4922,Z7654,(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5477,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2588 49),Z6046,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z283,Z3884,(R Z6987 u92 92),Z283⟩,⟨Z1155,Z5052,(R Z7793 u128 128),Z1155⟩,⟨Z1950,(R Z5608 u100 100),Z1950,Z1950⟩,⟨Z2828,Z6284,Z2828,Z2828⟩⟩,⟨⟨Z497,Z4251,(R Z7240 u92 92),Z497⟩,⟨Z1317,Z5159,Z1317,Z1317⟩,⟨(R Z2238 u108 108),(R Z5713 u100 100),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z2988 124),(R (R Z6532 u92 92) u128 128),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4550,(R Z7538 u128 128),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1491 93),(R Z5268 u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),(R (R Z5818 u39 39) u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3326,Z6739,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3726,Z6869,(R u65 Z67 65)⟩,⟨(R u20 Z1001 20),Z4959,(R Z7694 u92 92),(R u20 Z1001 20)⟩,⟨(R Z1759 u100 100),(R (R Z5513 u39 39) u103 103),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2649 u60 60),Z6080,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z347 u72 72),Z4094,Z7029,(R Z347 u72 72)⟩,⟨Z1196,Z5091,Z1196,Z1196⟩,⟨(R u8 Z2045 8),(R (R Z5628 u39 39) u103 103),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2850,(R Z6406 u92 92),Z2850,Z2850⟩⟩,⟨⟨Z522,Z4378,(R Z7331 u128 128),Z522⟩,⟨Z1360,Z5183,Z1360,Z1360⟩,⟨(R (R u44 Z2267 44) u60 60),Z5734,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z6578,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨(R Z772 u80 80),Z4595,Z7568,(R Z772 u80 80)⟩,⟨(R u29 Z1509 29),(R (R Z5288 u39 39) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z5848,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3455,(R Z6763 u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3795,(R Z6890 u92 92),(R u65 Z118 65)⟩,⟨(R u93 Z1082 93),Z4996,(R Z7725 u92 92),(R u93 Z1082 93)⟩,⟨(R u44 Z1820 44),(R Z5546 u100 100),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2754,(R Z6128 u92 92),Z2754,Z2754⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4148,Z7114,(R u16 (R u8 Z364 8) 16)⟩,⟨(R u20 (R u8 Z1213 8) 20),Z5111,(R u20 (R u8 Z1213 8) 20),(R u20 (R u8 Z1213 8) 20)⟩,⟨(R u109 Z2116 109),(R (R Z5655 u39 39) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2876,(R Z6448 u128 128),Z2876,Z2876⟩⟩,⟨⟨Z550,Z4462,Z7390,Z550⟩,⟨Z1406,Z5223,Z1406,Z1406⟩,⟨(R u109 Z2321 109),(R (R (R Z5763 u39 39) u100 100) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3181,(R Z6628 u128 128),Z3181,Z3181⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4651,Z7594,(R u16 (R u8 Z792 8) 16)⟩,⟨(R u29 Z1556 29),Z5312,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2512 113),Z5968,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3510,Z6803,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R Z6829 u92 92),(R u65 Z19 65)⟩,⟨(R Z930 u84 84),Z4732,(R Z7634 u92 92),(R Z930 u84 84)⟩,⟨Z1624,(R Z5464 u100 100),Z1624,Z1624⟩,⟨(R u113 Z2553 113),Z6014,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,Z6965,(R u65 Z226 65)⟩,⟨Z1134,(R (R Z5031 u39 39) u103 103),(R Z7767 u128 128),Z1134⟩,⟨(R u109 Z1917 109),(R Z5588 u100 100),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2785,Z6216,Z2785,Z2785⟩⟩,⟨⟨Z471,Z4219,Z7180,Z471⟩,⟨(R u29 Z1260 29),Z5144,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2188 u108 108),Z5691,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z2967 u60 60),(R Z6496 u92 92),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u44 Z585 44),Z4526,(R Z7517 u92 92),(R u44 Z585 44)⟩,⟨(R u29 Z1472 29),Z5252,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2359 109),(R (R Z5791 u39 39) u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3268,(R Z6720 u92 92),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,(R Z6847 u128 128),(R u1 Z38 1)⟩,⟨Z988,Z4926,Z7662,Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5484 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),Z6052,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z293,Z4054,Z6992,Z293⟩,⟨Z1169,Z5062,(R Z7811 u128 128),Z1169⟩,⟨Z1966,(R Z5612 u100 100),Z1966,Z1966⟩,⟨(R Z2836 u103 103),Z6354,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z501,Z4326,Z7248,Z501⟩,⟨Z1327,(R (R Z5165 u39 39) u103 103),Z1327,Z1327⟩,⟨(R u44 Z2243 44),Z5720,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3023 u60 60),Z6540,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z696,(R (R (R Z4560 u39 39) u100 100) u103 103),Z7544,Z696⟩,⟨(R u93 Z1495 93),(R Z5275 u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2412 109),(R (R Z5823 u39 39) u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3339,(R Z6747 u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,Z6875,(R u65 Z71 65)⟩,⟨(R u20 Z1005 20),Z4974,(R Z7702 u92 92),(R u20 Z1005 20)⟩,⟨Z1763,(R (R Z5524 u39 39) u103 103),Z1763,Z1763⟩,⟨(R u49 Z2682 49),Z6088,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4106,Z7059,(R (R Z351 u72 72) u103 103)⟩,⟨Z1200,Z5095,Z1200,Z1200⟩,⟨(R u8 Z2049 8),Z5633,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2854,Z6414,Z2854,Z2854⟩⟩,⟨⟨Z535,Z4406,(R Z7344 u92 92),Z535⟩,⟨Z1370,Z5192,Z1370,Z1370⟩,⟨(R u45 Z2303 45),Z5743,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R u124 (R (R Z3103 u92 92) u108 108) 124) u128 128),Z6588,(R (R u124 (R (R Z3103 u92 92) u108 108) 124) u128 128),(R (R u124 (R (R Z3103 u92 92) u108 108) 124) u128 128)⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4623 u39 39) u103 103),Z7575,(R u16 Z778 16)⟩,⟨(R u93 Z1529 93),Z5293,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z5855,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,⟨Z3462,Z6774,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3814,Z6895,(R u65 Z128 65)⟩,⟨Z1101,(R Z5002 u100 100),Z7733,Z1101⟩,⟨Z1825,(R (R Z5551 u39 39) u103 103),Z1825,Z1825⟩,⟨Z2764,Z6140,Z2764,Z2764⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),(R (R Z4160 u39 39) u103 103),(R Z7122 u92 92),(R u16 (R u8 Z368 8) 16)⟩,⟨(R u8 Z1217 8),(R (R Z5119 u39 39) u103 103),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2136,(R Z5665 u100 100),Z2136,Z2136⟩,⟨Z2885,Z6456,Z2885,Z2885⟩⟩,⟨⟨Z560,Z4470,Z7493,Z560⟩,⟨(R Z1410 u92 92),(R (R Z5227 u39 39) u103 103),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2325 109),(R Z5768 u100 100),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3206 u128 128),Z6664,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u16 Z796 16),Z4666,Z7603,(R u16 Z796 16)⟩,⟨(R u29 Z1566 29),Z5426,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2517 113),Z5978,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3530,Z6808,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R Z6834 u92 92),(R u65 Z23 65)⟩,⟨Z934,Z4908,(R Z7640 u92 92),Z934⟩,⟨(R (R Z1653 u80 80) u92 92),(R Z5468 u100 100),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u113 Z2557 113),Z6022,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z244,Z3876,Z6973,Z244⟩,⟨Z1142,Z5038,(R Z7775 u128 128),Z1142⟩,⟨Z1936,(R Z5598 u100 100),Z1936,Z1936⟩,⟨Z2796,Z6248,Z2796,Z2796⟩⟩,⟨⟨Z482,Z4227,Z7210,Z482⟩,⟨(R u93 Z1287 93),(R Z5150 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2198 44),Z5700,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z2973 124),(R Z6510 u92 92),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4531,Z7523,(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1483 29),Z5257,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2363 109),Z5797,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3278,Z6725,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,Z6852,(R u1 Z42 1)⟩,⟨(R u20 Z993 20),Z4931,(R Z7681 u128 128),(R u20 Z993 20)⟩,⟨Z1729,Z5489,Z1729,Z1729⟩,⟨(R u113 Z2612 113),(R Z6060 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z297 u72 72),Z4074,Z6999,(R Z297 u72 72)⟩,⟨Z1173,Z5067,Z7844,Z1173⟩,⟨Z1973,(R (R Z5617 u39 39) u103 103),Z1973,Z1973⟩,⟨Z2840,Z6362,Z2840,Z2840⟩⟩,⟨⟨Z505,(R (R Z4338 u39 39) u103 103),Z7284,Z505⟩,⟨Z1332,(R (R Z5170 u39 39) u103 103),Z1332,Z1332⟩,⟨(R u44 Z2249 44),(R (R Z5725 u39 39) u103 103),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u124 Z3030 124),Z6552,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4567 u100 100),(R Z7556 u128 128),(R Z719 u80 80)⟩,⟨Z1500,Z5279,Z1500,Z1500⟩,⟨(R Z2433 u103 103),(R (R Z5828 u39 39) u103 103),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3397,Z6752,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,Z6879,(R u1 Z100 1)⟩,⟨(R u20 Z1009 20),(R Z4981 u100 100),(R Z7707 u92 92),(R u20 Z1009 20)⟩,⟨Z1789,Z5531,Z1789,Z1789⟩,⟨Z2731,(R Z6098 u128 128),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z356 8),Z4119,Z7086,(R u8 Z356 8)⟩,⟨(R u8 Z1204 8),Z5101,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z5639,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨Z2864,Z6426,Z2864,Z2864⟩⟩,⟨⟨Z541,Z4422,(R Z7350 u92 92),Z541⟩,⟨Z1381,Z5213,Z1381,Z1381⟩,⟨(R u109 Z2313 109),Z5752,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6606,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (R Z4632 u39 39) u103 103),(R Z7579 u92 92),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1533 93),Z5299,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2499 49),Z5865,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3488,Z6794,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),Z3824,Z6946,(R u20 (R u8 Z158 8) 20)⟩,⟨Z1111,(R (R (R Z5013 u39 39) u100 100) u103 103),(R Z7740 u128 128),Z1111⟩,⟨(R u44 Z1829 44),(R (R Z5559 u39 39) u103 103),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2772,Z6152,Z2772,Z2772⟩⟩,⟨⟨(R u8 Z372 8),Z4174,Z7131,(R u8 Z372 8)⟩,⟨(R u8 Z1221 8),Z5123,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2156,(R Z5670 u100 100),Z2156,Z2156⟩,⟨(R Z2890 u128 128),Z6464,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z564,Z4498,(R Z7500 u128 128),Z564⟩,⟨(R u20 Z1415 20),Z5231,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2331 45),(R Z5773 u100 100),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3216,Z6680,Z3216,Z3216⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4679,(R Z7611 u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),Z5438,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2522,(R Z5986 u92 92),Z2522,Z2522⟩,⟨Z3538,Z6813,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3617,(R (R Z6838 u92 92) u128 128),(R u65 Z27 65)⟩,⟨(R u20 Z945 20),(R (R Z4913 u39 39) u103 103),Z7646,(R u20 Z945 20)⟩,⟨(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R Z5473 u39 39) u103 103),(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z1657 u80 80) u92 92) u128 128)⟩,⟨(R u49 Z2576 49),Z6030,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3880,Z6979,(R u8 Z263 8)⟩,⟨Z1146,Z5045,Z7789,Z1146⟩,⟨Z1945,Z5603,Z1945,Z1945⟩,⟨Z2817,Z6264,Z2817,Z2817⟩⟩,⟨⟨Z488,Z4238,(R Z7227 u92 92),Z488⟩,⟨Z1307,(R Z5155 u100 100),Z1307,Z1307⟩,⟨Z2232,(R Z5708 u100 100),Z2232,Z2232⟩,⟨(R u124 Z2984 124),(R Z6518 u92 92),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4538,Z7531,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1487 93),Z5263,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),Z5806,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3318,Z6734,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3677,Z6857,(R u65 Z63 65)⟩,⟨(R u20 Z997 20),Z4936,(R Z7688 u92 92),(R u20 Z997 20)⟩,⟨Z1736,Z5501,Z1736,Z1736⟩,⟨(R u113 Z2616 113),Z6068,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z303 8),Z4086,(R Z7008 u128 128),(R u8 Z303 8)⟩,⟨Z1186,Z5072,Z1186,Z1186⟩,⟨Z2030,Z5621,Z2030,Z2030⟩,⟨Z2844,Z6382,Z2844,Z2844⟩⟩,⟨⟨Z510,Z4356,Z7312,Z510⟩,⟨(R Z1355 u92 92),Z5174,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u44 Z2257 44),(R (R Z5730 u39 39) u103 103),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u124 Z3034 124),(R Z6565 u128 128),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z724,(R Z4588 u100 100),(R Z7560 u128 128),Z724⟩,⟨(R u29 Z1505 29),Z5284,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u44 (R u16 Z2453 16) 44),(R (R Z5837 u39 39) u103 103),(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,⟨Z3430,Z6756,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,Z6885,(R u1 Z104 1)⟩,⟨(R u29 Z1044 29),Z4990,(R Z7718 u92 92),(R u29 Z1044 29)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5538,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2748,Z6120,Z2748,Z2748⟩⟩,⟨⟨(R u8 Z360 8),Z4134,(R Z7096 u92 92),(R u8 Z360 8)⟩,⟨(R u8 Z1209 8),(R (R Z5107 u39 39) u103 103),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R (R Z2082 u72 72) u100 100),Z5646,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨Z2869,Z6434,Z2869,Z2869⟩⟩,⟨⟨Z545,(R (R Z4439 u39 39) u103 103),(R Z7361 u128 128),Z545⟩,⟨Z1385,Z5217,Z1385,Z1385⟩,⟨(R u109 Z2317 109),(R Z5757 u100 100),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3158,Z6616,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4643 u39 39) u103 103),(R Z7585 u92 92),(R u16 Z787 16)⟩,⟨Z1552,Z5305,Z1552,Z1552⟩,⟨(R u113 Z2508 113),Z5958,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3503,Z6798,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3830,Z6953,(R (R Z189 u72 72) u100 100)⟩,⟨Z1118,(R Z5019 u100 100),Z7754,Z1118⟩,⟨(R u44 Z1833 44),(R (R Z5564 u39 39) u103 103),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2776,Z6185,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z434 65),Z4195,Z7141,(R u65 Z434 65)⟩,⟨Z1242,(R (R Z5130 u39 39) u103 103),Z1242,Z1242⟩,⟨Z2179,Z5676,Z2179,Z2179⟩,⟨(R u113 Z2921 113),Z6476,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4514 u100 100),Z7504,(R u44 Z574 44)⟩,⟨(R u20 Z1424 20),Z5238,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2335 45),(R Z5779 u100 100),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3237,Z6692,Z3237,Z3237⟩⟩,⟨⟨Z883,Z4694,Z7623,Z883⟩,⟨(R u93 Z1590 93),(R Z5454 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2527 49),Z5994,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3563,(R Z6818 u92 92),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,Z6824,(R u1 Z5 1)⟩,⟨Z926,Z4714,(R Z7631 u128 128),Z926⟩,⟨(R u93 Z1595 93),Z5460,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2550 113),Z6008,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z194,Z3856,(R Z6958 u128 128),Z194⟩,⟨Z1131,Z5025,Z7763,Z1131⟩,⟨(R u45 Z1879 45),Z5579,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2782,Z6200,Z2782,Z2782⟩⟩,⟨⟨Z455,Z4211,(R Z7162 u128 128),Z455⟩,⟨(R (R Z1253 u72 72) u84 84),Z5139,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R Z2185 u108 108),(R (R Z5686 u39 39) u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2946,Z6488,Z2946,Z2946⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4522 u39 39) u103 103),(R Z7512 u92 92),(R u44 Z581 44)⟩,⟨(R u29 Z1469 29),Z5245,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2356 109),(R Z5788 u100 100),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3263,Z6717,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,Z6844,(R u65 Z32 65)⟩,⟨(R Z984 u84 84),Z4923,Z7655,(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5480,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2589 49),Z6047,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z290,Z3885,(R Z6988 u92 92),Z290⟩,⟨Z1158,Z5053,(R Z7795 u128 128),Z1158⟩,⟨Z1951,(R (R (R Z5609 u39 39) u100 100) u103 103),Z1951,Z1951⟩,⟨Z2831,Z6349,Z2831,Z2831⟩⟩,⟨⟨Z498,Z4314,(R Z7243 u92 92),Z498⟩,⟨Z1321,Z5160,Z1321,Z1321⟩,⟨(R Z2239 u108 108),(R Z5715 u100 100),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2997,Z6534,Z2997,Z2997⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4551,Z7540,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1492 93),(R (R (R Z5269 u39 39) u100 100) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2398 45),(R (R Z5819 u39 39) u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3327,Z6740,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3729,Z6870,(R u65 Z68 65)⟩,⟨(R u20 Z1002 20),Z4961,(R (R Z7696 u92 92) u128 128),(R u20 Z1002 20)⟩,⟨(R Z1760 u100 100),Z5516,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u124 Z2659 124),Z6082,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4095,(R Z7030 u128 128),(R (R Z348 u72 72) u103 103)⟩,⟨Z1197,(R Z5092 u100 100),Z1197,Z1197⟩,⟨(R u8 Z2046 8),(R (R Z5630 u39 39) u103 103),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2851,(R Z6408 u92 92),Z2851,Z2851⟩⟩,⟨⟨Z530,(R (R Z4390 u39 39) u103 103),(R Z7332 u92 92),Z530⟩,⟨Z1363,Z5185,Z1363,Z1363⟩,⟨(R (R u44 Z2268 44) u60 60),Z5737,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),Z6580,(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩,⟨⟨(R Z773 u80 80),Z4604,Z7569,(R Z773 u80 80)⟩,⟨(R u29 Z1510 29),(R (R Z5290 u39 39) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z5849,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3456,Z6766,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3799,Z6891,(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),Z4997,(R (R Z7726 u92 92) u128 128),(R u93 Z1083 93)⟩,⟨Z1821,(R Z5547 u100 100),Z1821,Z1821⟩,⟨Z2757,Z6132,Z2757,Z2757⟩⟩,⟨⟨(R u8 Z365 8),(R Z4150 u100 100),(R Z7117 u128 128),(R u8 Z365 8)⟩,⟨(R u20 Z1214 20),Z5115,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u109 Z2121 109),Z5658,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2878,(R Z6450 u92 92),Z2878,Z2878⟩⟩,⟨⟨Z551,Z4464,(R Z7391 u128 128),Z551⟩,⟨(R Z1407 u92 92),Z5224,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2322 109),(R (R (R Z5764 u39 39) u100 100) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3182,Z6654,Z3182,Z3182⟩⟩,⟨⟨(R u16 Z793 16),Z4652,(R Z7596 u128 128),(R u16 Z793 16)⟩,⟨(R u29 Z1557 29),Z5420,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2513 113),Z5974,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3512,(R Z6805 u128 128),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R Z6830 u92 92),(R u65 Z20 65)⟩,⟨(R Z931 u84 84),Z4904,(R Z7635 u92 92),(R Z931 u84 84)⟩,⟨(R u16 Z1625 16),(R (R (R Z5465 u39 39) u100 100) u103 103),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2554 113),Z6016,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3873,Z6966,(R u65 Z227 65)⟩,⟨Z1135,(R (R Z5032 u39 39) u103 103),(R Z7768 u128 128),Z1135⟩,⟨(R Z1920 u103 103),Z5593,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2786,Z6220,Z2786,Z2786⟩⟩,⟨⟨Z475,(R (R Z4222 u39 39) u103 103),Z7203,Z475⟩,⟨(R u29 Z1261 29),Z5147,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2189,Z5694,Z2189,Z2189⟩,⟨(R Z2969 u60 60),(R Z6500 u92 92),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z593,Z4527,(R Z7519 u92 92),Z593⟩,⟨(R u29 Z1473 29),Z5253,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2360 109),(R (R Z5792 u39 39) u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3272,Z6721,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,Z6848,(R u1 Z39 1)⟩,⟨(R u20 Z990 20),Z4928,(R Z7666 u128 128),(R u20 Z990 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5486 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),Z6054,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4055,Z6993,(R Z294 u72 72)⟩,⟨Z1170,Z5064,(R Z7814 u128 128),Z1170⟩,⟨Z1969,(R Z5613 u100 100),Z1969,Z1969⟩,⟨(R Z2837 u103 103),(R Z6357 u92 92),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z502,Z4327,Z7249,Z502⟩,⟨Z1328,(R (R Z5166 u39 39) u103 103),Z1328,Z1328⟩,⟨(R u44 Z2244 44),Z5721,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u124 Z3026 124),Z6546,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z714,(R Z4562 u100 100),(R Z7545 u128 128),Z714⟩,⟨(R u93 Z1496 93),(R Z5276 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2420 109),(R (R Z5824 u39 39) u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3392,Z6748,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z88,Z3735,Z6876,Z88⟩,⟨(R u20 Z1006 20),Z4978,(R Z7703 u92 92),(R u20 Z1006 20)⟩,⟨Z1765,Z5525,Z1765,Z1765⟩,⟨(R u113 Z2708 113),Z6090,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4114,Z7082,(R Z352 u103 103)⟩,⟨Z1201,Z5096,Z1201,Z1201⟩,⟨(R u8 Z2050 8),Z5634,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2855,Z6416,Z2855,Z2855⟩⟩,⟨⟨Z536,Z4414,(R Z7347 u92 92),Z536⟩,⟨Z1375,Z5208,Z1375,Z1375⟩,⟨(R u45 Z2305 45),Z5745,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R u124 (R (R Z3104 u92 92) u108 108) 124) u128 128),Z6592,(R (R u124 (R (R Z3104 u92 92) u108 108) 124) u128 128),(R (R u124 (R (R Z3104 u92 92) u108 108) 124) u128 128)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R (R Z4627 u39 39) u103 103),Z7576,(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1530 93),Z5294,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2492 49),Z5858,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3463,Z6776,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3816,Z6896,(R u65 Z129 65)⟩,⟨Z1102,(R (R Z5004 u39 39) u103 103),Z7735,Z1102⟩,⟨(R u44 Z1826 44),Z5553,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2768,Z6146,Z2768,Z2768⟩⟩,⟨⟨(R u8 Z369 8),Z4162,(R (R Z7127 u92 92) u128 128),(R u8 Z369 8)⟩,⟨(R u20 (R u8 Z1218 8) 20),Z5120,(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,⟨(R u44 Z2150 44),(R Z5666 u100 100),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2887 u128 128),Z6458,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z561,Z4493,Z7495,Z561⟩,⟨(R Z1411 u92 92),Z5228,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2326 109),(R Z5769 u100 100),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3207 u128 128),Z6668,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4668,(R Z7604 u128 128),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u29 Z1567 29),Z5427,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2518 113),Z5980,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3531,Z6809,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R Z6835 u92 92),(R u65 Z24 65)⟩,⟨(R u20 Z941 20),Z4909,(R Z7641 u92 92),(R u20 Z941 20)⟩,⟨(R (R Z1654 u92 92) u128 128),(R Z5469 u100 100),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u113 Z2558 113),Z6024,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z247,Z3877,Z6974,Z247⟩,⟨Z1143,Z5040,Z7782,Z1143⟩,⟨Z1937,Z5599,Z1937,Z1937⟩,⟨Z2805,(R Z6252 u92 92),Z2805,Z2805⟩⟩,⟨⟨Z483,Z4231,Z7212,Z483⟩,⟨(R u93 Z1292 93),(R Z5151 u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2199 44),Z5701,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z2975 124),(R Z6512 u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4533,Z7526,(R (R Z615 u92 92) u108 108)⟩,⟨(R u93 Z1484 93),Z5259,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2364 109),Z5798,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3279,Z6726,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,Z6853,(R u1 Z44 1)⟩,⟨(R u20 Z994 20),Z4932,(R Z7684 u128 128),(R u20 Z994 20)⟩,⟨Z1730,Z5490,Z1730,Z1730⟩,⟨(R u113 Z2613 113),Z6062,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z298,Z4078,(R Z7000 u128 128),Z298⟩,⟨Z1180,Z5068,(R Z7847 u128 128),Z1180⟩,⟨Z1974,Z5618,Z1974,Z1974⟩,⟨Z2841,Z6366,Z2841,Z2841⟩⟩,⟨⟨Z507,(R (R Z4340 u39 39) u103 103),Z7285,Z507⟩,⟨Z1343,(R (R Z5171 u39 39) u103 103),Z1343,Z1343⟩,⟨(R u44 Z2251 44),(R (R Z5726 u39 39) u103 103),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u124 Z3031 124),Z6556,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4582 u100 100),Z7557,(R Z720 u80 80)⟩,⟨(R u29 Z1501 29),Z5280,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2435,(R (R Z5830 u39 39) u103 103),Z2435,Z2435⟩,⟨Z3413,(R Z6753 u92 92),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3763,(R Z6880 u128 128),(R u1 Z101 1)⟩,⟨(R u20 Z1010 20),(R (R Z4983 u39 39) u103 103),(R Z7708 u92 92),(R u20 Z1010 20)⟩,⟨(R Z1791 u39 39),(R (R Z5534 u39 39) u103 103),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2734,(R Z6100 u128 128),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z357 8),Z4122,Z7087,(R u8 Z357 8)⟩,⟨Z1205,Z5103,Z1205,Z1205⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z5641,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨Z2865,Z6428,Z2865,Z2865⟩⟩,⟨⟨Z542,Z4426,(R Z7351 u92 92),Z542⟩,⟨Z1382,(R (R Z5214 u39 39) u103 103),Z1382,Z1382⟩,⟨(R u109 Z2314 109),(R (R (R Z5753 u39 39) u100 100) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6608,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4634 u39 39) u103 103),(R Z7580 u92 92),(R u16 Z784 16)⟩,⟨(R u93 Z1534 93),Z5301,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2505 49),Z5868,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3493,(R Z6795 u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),Z3826,Z6947,(R u20 (R u8 Z160 8) 20)⟩,⟨Z1114,(R Z5014 u100 100),Z7742,Z1114⟩,⟨Z1830,(R (R Z5560 u39 39) u103 103),Z1830,Z1830⟩,⟨Z2773,Z6154,Z2773,Z2773⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z4182,(R Z7136 u128 128),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1229,Z5125,Z1229,Z1229⟩,⟨Z2161,(R Z5671 u100 100),Z2161,Z2161⟩,⟨(R Z2892 u128 128),Z6470,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z565,Z4506,(R Z7501 u92 92),Z565⟩,⟨Z1416,Z5233,Z1416,Z1416⟩,⟨(R u45 Z2332 45),(R Z5775 u100 100),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3233,Z6682,Z3233,Z3233⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4680,Z7618,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),Z5439,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2523 49),(R Z5988 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3539,Z6814,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3619,Z6839,(R u65 Z28 65)⟩,⟨Z962,Z4916,Z7647,Z962⟩,⟨(R (R (R Z1658 u80 80) u92 92) u128 128),Z5474,(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R (R Z1658 u80 80) u92 92) u128 128)⟩,⟨(R u49 Z2578 49),Z6032,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z267,Z3881,Z6980,Z267⟩,⟨Z1147,Z5047,(R Z7790 u128 128),Z1147⟩,⟨Z1946,Z5604,Z1946,Z1946⟩,⟨Z2818,Z6272,Z2818,Z2818⟩⟩,⟨⟨Z489,Z4246,Z7233,Z489⟩,⟨Z1309,(R Z5156 u100 100),Z1309,Z1309⟩,⟨Z2235,(R (R (R Z5709 u39 39) u100 100) u103 103),Z2235,Z2235⟩,⟨(R u124 Z2985 124),(R Z6520 u92 92),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4540,Z7534,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1488 93),Z5264,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2385 45),Z5807,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3323,Z6735,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,Z6858,(R u65 Z64 65)⟩,⟨(R u20 Z998 20),Z4954,(R Z7689 u92 92),(R u20 Z998 20)⟩,⟨Z1737,Z5502,Z1737,Z1737⟩,⟨(R u113 Z2617 113),Z6070,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z308 8),Z4087,Z7010,(R u8 Z308 8)⟩,⟨Z1190,Z5088,Z1190,Z1190⟩,⟨Z2042,(R (R Z5625 u39 39) u103 103),Z2042,Z2042⟩,⟨Z2846,(R Z6400 u128 128),Z2846,Z2846⟩⟩,⟨⟨Z511,Z4364,Z7318,Z511⟩,⟨(R Z1356 u92 92),Z5177,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u44 Z2260 44),(R (R Z5731 u39 39) u103 103),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u124 Z3035 124),(R Z6566 u128 128),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4590 u39 39) u103 103),(R Z7563 u128 128),(R u16 Z729 16)⟩,⟨(R u29 Z1506 29),(R (R Z5285 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z5839,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,⟨Z3451,Z6759,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,Z6887,(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),(R Z4992 u100 100),(R (R Z7722 u92 92) u128 128),(R u93 Z1070 93)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5541,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2749,Z6122,Z2749,Z2749⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z4138,(R Z7106 u128 128),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1210,Z5108,Z1210,Z1210⟩,⟨(R u45 Z2084 45),Z5648,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2870,Z6436,Z2870,Z2870⟩⟩,⟨⟨Z546,Z4442,Z7362,Z546⟩,⟨Z1386,Z5218,Z1386,Z1386⟩,⟨(R u109 Z2318 109),(R Z5759 u100 100),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3169,Z6620,Z3169,Z3169⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R (R Z4646 u39 39) u103 103),(R (R Z7587 u92 92) u128 128),(R u16 (R u8 Z788 8) 16)⟩,⟨Z1553,Z5306,Z1553,Z1553⟩,⟨(R u113 Z2509 113),Z5962,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3505,Z6800,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3843,Z6954,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1119,(R Z5020 u100 100),(R Z7758 u128 128),Z1119⟩,⟨Z1834,(R (R Z5565 u39 39) u103 103),Z1834,Z1834⟩,⟨Z2777,Z6186,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z440 65),Z4198,Z7146,(R u65 Z440 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5131,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2180,(R (R Z5681 u39 39) u103 103),Z2180,Z2180⟩,⟨(R u113 Z2928 113),Z6478,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u44 Z575 44),(R Z4515 u100 100),Z7506,(R u44 Z575 44)⟩,⟨(R u20 Z1427 20),(R (R Z5239 u39 39) u103 103),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2336 45),(R Z5781 u100 100),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3258 u128 128),Z6696,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u20 Z894 20),Z4696,Z7624,(R u20 Z894 20)⟩,⟨(R u93 Z1591 93),Z5455,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2528 49),Z5996,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3564,Z6819,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3577,Z6826,(R u1 Z9 1)⟩,⟨Z927,Z4718,(R Z7632 u128 128),Z927⟩,⟨Z1604,Z5462,Z1604,Z1604⟩,⟨(R u113 Z2551 113),Z6010,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3861,Z6959,(R u1 Z195 1)⟩,⟨Z1132,(R (R Z5029 u39 39) u103 103),Z7764,Z1132⟩,⟨(R u109 Z1905 109),Z5580,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2783,Z6204,Z2783,Z2783⟩⟩,⟨⟨Z459,Z4212,Z7165,Z459⟩,⟨Z1254,(R (R Z5140 u39 39) u103 103),Z1254,Z1254⟩,⟨(R Z2186 u108 108),Z5688,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2953,(R Z6490 u128 128),Z2953,Z2953⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R (R Z4523 u39 39) u103 103),(R Z7514 u92 92),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u29 Z1470 29),Z5246,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2357 109),(R (R Z5789 u39 39) u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3266,Z6718,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3637,Z6845,(R u65 Z34 65)⟩,⟨(R Z985 u84 84),Z4924,Z7657,(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5482 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2590 49),Z6049,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z291,Z3886,(R Z6989 u92 92),Z291⟩,⟨Z1161,Z5056,(R Z7796 u128 128),Z1161⟩,⟨Z1962,(R Z5610 u100 100),Z1962,Z1962⟩,⟨(R Z2834 u103 103),Z6350,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z499,Z4316,(R Z7245 u92 92),Z499⟩,⟨Z1322,Z5163,Z1322,Z1322⟩,⟨(R Z2240 u108 108),(R (R Z5717 u39 39) u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2999,Z6536,Z2999,Z2999⟩⟩,⟨⟨Z671,(R Z4556 u100 100),Z7542,Z671⟩,⟨(R u93 Z1493 93),(R Z5272 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),(R (R Z5821 u39 39) u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3335,Z6743,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3730,Z6871,(R u65 Z69 65)⟩,⟨(R u20 Z1003 20),Z4965,(R Z7699 u92 92),(R u20 Z1003 20)⟩,⟨(R Z1761 u100 100),Z5521,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u124 Z2665 124),Z6084,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4099,(R Z7033 u128 128),(R (R Z349 u72 72) u103 103)⟩,⟨Z1198,Z5093,Z1198,Z1198⟩,⟨Z2047,(R (R Z5631 u39 39) u103 103),Z2047,Z2047⟩,⟨Z2852,Z6410,Z2852,Z2852⟩⟩,⟨⟨Z531,(R (R Z4392 u39 39) u103 103),Z7341,Z531⟩,⟨Z1368,Z5186,Z1368,Z1368⟩,⟨(R u45 Z2299 45),Z5739,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u124 (R (R Z3101 u92 92) u108 108) 124) u128 128),Z6582,(R (R u124 (R (R Z3101 u92 92) u108 108) 124) u128 128),(R (R u124 (R (R Z3101 u92 92) u108 108) 124) u128 128)⟩⟩,⟨⟨(R Z774 u80 80),Z4608,Z7572,(R Z774 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z5291 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2485 u80 80) u128 128),Z5852,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3458,(R Z6768 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3811,Z6892,(R u65 Z126 65)⟩,⟨Z1091,Z4998,(R (R Z7729 u92 92) u128 128),Z1091⟩,⟨Z1822,(R Z5549 u100 100),Z1822,Z1822⟩,⟨Z2759,Z6136,Z2759,Z2759⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4158 u39 39) u103 103),(R Z7119 u92 92),(R u8 Z366 8)⟩,⟨(R u8 Z1215 8),Z5116,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u109 Z2122 109),Z5659,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2879,(R Z6452 u92 92),Z2879,Z2879⟩⟩,⟨⟨Z555,Z4466,Z7489,Z555⟩,⟨(R Z1408 u92 92),(R Z5225 u100 100),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2323 109),(R (R (R Z5766 u39 39) u100 100) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3183,Z6656,Z3183,Z3183⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4656,Z7600,(R u16 (R u8 Z794 8) 16)⟩,⟨(R u29 Z1564 29),(R Z5421 u100 100),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),Z5976,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3527,Z6806,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R Z6831 u92 92),(R u65 Z21 65)⟩,⟨(R Z932 u84 84),Z4906,(R Z7637 u92 92),(R Z932 u84 84)⟩,⟨(R u16 Z1626 16),(R Z5466 u100 100),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2555 113),Z6018,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R Z6971 u92 92),(R u65 Z232 65)⟩,⟨Z1137,(R (R Z5034 u39 39) u103 103),Z7770,Z1137⟩,⟨Z1924,Z5594,Z1924,Z1924⟩,⟨Z2787,(R Z6232 u128 128),Z2787,Z2787⟩⟩,⟨⟨Z476,(R (R Z4223 u39 39) u103 103),(R Z7204 u92 92),Z476⟩,⟨(R u93 Z1281 93),(R Z5148 u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2196 44),Z5696,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R Z2970 u60 60),(R Z6502 u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4528,(R (R Z7521 u92 92) u128 128),(R (R Z612 u80 80) u92 92)⟩,⟨(R u29 Z1474 29),Z5254,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2361 109),(R (R Z5794 u39 39) u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3273,Z6722,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,Z6850,(R u1 Z40 1)⟩,⟨(R u20 Z991 20),(R (R Z4929 u39 39) u103 103),Z7679,(R u20 Z991 20)⟩,⟨Z1712,(R (R Z5487 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2604 113),Z6056,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z295 u72 72),Z4066,Z6995,(R Z295 u72 72)⟩,⟨Z1171,(R (R Z5065 u39 39) u103 103),(R Z7816 u128 128),Z1171⟩,⟨Z1971,(R Z5615 u100 100),Z1971,Z1971⟩,⟨(R Z2838 u103 103),(R Z6358 u92 92),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z503,Z4334,Z7257,Z503⟩,⟨Z1329,(R (R Z5167 u39 39) u103 103),Z1329,Z1329⟩,⟨(R u44 Z2246 44),Z5723,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u124 Z3028 124),Z6548,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z715,(R Z4563 u100 100),Z7552,Z715⟩,⟨(R u93 Z1497 93),(R (R Z5277 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),(R (R Z5826 u39 39) u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3393,Z6750,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3738,(R Z6877 u128 128),(R u1 Z92 1)⟩,⟨(R u20 Z1007 20),Z4979,(R (R Z7704 u92 92) u128 128),(R u20 Z1007 20)⟩,⟨(R Z1786 u39 39),Z5526,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2714 113),Z6092,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4116,Z7083,(R u8 Z354 8)⟩,⟨(R u20 Z1202 20),Z5097,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2070,Z5636,Z2070,Z2070⟩,⟨Z2856,Z6418,Z2856,Z2856⟩⟩,⟨⟨Z537,Z4416,(R Z7348 u92 92),Z537⟩,⟨Z1376,Z5210,Z1376,Z1376⟩,⟨(R u45 Z2310 45),Z5746,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6596,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4630 u39 39) u103 103),(R Z7577 u128 128),(R u16 Z780 16)⟩,⟨(R u93 Z1531 93),Z5296,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2495 49),Z5859,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3464,(R Z6778 u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3818,Z6905,(R u65 Z130 65)⟩,⟨Z1107,Z5007,Z7736,Z1107⟩,⟨(R u44 Z1827 44),Z5554,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2769,Z6148,Z2769,Z2769⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4170,Z7128,(R u16 (R u8 Z370 8) 16)⟩,⟨(R u20 Z1219 20),Z5121,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u44 Z2151 44),(R Z5667 u100 100),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2888 u128 128),Z6460,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z562,Z4494,Z7496,Z562⟩,⟨Z1412,Z5229,Z1412,Z1412⟩,⟨(R u109 Z2328 109),(R Z5770 u100 100),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3208 u128 128),(R Z6672 u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4671,Z7606,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1568 29),(R Z5433 u100 100),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2519 113),Z5982,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3533,Z6810,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R Z6836 u92 92),(R u65 Z25 65)⟩,⟨(R u20 Z942 20),Z4910,(R (R Z7642 u92 92) u128 128),(R u20 Z942 20)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u128 128),(R Z5471 u100 100),(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z1655 u80 80) u92 92) u128 128)⟩,⟨Z2574,(R Z6026 u128 128),Z2574,Z2574⟩⟩,⟨⟨(R u8 Z261 8),Z3878,Z6976,(R u8 Z261 8)⟩,⟨Z1144,Z5041,(R Z7786 u128 128),Z1144⟩,⟨Z1940,(R (R Z5600 u39 39) u103 103),Z1940,Z1940⟩,⟨(R Z2810 u39 39),Z6256,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z485,Z4234,Z7215,Z485⟩,⟨(R u93 Z1293 93),(R Z5152 u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2209,Z5703,Z2209,Z2209⟩,⟨(R u124 Z2976 124),(R Z6514 u92 92),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4534,Z7528,(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1485 93),(R (R Z5260 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2365 109),Z5800,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3280,Z6729,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,Z6854,(R u1 Z45 1)⟩,⟨(R u20 Z995 20),Z4933,(R Z7686 u128 128),(R u20 Z995 20)⟩,⟨Z1733,Z5494,Z1733,Z1733⟩,⟨(R u113 Z2614 113),Z6064,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z299 u72 72),Z4079,Z7003,(R Z299 u72 72)⟩,⟨Z1181,Z5069,Z1181,Z1181⟩,⟨Z1975,Z5619,Z1975,Z1975⟩,⟨Z2842,Z6368,Z2842,Z2842⟩⟩,⟨⟨Z508,Z4343,Z7308,Z508⟩,⟨Z1353,Z5172,Z1353,Z1353⟩,⟨(R u44 Z2253 44),(R (R Z5727 u39 39) u103 103),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u124 Z3032 124),Z6560,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4584 u100 100),Z7558,(R Z721 u80 80)⟩,⟨(R u29 Z1502 29),Z5281,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u44 (R u16 Z2442 16) 44),(R (R Z5831 u39 39) u103 103),(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,⟨Z3417,Z6754,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3765,(R Z6882 u128 128),(R u1 Z102 1)⟩,⟨(R u20 Z1011 20),Z4986,(R Z7709 u92 92),(R u20 Z1011 20)⟩,⟨Z1811,Z5535,Z1811,Z1811⟩,⟨Z2736,Z6108,Z2736,Z2736⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4130,(R Z7094 u128 128),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u20 Z1206 20),Z5104,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5643,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2866,Z6430,Z2866,Z2866⟩⟩,⟨⟨Z543,Z4427,(R (R Z7352 u92 92) u128 128),Z543⟩,⟨Z1383,Z5215,Z1383,Z1383⟩,⟨(R u109 Z2315 109),(R Z5754 u100 100),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6610,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (R Z4635 u39 39) u103 103),(R Z7582 u92 92),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1535 93),Z5302,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2506 113),Z5954,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3495,Z6796,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3827,(R Z6948 u92 92),(R u20 Z161 20)⟩,⟨Z1116,(R Z5015 u100 100),Z7743,Z1116⟩,⟨Z1831,(R (R Z5561 u39 39) u103 103),Z1831,Z1831⟩,⟨Z2774,Z6156,Z2774,Z2774⟩⟩,⟨⟨(R u8 Z376 8),Z4186,Z7137,(R u8 Z376 8)⟩,⟨Z1231,Z5126,Z1231,Z1231⟩,⟨Z2170,(R (R Z5672 u39 39) u103 103),Z2170,Z2170⟩,⟨Z2893,Z6472,Z2893,Z2893⟩⟩,⟨⟨(R u44 Z569 44),Z4508,Z7502,(R u44 Z569 44)⟩,⟨(R u20 Z1418 20),Z5234,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2333 45),(R Z5777 u100 100),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3234,Z6684,Z3234,Z3234⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4688,Z7620,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1582 93),(R Z5444 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2524 49),Z5990,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3540,Z6815,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3620,Z6840,(R u65 Z29 65)⟩,⟨Z979,Z4917,Z7649,Z979⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5475,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2579 49),Z6034,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z281,Z3882,(R Z6981 u128 128),Z281⟩,⟨Z1148,Z5049,Z7791,Z1148⟩,⟨Z1947,Z5606,Z1947,Z1947⟩,⟨Z2820,Z6276,Z2820,Z2820⟩⟩,⟨⟨Z492,Z4247,(R Z7238 u92 92),Z492⟩,⟨Z1310,(R (R Z5157 u39 39) u103 103),Z1310,Z1310⟩,⟨(R Z2236 u108 108),(R Z5710 u100 100),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z2986 124),(R Z6524 u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4546,Z7536,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1489 93),Z5266,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),Z5809,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3324,Z6736,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,Z6860,(R u65 Z65 65)⟩,⟨(R u20 Z999 20),(R Z4956 u100 100),(R Z7691 u92 92),(R u20 Z999 20)⟩,⟨Z1755,Z5504,Z1755,Z1755⟩,⟨Z2628,Z6072,Z2628,Z2628⟩⟩,⟨⟨Z340,(R (R Z4090 u39 39) u103 103),Z7011,Z340⟩,⟨Z1193,Z5089,Z1193,Z1193⟩,⟨(R u8 Z2043 8),(R (R Z5626 u39 39) u103 103),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2848,Z6402,Z2848,Z2848⟩⟩,⟨⟨Z512,Z4367,(R Z7319 u128 128),Z512⟩,⟨(R Z1357 u92 92),Z5179,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R (R u44 Z2263 44) u60 60),Z5732,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3051,(R Z6568 u128 128),Z3051,Z3051⟩⟩,⟨⟨Z750,(R (R Z4591 u39 39) u103 103),(R Z7565 u128 128),Z750⟩,⟨(R u29 Z1507 29),(R (R Z5286 u39 39) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u16 Z2455 16),Z5841,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3452,Z6761,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3793,Z6888,(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),(R (R Z4994 u39 39) u103 103),(R Z7723 u92 92),(R u93 Z1076 93)⟩,⟨(R Z1817 u103 103),(R (R (R Z5543 u39 39) u100 100) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2750,Z6124,Z2750,Z2750⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4146,(R Z7107 u92 92),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u8 Z1211 8),Z5109,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u109 Z2110 109),Z5649,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2872,Z6440,Z2872,Z2872⟩⟩,⟨⟨Z547,Z4447,Z7364,Z547⟩,⟨Z1400,Z5220,Z1400,Z1400⟩,⟨(R u109 Z2319 109),(R Z5760 u100 100),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3179,Z6624,Z3179,Z3179⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4647 u39 39) u103 103),Z7588,(R u16 Z789 16)⟩,⟨(R u29 Z1554 29),Z5308,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2510 113),Z5964,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3508,Z6801,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3847,Z6955,(R (R Z191 u84 84) u100 100)⟩,⟨Z1121,(R (R Z5021 u39 39) u103 103),Z7760,Z1121⟩,⟨(R u44 Z1835 44),Z5566,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2778,Z6188,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z441 65),Z4203,Z7149,(R u65 Z441 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5133,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2182,(R (R Z5682 u39 39) u103 103),Z2182,Z2182⟩,⟨(R u113 Z2933 113),Z6480,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4516 u100 100),Z7507,(R u16 Z576 16)⟩,⟨(R u20 Z1430 20),Z5241,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2337 45),(R Z5782 u100 100),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3259 u128 128),(R Z6697 u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u20 Z895 20),Z4702,Z7625,(R u20 Z895 20)⟩,⟨(R u93 Z1592 93),(R (R Z5456 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2530 49),Z5998,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3566,Z6820,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3585,(R Z6828 u128 128),(R u1 Z18 1)⟩,⟨Z928,Z4730,(R Z7633 u92 92),Z928⟩,⟨Z1606,Z5463,Z1606,Z1606⟩,⟨(R u113 Z2552 113),Z6012,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3866,(R Z6960 u92 92),(R u65 Z221 65)⟩,⟨Z1133,(R (R Z5030 u39 39) u103 103),(R Z7765 u128 128),Z1133⟩,⟨(R u109 Z1906 109),Z5582,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2784,Z6212,Z2784,Z2784⟩⟩,⟨⟨Z465,(R Z4215 u100 100),(R Z7169 u128 128),Z465⟩,⟨(R u29 Z1255 29),Z5143,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2187,Z5689,Z2187,Z2187⟩,⟨Z2965,(R Z6492 u128 128),Z2965,Z2965⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R (R Z4524 u39 39) u103 103),(R Z7516 u92 92),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u29 Z1471 29),(R (R Z5250 u39 39) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2358 109),(R (R Z5790 u39 39) u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3267,Z6719,Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z35,Z3639,Z6846,Z35⟩,⟨(R Z986 u84 84),Z4925,(R Z7659 u128 128),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5483 u39 39) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2591 49),Z6050,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z292,Z4050,(R (R Z6991 u92 92) u128 128),Z292⟩,⟨Z1167,Z5058,Z7810,Z1167⟩,⟨Z1963,(R Z5611 u100 100),Z1963,Z1963⟩,⟨Z2835,Z6351,Z2835,Z2835⟩⟩,⟨⟨Z500,Z4319,(R (R Z7247 u92 92) u128 128),Z500⟩,⟨Z1323,Z5164,Z1323,Z1323⟩,⟨Z2241,Z5718,Z2241,Z2241⟩,⟨Z3018,Z6538,Z3018,Z3018⟩⟩,⟨⟨(R u16 Z682 16),(R (R (R Z4559 u39 39) u100 100) u103 103),Z7543,(R u16 Z682 16)⟩,⟨(R u93 Z1494 93),(R Z5273 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2411 109),(R (R Z5822 u39 39) u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3337,Z6745,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3732,(R Z6873 u128 128),(R u65 Z70 65)⟩,⟨(R u20 Z1004 20),(R (R Z4971 u39 39) u103 103),(R Z7700 u92 92),(R u20 Z1004 20)⟩,⟨(R Z1762 u100 100),(R Z5522 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2677 u84 84) u100 100),Z6086,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4102,Z7055,(R (R Z350 u72 72) u103 103)⟩,⟨Z1199,(R (R Z5094 u39 39) u103 103),Z1199,Z1199⟩,⟨(R u8 Z2048 8),Z5632,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2853,Z6412,Z2853,Z2853⟩⟩,⟨⟨Z534,Z4402,(R Z7343 u92 92),Z534⟩,⟨Z1369,Z5188,Z1369,Z1369⟩,⟨(R u45 Z2301 45),Z5742,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),Z6584,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z776,Z4618,Z7573,Z776⟩,⟨(R u93 Z1528 93),Z5292,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z5853,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,⟨Z3460,Z6771,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,Z6893,(R u65 Z127 65)⟩,⟨Z1095,Z5000,(R (R Z7731 u92 92) u128 128),Z1095⟩,⟨(R u44 Z1823 44),(R Z5550 u100 100),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2762,Z6138,Z2762,Z2762⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R (R Z4159 u39 39) u103 103),(R Z7120 u92 92),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1216,Z5118,Z1216,Z1216⟩,⟨Z2133,(R (R (R Z5664 u39 39) u100 100) u103 103),Z2133,Z2133⟩,⟨Z2882,Z6454,Z2882,Z2882⟩⟩,⟨⟨Z557,Z4467,(R Z7490 u92 92),Z557⟩,⟨(R Z1409 u92 92),Z5226,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2324 109),(R (R (R Z5767 u39 39) u100 100) u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3205 u128 128),Z6660,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4659,Z7602,(R u16 (R u8 Z795 8) 16)⟩,⟨(R u29 Z1565 29),(R (R Z5423 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),Z5977,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3528,(R Z6807 u92 92),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3594,(R Z6833 u92 92),(R u65 Z22 65)⟩,⟨(R Z933 u84 84),Z4907,(R Z7638 u92 92),(R Z933 u84 84)⟩,⟨Z1628,(R Z5467 u100 100),Z1628,Z1628⟩,⟨(R u113 Z2556 113),Z6020,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,Z6972,(R u65 Z233 65)⟩,⟨Z1140,(R (R Z5035 u39 39) u103 103),Z7771,Z1140⟩,⟨Z1930,Z5596,Z1930,Z1930⟩,⟨Z2792,Z6244,Z2792,Z2792⟩⟩,⟨⟨Z478,(R (R Z4224 u39 39) u103 103),Z7207,Z478⟩,⟨(R u93 Z1286 93),(R (R (R Z5149 u39 39) u100 100) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2197 44),Z5698,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z2972 u60 60),(R Z6504 u92 92),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4530,Z7522,(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1477 29),Z5256,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2362 109),Z5796,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3274,Z6723,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,Z6851,(R u1 Z41 1)⟩,⟨(R u20 Z992 20),Z4930,Z7680,(R u20 Z992 20)⟩,⟨Z1723,Z5488,Z1723,Z1723⟩,⟨(R u113 Z2605 113),(R Z6058 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4070,Z6996,(R Z296 u72 72)⟩,⟨Z1172,Z5066,Z7835,Z1172⟩,⟨Z1972,(R Z5616 u100 100),Z1972,Z1972⟩,⟨(R Z2839 u103 103),(R Z6359 u92 92),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z504,Z4336,(R Z7271 u128 128),Z504⟩,⟨Z1330,(R (R Z5168 u39 39) u103 103),Z1330,Z1330⟩,⟨(R u44 Z2247 44),Z5724,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u124 Z3029 124),Z6550,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4565 u100 100),Z7554,(R Z718 u80 80)⟩,⟨(R u93 Z1499 93),Z5278,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2424 109),(R (R Z5827 u39 39) u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3395,Z6751,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3739,Z6878,(R u1 Z99 1)⟩,⟨(R u20 Z1008 20),Z4980,(R Z7706 u92 92),(R u20 Z1008 20)⟩,⟨(R Z1788 u39 39),Z5527,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2720 113),Z6094,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4118,(R Z7084 u92 92),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1203,Z5100,Z1203,Z1203⟩,⟨(R (R Z2077 u100 100) u103 103),Z5638,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2859,Z6420,Z2859,Z2859⟩⟩,⟨⟨Z539,Z4418,(R Z7349 u92 92),Z539⟩,⟨Z1380,Z5211,Z1380,Z1380⟩,⟨(R u45 Z2312 45),Z5748,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6600 u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4631 u39 39) u103 103),(R Z7578 u92 92),(R u16 Z781 16)⟩,⟨(R u93 Z1532 93),Z5297,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2496 49),Z5864,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3465,Z6793,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z141,Z3823,Z6920,Z141⟩,⟨Z1108,Z5008,Z7737,Z1108⟩,⟨Z1828,Z5555,Z1828,Z1828⟩,⟨Z2771,Z6150,Z2771,Z2771⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4172,Z7129,(R u16 (R u8 Z371 8) 16)⟩,⟨(R u20 (R u8 Z1220 8) 20),Z5122,(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,⟨(R u44 Z2152 44),(R Z5668 u100 100),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2889,Z6462,Z2889,Z2889⟩⟩,⟨⟨Z563,Z4496,Z7498,Z563⟩,⟨Z1414,Z5230,Z1414,Z1414⟩,⟨Z2329,(R Z5772 u100 100),Z2329,Z2329⟩,⟨Z3211,Z6676,Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4676,Z7607,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1569 29),Z5434,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2521 113),Z5984,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3536,Z6812,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R Z6837 u92 92),(R u65 Z26 65)⟩,⟨(R u20 Z943 20),(R Z4911 u100 100),Z7643,(R u20 Z943 20)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5472 u100 100),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2575,(R Z6028 u128 128),Z2575,Z2575⟩⟩,⟨⟨(R u8 Z262 8),Z3879,Z6977,(R u8 Z262 8)⟩,⟨Z1145,Z5043,Z7788,Z1145⟩,⟨Z1943,Z5601,Z1943,Z1943⟩,⟨Z2815,Z6260,Z2815,Z2815⟩⟩,⟨⟨Z486,Z4236,Z7224,Z486⟩,⟨Z1304,(R Z5153 u100 100),Z1304,Z1304⟩,⟨Z2229,Z5707,Z2229,Z2229⟩,⟨(R u124 Z2983 124),(R Z6516 u92 92),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4536,(R Z7530 u128 128),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1486 93),Z5261,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,Z5803,Z2382,Z2382⟩,⟨Z3284,(R Z6730 u128 128),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,(R Z6855 u128 128),(R u65 Z62 65)⟩,⟨(R u20 Z996 20),Z4935,(R Z7687 u128 128),(R u20 Z996 20)⟩,⟨Z1735,Z5499,Z1735,Z1735⟩,⟨(R u113 Z2615 113),Z6066,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z300,(R Z4082 u100 100),Z7007,Z300⟩,⟨Z1184,Z5071,Z1184,Z1184⟩,⟨Z1976,Z5620,Z1976,Z1976⟩,⟨Z2843,Z6378,Z2843,Z2843⟩⟩,⟨⟨Z509,Z4347,Z7311,Z509⟩,⟨(R Z1354 u92 92),Z5173,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u44 Z2255 44),(R (R Z5728 u39 39) u103 103),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u124 Z3033 124),Z6564,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z722,(R Z4587 u100 100),Z7559,Z722⟩,⟨(R u29 Z1504 29),Z5283,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u44 Z2452 44),(R (R Z5833 u39 39) u103 103),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3427,Z6755,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3767,(R Z6883 u128 128),(R u1 Z103 1)⟩,⟨(R u20 Z1014 20),Z4987,(R (R Z7711 u92 92) u128 128),(R u20 Z1014 20)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5537,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2743,Z6118,Z2743,Z2743⟩⟩,⟨⟨(R u8 Z359 8),Z4132,Z7095,(R u8 Z359 8)⟩,⟨(R u20 (R u8 Z1207 8) 20),(R Z5105 u100 100),(R u20 (R u8 Z1207 8) 20),(R u20 (R u8 Z1207 8) 20)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z5645,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨Z2867,Z6432,Z2867,Z2867⟩⟩,⟨⟨Z544,(R (R Z4438 u39 39) u103 103),Z7357,Z544⟩,⟨Z1384,Z5216,Z1384,Z1384⟩,⟨(R u109 Z2316 109),(R Z5756 u100 100),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6612,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R (R Z4642 u39 39) u103 103),(R Z7583 u92 92),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u93 Z1536 93),Z5303,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2507 113),Z5956,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3498,Z6797,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3829,Z6951,(R (R Z188 u72 72) u84 84)⟩,⟨Z1117,(R Z5017 u100 100),(R Z7747 u128 128),Z1117⟩,⟨(R u44 Z1832 44),(R (R Z5562 u39 39) u103 103),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2775,Z6184,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z408 1),Z4187,Z7139,(R u1 Z408 1)⟩,⟨Z1236,(R Z5128 u100 100),Z1236,Z1236⟩,⟨Z2171,Z5675,Z2171,Z2171⟩,⟨(R u49 Z2895 49),Z6474,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4510,Z7503,(R u44 (R u16 Z572 16) 44)⟩,⟨(R u20 Z1421 20),Z5236,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2334 45),(R Z5778 u100 100),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3235,(R Z6688 u128 128),Z3235,Z3235⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4691,(R Z7622 u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1583 93),Z5449,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2525 49),Z5992,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3542,(R Z6817 u128 128),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3632,Z6842,(R u65 Z30 65)⟩,⟨Z980,Z4920,(R Z7651 u128 128),Z980⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5476,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2587 49),Z6036,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z282,Z3883,(R Z6982 u92 92),Z282⟩,⟨Z1154,Z5050,Z7792,Z1154⟩,⟨Z1948,Z5607,Z1948,Z1948⟩,⟨Z2822,Z6280,Z2822,Z2822⟩⟩,⟨⟨Z496,Z4250,(R Z7239 u92 92),Z496⟩,⟨Z1311,Z5158,Z1311,Z1311⟩,⟨(R Z2237 u108 108),(R Z5712 u100 100),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z2987 124),(R Z6528 u92 92),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4548,Z7537,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1490 93),Z5267,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2394 45),Z5810,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3325,Z6738,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3725,(R Z6862 u128 128),(R u65 Z66 65)⟩,⟨(R u20 Z1000 20),(R (R Z4958 u39 39) u103 103),(R Z7692 u92 92),(R u20 Z1000 20)⟩,⟨Z1756,Z5505,Z1756,Z1756⟩,⟨(R u20 Z2647 20),Z6078,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z343,(R (R Z4091 u39 39) u103 103),(R Z7015 u128 128),Z343⟩,⟨Z1195,Z5090,Z1195,Z1195⟩,⟨Z2044,(R (R Z5627 u39 39) u103 103),Z2044,Z2044⟩,⟨Z2849,Z6404,Z2849,Z2849⟩⟩,⟨⟨Z519,Z4368,Z7320,Z519⟩,⟨(R Z1359 u92 92),Z5182,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R (R u44 Z2266 44) u60 60),Z5733,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R u124 Z3080 124),Z6572,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4592 u39 39) u103 103),(R Z7567 u92 92),(R Z771 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5287 u39 39) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5843,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3454,Z6762,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,Z6889,(R u65 Z117 65)⟩,⟨(R u93 Z1077 93),Z4995,(R Z7724 u92 92),(R u93 Z1077 93)⟩,⟨Z1819,(R Z5545 u100 100),Z1819,Z1819⟩,⟨Z2752,(R Z6126 u92 92),Z2752,Z2752⟩⟩,⟨⟨(R u8 Z363 8),Z4147,Z7110,(R u8 Z363 8)⟩,⟨(R u20 Z1212 20),Z5110,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u109 Z2115 109),Z5652,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2873,Z6444,Z2873,Z2873⟩⟩,⟨⟨Z548,Z4450,Z7371,Z548⟩,⟨Z1402,Z5221,Z1402,Z1402⟩,⟨(R u109 Z2320 109),(R (R (R Z5762 u39 39) u100 100) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3180,(R Z6626 u128 128),Z3180,Z3180⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R (R Z4648 u39 39) u103 103),Z7592,(R u16 (R u8 Z791 8) 16)⟩,⟨(R u29 Z1555 29),Z5309,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),Z5966,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3509,Z6802,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),Z3848,Z6956,(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨Z1122,Z5022,Z7761,Z1122⟩,⟨(R u44 Z1836 44),Z5567,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2780,(R Z6192 u92 92),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z446 65),Z4206,(R Z7151 u128 128),(R u65 Z446 65)⟩,⟨(R Z1251 u72 72),Z5134,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2183 u108 108),(R (R Z5683 u39 39) u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2934 113),Z6484,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4518,Z7509,(R u44 (R u16 Z578 16) 44)⟩,⟨(R Z1436 u60 60),Z5242,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u45 Z2338 45),(R Z5784 u100 100),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3260 u128 128),(R Z6705 u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u20 Z897 20),Z4704,(R Z7626 u128 128),(R u20 Z897 20)⟩,⟨(R u93 Z1593 93),Z5457,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2532 49),Z6000,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3568,Z6821,Z3568,Z3568⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30610 ok30610)
