import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s34836 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3490079) (lf 129755660517446) (lf 286725)) (node (lf 1026919682631049378) (lf 1008901980485435408) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953575583) (lf 1008911876090298432) (lf 12953575583) (lf 12953575583)) (node (lf 1826911) (lf 639588122027474956) (lf 1826911) (lf 1826911))) (node (node (lf 11476787339) (lf 3391829) (lf 7969885249331675054128) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 10201137176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679563) (lf 138001997955142) (lf 1679563) (lf 1679563)) (node (lf 7986864231) (lf 1062939681140604964) (lf 7986864231) (lf 7986864231))) (node (node (lf 29139004465157) (lf 1597456) (lf 29139004465157) (lf 29139004465157)) (node (lf 12282388627) (lf 100066161770526) (lf 12282388627) (lf 12282388627)) (node (lf 15101206733) (lf 1130531059751780372) (lf 15101206733) (lf 15101206733)) (node (lf 62129856946257) (lf 90169349013516) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1261056277933662230) (lf 954868679756480547) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 3825639449) (lf 105564793733166) (lf 3825639449) (lf 3825639449)) (node (lf 53332287348821) (lf 1062940781927301158) (lf 53332287348821) (lf 53332287348821)) (node (lf 1112522164304265398) (lf 8707691946493453205524) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1335443) (lf 3457325) (lf 6789149506826970382372) (lf 1335443)) (node (lf 1035923583015338118) (lf 131948912115728) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 565315) (lf 1080976068271767624) (lf 565315) (lf 565315)) (node (lf 1013431976714764496) (lf 738668413341433870) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 112710479093893) (lf 3408225) (lf 8707800052675719594040) (lf 112710479093893)) (node (lf 105015240155303) (lf 7084324429206577840156) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827939107644646129676) (lf 16845471756) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584161865) (lf 1044931879700856880) (lf 7584161865) (lf 7584161865))) (node (node (lf 99516339626117) (lf 918820090991370268) (lf 99516339626117) (lf 99516339626117)) (node (lf 93091568025198314593337364) (lf 117658348077086) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 1130537656955863062) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129454063665) (lf 9002839847275296391180) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 972878684850667656) (lf 1080976068271767619) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 516147) (lf 131953073193006) (lf 516147) (lf 516147)) (node (lf 123709622509721) (lf 1130537658700693552) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056435) (lf 8560226081394077073430) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221601413) (lf 3506491) (lf 8707755005684329529380) (lf 13221601413)) (node (lf 1333122668064800804) (lf 85772107743256) (lf 1333122668064800804) (lf 1333122668064800804)) (node (lf 125907840311429) (lf 117661435084876) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892515) (lf 1098959682066612244) (lf 1892515) (lf 1892515))) (node (node (lf 11745222795) (lf 3342701) (lf 9003083072441500418116) (lf 11745222795)) (node (lf 35737416622125) (lf 7822284264148849655836) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854107422429315212) (lf 1130534357749841932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194605) (lf 1062957273326649412) (lf 7584194605) (lf 7584194605))) (node (node (lf 47832447049751) (lf 878297596391964716) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002839869819446395028) (lf 8855301941074556616748) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406084) (lf 16846028880) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085498367650955440) (lf 127552879132686) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 121508719730837) (lf 16107462768) (lf 121508719730837) (lf 121508719730837)) (node (lf 2056371) (lf 112162266251316) (lf 2056371) (lf 2056371)) (node (lf 1827037) (lf 1130522266879852612) (lf 1827037) (lf 1827037)) (node (lf 3449251) (lf 114360350015526) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134610055) (lf 3293511) (lf 8707755006783841157158) (lf 10134610055)) (node (lf 90673421238059478307651620) (lf 810731500642664472) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430036103) (lf 85222084378644) (lf 14430036103) (lf 14430036103)) (node (lf 6778560549) (lf 13154451524) (lf 6778560549) (lf 6778560549))) (node (node (lf 1204243) (lf 3473789) (lf 1204243) (lf 1204243)) (node (lf 106114751783085) (lf 131951865233436) (lf 106114751783085) (lf 106114751783085)) (node (lf 1071971074081079438) (lf 1130534357884059662) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1067481769849749676) (lf 1107999866670202960) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118209782210711) (lf 864790095440904244) (lf 118209782210711) (lf 118209782210711)) (node (lf 100617327796375) (lf 117659287601196) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881991) (lf 891802896575283236) (lf 122610110881991) (lf 122610110881991)) (node (lf 64328208916533) (lf 107762072190996) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 303139) (lf 10469212176) (lf 303139) (lf 303139)) (node (lf 12953559221) (lf 918834384642572342) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 1130522267685158992) (lf 6510321749) (lf 6510321749)) (node (lf 3162391) (lf 108863999754296) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 129756331606096) (lf 1106053)) (node (lf 1368103) (lf 1080962874132037648) (lf 1368103) (lf 1368103)) (node (lf 864796144030826654) (lf 8855355995265201438784) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101321431) (lf 738667313829806092) (lf 15101321431) (lf 15101321431))) (node (node (lf 24740152582155) (lf 3539285) (lf 8560226095687728234544) (lf 24740152582155)) (node (lf 8707709976289488437388) (lf 8855392002071987912728) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1663115) (lf 138003205914712) (lf 1663115) (lf 1663115)) (node (lf 6912794663) (lf 882796795557085222) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321931657363) (lf 10939990040) (lf 86321931657363) (lf 86321931657363)) (node (lf 1482805) (lf 105563719991326) (lf 1482805) (lf 1482805)) (node (lf 131956429430988) (lf 1130537656821645332) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129856913457) (lf 107761535320076) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 119307280507029) (lf 1008913531800387648) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416639157) (lf 1008901980485648430) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348761) (lf 1130504673351368752) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577798329) (lf 90170020102166) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1409392645) (lf 3506479) (lf 6789194542823244169252) (lf 1409392645)) (node (lf 3825524773) (lf 13690830864) (lf 3825524773) (lf 3825524773)) (node (lf 1614019) (lf 1080980466318344264) (lf 1614019) (lf 1614019)) (node (lf 123709958062288) (lf 675621317093015572) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 918820095354028164) (lf 3539297) (lf 9003074058645175894072) (lf 918820095354028164)) (node (lf 131403519221903) (lf 94568469331996) (lf 131403519221903) (lf 131403519221903)) (node (lf 112713566560397) (lf 792718755963994124) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957033582820) (lf 1107982274484158512) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 6641530511650192507012) (lf 13087506460) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 99517816152213) (lf 7527055302971760164908) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974708232082422267924) (lf 11141341222) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192107185) (lf 7674737324360576057356) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1286299) (lf 13691805772) (lf 1286299) (lf 1286299)) (node (lf 11584834534455200006170) (lf 7822284277342989189172) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 14564368537) (lf 936849887965347896) (lf 14564368537) (lf 14564368537)) (node (lf 925793) (lf 107763145932836) (lf 925793) (lf 925793)))) (node (node (node (lf 7231862348606289805445) (lf 3440961) (lf 8781695104366632828964) (lf 7231862348606289805445)) (node (lf 7181033515) (lf 86871619387416) (lf 7181033515) (lf 7181033515)) (node (lf 1026932878448541828) (lf 8265105231896812109908) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990851) (lf 828744803935518742) (lf 1990851) (lf 1990851))) (node (node (lf 11745353871) (lf 3482023) (lf 9003074066341757288518) (lf 11745353871)) (node (lf 3288719377) (lf 954848888547246108) (lf 3288719377) (lf 3288719377)) (node (lf 14027415695) (lf 16845488142) (lf 14027415695) (lf 14027415695)) (node (lf 110016382146554406048989228) (lf 936857583271673926) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 118207768879251) (lf 918841537910636588) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772796967) (lf 1080958476085690412) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002017000365523092) (lf 16846225512) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896691) (lf 7305649321597894688782) (lf 16577896691) (lf 16577896691))) (node (node (lf 990895282651873420) (lf 774702701744422928) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9224227824150015983770) (lf 116560312827956) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810587) (lf 1130533261996294212) (lf 1810587) (lf 1810587)) (node (lf 3195149) (lf 130853024677926) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355901063) (lf 3457353) (lf 9002983976757023670310) (lf 13355901063)) (node (lf 90673421238059478307602444) (lf 819738699897421848) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729259987013) (lf 2056328) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 15570370664) (lf 15638241445) (lf 15638241445))) (node (node (lf 14161191059) (lf 89620666875920) (lf 14161191059) (lf 14161191059)) (node (lf 105564995961004) (lf 7895981169550786134046) (lf 105564995961004) (lf 105564995961004)) (node (lf 1712209) (lf 738675560972320788) (lf 1712209) (lf 1712209)) (node (lf 1648378493627318318) (lf 1098997065461956696) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 7896026205551489900690) (lf 12080930868) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653869361651925142) (lf 8264952088618760306734) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 1062939682415673380) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443547861) (lf 134150351650836) (lf 16443547861) (lf 16443547861))) (node (node (lf 1368227) (lf 1008893184392282128) (lf 1368227) (lf 1368227)) (node (lf 12685058205) (lf 12214403126) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 1044953871208480856) (lf 6241820749) (lf 6241820749)) (node (lf 3473689) (lf 129754720993336) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 135254426697816) (lf 1597573)) (node (lf 30239724199943) (lf 954868679756480528) (lf 30239724199943) (lf 30239724199943)) (node (lf 106115691389105) (lf 116561118134336) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967038111) (lf 882782501905924108) (lf 14967038111) (lf 14967038111))) (node (node (lf 42333143965709) (lf 3211609) (lf 8707908134668730171440) (lf 42333143965709)) (node (lf 61026184060943) (lf 117657945423896) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162629) (lf 138004682309742) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257831) (lf 1044926382142717990) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108525670547) (lf 711654507528044572) (lf 117108525670547) (lf 117108525670547)) (node (lf 64324987412517) (lf 7896125284738862252062) (lf 64324987412517) (lf 64324987412517)) (node (lf 14295916691) (lf 1130494776001740822) (lf 14295916691) (lf 14295916691)) (node (lf 7584194665) (lf 127552744914956) (lf 7584194665) (lf 7584194665))) (node (node (lf 101715094446217) (lf 112163272884296) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288703129) (lf 112161863598126) (lf 106115288703129) (lf 106115288703129)) (node (lf 48933972287513) (lf 1130517867491098672) (lf 48933972287513) (lf 48933972287513)) (node (lf 16443449529) (lf 129752439291926) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 4630683653) (lf 3424565) (lf 9002839860469435924516) (lf 4630683653)) (node (lf 7046897703) (lf 1080987063388209168) (lf 7046897703) (lf 7046897703)) (node (lf 1613893) (lf 14362001480) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 828743704423890964) (lf 1892581) (lf 1892581))) (node (node (lf 918828892453707908) (lf 3309923) (lf 8560181070686570725444) (lf 918828892453707908)) (node (lf 7010555477762724118670) (lf 7084360458003596869660) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323533) (lf 1130511268005314572) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 972878683709308984) (lf 15906726091) (lf 15906726091))) (node (node (lf 7822230220957683957892) (lf 819744752982736926) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973625493) (lf 7822230229749414133804) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307530389) (lf 12349300792) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507057856721) (lf 8707836057283482812428) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1286173) (lf 14362001443) (lf 1286173) (lf 1286173)) (node (lf 1548443) (lf 954862082686779444) (lf 1548443) (lf 1548443)) (node (lf 761939) (lf 1130534360702631992) (lf 761939) (lf 761939)) (node (lf 3187075) (lf 127554355527716) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764852231) (lf 3195205) (lf 7969786164642314584102) (lf 4764852231)) (node (lf 11745452171) (lf 94568200896536) (lf 11745452171) (lf 11745452171)) (node (lf 56630687899719) (lf 131955623329876) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315726437) (lf 972859992011636758) (lf 7315726437) (lf 7315726437))) (node (node (lf 44533509398543) (lf 3211639) (lf 9003074076237361938520) (lf 44533509398543)) (node (lf 4362477613) (lf 7896125283639350624284) (lf 4362477613) (lf 4362477613)) (node (lf 16040845521) (lf 1130500273023090702) (lf 16040845521) (lf 16040845521)) (node (lf 132507057823949) (lf 1071965572093034566) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 100615582834823) (lf 11543273516) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424767508503) (lf 8265060173910305767468) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106488855) (lf 16375513115) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880243) (lf 6789149494732342476814) (lf 16577880243) (lf 16577880243))) (node (node (lf 10551960965571011592206) (lf 954846689523597328) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575901) (lf 123157382692916) (lf 4362575901) (lf 4362575901)) (node (lf 1826971) (lf 1130537660042870852) (lf 1826971) (lf 1826971)) (node (lf 3375377) (lf 108863462883376) (lf 3375377) (lf 3375377)))) (node (node (node (lf 83572078723204) (lf 3440973) (lf 7969822198936891752496) (lf 83572078723204)) (node (lf 95119232770189) (lf 7822284261949826400280) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933703852101) (lf 91269868093478) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443547845) (lf 16509894774) (lf 16443547845) (lf 16443547845))) (node (node (lf 1220629) (lf 10939334672) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 8264925058224903012382) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 828747553519894548) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058031) (lf 1071986462813962348) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1253401) (lf 864791188510081078) (lf 1253401) (lf 1253401)) (node (lf 35737953558581) (lf 8264961095818015064110) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116066455) (lf 882796796832153638) (lf 135804116066455) (lf 135804116066455)) (node (lf 1103514964915290292) (lf 8707601874500905631764) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3557138469) (lf 94562832187408) (lf 3557138469) (lf 3557138469)) (node (lf 4362592311) (lf 112162400469046) (lf 4362592311) (lf 4362592311)) (node (lf 6241755165) (lf 1130537661385048152) (lf 6241755165) (lf 6241755165)) (node (lf 3440925) (lf 114362363281476) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597575) (lf 3457321) (lf 135255768875116) (lf 1597575)) (node (lf 127005875364007) (lf 112155286896656) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115624304824) (lf 8855446067257749012544) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510288977) (lf 1062926487001071628) (lf 6510288977) (lf 6510288977))) (node (node (lf 95118293049483) (lf 3440987) (lf 9002893914660080746552) (lf 95118293049483)) (node (lf 91277957880799342247591950) (lf 6346391615862070296604) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100344827939109294114947140) (lf 1130481581190922252) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577781959) (lf 882802293115224112) (lf 16577781959) (lf 16577781959))) (node (node (lf 117108525703317) (lf 819740898585133084) (lf 117108525703317) (lf 117108525703317)) (node (lf 64325255864341) (lf 8265096195010743402526) (lf 64325255864341) (lf 64325255864341)) (node (lf 1744981) (lf 1130511268676403222) (lf 1744981) (lf 1744981)) (node (lf 7584194609) (lf 9002749775282748817420) (lf 7584194609) (lf 7584194609))) (node (node (lf 828746454143238280) (lf 589891) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864792845495992472) (lf 116559910174766) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123709622509781) (lf 1062946279485440048) (lf 123709622509781) (lf 123709622509781)) (node (lf 135256306548920) (lf 8560036930209727168534) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 11074084997) (lf 3359035) (lf 8707745998485074772004) (lf 11074084997)) (node (lf 7046897713) (lf 7084252369413516525592) (lf 7046897713) (lf 7046897713)) (node (lf 97926681115941660810297348) (lf 8855392030659290234956) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 972858892500008980) (lf 1876131) (lf 1876131))) (node (node (lf 25840603766799) (lf 3309929) (lf 8560262135479863541828) (lf 25840603766799)) (node (lf 8781505959783715618958) (lf 98966515908636) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898132676) (lf 1044920335097200652) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742797) (lf 891820487486259268) (lf 7315742797) (lf 7315742797))) (node (node (lf 30238650343447) (lf 10940039198) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702322458773) (lf 8264961094718503436332) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307415701) (lf 16845930564) (lf 119311307415701) (lf 119311307415701)) (node (lf 1085498367919587536) (lf 96766553096206) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10478164998020038606860) (lf 15033172003) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564827) (lf 12080185396) (lf 1564827) (lf 1564827)) (node (lf 680011) (lf 1130512371275055172) (lf 680011) (lf 680011)) (node (lf 3285391) (lf 96768163708966) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9597689991) (lf 3162439) (lf 8560172046994641551398) (lf 9597689991)) (node (lf 59926672416805) (lf 8264925054926368129048) (lf 59926672416805) (lf 59926672416805)) (node (lf 12027736542807803314182) (lf 85221547507724) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693637) (lf 11006967844) (lf 7315693637) (lf 7315693637))) (node (node (lf 10035389090457605750796) (lf 3219847) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4362477585) (lf 8855392004271011168284) (lf 4362477585) (lf 4362477585)) (node (lf 14966907023) (lf 1130522263255973902) (lf 14966907023) (lf 14966907023)) (node (lf 1080994218402152652) (lf 1044949471886901328) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 118208171532435) (lf 11678277678) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407855638) (lf 8855392013067104190508) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103366625961301253300994070) (lf 747687708499165220) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852679221) (lf 82473304375316) (lf 7852679221) (lf 7852679221))) (node (node (lf 999886538786652302) (lf 864776894657298448) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 499765) (lf 7822284278442500816950) (lf 499765) (lf 499765)) (node (lf 2056395) (lf 1130522267014070342) (lf 2056395) (lf 2056395)) (node (lf 3490065) (lf 129754184122416) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10201669764) (lf 3178833) (lf 7969876242132420296752) (lf 10201669764)) (node (lf 130304812916909) (lf 954846689523990552) (lf 130304812916909) (lf 130304812916909)) (node (lf 12101460473106039095364) (lf 138001058431032) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1892455) (lf 882795696045457444) (lf 1892455) (lf 1892455))) (node (node (lf 46732801122323) (lf 116553870237712) (lf 46732801122323) (lf 46732801122323)) (node (lf 92487031301390908245950482) (lf 7084369466302363254814) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750363153) (lf 936833944576983060) (lf 53331750363153) (lf 53331750363153)) (node (lf 1080995317913796782) (lf 81373255860236) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 48932092846101) (lf 12215148598) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953558553) (lf 7822284274044454305838) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076770979996205891734) (lf 1130517866820010022) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577880247) (lf 7231952420594004721684) (lf 16577880247) (lf 16577880247))) (node (node (lf 125906229502117) (lf 1008900880973791248) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309023) (lf 117659958689846) (lf 4228309023) (lf 4228309023)) (node (lf 15101304989) (lf 1130537662458789992) (lf 15101304989) (lf 15101304989)) (node (lf 3359007) (lf 134153572876356) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90119) (lf 3522847) (lf 135253218738246) (lf 90119)) (node (lf 1026915284114751620) (lf 11677319184) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12819292335) (lf 12885491776) (lf 12819292335) (lf 12819292335)) (node (lf 6510338135) (lf 666609719791747084) (lf 6510338135) (lf 6510338135))) (node (node (lf 7453250302387237781643) (lf 3424597) (lf 8560181059691454447664) (lf 7453250302387237781643)) (node (lf 8707655931444491223180) (lf 8855355973274968883224) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772262603) (lf 114359612276816) (lf 15772262603) (lf 15772262603)) (node (lf 7449927751) (lf 1098968478159634468) (lf 7449927751) (lf 7449927751))) (node (node (lf 46732801187861) (lf 864780748853870616) (lf 46732801187861) (lf 46732801187861)) (node (lf 16308953267) (lf 7822284265248361283614) (lf 16308953267) (lf 16308953267)) (node (lf 16174948557) (lf 1130533258775068692) (lf 16174948557) (lf 16174948557)) (node (lf 62129856946225) (lf 91268860657676) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1261056277933662228) (lf 954868685058244672) (lf 1261056277933662228) (lf 1261056277933662228)) (node (lf 4362543129) (lf 918829986596061230) (lf 4362543129) (lf 4362543129)) (node (lf 48934106603593) (lf 1130533259983028262) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577896681) (lf 8707745989688981749780) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1597587) (lf 3506477) (lf 7231871364596804927524) (lf 1597587)) (node (lf 1035927981061849222) (lf 589840) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 581699) (lf 13690830920) (lf 581699) (lf 581699)) (node (lf 1013431976714764496) (lf 792711608869978126) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 112711552835717) (lf 3440993) (lf 9002947957855609290808) (lf 112711552835717)) (node (lf 97318524477583) (lf 774704902646890524) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114897932) (lf 738675560435449868) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13282160193960349040712) (lf 1062946278210371632) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117108525670533) (lf 1008892084880695324) (lf 117108525670533) (lf 117108525670533)) (node (lf 93091568025198314593222676) (lf 123155906297886) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400632900) (lf 11006148635) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7583965233) (lf 7674728317161321299980) (lf 7583965233) (lf 7583965233))) (node (node (lf 972878684850651272) (lf 1080976073842098252) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 516139) (lf 7084369478396991160372) (lf 516139) (lf 516139)) (node (lf 14564384921) (lf 882806692436803640) (lf 14564384921) (lf 14564384921)) (node (lf 2056427) (lf 91270471270436) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 8560262117887677497380) (lf 11074183301)) (node (lf 1400875) (lf 711652308840333336) (lf 1400875) (lf 1400875)) (node (lf 125908377182341) (lf 8855446073854818779212) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990891) (lf 1107966881321369620) (lf 1990891) (lf 1990891))) (node (node (lf 96217938911367) (lf 3162479) (lf 7969930297422576746566) (lf 96217938911367)) (node (lf 26941189365777) (lf 8265006121918684200988) (lf 26941189365777) (lf 26941189365777)) (node (lf 8707854109071898083468) (lf 1098963530625744908) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129722466349) (lf 1071964472581406788) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 84023517546404981246148614) (lf 819749701120606252) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857884217955877012) (lf 105564659515436) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8117540287063797563540) (lf 14496784472) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085497268139327664) (lf 129751902421006) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 846763051944411276) (lf 16107044931) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1400987) (lf 7896161325630509187124) (lf 1400987) (lf 1400987)) (node (lf 1810643) (lf 1044942876092203076) (lf 1810643) (lf 1810643)) (node (lf 3482023) (lf 118758396592166) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208351879) (lf 3342663) (lf 8707800042780114944038) (lf 11208351879)) (node (lf 90673421184014633310388236) (lf 8264952076524132401176) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1035945575395639430) (lf 137998642511892) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906709733) (lf 13288669254) (lf 15906709733) (lf 15906709733))) (node (node (lf 1543675923) (lf 3506557) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849709) (lf 774706002158518302) (lf 132503030849709) (lf 132503030849709)) (node (lf 1071978771065159822) (lf 698140415546802196) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1080994217999302828) (lf 1044953869933412440) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 118209782145159) (lf 864790088998453300) (lf 118209782145159) (lf 118209782145159)) (node (lf 135801968320663) (lf 123156845821996) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610110881943) (lf 1130512369127571492) (lf 122610110881943) (lf 122610110881943)) (node (lf 13724904574675183108148) (lf 108861583835156) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 319523) (lf 774706000279355408) (lf 319523) (lf 319523)) (node (lf 12953559213) (lf 963870381587365942) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 1044949473161969744) (lf 6510321741) (lf 6510321741)) (node (lf 3375385) (lf 114361557975096) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138821) (lf 3326245) (lf 135253889826896) (lf 1138821)) (node (lf 3691372583) (lf 12080021520) (lf 3691372583) (lf 3691372583)) (node (lf 1581121) (lf 112163071557696) (lf 1581121) (lf 1581121)) (node (lf 1843423) (lf 747674513084563468) (lf 1843423) (lf 1843423))) (node (node (lf 15944059559941) (lf 3359063) (lf 8560262124484747264048) (lf 15944059559941)) (node (lf 1433647) (lf 116558433779736) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 127553751810152) (lf 1679437) (lf 1679437)) (node (lf 16040927463) (lf 891803994811842598) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516071190675) (lf 10201096216) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638579237) (lf 954849988058873886) (lf 31339638579237) (lf 31339638579237)) (node (lf 5839167571) (lf 1107970730417373204) (lf 5839167571) (lf 5839167571)) (node (lf 7584211025) (lf 108861046964236) (lf 7584211025) (lf 7584211025))) (node (node (lf 101715094462601) (lf 12886237248) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719513) (lf 1080959575597318190) (lf 106115288719513) (lf 106115288719513)) (node (lf 48934106505241) (lf 882802294390292528) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577667257) (lf 101165136543766) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 2483134469) (lf 3227955) (lf 7969786163542802956324) (lf 2483134469)) (node (lf 7046750245) (lf 1080980466318344208) (lf 7046750245) (lf 7046750245)) (node (lf 1630403) (lf 14227767368) (lf 1630403) (lf 1630403)) (node (lf 123709823844560) (lf 9933226004) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 918828891447050372) (lf 3195235) (lf 9003083065844430651448) (lf 918828891447050372)) (node (lf 96218744414351) (lf 7084333436405832597532) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323589) (lf 1130500272888872972) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976939) (lf 882806691161735224) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822122132367603810436) (lf 774708756708950046) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103916265447589) (lf 8264925065921484406828) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726246480931749908) (lf 16845684774) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192074449) (lf 7969930265536739541004) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1302683) (lf 14228414548) (lf 1302683) (lf 1302683)) (node (lf 1564861) (lf 8265006135112823734324) (lf 1564861) (lf 1564861)) (node (lf 15101272217) (lf 1130522266074546232) (lf 15101272217) (lf 15101272217)) (node (lf 925761) (lf 108862657576996) (lf 925761) (lf 925761)))) (node (node (node (lf 1105927) (lf 3473729) (lf 9003074047650059616292) (lf 1105927)) (node (lf 11745468587) (lf 7084324427007554584600) (lf 11745468587) (lf 11745468587)) (node (lf 1026937276495052932) (lf 8855401042256591503444) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990819) (lf 882787999464062998) (lf 1990819) (lf 1990819))) (node (node (lf 783713206178758790) (lf 3195253) (lf 8560262142076933308496) (lf 783713206178758790)) (node (lf 7583703087) (lf 1008892084880998428) (lf 7583703087) (lf 7583703087)) (node (lf 14966988999) (lf 747682759824424974) (lf 14966988999) (lf 14966988999)) (node (lf 132507057873101) (lf 972886380290703430) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 87421443301511) (lf 1080958479508570156) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772796951) (lf 11543314476) (lf 31339772796951) (lf 31339772796951)) (node (lf 9003002018649834291348) (lf 15838961772) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443662547) (lf 7969732108252646506510) (lf 16443662547) (lf 16443662547))) (node (node (lf 8117414155484147122316) (lf 810731499300257808) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548349) (lf 8265105214304626065460) (lf 1548349) (lf 1548349)) (node (lf 1827027) (lf 1071964473856475204) (lf 1827027) (lf 1827027)) (node (lf 3244301) (lf 135251071254566) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13356032135) (lf 3244363) (lf 9003074048749571244070) (lf 13356032135)) (node (lf 97318390292645) (lf 8264961083723387158552) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933703852103) (lf 90170356465700) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443613413) (lf 15838806124) (lf 16443613413) (lf 16443613413))) (node (node (lf 12013723795) (lf 94568939094032) (lf 12013723795) (lf 12013723795)) (node (lf 131953275027628) (lf 8264916051025648255006) (lf 131953275027628) (lf 131953275027628)) (node (lf 53331750395977) (lf 747682760227078164) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194347) (lf 1108004264716714072) (lf 16175194347) (lf 16175194347))) (node (node (lf 7896026202252887867526) (lf 12080144436) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076626847213796245654) (lf 98967723868206) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 118211661586583) (lf 792724804284579878) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547829) (lf 135249863294996) (lf 16443547829) (lf 16443547829))) (node (node (lf 1400995) (lf 10603446288) (lf 1400995) (lf 1400995)) (node (lf 12684992669) (lf 7896125297933001785398) (lf 12684992669) (lf 12684992669)) (node (lf 761941) (lf 1130531064315183192) (lf 761941) (lf 761941)) (node (lf 3522841) (lf 134152767569976) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1138823) (lf 3375401) (lf 129757942218856) (lf 1138823)) (node (lf 56628540203047) (lf 1008911876090232848) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115557171377) (lf 8265105220901695832128) (lf 106115557171377) (lf 106115557171377)) (node (lf 1826975) (lf 936825697434468364) (lf 1826975) (lf 1826975))) (node (node (lf 42334217707533) (lf 3277145) (lf 8781695110963702595632) (lf 42334217707533)) (node (lf 61026049777679) (lf 8855446045267516456984) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388872717) (lf 134150821576820) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577847527) (lf 1062940780652232742) (lf 16577847527) (lf 16577847527))) (node (node (lf 117110136283283) (lf 774708756574732316) (lf 117110136283283) (lf 117110136283283)) (node (lf 64324987412501) (lf 8265060166213724373022) (lf 64324987412501) (lf 64324987412501)) (node (lf 16309215443) (lf 1130500273559961622) (lf 16309215443) (lf 16309215443)) (node (lf 62129722695761) (lf 129751768203276) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 119307280490633) (lf 116561319460936) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953526453) (lf 7896161322331974303790) (lf 12953526453) (lf 12953526453)) (node (lf 53332287234073) (lf 1130522265537675312) (lf 53332287234073) (lf 53332287234073)) (node (lf 15638143161) (lf 135249997512726) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 4630814725) (lf 3506485) (lf 7305793448880598712356) (lf 4630814725)) (node (lf 3825606693) (lf 15033171984) (lf 3825606693) (lf 3825606693)) (node (lf 46734412161093) (lf 15033172040) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 882786899952435220) (lf 1925349) (lf 1925349))) (node (node (lf 1171471) (lf 3342691) (lf 8707755023276515573828) (lf 1171471)) (node (lf 8781505959783715651750) (lf 810733699665920028) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306960629957) (lf 891797947766325260) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023324234301610) (lf 1044936277747367992) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7822230220957885309060) (lf 864780749256523806) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702591025317) (lf 8264952087519248678956) (lf 134702591025317) (lf 134702591025317)) (node (lf 117112149942421) (lf 16845832248) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507057856689) (lf 8707908114877520871436) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10478020865789331144716) (lf 14362632278) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056381) (lf 963869282075738164) (lf 2056381) (lf 2056381)) (node (lf 761931) (lf 1130537659237564472) (lf 761931) (lf 761931)) (node (lf 3195139) (lf 129753378816036) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617434119) (lf 3227973) (lf 8560081975002093977638) (lf 2617434119)) (node (lf 15772016811) (lf 7084333434206809341976) (lf 15772016811) (lf 15772016811)) (node (lf 47833655336967) (lf 123159664394326) (lf 47833655336967) (lf 47833655336967)) (node (lf 7852597349) (lf 1044917586049695766) (lf 7852597349) (lf 7852597349))) (node (node (lf 44533509398541) (lf 3252619) (lf 44533509398541) (lf 44533509398541)) (node (lf 3288702993) (lf 8265060165114212745244) (lf 3288702993) (lf 3288702993)) (node (lf 16040730767) (lf 1130504671069667342) (lf 16040730767) (lf 16040730767)) (node (lf 132507057823917) (lf 1098987169857306694) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118207768879239) (lf 13087637548) (lf 118207768879239) (lf 118207768879239)) (node (lf 30239992635415) (lf 8855355984270085161004) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254295) (lf 16510050422) (lf 65426915254295) (lf 65426915254295)) (node (lf 16309182643) (lf 8560036925811680657422) (lf 16309182643) (lf 16309182643))) (node (node (lf 10551960982613777399830) (lf 1080947480969019408) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 532541) (lf 131953475846196) (lf 532541) (lf 532541)) (node (lf 1728715) (lf 1107993270875504708) (lf 1728715) (lf 1728715)) (node (lf 3408145) (lf 114361021104176) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9195012228) (lf 3457357) (lf 8560118009296671146032) (lf 9195012228)) (node (lf 103915728511141) (lf 8265006119719660945432) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729796874309) (lf 137999850471462) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 747687707224096804) (lf 16443547813) (lf 16443547813))) (node (node (lf 15944596496403) (lf 13086818320) (lf 15944596496403) (lf 15944596496403)) (node (lf 3691421747) (lf 95668115193886) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395921) (lf 1130504671472320532) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194287) (lf 1099008060578234476) (lf 16175194287) (lf 16175194287))) (node (node (lf 31337759301653) (lf 107214598111286) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825655861) (lf 100067235512366) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571270) (lf 1130511269750145062) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023543) (lf 8560036929110215540756) (lf 2023543) (lf 2023543))) (node (node (lf 3557072901) (lf 918828887084204048) (lf 3557072901) (lf 3557072901)) (node (lf 4362592303) (lf 8265096208204882935862) (lf 4362592303) (lf 4362592303)) (node (lf 761885) (lf 1130538760896692312) (lf 761885) (lf 761885)) (node (lf 3473693) (lf 118760409858116) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204363) (lf 3375405) (lf 135255903092846) (lf 1204363)) (node (lf 127005338427527) (lf 116553870278672) (lf 127005338427527) (lf 127005338427527)) (node (lf 106115624304816) (lf 123158187999296) (lf 106115624304816) (lf 106115624304816)) (node (lf 12986944728738600517712) (lf 666610819303374862) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112710479093899) (lf 3539291) (lf 8707755016679445807160) (lf 112710479093899)) (node (lf 91277957943850287122169870) (lf 6715326497336932417564) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344237589254090412032012) (lf 698139315498287116) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781927) (lf 891809492369981488) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516071190661) (lf 864780749122306076) (lf 99516071190661) (lf 99516071190661)) (node (lf 64324987297813) (lf 8855392005370522796062) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610181) (lf 1130522263792844822) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129722499121) (lf 6789149493632830849036) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 972861642219094152) (lf 1597512) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499763) (lf 8265105211006091182126) (lf 499763) (lf 499763)) (node (lf 14564384981) (lf 1130533260654116912) (lf 14564384981) (lf 14564384981)) (node (lf 1108019664322756792) (lf 7674728322658879438870) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 13221568645) (lf 3391803) (lf 9002893903664964468772) (lf 13221568645)) (node (lf 1333096279248781348) (lf 702645109585575960) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 97926681115943859833552900) (lf 116561923440716) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 1044916486538067988) (lf 1925351) (lf 1925351))) (node (node (lf 9961448974183116652550) (lf 3178861) (lf 8707836088069808390212) (lf 9961448974183116652550)) (node (lf 8781505959233624260750) (lf 8264961085922410414108) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8117504253868195217548) (lf 1130531059214909452) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315742765) (lf 936856483760046148) (lf 7315742765) (lf 7315742765))) (node (node (lf 47830836387863) (lf 10603749406) (lf 47830836387863) (lf 47830836387863)) (node (lf 6936804533563976614036) (lf 100067101294636) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704738771093) (lf 13288824902) (lf 134704738771093) (lf 134704738771093)) (node (lf 1085498367919587504) (lf 101164599672846) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 85837127663780156267462668) (lf 15033720928) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056383) (lf 7822338320538517733428) (lf 2056383) (lf 2056383)) (node (lf 679963) (lf 936856485035114564) (lf 679963) (lf 679963)) (node (lf 3293443) (lf 101166210285606) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 8707745999584586399782) (lf 10134560903)) (node (lf 59926672416781) (lf 95667712540696) (lf 59926672416781) (lf 59926672416781)) (node (lf 98531217821732469624815622) (lf 137998105640972) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 11141185574) (lf 7315693605) (lf 7315693605))) (node (node (lf 10035389090457605750796) (lf 3391869) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 7583834161) (lf 116558702215196) (lf 7583834161) (lf 7583834161)) (node (lf 16040648847) (lf 1130531059349127182) (lf 16040648847) (lf 16040648847)) (node (lf 1080994218402152620) (lf 1062963870396416080) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 118209782145171) (lf 11677491246) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957911) (lf 116559775957036) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151126) (lf 792723704772952100) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 64329148440629) (lf 90169885884436) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 999903581552459926) (lf 85766739034128) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094009373) (lf 8265006136212335362102) (lf 4094009373) (lf 4094009373)) (node (lf 1663131) (lf 1044943975603830854) (lf 1663131) (lf 1663131)) (node (lf 3522833) (lf 130853695766576) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1006739467) (lf 3211601) (lf 8560172052492199690288) (lf 1006739467)) (node (lf 130304007577741) (lf 963853888912949272) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 107762542510148) (lf 1663051) (lf 1663051)) (node (lf 7449944167) (lf 891802895300214820) (lf 7449944167) (lf 7449944167))) (node (node (lf 29139004497941) (lf 131954482479120) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282405043) (lf 819741998432305182) (lf 12282405043) (lf 12282405043)) (node (lf 62127843385361) (lf 972862741596012564) (lf 62127843385361) (lf 62127843385361)) (node (lf 1974385) (lf 8707529812508821061644) (lf 1974385) (lf 1974385))) (node (node (lf 1261038683667218452) (lf 12214362166) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 3825655833) (lf 7896071250339426730030) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061472918) (lf 1130522264866586662) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 7305739396888977145876) (lf 16577781975) (lf 16577781975))) (node (node (lf 125905692565637) (lf 1080958476085461008) (lf 125905692565637) (lf 125905692565637)) (node (lf 4228243487) (lf 123157516910646) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 1130534364192292972) (lf 14832804045) (lf 14832804045)) (node (lf 3408159) (lf 135253084520516) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 155655) (lf 3178789) (lf 118761215164496) (lf 155655)) (node (lf 1026919682161262724) (lf 98960878764048) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12819292319) (lf 7822338327135587500096) (lf 12819292319) (lf 12819292319)) (node (lf 6510338079) (lf 675616919046504460) (lf 6510338079) (lf 6510338079))) (node (node (lf 1155085) (lf 3473749) (lf 8707755012281399296048) (lf 1155085)) (node (lf 8707709976289488486540) (lf 112160387203096) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980235) (lf 138002669043792) (lf 13758980235) (lf 13758980235)) (node (lf 7986798663) (lf 792724803009511462) (lf 7986798663) (lf 7986798663))) (node (node (lf 46732801122309) (lf 918817891968114712) (lf 46732801122309) (lf 46732801122309)) (node (lf 16308920467) (lf 8265006123018195828766) (lf 16308920467) (lf 16308920467)) (node (lf 16175079633) (lf 1130534358286712852) (lf 16175079633) (lf 16175079633)) (node (lf 7584211049) (lf 96766418878476) (lf 7584211049) (lf 7584211049))) (node (node (lf 84122774184073) (lf 954868679756505152) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719541) (lf 954858784151896110) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106603545) (lf 1071947981182058534) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577896633) (lf 9002983966861419020308) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 7969741127546529169444) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 1008918473160097808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 614467) (lf 963886874261880904) (lf 614467) (lf 614467)) (node (lf 123709958095064) (lf 936826796946096142) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 112711552966797) (lf 3473761) (lf 8707836081472738623544) (lf 112711552966797)) (node (lf 131403519221927) (lf 7527046286976412385308) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724082885) (lf 747682759690207244) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175145191) (lf 1071953477465129008) (lf 16175145191) (lf 16175145191))) (node (node (lf 117110136348821) (lf 10940022812) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973740197) (lf 131951999451166) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762089264516544363790356) (lf 11007123492) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107241) (lf 7969876222341210996748) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 237595) (lf 13691543628) (lf 237595) (lf 237595)) (node (lf 417835) (lf 8264961099116549947444) (lf 417835) (lf 417835)) (node (lf 15101272277) (lf 1130511270958104632) (lf 15101272277) (lf 15101272277)) (node (lf 958573) (lf 96768029491236) (lf 958573) (lf 958573)))) (node (node (node (lf 13221666949) (lf 3375425) (lf 8707836070477622345764) (lf 13221666949)) (node (lf 3154485291) (lf 7822131139562495524888) (lf 3154485291) (lf 3154485291)) (node (lf 1026937276964839618) (lf 123158993305676) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1925315) (lf 10067443734) (lf 1925315) (lf 1925315))) (node (node (lf 10671480967) (lf 3244399) (lf 8560226107782356140102) (lf 10671480967)) (node (lf 62125695688749) (lf 105563585773596) (lf 62125695688749) (lf 62125695688749)) (node (lf 14027415751) (lf 1130485979371716622) (lf 14027415751) (lf 14027415751)) (node (lf 7315693613) (lf 1098986070345678916) (lf 7315693613) (lf 7315693613))) (node (node (lf 87421443301523) (lf 107213927022636) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857885867424645268) (lf 918828887084433452) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834406036) (lf 16846094424) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986913395) (lf 135249460641806) (lf 7986913395) (lf 7986913395))) (node (node (lf 990878240020267148) (lf 16107724912) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056363) (lf 8265096207105371308084) (lf 2056363) (lf 2056363)) (node (lf 1810635) (lf 1130531062973005892) (lf 1810635) (lf 1810635)) (node (lf 3514795) (lf 127554489745446) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355835527) (lf 3408201) (lf 8560262118987189125158) (lf 13355835527)) (node (lf 90673421238059478307651596) (lf 98966247473176) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535120453701) (lf 137998776729622) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443580645) (lf 13959757904) (lf 16443580645) (lf 16443580645))) (node (node (lf 10134659219) (lf 3539325) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607919) (lf 7527046288075924013086) (lf 132504104607919) (lf 132504104607919)) (node (lf 1071978771065127054) (lf 1130485979774369812) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1957999) (lf 1062968268442927192) (lf 1957999) (lf 1957999))) (node (node (lf 6715326495144419672198) (lf 954862087988478004) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7010591510958326464662) (lf 131952938975276) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415303) (lf 1130522264732368932) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443662549) (lf 118757188632596) (lf 16443662549) (lf 16443662549))) (node (node (lf 417827) (lf 783713199668314128) (lf 417827) (lf 417827)) (node (lf 12953559197) (lf 1008906378532159542) (lf 12953559197) (lf 12953559197)) (node (lf 794717) (lf 1130531063778312272) (lf 794717) (lf 794717)) (node (lf 3408153) (lf 118759604551736) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 127557845188696) (lf 1204357)) (node (lf 3154436103) (lf 864791188308672528) (lf 3154436103) (lf 3154436103)) (node (lf 4362543153) (lf 8265096213702441074752) (lf 4362543153) (lf 4362543153)) (node (lf 15101321375) (lf 792710509358350348) (lf 15101321375) (lf 15101321375))) (node (node (lf 24740152582149) (lf 3408215) (lf 8707836077074692112432) (lf 24740152582149)) (node (lf 26941189316623) (lf 8265105198911463276568) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388921869) (lf 138004279656552) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577798375) (lf 936839991085629478) (lf 16577798375) (lf 16577798375))) (node (node (lf 117108257235091) (lf 13087473688) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339638579221) (lf 963857187447832606) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430150867) (lf 10403102742) (lf 14430150867) (lf 14430150867)) (node (lf 7584210993) (lf 114358605185036) (lf 7584210993) (lf 7584210993))) (node (node (lf 119307280507017) (lf 12885450816) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953526455) (lf 11677532206) (lf 12953526455) (lf 12953526455)) (node (lf 53332287332425) (lf 1130511270421233712) (lf 53332287332425) (lf 53332287332425)) (node (lf 16443580633) (lf 108861718052886) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 4630618117) (lf 3375413) (lf 8560081973902582349860) (lf 4630618117)) (node (lf 3825606695) (lf 14227767312) (lf 3825606695) (lf 3825606695)) (node (lf 1663171) (lf 1008923970718318664) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 747678911131074580) (lf 843877) (lf 843877))) (node (node (lf 918828892453707914) (lf 3228003) (lf 7674737355146901635140) (lf 918828892453707914)) (node (lf 131403384938639) (lf 8264925057125391384604) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724033677) (lf 828747552983023628) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960523) (lf 891813890416492600) (lf 7449960523) (lf 7449960523))) (node (node (lf 7822230220957885309074) (lf 783715955963707422) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103916265447573) (lf 95669054717996) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726248130400518164) (lf 11812429872) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507192074417) (lf 8560226075896518934540) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1269907) (lf 14227767363) (lf 1269907) (lf 1269907)) (node (lf 1548467) (lf 105565196386356) (lf 1548467) (lf 1548467)) (node (lf 1008925627905638552) (lf 1130531062167699512) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 794689) (lf 114360215797796) (lf 794689) (lf 794689)))) (node (node (node (lf 1543626759) (lf 3547567) (lf 6789194543922755797030) (lf 1543626759)) (node (lf 11611234443) (lf 8264916047727113371672) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172895966150788) (lf 117661971955796) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 891795198718820374) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 26939175854093) (lf 3277173) (lf 8707836094666878156880) (lf 26939175854093)) (node (lf 35737416622097) (lf 10469572636) (lf 35737416622097) (lf 35737416622097)) (node (lf 16040730823) (lf 1130494775464869902) (lf 16040730823) (lf 16040730823)) (node (lf 132507057873069) (lf 1044943974328762438) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 100615985504407) (lf 1080971124496269356) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772698647) (lf 7822338316140471222316) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 16846258284) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 8560027918612425900046) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302559) (lf 819738698689216528) (lf 1302559) (lf 1302559)) (node (lf 4362575925) (lf 117659824472116) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 1130534361507938372) (lf 1827019) (lf 1827019)) (node (lf 3293453) (lf 101166881374256) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7305658333200028598407) (lf 3375437) (lf 7231952435987167510576) (lf 7305658333200028598407)) (node (lf 97318390292621) (lf 100065759117336) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874311) (lf 137999716253732) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676933) (lf 15973023854) (lf 15906676933) (lf 15906676933))) (node (node (lf 14161207443) (lf 105564055535632) (lf 14161207443) (lf 14161207443)) (node (lf 131954281685166) (lf 94568603549726) (lf 131954281685166) (lf 131954281685166)) (node (lf 62127843418185) (lf 1130494775867523092) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192090799) (lf 1062977064535949416) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7896026205551489900678) (lf 13087703092) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651826838) (lf 7084369475098456277038) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164759) (lf 1130500274633703462) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443416757) (lf 6125057704176870785044) (lf 16443416757) (lf 16443416757))) (node (node (lf 1466531) (lf 783720896249823248) (lf 1466531) (lf 1466531)) (node (lf 864795044384964764) (lf 8265060179407863906358) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6241820701) (lf 1130533263338471512) (lf 6241820701) (lf 6241820701)) (node (lf 3375389) (lf 135252279214136) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204359) (lf 3408169) (lf 130857453863016) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 1080969471201902608) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 869299194305118384) (lf 8855401031261475225664) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1843297) (lf 972854494453497868) (lf 1843297) (lf 1843297))) (node (node (lf 42334217805837) (lf 3359067) (lf 9076843016143592292400) (lf 42334217805837)) (node (lf 91276186993368266130636814) (lf 123155503644696) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928820162573) (lf 138005084962932) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911047) (lf 1098969577671262246) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321931657349) (lf 783715955829489692) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339638464533) (lf 112160789856286) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 1130504671606538262) (lf 14430134419) (lf 14430134419)) (node (lf 62129722695729) (lf 135249326424076) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 119309428007061) (lf 131954482479176) (lf 119309428007061) (lf 119309428007061)) (node (lf 12416622745) (lf 8265096203806836424750) (lf 12416622745) (lf 12416622745)) (node (lf 12691760790363645214744) (lf 1044931880975925296) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 135256306680024) (lf 8560027923010472411158) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 9463472261) (lf 3359031) (lf 7969876235535350530084) (lf 9463472261)) (node (lf 7046832165) (lf 16107044880) (lf 7046832165) (lf 7046832165)) (node (lf 97926681115943860034904130) (lf 16107044936) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990885) (lf 891794099207192596) (lf 1990885) (lf 1990885))) (node (node (lf 25839664226315) (lf 3178857) (lf 7969930296323065118788) (lf 25839664226315)) (node (lf 8781442908838841073806) (lf 7527082315773431414812) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130305886822541) (lf 936833944040112140) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 1062950676256882744) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 864777994370547742) (lf 1237015) (lf 1237015)) (node (lf 134702591025301) (lf 8855247897879028072492) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510599237781) (lf 13153894427) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507057660081) (lf 90169483231246) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10478164980977407000588) (lf 14362001475) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564851) (lf 1008905279020531764) (lf 1564851) (lf 1564851)) (node (lf 778323) (lf 1130538758749208632) (lf 778323) (lf 778323)) (node (lf 3219847) (lf 134151425392676) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764917767) (lf 3260741) (lf 7674674288259443916838) (lf 4764917767)) (node (lf 1417261) (lf 783709902878392344) (lf 1417261) (lf 1417261)) (node (lf 12027736550504451858498) (lf 131955757547606) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047258181) (lf 1062931984559210518) (lf 7047258181) (lf 7047258181))) (node (node (lf 1225005488064806924) (lf 3449251) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 35737416605713) (lf 112160655638556) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040681671) (lf 882790748645785614) (lf 16040681671) (lf 16040681671)) (node (lf 132507057627309) (lf 1107994369112064070) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118209782161559) (lf 864786796906020910) (lf 118209782161559) (lf 118209782161559)) (node (lf 93694038668630720082395158) (lf 112161729380396) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426780905495) (lf 16846340214) (lf 65426780905495) (lf 65426780905495)) (node (lf 9224480056519836713138) (lf 8560081961807954444302) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960982613777399822) (lf 10200743952) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094074925) (lf 864791188845625398) (lf 4094074925) (lf 4094074925)) (node (lf 2056403) (lf 1130538759554515012) (lf 2056403) (lf 2056403)) (node (lf 3440913) (lf 118759067680816) (lf 3440913) (lf 3440913)))) (node (node (node (lf 83572078723204) (lf 3490125) (lf 7305793455477668479024) (lf 83572078723204)) (node (lf 97318390243469) (lf 8855301930079440338968) (lf 97318390243469) (lf 97318390243469)) (node (lf 57730333745221) (lf 138000521560112) (lf 57730333745221) (lf 57730333745221)) (node (lf 15369543845) (lf 792723703497883684) (lf 15369543845) (lf 15369543845))) (node (node (lf 46730922074131) (lf 112161125400592) (lf 46730922074131) (lf 46730922074131)) (node (lf 3557187603) (lf 8264952079822667284510) (lf 3557187603) (lf 3557187603)) (node (lf 62127843418129) (lf 882790749048438804) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040943791) (lf 1099009160089862254) (lf 16040943791) (lf 16040943791))) (node (node (lf 48929945346069) (lf 954863182198366262) (lf 48929945346069) (lf 48929945346069)) (node (lf 31339772813337) (lf 864786790799114286) (lf 31339772813337) (lf 31339772813337)) (node (lf 8191327264458147414166) (lf 1130512369261789222) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1684411689229664342) (lf 6789194534027151147028) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 88255274414894044026257412) (lf 954857684640038928) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592287) (lf 116560447045686) (lf 4362592287) (lf 4362592287)) (node (lf 15101305045) (lf 1062977065811017832) (lf 15101305045) (lf 15101305045)) (node (lf 3490077) (lf 127556503011396) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335435) (lf 3391789) (lf 135256305746036) (lf 1335435)) (node (lf 819750800901554310) (lf 117653516124176) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 106115624272048) (lf 131954281152576) (lf 106115624272048) (lf 106115624272048)) (node (lf 123710025179345) (lf 675618018558132238) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 112711552835723) (lf 3318163) (lf 9002902921859335503928) (lf 112711552835723)) (node (lf 91277957943850287122137102) (lf 7526983236581629083676) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827885064449117683724) (lf 1130484879725854732) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15503777959) (lf 936845488643768368) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108257235077) (lf 107212853280796) (lf 117108257235077) (lf 117108257235077)) (node (lf 93089501971846011145191444) (lf 116558836432926) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48933972254741) (lf 1130533258909286422) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584161873) (lf 8560036924712169029644) (lf 7584161873) (lf 7584161873))) (node (node (lf 972878684850667668) (lf 954875276826345539) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 499755) (lf 117659421818926) (lf 499755) (lf 499755)) (node (lf 119311441764505) (lf 1071953478740197424) (lf 119311441764505) (lf 119311441764505)) (node (lf 135255501242552) (lf 8707745990788493377558) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 10000375941) (lf 3440955) (lf 7969885242734605287460) (lf 10000375941)) (node (lf 10920940896786848202788) (lf 8264843990133075312664) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 125908377247941) (lf 8265105227498765598796) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990887) (lf 1062930885047582740) (lf 1990887) (lf 1990887))) (node (node (lf 96217938911371) (lf 3195245) (lf 9002983993249698086980) (lf 96217938911371)) (node (lf 1450033) (lf 100066027552796) (lf 1450033) (lf 1450033)) (node (lf 8707800064226900869260) (lf 1062934733606715404) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 59930564993069) (lf 972885280779075652) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 30238247673863) (lf 13087522846) (lf 30238247673863) (lf 30238247673863)) (node (lf 9002857885867424759972) (lf 7527136367765052981292) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510330671253) (lf 16845946950) (lf 121510330671253) (lf 121510330671253)) (node (lf 8892402629997261095088) (lf 114358739402766) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 103914386137229) (lf 15033172035) (lf 103914386137229) (lf 103914386137229)) (node (lf 1466539) (lf 8265060178308352278580) (lf 1466539) (lf 1466539)) (node (lf 614427) (lf 1130517868833275972) (lf 614427) (lf 614427)) (node (lf 3326211) (lf 107763280150566) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208302727) (lf 3227975) (lf 9002893904764476096550) (lf 11208302727)) (node (lf 59926403915789) (lf 6715425574329711493144) (lf 59926403915789) (lf 59926403915789)) (node (lf 12027736550504384708614) (lf 85221681725454) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852564549) (lf 11812274224) (lf 7852564549) (lf 7852564549))) (node (node (lf 1225023082331250702) (lf 3416479) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 7583703057) (lf 117658213859356) (lf 7583703057) (lf 7583703057)) (node (lf 1071978771065159878) (lf 1130533258372415502) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 8855504637150434525356) (lf 1071971069651173456) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 100615985488007) (lf 13087653934) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107859607) (lf 8265105209906579554348) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748167) (lf 1130500274499485732) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852564533) (lf 96766955749396) (lf 7852564533) (lf 7852564533))) (node (node (lf 999903581552459918) (lf 954848888546885648) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 499757) (lf 8855301946572114755638) (lf 499757) (lf 499757)) (node (lf 9224371956932425629850) (lf 1130531063107223622) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195157) (lf 135251742343216) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9597722763) (lf 3244369) (lf 9002893910262034235440) (lf 9597722763)) (node (lf 130303739076749) (lf 1008889885857742872) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167996939) (lf 138001863737412) (lf 5167996939) (lf 5167996939)) (node (lf 7986815079) (lf 972867688593031204) (lf 7986815079) (lf 7986815079))) (node (node (lf 46731190542357) (lf 1335312) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170899) (lf 7527091324072197799966) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192721) (lf 1130522263658627092) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946281) (lf 82472767504396) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1261056275853262868) (lf 13087719478) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 4362543157) (lf 8265006131814288850990) (lf 4362543157) (lf 4362543157)) (node (lf 9076798001593970114710) (lf 1044926383417786406) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 7969822183543728963604) (lf 16577781943) (lf 16577781943))) (node (node (lf 125906229436549) (lf 11543085072) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575607) (lf 131953610063926) (lf 12953575607) (lf 12953575607)) (node (lf 14832803997) (lf 1130537662727225452) (lf 14832803997) (lf 14832803997)) (node (lf 3440927) (lf 118760544075846) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 127557308317776) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 954862082686615568) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 8265060184905422045248) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 9396355084) (lf 6376054815) (lf 6376054815))) (node (node (lf 15944059559947) (lf 3490133) (lf 7969930285327948841008) (lf 15944059559947)) (node (lf 8707709974640019669132) (lf 8265096191712208519192) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1925323) (lf 118757658787928) (lf 1925323) (lf 1925323)) (node (lf 7986798631) (lf 828753600028540966) (lf 7986798631) (lf 7986798631))) (node (node (lf 83418980840614172431630340) (lf 10200834072) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8929043885775664726162) (lf 8855301933377975222302) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132506252353741) (lf 1098963531162615828) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913489) (lf 101164465455116) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 101715094462613) (lf 963875884313002048) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107974297) (lf 963865983540854830) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287348809) (lf 1130537658029604902) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577798361) (lf 9003074038853966594068) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 1089541) (lf 3457327) (lf 8560036937906308562980) (lf 1089541)) (node (lf 3288653861) (lf 1080976068271767568) (lf 3288653861) (lf 3288653861)) (node (lf 680003) (lf 1008922871206674504) (lf 680003) (lf 680003)) (node (lf 123709958095056) (lf 972855593965125646) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 774704907278172292) (lf 3514795) (lf 9002983986652628320312) (lf 774704907278172292)) (node (lf 105015240155279) (lf 7895981168451274506268) (lf 105015240155279) (lf 105015240155279)) (node (lf 130305886871749) (lf 1130494775330652172) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145189) (lf 1098975075229401136) (lf 16175145189) (lf 16175145189))) (node (node (lf 117110136283269) (lf 10469531676) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973740181) (lf 7084333445201925619756) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632852) (lf 11140382747) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107217) (lf 8707745985290935238668) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 253979) (lf 13690830915) (lf 253979) (lf 253979)) (node (lf 417819) (lf 100067638165556) (lf 417819) (lf 417819)) (node (lf 123709622493337) (lf 1130512370469748792) (lf 123709622493337) (lf 123709622493337)) (node (lf 1711431637323710524) (lf 101166076067876) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 13221798021) (lf 3408193) (lf 9002983975657512042532) (lf 13221798021)) (node (lf 3154468875) (lf 8264852997332330070040) (lf 3154468875) (lf 3154468875)) (node (lf 954875284410613892) (lf 131955086458956) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1925283) (lf 792716006916489238) (lf 1925283) (lf 1925283))) (node (node (lf 11745222791) (lf 3285391) (lf 8560262136579375169606) (lf 11745222791)) (node (lf 4362477615) (lf 918820090991411228) (lf 4362477615) (lf 4362477615)) (node (lf 16040730827) (lf 10403037198) (lf 16040730827) (lf 16040730827)) (node (lf 7315497005) (lf 1107993269600436292) (lf 7315497005) (lf 7315497005))) (node (node (lf 100615582834835) (lf 918828892922937388) (lf 100615582834835) (lf 100615582834835)) (node (lf 1499191) (lf 1008900880974020652) (lf 1499191) (lf 1499191)) (node (lf 9002984002601856041108) (lf 15570526312) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986896947) (lf 6789140487533087719438) (lf 7986896947) (lf 7986896947))) (node (node (lf 990895282651873428) (lf 702645106632753168) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056347) (lf 8855392017465150701620) (lf 2056347) (lf 2056347)) (node (lf 2056413) (lf 1062957274601717828) (lf 2056413) (lf 2056413)) (node (lf 3178765) (lf 129753513033766) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208417415) (lf 3424585) (lf 8707836071577133973542) (lf 11208417415)) (node (lf 90673421238057828838834188) (lf 7084369463003828371480) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933166964805) (lf 1269896) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241477) (lf 14496628824) (lf 15638241477) (lf 15638241477))) (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607917) (lf 7822194193255813709854) (lf 132504104607917) (lf 132504104607917)) (node (lf 1071978770662473870) (lf 10403086356) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13503521126143666995246) (lf 1071975467697684568) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7895918115861830975622) (lf 1008905283517022260) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651925158) (lf 7084360467899201519662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441649815) (lf 1044925283906158628) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662517) (lf 127553281785876) (lf 16443662517) (lf 16443662517))) (node (node (lf 1351843) (lf 864777994168942608) (lf 1351843) (lf 1351843)) (node (lf 12685058221) (lf 1080963973643829302) (lf 12685058221) (lf 12685058221)) (node (lf 6510321693) (lf 1062963871671484496) (lf 6510321693) (lf 6510321693)) (node (lf 3424537) (lf 127555697705016) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 134154915053656) (lf 1335429)) (node (lf 6912598055) (lf 12214255632) (lf 6912598055) (lf 6912598055)) (node (lf 11806208975238779568176) (lf 8855392024062220468288) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1827031) (lf 828739306377379852) (lf 1827031) (lf 1827031))) (node (node (lf 24740957921293) (lf 3424599) (lf 9002983982254581809200) (lf 24740957921293)) (node (lf 61026184060967) (lf 8855401009271242670104) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551710789) (lf 138004548092012) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257863) (lf 972868788104658982) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516339626131) (lf 734173611149213724) (lf 99516339626131) (lf 99516339626131)) (node (lf 29140480991253) (lf 10603790366) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309199059) (lf 16845553686) (lf 16309199059) (lf 16309199059)) (node (lf 62129856716849) (lf 118756651761676) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 119309428007063) (lf 13087801408) (lf 119309428007063) (lf 119309428007063)) (node (lf 12416639129) (lf 8265060175009817395246) (lf 12416639129) (lf 12416639129)) (node (lf 53332287332377) (lf 1130512369932877872) (lf 53332287332377) (lf 53332287332377)) (node (lf 16443580601) (lf 118757322850326) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 2483200005) (lf 3391797) (lf 8560118002699601379364) (lf 2483200005)) (node (lf 7046832167) (lf 14362001424) (lf 7046832167) (lf 7046832167)) (node (lf 1728707) (lf 1080981565829988424) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 792714907404861460) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7527046286980775231620) (lf 3260771) (lf 7969885260326791331908) (lf 7527046286980775231620)) (node (lf 131404458745999) (lf 95667980976156) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510062301325) (lf 882790748511567884) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040960235) (lf 936849886690279480) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230218758660702340) (lf 810734798842003486) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702859493557) (lf 7527082324569524437036) (lf 134702859493557) (lf 134702859493557)) (node (lf 134704738771155) (lf 16845766704) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507191877809) (lf 8707800028486463782924) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1269899) (lf 14228676692) (lf 1269899) (lf 1269899)) (node (lf 1548459) (lf 918833285130944564) (lf 1548459) (lf 1548459)) (node (lf 778333) (lf 1130533261190987832) (lf 778333) (lf 778333)) (node (lf 3162371) (lf 118758262374436) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 7231916401692590342182) (lf 2617368583)) (node (lf 15772000427) (lf 8855211858086892765208) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 123159530176596) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 936831194992607254) (lf 1876069) (lf 1876069))) (node (node (lf 44531361898509) (lf 3309941) (lf 8781713147352444665944) (lf 44531361898509)) (node (lf 62125695688721) (lf 7822338307344378200092) (lf 62125695688721) (lf 62125695688721)) (node (lf 14027382927) (lf 792718756098211854) (lf 14027382927) (lf 14027382927)) (node (lf 130307900154029) (lf 1062958372838277190) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118208171548823) (lf 11544059948) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424767508519) (lf 7896125292435443646508) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254343) (lf 15973179502) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880275) (lf 6494001589552452780046) (lf 16577880275) (lf 16577880275))) (node (node (lf 10551816850382935736334) (lf 864774695634010128) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575917) (lf 8855446060660679245876) (lf 4362575917) (lf 4362575917)) (node (lf 2056415) (lf 1098986071620747332) (lf 2056415) (lf 2056415)) (node (lf 3244303) (lf 107763951239216) (lf 3244303) (lf 3244303)))) (node (node (node (lf 83572078723204) (lf 3391821) (lf 7674674293757002055728) (lf 83572078723204)) (node (lf 130304007577771) (lf 864774696171208728) (lf 130304007577771) (lf 130304007577771)) (node (lf 57730333745223) (lf 91268592222235) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676901) (lf 16375677044) (lf 15906676901) (lf 15906676901))) (node (node (lf 7748434236364146507923) (lf 105557613084688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131954281685164) (lf 7084333437505344225310) (lf 131954281685164) (lf 131954281685164)) (node (lf 44535388905489) (lf 1130500273425743892) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175194343) (lf 1099005861554978920) (lf 16175194343) (lf 16175194343))) (node (node (lf 7896026205551422750854) (lf 864791194952532022) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1515577) (lf 819750794525327406) (lf 1515577) (lf 1515577)) (node (lf 135804653068487) (lf 1130504672680280102) (lf 135804653068487) (lf 135804653068487)) (node (lf 134705544077493) (lf 8560027921910960783380) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1351717) (lf 864785690750451728) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 8855355989767643299894) (lf 1564735) (lf 1564735)) (node (lf 761933) (lf 1130534362850115672) (lf 761933) (lf 761933)) (node (lf 3391773) (lf 108864805060676) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335431) (lf 3424553) (lf 135255500439656) (lf 1335431)) (node (lf 100617059360903) (lf 12885426192) (lf 100617059360903) (lf 100617059360903)) (node (lf 869299194305118384) (lf 117660629778496) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510338137) (lf 1044912088491556876) (lf 6510338137) (lf 6510338137))) (node (node (lf 81000834017446539126980612) (lf 3391835) (lf 8707746009480191049784) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169894) (lf 131951596797976) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928551661581) (lf 138005219180662) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911015) (lf 828759097586679856) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516339658901) (lf 819744752848519196) (lf 99516339658901) (lf 99516339658901)) (node (lf 64325255864357) (lf 7896161313535881281566) (lf 64325255864357) (lf 64325255864357)) (node (lf 8929188018558074372242) (lf 882790749182656534) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584194641) (lf 6789140486433576091660) (lf 7584194641) (lf 7584194641))) (node (node (lf 119309428007049) (lf 1335368) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953526425) (lf 8855392014166615818286) (lf 12953526425) (lf 12953526425)) (node (lf 12691792317210304249880) (lf 1130531061630828592) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 135256306679992) (lf 6789149499130388987926) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 10000343173) (lf 3424567) (lf 8560172045895129923620) (lf 10000343173)) (node (lf 7046897701) (lf 6346382606463792283672) (lf 7046897701) (lf 7046897701)) (node (lf 97926681079912863791333380) (lf 8265096220299510841420) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 936830095480979476) (lf 1876163) (lf 1876163))) (node (node (lf 25839664226311) (lf 3211625) (lf 8560226106682844512324) (lf 25839664226311)) (node (lf 8781505959783715651726) (lf 8264952078723155656732) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306960629901) (lf 972862741059141644) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129722712141) (lf 1098979473275912248) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 30238247673875) (lf 954849988058832926) (lf 30238247673875) (lf 30238247673875)) (node (lf 103915996881045) (lf 98967589650476) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704738771141) (lf 13154607172) (lf 134704738771141) (lf 134704738771141)) (node (lf 132506789224625) (lf 91268994875406) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10478164998020038606868) (lf 14362894422) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564843) (lf 1080962874132201524) (lf 1564843) (lf 1564843)) (node (lf 778315) (lf 891820488761327684) (lf 778315) (lf 778315)) (node (lf 3260675) (lf 135250937036836) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 8560118003799113007142) (lf 4765048839)) (node (lf 26941055082509) (lf 7822203197156533583896) (lf 26941055082509) (lf 26941055082509)) (node (lf 12027664485213765386246) (lf 131956428636256) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047258149) (lf 1098960781578240022) (lf 7047258149) (lf 7047258149))) (node (node (lf 1225023080250851340) (lf 3187075) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 62125695672337) (lf 8265096193911231774748) (lf 62125695672337) (lf 62125695672337)) (node (lf 13624729743) (lf 1130511268139532302) (lf 13624729743) (lf 13624729743)) (node (lf 130307497500845) (lf 972891877848842320) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 100615985488019) (lf 107214061240366) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730989123407855654) (lf 8265096202707324796972) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151174) (lf 747687700647411739) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007157) (lf 8560117990604973473806) (lf 2007157) (lf 2007157))) (node (node (lf 855771350710796430) (lf 810733698323546128) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094074909) (lf 7527136373262611120182) (lf 4094074909) (lf 4094074909)) (node (lf 1728667) (lf 972886381565771846) (lf 1728667) (lf 1728667)) (node (lf 3457297) (lf 127555160834096) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10201669766) (lf 3539277) (lf 7674728336952530599984) (lf 10201669766)) (node (lf 130304007577765) (lf 105563317338136) (lf 130304007577765) (lf 130304007577765)) (node (lf 57730333810761) (lf 101165472743480) (lf 57730333810761) (lf 57730333810761)) (node (lf 9003074085041038983332) (lf 828752500516913188) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 29139004465171) (lf 112163272884240) (lf 29139004465171) (lf 29139004465171)) (node (lf 7717953587) (lf 98966650126366) (lf 7717953587) (lf 7717953587)) (node (lf 62128917192777) (lf 891797948303196180) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911023) (lf 78074720927756) (lf 16040911023) (lf 16040911023))) (node (node (lf 48932092846103) (lf 1008906378532012067) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362543159) (lf 7527136368864564609070) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061571222) (lf 936839992360697894) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880279) (lf 7674638249566820237332) (lf 16577880279) (lf 16577880279))) (node (node (lf 99517413499013) (lf 963864884028997648) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309039) (lf 8265105215404137693238) (lf 4228309039) (lf 4228309039)) (node (lf 15101305037) (lf 1130533264412213352) (lf 15101305037) (lf 15101305037)) (node (lf 3522845) (lf 129755526299716) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597579) (lf 3440941) (lf 6494001601647080685604) (lf 1597579)) (node (lf 1035927981531652258) (lf 123151745351696) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 106115490054320) (lf 954875276826345544) (lf 106115490054320) (lf 106115490054320)) (node (lf 123709890961617) (lf 9530572814) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 95118293049477) (lf 3375457) (lf 7969930289725995352120) (lf 95118293049477)) (node (lf 97318524510351) (lf 86871887822876) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114947084) (lf 10403020812) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908841) (lf 972874285662797872) (lf 1908841) (lf 1908841))) (node (node (lf 117110136316053) (lf 918823944650850332) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568025198314593337380) (lf 8265105202209998159902) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327403610133) (lf 1130534358420930582) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584161841) (lf 8707691942095406694412) (lf 7584161841) (lf 7584161841))) (node (node (lf 7969822186296669536392) (lf 1008918473160097859) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 499739) (lf 123156980039726) (lf 499739) (lf 499739)) (node (lf 15101272279) (lf 1130534360165761072) (lf 15101272279) (lf 15101272279)) (node (lf 134155989614776) (lf 7674737329858134196246) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 11074117765) (lf 3473723) (lf 8560181053094384680996) (lf 11074117765)) (node (lf 1333122668064800806) (lf 8855139800492854706200) (lf 1333122668064800806) (lf 1333122668064800806)) (node (lf 117111747289221) (lf 8855401037858544992332) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892547) (lf 1071938084302340116) (lf 1892547) (lf 1892547))) (node (node (lf 10671480971) (lf 3309933) (lf 9003074065242245660740) (lf 10671480971)) (node (lf 3288719405) (lf 7527136358968959959068) (lf 3288719405) (lf 3288719405)) (node (lf 8707854109071898132620) (lf 1130533258238197772) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194637) (lf 1044942874817134660) (lf 7584194637) (lf 7584194637))) (node (node (lf 47832447000599) (lf 783720904101576748) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759956) (lf 8265006130714777223212) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470204565) (lf 13959913552) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367919390896) (lf 118756785979406) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 121506572181645) (lf 15033983072) (lf 121506572181645) (lf 121506572181645)) (node (lf 1466523) (lf 8855355988668131672116) (lf 1466523) (lf 1466523)) (node (lf 12765570287955020955674) (lf 972885282054144068) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3350935) (lf 108862791794726) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3260743) (lf 8560181054193896308774) (lf 13355786375)) (node (lf 90671650296583557193433100) (lf 7084360455804573614104) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15503909063) (lf 137998239858702) (lf 15503909063) (lf 15503909063)) (node (lf 7852564517) (lf 12349145144) (lf 7852564517) (lf 7852564517))) (node (node (lf 1225023082331250700) (lf 3441021) (lf 1225023082331250700) (lf 1225023082331250700)) (node (lf 62126769446929) (lf 123155772080156) (lf 62126769446929) (lf 62126769446929)) (node (lf 999913480043151502) (lf 1071941932995690510) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1080994218401956012) (lf 1098992667415445584) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 118208171532423) (lf 819754099167117364) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802102669479) (lf 8855401020266358947884) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748119) (lf 882795697320525860) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852433461) (lf 101165002326036) (lf 7852433461) (lf 7852433461))) (node (node (lf 8191210140077751713934) (lf 1008892084880637968) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 499741) (lf 105565330604086) (lf 499741) (lf 499741)) (node (lf 1810525) (lf 972891879123910736) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 107764488110136) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13624254603) (lf 3375445) (lf 7674737344151785357360) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 1080947480969412632) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12175328511995280900106) (lf 108862054137926) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7047274567) (lf 1044925282631090212) (lf 7047274567) (lf 7047274567))) (node (node (lf 46732801155093) (lf 548880) (lf 46732801155093) (lf 46732801155093)) (node (lf 16308936883) (lf 8264961087021922041886) (lf 16308936883) (lf 16308936883)) (node (lf 12396716465226405969936) (lf 1044920335634071572) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7584211053) (lf 8707538819708075819020) (lf 7584211053) (lf 7584211053))) (node (node (lf 10330573028832560988180) (lf 105557948653632) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953542169) (lf 8855301942174068244526) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777753) (lf 1130531060959739942) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 8560117993903508357140) (lf 16577650871) (lf 16577650871))) (node (node (lf 810742502000967812) (lf 864786790262095888) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953575599) (lf 954868679756546112) (lf 12953575599) (lf 12953575599)) (node (lf 14832738461) (lf 1130537662861443182) (lf 14832738461) (lf 14832738461)) (node (lf 3473695) (lf 127556637229126) (lf 3473695) (lf 3473695)))))))
set_option maxRecDepth 524288 in
private def p34836 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd0a36ec6630d5e1c9436e462d8c5a116222bc42308ad48960c9921ea44707a489752218efe0daa2a5c18500e9151e2a385c30a95487e01b807490bb1dfc2bc47cf88b202ee05d87cf10b923362fe81c490a3174c2e685728fc3214446c80571199050e018851d01c610e40a1884f11ae1f8290ec5d30ae512d621484b4a4370cb419383c8a4331204271489190a2147446c88910b2d485e35586c8a3cb1a3c21591e4a42b0a8c8b352138c7e190401244b5808212d422452118ad21772907c6830dcd4836341845891572364455862e844707a411148cd90b62332905c35f0445480e2149202a4131f643fd520784a60f22902c1bd0261480e022844aa4031a448b451ff88461a142a7845aa3fb065c03b51fb801200643388537089547e6898885aa3eb21848fa86a2a3ef173425c47b18f62213a2b1c6430df1157e2b1855f0bb947d644e88b8a31b108432e851b087115ee215918c8af315e42e5857aa3e716748f8c50d0aed47be3a486710c9947b628e8438a3d719c429b918ea1e710a487951e98d0a155422d51e7831a46121b6c69900be118a1b5c36b076a0db23e7c8d30f9d1926324863d23cb159c23151e3801a00240b243458012059a1a0c345075a0d028f0c5f50c12188a897c06b225d477e0a786110aed477608c85fd0a89476e28291d98c16189a0b6c03500de004c055416982da00540b451d79cd2397c11b8e58a3ab38ac737831b1cb1474e0f3803f03fd299e1c0837306fa299a8e8c48109bd3d667ac8f651fca05cc7c74f59a3a23d7c0bb8f58a3a305e40ba8f8aa39f039409446e38036026c87b46df8dc618cc36f51cd91c220864648820a397091414d42078cea081a299c5330bb9472603e80a683bb0ec41d5860d03b9471e05f8024844b10142038224a38b100c1b251c381ca059a8e0c6310c661be243bc7db093a213443b51bf8b9e137a8dec0e5025d46ee03e80caa373183c2ee51b780fa02aa884c1ab221217728d8c111236146d634d822489470ffc25151b38b82171426e462b885217d42fb844c8c5318ac2e08628906f235441b51b18bfa435a89ec407227907260d481c8a35f183431151ad80fa02a28d5c1af035202a28d4c50f0ea9232e46c88caa34f07ac126802490b30ffc20a47b18f62216422c51a5802e1932466c68908b3108c22c48c7918e23328d1c2fb079146860c69174a33f0114095519d83d21a5c326519b81da157c28b51998c16137a8cbc69700ba08828cac0590101464e02c84dea323237c441c8d51105463e214918d8076112a8c5c1e10056195c0fa512983c244a40fa4437884210da22ac42308a9462646b8858a30f461c8c48fc5044e3ec28c4c235045e3e8a8c3cfa51fae08ac7dc518580b601c28c1c05f09bd45ee3d0917aa303108432a8473086d45fe24084baa2fb182c311517b8e961772040c24b0102032a8bcd17901a6033479e51799dee034478640b181ca04aa056c0ad001602c28bbc4f301b543d620290f48b67069c1fc813903a5076e0d581da8947092c17082b6893b12742d984a28ab7156c3e087fc883f306c3d58c5682670b9439d412d825a0034099441d83ce00e43398333040901e620f83ab083901de03c800900ed45d602d80768f6b011422347b3800e1ed43d9511785c2445a8b9c8a30fcf23543f351718cce11128b7c6690d5145b60f48220a2d307a48b4516b83d21a74110516986ba088a8b3c1e90d2208828b2c3030791458e2fd84bea2c31db43cd489385f60d9a3dcc7b9112616528aac1a922a9457e0f4821ca2bb10a4225515b8852079c0238024a2b319b4259844499c317ec2ee47dd91b21f72461c8d71185132e26284cb0ad6177266fcce119be177242bc675008e1122405c89d10ad039e07383c88f7f1efc4054083835e020a8abc8c7112545562ee83b30395454e2fb84810a0212ea8a2c4cf099a0ada3fcd1450ff1454634d8222a29f07a4112514d81d605928a5c0e502c943862fc90e0a293032415b514787d6071a8a2c8e7113d450e091811100494506086811d0049071e2fe81c6a27f17ec2a1513d8c2606ac06481dca25b06a4896513b83d21a74112513987ca106a89bc8530f97234c3e5512b835244aa89ac10710aa1f7e46387dea26717dc25d513191b22142897c69d0445222e473888a911f1f64450481d91ba20723e0c7c1111d44b62ff912b87ca0722894c857113a2022893c595224b214446c8890a1c717fc8715123906223543f8512190a2236445b511f9062235446f511d84960aca88dc1f11f4d446686f88e2a22f0f8c20a51158722439a889c0a1039144460f581ed0791443e1258284a21b0ebc159510b84563eda3e1c7c30fae036a3f7c8470fb323743f747c58f8a1f62884c0ed03b5441e1908847105f23744175105885a10bc2ee51038a16156a880c0a303ee0a1a87fc2fb21fb092c1f383c8a1f706942f981b6a1f30fa408b90d6a1ef07240e283e9025d2dbe1f983f116dd43d60d5814d03b543ce338844a904f2324413482591ce2092878c0e5004943be0d581dca1db14342a248db91ba236a875c84521d3239c3fc4801914e2002873c3e1082943961f38280a1c706a405290e187d6072286fc7c50fe943760d2808f0372436e06d90d98fde23743e941c7835204640e350d78352071a86ac6b307861772869c48709b9) (ReplayFast.packedGroup 6 0x4a3e02f88d711b24a2a940d2811f5611947d4528180be235c7d484731f6140ce8198f34a4f317ec2a190358ba612ea819cfad206a4a4481992948f6319fc3d84a1b8a3a286a81acfad24fa40d49489033251d465e152919690fb21f44295035a52248b402f88d9206a064494550359f123ebc0268fb11eb63ea47808fa3109a038c014842100f6078c9405033a066017c46b9279206a11cc8215297900616fa94acfad24fa47bc9475291a3da4a440c9819723d63eb493e8341140a3e9c7ad83191f694a4e30681d8a5233eb493e928523da4a3e9168a1d943a4a367d58faf0aa23e22945cfa31f4e08c47d852898cda493a943c53f21e54a1602f9282a3df017c46b51ed807647bc333915d0b524a0c02f91ed1f594a0e01d8072a4ef229c27051ef9f5a49dc02f91eea4ef3eb493b91ee9ac712140414d619ac2358c2ee5277807648b47d6846306da18c48ae9283032e49da941c5a9033a14fc3cd527f8c26076293dc493086d18b63168436a45b48b493f52578e4a1aa2916d28300b648b446b9257006e00d401d927b1f594a0e02d922d11ae495c01b803b001a3eb4819818d02ce05ac20290ef0b96170430685ad0f1a1522940c7af109d49fe02d9257001a435293dc18d24f649f679a80cf1e0149ee50e9259241a23542a18a1f143616047d7522da4ae003402d90d500b6062c9168fa6a4f311dc2389036a4cf1a542315257a4ae016c9338fa6a4ef3ec423b8faea4eb1c843879048a4e7124c8c052718f3e1d243ce48cb91961d8a92bc36f00b63eb403a91e7030a3ebc91688d709c249648f6920d11aa495c4538fa500f218642068c00a4af3d6c7d7836f0cce19947d4854306823ed428e8319176148b67d8925709c248b487b82391f4949be3368448a4af23647d8922d84623e8a906c5cb0ba6137a8f7cfb108da3eaa8f6cfaf08d63eaa8f4c60d21dd444e2fc81c4a05b172c2a2501fa03e40b41169026a03f08c411c901ea1ef0a9481ec69722d940ce819903d08ca40d2819c47108d640ca86ec60b23a1001e3ef8006a1ab059c0b588e7880a237630990ee91b31a7423148d78d1e118a46ad17d0c16495a0a1c1750285112e214844a843b019c10e48d3835243da464c3db21b922ce3d190d4916310a493748af806a01ba456c05900dd229e3459230913b1c0c916489b885247ba44cc42323d106de0d281b6839f069c0e741d5834e0752443c5ff222507d60f081f4837306940dc41bb834a06ea0d9c1a5036506d60d281b4886b108421a443b884210ea0e9c1a703a507460d381d0842b078c10a445d88461172426c47523d9200e42688028fef21343fb47eb909a1faa3edc84d0fb521d645388869087229c43a47bd90861ef23ddc89d0f75218644e88608f9b22743e64873919221ca434c8c910d1206646488188faf23243eb486791aa219a418c8d51061205e46a8816907b237441e47b791ba1eda437c8dd10dd20fe473883e906b239c41a447f91a611fa43ec8d310f91f2646c87c88f5f235c3d7462f916618ba44bc8b10c5d2256457862e90d722b431745bf913616fa420c8990b7d20fe44a85be907b225c2df447f90d611fa1d4c841075120ee41e83a8905720fc1d447b790760ea217cc82b05f1001e3db80068f5f1ebc00347bb8f76001a3dec7bd000d23360d488cca3c3014490651a98b324782324c0690c910db6215836c844b07a4112420783ce081a8cbc1e9232d466e3d091a8885f10bc8cd47b588521ed288bc3ff222d45662149158a2e310a48b8516980ce45a28b7c69122dd43860d490e081df06b407747558f421d5210fc1e9043d070e0d481c2838b06a40e241cb8352072a102c1e7040908060f382008407079c10144478852111a226c42908991ace3d186b288c710ac231430783da0c1a28bc42f0a2d07fe0f381fe83b306ac0ec41df8356077a0ebc1ab03ad11262148448888b10a4222515180ce454291bc699246d48060339200a42b018c90a513b80d644ea42bc42910ad49be2568448843b07a410e816101950886012863f044149b62868572a4d70514012526980b6499e0c58074a2eb062c8ba52658e921e02931c05d03d20a8c110428989121772141c283075e0a228c6c5c509c54496379873c8b2f46348928596a4c31bf435151ed806247b292fc12924bb006c053525b885615941b652598b82495e2e284de896b19b425a50ff880643fa3fac7f50752229c42047098e121a8a92ac05d241520464218810a4a7170c2b95251832600dc925524f890212fa926c03b23cd492e02e8074a2a307a41b191508f671ecc42d52498ba615f2923c1e906be1a6c10f52458c26490e24084dc8dc717fc371520b83d2482a440c8dd110147b6210865523d914f63f7840e88b7108c22d45338a7a14ca21cc421087146d603381e906c646d2920c67f08b144be0f4912ea47f0304012445b8aa2116a897c35d225d48f603f85dca4171a6c905523b8d5e1b6291cc191243d48462b79210a3cb01a48f245318a62177226cc4d90bb948de21580690ae2118a91ac5fb0a89112e022844b089214f427252338efe488a918c72d0d5122f646c88bc89cb12042ee44e189c21734272522f8cba14843b148c591a62312916c25b0cb2125c90b522b8cce480e29c92029073239c41c83a8a453038c0ba81078a3a00c4083522787ce)) (q (ReplayFast.packedGroup 6 0x48662819218a83f0f6c04781b8a83b1814584541b89021302a0cc4651d5946462f5875f0f4e4644a0b46238c12167c31154178a161614293540f879e0b04a0754158cd61b6c32187708573183c23084e6856b0ae41db82b4a827183c0a485a30aed233608c88cca7cb0fa49f25411857e503e1228264a81b04642a1540b8bf243e2a04c33b0ed64cdaa03c6730405501634d821ea8071d7c190540182124ffe28a80eea7fb0ffc17553fb806e01ca9fcc3ff27ef0e5c9e653f5857a4e429f9c3e1072210629f8c06322bd4fbe91184e0a7db48dc46c8366a7d720c418f53e98912020a9f3c08504bd4f9608b81c2a6c319bc10148e587b64d843af87f711ca4f1a2b1c63d0ac54f8e122933aa7c31d3c28b53df87c210629eec839103609829edc3ff27b30e4c20c53d787aa0bcc1b981f1063a4f0c13453d58cde08027c0c0ff1f0120a64008828a7a7082c14a53d187ca4dea88fd11f063d4f3e2d58628a6b317d49ac53cd87ca10629e5c82321be06ea9e4c3ff05ca106a2ddc321105a20cc41c88750b76149a9e3c6c70bde1e9a9e2c48109714f0e418881ea78310c40788524a77f16d429353bd842e47129ddc7bb112d1b3636986cd0c994ee62d593b78a0a18a29dac2fb067d4ece336915ca763047c2a253af906e1ff29d6c67108914eae34b821ea753182c9d3c5050c454e9628880eea7471fdc44453a1850a4e7413f539f872e10629cec66f04094e6e08b833ea6d70f8c170936aa73314342ba539788be19329cac20b06ad4e4e1739391872e01e29c7c6090b4218929c6c5a122f94e2e08f833ea71303c419f534f8c6a4d3a9c3c5f90b564e163058624a70717e48ed5381872601e29bfc06922954df630690f4a6f70ff41c68418a6f303ec0db5377882a4dd61db8280a6e716dc24f5371824a435a9b7c8830a454db6304859f0c494dae1ff841aa6d30ffc15b53678bf230b29b2c2f31071099e1888266a6b318249ac5363a6a6126a9b0c3d50bd202549afc10303754d762d2935b8bea18929acc5990c494d5e348821ea6ab4d440bd535390e61fca9a8c7d90fc949be2a28541008a49ba9a7c6430db1439e1fe838521cd4d3602181fea69719a410053498bf244aa9a3c5f903914d161fe838b083145de04980b9058607548bb93438fae1ffa9a0c1790a3a00c48938438a67f19a4963c039040506fe01e8131035206fc2ee444b8cce112a878c06121e120ae03192c685370a6c413882aa65f13d4997528b8a424a2a99ec675116140f6031903ca67720e440d8264a6731cac3545337807e080a99ac67304014cce34586a8a663199c354532f8fc210da996c67526354c4e0219312a6571844877474d8e9a0c1a902c03d24094ca60218673067208122abc88d0aad4c9e0208446a64b19d4023844ca64717740748516a6430a8c175531f81ca0cc4097531d8ace236298dc04722b94c6689084368ac315842ae85dca62f14e43da53158cce22c2943c045250d22c602088b089b3135c26c53138cd24c461988204a61f198421b530d91ca1e9a93dc66124f5120e24186b2a6171a3c354530985f60da2983c73705dd4c1613583c8a3cf00e48f3530391062102980c67304094bfe17d840306d14bf62e08576a5f718c410152f987ce443a97bc14901dd4bd60a391a6a5cb00e402e92e4a5e719a410152f18a1a46e2977c5fb249d4bb62e58622a5d7147421c52e98eda151a973c05b00e54b963488669044645b410290ff04054b8e33a8204800f013418a8006a5c31cdc35452df8cea080a96ec27504054b6e22d85510f731ee442f47b381c601ec01484230f66116a96cc03903fd001e018842101c6001c91452d78f7a218c22e52d58c1e4862969c60f0ae54b4602f8072a59f184c0ed52cd822e130e1f485ff21ad12f625e85c509854b2e8bf84812593170426e52c7855a1a5c8a7503d855a40f229ac40506d114c629a853088b7015422d462d805a124c3164879904220aa316c4ff10f621e489891890c5902ee02891e1052202ea962c2fb06754b0e34d916ca583094c32652bf8b96174c27152bd8eda1dac2264459a3ea116295dc5d10bb6137a95cc66324754ade29f844ca56b113c27052b38c761b6243ed273092621f2958d1210d454abe200841aa55b1db42a051378cb201ec016825b012e44dc21b52ab8b96150a46ec40111b94aa61179042a303460443ec87d09fd165628e81750b2909ee13d872905d54a9e30c8faca54b194438986a2a5470d6c0b552a1907e1fb294fc3ff08312246448884ca53717d42ee528f8bee12e2089c11301dd49ce0169272a517197421c4afb95f62c3409c8be295f704fc09d8afaa45b00ec817c66708913ed62e6862691ab235403b4fa980763e2602f807491ab23540cb8193251e40bc7d4922d25163eac3c683411f123d6c7da929b06323e9a94dcbb30aaa1e1c7db528b806a40a4945528d8de645b2616c3e521ad287620081d691ab3cd4947902f245a3eb427088d524fe287494d80b9251a2e1c61686f309fa30ba94ec40503ad4a6e9468b0ca517065c945529989c6120494ac07f01514a4617e80eea51f3ea4940c05f23db00d4039502f9f5a47b4940502980ba01ca810c30101dd407e80f902f204208bc81450338bfe07127d4cf011f5a4a44819819725024a3c7d484931f5a49f492c917f1431) (ReplayFast.packedGroup 6 0x31fe1c4833e8f9f01ec3e74c7b8bb6174426e40bb80f6033405d4c77808a473a630c6af233931760d681ab0ace059a5a6c66d166b12ac2244b29835a06bc9094aa58c761b82551c6910d51201e0d683b9077e06ac0b3816f031e0d9a146c28d1a591efe069849313e5196e4f88aa306bf02445a2428d9a960a341d883c3050a0d7c552865b0bae172401d80370a86176c26087bf04b6201c24b8b45169a2ca467d8c9308e233dc2668cf8965314746a14807807634da32dc3b107860a14146835f0f7e096c594865b092e329459a8c768cb70d7c14683b107860a143df8aa51652133463f8c8704b6009c6498ca518f60114630865b100e1f2c65684d318b932b603d80cd012d324e2ed85c90862119c2608b4498ef08d46454b2984b60ec41e182850bb6172425f8c83092a034c4f94aa587620f0c142828d06be2a94633465b8cb6096c0fa8233046a0c6c63b8c8b0f1e324a552c7bf007634dc2e485db0076130401b803904b6125c5528ce9165233e438d8b53044e33ac34b928c9653125c2e485db09820ec41df84cd168a33dc2348cff0f1a0d0c3c98b28954b31642668b45154a326e69d84691a8d316655280391ab240f48bc89f2954b00ec01c80370f1a06a455283b10b920efc2eb83430a922cbc0818b4c8f7f176c2e48c59007600e401b84c1197a328c11a8cb90f7e32b46dd878d193632bc2e485d7196e150c28e8b4c995b326c65785c90bae1cac2668cb30f1a32dc2a1871908ce147461447bf9936328c65783b10b920efc2eb8cc3068615243df4b358e561c645b24b298b92176c26081a90bae15245948b2f154a2d343af81031a0d2ca624b8dbb1b46373c67a872b063227de35f8b349183125c89b48bb917e202c21b435f87860ee459482b30b9217442ed85d711660a340078011077e0d7c45d8431194a08d41198c8b18ee1a44333920b0c9a1e3c3aa48bb86be316412d83b107860a145948d4f0e061aac14585db0b92130463d889d092e22ec46189f3241e332a1afc28d007232f42e485db007613041d883c3050a0ee459482b31a9e06a42e885d706be329465782350466370c6d19255240247f46e98d171b7e15dc2a98aa7169e02444fb435f87860ee4594828d007232f42e485db0076130401b87030d560acc145802707620a142e885d706be328c44e8497117627cc46180d30dce3eb434191451ac10d7e38183b10b920efc2eb823504660d7c24b8cb9193632b43c791fd198615141a187bf8a420c6c598435f8cb21aac0d48aa50d9222ec45f88c11186202c3df86e7087607d433c86810206088c678835f1a15332e1e183b918b231fc0699145190532966528047007631aa652cc7b0072357a594cccb165231ac5948ccb1afa08d48b6869119152ca664f85c90bb60a3401d84c107620f0c1428ccb197a00ec5948ca51abd2ca601d8235044e2ca424b8dc322ce35c2665c5c90bb606bc0d6915b09820a3401c83b107860a1462c825b18f6329624b8b2996520b244f9494b8aca0da2146c3b107860a146fa894b07620f0c14281ad077206bc6528cbd051a0acc0f4895300490a3665e828c844307a4110428da88e32a42ed81ad0ba206bc14681e9004a10ac2734cbd9996511465e4ccb84ae096c6b4428d99960a441468d849997176c2e885c90bae332c1478cde995306bc0d580ca994b252c1d883c3050a176c0d683b90b9206bc0d58d99195236746ad8d7704ba1304214802503d20acc6b594470526032c667494b87620f0c14285db035a17240d7894b1b3232a46528d5b1aee12fc2608429004a07a46b586410c7208ac99c8d949aef356c12e81ad035e379c24b8d8b0852009431c8448994b0ec41e182851be9252e1d883c3050a3604a2483b91b8e0ac46e385db035a17240d78ca504b6511c1658df51ab2512c012894b0e5612fc6bb544b8bb61744215894d0e56137a6fac1ad035e37d2a24cd8107620f0c1428dc70bb6172426984bf1aee32966528227045e328c9798cb89aef06b40d7825b1bce36ec24a915b1aee47fe1138fac9beb080c0f386370049379e0d681af128e25240124dbb9b7612542488cae9b7732d424b8dba9afb31ac1138c709ab335f411a822f1ab135f66b382271af936061d883c3050a371c0d681af1b0237d401281e71bcd37d61d883c3050a371c6c091ff1bcf089c6b44dc78bb606b42e481af03d2009421486370982512465e8dc7040635a26e3c4291b8e18dc34b82571292124c6f38235267237d2a24c5c90bb610a4260944904b22524a26944b289f08d465c544b8b92176c21484c104b22524a268caf0922512c65a544d84b210a424b84951b7608d46e1944b8e561afc4a654498c6e10a4a24825b1292125c1018d5ea893080c6515447835a06bc4a0893f0049511612c8ca2a3ff18dc10141d1827607423dcc54f0f7247faa21c0950371510636586d10c9950fe336866b0a8150f6308877f02c215daa1dc3b3039150e62f39378a5d3049c974543782b2057c012543584a20adaa19c429085a12e2a18c4050c2205840ed542f8c06305aa16c405029a075aa15c611029e0762a14c611029e076aa13c40502ba075aa12c5e7283d22a6240942109711f6e3ed88a8a8470b4c06f54218ce24a1c8ae839d8142072a134c5d30b9a15da131c269073a098aa06c59d28194926307924909cd))) (q (q (ReplayFast.packedGroup 6 0x34a69a180dc9a4b138c2e286209a2f181c09d81d29a1716048814d078eda4ec267fc14d080a0d9267dc5f3037133e62408501097d33de06d87d10fa643a4437937303a933d6280862699cf339c2714533808a14cc9d94ceb8a06493a674c0910371339e8dd806509b912ce1f882c1048a103c1d483490529129e25384b30bb9089611281da99ab011495b4ccf8ca24982272d1ef0c1e199c2bd922d0bf614342724cc38bf612049784c93835a06bc649480780d248dc4034cb580d2201e2b38806996701840b7487b80ca21ea64dc68f1949275e00c91a49397326c4e580fd13ad326e08180ff138d324e0f3803f0049322e32a843698e30e241ca816884fb00fc13e4c6b808e32ca5bac5d11a951ee603187b8966b2cd464545d18ba2319a59acc71045631aa3e4c15503391b7639986dc8f7306bc0d582a3019509f6337827d04051b763488c928ba31ee436e8d290d2217443998c928ba31b74694805d0ba234b401387c916e91b762e88d31045a08a436e47b98ba234c46a3823704721b766928cb91a5917462e885d700ee05c40c8819703162cd464d81e9241633e42bb8cb511b21b746868d3b1a86339c69b8d5300aa1ee265ac691071e088a64dc0770316065c2e885d7196a326c66191ee997b1e142bb4cb599362cd403b87890316065c0c88171250634346948d3b1a86339c69b8d5300a6119c3dc4b3580b2017402f8b351937326c65a8cb91a492cd62e885db16691f2613e87c8966b2cd42734cb9807232ca3e7c1ad035e1f3a65acd290456351a659c27726c132be33492e0927f229c2734915922a023c49f4c598166137a43ec3310a891c9e34c84628177176c2e88727017621f439a8c590546328c26e4ca98d4644849394c59817621f439981af0356351c6948c6700b2032c17187c90456349243ec87d01771c9c62c87350e6202ec0138c67051a017c03b81970db902ee1e183b9056e34b46638c9f1a9e351c11780bb1a5234ec651c06b22d531ee423840e98b33164393cc7b0e4e1ca40138c670bb617448c14c9b9a5a351c1178d2898f71ca443ec87d004d31662ed85d109c52cd600b80190d1632f2594c6630d16495a43ec05918cd1b7643e86dd08d211d46eb487d9b6e370c2378dbe8dbb1b746ed47cf8c6e18e4012428d8cda00ec59a4027804e34b414681e703d23562146cc670f9e00e41468cb31a591f3e1468c671a5a06b40d78025047208d4117806f0c6e2ca46928d291a6208141c382228f7f326c69b46dd88ce37a2146cd47004f009c14685db078617441dc86630e621aa434586910d1e0acc65484e6804f0a3436e80270f9e1efc6518de28f7f319c36e87cf004e1a5c696828d04461efc3378039040a08e41c48da88f7f1f3c3df8d2c8f9f319c36e81e919f2316465a87cf08da11cc6db47cf996a316436e80270d2e45b41458d2d18f6034c3728c6703d233e4104887d1b6e335433f80510f9d21f60d781ad0dba07a443e80251a5a31ec06985db0b92319c67c84bb092623da43ecd2d18b21c8414686dd18ce07a467c8027194631ec069887d195d32d66968c590dba319c0f481ad035e10ac0128039196708d46924caf807232ca62cc28d0dba176c2e48c6703d233e425d8027194640f46968c7b078606b41d881af1b86124c95d842b004a00e401b827f1ace33fc12b8c59168a11c46f44ca3a07a176c2e88ca298f71b74013828d0bb6174481e8c7b1972328e66784de98f734b436e8027207a319c0f485db035a17440d78c7b0072009421584de98f708d4651402799d2319c36e81e91a5a06b40d780271bc631ec215802500721efe11a8fac804f319c36e81e90bb606b42e881af004e00e465740279a5a319c36e8ce9004e176c2e481e919f212ec1e183b104fe33ac3df8cb39b8608d46af4caf804a13fe21584dc804f09543e48cb503d233e4657802708e632e412b8d66804f07a467c8caf035a06bc27f8cb3085600940138ceb01a6095c2498d6724ea4602675d44f194533a62ed8c670dba1744348822319d2137265accb504ae3eb2657cceb195d33a61dc83bf23de01dc665c38f02aa332a001c4930005337e07f919096eb34941198d3092ab00dc0ce46dd98ce34b41e183b10772172469f8ce904fe33d436e82b318f635648f78623083625541688b2c92ab176c2e4895516ea2df467c84eb09762dda36ec6dd19ee337a659c5db0ba217242eb8cb304ae358267acce91a5a356467a8d2d1a520a3c6a74cdf89b634ea36ecd2d07860ec4674827f051a176c2e886dd0c72191c2718cdf1ab11b7663386dd19f306b40d784290076009236ecd2d07860ec4674827f051a176c2e885c90976356436e84e299ef113c6748d2d18f633d46ac49db9432276c04a89f099eb0a3435783b1078633a413f866319bd33c632386e099d7095c6af4ce99a7e06bc0d6915b0bb6172425d81e718ce00e40128ce9193e06bc0d681e7007200948ad8d37092611944c84ce9885634ea43dc3c3077206bc0d580cb09b60aca3e4c0391be913fe2278c7a8007119401684ff0c5a21ec00187c9012d33566e58cd5207a35c266fc7250db5333e33186af0e4a1a742ed85c9266212ec36c4ccb8efe0da2661c7890aed32f633183bf0bae1abc326878f0f121d5265bc7250db132963988c938cc61aa2643c66325661aa23dcc51d0f71) (ReplayFast.packedGroup 6 0x17f46228c4f0d8e024ca4dc4ef08661272a03c11707d217fc0e580a1280e0ed41de82fd247e138491182baa92f4154694949705f6100ca2e94870fda1fcc87487d715be2d8c591808f0de60fd45b18c3305b2508c06a84e909de02cc62284e12432180430781d311b204d41b25497a0aa525aa4cc6f30a061d02a4bc2d907a6521c5fd87d907e20ddc63d547d8c261bcca3e54958b86174c260547d8192486282ac41f1a5251f482a549383da5122a3ed47d022e06a41f382fb080643fc6e5833b137626fc3d087a30ce64602a3ec3e7022e504ca3e8bfaa0ab0b64694949305c64152a49c3d315be2fec1bb949107e214f2a48c2e319f633a40428c450daa4be29f3c14f1a9541566978d2d21fd34a620f83d320aa0bec69493b1173e2d8c1f9824529221fb440d9487226e0fa408b93e7188952465cf90e9104a5244591840519fe053410482950166075aa46c06322d934a682a82fb07ce524c08b8dcb28260cec33981e705b226fc5cf8c33188a0fcc277948d164602e46949490a9272e7c1f3905505f60f4c16683f3137626fc56f9469291a2c8c05c94910ff61ffc3ec87d721f633ec67480f1010a311419d833f0daa07dc3b6915d097a13a406e549181724a2c0e78c53026a1dfca47c5a306d6328c42e548d835610140a68369228a522e3d1824f079151a61f381f90ed60cf282ac3d3261e41549d88b9f17f630cc5b1824528d20d22a21c1a721d22094a218838a8d34b346228d9d0d8e024c89b84ef189e208c259c433108612721a4cb63048a0f4ca438adf0fda1f6486f81a528d2209442383a909661b1c20780b3017231141a48b230a06120414b86130dca138aa44c60f2431521e5b1918315bd41561f38bfb20aa2b7c08b941328fb51f46228c33228e313c222843306ee3f7a82acb9f17f64c3c1e9946520aa02e45915055973e0b345fd930f07a60ddc1059465081e02cc42387d90c2633ec67480cf188a140c8e8913b20a9519616683770416103c4228847109620943ec87d710320a7467480dd047e1b9462284e90d3e5192935c14b24d5521602c8072a9070b345fd8377041608ea259c3d30fda1f6486f8825108e12caa40c6c1048a0982a09c0a5282551c60429470a8ff0f9c1e4833b03ee469aa3ec1f90ed60d029f3c33b0bfe07bc9f381ca8f871f0c3ff547b81b651e63e28822a8ef0ba439f5463a8c62ce29d2c1452749471e06291c6a5cf068c973819ca8eb167428691dca8e70fec0ea547187d2045ca09523f818e48fa87ec1ad05fa43f205ec0c3017951be0fb811b06810e76090839ca51702e41fd928aa8db3cec9f88fbaa8d7082c7dd5469811e460ca07d40f28cf20843f954658daa1ce2a31d183157551860fb91aca8bf043c0908024a8bb05346a5540787d2372c08b81cb06760284a03545ba86e076aa2cc377081d515e033916ca8ab0ef41d783c325812a365468141148d514e1de83af067902f605e8024a8a3042c012544f94d62fdc09d8afea89b0bfc3aa544b867a0cfc02182028d67121c359544985fa0092a23c76b0f2d51161f390fd22220bfc3265443852a0d4c0e7542190de1f4aa09c5ff039550361599379056d4dc686b937103914b0688892c107914f1e1fa83f115fd4ec616682d516554e6e01f92f2a61f0fcc987537980c6088a9b8c03d01554d860e490d7007a46da998cb7d05923ce45be8bdb27e24cbe10582c91f714c761058f369e833cd47a0822b1c3e4aec79b5179a2f23c147e980cf1e714c3e1f88b70a60b05040e75177a2ee0d0a27fc42d09fd43ae875840e864b0f9c1929304a5d7006c0b552df816604d40eb52dd9cba3ee495dc05d22bd4ade19283c8a5470214927529d824a072a6b8c5fd1ae144de3639136a51b093c241528b8c0e0752944c3f503a949ee3ec8ce8a4eb0fac0528284a4e702e409c81cea4c310141e4525787e60fc45cf90ff17f5484e01f92dc9b3b0fa46ce520f8282181c0e951a58ba612e28c8c11f0a8d460e2f9941ea30319348a2821906cd45de1de8286a2d70a0c143824b05d945163bc877d0c9944de0498264a2431bac377864c8a6b0bec29a5103810a03526fac3e921ad37a630784e29bcf024ca1146f18dda1bc43264de385b2103a6edc3fb22ed375e27d932e8c5b1194316489188ea2242371c00b0dc531fe3b68c7e9a8f12046a34d0b8c06342a667c67b199d337e1ec8cde9ba71454a094dcf8a1a50320e8c60703a1230606688c09b970fa49cd4dc787ae4de26e1c02b24f536fe01892ea85f303ac95141e583ca0be223fc42508fd36161ed8d849ac3182c6b04d378c1634da67dc3df19f533e62fb8cf89b7700cc9874c5d80d231726dbc68f266136a6018928a9b470f749e34d9d8bfa4dc244cc0692639015602a88988e0710048f442918e061a0c14886ab0dcd221e0d488869b330f940e34d4b8c26352a66ac67119a9365602392de91b301ac46c4207808e081a6c5c401285136162f894429b0317c429e94429afb18342d386249aef215c25a827e9ae3435c0e4807d228535ae09181ca98ff0bec0928c7e9ad317ac07e83df036d359e3bc877d28813586240850109c5357e2fb85070c41356e1e782d5081d35662ff94209a9f17b4a0f4ce98be233a26a5c4070192077a6a3d2890975350e0b0929c9a6f17dc28086208ab7156c0e94d3183aa)) (q (ReplayFast.packedGroup 6 0x552e132933b104616f4421849eaa930b341618b3e99ef02e467b5547815a3c4aaa2d46704c9550e1748fccaa831ad4977c50325dd084e1bc840e8423084c10893baaa7f01840b2553d848a097aa9dc59b21d954e630881dea9b70dec0bd434986922b7a98ed1bb001247221a4d31d00562d8c5cf94db0692107aa6dc08f23060b0ca6d4349a63a00ac5b18b9f01722c8c05982c30c2643bc1f7840518360d245fd5537892236eaa9ac40121dd54ce2fd84b8aa631fc43f3817ca90f0f746d191cd226d4f7e3099218a63b4c7420093dea63b2b7c5cf952f011e00ac1619487263a0352a97c02b16c554b61fb8bfaaa57184c87a530d846e414a3fbc7f72619537604794dca91b0bec192948d06d154a61fd8b22aa4f1cd486955259d0e39cc11b8e90aa47140c27186ef0c9a510433884b8a90f1f4c3ec9486aa4317542e38542aa3f1fcc4108262a633125c98c551d834606642d1816eaa370b241698b2aaa331a6c3cb455b8a16181c2ad5517a1b2037a9a8d3510305543e2f6950eaa2b46ec00491acaa27488c273414b829649faa82d5051d4154462f683d12a1f03f40db550d84563eeaa85c05900ba0ac2a84c6f704460ac20a8c1512779541e16c82c916f9541673a822b1d09540e07e9416aa030044011812aa9ff100420c54fd8d2e1be2a7dc3b5083151b6105946ca9f3004c8af4e1d8b9a051e04c8082805700ac0a38e1d07fe306aa7bc3df19d153d63b6915ca9e704ec72254f1a38e49fa87dc3df21f5535ea6b8e5e9c3b00ac70e8c1aa9cf1a943ce4e1d87263872a5ec5030e7d513628987770ece51327e3c6cd0d66193270ec079028e10041fe8bfb1f8e0824a0293f122be4aec0338e1d263b2c8c05c8b9e9f8f051c1fe840105ce2fec7e3931d17f6134c5cf8c5704163f0427d8c329f8f051c2008fc7263b2c8c5cf8fc981724c727e3c2e7028e0ff41da83e701662e7c62b820b28da3f241bd86ff152a3f1c13b94d90676016408d8072828f00ac0a38c1aa663142c2ad51958b8e37d279cc37b1d5d34be2d185789a5b11a476441478726445c0a3432585f60d920a3c02b064a051c1c98d2d028e539c1c494bc9a5b2df41648b0501720f9c69793311a5a3ce417d83c9232a3972a77c4f5093d53b6164820b1d0953ae75387a51d4553a630994cf83b6018487754b787ce048404f81c2a8ff01bc457803703854cbe8e381d6a5eb31d463c82391919388e2e085c509cd38367118e0d019e3a7296ec48109cd3d0604091bb0509262617887b68f73183c26e44158fb233ea0a3c02b064a051c1f3841516fa26241648d2f1a5a1ee417d83c91e820da434d916d00c6509c79c80b916093d067e687b905f6019c8b686911fae08dc7d28e5d03ee4bd4a5b47b984124b720a3c3e7082a2df41f3841513120b249978d2f1a5a2f6c17d83651cba016ca5b814728fd0c96a6794e700560e4c1c48b7d0412457c9f8806703ae2c1405c8cc90f720c947a054e7a99e0e24a67802b07262df45ed820b072a01dc72d54e58fae1fa2a46c69b2919387670e946d06a23d12a71c05900de002c06554e19f16397c8f19184a9bf145c2ee54dd99f6536e86c80d4a9b3396c1148e58a9af396c1188e68a9ab1e9475b535587be4d5487d432986520f22a69c8350fd9533ea6783e7083153462d18c7aa9970164065800b00e552de1f3805b296e01ba67fc14d299633faa67c02b1835529e30981db294e43baa66c2371f45532e1b4869b22da018c0eb54b783ee52daa64c20b06f63a1a3dcc7b9198d531e2d181a0a98b00d413f547f87ce0f24a3f811b234d530e44087e4a98300340b554bf80ba088aa5ed15f27e2019c0eb402b881600aa6ebc6610066375aa5dc8350fc500ae015841ea97316440c1514985c6092c8a4402b85b200ac1718d29295b01dc72e5149880e4522a48c77f02c20da21acc13906b1520e09a81daa53b17f494e402b805634a403b8d2929060e0c54a54838712397a402d3ab1009519692393ab2276457c9f8924980ce492292bc00922bd493e05285ff249d462e906857498f7501489d915f00ce15e2015cd29005601dc8718d9d173e2fec6198c45189e082c2198e5b1cc2087c3188444937302e406e4805a2764fc427047af85f651a487f87a1295900ae16c802a81e720d441290ef03b602cc09a80b7852a0e941aa402b883e52c41b7802b05c652446978d2d0fb20f4c92b8c7a805752c41b782551a520c244dc89bd152a2b7c5cf83d307e6103c423884b07121f6440c8bfb290633ec87d9465041601ec01580f3016e08fc3d78805231552de01b833aa96b0e0c1bb8a6aa9232b7c1e99490a9670bf419e54b19a522a5403b83831cbd452637991488967208c27784b2a95f0ed417e91c721dd4a8e28192a2a95b0bec87f84030f464602a55c60f11b152a63b6811f0681529e0a291c6a94b094c35954a389de508a67bc4f50bd233daa50cb9504162fca7a0cf4126ae3cdaa4fc3b7050d52761e88ce89a530e5469454978daa140c2fd92a2a0ab0164030819a9a53107ca4b811707d2415469482fb1b960cec3ab867318662d8ca4e9337039552762ff949d188a21cca03c8e11b4534a66949055292e44f49e386f318662d8c16a8bfb137e26ec08b83e907a60ddc2078847109621bc3eb949d0396021406f84e909de501c622549d8bfe) (q (ReplayFast.packedGroup 6 0x145407783c10bb9582e27780deac1303fca0b43598ffa20dc1ac560787f22feab02c24507aa1edab01c3e5255d49d636a927486b30bcc1ba8358ac030f643d355ff85e60ea2afec0f1064157ee1ba8320abf3002c00d812eabef027c0e54311903a1edc1888260aa970bccaa555f58efe166c3cc55f386e243aaaf8c7051fad57be33786d8ab130f5cac49598abdb027414355eb803a005c06555e987c64dea9b2c3f726c9579e1fb82f30fe956461eb80fb2b22371aaf2c6e50531500e01e8128a2470f5cacc91232805578e09a813f03b6184462947538ea61454183431f85e60c7aaf0c6f30e7546362e0918ca4cb1e74932879eabbf006c00680a8abbb1ad43ab87a6abb71d0c269873aa54717ec9518cfaabb31f64acc55d781fe2b5aaeac5a32ba71dfc3ce55d1a2ce1e72ae7c38d082d57363e880deab13040cac455cb806a02a2ae4c6310df14fae1f88bfa82ff04ec0bf483ba7d620eaae3c2a511b24b72ae2c68f0c9921e61d68368861b0c54186887904bd481601e925d240956ee1ea95baab8754b45cf430f861e097aae0c3f9106a43a41aa81cf041256fe05982b0aab355643f855bd86e22fea92fc03d24bd56ee3f687f310722084185c3a50616097a080c0f702021ef2adcc217056156de1b082b0ab6b092c88795b3850256c601f95af8cd20812ad6c30323371d948cd55ab902e1f52ad4c03904090a7607d935485330a741d18298ab4f43a4945548f8efe0554a4755a58cd20a0aad1c6b5097956860aa860f23e5567e36a92eea807040ca0154bd8de652f2acec69126f1566e3b4879eab330f5c2f68103036d1fbe3f79182ab2f00dc094520f87f2483aacac68d0f01547e047951f2305564e02392e2ab231fc4418831cab1f0b9442c558d99f6021425e558bab162e941be8bdaab170dcc1bb8baaab13448c1905587801a005403755858ed219323fbc5f307be1fdc67d5583850a0a0401f9300ab03007400780a8aa1b54347f3557f807e00f419d5573a4123612a97c0fd1c555306a0494c101555386004812aa8c70cfc021833ca813004c00480aaa78f007c00880a6816f00d4814402b816e44f401540c3880e030a9c4c5fb0982174c2a4529f87d21802061d47f0186016c0eb4d298eda4e22015c02b0712502405b802b08060f841c284188c03045c99b93e4805700aca70841e80572fec69494e100561804a978b231b3a0dbc1fc8c1b1ab621243f38a950272313c0c08591186518061ca8d2880575384694836f0056180459c8bdb28c64f1c3f7c7ef1ab5180669494e1072a0dbc0159573016e00ac5b18b23152a0f741fc929f027216cc0e78adf183618040598d810de6486462254e1872634a294fc7fb21d21f644229183147a2b0c1bc8d5a9a532c8c94f8d2917f652d454a813929c152d6a5a8bdb06f629ca94fc0b707c24a7a7c5c37b1f15544ea8982ba9a5334a49f980b707fe34a66948c1aaafb1bcc90c557b992a1e94647557987e2103aabbc7d7284555d60599538894310c4250518b8c1e462aab9c2d905a62cfa58fc13f02722c7a9a1c0d52686073a9f7d3ef056955c63f387fcaadf1b04a5041fd824207f41a055198d4a5462ab6c25127d155ae0f581e9056550d691f9434aad3121c97853afa75e0d52ab3c66f0db5559617d876b0ece4602903c7a3240d558e0ae81570049352e0648d4b2a12019c1585435856a50d410b8024aabf00f401f8340aa13542415b551b9cd2396c1158e58816f557c05b802b2a360ba4a565561915e00d400980a6816f0e4c05b439d8bfe0fa41ce555f872a02daaaec5150bb9556e3fe95598fce05fa9cbc4e309c2121c9cb5491880a5242092c76d0bfa049299bd557266e0ceaaabc33b0ce60cfa43bc4ef086621dc06f55558dbe3f62aa4c40506cd02de05b9408a95f184ca57552387d204841a0803f038552c6240850309c61baca9154a187ba09948e6d1cd0f4d498617d9260a81352c460d53b18efe1e5a998d3b12a922df294ed0e903a12006303858526610496092953a8e9317bc35f87a6816f01e401580b705d50ea640083a886930cf4337944a816f0d243a488a9152a02dc1a483e929fe00ac20c8af1076a0ff4a258aff0c62082c1bd821f1f7502de1a483e908322e7c05c834907d253fca94952f048a1d24454802b2a362a541da83fd067a554c0f787fb0ffe1ff41ee881d104e20dc6ac825f016e02148964d5981261b1c1314b198ffa1f9c0bd48a99b960ed49f9474991521ad41a48b9f0eae0fa4a7f952f058609143a483dd290e2c4c2ff8b1911c2208413280850a064a746ac917e96331d5c3d385eb0eda2c623a4c34907d253fc3ab8b9f11521ad4a97802b28122a54aaa8085253a024c05c8245058654a433594a105f60ff420b87290e6a555c3ff8827052a08241b383250e921dfc3be8c450bfe1b2c0e589d72385555e05c928b039e31146298135090252346f454a18172091416195292aa61fec3ff83dd11b6209c3d382950bd65282aaac0b9048a0b0ca9483dd04ca206c41090e911c207542d787a6816f02dc5f65553a4e62fea05bc13904160dec05b48a980f20af40158349173e1d5c45485ff2aa33114aa78b6291531d5c0158b63048a521c4548c44aa9b02e4aa6554f848a521aa04c3e9022e4f949f983b5281155369a180d491531db41f485031151) (ReplayFast.packedGroup 6 0x592c70f56879d5611a475656858ed65a128bbd177088d5a160fc86769f8f19341278fc6accf3af4b338ee2ad073b8c1178e8e9d433a8474c84691d355a063188462acff033470a567d8ba617142a2567ba27a0ba2b3cc6c71e5d59de1618b42aceb300c2c68c10ace70ed41d5833cace34eaca13916ca43b4874273401b80360034055566f892e3c32b36c2271d1951861f3828128c20a12aafd55f235959ae2e785d909b921661f0885882271444089526183564982b15c8f709d623ca743ce872c5559a675e966788d23b2ab32ca2909d6288a97bc51525ed598e9969650acc3215c22287b50ce20d02b2fc6650cd20cf2b2ec66722b9596e5628c0b0122285a8bbc04722ed383e7078e9701a63abab2cc3fb16e5595e1ed82d11b0159567098edb092e3aeaa6fd6311cb93a1ea6f822f04723a1aa6fce91045a3aca17ec2fd07820bfca6f56539d1e089c73e56518bfe12e28dad1b50ae52a660488a98ac9f1124007864ca53b4a7444f411385fa044a678c63919e14bde17e92f6954b18c4552564d80761122b24c8572c9151261989448ac9739740688e64aa1b54347d356498a860ce42a0564780160024065564582920672b21c66d0889514601b945100e959060668e06ac7f3cec7f180cf1e0d58f670f8e65019e381ab1dc05f2c7300e403956378ff2074a54ec093011e2a7295bc03929090cae19592b6aa4b58dcb1c8e7704565492b1cd63704625492b1bce7f1d6608a4a9256358236042c8e356339dc639f41158e8ea2ef0f9c020804522ed58c673280d31c0d58ae7428ea104623a5a031c06100c60c92577c2291f492a860488aa093db27b4577544990ae0ccc2a34b2787d206a4888944907912bbeb158b2705a627fa4f6c2d913d9279e36a8503249d27964f282d915dd27964f282c713cd2bbe1648aee970713e42798b82a72b0fdc9ca562f8ba6139a4f6c2c705a227b2b16c59309f211e2975c01325d558ae16482bf13dd58a6acc9209241d04c600a8009026156163b29584ac3b0fd4591561987f6345aafec2bf2bf9581e40e8260946303cc51855fd848a0a5aaf5cd9527aa474c25e55e3871a01e2ae6c0f31465570e1799604ab83474c9a681c2a7874f0c18e544f8232072a546ca8d289d0d661fc83589b9f17f46e7553f8bfa07227abd5eb1eae1932659d48319652c7ea41953e951b2c7c54655bf8c6e1b62addc09f022a070aad5c75f02063902aa9c03900dd520e00d801501953d5e4eb801f01953d467a88f4704563d5aa40c2291f8151b6737945b8f4a39aa3a8c751060d510eabb87f2a6bf0f5c2f6935e8333457c95d80670331504e3358770a76317fc08a9618a66f184ca414f818eda4e2a67bc15300b2068262bc61128b51d261c8811727ca4fcc1da93368e3b00d40cc430d834a56ec18681ba81e703cc20f429987d6504a120c1392b8103cea21946d07ca03cc5918c5705ba00ac5e883d904823664871936b268a313c6228b9f17f6581c3af86bf19ee0bcc1b98749010a237c0e188312bf909060158bd1152a0e04a21946d07ca03cc5918c5705ba52040f78299173e092c17083ff2b9e2fec17981392b821f44409824104761c7410495bf01b90a660158bd107020f94591952901720a64aa980852b9e0e3413b93b12826072c62285fd0d7e3e0462753b197a20e04078932900864d0c102813b0cd24ec4629548180562f4454a838107ca2c8c16e948104960b841ff95cf04fe2fec04280a505e604e462295c109ea5732a40ca9516462e7ca948299010a554c1c69480aaa700ac5e8838117f6554c179813904164ebaa40cb9f017200ac5e883d907ca0b741fe95cf2902311427a80dd1a621f4c30388db18a61d243ab875f2bea313aa40cbd1152a0e04a0980f1268604d409d8c530efe48841b48ca3077a0c0c42e82870b361b5c6278c3300ee1b743b8875f0d423bba9a1c17b2ae2073a14cc0b900562f441c082dd01aa4d0c3e887d5026a04ec09c8825102e314c5fd838d2442082411f87050531510ea36944307fe4fdc0158bd116c6315c54a95ab16c651b40428093225a3112a21c02b17a2315c5b181f107aa51b41f280f316460b745cf82eb048a54a4a4080b92b9e206ca218bfaaa3f04d48e2546d95be03cc5918c5700562f44a6d8b632a3e0e5c1f1802b17a24dac9a28b9f17f602e41b9946caa3f00ac5e88c5715be536c5b183e301e62c8c54a8381053a04e49bd8bfaa9b70b740f8951e81e7107cb1483e32bc653fc871936b188a315c27a8b9f06de100416e8397071a2a545fd95c30416587404281c90386170407881db01e6536ab0ec0df2c3a1f42af1c4012c520f8c20c836f15be00ac5e88401072e0e3454a8bfb2bc60a72b14c41f2c52580c89e82eaac5300ac5e88b6303e2315c16e951f15bd56ae0f882dd070256aaa8fc6c12a3d35ae2fe83eb013e35aab13c401273d589620092ceac4708ac76c5621817234c2aebc0fb2bad536e09a87e329b5587e1b9946aac3b184c079561b8c2247c29c4d33527aa474c103934d27114ff69fe841896332c640e955abab56098c40f8823102e1f14120871d284556ae3888717048256aca1155cf87fa573ab0cc0a10389585e1e683cf166501b6230806cac2b1ddc2898572ac273a7c750846f1d3558463bb877b0d99583e2fe92f08297471c0a58024ac1b))))) (q (q (q (ReplayFast.packedGroup 6 0x1e947414a7f8f4a3b1474a846711b23b4a51fca3f14fe30bc54785871dd130be3d28e831d6e08a40bb8e9522a2395a53fca7f185e1624774d6c1146128fe3bf850d0a8217d42fd8a310a12288477a8a3f1dd13bd653f8f3917cd28fe2c98a969457282438586670cc61a9c33486330c6a1e243c1868d0f0e28ac03b8a312722412cb6096d1147d2f3e1f2953e978f174c2e28540947f2d643638c389457282438586630d4e19a43c4878300ee5b1c51f83ff27ee2f3c5e38a2b05c24dda515cad914562d6495381f1011e1e9478c4bcf80ee0ffc9fb861514121c2c33386630d4e19a431a87890f061a343c38547023a3e1c0c2948500e640a41d683b107660f8c9de8ef52d1e2f3c5108fad1ee2289c36389fa9ee35204b1f4a3f8d4e1e246218f71147e3e1a7b8cb9714560b247b84c43a9fe28fe03c83e305d5282638586630d4e19a431986350f121a343c38079057a28fc1f182e1188653fc7c3904b146228247b8504b80ee0b841f18d37273e5b0c2e285f92da53e1e03b86670c6a1e0c34687870a8e04740c292d12d9a4e6428685c10a81282662187870f061e2433486630cce2824868904b1f0e42fa7b8cc29172e28ac58d84f907f602e43028d3094131e0c3c48669188601dcb63875f1411310e3c486690cc601e451f82e107c644a49bd9404947f28fc3c187890cd25b2a5e7c50919861e02510cbcf144213ac5134bcf89f213cc6104a3f8f0e1e0c3c486690d4e198c385807918862f3c03c82eb07fe4f3451f80771ee2418e09893fa9ee306748a890451fd20c5c7b85045a0d6412a51fd6db025a3ad41c08a3f2b562a225e7c6670f061e1cb6087870cce1e0c2a386a705d60ffc33186690c7218dc3c48bcf146241142fd941b0a8200f42e585110a1a48fcae39128a08b142482281f120c541165a989fb09e63b6a5e7c7870cce1e0c2a386630d4e19a43c48bce98871a9c3858bd2979f01dc01b93f71dea40a47d992a70a12310a504c7870f061e2433486a70cc61c2c5048bb700f22f3c27c858d208a429486696c904521424b6c90669ee30c647b852a7ad1e47b2831d2a72089310e82d9063214a428478f86190926310a831d06b04520c5c83390630c322f3ab6dc1a122a244a67408eb504523a4a385c70b0f0e34dc89487a9146544a63c3870b1a6e1a9c7c1c7a901e53bd62fd85471b320474a0d968f00e53bce2fd85409cab1e9437f8eb71d063bd411482a51d291c2e33386630d4e19a431987890f061a343c3870b0d7e1b0472a8b5526ee0b8403b87a50dfe1be477a4e558d821afc72a87a91de52866894843a89ef13dc27e8a189de703cc5124e55ad825b1c9c893850b8617042e285c70bf239541708b549cab4e4417596d307c6068c0d0939f01ca0edc0df82868e171c2c33386630d4e19a431987890f061a343c385971caa3bcc284860b0c4a17142fc96d327220b843c3860b0c4a17e49ae87830f1219a433186670e16165cb638fb32db63e1c85f905b0a3e40a401b8f829f0f146c28e906b1f0e5b7601b9028adb728b45e48adb29b62d6a835d0a9045241aa82dd0970452416ab69d3910c160bac1f1939f076e100414386f92a2a4a042734ef38f061e2433486630cce1c2c3538e55279e1ea4ae64e5580ee165e7798ec11d023ad43d4803304523a4c8a88e5502ee165c2338ecf211b48cc46c45978a36165a385c6630f061e1cb6986630cd21e243c187870e16423c82290a5045208ccb6490672db24232847c6630cd21e243c187872daa5b5c11982292d9241a4b6c87a5211d5b66346805d04461dfc8f786670cc648548cb80b71c46506a385c7830cc619a43c487870e165b54b6b822920d2433cb6456d78f4a411ab6ac7a5214d41a63d29068a19f1e243c38955a2a22554814470b8cc61a9c33487890f061a343c39045214a08a411996c920ce423490a919700ba433c111870b0efe43348f785091c464e12b69c0772d91538600a94e0ada317dc9c882eb2d825b1c9b6862507fe5b342e693f709825a3c90296cfa3da068a9bbc3e326ed5b0e1fe96c2ad9b4dec3c056cb87c259cc20c50bda17a1e9485d56c99dca3ba63d28ee8ad8f59cc9f956c18bea5b02b62c88f0c355b0e9b68780a3ef17dc8fb8620ad8315042e5862498af100462b56bf8bf2072a876c5f50b3243b2b5ed0fb2d7748240e956b99b8e482468b538b85f60e1c9c556b787ae06da6f4cde909c108060ff8201001218c411148a9872222a2371c1a90dc54c161fc9304aadb0f94a7f53a5821a4e9263fc3e918fd35f62fa8d7ca8730f5ca1c54a5818255b237ac6f529494fb61e18b750d6a0ec414247b380a21eca0a1c421028536061ed8d80a32b01a49f6432b83520cc48ca832aa9270fa4a2f949306855ad61fc8b72ad67159cb4856b18c6e191437056af9d7a11cc77156ad867a4a1c19d56ab87b606e2b54c15510b95a9e2d18462a9530e54a5452f782164bdab52c6050c062c82b51c67108995a864ea85b3141d14de29b833ead3f18144f5569d87ea345ab4dc067238551ce05c9472ad3353dc55456979c1a03340688e12ad2b173c2ec84e2ad27183c2ba4e0181a63802b17c5cb2c5d5a460348462ad1f004c00480a6ad1b1a7432656419cba590470f568b94a2164c5a5567f80821122713ce9f2cfe389a6f4cde908c55a268a88572ac97) (ReplayFast.packedGroup 6 0xecc1e0887d032e064c6d2893fa3d60cfa43ed0390b8e17546dc8f19265a107443e42b185623524b1c8059207217642e78669127d0ac6b1c80590b9e40e42ec82b11a92411e34584e685630eec1e2963900b2017415880190f461e840f3864d0cd207e46cb911513d9165e2ec85c718d6165c25f50459b92410679c8d8ca07731cc1178c749023204410a5039ac7631a281acd491e43079c3348f8699171e8434c8f209297488c4a588d891571e8c3d0842b2d1911562a784548d7300b464540018d7200044554537a65a14e429b503180864c7a7f5c4691b513e7602383c507664cf45a682849f0f1e8c3d0842b2b893e1601f8275236d3ce639a8f38831303940c4816a9ee3125c21b4f398f4609dcab34f218aca1e0278ccdab08de369a29dc53b0f2d37663bd85729b7336e4234846f1b8136e66ec84751b713bd60c291bc9d171e8c3d081e7085219d432646538caa194c6e84e7b80ba58e272ac67121d933861c9958e944f1b043638a2698970f940e14c398e021aac12e86c8985f17ec81a854898330ef4adb4c1581fa5564a874c098bee476a5f7c3e305ce106a5dbc6d50e7d2a3e547868d0d512d4e306840103b52a0e09c85b306ea556a50cc48119c107d63308a18805f00bc32f81f494ff151c28688bb0a8217049cc48bb80b600dc2a5470b877e0ee41b2459784ea36522b7c275273515a624b802d11762272192ca8f064a199c33186690f121e0c3c3856f0ad25b242cb8a7f185e1dfc119822929d61e9472a8c7b1d2915a654783250e16199c33186a70f061e1c2b490bd0f561ea420f8d37181610ccb608c108ad315bc192870b0cce198c33487890f061a343d58569150640e482d915100ba088c7ce877f182e47bc2a890b295071e9437f8719207641f48608229232e41722b4c3250f561ea42b486bf0e161a9c3c3841f1a6e302a2b4ca8f08ce198c33487890f0615a48648b53208915a65478467064a1eac3d4856f0e16199c33186a70cd21e243c187870a3615a4820823304520c5c8429061205201dc177803728de151c5d445698e16199c35387830f0e47bc2b4841f150630422b7c3250f561e0c3c486690cc6199c19287871d162a3c61c8bb708ce11c438587a917de2dd4854909b1b5e428428d91ef0ad215bc2628c112536306a5f7c7a50dfe428c85584cd21392edea6a859696a748cc8f74a9384ba39aa547c3250e162a263d58c02864b1a9c61a8c0917de1e1c3c187890cd21a9c33186670e162d4c85e8bb7064a0e0c60a8a8f0b0e306454496c1152530663c387830cc6199c33486a716a642f45f78bb7182a39ea547cc4b29522a3a60ac58318a90c96192858318292ede3c387830f1219a435386670e16198c5f78c0916a642f45db9453068218e431b877f1dea0c942c68591183229d430481850c4a18a42e185c50aea017c2679281010651425dbcbb71d8139e62fb936c96a71c2c3c386a71cf2307428c87ad083e34dc5a94ef586ee2ff273cc6690d4e2fbc73c8e7ba952314273cc7870f061e2433486a70cc6199c3858bef18120c941c18a96864b59cc60794a925d229d41bd8bdd0efe30542c596c900ea016c02e832498132fbc3c387830f1219a435386630cce1c2c7458c391dea39ec2338c09181e52a49748e790f4a3ad47c4909a981330e42198f1918113bd63538c349cf71e0c3c486690d4e199c7908bef06823bd484c8e7b16a53c863c3866717de4ba43c187890cd252a433186a71d163c8484c8c3508ce42747c48eb69e432fbc3c187890cd20d043538ef518692fbe3538bd30d4e30d4353870b17de3c8460e4e79978e3a2c73c90991812119c2fd909d1d6e4a042604f218f0e1e0c3c486a70cc6199c1be8f211cf239ec6234f218f0e1e0c333837d0a8e3bd63c387830f12198c3338e8b0f4a425c233909b1d6a017c9fd4bef97de1e1c3c187890cd21a9c331870b1dea303c3af8f1906e62f743bf8c150b06411c8688229062a5b2483496dd1f093c66745858d1a6e306277acbef1cf71e1c353870b0f5a34dc20f4c399dea42625f7c7870f061e2435386630cce1c2c5f78c0f18720df473c8e7b1deb1e9484b4e8badaa429273dc6a716a539e685490a72132119c24b909d1d6e4a047904bef96a61d7c85e90990b060df41b98c150efe2f725a9cc4708663142541c5f50a8128fe74c84671d3528c675584671d5928ae74584671d11282612e8b2e92ab39e42338e7a8e173bd43c3868d0f061e2431a86330cd21a9c33186670e1628245158a3f00ee2554847858d150628c24aaca2b1dea1e1c3c187890cd21a9c33186670e16282451f8f1912aa10cc03b8b532721255603b903b213208a44aa905c96a73c643c187890cd21e1c34686350c661a9c33186670e1628245158a3f00ee3bd45a996d52dae08a4867906896a701dcb638bbf0b1a160c5188c3f20961dfc5a98bef03e20dcc8184f198f4a282277ac6a70e1630d2541d6d120964e4251fd6c9147e30d42c68d37146128feb648bb70a3628fc2c8843308ce2a0c769923703412ede3d28ec4947f30843638b4907c65b2c9bd8bb717ce1d7c1b98fea9457282438586670cc61a9c33487890f061e1c5158a3e9dd31b1c6234a3fad92314461a8a3f2d8228c40d0915114fe30bc28685410bf614245108e579d1a08a47574a7f94fe30bc11494d4985f)) (q (ReplayFast.packedGroup 6 0x171c9098c7d2aa643e4a3046c980021a1622785d9237d194e0008dbd09760ac433f868519ae165443088b90ca6363435c92a51b911ae63d1866f04ee1b82329c2b104721c846d28c7d083a194c3514685a56e31f22cac0512481116681e84de88ab1a2cb354437a33a59aa147c0011a8100b60168f70820f1b64392966a800b142c981941680030a3c0028c8d000a31f408380010afe00143d08c79086e19cc99483332a421dc221bc001000a15fc33f810718f2195415887a10b8e17542a084370d6a19bc6dc8c951e32318c28d822f1b52264c639913118c222dc3848c90886f00146478005086b1e9464a41078cfe0a3c000857f000a0ac42ec85c706de08c411c92f518fa31cc78c8f39020e19cc99492132a42318c2608c5b0a3a125c60f410798fa0dbc2bf8c950a3610dc63291510f35001614782b1007210d43399329083a080c6a481070caa00146798231047233b46778f39232e09d46818d05193a333c0169318820f0ac41478001086a10746a4867f1b4a317c11882391ae636348cb8dcd199e22d48c4845b1a32454422a8dd4800b0ac41478001086a10746a4867f0caa21344279131231222dc22d86a3000a041c22c8d6f045e1c446608d88820f11546da400585620a3c0008039086a4c041848d49109a213c8c488550fbe05e40838005248110d61478d49000215fc2ea85c70a8200e4158867f0ca616546e8843508b63484934859500020ac433f857f0baa171c2a086531ba210d422d8d21007236cc11882391b0e36848a88f39232e37f492586b91bfd10d6158885b10c244c445c8dbf1a1210d46d982310472361c6d08f39232e37f46678dfe8b2b194c33f80010afe17542e38541089e0ac42e786850d921bf409a855108b615d443088b90d461ec42ca871f1b1a146c62645958562194c33f800108b6218445c86a310be455c2a8857f0baa171c2a08f39086a1c446e485951a051ec600082b10cfe116c43088b90baa113c2e7857f026a15d43d083bb07820d943c086930f6208c41178db11b12333c660cf391b5d1ec66b78d730a3610da37ec685000215fc2ea85c70a821bf469582311a651bf601c800105621bf46608d1100ae10d467287b11099330601c92688dfb49a468c46c980020a3c2bf87948d0b00042bf85d50b8e15043298685051e1e5235cc65300720ac41d983c1199e1bf48f086ab116e22f435c8185067e08140ff863104aa09d493186c91932125c66b46b987760f041b48cc505464aea342c67f00020ac492a869b22a21a1422d8d150472344c8cb92631a3e478466246858baa113c2e780010afe45442ba92550cfe0ac443088b90d46116435c8c5f0a361a1262fcda51b9208e482046b98cfe1bf438a86b90a3637348cb8d8c8d7310dc6994459a2a2495468a823908b2344c37e91971a3d1a162a88c4c88b3344c79c8d1c886f05dc96d40019af60004699823118d239ec6954001800235543c584368873194c33f91f4886f00041478deb1be619fc3c28df11b8237ac32a82b1086e33f46d49131116e1a8c388871f1bda3ce46c944379b7219bc3d28dec886b00e4198819100ab561c09740018d7210dc22c8d390f221bec147805523ce063c0008519206232542908c628003317c32a828f0df601548f387910d0a108c15880011b72325463192b11b510006158866f192a19543a286a3116e44c421c84350002323a62fc28f0df601548f38c8c80ab352415886850caa1a8c45a918900aa343a22cc4370df60a3c6f586b908b2322235ccd451af61ae421b86550df61a1415886a3116a462402a8c6923ce343a35cc28f1b8a36941188c7d1cf635ca22cc0391b82195434282b10b8e175420e85411be21a8c45b88b5226246247f5805519fa346c1988ef4886f35ec6d3868505621e8c22c8def1b9a195435c8dfb04fa19bc79c86d91982367c245802d0e3e10da35cc6550d0a0ac438886a3116a462402a8d1f23ce324222cc6850562134c62f885b10c244c445c86b919a21c7c351865108b133462698c5f10b644c435c886111721a141588ddd19a21a8c11887111e3241146cd46b985621e8c13e866f1e721b64825848b0e3e32ac35c8d8c98bf0ac402a924100a2336462f91e71989116666e8dc900a2195422c504b856230d2668c2b10f4637748258d8d19a20144920885b10c244c445c86a30e22366c13e866f0db232ac24586b8a0970ac479c9047199a360c028871108b1411e3d182a529f9411679c8ded23fa36ba78ccc8f1e7231d26eec6550ca241126dcc0432621369e6bd82b10e0a30d26bdc28f1a9110de95884369aeb2a2461a428f9af635d43988f3918ea19a415883c5077624fc8b78c9118e60acc1478b8c9aeb35ec6ba8c8e9af719a422785d90b9e24fc95b84e69aeb31f432c957b18fa0ac4994878d18c632243c7878318f2325c2a79340927f1a2c99c44bb8bb2171c25d827d097121f6640846918f90ac66349039007258e415895af2b2621f46ee8db900ee01746ba81970462369a43ed0390562564c01c95af2c72017443e84691a9121f66e28d731b7247f41188da48b2f165c42b42b180ee58e402c85cf003240e43d185d90f42079c158887d1bba19a4823864c90fb58e481c805d1aea08c46d3819710f90ac6b1c805d056211bc2348f1906de08c41d983c11af635cc0c9893e9e33) (q (ReplayFast.packedGroup 6 0xbccac84c9787f6588264ac76d0b524642648d5990a4f4e8c2934c8f88663d82640d6871d6531e64238d5a98d711647b24c658fe62084631c1f104bd115620b83b508a931861f082fb070a0cfa62fc2fb070a0ff41b24a2b88024f624cad4d91cbd247627496508f634edc1118d371322182c3f08223123a23cc4ca8011003e122c04880a90f6228aa62dc019002246ac0134c59881a3c1a610c0732a4925363b8879e929325244d186c71299252635f86c1129128ae35f8f12932712ec7c7496d846a089c83248b788024caa45ac60d0fc317e431247df8b82435a111c011003201cc11146c988ce11bc75f42238fc226fc3ef86c90e2e088c4db85871169088e38b87df0d92088c45ac8b50e621cdcb64878f00f1088e3ef863f085600642148593121a0e5cb548a31044625f45158373041625b434f895c8e2f1eb44c746c98d921c5a0fac03303e922d621584292ccd217e42f89be8fbf1f7c214842b2cd23b8c455c6370c7e1aa242fc7a913891f7e31b863f0856217c23387de90bf10a4215863f0c6e3ae475e846f0d523afa3f0ce670fc2119c214846f1d7e18dc31f86a91cce1414364485588ea3b323f0ce670d9214147338429085618fc31b8eb90fbf11d43548ecc8f631914adf4717885610a475e8ecb08ca3b5a384c5a323bd1c062fb943289ff182c27f46fd8c16177237bc019002201d2364c42b08521b2475c846b1d751b2623884671d911ae634c94f68d3f0f84670469981224d8a349c7f111061492342c3e10835194e24a8ff68877148421d462d80ba48e22cbc5211b520c6489a45959dc639f411a8e9e8aa30f949e4454b8c1a18922a4c3e51ae100b632c802c8a6f3cfc30c8f3c897712ec7c68553200512ee2a8854f1f25116621c8f610a363da221cc51f0a3a3fe221bc543275a151221ac5a90a8d0cce23287e12a6d0cae33388a685631abcae486d880030004ac982b10cea011ca7a42b180020cac15886751b72171c2ea854526350ac6000932d06561e7c000959307660f0419f811f00ee0cac74582b11e4231e41e083bb0d1a1a441b385cf0baa15cc6398c97190232241a7854f17c50cae000959307660f0429b833306563502199c0012b260ccc21a8047169a39ecabd4435865600047458d95086a3e7421b854b1bc910de19580011b2a10d47ce8d79045e364221ac0012b260ccc15e843723fa10d478c44378b2e0002195c0012b260ecc1e0832b087210dc8f5853923fa0cfa21bc0011d1610dc34c84e90a9110de22c8439086e1a7c00091612b25116621c832b000219d42e385d5083a116221cc0010cea463c1954437865640d40009593008e4cb421c84e90bb2173c25d811f086d12ee1d983c108ab1db419f443989d200049968857065640d433a80470bb2173c2ea841d1b7248d40cb8437a32601d2195c001086e0cac33a81e7191e32046358f210c5910de25d844f09d21e8c00084290f4219d421b80011d1640ec22784e908aa3232195c4e900023a2c33a85d90b9e079c25d85950872323463a862d09ba1a5c195462d98ea3234455832a887300046ca86b5078a0ecc25d828509d210e4b1d80011d16564c02384290bb2173c1e085d503ce137c37b805900fa032c037915b2c6a49ac0774439ac7610e22cac00109d23a2c2a5cf2108a91526349966a89770004274859688b336e42a2443989d259aa195c22f18e50a3e0cb8074820f016c2a54001a07234f41478107000212ec22782b10f4617643d085cf03ce1bf419586690d16275c326801125e6081421c84590df2137c81e82a90a92366c6c1822d191e36bc1ca806e8a93124438b89a288b30f141d9872d050a1164248899088b300442e38685191e22bc87c91ac88731e8c65b432b820e0cac2488493087237dc13e8cba887310e437e81070656124c38044398dfa041c19584910926116437d800109760ac435c8df7197e484c7c2867319ba10e42ca4459800212ec22785d90b9e194c6fb8cbf0c5a1c02195c6fd020e000425d82b10656194c22c8df70a92365c38d8c208a93194c6fb86590562411c6bf86851f0a1b2465d44598656000425d82b118420cac00084bb0ca6113c2ec85cf0e26323c95b84de86571bf400084bb0a920cac13e86b919761c2422c8c988e03000422785d90b9e137c22cd03d08b200fc380948518e51c0601f822f290a31d222cccab045e329a195c5490dfa000425d844f0bb2173c3a184590e021c241958f85256e316a195c3c50776333464c823104ea334c8e9832b01591c2622785d90b9e3162380c44f0bb2173c65d862d807e09d48db84de8a931bec37e81070002113c15885d90b9e152422c862d1bee35fc32c86c98fc200b2316c10705621b222a4c1070df618b437e800109760ac433786b90d92365c2a48cdb207a35fa2a4c107000212ec2e385d5045a32346d6841d1b7237e42a48d010a4230ea364c67f0caa32a2316c051019e18b2329c7a32bdd041e00084bb089e1e8c3298dc50cd21b240838dc88d93194c6e280011b7a113c3d185d90b9e1b2437d87010e3637346c6868b0df20aa426f46c98d921bf622780012cd51b2636486b50ca6371433480011b7a12ec3d183c50f420ecc0f3868b0c9a004410186fd19620a1424a872d13451bf63298dc50cd2079c3d087a30d16193400882050406275c00084bb078a) (ReplayFast.packedGroup 6 0x1dfc0aa8d2e9abb096c04b4d4980fa00f40084d45a1de0eac0e44d3d8c760e2417d863d0c6227da69cc24b223a0eac1404d218d5e1a543264d1f81aa43640dc4d1d897a081c7d64d1b8a16180c2ac4d1987820ecc000833b0ee13456304926c9a274d742d2902c9a231814b1b861a8023004487845498022152262bc01118ad343e008964e9a130044a494d0580223f1a681c0112c692c9e0088b269a030044a2f4cfd80225612679c0112ac5052e008814a99df00449354ced80225842672c01129e13386008943499bb0044ab24cdb802252c266cc011272d335e008912099a300449974ccd8022529a662c011295d32ee008923e996f00448e340bd802202f2649c0112889323e00892c098b70044a2a47af80221eba5dfc0111ae12cbe0088d668d9b004436649f780224602378c0110de127160089144937f0044a1b49b7802245024d7c011288126a60089142934700448d3464d80221932012c0110049266e01d805f08c615ec661844893230e24449498f9cc6119c730497d8076111a4b9d2c306d2457a471c8e321be43ea18bcdab062e37c24aed48511a9255e4ab89f7165d255e36386c1177d254e34894be927b173c2ea893c9293000411a8c6c928b32142398c7c92835814423493da25e15dc46c492981d24424486c3ab21ad240628685990a8106d607e81b491ef12fc299917e80c70044201824b05f643fc87e81af27da55fc01280632b71217e1de83af06751f6e0238d9525f24b8a3dfc68d0f630c94354426383e2098a38bcead1d6611b475740278022324c0134345801a0d1231fcb5b0b1e294231bce5d1cd208bc72d44ff8aaa3ff2019c1e10cc200cc9dd401189fe0042216c88310e100464df80110e2d10ae2e385cf0c4d0046008885e80470ff401142a9870a224a111c3ff05c2447200fcfcb20360a4c7a2401988022fba008c01f05ce006431f83e32b9e088c8a78637002201e41c9820513361efc8c34223803e0f8cae782a90c7e0ffc125940c84431f6c30d401f89fe26fc480801f044213a42f2892912a6507c101c08f2885032e1ed950e80470e14984401f8442217c28182030f62217c008801f0156008c27f83e5055210ac00c842d1336088c2d6860f09ce4f24065402387ca008c0088a2b025e312a479c393025d1efe3c982228f631ec42fe83e5003e4dc23d8c85f0a060882214d01f085208cc11a822720ad10a649e82292619080e110839710be4e4439b86370022080c00c807323ad0ab69fe8078844310a4156822088531ec411082a908560044214801f014e4b2a3d8c99b0446088421684290bfe0f94b2887bf0f6224023dfc0190f7d1ec627f89bf09f2088c65d87330f263a74ac78940844313fc4df88f30032004411096b100e63b6a110c221003200443d880731975088635a82a904421cfc4a442219292004431b82031f5a0064011801f05ca0884039899b04461e4c72b45698cb215a242fc4ff10bd1efe91290d68f63264436389448e470f143df44ff85521ec4215842d09fe187c96446f788da3ae227fc7b109fe187447b86f718d2319c88244ff855213fa322cfad2cda3a72154c723137e19142fc82a88c8b1c8c4df86450bee0aa68ed82a891f7089c11a8e908c8b1c8c4df88fb0f6210a42d29501135224a44d7899b0c8a243249ed04d045641ca47dc723137e23de2d587b091e758ac27984f913211cae875969c8e470aa439189a90e56004400f890109e623dc39487250e2e23cc0d88091015224f2479c40b0856008c00c8429125223cc1f296032b9e4e444be8165121a04e47cf8f9b11f63e8249ec2a90e461cac47b872513522404279842b08523ca47918f2d11f711a44cd48f78e2e0aa439189a9120213cc39580110852007c47b80a909a123de4d4890109e6004400f88f705ce254c05580932cf123de1f281b10816008c00c960311e64e44ae7890d12fa059403b81391c9d23ce4c789292c0624f2395c2a913361cbc395842b0032004421480730de63a8448082c912b91c8e15485030552266c111857f11e61c8c00c80110852179449488f70b4626dc30180730c3632ec45087250fb2563247bc2a91336088c3918019002201d465d87250f1a3b6c3d28ede91e70aa438b8723085a10a465b96510e520f94ae785512722006431f914f002201bc65d88f312e653b44ab48ab8f4a3902391c90109f2266a380c49309223c4a322c0fd191d13467f8966f20110ab63228637085a10a46668cc485532714455863f0c8a1be4268842b085a240442f860b0bee1c0426f86b5055a0aa45ba910511ee1c8c000842b0852363c6ae8d8d1bae35b247bc0011af247fc6c848ab89a2334442f88ab003200442d5807111ee266c65d84ef09f6268a47bc8f311f623dc2768cba8f7f000414044d199a2134442f85010c3e18fc31b842b0852266c3df910518b61aa443e4c5b803200442d580708f7f18fc31b842b0852316c97087be90fb21f46464cd38f860752668c7b110bd333636d9650998b191431b8429278e1b6c25e4cc18bce329a65fd6c52b312886451861a89ef288427884f6997710a465d8ed908d23aea65dc42b085242b469690c4996f10b4214872b0e4a5942658d50f01fa4d42655c8731149250616982c9128132a607f8a82994f186c44794388ff31fe430d4c9d87f65ae264cc37b03e2)))) (q (q (ReplayFast.packedGroup 6 0x19fc11582311f6e3fb401c8cb9083a49a480c901d1f26146c22d92db10b605d48988f6b005a0cc478a827525b1389611b8fb69c1b1de418183689c03143c50c4dff864a566a6fec37b297137ee28386289bf30b8c8874df7801a00240b54df38d1619a49184ded8506564c25e4ddb8efe56826a5c1bd240933862018ce099bb0e2466e4d198f42346268dc5811a350c5e18b8d4a94570f84515443b806210ea696c4731a5930661da8c188d2f40f434b4d158c0a376a2ccc5991a29360e3088d8285530ff415449018bea2402017c31b005d26ae1db89aa9b7b00049724db18cd256a2391c3b30e453596367928c98db00046364d4b80023592186c3db061908460f1821093ef100c4fb4ce1aad63382683d2eb298133762018cdc99b3183c66c4d05ac8645da34bc6972ce10efe66b8d0485fb0efc17e439b880e352a185c39b0615337e1ee9136998b024ca5147af87121eba64ac5a91a0d31ce1ca8f8098b70e3caea49c183da33124d5c3c518b52696307957c932f092c93a497985861f0a4b7d4a91b2a32524b3c3f52be6483a4b0d10b1f95250e007801d014e005c0398e06922f245c047894292bf0f5c674494792de25841bb895e9227251c489494f8b424e340a7942b099e15e2492c4111e75242604287c39bca02e43e14333871e523a197c0fb1b3d02be3ae87590c5d01be199859f00de0cbc6de896707ce253c484806f065e36f44b383e706661824492800f003a1eac4e08d5f134a02bc67886c7012a0e0c78f49099b7a2422197cdbd121201bc1c4836f1b7a0ccc49289790eda0cbc4d58ded19be1fc43f394b9132d25e61b78609001e00846d889791abe0fc46f989a50256595c639894e9be7191c32086390c9617d468789009b7b0ccc2d093b71b61251e0478091128d31ce0f681e7244d2a4e1a18791067526ce2858c9086670ccc4d98383121126ce199836f124a0f440f481ed0b5626cc47e8a9326fa36f449c86071a6e269467487ed21d24a2c0e9951f12b12a4e1bb897886670ccc0f3806f29520e542d58fe5136626ac2c18996866701bc4928641001e192c00e8a930f020e244b383e7129e0ccc04788fc952701bc549892518e60f9c0378909136625e409f935519bf07b40f380f101fa0d0c3b689aa98e701bc549892512f2253c47e87ef87e21fba549c1e90712337c1b5425b845631ca12cca931e26096c78082591e0937c630285b29bdf0b042074ded921254444d54deb826a15626f2c60528e537761178e7e9baf4aa48124aef801e005c6eb8ddd15de0e5c03a8e5c9bbb07a40078017044e08cc72d8fbb072e01d26ebc1e7001e005c72c939100e937562e883c899eb17dc67a4dd18892150a66fc1e9002e00840f681672a9205aa4b2c6c719bd01be0378639001e37349db85a522ba0084097864b0ee2005c03881e71cc238ac8ea8e6f0a4225924c7c98f1ccd01be32086390d523734007801700de37426e6c00f002e01cc6e68dd183d2079ca8d4dcda772190431c86a89b93190431c81e9001e005c0f380730d52546a6e2c5ab1a6d3706265921c9b7f182c9ae4cbd8bea143465e953a9b7b0fd449c4db385e6448a6d8c7ab138136ae2fa85a50c41247e303813b1ae1244e4898093123d34ce2c88cb092df0dcc1be896e964f082c7cb4967801e00840f681e7067a0cec3b6812a8db73f9430c8fe28667029c7834107929e0ccc36d81e9001e07b40f3801d05a625a405380ab035217fc577896707fa0f9461683652222041ca6c8d3295df2bbc6d84967801e07a400b81ed03ce0ba420191c512ce36ac7d34967801e007405381e9002e079c0f88dab03d2003c0f5801703ce0074699950d1cbe2c9c98388af031a3f8c3148fe50c32259a4b4c1e903ce3c0478182291e0d0cce36d86410c7207a4007801703ce25a46508f011e06327c1698db3045636f41778f111c0e4b4494192e10e663c2c7848f0d06663c4a4b4c01703ce25a46e08e5892d3003c00e80a71b7e0fa40f889689b830e3c4574dbf801e0074053838d015617fc0d486410c72005c32581ed21ae0b4c6d982e90806323c6348191115d36b679a825d1e852a4e12d8fb304ae3f6212dc25d04b63e9236dcdad129e0b4c6d9894f0c8e18e40f481e715263e9ca86825d1fd21ccc36d4a939b7e0e2c1778a93001e005c0394dbf801e005c0378dbf07fa104c6348c67222136fe007801700de0bbc549c1e903ce546c72c8733152536f61fe8db5882644426d9c00f002e01cc72e4db183d2079c6d7cfa71f76089c7e64dad801e005c0f381e91b5701cca6c4aef83d2079c5778fb8944f3834b4b8e011c4927ee0498091155127ce51389f30d7e27ea6d4ce4f1c6e05cc7574da78056287a6d2c6c91d71368600980090151367eaac90fa9b37325442b94a8994f18142f38593194d365e08f90ec9b270bec1c3833e9b234d743b84d8f8bd620f20dac5f101fa06d421987f30fe221cc441849b0b7214926c6c40723d135ce2038d7299eb182c67a4d7f87ca17e49a38d7f21ad36263098d87a1de533c5df4d838a2a05642bb4d7f96a635243814311862258026bdc08f2a8a50926bcc24b013203049f44c77872a06722a2c54518ee15026b9c60d23d200440ed4d7187ea35beaad81d29adb17e49b645278c121f820dbc527036d32462f681031921200609d88009acf) (ReplayFast.packedGroup 6 0x4c02071c45f00ea166c3bb857101a6151c0218cbb022656bc9ce912481a71da43b683bf2669033e3078481198621ec26e40cd8a1a166c30781a90bfa00c44d492f109b2150c24385731bb2226a04bd13d0c1e02dc03b859b012e478c8f891870f12265204bc60f012e02de286859b244637649bc409780ea32ec06080770b36025c0089187132a1e3c8178546812f044c1cc899480eb44f4379850d0b36183c0f38021002e07ac00781e90c72191cab58ce1056a0eac1dc83bb07de0ffc661807500e6025c0b291f10aea135c90885fd2b0209fca6f88eb0dc2096204bc1e72952251c31c800f03d6005c0f380730892373cac0827f29be23ac47688e92cae23d203accc30c72003c0f581e70a1a166c30784cf0992521422485dd0bfa56044c7827f11e2244c4a14057936e5914012404d8a1a4634a1f8cd8806317f44d4953a805f044c65d4029a4465a2200fc1e7004a09444d192fb22d9000e0148ffb0006405c00f846908ea400c738901100623f74017963b12c100c6001901700523fec00f8e7108d2400c02f8475009a4042016c7df03b5007e7388003202e015c7db82371fda00b400f8fcb0006405c02b8fb7046e3fb43168f6b0062400c33f80291ff62134427918908b645d47c94057803e39ec7e5404d846a08e401c8fb6806300c47ee804d003e0332026c003202e00e41484031803e3f2c46c854d0d3a52ac02e81e900523fec00190170caa02dc931922319463d141a394a5005e40440188f6b00ae00e47db82371fda44bc7c9804d0285015e02e81e9249600940aa805386024ffa018c037117600940748576805f02dc65194a50542488c46c805d03d2000c80b856723fa3fb44a58301004a00e4712402da3fa404200fc01f1f6e000c80b82311fda08bc7ee80291ff658ec8fe9003005a404200fc0030456405a001ce7100063dac00f819100ed007e018802f1f6d000e0018fcb00623edc00f82291fd9007e00f80311f6e00a47fd87932022147407880031f96089c7ee878f203a151c18d8bb10f4a0e4c80c8bff0e661eac614403180a640443c98e7100a640448f38f9300ae3dac07180291ff600c400f8fed02e6165c20e40579ce2014c808819300ed014e2bf80031f9639c402990030d1236c4184801f00523fec02b805b1f2612ec2bc845b10b61f749148f6b26263fb41b5834d17c5015eb1c8e7080a736c499f866903ce47bc34786a9289a0efa00fce7100523fec00f901108ce400c029963b1f6d014e73880291ff6007c8088467200611c480592811e2a1a3c6529019092e000c7e5822704ba3f7497092d10cca00dc80e84591ed60c6c0fa401f9ce2015c7db8039003e400c02f868f2d4e01d200fc0031f961e4c7f68e7100ae3edc8f38f93069a014c99f8255007219a40148ffb08ca1a24805893f290a406c00f8215101a22f41168fdd0ade32e478a9019092e196437f921680af1e4c017cfed000608a47e540039ce200a47fd80571ed600c43488d531b7a52fc7db80b71e2a000c7a2807b005e402c24980cf01a63f748cb901b051a025c12e8256851b124c33087cd117e30e412bc6dd2031034e7a28f15201600a47fd849304ae32b43e5823310a63fb46e191fd08e24042017c0291ff600c46529019092e09740698fdd195a00bc3e69003117e133444e901a81a700a47fd807725c20e3c3328fed203a0c5429081f4805f09740148ffb092e00c44608cad08ce1f3480888090f1a00bc80e4003816e3c540148ffb1aa636f47db86610d2252fc02b8f6b242a40f47ee901b0006402c2678ca52006406424b8569113a119c45f901110161e3421d901c8007095c0148ffb01a61c3c001900323de01dcad0828d2022065c1198fec851b11c450d4057adba39c2014c029008a39c402b80cda0523f2a02bc029019a405c91590111ce20a34801820900ae1a2445d8f9309760a3c7ee851b0656007c03b819108ba3fb4431834d10210a3e01480cd202e089c7db93131d210a367388d531aaa139480b80cd80520a347f680cd1f6e08ac738862d1f95033633a8db8805300a480b80cd1fda0a361188e711d923f2a066c0cd23fa39c2066ce7120220a3c7db9285200600a480b867f0d06195c0668fdd046e3fb43d9886111721a8c1158fcb232e406c3838ccf20160a3480c47b38052405c33f803b08b649a47c94683807600a480b846f25a2400a147d0110052405c147846f0d050a3e808828f0d0758ec801428f8052405c33f8675019a3f749098f1500763daca428e7b00e63d147e5805b03c61ecc7c9423984720a3a066c029202e0334148c2351f6d03367388e7b0052405c1178fca8053354c6aa80292006139473840298d063f747208f451ed62ca480593151e2a00a4066922d1ce1033698a8f1500f60334333848b095640646ae87c7118624fc148901a96531a0c7ee86671d4239c401d915d1d923f2c1138fb71b622ca43b68eb89d9300ec8144ea19c8213a495a46839d421a0a75cd0190f4a4072750ce710cce463c2d480768d0739047a286671ed6354c6aa90111ce2139401d88a72006406c21180510d063a8498a90291e2a3f2c039802900f6078c02d8f930976038c96b4ea19aaa354c272866724ed3a461168fec851f0a3c7f64e8b808e235c8178cc3265939fe3b687989c8339c428dc059250510763c6901c805b)) (q (ReplayFast.packedGroup 6 0xdcc1c08a6888272acc53080fd1761003e0078d888823003c6a443ed801e34821e1c00f1ae50efe0078d3c86c3003c6c3435b801e35fa031c00f00c500460078010868f003c2a4432b801e315a183c00f1f0d0aae0078d08854f003c1df42a3801e340a150c00f1a010a7e0078cfc8523003c679414b801e052a147c00f19dd0a360078cec84bb003c6724259801e337212bc00f19b5094e0078cd68473003c6684235801e3332119c00f197508be0078cb6817b003c05e422d801e1eba113c00f177d07b60078b2e83d7003c36641e9801e27da0f3c00f0de1070600789c48287003c4df412b801e26da093c00f135d044e007864c804b003c0124107838607141d580218b82076a007c00f15de0082067c5f9274d03360ba8e4681773a04776822b1d25029e1e6896680eb1c04784407186fa595a026c095281e3612017c415108d007626887010ca5005e304859f1abd003e6e4802105ce0b9447e86470c8218e40f4800f0c96007400b8f57020e0134053802f00e2245c7e4891480e3327c03a841112d100be08381e9125624b4487802f1261013647e8dc90042005c32586390c8e0b943208f5707ca01344ac80b9127101360f481e71e6e3cd402682291249005e47e8dc900420b9c083840103560b940f4800f002e079c00e8071014e01d448b8915041634ac888841300e62652038c4010356003c1f2956d2222173c0ed926918d100be047820b1e0500860178021137501be8748de48043008403793831b9100866e680cf017624cc481800f002e00842cf8071130e059ca7940bb819a17e430680bb0c4d033e9db8dc8819b37346e4891b1206003c00b8021276e01c42d2812b2a5e260a05dc5051b9102de1f1939e80eb32846da896880af10bc2ee404d998e332488840318c1a141c313402f8f5a262a014c0970a1a166c30786f3005200bcabe8031009a1cdc353873309c613848c686f50bb6015c67e8bc7089659f202bc1e70c96003c0f48d0f25a226543c78540809b183c2cd804d005202ec8f8917500ea0b8c3ca876d266a546a026c60f005e55f401482e30b361bcc3bb80b700ae013439c40b78c1e00bcabe802905c602ec2cd87850eee01d404b87350dea02dc32680cd0cee110c067951a81a71e143bf850d0b3604948ee8398819f01cc02f917527310336021944903fd02de0f38017001e02da05dc6f3005200bc03a859b0c1e55f4171809701761ddc6ff879f0eda4cd406687350dea275c67e800f1841033639c8cf119b102ee2cd879c80eb025c2cd860f00ea45448b4879c80eb14342cd91f1246615d2018c6f30c1e0eec2ec83c52d2a139ca8982bb0e6e1dfc49e879c805f00a417182e50546031c14f82a7005e00c4007807318d100c62cd8639001e07b40f3850d006201cc6338cc3079211244ca878f0a8e15040e0921b07d9015e67887388063003c0f380b6805f00a4153829f018e030415182e305ca166c04b850d005e1d943b68cfd01a61e8c37a80cd0e660fb4a8d807700e626dc62d800d0076150c18385c9079100be03a8029054e0a7c06380c105460b8c172859b012e00c401786430f4618cc37a8733135e1e543cf80ad0efe02ec02b854713363654a8d4057936e050a017c0c1018e00c403a84cf00520a9c14f82e305ca166c04b850d0c1e00bc3bf91f102b600940218057008a049c2a083ed0b8e17241e4835b06061e6c353864c80af166c2869235015a033a021cd950086151a017c59b005244f406080c700ea133c17186f3012e183c02b91f10eee193408986750a8e010c017934c8227166c8f88113064a0a8c4db816580ee546a0a1d21b0731044e192859b0a8e19b439c4057806214342cd857100ae48d42a380ad1b2a033e3cc91750f2a1a9c399864d289a39647328e071cd6475424a8a0880eb031c06080290546166c89e80970a1a183cb0a857327321dfc02b807519fa19342a38325088619d405bc0732a3501d637995270de9015e4db914a80531bcc04b860f00ea015c286859b056a02dc9118029273102de15a859b0efe100c8f882b722d230641d783c3078a050a04bc50d0b36183c22f8dd880af031c0608075012e26dc2cd860f019e1dfc05b81130b36015c4db81a3007200ec0ce857108521e0c53f41138f0a1e242a392830c6d033e06380c100ea025c4db859b01c61bcc286860f23e215ccad08029099e21ec08980cf02ca062c3a0873f0f1e151c74584b50c8a399ca6f8619146505966cd816507fe068cb1d8daf2b1607ac7d682331fa507ae30c86db1faa08cc7d74165822650341de83af0287094c8cd8c8f19fa1a9c3cd411387760f14a06409780ea14342cd860f012e1dfc8f8857308be044c1ae81430f4633f4afa414382260aac307859b012e1dfc8f8836106ba14342b984cf08be100c06380c100ea033403c8165224a050c6ea4165a3361a9c0b2864d0792174437a41658d4e0efc73f83ec828744943cd91610cd61d941df83ec8227166c28680970efe01dc307857308be01d420186f305660ef41298cfd0eaa26ac3538636812f1bcc30780b7012e0eec1e282b2812f183c05b80750b36143404b84cf00ee58546ec8637194a1a9c37a864c81c717d49d440978de6183c05b80cf01c6025c1ff910d2791038e063913d0a1a166c3078857022647c407185748227478c8a585470eda) (q (ReplayFast.packedGroup 6 0x92326c4612d250016002864d1216164c4cc4701884e109449d897b034e4a5c2d9464d800a19344d686f58b1a2662326cd990c991b8e03e819b20aa00d401246398c2214342fe81a903b243bc6a28143077648f21d9c0bf0765126621084270bc214921d3c41103b50d1ea5b822e800b001449389b5068e269c21689bd11fe13cc2f28421084e109424c8085093621c444187ad131a0f941d389ad0a4a148c07887570ebe25ac1c994fb067d126621689bd093203c4625864c893310b44de88ff09e617942108427084a1b8c24c88711106149431c89ac8dc710b44de85e50842109c35a86bf0d8e270c4a883eb089637e42fe895b135a149443f90e91bca24ec326865385ce580a1a3c005136a249c47f8347085a26f431cc64d074f0f946cc890b074e24ec3088360874f10b44de85e5084e10940d386050b7e200c3d48de50b66270c4ad897b071a563a1a3c9ad074e1d7c4b58653131a10b44de85e50c720d1c4e146838a2a056408792908ca710b43d689bc8c7310b44de8427084a0e4c34f88ff2ada256c49d81a70ab3181494b8de4874f26b421689bd0bca1084213852310fe221487488690f5a26341f288ff068e270c1d382e512b6379449d8d8b0dc6221c19543a791fe10b44de842108464e44485839fac5a26621a3c42d0f5226f2002c927000a194c378842d137a0d1c6258d990c720e7c47f8639134e180c62580850842109c211842509e6126c4368871111620fc4418d1b034e148c09a87570ebe155c454892e873f180c0428421084e108c21288f9133a13cc24d886d111620fc2ac81a7026a0e9a1a3c0f1022a046408b86f1135a190c301840b068e069c1cf4639885a179431c4653800a190c30186531b321a0c37a87ad11dd1bd60d38425084e179441e88a11b321eb430d84f912fd1a0e3298d990c8619143d689348c8b04640e393b10c89194e32186530dea24dc9d887ad0d06261237ac6430ca6180c96693b10f5a0e7e21086f5073e1d7c69a90f31aa11bd64b1892f0d07100411a46538c86069c30185ff0bca194c0a092cd0f5a1a0c1f29345185a25d407883468d0726141cf89628c8b23341d6809b274a0a3c01283ab0b5241540eb4641880e02f40eb453985aa029a1cfc421084e10942f5875f0c810d1e2108427084a1784341400592160e7c09d8005122204fc48c8405266d0016321839f000a04ec09f83470f5a04d449a8971080a4b3a1d3c557126d0d1e09a813b0842108c49d840103ae076c2e08c2d135a0d1c0328fef0a723ff21cfc643000a1bc44938645127655b41b784010846109c3018559111a20bc4d685e50f5217f46ce8653138630b44b5839f074e2fbc078831d03e22542378c6430c9b1eb44c646458c06069c2f286528c8710b44de46398bde267a319c2450b2d0d861f2840106c1155e20080211859001631c8927085a10942f589bd1276180c3d487ad138626341f2840114562fbc4b589512b8207c407f875f1a460012216c6330aae1c1c32286f5124e17e49a48c2d010a03c43788421084e109421646338dea193438045578c6626d432186070f361ebc2ab813b1215155e32286430f36181c3d7814112f60ff409a86f50bda06941c59345075a155c1b447af8dea17b40d286528f371bd4326c5831331190e4cc86f50b0624ec38386450dea10043268cf527e6269c47f896b0122190c9a9935e8c9b1bd4326890a8e0f2664274870723b11c3e09a88788aaf1dcc2ab47078bee269c27788fe8e0318cc4da46458c8a263237acdbf13591bc667a89a68aaf109c21185568d7317e48ec442d8bd2126c21685248c87108421280910be2126a319c59f0c121f8431988ff0de2122c32189270842109435c46f18c1218942fb89a68db743ec2f992a08d9b362c49d4653884e108c32946a389024bc428681af035a19840a98461273119860958025087e150a322c6450d461b342bf86db0b561694482899d0cc24e0c49046db98121a8a366d3b70d471eac3228cf513411a7622489008d331ed499396be87870fac870809921ae027c1e1464593321a64493864511fd1a662fc87ab13864ea42d289ad133215fc47f85e90842109c21284ef0d322194437888109321e94291456f921a076a2abc56f0aad191627786448d33108421184788d27111c22280092d011a0e98185248cff04240a5466b87a20dfc29e8dc68cc3108421386598bda03f434995108caf0beca4846558b865a4a329c56f111a1562326c5f30842109c07e86931ad1192e9d1950e8c8f18342fc86268c8b1084212949d0be21a6231cc607034e109c21285851b1e223431c46438be617bc4904641a6de210231cc427084604ec2ac463389d218a22d8c611273114b61c081828a5314a42d8852c8c5b0bec1c4955703824c222edc96d1bad17460c094e501bd172612583ad06020a046fc803f0049165e1fb820b05920a522b7c425084e20f22b4c50121b901d603288d6803b007403a45498c1a0a440ed44ab8956590a2a0c60516390ece30984810bfe08bc2a083bb0766076c00890d68a8306a449485dc8a37024c12282c328f6337a272cda71769138e3d48c3288bb1a34001445b9d6208a473e4129804a04a409780992a7d112e1f581c88577092c15d44438b56152a20ec60b0a02490a209c413083a28ec0818a78883b03ec07f8ac8882b) (ReplayFast.packedGroup 6 0x185c6a2462d87ce06ac17d814d080a50b4a4582a30c5923a6a3988c7a4125092461c357072e310a139c26b04e60f22300c357112a180445e48c18b824d82300ca2f118218045178c53188213cc5908add173a024405c88528c030e5c6cc83e527ee4e441da82e70c02230c5cd8c3d17962d74624875f2a9d230e5908b9d188234545b048c1872e28bc2008019145653fcab683ad015a33fc45f8f07109e2f2c1b98bf6917f22fc0498091154d22fe5a7808f15a122f64068c12912b31547c18a2e90ef1afc3608b4e86af0d5c548486b8122214a1abc0af19ea22541ab8a2f015e226c6208b6105aa1b1c0498a2f01c6313443b8c308dcf1b9c462886a915b05ac68380e5222522561ab83d3015e22b4871889b15ba37ec2bf85a5189a0e0c65847638ec6231c44a48b98f424592456c357145e02bc3d58c4118aa22b456e8c31036a038c62648ad87d63104517850501c61a646268c3100ee10cc1e1c4ef1d7500ce2fc83c2800b00140194101800a0402108c005042121ae002886a912f001444b462f800a18ba44ac00511291eee00287ba91530934148489d87d6190a44dc7ab18a90d5e1ab8a9089a3024406d435786ae134460b48858daa52f243fd25d02cd1ef603a874089a302bc67a84d08dc333e49d9915289a313440578add0f7a0b945178879015a182c28286f30e821cfc03b86a7144e1b8403a90d290f30b941ff824b08461414379874110e31a94a0647bd988228bca7b80910fda1fcc87488210f7a21c443c842316c2218c5c380e3036a2e4a211c3e3084521e65fc8b9d07f249ca438c0e3162e06d458647bd8c1a10045158bef26ba02b409688711df113463de8add09a2310462a8a2f29ee1fcc43987ed21d202442f986bf10f62c842db85b317f20e3488b86df2a8d13460578a2f0c1a1c0c5a98a2b26ba4dac2688091011e2d3a3deca2f15ba21e462080910f7a2c8243dc6bf29dd21e65178add015e18343818b5314564d7426880911881134609684d10dbe02b47898ef901f6255a268c3e326f637dc45691ad1c0d007600e84d090e303ec07e8bc290db17ac3af960090cb1a9c8ae48638586091466f48618ece1dac12941b5812213bc2c881b490b70fe409c80fd2d79214e86d8cfa86af02bc1ab8c17270602bc67a80af10a60ffc0579367269200f42fc936b270a4f3400d88598b4a23ca429c853145d1ef662a8c4109ea1ef2429d349010a2c842fc91d909d21ef662a8b9d18820b3c2f786bf01b519f6218852881b702e406d87d10fa643a4437937328e518ce1f4864286af02bc1ad8c16848f17cc6e340af815e314a007c3eb001d080e1718996828f12240a340af815e20320f9c2f3272902be0578c52827b0f7c09bc08f0586091463140af815e44f431940af8c662a44404885307c628bc101840105ce194c20b95cf06de00142f289b1173a2b745e68bf9034a0f7ca1c80fb05920fdc10582f30fda1fcc3f893552b2220e441a8819106204f409b81f3048e09241ab823f06421ef433e80ae90a728bc101885307ca4decae08b9d16c22f345fc81f10416396495d8fa290a728bc427c203173a2b745b08bcd05860f7c8c18841811e09146324203840613e46184203872655b42008add040620bc404420396c2080c8c1483fa9a64e52417c2e70d0918ce6298633101920461648b7a901b1eb460b463398a628bc3198b2110122a442a8936b05ca18145b08add23061fb487485b32bc62fe2319c809145e2c844068633057a0b9c5ce8b611bca02e468a87ff18821f5c881912c8c6728bc5908633101b20341738b21057a2e7456e8b6101725372406ca91164217945ce8add1bca1fec3ec8dc727022f32404c7a918a9200e3af94868c672e7451786330c0a279c62084f30e0118ce1f28b9d145e37943ff88270172573c5b0863317f11c0605c83fb059234c237ac20b06a91bc69f8915f00ce287236dc0232d360aa2366c4071b1a076c0a280bc8c8717e49a390d7007a1526202854900fa47a22e4c1eb0b910086a5b90f927ca045c2e18099051e00841da80ef029511561c9845486b30d642d940318bee00c230bc09b051d16feaec88a08ab301d439c44999b2a4f12021c1ff266a010a213d5b50e751096170839310b1108e17395ce81c71694071439f8ce21112002c0050c86179c37887a913861094485839f072625ac6e380fb0fe21b6c3f386170a590e7e3788643093226b43d489c3084a242c2118401073e25441f182e7082d108e00286430bce24ec30286db0e0203c407d896b08431db4630439f91fe1bc432187a91386109448580050842108c8c187f310d20e7a212c0050c86179c0d28427084a0e5c47f855912a2460c3f6883f0c06181436689b48ab3001432185e7034a109c2128019222e24ec2ac895a8933190c3d489c30a321bc400285e7034a109c212849912d60f841c9869f12b61bd42df880329fe23fc6f2893a8deb190c30294ff127512664d686430dea12623efc29f0f2e1a9cad681128933190c002959902061fc444184988fbb1dec3bb81128f9b1dfc01147cb87c6573a36dc005034a109c21286da8f8f1674351c5fb0d4516c605c8632874f100430883a7116d089e0de81230c72104411380650b611ece37980f28f5f04e49a1442d8c22050c0ef4005885a26f400289268f371184383c09b0142)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x186c5c080292ce904a60d489bf02520d640fc8d6b0dad0d662d1860f0efe359c0aa838f18b609a44a5845f0f321a9c8bd82a683f31eb45d68c110ebe04a42d183eb0c1e302c2f180d309e626fc5ef82f303f235e417186f306e60d6404f890b1266109a1acc2e304960f646fc827f0d6a07bc1a3d11f2c0107e63d68b09283a2e046f290e9113e59d430d41298f5a034c58483eb175a183ca0e8a77139646c42cd85fd1ad6435c094899d0ee61dfc1ac8bde82cb0bcc07d95fa81a7034c3d68c0b09e626fc8a483470cae26fc384944d0f5a302c29f8c110b36266c63d86a703f20592384c3950b46268229fcac514ee06d46014347937e1eb406983470b361434a1e8bad2292302c4bf965b158a2f7c3f987f10fb221cc41888a10a7e29dc3848773107d14fe17983d90bca03ec1ba83210f4a127c2db861b0b26300a1a3d149175a2b144e5833318222f7c179837322450c1607f858f0a7e186a069c7ad137e0d1c4088d6b01a6266c3bb919b060a0ed445e40d38b361a9c3b4879501a61e7a4e5cc1118162eb453b8c030ebe272a408cc1118162eb43af89d1102229da4e8cc031397163c07f8433138b14a444487eb0a59270e23a8eba9137164c688434791360494a2683e7013e04840e589c51386117c1a38e22938b1bbc4e1c92d123526fe3d687a9183926f6286859b255926ee562965b19f526de5ec8bd708662f52442c2e3110926d63a0873f0d4a07aa4d8c3e7220126be4b68232935b170c8d249a784a6117c4c149a1935251344d389a093531dac353879e934f1dec15349a18f321e743b586a5054d267e353899a925b11143388d048edf1dbc496499d8a1a15cc03491f09337025c15349998a1a166ca1e49978b36586c3eec59b0ef61f724c7c43f131b028c25e498b98222eb4acc8ac4930f4cb414149858ee21e524c1c4810a0613724bfcc0b175a257c562483f98162eb45628bdf1702257c1798373107d25ee0518dec92e3057c4b841498292054c48589a32bd9256e30a895a92eb398473184691cd125c6117809c92db06b4aae496b807601140cd4969875609fa495c3711b6507ee0fd8676813b24ac04e802492cf272c4ee89d101f6281a4b1c3eb004a105c08a81ca92b714244ad49619252070a4adc4f7200925661f590d692af48342be48bd917a08e232bc3890cad25464ea858f14591b5e36b8dce9297170c97e46d7a75a51d2367c6d70d9e044a495c92b0049251e3c4857892870b641648b80809301dc024432980020ca249eced91a5a3aea494c099125124ee117851509b25a4a49cc4f909e6308a49bc45f0ef615e249ac5930b1e30aa499c6d3051a15dc28981eb0ee21a943ca49318a2615da497c001050d1f76286829f0fba24b621e8ef29257268c6b14929813e050a493c5c5010524962898754924358bcb49490b82a6242a20bc099082d246e0f582a70d4e5a1248cc4611a5d245e4828024922b092c171827e91371844341834704ba226c489c3b7299e268a488c50d0bf63252487c4610af1242e0a4802492131ea45924905829204240ce490385ce4e0247cd4b711f123f64d183c891f3045c97b93e5013200940a985a318ed238e3d48a3491871ea454b48bd845e057c0a189a3028d226e0a38142868f1a0c1a348778f5a285a408c8f102951d962d188f12856053c6978d8323be01942e1802500fa112a0a5d429076a50ac0a780bf029619fc9ff463b802a00240974601aa9a379202ac03700a914fe8b9852c89a314a4a6194b8898300542314257890245ec12b44b18bc61634219861b19561272187c81d079a0fcc122830f2c09105e04f802486af024c3618264851f1d3c076851683d30e2497f41458702060205ec1e9057a0d5c9c881e9057a02f420b889b06ae16ac30585050de64ea4692874100ea46ca05ec35703d24fd40f48a2f05b222f2016c40704960fac478802d0c8202f41478e1d21dd00b60a281090059105e0f48a2f05b228bc40881e8854b10049fb41b987ae06e20f4c35711f2134447788c311f2134447e84170c0221dc2fb83ff03620d5c2d593cf072e4e449cf862527e60eb41d785cb0b9a22fc99a84c12d1e12c495381a1034603946a5816f0ed21d940f4863b09061aa4152952489831d5c1ef85f306ae240c29f8543098203c435a88e30f4d14fe21f853f25cd240ea0a84c121e64a1c47fc03b034522fe3cc87bf0f3d21de47c84d107fe02dc1ab460191f2134447e81b106ae28bc1cb9117015a22fc36f8f1310ee1802461d13d09a3134420b8dc506ad134620b83570b564edc47c841706ae4f3c27488fd145e230c62a85f3173a310459086bf09a123f620b8357270e2b7247cc89b082e4ee41ab489b9136305a47ac5ef0d7e036e27a80da823b04740ce48f38c82172c0849020882f314c3d6841691e30facadd48958e0e44b2077c0990b86052c14780ee882f0d5c20b88bd112a23be1729390912f0e5cac747bb8f76225a300cc3f0d8e2d7a20bc601112a22f420b8c52909f023c632441786ae0e5c517884f082e23bc5ce8b2116c2231c6f248ef973a0e5c20b8add07ca4fdc9bd92cd16422d845fc83ef179a069c6f283dd048a57fa20bc3e30daa0b9c20b8c31173a2c841db84f912120a12476c21f11d718f431887712a31213e1cb8a2f003255b442746178c264ec42ff83b324fe) (ReplayFast.packedGroup 6 0x4cc195879300f20b9c1e28509090213a43078077057a1e1c2cd87531186116c1dc84e688b71e4c22f85d0878b001c2d180d306561e4c03c807705ce115c27c8e648657034c1f1937b000e168c19580770a6e535a1dcc0b301ba1f4c3ec87a918a235a4570432b8656001c2d180d300ee0e34a3286368657001c2d180d300ee1e441c694652a3609dca3641f58bb640ac828822b2115001e069800700f2034c0fa83e3000e0cac35386a50f121e3c1538925076a106a1a6d5b305090cae069839700ee0f8c00395cf18f618da0fac0d3000e07d403c41f9a0e2422c118905083eb07d4069839707c6001c20d83b9077607e2127d5152c8e4e820fcc6150a12330c47d41f583ea183c06983e3000e573c63d839700ee07e41e2850d012e093c69f8a18849f1e84367872283f313f427c8b8b29da2f9a0fac0d3072e001c09981f901a60f8c00392ae8147395c7d6400781a60b9c003832b01461434135866e8147028c003832b0c1e034c17382550c2a09ac3cc866f049e19942e185d50bae144c284893f0d521dc4245893708be1a441848dc12c8e532c384915d292a09dc22b834d08b616344aa822903ea3a2222bc61509c630d21a6ca3108b509ae3bd87b0849f1e6433786650ba61aa422f868b0f710786a868149829208c4a6641499f6208a47e2404b80765a8a003c0d306561e743bf8c7b0ef61e7c30782e70c2a2454003829f0f461a8c27b4007922a034c195879d0efe31ec3bd80a305ce23e4a6b94cb000e158c96a87a30df1001e06992710f3a1dec367826b09161dfc63d860f05ce0f8c2a686151266001c96e91c10df2088c12789b122ba01cc0a4804b03c23e8c1189043207e3e5481b8467069a138c5f341e1846e08a482f905920ca119c22b91f91b75001e3bf8c7b0ef6153423084cd250215c403992831aca00dc089864f000e07848128f6d204e408c23a934083c308c47b78f4d2092410c48b9036800f078411b82291e3a3d4c83290591f323dcc03d8006926749c43ce877b0d9e09ac3bf8c7b2a19245e149851d173109ae13582752c764cb401c94951ac6242cb4948f981a60cac3ce877f18f60b9c30a84f78a1213dc47c491586561e743bf8c7b00ee535a195c0d3072e0b9c03b88fb065631a46338cc2921f1ea462843c580ee230c49a8ed681471844069840103b6056445b822f1b1606ac17383e311f60cac05183c491f701dc46189351ccd07e630a850909ee07e47e994e32a2a58c247cd0071fc608c47e048bd9c56397c0bc8e6690a318c4959453f8bae14fa41fc635102318f435447f98496542c039803929891f0e98585788af731ac80785211fe5158e30786a325aa47448e0856300be15ec1f6898d00e51746657899481cf06b407345b58ed237420fcd64b22f23684457413381a607e4173938103f2034c173813300f114de89d93f12756457ca029248894718143fc8de4844749c44a6413383f2279c06982e72722108c0d480770266166c2fe80291ad631ec111881109460b245c685930f85128e04b859b0c1e3a7463a92f1098a131cb0a885103d61e2439d422380522a0452d82c9044613e474e42238b36183c63a92f1098a58544cf96128267034c0fc82e7272201dc1b789e70c1e108c32981a907c614dc12583ff0de614fc2518223281a031c90592230d2218c46ec857d0e8204cc222857f026a478c8a684e9273a0f2448a887d010a2a042e8894919191506a8288fb0a8114de06981f905ce4e4403b842328ca14dc3c986368a833774739453781a607e4211946505ce4e4403b89e70ca60f8c2da853710221504713809f1d3e1f0eb4195af2ca516d630785b48a6f108ca3282e70f86186429b47c39c4e3a7cb4195b12ca514de29b82c9107e02143e18a430b1a291241fc2e72c8115062c785930a822e143808b0a902313cc27c8b8329da2f822dacb1f12663d04aed8461128d14de52b858d14a907e687181f911f20caa22dc45b1d1d07e687181f8884f0f8c2da43c59986025c3d083c500021b3c14341f981a607e49c8832b8c2a142445e41f98c2a142406982e11022027c04c832b03f246ec02c883e83f3034c17083e326f620144088275121e07e42d18077132907e640880d30132027c19582e10a6e22f46cc89090172109c0fc490f81a60e5c45ec4f706b1204606982e107c620440e48c4b0bfa22f4ab684f72996399245ec0d3072e015441fc4f71cc919be3cc879d0cca19ba408c0d307c60724625963d028e17f492c8055006e11842d18397122d1d4e8e085630ee24ccc3cb4709a3760184487466f8c1e1e742b9845f0d5116d612582e1222e09fc2da8db8825f520cb23812e8b6b0a14337827e82c7085c0b192208a7f17543a983c88107009420b8082828f09340a3442792b616343d48b8a83f31ea45cb40d381a621da094c5e70b1a32fa069c9bf01a6140c4f387ad180613e40fc81290e120d6603b8e64825304a45d641f9980613e428181f9005250745848b811286325a0fcc1ab1a82330a094cac50be6262c60896750fb21d7c64888a10b6a186a069c7ad01a6302c2f184f3137e04a438481f913762c2429f87ed182243a40148de5170107e60d48125283a2c2453b8c110b1e186c44f90e91bca16cc5c0822d17bd04a63d680d31816178c27989bf025250744bf8b090fda1f6487488a11bca)) (q (ReplayFast.packedGroup 6 0x88611089dd044224240b28221000e1a7c57689eb09e6288457b42218c2a088420f82210fca059451d87ad012613cc30289f70d8e12c46014a438f5a2b1251dc00704831eb45a1422184821f942798605000e18fc1108de70c0a1f4487485b314631ea45fe4221800e18fc04984f30bc6578c15e822108ad18fe30a863e8483059417287e5000e1544af183ff0d0a02b420d8079075e0dbc4c68f0505a62cdc59d82412d312886363826684830bcc12087ec8fcb21dc471816507fe0b9434295e302ca00a43f24a198806468a013c001004d27de0148c1093bb1eb458440638712018a4d0c60513ed267637993ee9337227c45090e90fb216cc4d049899b8e361459b48fd913e228487487d90b66371c5d348fb87fe2fba391c3f7041657f20b2c1650e462e42475c7a917411c8e0b28a5b11f6001c5018939165a024c36388eb155e1c8c5799603057a23f45c6472391f6059452d88eb155e0f945018007165a024c49c85e30c0a26245b983f90e4526262f195cf057a08845c648eb82ca001c59686c71406024c49c85e329ee1fcc3ec88731142127c5c685b70b26186a391c13911362e322edcd8509d65b12133c09305a6379ca3c826282cb179400388fb02ca2a145aa83dd048a24e41338b150c22176c56a943106c22fc451589dd18760fdc2dd8bc08bb7059449c8a29000e2d54161941f011e545a133ca2913ba128a0b2c00711f618540b285db11c60ef4484861104ce18fa351c2450d8e253231fc97f16c90ef668a87a916c9059600388fb0e4624e40b28a4914a2275430882679336146a0b2c8fb0e4624e4475816504ce0ef404982c3127223ec363851b11fa02cc45b8b0e877b091447d89e113d6283cab683dd0c220fdc1c98361141624d42dd8a2c84cf001c5768aa90c220d84515863f16b62cdc07f875f0d4614b20b2c8fb0e4624e447580070362263467d87f31042059443183db048a06944f58a0f0d8e10041fb8a1904ce0af43428a0a82cb001c4fe816516b606d45a5416591f61c8c0038aed080224e44758b3b0362263467d87d911421fc441887f310e60594b45894882cb16dc24f87a5077a059459b48eb800e50c44f58aed10c651e46f34723800e1c8c5288d1513a91c8e003893911f61814475892d07f61c8c4c485b302721fec688858f133a04945168d150c7d2676003968b07f6069c68a95c3141526265078d1516751c8e1c6877f07fa001c30288eb125a1c8c49a83fb0c0a069c2518d110c3627f409a88a1048a0f744c483688e470f94ae7838d0efe001c286859b18fe17f4391879d133a01dc39b80a2925b2aa468a89e091d706c44c68cfb0fda43a4a39860f2d4224b44754a1b8f52311a22ad4391ad243ec5e08c3b01e2115250ccd85012a5512133c3dd0d8e361404a87ed0fe61fdc41c882104cd28266b490fb1a522c72503c3df2d7a33ec0788085067e577414249f78b1e32a23fac1a50fea507a44dc4eb113527be011812c933b36549a685428443164c110960a877b025c2cd944d07c20e4c3b686851352512c3cf825302260ef439986b291d70ff43bf838d26f60eb41f0836706d223aca2b492d8b360ff43bf838d26f61e744ce83ad22ce0d9a48dd44d125a26d4377891a93bb164c61149d79352094a4e8c0931531272e1b483ad083126c61b78180934744ec490405382c2014c11c4935926a2a042c68a8a9287328c4a149a1957a361459d499f950210cc54545db89e6176a4cdc0b32a6926364fd89e1012a27f249cc9392cc9020e4d18082835b06b4b06435785ae0d5a43dc5ef10f519fe08a867e92ab18244aa47538ea631ea19bc1a92c1d05961eb816486530cdc194498b8f42380220fc9bf083d25fe37d8f8292b7001c05e495780b222ba1dfc403077d10ee32e843a92ab169465e49518bea344a4a6c3db1af5018e1f380629293179c30d494787e62e424a1c60f12ad23ee47d8876926702544f7492781fa2ea248bc14303b516ee3af837505e603fc2dd491587d204840e148fd8b26582c437c5e30fa61f5c43788a5093e16dc30d48fb8f5a001c3d887ad11f62e04605809311fa1f4c40e886291fb582c60148fb800e2d0a42ec6bf16c91ec6b3b8b808d5f43bc1db89271a89009e125802681a744ec3579692800f034c3d8939310ba01dc2cd80071cce275447cc593144521763d8885d2726034a42ec7b101a60b9c9c080d30f622fbc1fe8401000e1f96b4f895113aa27ac5168a0b1952283a216d3f108591f1e19994d08f63001c47147539946491c1ae85788e47328c2cd8c7b10ba1dfc1c680672ba11be629b860f1946491c1ae857c8c6f01dc31b442d9a8653e421646cf8ea223f2357d13b23691a8e3f287e71102228c9df861a8cdf1e8cab4464f90ae35dc14045db946a13c4514421f843e4eac348873a8ba3128cb5a8d108b931f9c51043038d5e1a2c39286f8804f085c181802707910c0e18182190b91158e09581a28a13198cad244f78a26129a22dc2c90c0110b66a1925708590f1601d80370a850ee602d805f27310cae30787c680a7056c02941338c1e076c0ac822e800f034c9b580d307c6001c9bd8536800f034c1f1937b01a6001c19586150b461e4c03c8077078a166c173850908b61e1c3c681332d961204307827704ea4cb46f9949509ce15f45158b1e8267185406980070b46) (q (ReplayFast.packedGroup 6 0x24405988528b931afc2f7936b01b627540488a4081b7296c4ea82cf01b516ee0a08f90879f29dc3d58a9683d304ec0f48dc6844304fc09d8afc82cb059455a80ff159d059607d80fd177501be0b28a1b0bca05943d68c0b02c631042c483cf00de194c51593d114422d545e08bf10b922e441ee824507ee16ec61d406f94520f942c48603162a04ec0378bc10d3e2e4449c84a280df28a41108bf12b9e0b940a28b9100de1f8a110c5b30ffa1f9c1104455a97608821e7c7ad08aa05941e78a2b18150f3e1e7816515aa16245e08535a87203ec278c7f10fce14b222ac165162a13c41e781632d4a059460583e10d3e282453487fb0fb22b5422a82e716aa460c51444f182ca2c541e7816515aa04ec2c48a0717810f3e0b18c4102cb1eb40b241fd86fe0f3420741d1879e0fcc6f7416582ca07444df416582ca07440b184f11012180c2c4956d06de178c4b2861b11461f9c0fe44f18f52074457081631012162430185e30a6a238a0b2c1d102c907a607d955882cb058cb5288090b1205944b285e30c3622943eb88e31bce18fa0b2c9650c2a107c0b2890902c6202409d85892d4a178c30d8d1111460fec3f388eb05c21094af18a4482cb24240b188090b125a940f48989133613c457081652ae62d924cdc5e31336186a4c4c9090c2a107c4c48a0987c24dea4c4c589131213c4570813b0b122f4c503c0fb0702367a4c4c5e30c3622843ec8989115107a64848163101204ec2c48615083e5a942f195e903d210944b289090ba2238a0f4c909027616242f181e912cb13cc47148a98f522b8229ac4eb29ed0cee17986f4860b04fc09d8af884cf0afca9e41d18bc6058c19d826703a20c14a178534860b058c1f28a2b26f602f42e4830509e6282c4fe896514590c162c486030bc6186c45088a511021f5c18288a9105e379c50548a99792295c5164305860a2cda44dc1f110df082c7d145c987ca10042fe8bcf26c2341c0eb41d18676099c0e881632d4a178c29ac0bd10ee162412084f30c3622943eb8de683a3058c05e83e52d4a21bc0e88534891b0dec59341d18d3e0f9463f95cf057a074427989eb13fa28b42e48a03034e0f74363850b0ff609146c7881d091a0992437c163017a0f94b52886f0a6b24e42c485e30c36074429a836f2b1d21be1f2838d2b9e563c15e81d109e6282c50189fd0b920f540f882450d8e581c3fd41d18b12178c30d889f114a43a43eb81d11bce17264f596191405074657689fd165a02e40e842678676058c133942f0b91099e0b180bd0c0616244c682670d3e226c67d89e115521b1c279886e9137178c3f987d91042228430d84f313fa280c1ee86c72821099e44d89e115522ae436384f304cd226e2f189890fb2228447d45c98bc60904562880d1b0a16243ec88a1140e186a275c4f32d890cee27585e302c61724a17880d0b120cec4548bad10ee13cc30d88a30fce007c44d48a98b12178c43b84f30c36228445188810fce20bc608800f113723f45ef482f8ebe582219dc16309d617244068589285e2b144dd88770fb213cc450894886530f9c0d5840507120bec9da9463067a522ca34832903820cea2e4c5e30ca6108c20080bd105e180c2c4889b13c22af427985c911f9226e2c4889b09e6283c505832f827e0cba44dc5890c06178c30d8cc111420f7c93d8a0a89d7058cb5285e30c2a13ac05785891136277450483ef07f62e0412582e30de6285c45482b6941304ec2c485e31a22281e2798876913716241f581632d4a178c211889b2b1e0dbc29a88fb9272186a29ac58911461f9c29a88a30fce295244dc1632d4a178c49c84230b12186c44f88a321d21f9c534853591fa2c02275d6a50bc629842c4853505c623ec56289dd027628242758c028a6b29842f1853513ba2e0409d83fb1136300a29ac5892d4a178c29a861b09e6281c4f5432f86ea0cba503c4f3084604ec53487fb0fb2236c4f084eb05ce0f8c2f18a7f105e0e4c1da83b707de281a53fcdc7177128266888cc107f22eb40318bde83d3186c68881e907f22af229ac42307c6227c45090e90fb229a454f8535105e0e4c1da8a0894d316ccb2c8d1694c3178c60b8b2108462fe41fc8139113630c2454c0b309e64a7430d46f587ee1bd2449c251143114d654f8dc715ed0cee4548534801f1014007401f880a0e2417d946907ce06aca4581c12612055c0ae8135112605f407893b506761db468c81f7003e498252bc4f30bc6379c182c30516b5295609d8180948b23f452281fd07022e9a522c8fd16022e9c09d81448deb0dec37a48fd827e0882116c401105d07f60c1818101e204d42ab417f8b1205fa0f4c8a10fb2371c47e8af682cb2ff49078b2480c708b41e3806282c71eb410081651815056e3bf840303520fa41c483bf05f651340f48163240e044c0ad82592aae07f4012833d04a20ca2110c37b030105960b282011435059649c8201150a059417283ff040244e434f8bc105ca179456a8a45162a08840038bf119322d52522cca7184521be4378de6947715c42b3879494430b94b01420182ca44f41004221871a573c1d69490840308041108a4893ef025c14f42018442230c11087e5044227540038a51012613cc302816505ca1a7caf18a6514da0b4c0f883f919a602cc37982b5040201dc73a47e58f5a29da258c2d304c5) (ReplayFast.packedGroup 6 0x2bcc1f0937b000e2cb450185e516e604e46f887fb0fb2460c55781251732163c2e884f9171915664b98c5e89d723f45b944df911e509200fc01f09be28ac5b544df803e0aae3d68b80803f007c26f82ab0f5a2eb41f1962689bf007c50582ab09be1eb400f8bad08020e5c9c894ff166e2ae415e83cb011e179c30990ef0166347a26fc2ab054a007c1f6c7ad17590aae155801f07671854471897f17a50e7630983e5110e0ecca9a42ab803e29142818a0b00ee399408dc4f9177100863098ca30d2e260a00fc01f055626fc3d6801f0042179c0d88a170236001c1f3895b285e273c6088581073a302c27589ba873b18b45ef8503100a082c1ce8c028237008450b85e716861ec41ed8245284a023c3f987d91042228412f81ef2952304408d80bd285e16041f6439d89f23f0208dc39525ee053ca2685a3126e0f7c12089a902260914a12808f0586094c3f98a0710421ad412f86b303de0edc42f811b0471008601082ab88024fca010cac5072a4b3401088771816090412282c3290e1d5c4e0401f94561eb453b806f0f5a007c43b89bf158a17941ce80bd13ce090412283dd1b3a01bc4f387b10b1250bc60884df0a16218415583ed949e186a155c5030bfe0fa445082ab103a220435a8265010a072c9e0917e873b0e741f689be89bf0e741d993de87db513434183598c220fb2155c8a510d2228440e85ff073a184c2408503278a33ac21880850136097c0f782ab018a137c227962d180508b62ff8c2d074e072200fc7ad003e01bc4ea806f118601bc5428a77080208b43428a51057a1a8a00fc01f1456285a00fc01f14ee230c1168a51284a023c3f987d7150202be27c9422803f185400f895b015e0d64a12808f05861fcc3eb8559180613e406f45598cae10041c9842d00ee508c27c94c917d10d66120865708020e4c59d8077085a532200fc5e70a9a007c1ac8a4b048a5094161894d0fe21ad4441855914ae28ac6084a5781fa1e94a0b45598a06184c0d58a3927be15649224359803e140c1168359149f13e46014a4b9456090200fc5890c06179c00f863f284a1f644508a4a803f162430185e70c2a25fc00f87e71146292e30d84f908ad007e47e801f17f91cf62818a392432260c03a873c948b01bc53249d387ce274a51cc6ef0902262c1298a37824e10f4a994a21806a47224e0cdcb2a462702503c24512991de63bc95ac93a70e542d4876d18e64e2c3cf879905fe56524e7c3950b521db4639938b0f321e7c17f86a50f011e6e078829887db140c117879b2432474436883ec8f3717fc3088481045e33ac3cd84de8e570fd439545638b3a158a4e4c5f30cd519862fd86608e774f549a5873a938f4734130467b9f5a4f5468e431182824ebc982429785e6082c9078141275d08f61ec88db0621083e10782970cf608f2115c22b1d0526d64109406933f26d44cf49c3801a00240b7422b9dde08ac74a49b5936a270c76c49b588e211dc75f499fad5e3b5a4cdc045089126260f88aea90eb01a40b3483395d607c457a40cd9d3e03347174529864210cc2c8883310ea14a24b2c2f310f125061c78cfe8ebb0e3c3ae42c5858a4f8a48dcb9f04162fea0dbc5ed05f64b1419e80f10eae06da242c373223507465cf81d117f510fe25e84bf087e1214012430f8fb20c3c0d948299052472a48bc585182921e61bf910703f9128642184a090b3101467f475d82aa531a3acc14f298d1c361e8870c8ab7083410787ba86ab0bec94f4249a27a2c8a108c773026a156a085c10b0236009207bc3df05e603dc3ac83190eba1edc1aa82490421214eade8bd083ef07dc01248098b3e4eda167c07729d9093e35281eb0699090e35381e681b7184448b404d81b62a5402682cf10f22a14211801905ce0f8c9c180e30a0a275452d8a4114da2924a7b80b90fda43a441288052516165c164820b017a090c7a7891b049d0b3e54a82cf01b51ea6306935c859f2a149c180ad059e0b4603b8e06809b2a5406d804d05a21ea453b47f78de626d23d4c7a915091f8e16c945886ef0ddc1be8a5c8f530b8c28280e30f5227544cf82d91f9d0b461688a848da71a9c369874285a30b4453b43c38ebe3242168ca9501b6013452d82d113aa292428282cd07e6191c1e98a41012252743ec8847081e0df41bb8a6514da0ca43ab876b0ece21843fb82a70d6a1a9439c42d194b614144ea82d1148218a4a4e859f0fda569c05e42d193aa0fac1e1404d952a036c0268a8505a2273c52586c70126038c5388a6f293650846624699875e09449b842d194a20b444ea8699148236143f987d7198a2a0234cc9d50d8e44f40498a4907ea098c53283e90787141407186991502267c03b83c284c7098c1be881d18f11ea6b2191710e85013654a80db150a296c53b938314a21b1c0268a408e1b56641be853c83a30fcc1b882f312820742381c7030e1a57c2381cfdb0e3e4052329c53728d51726348868b223916ee6d2966689eb28e4538810314bd036e54a8a85079e036c36f85bb149e1b1c4e9809309ea3c4c9b383e5003600f430582ad10b21f822ddc6bf09ea17e41f2835b14924db49bd8a9102d216ec53644f5815a3c4c167c2cf0126024451b42cf938e02544e440db950a2a5c2f786bf059e4d241ad808526d6036c52442cf8b924dac5248a5b13aa290438182cf09ea)))) (q (q (ReplayFast.packedGroup 6 0x24b62a188cc90032004554481180f21e4c3a14223844620443b8491d97020fdc5ef431185e60dcc188410b870e042a188c3f906211a162f086849207140c51c443f8bf610fa038c3f500e123f61fb894c84e717b4a814021a8fa0082000c00104e520be2f5882e80a71014029480587ea2012065c54d019508b61f2822c91e7179402648c989d62da207ac30901e90806184820080df05c403748c7835624ea451c3970341224e103934d266a10d2446d34b0f3d21862d180bc90bb4b649a594d690ab1814b5d9598901b0e5ca63431f87aa07c41b9831e900b0fec5c0480183e22ae23e6c1530c991da6a4a913e8a8716a408c85fd23ba150c3b4967e8f6351f400f476f8d7e2cf2320c98d14510436320810d0339041e00681150dc6041a38ed0f5029a0e3c3b785c1022a1c740e2476fa1ea05344794747911e06e2329c1f104cd149689e801e891b231c9454355822e0fa40d482fb080612346c9401b872a045c62592cd2812006c1aa91ed2a39130e42e8b54877f0cf4000810a8697274454e8ae486930b4c464410b85f6054408582a1835e224a0adc2a102b60c2407a936b0fc90a860ad830901ea0a841a4806305c626fa1a4c15b0692001c0b482a10692056c4ad89dd00ee53ca150c15b06124dac07a415b8ca6056c037830901ea1a7c3f2415b8ca60c2407a869f0fca194c18480f502b6164c34f85b084a31eb4608415b8ca60a843d6830901ea18541a4869f1b3a130c07889dd02b618140d38c11101a1794285817f07f209445ef888d0f82363c1c483bf1102228c23d834b0a4a186c0f684311239056e0ad87ad0c0a1a7c5ef83f902721b261bd8d6e8543194c18480f50d3e0a843028a43048216c443b848389f2137a150c3490ca60c2407a869f13b909461f481a917be30441c4815b077e100c2418c1704a204ec1508d0b042e1dcc4c846ad953e27aca0f8aec8d470fe45364653861203d44df83e127b516ee3078481135d16c63d68c0289bf137c4a4448385f62864000833c877f0efc3b5876704b226ac09381e7090513f6b3385bb0d92215224cceeb1ca2155476543538b120d4a246d20704b111fe3c6834088b705cc71543538b02161c53c4349861244f407ac20109d6007c1a983e101ea4dec4618a4914da0d243ff882727020b9c4ea85b114a10ef631a86310f010d269078de5139903d61a983e126f603d20f2c76710c225fa07ac01f06a601bc2758201077a240c2a6816907260f8427e8503083220141da80f50eda17ecb398349093103d62468a0f01720fec68b87ff104e1fec0d3806f0916180c59d8bf5048a0f744e085e50a1620040bf80f508b61edc41e80890e8e0794356847e891b04ec24644fd80de0ef42a6816907262c0409f85031602201424643bd92120fec68b87fd0fce162430188e30e0223f427e8bfc86a71eb453b89bf040213ac00f87ad00de27741fd8d170ff61f641a983bd0daa4a8c32943bd8b120fec09d806f0bca34442748d170ffa1f9c3fd87d90c061db432996bd19f603c404283bd185d194e6ce8ac4877b36544d8834086a727741a983fb1822345c3fd87d91ad2290a1a9c9dd07f601bc26180f1182217940bfcd170ffa1f9c3fd888110021dcc2a6861502fe505c1b78757069716b43cc4201817a032e3d880cb077a007c27586a3000e194c10089fd000e1814a3987fb0fb2263467d892c84031a8c003848b04020e442d189a9289a02b41fd8605034e091468a89e1012a36141ed87ed21d207540e980b3026a1f34507883906960d4c12989a31e351a8e2458201000e174454f89eb15da0b0c3514653800e122c2e88200877b032c2758653000e0ef44714653803e2422316ca1b259a22a2065c0cb0ca61ec4275801f0ede001c31685d111d32b543028a2911d22d52316c00707224b342d1862c8edf286c0038605259a238ca39863f0ff61f64a1288a88197194c3d884eb1376058c275801f0ede058c2408503000e0fec30281a707c224d41c9944d12e602cc0ea87fb0fb228b44fe89d5019609141ee89e10f6e17fc17889d70dde218409396630679275e24085030c1e275a4b9d44d0a06183ca4491d112e6094a49ac5e50c0a51cc3ff88270ff61f6405c83fb289a27cc49a886893e7058c24085030c1e001c5408c2b1696032c4e08acd0dca17fc4ebc98319ce117c0938cea93830b0c8e549bb800e0fec30288e3017218fc161845709f234c2329c7b1003e194c58a80070b460e4496689090c5b26a4488944d0c1e140c31682532c8e4c744c1915d08be049c25e46538f6213ac00f865292ff1cfc3a086a5024d194e1c983e114924dec580837b0ca51ec640687b109d6007c45989dd000e21dc68a824091671eb460547b1901a1ec44df84eb0f5a22ca4b9c6a7288e15944d448b38bca1dbc4b98c108edf1204307944d0a1a166c2fd80970ede049c0898253116525ce601858d10d221da4a6c245057e4f4a434c4f90945217e1c495d28f63007c4ee47498a064f12359c9f32aa913ae2758b6a8d2f1604341c1411a2113ae275801f05561a0c9c988ea8d071a0c4b78b988d072cb457986830c0a179450191830fb222845c686858b1a13e430d46838ba22aba316c503072a168ca2689d725a917461f0874889d72dac52d82ab003e2bcc2e88b9d07c24dec2c4860514d21ff43f384ea8ba3) (ReplayFast.packedGroup 6 0x224046855a810f0f9418483971b324e449d8937b2b8223b40438aed052e2cea043c54d132a07840f8873712b9008610f8aaf010e04f405e821f12b605fc6c58a4108020c244008381059200842168abd05e60fdc105823b06460c5c40a432398de4b646ab421f810e04f405e8d8b12b605fc10f8322850b14b430c9422843f362c14287f31042100409b80fb0fe21f9c3f987d707020b24296817b0c3204d4aba80dc826f0f5c09b8a50827b04f4557808703d204f452085890796108c10f43cb827a05fc18488010a0657ac7d684f91599087e22a8abc827b021c0f4817f027a2e3427c8a0714b504f604381e902fe04f417384230daa087c1678a6d17d213e4503413d850a1fc43f387f3104204f452880fb0b1214b20f4c17f06120e5c00c94ff00f20eb41e582bd10b21bc40f48801157a0dcc42e8fa683d307a41848b2d16e625cc1b981f111262e620f4c1e9065f587c59d41e990825092043c17f010e07a44ad832f155e05fc191c2850fe61fc4410883114b62cb407d808f09620c8a197c309065e290454f88010c0a0e0438084e90c3257ac7d78fa723fa3962197c2850fda1fcc3f890e90fae1f9c6f28a4901f60b24296861901be023c57642858bce507ca1c8a5083d30a145798aaf0bce296c2c481e8850b05fc1428a41153e16240a2c13b251655c40a2428582fe0c242f3832f193a0a142118926865f14d4524432b89e250e2142c5e7091a3274528408782fe021c05e895b050a2bcc557860506662cb45b9942507f21fb43ec90e91142074c0ea81350166183ca448b8d0dd61a145cc87dd23e50a16199817f050a2a7c55e81a707f6379417987fb062f58145544285866605fc14283d70bce069418b87ed21d23794576825716010c5ea0f959916b50a161eb85e7034a0ccc1428aed0d5a1bd458042858bf60f5c2f3817f1bca1fec3ec88db03725adc04280f12a761d5c1954087810e2abc04383170bce05fc1f182e717de1b541db8b8d050a022c0428746862f021c18ac17f0bce2cb4a1287d91142022c5c6408782fe021c2f28315153e4a2c874889f062d0c562f28315065e12344b98b1c865f25cc5ad408782fe021c54f928b21d2227c2f2831781162b32043c17f0bce021c18ac3e305ce2fbc36a83b7050a02140dc87ed0fb243a44508de501ef2c3c045c60309f2161c30d408787ae179c0d2817f062a2bb494583fb0ff61ff43ec88db106e06e4b5b80850116021c18b8b3b028203dc195d5410f4d0c5e57685e70c0610f218ac603091a2c3c2c3848284af09149b2417f861221dc0bf894113aa01bc1ce89e1287203ec3f887e704ae02f4511829f145a00846fe8a0e804305841c6802124410a7e0d585fb0cde025c286859b132e0a7c2a2425793aa21dc037839d13c2295c43b806f073a27841978a0f08460e342a685030c2606ac184890327be491406288d72bd600840f0417f940621dcb4f89eb07f6095c50d89d500de23e42ff8503062a17945168ca901fe283c51c817f07fa0e3409a80bd1c1a48843bf89d7207a250a18ac2571436275403785ff03520c5405e860f1316292a18ac2571436275450189eb07f604ec68b87fd0fce23e40a24257940627ac1fd969f13c2179418a82570aee02f44ad831721d220d40e98135127216fc1958a2d0b1a288a2dfc32b0c3616fc516432b8666283c3078a03065647ca2bbca45140627ac3ef8a03062a095c43b85e52d3e108c2bb88fa862f17944f087ed062d15de4f085e511421f6418bc64103710c562f289e113d60fecb4f887713aa327447c943901f602f454187ed141e43a41fe877f071a4dec38781d284af278450189eb07f65a7c43b8397062a186452780bd0666168c3078a0f062e28b4acc88550fda04d4874883503aa02cc1958799129615dc2eb825686571dcc0f943178b460cac04b87a3053e0c5a527c9e1149e295e4b98a2c949f21dc2f289e1140627ac1fd969f087a1f7e14b8a0e887b17ec2d483970902140c1fe8423078e33ac25c8085263a5a3c21e81b90fda43a40e981351c1a094c27087390d1e37a21e3c6cb03da539c3ef4315940627ac1fd969f062a291405e860f1446163451685fb06560f1c3d08a4b9206275a522c58714450c5643b83970902140c2f289e10612186c688889f114204d487487d903aa5adcacc81b9016603c451680850b5217ec8b192791bbe378484f819f0daa081c978831511a9250643b840114060e5ca7f83ad12821bc4b0f8a0e94730e046b74a1b940621dc18493f7072e36641fe8a0f11da587a50cc5fd289d14d62c485349053379405c83fb10511fd612287f4940f16243018cc08deb0914af3424d85020a0c33b824d008212b4054445585e604fc22a44b18f4a12c222ac4550de927ce171911c93a30f341be8de283e70dcc0f949cd879a55e24e0c2e90e8126ee8e9934d038926c65d38df115ed0c8e1ea81f107020c8a4d7c90b2802009241dc2f3048a07c41b9883a8d070fe434141e9870207a2197c589065d26ae15f89aa9127224c7d349ab83e209141fb82f306e64f743d2883a852f0dcc14b42618b0e09824d4c13b134704fc580492794da2924532837314b60a5e1fd82968bb713d44a6892684c3179c2ed41ef83de4cb4ad1826092e716041e1494d81f603fc56043c38a160f0a49dcb812b862f7a49ac5c10391)) (q (ReplayFast.packedGroup 6 0xf940578021118601bc2ff8255011a087a094c021015e230c454812912121004a1c87f10fce03ec2f3802111c60e04296817b0c32162409a80bd12b654e431f80b3069104a60578021118622a4a1c87f10fce1fcc3eb87ed21d203ec4718de511d64dac31f808f050902be01088e3072e02bc1f293f7272255b49a283ff121228c447581290c7e0a5c4ad412984aa0baa057c129227a008405788a8825300844548397188604a2057c02111c60e5c09491170c7e50943f987d7011e02bc22b41458d0a115a094c021121218142f388e311d651cc3fd90e90fb2227ca12863f12b6022c22b40ef81de042433f81290026105a077c8f1046a0ed41f581c301de435a094c613022a042433f822f0d5d021e5508b3c8043021c2d8814b004205141288129035221dc184913d13ba1814342889f114a43a43eb816307d605fc4ad821ba41e06e20bfc24b0de6100c4f982b71172093c10c81eb2bb5058e01086f3010e21dc27c830904821cec0f88cc51f5a140c459414b8042021c0a2825110ee13e418482bd05c609040f8913d13ba181434288a50fae037c66280851166140c33d412990ee13e452181290c0a44f44ee408780420b94043814b02fe02f40b185ff03eb1bcc28182610a2625fa0bfc145010e0084172814b2c060f94ae7817f03ea080c0378a8511e62a2c5248a6d0d4613cc34b41f5810e0084172814b2c060f94ae7854d02d205140bf8021061218541a985ad00ee1bcc39d823d135239420bfc9d5145a27ac4d08a0e8297021c010817f017a052c0b1417f80420ffc5f7817e83d3180c045861b0b0230aa0dcc7ad17bd05160dc81e90fca05140378021040609042fe830900ee07c44dd8e5883d306e40a2802103d2256c1f58a19013235ac10182e3049604642d485fd061216c42a1864f0b0e143c2888547049e258c980958303ea086c0f541e9804207a40dc824103e20c242d48043037216c42c38fae847b01dc52881f105a639d20dcc0210aa205163d68145047a290c2f2887712b606e44428020847b4dac0104145804207a411e8a4310ee0904a1287d9114217940a2423d82fe08f2130c9a50de652f428184810e821ad436887b916ea0c1c26c423d804207a601480bc82ff180c043817f00de2a144ea8a4114a213cc26f8587150105fe010814b85ca0ffc37985030836578c4bf83af0c7a503209bc603145227f41308a22810f23bc010c14b010e00843f2806f026e094407f817f13ce290a0bfc08712b616241954137810e00840a587e500de438c03780211486179409b414b8f5a052c010808712b6180c0bf85e521c6302c279914704a21d7c2c0850b0c3622844408523086616c20a5c021010e256c0bf8a430bca052c0dccc0b12be1f6445081448297021c01085e51486256c4b98251026f021c36a895b004205fc97780850b6204dc0dc40878042021c155414986e22732043c0210482021c01081490fca01bc2ff824502fe0b0c2f2814b13ba07a4128858f01fe1d7c281823d0d6a21b4a5088df010a220c33e917e847b01bc240850301fe163cb288431138907a62f2806f035216c427c85030c26240c4c5921928ee049c059809701ba02f43eb88a50115052e2f282450586069c30288051bca20a43fd90e90dca08f444f86b528ee13a430d85930b6105263d68148820f50ac0a5814f020d0526122817f05860f5401085e50292302c27980931a2a146c3638b09016650b448e954b17bd052601080870292185c58441498bca05fc01081a7100a37943fd90e91276227c19980bd028b022c2d84087804209040108a43048a05fc16183d50bce213ca0f4021810e00840378a5b072e0c240a283e527220b9c9bd95c1165a12145b94145810e00840378a5b02fe05145798aaf0292256c2118b73241e1fec3ec895f172105260438aaf004201bc52d83970bca05fc18480ad165a07c4a0f808f02921fc405e88310666168c5b9831f06e61d5c4468f168293021c18a4137911e022a043c02100de05fc1848087026e0f9400c95c102922a14528809303e23c040b68088829304dc1528086826f021c00c8021010e01bc0bf8145150a29044af9467026d05166c581e90179021e010806f0612021c173895b08464e444934087804201bc1848087028a29441cb93f71b320ff4476832e828b0084037817f028a2a1468a8a48828b021c1f2817f00420c241cb93f71b320ff4ae088ed028a226c5804145834e34541ea89ab17e1021e010817f028a0b0c04380bd02c605fc01081450586021c05e80ad072e0ccc3e3814916020d2c17ac20b06e63c6a0a4cd1511d105165768de50ff61f64b4c88e8810f17941ea8245010e2a7c1a58c65283d021e2468d1515a900860a28087165a0514184802107ca17fc046821f028a07c4184802107ca17fc04683971b324e449d893451f4e23b40a494d90d4e1cdc45392d1290a13820a2d0e30041021e010839d010d02260f88e58810f0c2401083e50bfe02340bf8087017a022457686050e0213e45a5408982fe008410f839727220ccc3e3912d057a0214300961f1601021e0bf802106120f942ff808d010e02242c4821f028a2bb210fc1f1027b01dc72c408da3a64d340e540899492294448381a725160fec05c83d5058609140f885e50ff61ffc414881d0f6e08f4413826705ea0bdc35586c5052a) (q (ReplayFast.packedGroup 6 0x435c0cd85c30c9a01ca036c083032201b2053c8f1004202f40a3890b0056052c3bb877b054e0c943bf83eb0b4606740d0808300be4aec32680a70b8614fc0e482710851052e01080bd083e04562fc938e8057008405e85a307d606a43b2802b29061c2408a844b038602042e3894b02aa061c204814a8057008405e88f10b460fac0a3890b1a5e09a44a590d708c200aa0a6d1bb125e1b3a000c3250f0a576c000867682970f243a68798822b054c0328d2e814f2484397918a81070fac0d48115021200ac2ec86ce8057045408480828043001c010940b0056001c010940b146500869c38020805b18343664021800e2f4403593f9000e01ac037802101ea00b4124800717f614e45b1402d800e03d4037802100d600b45918bfb05b2029a010c00700de01ac2a6871d071e03d4079961d1646181c010820316c60df40f889d1108a43a494480b30a0657ac46a8e768043001c035806f01ea1c74079961d188a00845b182d50d8e024c131414591be20c418f4141800e140c2ff8c0d10da1ad467593c50e720284432413787b217bc3639487074a0d1a035d38700d504a6003802a80d7001c035810d005603d2086c00717a101ae035810d0bf2110a08ed29303b6046e1d59360821b001c5cf800700d604a407a811d021a04dc08d8645189d046e16683f3000e0f645fd8c45189e2d8c1798119023504de086812901ea01ac3af8617059a001caa84129800e01ac1528c1a823b54ac035410d81de01ae03593830219046e12285ef0d8e024ca43886326761d5c41185bd094210d2086c007021a2c8a035c10d00d6045e3d58b24821b4e1c0038b9f00d604341ec837d019504369c380f48217069c1ec82f307524c12035d38700de0f949bd806a814b001c05240f7848a55ba07ac0071465032e16683f321d64a2a061c00701e502be0038a0116562dc416993d6814b07c459c408b8e96145a044c0072b9901be0038c1a80d7001c5198b23173e246c5fd80b90621018e2d4838f029a04740864027890246e2010c3eb035235e437982e30496100c45c89f30432009c0f58280803f0cdc05e401b87ce0e1c150810b05f64b140a881f6800f006c00380210a4a277200dc007137e007c00d84f9000e16c200fc00700420fb40ad801f1b36094404580070036018c00f88b312b6090404985e30c0a186cabb88a480c70224003801f1166178c01083ed0c0a01bc035861b0482227c17190e900c6086a044c007003e22cc2f1802107da006c275820100de128a00fc0070036007c04488850481022600d801f000e00841f6815b00d602f448882510112022e2c685b08113001c01083ed02b6244412885e10c0a137c30d8a43114a0fa42ff81170fae072c042942280d701ac037c0070b0e16c2035c01b000e00841f6815b0c0a137c521835503721794341401f800e00841f6815b0c0a13ac10080cb1bca43a444f801f0482438c4e98a4300d6094200fc00700420fb410084eb02b612344bc94711485006e43b8007803e006c0038a2b1211001e00f806f0036238c0ad800713a61794010842509d6256c487858110d2115a037c01f0036238c0ad86050c7e01bc1ff896f27ee243c4548d4f0fb222840a2406f803e006c471815b00420804275848d1a2a18b2035c5811291007e00d80210765006e037869f01ea4e4c010806f0d3e007c07a808900362bb4035802100de1a7c00f8089153e179410094250fb2228407b4089811201bc035815b07c200841c8958f0196273c2f284eb1bca43a444f820103d224e403782e7084601ac01083e102b60e44ac784eb1bca43a444f82010196273c2f2808b0ffe209c05c86d517d207a4274873f0592082caf2408980d6008403783e102b60e44ac784eb1bca43a444f82010bca022c5a5806b004201bc1f0815b0722563c2758de50ffe209c05c83fb019608040e682550586091424682950412006c4e78adb0b0202242cb8abc81130ff462f8211132101ae037869f01ea01ac9c989fc80d701bc34f80f504aa17444f08201026e0084037869f003e27ac07a82550ba227841ed820107c2032c4e78a2d0a1616042f284eb07f6180c1c985030902022490781d503a6283c0598135036e317c0118d95258601ac0f692590971022628182bf048a28b428585810ff61ffc3fe87d9103a209c3e096ab010a0224507814111fa1c8c68d80b30dca4ad2044c3db03de06da037c021014a299403780890f6202ba044c08900420294532806f039a18140618b370846256c4d8858902762ee43fe90e909f21f9c44f894902fa1e6c55c40c3839a022401080a514ca01bc06184eb05ca578c4d887fb0ffa1f643f3942515720f942ff958f06de046c0fa80bc8237162452a40c38c0a0084044811b0e01029601080a5015e23bc00f40af80422bda052c021014a4e4c59b40a581120734010839704aa029455c83e527ee36649c8889707fa23b415e84eb2b8202e44ca81e10e661804a658dac814b022430280210bce50943f687d921d222846f284eb07fe0b9444b83ad075e1bcc9b480b303aa0fe45d38ccb017a022c5dc40899416008601089bf02520f9401088e3015e230c0378309014a2424b0190e305d6030cae080890c7d0296057802111860e0409488e300de18140a5863f12b60a640528589027603c42138d6f07f623aa0a5c3090252) (ReplayFast.packedGroup 6 0x3ec1c0935121f50e2e17d83bf27690d861bf80ff123d0cee19d820286b70f6c9e5826486770b940444321a68a0e2c1d688588367037c86c81b28587561cacb427ba1b2582a136d36d145d05e677d8f1f02f23cc2116ce491ca205e4714422b931a023c56a421d89861b04774416b8a0e1d0a099c0031a7634342aa80bc817702ec03b8c6681770e5c1ff83b1083102be1ea8245057e07c49e1825e802300441ad80f4802302ec0088d8b045a0134308836128620d6c1f2813301864f2410d835508ae024c36380af14562322057c0ff015d04ceb01835b026502ee1ad80bb2c0604ce17380c28177004420088b70266039405d835b045a05ac1d3861106c20984a188285017e0a2c6c5804d03b628ac10e8311041603fc716416b86b60044308836104c250c4142840103b604d46c5822d009a0f940e1891501e20c441ba82f307b21d7c190882d106a0cea072c037006a312a05dca2b058609141f28011045a22dc9b085c30516362c026861106c21004a67943106b6106cab686f928fe570405d80e5041610241d28803084d03967058e73012607c416540bb818610040b580e70e6a1cdc07280bb0f221e94115416b81860a2c30881db01ce03942b387930f2246cc115827b0f4a02ea073c0e70416396a073c3ed0b220e92072d6330e661e3cb644011817a00849e8962525d603940b583e5073a184c6838011038503969e880bd004210041f280e51bee027c49a81da81cb02f401093d12c4a4bac1f280e701ca00442a1893481cf039c625416ba7a202f4010840107ca37dc4438a1d1182076a008c4012a6a00440ed40e78132100404f80db017a008461685570b820a44a67816b01ce09b4b0140e788020f940d480e72a6a076c07580110792171c61640e788020f942e085cf01ce30b22a1c40129d2105a29fc40505224b3a29ec42300dd14e6333866d0e851136022844c851b0a3449881ea8a6b05e4251452788ea449c426452581e20462003c0072bad146e003891a8a1f001c4c4404d800e0132272c00709c913fe0038a8c89f3001cac544f3800e5872278c00727d513ae00394b489c3001ca8344df800e54a225dc0072a5912c6003930e8947001c44844a1800e25da246c007148d12160038a4c8907001c5004457800e2caa22ac00715e1110e0038a58887b001c5094435800e2892216c00716e110a60038aba884f001c5d24409800e2fb21f6c00717c90f2e0038bda878b001c5fd43b3800e309a1d7c007186d0ea60038a86874b001c5f94371800e30321aac00717290d4e0038c4e8693001c5894347800e2bfa19bc00715e90cbe0038b048657001c4f4431f800e29ca18bc007180d0c560038c008623001c59942cb800e2ef215bc00714c50aae0038bc4854b001c5d542a1800e29aa14dc00715290a660038a3c852f001c53e4285800e2ce2138c00715d509a60038b5084c7001c59f4261800e2d5a128c0071585093e0038ade8493001c5654241800e248a11ec00715a508d60038ab68467001c56b421f800e277a10dc007171d08660038aac8423001c5be4209800e3112101c007173d08060038c3283ef001c50f41f5800e2ed20f7c007171107b60038b4683d3058ca9d41d58b0a32c20e8cda123d9071e2fc90f900d906e63da80450dc106dea7091c2830f1e843d1811282ab0e0c1bd8a0c82970f4429e9510828f0b2c1638a14828b001c56f8bfb17a224ac627414180be118a098c5a90261046e26b8560823317e46fa40c7897613fc00140c1800e28cc036c021017a168c01580c11a6e01b2060c5a3023251d428681c7119a052c1d6809b028e062c9ff86610f0a017c697406d800e01b4063802b167e0f745d593b1004202f42d18107160a069c06180c101062df440280b9048a0ccc5ed82f302360a6c37281408237001c5d58c0d0ebe051459f402b804202f40d4802b0bfa058ca3a40f3804202f4a15811b285100ae0638021017a168c03680f30056001c59f8bab180e303404986c710da2384439949b180103ce0038021017a168c29380f2818f4e1c01080bd0b46041c00380f300da008405e8155276205440608333018e05fe0038b22818f001c0d381d117a103062ff89a5018e03042dd83c1135d055601080bd02aa1434496415580da008405e800702a20b54b0e80cf02aa0534207884711b6056a0aac00701e6055462d41638cde27da0adc00717a23114627875f1b45055616a86a702aa0534207884b0fae001c6228cc5186505562d1877f071e055419984030f3238343b84151800e2d8a0a6c00710a5052e9d8819b2066026c48541478bfa046428688cd0b3a0f1436b8905033a054c3834115800e2cfc0f88baa8107020c003933081df001c41940cf800e585a053c007167e0b4c5094083800e284c4fc82c1140102060038c01143e0b345c4406d804202f408a800700024e4cae64001804202f42d18527000e000401080bd00da03d407982e3051a23c42d18d7901021e24af04081800e008405e890b120a0684119802500be03d43d9892080db008405e800111e235e46e9890b12320092000c0ef000100ae30480ce8003008405e802b0efe10240a5828d0eee1dec47890e307d6071c2d181a9054e01b4a418751010233dc22380008103520c040814c80db008405e802b0efe23c42d183eb028e242c053924700da))))) (q (q (q (ReplayFast.packedGroup 6 0xa3404b899f02220324095803d1d3e3b5c39982e909de493c104403d804e004406d8037010201140628097133e0a3401e8111019204ac024812308e23a74709873305d2493c76d804d092e16441d7412381b6011401b8e608223350c1cc84eb1d623abc2388eaa812f184426790ee8103036c01e8045006e012407a80810b8e0804061811110fa117c04b96b303ad044635286a7030d0206308808121dd041e1cc84eb1901039e1088371062e12cc131408181b6011401b804901e2009c008828d018a184406480e70bfe0134a1881db0ace02044ba879309d6397a040c1f5062a0ecc04083ed16de0f343af896481cf032406d803d006e009c00880f50c2206ac0ed844b0abe132417494de81b7031414680492bf2036a04bc45f099e061c6a386a70f6a25146464049804e166c3088123022208bc2fe82271a89009ea18824f004e08240a580c5004e013407380f5048e1fb40d2837500920f6404b84010c22041c06183b30a1a00a42cd81ef04ae034c17382ce820f024412387f30fae13bc06b92df0539039e2148049074a009c20480f502960f64061802907da10b4164810680930314013804d01ea01242148409036a0fb2024c0c50296009c026875f05e60dd4ac4823d0a520922013c0f50186052c062947d04f601240138443043210b41df835480930a3428180970802184417386d512f60ed2013c097080218440ed8225009209ec281809702960a34062861102b2081c013898323a220ac1178041006a4f142ef84bb025a057c073872d0afe160414b839d0491057e16388110a860fbc1244027840e057c04b814b051a031413d829f097651f40d5913b0ad6159c45780270bbe039a1f7c1031c5d0b1e1d480071c5d039e09683d901cd081e02484bb04f6140ca3e814b051a031467584bd0bbe0b1c1468503009212f41038159018a09ec096814b01ea18444c191d1105608bc220803b04a6537c39691d52c2a1e44a9242c7825a0f6489d8fa90ace039e163875f01ce0a641508485034a20ea073c00701ce38e2163c3a90466098464c83a4809303d404b80c504f60a7c281861103560a8c2898027094e12dc02494890e5201dc5134049851a031404b84010c2202fc0ed812d02864f54024429f8c221e8414f82a38da2269c093429f8b8e10043088ceb0e9201048e490ee84f7140c24086110356330c4c589031306117c51b8186844b0b2407a414b81ea0a340a5829f0596089413d429f851a08d407a80c5056e030c27281b5055600a413dc2c91191089607a947d0185052e146823501ea031415b83df084e139408382cb053e0aac1bd8d32820f33a4048827a812f03d414680c5227a50c404b8235056e232421382a5058e0f7c1f98379081e052c42382ab0fb2527414f82ca812f0314a18828d012e013414c831f054224ac14f83a8812f0314a18913d051a0a8c07a83d9286244f414682470fb2211c04b810703070b341014097818a091c3f887e701f650c489e828d0c2208441e5831506ea52e414e818306e204d42bf850d012e193411283992c3d0ed60ed815912e10b1e46482cd05490a9e07e82aa84af07bc0f6825707d90a8e10c8429073214dcb0f428d825203d2143c441135908fe28e852683f730140488ac0833b093ca4e8208829f0a1c214412b89c210f41638482820f12c40a6840e818b50ac0fd814f0b4606840ce80bf05460314095810720c507ee0a785a303f6252c4a780f51b164f9c1b7838f072a053c30881fb23e6168c4a5894f020e374c12e896b28520fbc2bc942b099e1d4c270841f00de08fc14682a7076a082c464441f871e0864214824904160ed67e18fc108e23ef211fc70d051a0a9c4e883551096082c40c8fc31f8211dc11f42a789ca092438683b2851b10a4213870d07490a1ea4e840883f7168c0a7942b03f64e3c31485c3099e5a4a0fdd42b1b1607ec26784db083e168c0838789072a4f9c6c58287138107ee2d193e70ea60e3c6c580f509c2030c0fd82e90a363ee2143c6110b46053c49b828d285650a41da83ab076e0a1ca1580c5017e04ac831942b28520ed430885a3029e24dc146875903f6133c26d87390d4e1e243c78925054d07eea1483bb285618442d1814f126e0a3469796932c2a1e243c285c3054e231c4b581fa850f066c9ff92b70dc60a1a294c3d90ebe03fc29444b381261b1c25988628b2f3eb4b118e8c8b27170c976437786ee299c52f458f8756527a2c0c581127a34b437b4565840a546a226c5650e4d0d0e99283430cda11322c6c22102722c422c4c38306f62f5a2c3ce2b1cce05d47224581927a3afc2328ecc8aef17147da456187e21f8a2adcbd301fe2b62136c5f9004209b22abc03925cd15163b690ec8a8728fc74f44c3ac86261a1d3c5ab0f3d0d863038c9686bf16141b0434b874e05445b28aa906be0d2c2bf859f0b4a2ba41e18ae686970d7c5718aa901f60c240b8862913c6141c056834b1df23c3c096858b26b22ba21afc30902e2130c2d285f526ba4d6431485cb0a0e02f409d835f068a15148e785b486bf02b45548f8f1dfa162c1af89da89872aa45ad80fb2b321fc43f3852d0afe4eda1d3c1510c1a4d7430683a709862d642c88b4889870c240b8812d0afe2aa407d8d5f015a130c2c88b5a89872d144f880911df10efe3af82f306ea56221d3caa9073b) (ReplayFast.packedGroup 6 0x2de05b82010b564edc6ba42538f5630d207bc505186902de6188201016e2c3c9e79391072e13a407b8c3500422b3451182bd06c22e341ff911727e62d2ca6d8bb881ef4ee410040b7840200442008acd016e2fbc0188b4b1afa4fcc6118c2b11ca2ee205bc401016e30d4511820126fa2fa40088acd1696023c16b80f7227a2e3207bc6c10be60f7c0d283f7048a03dc162835b0eae0c4c17880f117720f841c8833e849316942a342419ab62d2a11ec3f509160f4c2058001017a013468b90e9108a288c1c18de28473141470942338b0e0132115ce5f08b63912113c37b174507f62e6862482070e0c1c082a4800f001c14c82b702060ea2003c007054e08d2040c0810cb500a6094810d044e0dfc1e682d90e5602f401483f503fa21243f3835301fe52e410042278816138406d820306fe0f3439580bd0c1e0fd40fe884b0fae211487480b928e616bc335824f0352080406a80dd010a13a42778209206612042ff943b11ed08969e2932d2d590006a0580008443112472a8446843f06c420990fa84330bec1fe8558829b03d49c980c2829303d40618129049e0a6c10c806f029a13c40a287ef0b5205440a4820305c600bc4e880850122211c10487d90daa43ec14180f10fb61da20a4c24f01ea01bc3f7815101860b340a488470fb233eca4b819c84330e5c47786f12c3e080a103d599223221b20fac429041608620f4c3d307ba098a0ecc1d9054a0f4411a41d9879a0f5c12841cb8596010c18840a5814a109a0a5c203029605420e2c32f054a0944b148370814f0b64053409593f6025413441b584e2004455441ad866e004411a4161812a024c008834882bf0d2c188415b81ea02e4101414b834a0f340a54159825a161a0a7ce5d05863d720a5c08f061d050e094895f0549014641788890fd6014209bc2f309f2448a017c0f5078a093c1e9802f0ac10416082804c82471124223867112a1044e2c6822117d504462fa92ab26b9041e096853126b5041609688bc81f30cdc1c0848c81cf17dc24086fc80a303fc2c2852c80870434089810703e20b546ac806d01ce041c08881f105aa0f5440f8823103a010c40b883110ce210c3e288470466014418e83a11ab501463ad87610bd207c41208093020a03e4290851f049213bca4d84790476126c06c86bd0d12014423e87ba8227039c08381f105aa04da021c81d108e208c86f806d01ce041c0f883d50916095405680930b52010c78b838f0ac2053a088c2d5293a36043f983a31042337a083c06d04a217c4083882321be507a083c255014e04546ac40e781260954094806d01b60f540738115014e09442f8810703761fcc4108d58820f0c644da8d5881cf0df406dc1290219025606d8435012a087a06dc093011e08f2067c25504561902040c2550102276c0478ac6819b380c0ba8e04815702ac34e408793f6021c0478abe8193176c4a68ab08157240402290ec81372f4c07d855a812f1c443828ef0810327ec4ed4053946a1eac50b40498bea4bc201ec5052366476a013d2530c49009689e80c5004e004407a828d0c22026c0268097004a17f4100804900a6136c0ec80c5004a0a3407a80270022026c02685fd040201241f5803d12c1014e01383eb018a170c044803d002218444b080812d2615f43c5877f280a01dc2758e870e5e1c5a012c089012e031404d804d007a009c00880f5051a18440d581e9040201241f580c90396014c2238929013202ac067896d0bba0094289846104a61a9c06640cf8ba61354263808100ee1602055c027007a0fac0e583bb0bb2033a04bc0c50136013401e8027002203d41468611035602ac04b85d5077617641009155019e07a402440cf807a009c30880c9125206b411c40ab851a043404d8209018a026c02680270bfa0804055837f06a603fc21985910ebe1342055c28d004e0044062804d04020a941b8831701fe10cc2c8875f13890286050806e8093039c02480a187e6080a04bc03d004e028406780ab0389012602488c905560b2c25983108093039c04181fd06fe211c04b881d01fe0122055c09b035618442ee848901560104062816d004e00f406d890d02c2013400890ef09b2041c2b988bd04021e244ba4107810608044ba879309d6550a06dc611004e00f42b740ab807a009c055814303960eb41d593ff0471033e01e8959004d033603b8106814300f401385d30a2a028406683eb0192072c11782b9082d033627480f501360a3401380110a1a020c06780dd016658bc2ae856b0199033e3e988db02b60542066c0c5013601340138011010600f423084cf03ae0eac0e588af05d20332050c0270022031404d85150ba600f495f87b9045e15742b580a101930facafb40a1809a020c17480770199026e0448027002218440d584810bfe140c4f3809b0bba032428982a328ed026e01385ff0902022401e86110baa1e848aa809b0142050c0d683588193022437786eb0a06009c2ff84810c2206ac4b685dd0a26049c089828706b1025e07380cf081e211c424881d0fce52e4024c355075e218c130403d807a10140628027002213ac1468399009218ec90f8e5e81035a4c3c3857c807b0804044808101b6011401b80270022184401e961509fa1a94353811304a6121c27390d301921cdc0958542807b031407a80db006e011404080270022)) (q (ReplayFast.packedGroup 6 0x5a2013c609004d033e0678b548403053426d874083ef0b6416e82c916fd07b60d188bd009905d60ba81ed1c89066e0cd823282eb08b475881751c6107ce76b8e3702ea393a0c9c1930045046e4cf80228117136408d852f011507be276802283db05cc0bb8e38803b007462381ed1fb24024390901283db07b438987151fa507b67fa8fd7200e1c6c2488c46839f017cb5341c984aa04a40d8817101f60724715925f1c0d0726ab082c31df103260b880c8837f03ec07e8b30824f13dc09341939d5e5064755414d8b02008a07bc4fd00450396219802281a701dc73b40b78476099c40e8814815f09c41ee824507ca0c249e8834701de570419580af04ce206c6919364815f02148968160812b3d1c5108f16810308d40f883d505164aec0fa8429064626aa02ec33b051601dc0a682eb01ea0734a65805d254e3bdc281809480bb0cec14581cd299601dc0a682eb0e5e0f94072807300be017471181c880bb01dc19d828b029a0bac01080bd01ca01cc02f805b07ca4d1414680f507f61cdc27482bd010a502425780d921ae1f443e981930322209441a85790ee602bc040805c815f0a140f983108103207412283dd052a08a412f405d8676017402c800900ee05340ff80f501723d42011c2530046300a00dd0fd0035008e04080230402034c0578acd016e087c2d280f729ee34dc5d740f78102281205bc0f7004602bc1238acc8103034c5408081015e2b340118d6918550206504820126b208042fa83e10eda0e4c2d2879f0f321a343c082ff0e9e0cf469b9648804703dc011854d016d008e01181ed14562c3a011c20101021fcc43987ed21d202bc0e681bf0b3e008c5f483f90b6604e45118bb9039e16dc05c8b8d1a6e1a7c2128c23186a263443d40238402167c1c6877f0f3a1e6433281ed21ce0aa4011869128ae0b9435441ed81022ee20dfc0d317660f841c9937b15f609a2040c0b701022fa410080af159a1fc43f380d3037e013407d837503da2c3c5a9813502f507b63f880af159a0dd407d87e7027205ea0dfce790401020610080810612167c1c6877f0f3a1e643329359044503de10080d3034d020612b820106121fc444180d301ee02040df80af159a17cc0268a7914f6141c3af82070a1626cc35a852b0afe10c48fb41bf837e08041c6830901a602bc09680f707023d7a040c30901a602bc096820101ee06fc2118017010202b403b8e02837f06fc5f482010fda43a40f780e303d907be5f482f301a602bc5668415224507b61008c1f0062005c585920f184906fe0578acd17d20bcc069848b009a0dd4891825718550656aef940281a706542d593cf27220e5c06987990f3e1cdc54740d381a606542d581ed037e1994354863d270a17046c841bf81a60e5c05781bf222e4cd40f78081015a3c4478382371e0107be67a8194837f065467a8397032a16ac93881ed01a64e44057860b26ba18946c882eb2826170c2e285c70c6219cc1f1937b273e49942c787cd2bbe06fcb6741eda7720652069c195279e14140ca85ab072e22fc05b876b27e628241ff81950b560e5c304936d0b86034c0f6802726161e720f6c78303c2535c19c8556832b02bc56681f7032a460c3f98821011e13941ed93910ca60cea0cac14d03d902be14081f701860a5c0ca85ff185a03c489580850502438c0f684e507ca15449bd81ef17d20dcc17980ae852f094c18a828199ea06561009383186a138c1298c030bf206541d590d7268e0edc9c2801107fe0a6403c82a3053e0a5c14093130e321c447eb42a38df60ac43c98702853f3f6438f87932025065637d85f9270a06a454483e500224d9c9a493cd0836065414c936b26e21a6436f82971a9a486c2d295f885330af40428b8d1846288c47a8b0e852f1afc3608b4484cb17b4335425384a602dc404820084c3190c120c3991cbd05ae36a816a847b0bb401982ee834f33d402640f781e24d9c20940b784c22b3407b80b71b3a2ee205bc20104c22b3407b85a5016e22d458740b7816e2a040d38c0306fe1eac61a80b7150230c4b4e90e9108a0fd41008261159a03dc2d286290a0e288c611823d0481069e05b8a81186204ec303820104c22b342fc8c2d27a203c45f483f906ea2c6207bc261159a02dc5408c31040230ac1328c03034e2ee41af80f6834f30c405b8a8104c22b34615826518060f4c2f5850b0b0a08042fc83e9052e0bec1c48633161e1eac0d386072d3a30d43fd888111b620f423d829901e24b1419f932d0eae1e9c29186b5091e308c28384b8853316141c1891e852f1614100829701ef2c3c3d580f70c8d0a5e5f48379027e080430385251ae1099661880b7150209845668585040217e40088c2d27a22c3c0788be915f6181c1fc86c884c302dc5408c3104c2300c1328bb9072628ac587813b04d10a1e2c280fd2a62543a13dc5a50eda22fa134ca0917d205a47c54265840217cc1ef82470fda1fcc3f890e91042220c4178c2b0f52169458786070276483c0e98c9d17d20e8c5c6838d222e288c5a580e31a6e30d41ab8c2284c302dc5408c310402288c3d58c3504c22ee412387f1110620bc0718c2a84c31eac61a83df04ae30aca8787ed0fe61fc43ec90e91042220c423969d04e62c3c3ab87a504c22fa41948b4b05aa023c13283830746356a130c13f06f2245a12bc0e30401) (q (ReplayFast.packedGroup 6 0x7c07a93cf00ee3b743948eda80bb0d14b47887e80ab3654947827d2265007e0038c090125001e19d8007048a0b9c0a84007803e001c06d809305ce0b9402a952b00ba0b9c0a880db003e0f6419d80d9049d015600f800701b60c2404982e705ca015402e80670a0657aa033c2e70676036c003801f07b20c24172839700ce01ac01780d90101019e95d915f00ce066409881a080d721bc142405d867601ac05e83090bfe30b4084889502a60f9404680af101a168c05c94cb00ba017c7a58fad058a3d2202ac2e500221bc402a81a503ea349a02ac2e702a2004400f80db07b20cec17282bd00aa07d4214837326ca204c11d405580220cec25d82e70126036c18483d906760af400f808f04be206c9b2882321be4d7c1d293890be606ec250881f102e2094003830d1072083c17b831304e21b1435d862f016e083408080b5072e025473b401f85ce036c0f88150800f024c00385ff185a0cec003801100aa123405c80db05ce12140f8824507ca0c2404985ff011a0b9403b8c6d1c4204bc240801f02164f44150405585ce001c1f280db0612024c2ff808d01a6015409e841907fa02941ba8e5e827b03c41f283090bfe02340b040d3827a1ccc03b80f105ce001c1f280db0612024c2ff808d00220cec0b081ad014a0fdc1ba8e770a1e02e43d740a5861202941c080d2835b1b4436581c10a760f1a09ec07701e20b9c00383e501b60c2404985ff011a05841c0813c82c30044184833b06de0e3405783fb01724d0c09c80a51cb104f675a87a51d6e4a1c3a44007800e036c18481f105ce121437d815e800f036c184809305ce001caf5813c81b3023c13394672305001e06d830901260b9c39a80771cb24e2499a934d000e22ac71e40938df60b941738093015a09b44fd80d902c20cec11c81ad062a10042f786c710c6206c411888b1086127c24e85b70b7209fc7978733154a3cb418e82c30416384c79581cf1e5109fe39a87371e66184c012831d0586076c6f580bc847328ac06c41ad82be0c44026839706421bc417a828482c30364173826d012602b40b0850513f606b20b0c50516a6468431440d985ce09b404989fb015a381c17380d902c24cfc963867300ee00741d340d981b20b9c136809313f602b4704823905ca532a11cc0d905ce024c056816124fa14147d6416181b20b9c136809313f602b41468f0125b2381a07cd3cf00ed0366173826d012627ec05680d902c203e2105c077035b0c547094161a772036207cc077062a08e206cc2e7025203bc049833b01720af412794dd02a1024e9c1833b05ca0364026806b017a0ccc136938306760a3406c804d04fe01ac05e82e705ca0e5c3e380930622587c1424093867602e415e809281b34e0c146833b04da0b9415e817101b202e407c801101aa037404284e918962f3c02a812f2c7903e619d82e70fa62074431815081b305c49c1828d067600440d882e7057a06d49e8816101f206b4077834707aa082c05b40938126218c41187c5062a036213fc01103620b9c05781ac84db08249c1850504fe0b9c05680cf04d909fe9e7804c84db05c416841878dda061a0fdc233196106461f083910559006e201801a82231a54b48402f932a4d5c8eb401d872e0cf4017818b032e0ce4088860d2526076c02c92b7290a0eac1db8407007600d417682071a6e0314267827f08c62a9400e4111805e065c088803b032234dc2234191805e062c0cb819112aa4a1405e833f018d044601781910222065c0fd802f03160644136834906961e1405e894b271d0d261a48b02869711642bd426d832e0ce4103805f005e153413643498f562c6a19cc02f0316065c3c4860b0c4a252c8f7834883f707ec01781970c1634dc9ad897c83f70ce40fd818b032e47bc3c48349818e02f219cc1fb005e065c103805f04db118c1b6860b0c7a18c431285f5072a2612103c3491ffe403415c8ff483f70cf40298191005e065c69b8221071e062c19c922300be25541ca8609067a09b4b1d8073006a0d2c2e2894b0f0a1e2431484cf099a461c17682ef0496544c2c786b506aa2b140fd802317a6081c607435587ea1eac5e98c4713a2211c3ec895f15c10d2e9c7802e83f73d9c8068f11087207ea110c03b04410d261a482cb063a3fba1a4cffd05863fca19fc78512a10cf60178197276d0ce630485750b86189219bc5f5086d07f62e281fc865f41ec84182b921150cae83c82cb20e909b601781c704d9051e0fb814713fd0a5e5bc82c9142100be1c7839700de0f1407a836f01120e5414b824f0fde0514017815106470214048959f0411008e3508022863b11d4011431589de008a187c4fb00450bc6239802285ab162c01142cf8b06008a165c46f00450b1e2368022858b11ac01142c388d2008a15cc46700450ade23280228563114c01142ab88a2008a153c4770045079628181e4819f2634067417b870605ea088c5a5022108661c2821885470b8c3fb4143a93a050a085c3f90215032606484f4853f4c9c2614299870e0e2a14bc40b0181051e164814685171c9495c406b851601aa147c56d051d0a56333918e85030f3443c427187ba271a0c3c187192509a62fc9113006e234a12bc667133509561a291ce84a711c40114235acbe511a119c5910045031e0638992845b169430f861d2645087e0088d6d27a2) (ReplayFast.packedGroup 6 0x52345b3407d89c218344f681f70a9a0af436a81ab0e79019e4f681f70daa138428380b700aa00fc09a815d02ae0a1c06c898f087e0a4403e809c80ab0b641648a52807f029c02a8e5f007e0c54046403f812a00fc03f8067009a015416c8c05157e0f7c0fd408d814e02347324095807e0e6404a80a7011a02a4033804d057a191c2fc94df1cca046431183150822044c722407f807e01fc053803f00aa09042d280a7011a02a401f8067009a015415e876d0156383c758955f05aa049405e40ab8b4a17d40468067289202ac31180bc815700fc033804d014e02d2046c03f00ce0134053809502d60e6404685a5015606e205ac2d5057a594c2ca922324021e2403240ab8b4a51243b685f5057a15142868125137a02ac12b832d24de093428280b4811b023403380a7057a04f405a829f035a0b74623408d812a141404641978f3e54ec12b890082d701540538e5e827b141404ac03f00ff0154053807e80cf0154053803f00ce01fe146824080cf140403f80b503ee092c2fb82bd0736029c01f862302d20b6416e8a7500ce391203fc0a7057a141c054807f09b6005c3de407f857a029c03f89ed0a0e02a409e809500aa05ac70784b504021c9420e416b814e02a431e9379057a00fc1cc82ff0ece05ac0a68d950a8105ae3c987890b261d5204ac2bd00fe52f44f6407f814e015401f8241057a141c5db816b0d16029c054803f0da601fc16c819718ce02520cbc017017a0b540538507015201540cc8187027e0b245b641879c921e4c7284095855e061a03fc2d914ed015601f840d14ee025401f819700fe0dbc0d285a50b3e01540dd413d92fe090c09e40558a0e17dc15e860b0902079417e81c113da0154379949928a659cc43841c187ce1b5411241bb807e01fc0d2859f017a103405382bd016a07dc125839b02d20c1472241a5812a103403f85f705ba0dec9d48bdc812b00fc0cb807f06de029c0d280950eda06ec42b834104ae1e7a0ddc04d120206e605e82d51ccd02560d2803f009a16240cb836f014e598404a41ad81ca39820d2c03f00fe065c1b785a52cc201342c48315081a029c16e837b17ba26dc2828eba812b06341bd8094831b08cc0c64199802e00c4659419785b205861bb8a67044d04f610087410a72079a053c03f00ed01fe09784ea807f058415e803f025e4fd4053807f027a141405a81f7028a081c12589530a1224fc15a82b3256e25a209ec12f0a0a029c09793f5007e01fc15e81f7027a0514103418d81ca3af20a2c4cf028904f605a80a7057a1424354868f01a103e618e8e6080ff0af4280850500fe02d40fb866d0496193c1d588512476503203fc2bd19f2141442b8283016900fe09793f5038e029c03f813d235a01040b08505099e00fc6438206807f02dc9fa807f02c204bc0e3813d2a2a0af405684d3099e46b4020803f01f234e4ace810082c304bc0538628827b04bc0538d3681f300d4a42407f825e4fd40e3807f006a01cc6d0805f0ad101fe09793f5038e029c05b82bd1c3e01fc05a81f7015204f40a280d182c2399a054c2bd2c9501fe06882bd0a0a320c6428dfb00fe3aec4ce89e50172038c06c80e505b22dda03fcda100824c9c05480f900fe01220b0ce63057239820a2d223099a0ad209ec24b095a193c6d083ab2a1104c616482d308ad04be9fa82d900dd04ae0368144814f029c1cb80a7057a01e2010c0210179049e5f783e3076e0d32085cec7056e3b52084ced3056e3b7a080ce611cd20b0c73140fd85922aaa053c5ab01fa029c2d48e6f051a0b641b8875f054903f62bf87570b560a3403685a30b5202f416c825106e226cc15240a78b5616a40cb818d016e0a340368861051a029c09582bd02020b6407e41018496100c3fc950b1c1a0eb4039836506d200d401c869b050607ac06140fd838a0f2a07cc60b01f2499c94c40f98c16474494a919880d7496c03540d985b20a5a069c0e51e1102de06993b9016d034e9fa913d03ed02de15e9391227a138205ac2d905ba0b4c5a040af840e011447f40a59c8a1554731409585b22f62046c2d905ba303a040c0951f4a023464d868f0f121e3c74e8ea91d4e094c74c80a5096a1d1432f8663060e1ad45ba868f015e02d404480810e4a135c752860f0d02049c299877522e238bc46885190636232a05ad1a90b2618242539642815f01d45138a2e814b15342a996911c8d023674d809505723a640468b4d008a12ac398878f12a2022204acea30f1e1e94753408d9d3a0b1474d4081944e03d2035c8d906d5019e5ee8139160d019616a8498807b16949d9401f803e03d467a801f01ea14149c182e7015a0194399803d00d628a403b806701023aec24a8ec08103124c24b8eda80cf01dc0338e1309223842035c065003e03d40719170807b1cb400f80f50a0a476c314803d231a168403a406780ee3862032c01f01ea1414033873905ce2a948ed8629007a4634032859f08c5019e00f8a29003e03d428280f905ce007c07a938300d61ca4056850500ce3bb476c84951c2d019e173801f01ea4e0c55480ad0a0a038c9e7806713ea013411980e501fa020424a8e3703723aea040ce151c224c5c701406b8e521b1c035808100cf1ca4372801f01ea14140718067054e0b1c1788ee51d823b3c2cf869281031b1c776406b803e03d428280f880cf)))) (q (q (ReplayFast.packedGroup 6 0x27c4d18b0106f6061a011c0231649027e4d18e52813335b4044408da70e022600f808880fb022401580ef00fa023200dc3e700360a643d182588127545c67d408f8a16161432c408183de06ec51a407180e21d7203fc0f50186376c0194071803a359c2d1846127f61f22031c38d0b4a1ea43b6842101ae1b6c0dc877d1bfe1aa2021c731024d00ae031804300564e42021c50501ea018c0978503051a01b412784e90412050c0489516805700ac17185030a0a03d40498063025e13a4146806d049e082407a815b10d500ae281850501ea024c03180f50056093c146804303960544038820880c7141407a850300c601fc040809305d1020628280f500c601fc09894ac80ff018c28282030a0a03d405c81cd09be01dc281804d051a13a40868381059203743eb884b1cba01fc173806e80c7141407a8503009a018c05b828d049e01dc71581951c0e024410440638aa2141407a8503009a00a403740519cbe1e4c7334013802601ca007c0a9001e020489e805102a20b04101405181ea02040318051009a44f405080010107093c4e480da80a30224a3e800f02a203d4050808100c60a3404c8d5b108e020c04f805081030004040828d054902060078063049e098c18f80f5011e0722007c0f501120204202800f0daa184c473850303b602fc4c78290801f02cc0408999017a018c0268081080a184c007824f016e036c0ed90fb06fe04d405a87f0816714f40444063a8ba018c04089990042093c07a8089064602840318081051a266401081d9011214f404089990042093c67d87d9108e03d4097828d081e0df4086406380c6020414689990042076412780f50166023c0a840b3825e33ec3ec88470fe620842f980a1021a01bc1018151081e0c2c3fa406380c6020204fc14b0219026604e837f0219020604480f50066001caf1403381ea036c019835280a300041274033813200cc040805105350266040803300de44f41e284f101ea0bcc0c18353013a1d7c07f828080670a34086828d01ea01b4019824f01320dc409b83ca813300cc146812b01e900ce1468353021a026414680f500da093c199803301790266a2e8081851a03d40408353021a093cacc87d9108e01bc27989d0810301bc07a806d02fe03d4014809c80670b3c1e1402f803e01e2012c8d901b10006012828d0001005e7428fa52a0a08a474b879301023a7a000c00121c60094017801100ee03d400b817c805f0044060402599ea00060088025005e00042fc80f2805f0094008802b01e90096012828d004a18cc026802f006607040088099007e055472f409983823972019c0250c66191c01781c107d24d1c019811d1ada341a019c11906620c9c19a8121021e36741f493470c1a105c48990e506861414643810100d20972017c09f0a0a191a012c04d004a00bc0198098813f004411e4033838218340088017010a027c2028643113a15248f481db075a06f445a8041016604d42bf80d50faa1f9c0c0836f0065027e1cc81611cbd0266008804d020602641cc80771cbd026602680110206009404c8e5f12ae509c4574099804a0454008809f013259ea04fc011013e59ea08ac025005e101408a8011002e397208ac957006a49a40eb4099813214fa017c115004a004407a802f013e4e0c0e34033a86217e44868011232a191c08093071cb900be07a81c10bf20454012804d002215241cc802f281204748db88ad03ba18e48de90d6805f03d4008803302aa00bc13a8fcc822b013400880f5038204541f5889d04c205861c18160822b00440e240258022009487081c502f600948708011038e04540e141c785de1aca0e1c1c30a0a3f4a0e1d0e1002259ea0bed67b1cb905ee012911321c2047430685f91a8a02cc09a80f1009a004400b88b50afe05f43f487d701ba04562748646804b004407a8017009a040c08a83eb0896070c2e0806f01e244f401280bd014201fc42487e702f604d409f81db080a0f1208ac0112cf6004407a8017009a040c7e68399080a50c405e8613227a076c050813503d204542078849016b1f9c05a41c5a27a27b208ec5f90c1a04720e0c1c100b622ec45791128383183494981db00b20eaca3f411584c6084415f82a5022a3e944dd933525b217f4753875f06e1051e0a382db146902de05b824e837f0b2c15c8e5d1fae48b47e741779dfe3cc40bb8f1e83770c3c18a8c46837316943cf41b587564dd20d2ce6105e239a20ccce3b058e38d20b5c79308fd0576004846282af100c46c9195238904260848ec4827b06fc5544125888a19c4b21897d28d903f673382cb1cc503e673480f91ccd03ee0728ff281c71dfc4c840d998be48dc15440d787121db4afa40b781f6036a05ac2d5030102ae8bd8796811b02347d240a98112007caf140a78bee152a04ec1a705350256197832b05860c74840408da7aa4cd496c94ea80ff0f4c207404384c6010c18b402b825200aa03ec2d30369019e164845480ab03d4164821a80a350c402880bc802f44f416c84e1007e27b444e80fd016e01540fb860d0592005c5bb809129ee1fcc3eb8067017a01f407180d880fb0f7c2028287026a01fc0ef40679a8602cc18a80d6802f13840fb8067002e02f2033c9ed09c200fc44e80fd05920f7c05b80550c1a101403381df00fe01f406c407f87be16140ea83c306de) (ReplayFast.packedGroup 6 0x3ae04d86c10279010601180b700fe02fc03b805500820402060c023016e01fc20c937b080205a2030c0b700fe28ac5048168804701fc03b8079004601fc05b809d045602fc09680bd141258944d48e4480af08ac080805580ce31740604041868a05a41b190f30f2d00f60cc81cf1b5205cc72982c71c9900c605b8055017e055c08880eb00624c9c0e180b5025201840204031817e01fc075812500ae050c0408031097e0d1401e405781d6493408c81d080830104254915d0f9e18d402b41d1802239920abc0bf01d6055c0a1818e839700f48ac81ca831f02d426e418985de0aec176415791321924349880701fe10bc040805509b103ae8d080bf029a159c91b864911b232d421780eb00aa039a075c14d0ace044491b80eb11b232d403496911cca055c03f80110e821ce400f8aa504de09dc13c952505f20f24202818915260e62075c14d0ace5a4431888d901d6063c1a28c710ac9055e64682f118f903ae0a681d503a203ac2b3811102ae520c8c6803283ab05342b3807f10e907460a6856700fe05a2003c0071c95073e7578ead058e3aca0e5c34501520262076c25703d9030604280690182071c0b880ec8393020405093c483370284262923700921ed40cd41c7816a13140d7406f80de039c020915d0c6a18c42608516818302140618649098a02840d7804d018210ba0ccc1991c6d042e0858ee0811f039404741c580fa48b20e1c0b301024c9a0e0c42f035d06f6119865883733b4476182b91dcd06be2ee8067011906467f18fe705e23f7a0b0ce4f1c960bc4729411d9f1222bc006816081db03b408e412b868a461208ec4cf0996435206cc03700ed018e03f80768027004c03140af81660362038c07300e20bbc318868b025602d404680b3088a01c4428807302a2139c0c380d1003a074495b88bf22d60f9c111407380e21a2c318863d072e05440c388bf00e602d409584e7023a321c0e880ae80e701c41cb88bf0d1618c431e839703464ca40d08151016a04ac273811d190e104403940afa56e01ce0c8858f27e501c639b809e80b706bc1444039817201f201bc0b9007200dc04f40398172032c02d805f2d26170c04640378372007405c817100e600dc01c80711ef63de47be81bd063a3dfa038c54d00e23f7c11f8fe480e33f9c0de8fe0807302e400e807300e200e4057922303c206f6347806503621aa2057c0391f5601c4057895304523efa057c01d017202ba0dcc0cb017206e41dc928283734cb49428fab03724a1400e8fe083730a5494282371ffd06d613581b10f85004e00982a70369004e00982c504a642c2009c1b9216d002e005801283771eac60541b9857243120dac06305960c7485641b18cca0c943cc41a7981e0394623406380c642d485782c72171018e03190c30586432a031c2b705e2431a000c063000106761d38000807b00f40004197844200020c3d3870001060e124800083030cdc000417f832e0002053c0a7000105f66b6800082f7087c000416184d200020afc22d0001056e2a2800082a307f4000414f84f60002013c0270001041e08380008093012400040e781ce0002091c1230001052e6d5800082931ea400041438aee000209bd38f000100b6016800082631f84000412f8dc20002095c41d000104a62b48000806300c400041279b2e0002090c599000104766c88000823333d40004115916a0002087c901000104369b3800082074f3c00040ff9ac2000207acd7d000103ce9ac800081df4d7400040dda70a000206dc62b000103668be800081af46bc00040d5a2a60002065c6090001030e30e80008183169c00040bf8b4a000205cc5a1000102de2cf8000816b182c00040b38bea0002054c60d000102862808000813f18a400040998c4e0002046c625000102263108000810b187c00040838bf20002040c5f7000101fe2d5800080fb34dc000406f99f20002036c0010b8e173c3128067800216ac03b8c6880cb1414000405588560002021c57101ed006646b801880674764000402b8d72000200cc57900ca02f2008c1bb010228a2007cc6d04b63232000c00101e9001e15b8e4c8003030c000800f0032001c007913d0261001e0618001000e4e44019400f818600040039391025200440618001000e0a6c05b804307c64f240078067029d003e09480110536030c0008007016e053c06180010086001c1f1812900561b4c9e48089001e0152021c01102520a6c06186fb00660b4c0af403380220a6c05b812901860004003814e8023030c0008007272201dc01980c30002154400380112bc60a6c72e804300ce04c409c90e3001e1022021d64b163e3912019c0c30002154400380112bc600cc29b8129036201f402186368067030c00080070022578c27f8169005301dc722400f80ee0c54732400180de030c094808d001e00fc27c83d3081e211c3ec800100520a6c03680c3049e33ec042918300660544acf819c8003036c007803f011a05fc1e2800101060522007c0c3013201fc05e812900da076412780330ef2003c046817f005604341be89d10196211c10187d90546460c0a84099801e030c14d802902fd0236279800f09e1022606180070daa2fbc4bd82050369008e044808d034e026405e8023027601dc10f8e44804702240468099003e069c05e82d5002201dc9e8821f0046)) (q (ReplayFast.packedGroup 6 0x5af461d80f102b61db40b4879f0a8e48b4722402d8006008e05a81308027000cac980471b2a19d49928395257a0f9c06d811f024e325428893b5005a067a002c005004a008c009803501aa0042011c03b0027007402b800325cd001600980a1003a008c02b8003000a0162009c01d0046015c00180390026421c8448059059600ec224907f0c620502009c04f00ae000c009404f8046000c04a84cd099e00e40018023012a050433c88d906da015c0b8804b0316018402781f900aa0c7402d404fa1263d5484a905320e642441a7804f0526085440788c500b90186012885080bb1aac374405ba0f608c482740398046015c0018037032e113c04a40238006016c05e8039004600da02dc003038a000c7ea8fcf0a9a47bc15c8fd080b3421c83b908920de14d47bb4057830a012a02ad06d20e6128c7ba402d80d2000c012816f01ae00b406d91c1045e4632028c0b501dd012e00380a10096014405a800301de25f4103836d003a1e72028c0250006012c8f780bd0f7e031a025c0b9006e04dc22786548087000c081804300fa0142021d3910096007402191ef036201cc97040518096010c00e8051040e0db43ce4051816a012c077897c809701f402583970f3a06740d181a119aa48dc07b404b809600941cb9391036201c4354404b8d1e010cb4888a28087009405c8043072e06c49858043026e170c01280b904d64b4a021c043007203cc00e819d009600dc22780b9040d010e1cb80b90342068c01c80510f3a1ed40214051817206840a9806d019602cc286805b0ac5011607e8e6880831b7c0bc80eb1df100f61668ba0806731443d58c10806306ec623402f87e2084a015c93313b100a60668e14804b01940034023837e3f5200ac5531c99004e0d1803b25cd003605c811b0026113c01b40078006027a002c003023202bc4be4003800e000c002879323fa00a2004c09b0f560322001c0bf016e001400491fd010a02840328003269e2144231801518ce0032001c0b7000a00248fe8e6b0f221e2c26684cf11b21e4c0018e5b1cd239bc7368e1f03c61a1c04b86510e8a1aac14986e6801b145c0e3400980fe01dc00480050f16000c05b80a5017900260028793016e01fc05f80630202002404280c31bee05a48ae8447035618d425281c0801302fc002879300c60404996835d2a35001608c8007000a02dc03f80bf009a0034015802500460214004802924b6017c0359225032205cc7b0800306a20e0c4db4029834a3992011c06700560094006807f000a02dc05f8033005e319c0148022805f013405e813f0276017c035811d099e49fc58e8113060a023c54d4023806600ac006807f009a08ac63380228057003403f805523ca00c2012c00d016e00948f78e44801302dc00688d90f0e0dac46b91ef00fe013400280bf01060214a708e5f001236a2014c00d016e47bc03f804d04561314032802a804b003403f804d000e018c0b0822b1a1a008e0338085018602dc05f84c5038e057c07493e101550036006807f000e008c03b8100804702dc05e807f009a00a409f806500461e1c09980030aaa3f840b98f631cc60094928922520020dac02c927f17fa1afc0894029804601fc0144023817e01fc05b8023005e001c006806302021e34032802528d900be0d581a9036d00ae41f815e804b019c05b8663269e1b64358815e8047008c003800d00c604043c68005016e02f47158e6f1cc6398415580650f0e000c3a28319245e233c405843b0a42197403f804d017e0e0c6438981034e39ac35b87628047001c03181010afe0142006c07f00ee0034003814d02860a2c0c7400d800e05343c6945b021100262c4831502a9001e05f81190249001605b807f017e027400280232c4a018c03c801f000e23640158045265a1a4c020810d001a1e5c1a08025089a00bc6458009276600f4671806e801b1a4c04091fb21e619c4933800d1a3203fc04580bb2c8d011601580630046001401e8160808300ac05b807f017e4cb4901928700c100ae0038079003e018c011800500fe02dc04e80bf00ea235c020802b29c101060868da900ba004201ec0232c4a01fc05b809d017a26a4012c0b7000e236403c801f00c6008c002807f013a02fc1fe93d1004a0dac1b2870b025a0f041808da927c2039c008400780c6008cb12800500fe02dc04e80bf007a05343c3810b017a010400389a927a227ba003c0071c9d01060c98da900ae001a01ec079003e018c0119625000a01fc05b809d017e4cb401e8787245605ac0868da9017a010471489a907fa272a01ec0bf265a018c011800500fe02dc04e803d008a4a1c8ae80618f2e01849e883bc80c304b48cf83e129650176004965d025e03fc0e4968f222e0c0a02bc55502e638d2020c09b061e259a011c07f00ee008a017c09b12ce0c3c051402380fe05ec00280b7017e050c01781d101020264054816926f60f8c02e80d5039612fa002c02f00f203041f182eb227a02dc011807f02d20d1406083b107560eb40bd80bf00c204b403b80850186027400283670f0e0a3c0d78057094a048a002c0c107c6008c03080b700fe0d140ff802f00f20bac0bd805d02d202f405f812d00ee015404e83632642085c87b816701c201043c6965d0dba39ac0758f5b1c3639bc71f8e351c06390c71987450d021aac158807b0009) (q (ReplayFast.packedGroup 6 0x3e0c380ad18b100363e987d900b62b6a005c00300fa00c2000c09d000601f40008047006200cc09280e50466017485d4009800601f400080090016008c00940098002000c03e8009009a04940b6800c80170004608800300fa00240268233024a3c94072803080130004001807d024a061c00980ad0062011c01980e51e4e01040124005800601f4003800f002e0084002964d01d900160048005000e003c00b8021000601f4000801d0d1e1a2c0dc80291cd61bfc0254005801e001c00b80210006001403b801d0d1e01c2002c00f0016001c00b802100ee00742e480048017001c00b800300fa00a4001807d000e005c01083ab003a1a3c03b800b030e0014ae58071221d003e016800f000601f400a80070036007c3c182070032113c02f8037243e3d64026401f8002001c001802b0066007c01a834a803f015c1a5401b80020054001836d00ee013c02b878303060d2c0194019a46e081a00ac007024a009cb26400f800601f400780510249003e001800f003e03da007c00301ba0004001807d246e001c059800d0032018a004c003002a008c028800300fa006c0048011000e00040328031001e00cc1fa85f100b2016c07287ed0fe643a4439849b0b6e00fc0e940098002000c04e812d0066002401d401b80220004018800f006617c402c805b01ca1fcc3ec87d710e6211c24d85b9003606f404e401b87a200bc00d8061008900be01e8048802b000c03e8115227a00bc0288015018a019c05e40158002027401c8015128e010c5e08ad504ca30ea01cc011001e00f4004805907a200e2017c001227a014c05e800300fa00c408a800f007a016c1e887d9108e019c04e802f008a0ca43ab876d00aa00ca033c00300fa00c400080f5024a00cc16780fa80a7000c03e8031022a00040628657013a003c02d83d10fb2211c01e802f008b1eac0294025802a1b1c022400d804a0032019c02500650026012800880cb009408b4011804a0042031c025079d00e60d9803880c3158401c405d804a0872007c025001d016ea4e803880b3024401c4053804a2ff2025c0251839012606f8038808f009436f4045804a2d02021c2df00710106361876e807b00e401282df007900fe09a8018807300040128052801300241e7402b816605fa014c025190d009e0018dfe8043000c0d8401f804a1efa00ec0250d510066001801c802f000c3ce4013810e00ac5144001800e02d407780b500b2000400181310086004c0128017006a04b4a708a2b229606d43df8018802f000c02c88bd008601da009c043023201dc09280128003000c000877f0f3a06c43cc802500721aa4347812104450006001807d0002009400f4001816a005c0008059000604c402180ad1b42445c10c88af032a05d200fd5e9016a005c0008059000604c436f80cf043a05da00bc0b500b20ff40018131008606ac46e8017029228ac0a88419004a01b4082810707c6288406780408003010c095800300b222f405a8043068a000c09882550162439c00f8000803b012c0d04015804a311a007cac50f562b82003c003002a001c0078044802f000c0534007800e005c03b80150027000c07c4007800e004c00180b501421a4c059808c802f001c00e80210026005400180a1002e36842318631116203e200bc013000e00741ca838f002a000c07c80a12b26133402184cf00ca236400b814505de06242c78b4d10a2057200bc04305da011ca824013800601f40018015001e046c0038693016a052a007c01d00ed0036018818d0065001e003800d071a05f41c98043089e036400a800300fa133c02688dd001e004c07981588027000c51d856b23c64dfc0c0839e801f000c22780d9002a03e2006c00d089e03640658015000601f4026800f023602240a5803122b2070c1cf87b51cd628ec0f984950051003e00680150006113c06c807d009a131407c8c67002602cc0248163001e42343ca401380ca000c1cf80330f2a08cc644805a801b0054001807d002e00940088c5b2446113c06c800d0026165a00bc00300fa0054065801710ae009c077839e804f316c911844f01b2000c3ca8b35001e066a00bc003089e036407c40158f12000c00b802700ba0094001807d0f12007400b838f017a00fc333917108921aa407a89c3093211742a78014807f0174001801d01a2005e02e800300fa00946438031003a00441c781870d1e36dc354866900c2235c03a8da1244602d4021802500a600fc00b965505de0bb426284cd0b1e092ca89406180ba00946db800300fa010c3c78031003a043c0d6803280bb1e3c03b8025000601f4643946c80b702840cd869280b3010c04e40558c9609ca027c003040d0016021802505da0014023c1f7028d00d6a70921e8063001c0328031016a00d4021804d000600b458a81ab145605240368151020e30ec0b2803b84663d9201ac043009a000c0168065188e13a456a80351782091c3f987d700762fc41c68a29008e1f2c88b82bd13722e42023cad51452033c5aa82d7012500ee1ba8139053900d656a83df008601941c980350c0e02f401c8bf1009a0dec0a781fb187500e61f0839307fa0bec3bf885f01c608d4551403587262b54021804d1452019427480350002439c61d8d690fda1fcc87487d728e62e4417080cf28462d5201ac04d039a2fc41fc885b0272) (ReplayFast.packedGroup 1 0xa20014001807d0002061c0568009000e0044092800b131a003c02480d30019)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34836 : (runProg 6 (evenMask 217) (s34836,get4 s34836 0) p34836).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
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
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h4 h16 h20 h62 h63 h64 h72 h80 h84 h100 h103 h124 h126 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34836 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3465,(R (R Z7456 u16 16) u80 80),(R u1 Z6 1)⟩,⟨(R Z931 u84 84),(R Z4821 u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1582 93),(R Z5712 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2382,(R Z6713 u4 4),Z2382,Z2382⟩⟩,⟨⟨(R u65 Z232 65),Z3708,Z7653,(R u65 Z232 65)⟩,⟨Z1143,(R (R (R Z5020 u63 63) u100 100) u127 127),Z1143,Z1143⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5996 u4 4),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2586 49),(R Z6801 u4 4),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z476,(R (R (R Z4048 u63 63) u72 72) u127 127),Z476,Z476⟩,⟨(R u93 Z1292 93),(R (R Z5257 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2058 103),Z6212,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2843,(R (R Z6932 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R (R Z590 u4 4) u16 16),Z4525,(R (R Z590 u4 4) u16 16),(R (R Z590 u4 4) u16 16)⟩,⟨(R u20 Z1427 20),(R (R Z5541 u63 63) u127 127),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2243,Z6430,Z2243,Z2243⟩,⟨(R Z3051 u127 127),Z7243,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3531,Z7490,(R u65 Z31 65)⟩,⟨(R Z985 u84 84),(R (R Z4864 u72 72) u100 100),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5757 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2482 u128 128),(R Z6734 u4 4),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z291,Z3759,Z7707,Z291⟩,⟨Z1179,Z5091,Z1179,Z1179⟩,⟨Z1949,(R (R Z6044 u16 16) u80 80),Z1949,Z1949⟩,⟨(R u20 Z2647 20),(R Z6823 u4 4),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z502,Z4155,Z502,Z502⟩,⟨Z1330,(R (R Z5302 u63 63) u127 127),Z1330,Z1330⟩,⟨Z2156,Z6284,Z2156,Z2156⟩,⟨Z2859,Z6989,Z2859,Z2859⟩⟩,⟨⟨(R Z616 u80 80),Z4607,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1473 29),(R (R Z5583 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2275,Z6484,Z2275,Z2275⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7371,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3595,Z7534,(R u65 Z68 65)⟩,⟨(R u20 (R Z1015 u4 4) 20),(R (R Z4920 u63 63) u127 127),(R u20 (R Z1015 u4 4) 20),(R u20 (R Z1015 u4 4) 20)⟩,⟨Z1757,(R (R Z5806 u63 63) u127 127),Z1757,Z1757⟩,⟨(R u113 Z2514 113),(R Z6761 u4 4),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3817,Z7763,(R u103 Z342 103)⟩,⟨Z1203,Z5141,Z1203,Z1203⟩,⟨Z1975,Z6088,Z1975,Z1975⟩,⟨(R u62 Z2749 62),(R Z6843 u4 4),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z531,Z4316,Z531,Z531⟩,⟨Z1357,Z5460,Z1357,Z1357⟩,⟨Z2183,(R (R Z6320 u16 16) u80 80),Z2183,Z2183⟩,⟨(R Z2891 u128 128),(R (R Z7076 u16 16) u80 80),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z716,(R (R Z4718 u63 63) u127 127),Z716,Z716⟩,⟨(R u93 Z1495 93),(R (R Z5624 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2313 109),Z6544,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3333,(R (R Z7415 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3649,Z7600,(R u65 Z125 65)⟩,⟨Z1117,(R Z4981 u100 100),Z1117,Z1117⟩,⟨(R u103 Z1809 103),(R Z5962 u4 4),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2532 49),(R (R (R Z6783 u4 4) u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z406,Z3877,Z406,Z406⟩,⟨Z1229,(R (R Z5189 u63 63) u127 127),Z1229,Z1229⟩,⟨(R u103 Z2026 103),Z6156,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z2785 u126 126),(R Z6861 u4 4),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z557,Z4426,Z557,Z557⟩,⟨Z1400,(R (R Z5498 u63 63) u127 127),Z1400,Z1400⟩,⟨Z2220,Z6366,Z2220,Z2220⟩,⟨Z2966,(R (R Z7192 u16 16) u80 80),Z2966,Z2966⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4767 u63 63) u72 72) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1527 93),(R Z5663 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2330 45),Z6604,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3422,(R (R Z7435 u16 16) u80 80),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R (R Z7463 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z936,(R Z4834 u72 72),Z936,Z936⟩,⟨(R Z1604 u127 127),Z5721,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2409 109),(R Z6717 u4 4),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z250,Z3715,Z7661,Z250⟩,⟨Z1147,Z5038,Z1147,Z1147⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6004 u4 4),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2591 49),(R Z6808 u4 4),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z486,(R (R Z4118 u63 63) u127 127),Z486,Z486⟩,⟨Z1307,(R (R Z5267 u63 63) u127 127),Z1307,Z1307⟩,⟨(R (R Z2082 u72 72) u100 100),Z6224,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨Z2847,(R (R Z6936 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z595,Z4536,Z595,Z595⟩,⟨(R u124 Z1443 124),(R Z5546 u100 100),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2249,Z6452,Z2249,Z2249⟩,⟨(R u124 Z3087 124),(R (R Z7293 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3542,Z7501,(R u1 Z40 1)⟩,⟨(R u20 Z991 20),(R (R (R Z4875 u63 63) u72 72) u127 127),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5770 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6748 u4 4),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R Z295 u72 72),Z3764,Z7724,(R Z295 u72 72)⟩,⟨Z1184,(R (R Z5101 u63 63) u127 127),Z1184,Z1184⟩,⟨Z1957,Z6054,Z1957,Z1957⟩,⟨(R (R Z2677 u84 84) u100 100),(R Z6827 u4 4),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨Z506,(R (R Z4188 u63 63) u127 127),Z506,Z506⟩,⟨Z1341,Z5422,Z1341,Z1341⟩,⟨Z2160,(R (R Z6298 u16 16) u80 80),Z2160,Z2160⟩,⟨Z2870,Z7001,Z2870,Z2870⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4620 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5601,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u124 Z2284 124),Z6502,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R (R Z7401 u16 16) u80 80),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨Z87,Z3616,Z7553,Z87⟩,⟨(R u29 Z1057 29),(R (R Z4936 u63 63) u127 127),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1761 u100 100),Z5838,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2518 113),(R Z6768 u4 4),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3830,Z7788,(R u103 Z346 103)⟩,⟨(R u20 Z1207 20),(R Z5150 u100 100),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u103 Z2007 103),(R (R Z6112 u16 16) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2757,(R Z6848 u4 4),Z2757,Z2757⟩⟩,⟨⟨Z542,Z4336,Z542,Z542⟩,⟨Z1362,(R Z5469 u100 100),Z1362,Z1362⟩,⟨Z2187,(R (R Z6328 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u113 Z2921 113),Z7086,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4736 u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1499 93),(R (R Z5637 u63 63) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2317 109),Z6552,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3373,(R (R Z7419 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3656,Z7615,(R u65 Z129 65)⟩,⟨Z1121,(R Z4992 u100 100),Z1121,Z1121⟩,⟨Z1821,(R (R (R Z5972 u4 4) u16 16) u80 80),Z1821,Z1821⟩,⟨(R u113 Z2552 113),(R (R (R Z6787 u4 4) u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3978 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5216,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2030,Z6178,Z2030,Z2030⟩,⟨(R (R Z2813 u39 39) u63 63),(R Z6866 u4 4),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z561,(R (R Z4466 u63 63) u127 127),Z561,Z561⟩,⟨Z1409,Z5516,Z1409,Z1409⟩,⟨Z2229,Z6382,Z2229,Z2229⟩,⟨(R u124 Z2986 124),(R (R Z7199 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4779 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1532 93),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2334 45),Z6630,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3436,(R (R Z7439 u16 16) u80 80),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R (R Z7472 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z953,(R Z4852 u72 72),Z953,Z953⟩,⟨Z1637,(R (R Z5737 u63 63) u127 127),Z1637,Z1637⟩,⟨(R u109 Z2421 109),(R Z6721 u4 4),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z262,Z3726,Z7673,Z262⟩,⟨Z1158,(R (R Z5046 u63 63) u127 127),Z1158,Z1158⟩,⟨Z1936,(R Z6016 u4 4),Z1936,Z1936⟩,⟨(R u113 Z2605 113),(R Z6812 u4 4),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z492,Z4123,Z492,Z492⟩,⟨Z1316,Z5279,Z1316,Z1316⟩,⟨(R u109 Z2116 109),Z6244,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 Z2851 64),(R (R Z6940 u16 16) u80 80),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z605,(R Z4556 u100 100),Z605,Z605⟩,⟨Z1451,(R (R Z5558 u63 63) u127 127),Z1451,Z1451⟩,⟨Z2257,Z6464,Z2257,Z2257⟩,⟨(R u124 Z3094 124),(R (R Z7302 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3566,Z7519,(R u1 Z44 1)⟩,⟨(R u20 Z998 20),(R Z4894 u72 72),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1712,(R (R (R Z5778 u63 63) u100 100) u127 127),Z1712,Z1712⟩,⟨(R u113 Z2506 113),(R Z6753 u4 4),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3773,Z7735,(R Z299 u72 72)⟩,⟨Z1195,Z5116,Z1195,Z1195⟩,⟨Z1966,Z6064,Z1966,Z1966⟩,⟨(R u113 Z2713 113),(R Z6832 u4 4),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z510,Z4206,Z510,Z510⟩,⟨Z1347,Z5436,Z1347,Z1347⟩,⟨Z2166,(R (R Z6306 u16 16) u80 80),Z2166,Z2166⟩,⟨Z2878,Z7017,Z2878,Z2878⟩⟩,⟨⟨Z671,(R (R Z4689 u63 63) u127 127),Z671,Z671⟩,⟨(R u93 Z1487 93),(R Z5610 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2298 45),Z6520,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3318,(R (R Z7405 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3633,Z7571,(R u1 Z101 1)⟩,⟨(R u93 Z1082 93),(R (R Z4965 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1773,(R (R Z5849 u63 63) u127 127),Z1773,Z1773⟩,⟨(R u49 Z2523 49),(R Z6772 u4 4),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z363,Z3852,Z7824,Z363⟩,⟨(R u20 Z1212 20),Z5159,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u103 Z2011 103),Z6124,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2772,(R Z6852 u4 4),Z2772,Z2772⟩⟩,⟨⟨Z546,(R (R Z4367 u63 63) u127 127),Z546,Z546⟩,⟨Z1370,Z5476,Z1370,Z1370⟩,⟨Z2198,(R (R Z6337 u16 16) u80 80),Z2198,Z2198⟩,⟨(R u113 Z2934 113),Z7096,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4744 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z5646 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2321 109),Z6560,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3392,(R (R Z7425 u16 16) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3674,Z7636,(R (R Z189 u72 72) u100 100)⟩,⟨Z1127,Z5005,Z1127,Z1127⟩,⟨Z1829,(R Z5978 u4 4),Z1829,Z1829⟩,⟨(R u113 Z2556 113),(R (R (R Z6791 u4 4) u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z459,(R (R Z4010 u72 72) u100 100),Z459,Z459⟩,⟨Z1254,Z5230,Z1254,Z1254⟩,⟨Z2044,Z6190,Z2044,Z2044⟩,⟨Z2820,(R Z6874 u4 4),Z2820,Z2820⟩⟩,⟨⟨Z565,Z4471,Z565,Z565⟩,⟨Z1414,Z5527,Z1414,Z1414⟩,⟨Z2235,Z6410,Z2235,Z2235⟩,⟨(R Z2997 u126 126),Z7210,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4803 u72 72) u100 100),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1554 29),(R (R Z5679 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2338 45),Z6644,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3454,(R (R Z7445 u16 16) u80 80),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3512,(R (R Z7481 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z980,(R (R Z4859 u72 72) u100 100),Z980,Z980⟩,⟨(R (R Z1655 u80 80) u128 128),Z5743,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u64 Z2452 64),(R Z6726 u4 4),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z281,Z3737,Z7694,Z281⟩,⟨Z1171,Z5058,Z1171,Z1171⟩,⟨Z1945,Z6032,Z1945,Z1945⟩,⟨(R u113 Z2615 113),(R Z6819 u4 4),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z498,Z4143,Z498,Z498⟩,⟨Z1323,Z5293,Z1323,Z1323⟩,⟨Z2136,Z6256,Z2136,Z2136⟩,⟨(R u64 Z2855 64),Z6956,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4587 u63 63) u100 100) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1460 u84 84),(R (R Z5571 u63 63) u127 127),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2269,Z6474,Z2269,Z2269⟩,⟨(R (R u124 Z3101 124) u128 128),Z7326,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,Z7526,(R u65 Z64 65)⟩,⟨(R u20 Z1007 20),Z4910,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1736,Z5798,Z1736,Z1736⟩,⟨(R u113 Z2510 113),(R Z6757 u4 4),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z308,Z3799,Z7748,Z308⟩,⟨Z1199,(R (R Z5126 u63 63) u127 127),Z1199,Z1199⟩,⟨Z1971,Z6078,Z1971,Z1971⟩,⟨(R u62 Z2742 62),(R Z6839 u4 4),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z518,(R (R Z4250 u63 63) u127 127),Z518,Z518⟩,⟨Z1353,Z5449,Z1353,Z1353⟩,⟨Z2177,(R (R Z6312 u16 16) u80 80),Z2177,Z2177⟩,⟨(R Z2887 u128 128),(R (R Z7070 u16 16) u80 80),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4705 u63 63) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1491 93),(R (R (R Z5616 u63 63) u100 100) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2306 45),Z6536,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3324,(R (R Z7411 u16 16) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,Z7591,(R u65 Z115 65)⟩,⟨Z1108,Z4974,Z1108,Z1108⟩,⟨(R Z1788 u39 39),(R Z5954 u4 4),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2528 49),(R (R (R Z6779 u4 4) u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z376 u4 4),Z3868,(R Z376 u4 4),(R Z376 u4 4)⟩,⟨(R u20 Z1218 20),Z5174,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u103 Z2021 103),Z6144,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2781 u126 126),(R Z6857 u4 4),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z551,(R (R Z4418 u63 63) u127 127),Z551,Z551⟩,⟨Z1383,Z5490,Z1383,Z1383⟩,⟨Z2211,Z6350,Z2211,Z2211⟩,⟨(R u62 Z2953 62),(R (R Z7173 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4757 u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5656,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2325 109),Z6576,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3397,(R (R Z7429 u16 16) u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),Z3689,Z7645,(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨Z1136,(R Z5014 u100 100),Z1136,Z1136⟩,⟨(R Z1840 u4 4),(R Z5988 u4 4),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨Z2575,(R Z6796 u4 4),Z2575,Z2575⟩⟩,⟨⟨Z469,(R Z4023 u72 72),Z469,Z469⟩,⟨Z1278,Z5247,Z1278,Z1278⟩,⟨Z2048,Z6202,Z2048,Z2048⟩,⟨(R Z2835 u127 127),(R (R Z6902 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z581,(R (R Z4510 u63 63) u127 127),Z581,Z581⟩,⟨Z1419,Z5535,Z1419,Z1419⟩,⟨Z2239,Z6420,Z2239,Z2239⟩,⟨(R u124 Z3029 124),Z7238,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z927,(R Z4808 u72 72),Z927,Z927⟩,⟨(R u29 Z1565 29),(R (R Z5697 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2359 109),Z6664,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3460,(R (R Z7450 u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3467,(R (R Z7459 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R Z932 u84 84),(R (R (R Z4825 u63 63) u72 72) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1590 93),(R (R (R Z5716 u63 63) u100 100) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2383 45),(R Z6714 u4 4),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z244,Z3710,Z7654,Z244⟩,⟨Z1144,Z5025,Z1144,Z1144⟩,⟨(R u109 Z1905 109),(R Z5998 u4 4),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2587 49),(R Z6803 u4 4),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z478,Z4078,Z478,Z478⟩,⟨(R u93 Z1293 93),Z5261,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2059 103),Z6216,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2844,(R (R Z6933 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R (R Z591 u4 4) u16 16),Z4526,(R (R Z591 u4 4) u16 16),(R (R Z591 u4 4) u16 16)⟩,⟨(R u20 Z1430 20),(R Z5542 u100 100),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2244,Z6432,Z2244,Z2244⟩,⟨(R u124 Z3080 124),Z7252,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3533,Z7491,(R u65 Z32 65)⟩,⟨(R Z986 u84 84),(R (R (R (R Z4867 u63 63) u72 72) u100 100) u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5760 u63 63) u100 100) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2483 u80 80),(R Z6736 u4 4),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z292,Z3760,Z7709,Z292⟩,⟨Z1180,(R Z5092 u100 100),Z1180,Z1180⟩,⟨Z1950,Z6046,Z1950,Z1950⟩,⟨(R Z2649 u60 60),(R Z6824 u4 4),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z503,Z4169,Z503,Z503⟩,⟨Z1333,(R (R Z5306 u63 63) u127 127),Z1333,Z1333⟩,⟨Z2157,(R (R Z6293 u16 16) u80 80),Z2157,Z2157⟩,⟨(R u64 Z2860 64),Z6993,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z617 u80 80),Z4608,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1474 29),Z5587,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u124 Z2278 124),Z6494,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7398 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,Z7546,(R u65 Z69 65)⟩,⟨Z1042,(R Z4927 u100 100),Z1042,Z1042⟩,⟨Z1758,Z5807,Z1758,Z1758⟩,⟨(R u113 Z2515 113),(R Z6762 u4 4),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z343,Z3818,Z7769,Z343⟩,⟨Z1204,Z5143,Z1204,Z1204⟩,⟨Z1976,Z6090,Z1976,Z1976⟩,⟨Z2750,(R Z6844 u4 4),Z2750,Z2750⟩⟩,⟨⟨Z536,Z4322,Z536,Z536⟩,⟨Z1358,(R (R Z5463 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2184,(R (R Z6322 u16 16) u80 80),Z2184,Z2184⟩,⟨(R Z2892 u128 128),(R (R Z7077 u16 16) u80 80),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4719 u63 63) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1496 93),Z5632,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2314 109),Z6546,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3335,(R (R Z7416 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,Z7607,(R u65 Z126 65)⟩,⟨Z1118,Z4986,Z1118,Z1118⟩,⟨(R Z1815 u100 100),(R Z5964 u4 4),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2549 113),(R (R (R Z6784 u4 4) u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3878,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1231,(R Z5212 u100 100),Z1231,Z1231⟩,⟨(R u103 Z2027 103),Z6170,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2786 u126 126),(R Z6863 u4 4),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z558,Z4427,Z558,Z558⟩,⟨Z1406,(R (R Z5502 u63 63) u127 127),Z1406,Z1406⟩,⟨Z2222,Z6368,Z2222,Z2222⟩,⟨(R Z2970 u60 60),(R (R Z7193 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4769 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1528 93),(R Z5666 u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2331 45),Z6606,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3432,(R (R Z7436 u16 16) u80 80),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3496,(R (R Z7466 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u20 Z941 20),(R (R (R Z4837 u63 63) u72 72) u127 127),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1606,(R (R Z5724 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6718 u4 4),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z258,Z3716,Z7667,Z258⟩,⟨Z1148,(R (R Z5041 u63 63) u127 127),Z1148,Z1148⟩,⟨Z1924,(R Z6006 u4 4),Z1924,Z1924⟩,⟨(R u113 Z2602 113),(R Z6809 u4 4),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z488,(R (R Z4119 u63 63) u127 127),Z488,Z488⟩,⟨Z1309,(R Z5270 u100 100),Z1309,Z1309⟩,⟨(R u45 Z2084 45),Z6226,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 Z2848 64),(R (R Z6937 u16 16) u80 80),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z599,(R (R Z4550 u63 63) u127 127),Z599,Z599⟩,⟨Z1445,(R Z5547 u100 100),Z1445,Z1445⟩,⟨Z2251,Z6454,Z2251,Z2251⟩,⟨(R u124 Z3088 124),(R (R Z7296 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3557,Z7505,(R u1 Z41 1)⟩,⟨(R u20 Z993 20),(R Z4885 u72 72),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5773 u63 63) u100 100) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2487 u80 80) u128 128),(R (R (R Z6749 u4 4) u16 16) u80 80),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R Z296 u72 72),Z3767,Z7727,(R Z296 u72 72)⟩,⟨Z1186,Z5104,Z1186,Z1186⟩,⟨Z1962,Z6056,Z1962,Z1962⟩,⟨(R u49 Z2682 49),(R Z6829 u4 4),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z507,Z4194,Z507,Z507⟩,⟨Z1344,Z5426,Z1344,Z1344⟩,⟨Z2161,(R (R Z6300 u16 16) u80 80),Z2161,Z2161⟩,⟨Z2872,Z7009,Z2872,Z2872⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4670 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1484 93),Z5603,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 Z2287 124),Z6508,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R (R Z7402 u16 16) u80 80),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3617,Z7558,Z88⟩,⟨(R u93 Z1070 93),Z4955,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1762 u100 100),Z5839,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2519 113),(R Z6769 u4 4),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3843,Z7797,(R Z347 u72 72)⟩,⟨(R u20 Z1208 20),(R Z5152 u100 100),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u103 Z2008 103),Z6118,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2763,(R Z6849 u4 4),Z2763,Z2763⟩⟩,⟨⟨Z543,Z4354,Z543,Z543⟩,⟨Z1363,(R (R (R Z5472 u63 63) u100 100) u127 127),Z1363,Z1363⟩,⟨Z2188,(R (R Z6330 u16 16) u80 80),Z2188,Z2188⟩,⟨(R u113 Z2927 113),Z7088,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z722,(R Z4738 u72 72),Z722,Z722⟩,⟨Z1500,Z5638,Z1500,Z1500⟩,⟨(R u109 Z2318 109),Z6554,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3375,(R (R Z7421 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3665,Z7624,(R u65 Z130 65)⟩,⟨Z1122,Z4997,Z1122,Z1122⟩,⟨Z1823,(R Z5974 u4 4),Z1823,Z1823⟩,⟨(R u113 Z2553 113),(R (R (R Z6788 u4 4) u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3990 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5217,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2041,Z6182,Z2041,Z2041⟩,⟨(R u103 Z2816 103),(R Z6867 u4 4),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z562,(R (R Z4467 u63 63) u127 127),Z562,Z562⟩,⟨Z1410,(R (R Z5520 u63 63) u127 127),Z1410,Z1410⟩,⟨Z2230,Z6402,Z2230,Z2230⟩,⟨(R u124 Z2987 124),(R (R Z7200 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4783 u63 63) u72 72) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1534 93),Z5674,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6632,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3439,(R (R Z7441 u16 16) u80 80),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3508,(R (R Z7474 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z954,(R Z4854 u72 72),Z954,Z954⟩,⟨Z1643,Z5738,Z1643,Z1643⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6723 u4 4),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z263,Z3729,Z7674,Z263⟩,⟨Z1167,Z5047,Z1167,Z1167⟩,⟨Z1937,(R Z6018 u4 4),Z1937,Z1937⟩,⟨(R u113 Z2612 113),(R Z6813 u4 4),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z495,Z4130,Z495,Z495⟩,⟨Z1317,Z5280,Z1317,Z1317⟩,⟨(R u109 Z2121 109),Z6248,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2852,(R (R Z6941 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z606,(R Z4564 u100 100),Z606,Z606⟩,⟨(R u124 Z1452 124),Z5566,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2260,Z6468,Z2260,Z2260⟩,⟨(R u124 Z3098 124),(R (R Z7305 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3569,Z7522,(R u1 Z45 1)⟩,⟨(R u20 Z1000 20),(R (R (R Z4897 u63 63) u72 72) u127 127),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1723,(R (R (R Z5782 u63 63) u100 100) u127 127),Z1723,Z1723⟩,⟨(R u113 Z2507 113),(R Z6754 u4 4),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z300,Z3774,Z7736,Z300⟩,⟨Z1196,(R Z5117 u100 100),Z1196,Z1196⟩,⟨Z1967,Z6066,Z1967,Z1967⟩,⟨Z2731,(R Z6833 u4 4),Z2731,Z2731⟩⟩,⟨⟨Z511,Z4210,Z511,Z511⟩,⟨Z1348,Z5438,Z1348,Z1348⟩,⟨Z2171,(R (R Z6308 u16 16) u80 80),Z2171,Z2171⟩,⟨Z2879,Z7022,Z2879,Z2879⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4690 u63 63) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1488 93),(R Z5611 u100 100),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2299 45),Z6524,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3319,(R (R Z7406 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3635,Z7572,(R u1 Z102 1)⟩,⟨(R u93 Z1083 93),Z4968,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1774,(R (R Z5856 u63 63) u127 127),Z1774,Z1774⟩,⟨(R u49 Z2524 49),(R Z6773 u4 4),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z369,Z3854,Z369,Z369⟩,⟨(R u20 Z1213 20),Z5160,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u103 Z2013 103),Z6128,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2773,(R Z6853 u4 4),Z2773,Z2773⟩⟩,⟨⟨Z547,(R (R Z4368 u63 63) u127 127),Z547,Z547⟩,⟨Z1374,Z5477,Z1374,Z1374⟩,⟨Z2199,(R (R Z6342 u16 16) u80 80),Z2199,Z2199⟩,⟨(R u113 Z2939 113),Z7101,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4747 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5649 u63 63) u127 127),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2322 109),Z6562,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3393,(R (R Z7426 u16 16) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3675,Z7637,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1132,Z5007,Z1132,Z1132⟩,⟨Z1830,(R Z5980 u4 4),Z1830,Z1830⟩,⟨(R u113 Z2557 113),(R Z6793 u4 4),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z460,(R (R Z4012 u72 72) u100 100),Z460,Z460⟩,⟨(R u29 Z1255 29),(R (R Z5234 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2045,Z6192,Z2045,Z2045⟩,⟨(R u103 Z2823 103),(R Z6875 u4 4),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z568,(R Z4476 u100 100),Z568,Z568⟩,⟨(R u20 Z1415 20),(R (R Z5531 u63 63) u127 127),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2236,Z6412,Z2236,Z2236⟩,⟨Z2999,Z7221,Z2999,Z2999⟩⟩,⟨⟨(R u20 Z897 20),(R Z4804 u72 72),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u29 Z1555 29),Z5688,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6648,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3455,(R (R Z7446 u16 16) u80 80),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3527,(R (R Z7484 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z981,(R (R Z4861 u72 72) u100 100),Z981,Z981⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5746 u63 63) u127 127),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R Z2457 u16 16),(R Z6731 u4 4),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z282,Z3741,Z7700,Z282⟩,⟨Z1172,Z5061,Z1172,Z1172⟩,⟨Z1946,Z6034,Z1946,Z1946⟩,⟨(R u113 Z2616 113),(R Z6820 u4 4),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z499,Z4146,Z499,Z499⟩,⟨Z1327,Z5294,Z1327,Z1327⟩,⟨Z2150,Z6268,Z2150,Z2150⟩,⟨Z2856,Z6960,Z2856,Z2856⟩⟩,⟨⟨(R Z613 u80 80),(R (R (R Z4588 u63 63) u100 100) u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1469 29),Z5572,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u124 Z2271 124),Z6476,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3102 124),Z7354,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3591,Z7528,(R u65 Z65 65)⟩,⟨(R u20 (R Z1010 u4 4) 20),(R Z4911 u100 100),(R u20 (R Z1010 u4 4) 20),(R u20 (R Z1010 u4 4) 20)⟩,⟨Z1737,(R (R Z5801 u63 63) u127 127),Z1737,Z1737⟩,⟨(R u113 Z2511 113),(R Z6758 u4 4),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3810,Z7749,(R Z323 u39 39)⟩,⟨Z1200,Z5133,Z1200,Z1200⟩,⟨Z1972,Z6080,Z1972,Z1972⟩,⟨(R u62 Z2743 62),(R Z6840 u4 4),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z519,(R (R Z4251 u63 63) u127 127),Z519,Z519⟩,⟨Z1354,(R (R Z5453 u63 63) u127 127),Z1354,Z1354⟩,⟨Z2178,(R (R Z6314 u16 16) u80 80),Z2178,Z2178⟩,⟨(R Z2888 u128 128),(R (R Z7071 u16 16) u80 80),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z696,(R (R Z4706 u63 63) u127 127),Z696,Z696⟩,⟨(R u93 Z1492 93),Z5618,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2308 45),Z6538,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3325,(R (R Z7412 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,Z7592,(R u65 Z116 65)⟩,⟨Z1111,(R (R Z4978 u63 63) u127 127),Z1111,Z1111⟩,⟨Z1789,(R Z5956 u4 4),Z1789,Z1789⟩,⟨(R u49 Z2529 49),(R (R (R Z6780 u4 4) u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3874,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u20 Z1219 20),(R (R Z5177 u63 63) u127 127),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u103 Z2022 103),Z6148,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2782 u126 126),(R Z6858 u4 4),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z554,(R (R Z4419 u63 63) u127 127),Z554,Z554⟩,⟨Z1389,(R (R Z5493 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2212,Z6354,Z2212,Z2212⟩,⟨Z2956,(R (R Z7188 u16 16) u80 80),Z2956,Z2956⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4758 u72 72) u100 100),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1508 29),Z5658,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2326 109),Z6578,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3399,(R (R Z7430 u16 16) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3690,Z7646,(R u1 Z195 1)⟩,⟨Z1137,(R Z5015 u100 100),Z1137,Z1137⟩,⟨Z1871,(R Z5990 u4 4),Z1871,Z1871⟩,⟨(R u49 Z2576 49),(R Z6797 u4 4),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z471,(R Z4036 u72 72),Z471,Z471⟩,⟨(R u93 Z1281 93),(R Z5248 u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2049,Z6206,Z2049,Z2049⟩,⟨Z2840,Z6912,Z2840,Z2840⟩⟩,⟨⟨(R (R Z586 u4 4) u16 16),(R (R Z4511 u63 63) u127 127),(R (R Z586 u4 4) u16 16),(R (R Z586 u4 4) u16 16)⟩,⟨(R u20 Z1421 20),Z5536,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2240,Z6424,Z2240,Z2240⟩,⟨(R u124 Z3033 124),Z7239,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z928,(R Z4809 u72 72),Z928,Z928⟩,⟨(R u29 Z1567 29),(R (R Z5701 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2360 109),Z6676,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3462,(R (R Z7451 u16 16) u80 80),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3488,(R (R Z7461 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R Z933 u84 84),(R (R Z4828 u72 72) u100 100),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1591 93),Z5718,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2386 45),(R Z6715 u4 4),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z247,Z3712,Z7655,Z247⟩,⟨Z1145,(R (R Z5028 u63 63) u127 127),Z1145,Z1145⟩,⟨(R u109 Z1906 109),(R Z6000 u4 4),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2589 49),(R Z6806 u4 4),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z479,Z4087,Z479,Z479⟩,⟨(R u93 Z1299 93),Z5263,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2064 103),Z6220,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u64 Z2845 64),(R (R Z6934 u16 16) u80 80),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z593,Z4527,Z593,Z593⟩,⟨Z1440,(R Z5544 u100 100),Z1440,Z1440⟩,⟨Z2246,Z6434,Z2246,Z2246⟩,⟨(R u124 Z3082 124),Z7275,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,Z7494,(R u65 Z34 65)⟩,⟨Z988,(R Z4871 u72 72),Z988,Z988⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5768 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6740 u4 4),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z293,Z3761,Z7713,Z293⟩,⟨Z1181,Z5093,Z1181,Z1181⟩,⟨Z1951,Z6050,Z1951,Z1951⟩,⟨(R u124 Z2659 124),(R Z6825 u4 4),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z504,(R (R Z4186 u63 63) u127 127),Z504,Z504⟩,⟨Z1335,(R (R Z5309 u63 63) u127 127),Z1335,Z1335⟩,⟨Z2158,(R (R Z6294 u16 16) u80 80),Z2158,Z2158⟩,⟨Z2867,Z6994,Z2867,Z2867⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4618 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1477 29),Z5593,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 Z2280 124),Z6496,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u64 (R u62 Z3169 62) 64),(R (R Z7399 u16 16) u80 80),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,Z7547,(R u65 Z70 65)⟩,⟨(R u29 Z1044 29),Z4930,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1759 u100 100),(R (R Z5810 u63 63) u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2516 113),(R (R (R Z6764 u4 4) u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3821,Z7770,(R u103 Z344 103)⟩,⟨Z1205,(R (R Z5147 u63 63) u127 127),Z1205,Z1205⟩,⟨(R u103 Z2004 103),Z6108,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u62 Z2752 62),(R Z6845 u4 4),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z539,(R Z4332 u100 100),Z539,Z539⟩,⟨Z1359,(R Z5464 u100 100),Z1359,Z1359⟩,⟨Z2185,(R (R Z6324 u16 16) u80 80),Z2185,Z2185⟩,⟨(R u49 Z2895 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4720 u63 63) u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1497 93),Z5633,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2315 109),Z6548,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3337,(R (R Z7417 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3653,Z7612,(R u65 Z127 65)⟩,⟨Z1119,(R (R Z4990 u63 63) u127 127),Z1119,Z1119⟩,⟨Z1819,(R Z5968 u4 4),Z1819,Z1819⟩,⟨(R u113 Z2550 113),(R (R (R Z6785 u4 4) u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3879,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1236,Z5213,Z1236,Z1236⟩,⟨(R u103 Z2028 103),Z6172,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2787,(R Z6864 u4 4),Z2787,Z2787⟩⟩,⟨⟨Z559,Z4442,Z559,Z559⟩,⟨Z1407,(R (R Z5505 u63 63) u127 127),Z1407,Z1407⟩,⟨Z2223,Z6376,Z2223,Z2223⟩,⟨(R u124 Z2975 124),(R (R Z7195 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4770 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1529 93),(R Z5667 u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6608,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3433,(R (R Z7437 u16 16) u80 80),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R (R Z7468 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u20 Z942 20),(R Z4838 u72 72),(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R u64 Z1624 64),Z5733,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2412 109),(R Z6719 u4 4),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z259,Z3718,Z7668,Z259⟩,⟨Z1154,Z5042,Z1154,Z1154⟩,⟨Z1928,(R Z6008 u4 4),Z1928,Z1928⟩,⟨(R u113 Z2603 113),(R Z6810 u4 4),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z489,(R (R Z4120 u63 63) u127 127),Z489,Z489⟩,⟨Z1310,(R Z5271 u100 100),Z1310,Z1310⟩,⟨(R u109 Z2110 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 Z2849 64),(R (R Z6938 u16 16) u80 80),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z600,(R (R Z4551 u63 63) u127 127),Z600,Z600⟩,⟨(R u124 Z1446 124),(R (R (R Z5550 u63 63) u100 100) u127 127),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2253,Z6456,Z2253,Z2253⟩,⟨(R u124 Z3092 124),(R (R Z7298 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3563,Z7506,(R u1 Z42 1)⟩,⟨(R u20 Z994 20),(R (R (R Z4888 u63 63) u72 72) u127 127),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5774 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2490 49),(R Z6751 u4 4),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3769,Z7733,(R Z297 u72 72)⟩,⟨Z1193,Z5110,Z1193,Z1193⟩,⟨Z1963,Z6058,Z1963,Z1963⟩,⟨(R u49 Z2693 49),(R Z6830 u4 4),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z508,Z4198,Z508,Z508⟩,⟨Z1345,(R (R Z5430 u63 63) u127 127),Z1345,Z1345⟩,⟨Z2162,(R (R Z6302 u16 16) u80 80),Z2162,Z2162⟩,⟨Z2873,Z7010,Z2873,Z2873⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4671 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1485 93),(R (R Z5607 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2290 u100 100),Z6512,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R (R Z7403 u16 16) u80 80),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3620,Z7567,(R u1 Z99 1)⟩,⟨(R u93 Z1076 93),Z4961,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1763,(R (R Z5842 u63 63) u127 127),Z1763,Z1763⟩,⟨(R u113 Z2521 113),(R Z6770 u4 4),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z356,Z3847,Z7798,Z356⟩,⟨Z1209,(R (R (R Z5156 u63 63) u100 100) u127 127),Z1209,Z1209⟩,⟨(R u103 Z2009 103),Z6120,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2764,(R Z6850 u4 4),Z2764,Z2764⟩⟩,⟨⟨Z544,Z4356,Z544,Z544⟩,⟨Z1368,Z5474,Z1368,Z1368⟩,⟨Z2189,(R (R Z6332 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u113 Z2928 113),Z7089,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z724,(R Z4739 u72 72),Z724,Z724⟩,⟨(R u29 Z1501 29),(R (R Z5642 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),Z6556,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3378,(R (R Z7423 u16 16) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z139,Z3671,Z7633,Z139⟩,⟨Z1124,(R (R Z5001 u63 63) u127 127),Z1124,Z1124⟩,⟨Z1824,(R Z5976 u4 4),Z1824,Z1824⟩,⟨(R u113 Z2554 113),(R (R (R Z6789 u4 4) u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4006 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z5221 u63 63) u127 127),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2042,Z6184,Z2042,Z2042⟩,⟨Z2817,(R Z6869 u4 4),Z2817,Z2817⟩⟩,⟨⟨Z563,(R (R Z4468 u63 63) u127 127),Z563,Z563⟩,⟨Z1411,Z5521,Z1411,Z1411⟩,⟨Z2231,Z6404,Z2231,Z2231⟩,⟨(R u124 Z2988 124),Z7202,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4799 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1552 u126 126),Z5675,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2336 45),Z6636,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3451,(R (R Z7442 u16 16) u80 80),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3509,(R (R Z7475 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z962,(R Z4855 u72 72),Z962,Z962⟩,⟨(R Z1653 u80 80),Z5739,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2435,(R Z6724 u4 4),Z2435,Z2435⟩⟩,⟨⟨Z267,Z3733,Z7676,Z267⟩,⟨Z1169,(R (R Z5050 u63 63) u127 127),Z1169,Z1169⟩,⟨Z1940,(R Z6020 u4 4),Z1940,Z1940⟩,⟨(R u113 Z2613 113),(R Z6815 u4 4),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z496,Z4134,Z496,Z496⟩,⟨Z1321,(R (R Z5284 u63 63) u127 127),Z1321,Z1321⟩,⟨(R u109 Z2122 109),Z6252,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2853,(R (R Z6944 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z607,(R Z4576 u100 100),Z607,Z607⟩,⟨(R u124 Z1455 124),Z5567,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R Z2266 u60 60),Z6470,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R u124 Z3099 124) u128 128),Z7314,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,Z7524,(R u65 Z62 65)⟩,⟨(R u20 Z1002 20),(R (R (R Z4900 u63 63) u72 72) u127 127),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1733,(R (R (R Z5785 u63 63) u100 100) u127 127),Z1733,Z1733⟩,⟨(R u113 Z2508 113),(R Z6755 u4 4),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z303,Z3793,Z7741,Z303⟩,⟨Z1197,Z5118,Z1197,Z1197⟩,⟨Z1969,Z6070,Z1969,Z1969⟩,⟨Z2734,(R Z6834 u4 4),Z2734,Z2734⟩⟩,⟨⟨Z512,Z4211,Z512,Z512⟩,⟨Z1349,Z5439,Z1349,Z1349⟩,⟨Z2175,(R (R Z6309 u16 16) u80 80),Z2175,Z2175⟩,⟨Z2882,(R (R Z7068 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4691 u63 63) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1489 93),(R Z5612 u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2302 45),Z6528,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3320,(R (R Z7408 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3637,Z7580,(R u1 Z103 1)⟩,⟨Z1095,(R Z4969 u100 100),Z1095,Z1095⟩,⟨(R Z1786 u39 39),(R (R Z5859 u63 63) u127 127),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2525 49),(R Z6774 u4 4),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z374 u4 4) u16 16),Z3861,(R (R Z374 u4 4) u16 16),(R (R Z374 u4 4) u16 16)⟩,⟨Z1215,(R (R Z5164 u63 63) u127 127),Z1215,Z1215⟩,⟨(R u103 Z2015 103),Z6130,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2776,(R Z6854 u4 4),Z2776,Z2776⟩⟩,⟨⟨Z548,Z4378,Z548,Z548⟩,⟨Z1381,(R (R Z5480 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2209,(R (R Z6344 u16 16) u80 80),Z2209,Z2209⟩,⟨Z2942,Z7112,Z2942,Z2942⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4750 u63 63) u72 72) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1505 29),(R Z5653 u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2323 109),Z6564,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3394,(R (R Z7427 u16 16) u80 80),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3677,Z7643,(R (R Z191 u84 84) u100 100)⟩,⟨Z1133,Z5008,Z1133,Z1133⟩,⟨Z1832,(R Z5984 u4 4),Z1832,Z1832⟩,⟨(R u113 Z2558 113),(R Z6794 u4 4),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z463,(R Z4014 u72 72),Z463,Z463⟩,⟨(R u29 Z1260 29),Z5242,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2046,Z6194,Z2046,Z2046⟩,⟨(R u103 Z2829 103),(R Z6878 u4 4),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z569,Z4487,Z569,Z569⟩,⟨Z1416,(R Z5532 u100 100),Z1416,Z1416⟩,⟨Z2237,Z6416,Z2237,Z2237⟩,⟨(R (R Z3020 u60 60) u63 63),Z7227,(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨Z908,(R Z4806 u72 72),Z908,Z908⟩,⟨(R u29 Z1556 29),(R (R Z5692 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2356 109),Z6654,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3456,(R (R Z7447 u16 16) u80 80),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3528,(R (R Z7486 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z983 u84 84),(R (R Z4862 u72 72) u100 100),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5749 u63 63) u127 127),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2466,(R Z6732 u4 4),Z2466,Z2466⟩⟩,⟨⟨Z283,Z3756,Z7702,Z283⟩,⟨Z1173,Z5064,Z1173,Z1173⟩,⟨Z1947,Z6036,Z1947,Z1947⟩,⟨(R u113 Z2617 113),(R Z6821 u4 4),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z500,(R Z4152 u100 100),Z500,Z500⟩,⟨Z1328,(R (R Z5297 u63 63) u127 127),Z1328,Z1328⟩,⟨Z2151,Z6276,Z2151,Z2151⟩,⟨(R u64 Z2857 64),Z6965,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z614 u80 80),Z4595,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1470 29),(R (R Z5576 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2272,Z6478,Z2272,Z2272⟩,⟨(R (R u124 Z3103 124) u128 128),Z7357,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3593,Z7532,(R u65 Z66 65)⟩,⟨(R u20 Z1011 20),Z4916,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1755,Z5802,Z1755,Z1755⟩,⟨(R u113 Z2512 113),(R Z6759 u4 4),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z340,Z3811,Z7751,Z340⟩,⟨Z1201,(R (R Z5137 u63 63) u127 127),Z1201,Z1201⟩,⟨Z1973,Z6082,Z1973,Z1973⟩,⟨Z2744,(R Z6841 u4 4),Z2744,Z2744⟩⟩,⟨⟨Z520,(R (R Z4252 u63 63) u127 127),Z520,Z520⟩,⟨Z1355,Z5455,Z1355,Z1355⟩,⟨Z2180,(R (R Z6316 u16 16) u80 80),Z2180,Z2180⟩,⟨Z2889,(R (R Z7074 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨Z714,(R (R Z4707 u63 63) u127 127),Z714,Z714⟩,⟨(R u93 Z1493 93),Z5620,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2310 45),Z6540,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3327,(R (R Z7413 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,Z7594,(R u65 Z117 65)⟩,⟨Z1114,Z4979,Z1114,Z1114⟩,⟨(R Z1791 u39 39),(R Z5958 u4 4),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2530 49),(R (R (R Z6781 u4 4) u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z378 u4 4) u16 16),Z3875,(R (R Z378 u4 4) u16 16),(R (R Z378 u4 4) u16 16)⟩,⟨(R u20 Z1220 20),(R (R Z5182 u63 63) u127 127),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u103 Z2024 103),Z6152,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2783,(R Z6859 u4 4),Z2783,Z2783⟩⟩,⟨⟨Z555,(R (R Z4420 u63 63) u127 127),Z555,Z555⟩,⟨Z1394,Z5494,Z1394,Z1394⟩,⟨Z2217,Z6356,Z2217,Z2217⟩,⟨(R u62 Z2964 62),(R (R Z7190 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4761 u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5659,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2328 109),Z6580,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3413,(R (R Z7432 u16 16) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3691,Z7649,(R u65 Z221 65)⟩,⟨Z1140,(R Z5016 u100 100),Z1140,Z1140⟩,⟨(R u45 Z1880 45),(R Z5992 u4 4),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2577 49),(R Z6799 u4 4),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z472,(R (R (R Z4046 u63 63) u72 72) u127 127),Z472,Z472⟩,⟨(R u93 Z1286 93),Z5249,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2050,Z6208,Z2050,Z2050⟩,⟨Z2841,(R (R Z6917 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R (R Z587 u4 4) u16 16),(R (R Z4512 u63 63) u127 127),(R (R Z587 u4 4) u16 16),(R (R Z587 u4 4) u16 16)⟩,⟨(R u20 Z1424 20),Z5537,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2241,Z6426,Z2241,Z2241⟩,⟨(R u124 Z3034 124),Z7241,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z929,(R (R (R Z4812 u63 63) u72 72) u127 127),Z929,Z929⟩,⟨(R u93 Z1580 93),(R (R Z5704 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2362 109),Z6680,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3463,(R (R Z7454 u16 16) u80 80),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3491,(R (R Z7462 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z934,(R Z4831 u72 72),Z934,Z934⟩,⟨(R u93 Z1593 93),Z5720,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2395 45),(R (R (R Z6716 u4 4) u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z249,Z3713,Z7660,Z249⟩,⟨Z1146,Z5037,Z1146,Z1146⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6002 u4 4),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2590 49),(R Z6807 u4 4),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z483,(R (R Z4117 u63 63) u127 127),Z483,Z483⟩,⟨Z1304,Z5264,Z1304,Z1304⟩,⟨Z2070,Z6222,Z2070,Z2070⟩,⟨Z2846,(R (R Z6935 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z594,Z4530,Z594,Z594⟩,⟨Z1442,(R Z5545 u100 100),Z1442,Z1442⟩,⟨Z2247,Z6440,Z2247,Z2247⟩,⟨(R u124 Z3086 124),Z7284,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨Z35,Z3540,Z7495,Z35⟩,⟨(R u20 Z990 20),(R Z4872 u72 72),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5769 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6741 u4 4),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R Z294 u72 72),Z3763,Z7715,(R Z294 u72 72)⟩,⟨Z1182,Z5096,Z1182,Z1182⟩,⟨Z1956,Z6052,Z1956,Z1956⟩,⟨(R u124 Z2665 124),(R Z6826 u4 4),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z505,(R (R Z4187 u63 63) u127 127),Z505,Z505⟩,⟨Z1336,Z5420,Z1336,Z1336⟩,⟨Z2159,(R (R Z6297 u16 16) u80 80),Z2159,Z2159⟩,⟨Z2869,Z6996,Z2869,Z2869⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4619 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1478 29),(R (R Z5597 u63 63) u127 127),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2281,Z6500,Z2281,Z2281⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7400 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3615,Z7549,(R u65 Z71 65)⟩,⟨(R u29 Z1056 29),Z4932,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1760 u100 100),(R (R Z5813 u63 63) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2517 113),(R Z6767 u4 4),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3823,Z7776,(R u103 Z345 103)⟩,⟨(R u20 Z1206 20),(R Z5148 u100 100),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u103 Z2006 103),(R (R Z6110 u16 16) u80 80),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u62 Z2754 62),(R Z6846 u4 4),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z541,Z4334,Z541,Z541⟩,⟨Z1360,(R Z5468 u100 100),Z1360,Z1360⟩,⟨Z2186,(R (R Z6326 u16 16) u80 80),Z2186,Z2186⟩,⟨(R u49 Z2908 49),Z7084,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4733 u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1498 93),Z5634,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2316 109),Z6550,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3372,(R (R Z7418 u16 16) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3654,Z7613,(R u65 Z128 65)⟩,⟨Z1120,Z4991,Z1120,Z1120⟩,⟨Z1820,(R (R (R Z5970 u4 4) u16 16) u80 80),Z1820,Z1820⟩,⟨(R u113 Z2551 113),(R (R (R Z6786 u4 4) u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3881,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1242,Z5215,Z1242,Z1242⟩,⟨(R u103 Z2029 103),(R (R Z6174 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2810 u39 39),(R Z6865 u4 4),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z560,Z4450,Z560,Z560⟩,⟨Z1408,Z5510,Z1408,Z1408⟩,⟨Z2224,Z6378,Z2224,Z2224⟩,⟨(R u124 Z2976 124),(R (R Z7196 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4773 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),(R Z5668 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2333 45),Z6610,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3434,(R (R Z7438 u16 16) u80 80),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,(R (R Z7471 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u20 Z943 20),(R (R (R Z4848 u63 63) u72 72) u127 127),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R Z1627 u16 16),Z5734,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6720 u4 4),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z261,Z3719,Z7670,Z261⟩,⟨Z1155,Z5043,Z1155,Z1155⟩,⟨Z1930,(R Z6012 u4 4),Z1930,Z1930⟩,⟨(R u113 Z2604 113),(R Z6811 u4 4),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z491,Z4122,Z491,Z491⟩,⟨Z1315,(R (R (R Z5276 u63 63) u100 100) u127 127),Z1315,Z1315⟩,⟨(R u109 Z2115 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2850,(R (R Z6939 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨Z601,(R (R Z4552 u63 63) u127 127),Z601,Z601⟩,⟨(R u124 Z1449 124),Z5554,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2255,Z6460,Z2255,Z2255⟩,⟨(R u124 Z3093 124),(R (R Z7300 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3564,Z7516,(R u1 Z43 1)⟩,⟨(R u20 Z996 20),(R (R (R Z4893 u63 63) u72 72) u127 127),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5775 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2505 49),(R Z6752 u4 4),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z298,Z3771,Z7734,Z298⟩,⟨Z1194,(R (R Z5114 u63 63) u127 127),Z1194,Z1194⟩,⟨Z1965,Z6062,Z1965,Z1965⟩,⟨(R u113 Z2708 113),(R Z6831 u4 4),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z509,Z4203,Z509,Z509⟩,⟨Z1346,Z5434,Z1346,Z1346⟩,⟨Z2165,(R (R Z6304 u16 16) u80 80),Z2165,Z2165⟩,⟨Z2876,Z7011,Z2876,Z2876⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4672 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1486 93),(R Z5608 u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2297 45),Z6516,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3317,(R (R Z7404 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,Z7568,(R u1 Z100 1)⟩,⟨(R u93 Z1077 93),Z4962,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1765,(R (R Z5846 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2522,(R Z6771 u4 4),Z2522,Z2522⟩⟩,⟨⟨Z357,Z3848,Z7823,Z357⟩,⟨Z1211,Z5158,Z1211,Z1211⟩,⟨(R u103 Z2010 103),Z6122,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2770,(R Z6851 u4 4),Z2770,Z2770⟩⟩,⟨⟨Z545,(R (R Z4366 u63 63) u127 127),Z545,Z545⟩,⟨Z1369,Z5475,Z1369,Z1369⟩,⟨Z2197,(R (R Z6334 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u113 Z2933 113),Z7095,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4740 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1502 29),Z5643,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2320 109),Z6558,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3385,(R (R Z7424 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3672,Z7635,(R (R Z188 u72 72) u84 84)⟩,⟨Z1125,(R Z5002 u100 100),Z1125,Z1125⟩,⟨Z1826,(R Z5977 u4 4),Z1826,Z1826⟩,⟨(R u113 Z2555 113),(R (R (R Z6790 u4 4) u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z455,(R Z4007 u72 72),Z455,Z455⟩,⟨(R (R Z1253 u72 72) u84 84),Z5224,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2043,Z6188,Z2043,Z2043⟩,⟨(R u103 Z2819 103),(R Z6871 u4 4),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z564,Z4470,Z564,Z564⟩,⟨Z1413,(R Z5522 u100 100),Z1413,Z1413⟩,⟨Z2232,Z6408,Z2232,Z2232⟩,⟨Z2992,Z7209,Z2992,Z2992⟩⟩,⟨⟨Z883,(R Z4802 u72 72),Z883,Z883⟩,⟨Z1553,Z5676,Z1553,Z1553⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6640,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3452,(R (R Z7444 u16 16) u80 80),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3510,(R (R Z7477 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z979,(R (R (R Z4858 u63 63) u72 72) u127 127),Z979,Z979⟩,⟨(R Z1654 u128 128),(R (R Z5742 u63 63) u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u64 Z2441 64),(R Z6725 u4 4),(R u64 Z2441 64),(R u64 Z2441 64)⟩⟩,⟨⟨Z270,Z3735,Z7692,Z270⟩,⟨Z1170,(R (R Z5053 u63 63) u127 127),Z1170,Z1170⟩,⟨Z1943,(R Z6024 u4 4),Z1943,Z1943⟩,⟨(R u113 Z2614 113),(R Z6818 u4 4),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z497,Z4142,Z497,Z497⟩,⟨Z1322,Z5292,Z1322,Z1322⟩,⟨Z2133,Z6254,Z2133,Z2133⟩,⟨(R u64 Z2854 64),Z6948,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z611,(R (R (R Z4586 u63 63) u100 100) u127 127),Z611,Z611⟩,⟨(R u124 Z1458 124),Z5568,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R Z2268 u60 60),Z6472,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7321,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,Z7525,(R u65 Z63 65)⟩,⟨(R u20 Z1004 20),Z4906,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1735,Z5797,Z1735,Z1735⟩,⟨(R u113 Z2509 113),(R Z6756 u4 4),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z306,Z3794,Z7742,Z306⟩,⟨Z1198,Z5122,Z1198,Z1198⟩,⟨Z1970,Z6074,Z1970,Z1970⟩,⟨Z2737,(R Z6836 u4 4),Z2737,Z2737⟩⟩,⟨⟨Z515,Z4227,Z515,Z515⟩,⟨Z1350,(R (R Z5442 u63 63) u127 127),Z1350,Z1350⟩,⟨Z2176,(R (R Z6310 u16 16) u80 80),Z2176,Z2176⟩,⟨Z2885,(R (R Z7069 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4692 u63 63) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1490 93),(R Z5613 u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2303 45),Z6534,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3323,(R (R Z7409 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,Z7582,(R u1 Z104 1)⟩,⟨Z1107,Z4972,Z1107,Z1107⟩,⟨(R Z1787 u39 39),(R (R Z5865 u63 63) u127 127),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2526 49),(R Z6776 u4 4),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z375 u4 4) u16 16),Z3866,(R (R Z375 u4 4) u16 16),(R (R Z375 u4 4) u16 16)⟩,⟨Z1217,Z5173,Z1217,Z1217⟩,⟨(R u103 Z2016 103),Z6132,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2779,(R Z6856 u4 4),Z2779,Z2779⟩⟩,⟨⟨Z550,(R Z4384 u100 100),Z550,Z550⟩,⟨Z1382,Z5489,Z1382,Z1382⟩,⟨Z2210,Z6349,Z2210,Z2210⟩,⟨Z2946,Z7122,Z2946,Z2946⟩⟩,⟨⟨(R Z771 u80 80),(R Z4755 u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1506 29),Z5654,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2324 109),Z6574,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3395,(R (R Z7428 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),Z3679,Z7644,(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨Z1134,(R (R Z5011 u63 63) u127 127),Z1134,Z1134⟩,⟨Z1835,(R Z5986 u4 4),Z1835,Z1835⟩,⟨Z2574,(R Z6795 u4 4),Z2574,Z2574⟩⟩,⟨⟨Z465,(R Z4016 u72 72),Z465,Z465⟩,⟨(R u29 Z1261 29),(R (R Z5246 u63 63) u127 127),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2047,Z6198,Z2047,Z2047⟩,⟨(R u103 Z2832 103),(R (R Z6886 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z575,Z4493,Z575,Z575⟩,⟨(R u20 Z1418 20),Z5533,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2238,Z6418,Z2238,Z2238⟩,⟨(R u124 Z3028 124),Z7230,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z926,(R Z4807 u72 72),Z926,Z926⟩,⟨(R u29 Z1564 29),Z5693,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2357 109),Z6656,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3458,(R (R Z7448 u16 16) u80 80),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3530,Z7489,(R u65 Z30 65)⟩,⟨(R Z984 u84 84),(R (R Z4863 u72 72) u100 100),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5754 u100 100),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2472,(R (R (R Z6733 u4 4) u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z290,Z3758,Z7705,Z290⟩,⟨Z1177,(R (R Z5072 u63 63) u127 127),Z1177,Z1177⟩,⟨Z1948,(R (R Z6042 u16 16) u80 80),Z1948,Z1948⟩,⟨Z2628,(R Z6822 u4 4),Z2628,Z2628⟩⟩,⟨⟨Z501,Z4154,Z501,Z501⟩,⟨Z1329,Z5298,Z1329,Z1329⟩,⟨Z2152,Z6280,Z2152,Z2152⟩,⟨(R u64 Z2858 64),Z6987,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z615,Z4603,Z615,Z615⟩,⟨(R u29 Z1471 29),(R (R Z5580 u63 63) u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u124 Z2274 124),Z6480,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R u124 Z3104 124) u128 128),Z7362,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3594,Z7533,(R u65 Z67 65)⟩,⟨(R u20 (R Z1014 u4 4) 20),Z4917,(R u20 (R Z1014 u4 4) 20),(R u20 (R Z1014 u4 4) 20)⟩,⟨Z1756,Z5803,Z1756,Z1756⟩,⟨(R u113 Z2513 113),(R Z6760 u4 4),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3816,Z7760,(R u103 Z341 103)⟩,⟨(R u20 Z1202 20),Z5139,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1974,Z6084,Z1974,Z1974⟩,⟨(R u62 Z2748 62),(R Z6842 u4 4),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z522,Z4314,Z522,Z522⟩,⟨Z1356,Z5459,Z1356,Z1356⟩,⟨Z2182,(R (R Z6318 u16 16) u80 80),Z2182,Z2182⟩,⟨(R Z2890 u128 128),(R (R Z7075 u16 16) u80 80),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z715,(R (R Z4708 u63 63) u127 127),Z715,Z715⟩,⟨(R u93 Z1494 93),Z5621,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6542,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3328,(R (R Z7414 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3647,Z7599,(R u65 Z118 65)⟩,⟨Z1116,Z4980,Z1116,Z1116⟩,⟨(R u103 Z1808 103),(R Z5960 u4 4),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2531 49),(R (R (R Z6782 u4 4) u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z379 u4 4) u16 16),Z3876,(R (R Z379 u4 4) u16 16),(R (R Z379 u4 4) u16 16)⟩,⟨Z1221,(R (R Z5186 u63 63) u127 127),Z1221,Z1221⟩,⟨(R u103 Z2025 103),Z6154,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z2784 u126 126),(R Z6860 u4 4),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z556,Z4422,Z556,Z556⟩,⟨Z1395,Z5495,Z1395,Z1395⟩,⟨Z2219,Z6362,Z2219,Z2219⟩,⟨(R u62 Z2965 62),(R (R Z7191 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z776,(R Z4763 u72 72),Z776,Z776⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5662 u63 63) u127 127),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2329,Z6602,Z2329,Z2329⟩,⟨Z3417,(R (R Z7434 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3707,Z7652,(R u65 Z227 65)⟩,⟨Z1142,(R Z5017 u100 100),Z1142,Z1142⟩,⟨(R Z1894 u39 39),(R Z5994 u4 4),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2578 49),(R Z6800 u4 4),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z475,(R (R (R Z4047 u63 63) u72 72) u127 127),Z475,Z475⟩,⟨(R u93 Z1287 93),Z5253,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2053 u39 39),Z6210,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u64 Z2842 64),Z6927,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4515 u100 100),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1425,Z5538,Z1425,Z1425⟩,⟨Z2242,Z6428,Z2242,Z2242⟩,⟨(R u124 Z3035 124),Z7242,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z930 u84 84),(R Z4815 u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1581 93),(R Z5710 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2364 109),Z6692,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3464,(R (R Z7455 u16 16) u80 80),Z3464,Z3464⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34836 ok34836)
