import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s37390 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244301) (lf 130854232637496) (lf 57349)) (node (lf 1269899) (lf 810742501865848876) (lf 1269899) (lf 1269899)) (node (lf 175926223028280) (lf 7379481342685233922078) (lf 175926223028280) (lf 175926223028280)) (node (lf 140752589619408) (lf 891802896575283236) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 13355901063) (lf 3440955) (lf 1153040262869221412) (lf 13355901063)) (node (lf 22542605918217) (lf 1080969474624847936) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 1008923970718318632) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 6789149491433807593480) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731956871) (lf 3285391) (lf 9002893914660080746552) (lf 9731956871)) (node (lf 131403384938639) (lf 7379472327789397770256) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513271052884049936) (lf 8855446057362144362542) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 13577312605488510992464) (lf 6789077437138304417806) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 954846693886673028) (lf 810731499300347928) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638441930791) (lf 7084324427007554584600) (lf 34638441930791) (lf 34638441930791)) (node (lf 118211661586583) (lf 828747552714588168) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249001657) (lf 135249997512726) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 1597575) (lf 3375389) (lf 127557308317776) (lf 1597575)) (node (lf 104464276209814) (lf 864786790262095907) (lf 104464276209814) (lf 104464276209814)) (node (lf 1153027620231119024) (lf 1008893184392478750) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925351) (lf 1071957876786708536) (lf 1925351) (lf 1925351))) (node (node (lf 110511187370119) (lf 3293509) (lf 1107982276497424422) (lf 110511187370119)) (node (lf 90068884478223274941366282) (lf 1080980466318344227) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107668906183) (lf 864785690750533676) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789388489) (lf 7305793433487435923464) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 44531361882121) (lf 3342711) (lf 7969930296323065118788) (lf 44531361882121)) (node (lf 132504104607889) (lf 7822230214356251344912) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709085524113) (lf 7896161325630509187124) (lf 123709085524113) (lf 123709085524113)) (node (lf 132506789224625) (lf 7969732108252646506510) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 47832447049751) (lf 1008889885857439768) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772813353) (lf 7379508360984463310872) (lf 31339772813353) (lf 31339772813353)) (node (lf 48933972287513) (lf 1071941932861472780) (lf 48933972287513) (lf 48933972287513)) (node (lf 1153056760913395896) (lf 140749300744214) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 4630683653) (lf 3309861) (lf 17181818990) (lf 4630683653)) (node (lf 88255274414894044227608610) (lf 954862082686738484) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 14295834821) (lf 8855446048566051340318) (lf 14295834821) (lf 14295834821)) (node (lf 7315693637) (lf 5534662808028219293704) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 3539285) (lf 1153040263003439142) (lf 11476787339)) (node (lf 130304007577771) (lf 6346364587667236257808) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262138234951729288) (lf 8265096202707324796972) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507057873069) (lf 1153049057083326472) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 936845489248256136) (lf 711647910458277904) (lf 1153040265822011472) (lf 936845489248256136)) (node (lf 16308920467) (lf 7896107262643771342864) (lf 16308920467) (lf 16308920467)) (node (lf 64327135043605) (lf 1008922871206674486) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679221) (lf 108861583835156) (lf 7852679221) (lf 7852679221))) (node (node (lf 963857191810515078) (lf 864777994370547742) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 516147) (lf 7822320290746845429784) (lf 516147) (lf 516147)) (node (lf 119311307448473) (lf 747682760227078164) (lf 119311307448473) (lf 119311307448473)) (node (lf 16510730430) (lf 127554355527716) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 2617319431) (lf 3359023) (lf 8560118002699601379364) (lf 2617319431)) (node (lf 30239321546759) (lf 123151745310774) (lf 30239321546759) (lf 30239321546759)) (node (lf 15503909063) (lf 109955995058216) (lf 15503909063) (lf 15503909063)) (node (lf 1892455) (lf 107761266884616) (lf 1892455) (lf 1892455))) (node (node (lf 11610988677) (lf 3539297) (lf 140750777352262) (lf 11610988677)) (node (lf 1433647) (lf 7822131135164449013776) (lf 1433647) (lf 1433647)) (node (lf 129757137633420) (lf 1008901980485500974) (lf 129757137633420) (lf 129757137633420)) (node (lf 16175194343) (lf 17181016076) (lf 16175194343) (lf 16175194343))) (node (node (lf 1677893637) (lf 963849490866135056) (lf 1677893637) (lf 1677893637)) (node (lf 134702322573477) (lf 7822131139562495524888) (lf 134702322573477) (lf 134702322573477)) (node (lf 9002984002601856041108) (lf 8265096218100487585864) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1684411689229533238) (lf 9002839851673342902292) (lf 1684411689229533238) (lf 1684411689229533238))) (node (node (lf 101715094462613) (lf 1080950779504255006) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559213) (lf 954849988058611742) (lf 12953559213) (lf 12953559213)) (node (lf 6510338079) (lf 11007123492) (lf 6510338079) (lf 6510338079)) (node (lf 3293443) (lf 12349472824) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 548875) (lf 3408145) (lf 114362363281476) (lf 548875)) (node (lf 19059081228) (lf 954857684640227372) (lf 19059081228) (lf 19059081228)) (node (lf 175926223028280) (lf 8855220868584682405918) (lf 175926223028280) (lf 175926223028280)) (node (lf 827427) (lf 140748495478820) (lf 827427) (lf 827427))) (node (node (lf 22541666230281) (lf 3350935) (lf 9076843009546522525732) (lf 22541666230281)) (node (lf 57727112241161) (lf 954873085252239432) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333810761) (lf 783720896786710572) (lf 57730333810761) (lf 57730333810761)) (node (lf 15503777959) (lf 1153012773199069192) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938911371) (lf 3482023) (lf 8560226100085774745656) (lf 96217938911371)) (node (lf 8781505959783715651726) (lf 8855211853688846254096) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1974481) (lf 963869282075590708) (lf 1974481) (lf 1974481)) (node (lf 132507192107241) (lf 11812323342) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 954862087250813060) (lf 864774695634100248) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 30239992635415) (lf 8264916047727113371672) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108004270019068054) (lf 1044920334828765192) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17248985321) (lf 6789140491931134230550) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1335443) (lf 3490077) (lf 127557845188696) (lf 1335443)) (node (lf 303139) (lf 963865988708352046) (lf 303139) (lf 303139)) (node (lf 581699) (lf 7896071241543333707806) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 1098986071620747332) (lf 1990891) (lf 1990891))) (node (node (lf 110511187435657) (lf 3227975) (lf 7969822193439333613606) (lf 110511187435657)) (node (lf 11745452171) (lf 1008923970718318627) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035269) (lf 1008900880973873196) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 1153029265873731592) (lf 1925227) (lf 1925227))) (node (node (lf 97316511015053) (lf 3375485) (lf 8781623064364780814404) (lf 97316511015053)) (node (lf 8855301943827497320592) (lf 864770297587744784) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5839151123) (lf 8855401024664405458996) (lf 5839151123) (lf 5839151123)) (node (lf 9445818464106941382832) (lf 1153011674090078222) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 87421443301523) (lf 1080953530968047640) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772715033) (lf 8855247886883911794712) (lf 31339772715033) (lf 31339772715033)) (node (lf 12691792317210438467608) (lf 10403037198) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 25502318700) (lf 1153029266813255702) (lf 25502318700) (lf 25502318700)))) (node (node (node (lf 11074084997) (lf 3227943) (lf 792724804888477732) (lf 11074084997)) (node (lf 99517413499013) (lf 1008905283517022260) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369674949) (lf 1080958476085461032) (lf 15369674949) (lf 15369674949)) (node (lf 6778560549) (lf 81372987424776) (lf 6778560549) (lf 6778560549))) (node (node (lf 3020005387) (lf 3293529) (lf 1153051258119880742) (lf 3020005387)) (node (lf 130304007577765) (lf 7084234350616960499728) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832771269) (lf 8855446056262632734764) (lf 14832771269) (lf 14832771269)) (node (lf 16175177901) (lf 6051171644292049518604) (lf 16175177901) (lf 16175177901))) (node (node (lf 3422740499) (lf 783715955024183312) (lf 1153055659521900632) (lf 3422740499)) (node (lf 64325255864371) (lf 8265096187314162008080) (lf 64325255864371) (lf 64325255864371)) (node (lf 12544308434414017740820) (lf 1080987063388209206) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443662549) (lf 130851816718356) (lf 16443662549) (lf 16443662549))) (node (node (lf 48929945346069) (lf 954849988058570782) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564861) (lf 7896161310237346398232) (lf 1564861) (lf 1564861)) (node (lf 14564270233) (lf 972862741596012564) (lf 14564270233) (lf 14564270233)) (node (lf 17248952545) (lf 135250937036836) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4764852231) (lf 3506479) (lf 7969876235535350530084) (lf 4764852231)) (node (lf 56628003266567) (lf 900825483422752832) (lf 56628003266567) (lf 56628003266567)) (node (lf 44535120453701) (lf 900825483422728232) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 130851011411976) (lf 7047274535) (lf 7047274535))) (node (node (lf 25840603766799) (lf 3342691) (lf 140751448440912) (lf 25840603766799)) (node (lf 11142112669538808283150) (lf 810727101253877776) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16040648847) (lf 7896071250339426730030) (lf 16040648847) (lf 16040648847)) (node (lf 1958123) (lf 7305649320498383061004) (lf 1958123) (lf 1958123))) (node (node (lf 3556941829) (lf 1008885487810928656) (lf 3556941829) (lf 3556941829)) (node (lf 134702591025301) (lf 783709901133512728) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106587207) (lf 8855446071655795523656) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880279) (lf 9003056024455457079316) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715094446217) (lf 10939187240) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362592303) (lf 6420241643651337650206) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457315920) (lf 13154607172) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3416479) (lf 14496956504) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1106053) (lf 3490067) (lf 135253084520516) (lf 1106053)) (node (lf 1288063580368977934) (lf 1008900885470511148) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 106115557171377) (lf 7822230222052832739358) (lf 106115557171377) (lf 106115557171377)) (node (lf 876611) (lf 972868789379727398) (lf 876611) (lf 876611))) (node (node (lf 79790579942186610048679940) (lf 3473729) (lf 1153055656032239652) (lf 79790579942186610048679940)) (node (lf 57728185999369) (lf 1080973872671359048) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135164195684672269221896) (lf 7895990184446622285868) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282160193960349040680) (lf 972874285662797832) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10671480967) (lf 3277173) (lf 1153040264211398712) (lf 10671480967)) (node (lf 97318524526737) (lf 7379481334988652527632) (lf 97318524526737) (lf 97318524526737)) (node (lf 15101206673) (lf 7822284277342989189172) (lf 15101206673) (lf 15101206673)) (node (lf 141303419363505) (lf 127552879132686) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 47830433718291) (lf 900803493190197272) (lf 47830433718291) (lf 47830433718291)) (node (lf 93694038668630720082395158) (lf 7084333434206809341976) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348821) (lf 698139315498287116) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443580601) (lf 8781388851895389683734) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 872488965) (lf 3440927) (lf 17181638744) (lf 872488965)) (node (lf 1351843) (lf 1008913530592428078) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 7896107270340352737310) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 1071965573368102982) (lf 1990819) (lf 1990819))) (node (node (lf 900803497552822404) (lf 3457353) (lf 1153029267886997542) (lf 900803497552822404)) (node (lf 59926403964941) (lf 1080981565829988419) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595131529) (lf 7896071249239915102252) (lf 128106595131529) (lf 128106595131529)) (node (lf 130857723322538) (lf 1153030365385375752) (lf 130857723322538) (lf 130857723322538))) (node (node (lf 97316510998665) (lf 3473789) (lf 1153055658179723332) (lf 97316510998665)) (node (lf 3691421747) (lf 1008885487811084304) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 963875879145439286) (lf 16309215443) (lf 16309215443)) (node (lf 7852679219) (lf 82473304375316) (lf 7852679219) (lf 7852679219))) (node (node (lf 118207768879239) (lf 774708756708950046) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953443865) (lf 963853888912801816) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564384981) (lf 882790748645785614) (lf 14564384981) (lf 14564384981)) (node (lf 17249001711) (lf 1153051257046138902) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 13221601413) (lf 3457321) (lf 8707610890496253411364) (lf 13221601413)) (node (lf 810742502000967812) (lf 105564055535670) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1630279) (lf 954858784151683112) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 792716006916276232) (lf 15638241445) (lf 15638241445))) (node (node (lf 3020005381) (lf 3539291) (lf 936849889374634040) (lf 3020005381)) (node (lf 130304812884133) (lf 8264825971336519286800) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832771213) (lf 7822230230848925761582) (lf 14832771213) (lf 14832771213)) (node (lf 62129856929839) (lf 90169349013516) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14161191059) (lf 89619861782544) (lf 14161191059) (lf 14161191059)) (node (lf 31339638464533) (lf 8855446040869469945872) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510599237829) (lf 8855337980866691924032) (lf 121510599237829) (lf 121510599237829)) (node (lf 16443416757) (lf 6789140490831622602772) (lf 16443416757) (lf 16443416757))) (node (node (lf 31337759285257) (lf 963857187447529502) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564851) (lf 8855401009271242670104) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 10403102742) (lf 1810643) (lf 1810643)) (node (lf 17248821441) (lf 107763280150566) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9597689991) (lf 3408183) (lf 9002893903664964468772) (lf 9597689991)) (node (lf 88859811120682653817520134) (lf 954868679756505152) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852103) (lf 1080969471201902632) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798663) (lf 6125057697579801018376) (lf 7986798663) (lf 7986798663))) (node (node (lf 9961448974183116652550) (lf 3309929) (lf 1062977067220303976) (lf 9961448974183116652550)) (node (lf 11142328850567594819598) (lf 954842291477217296) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15973613710) (lf 7896107279136445759534) (lf 15973613710) (lf 15973613710)) (node (lf 16040911023) (lf 1153011673955860492) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516071190675) (lf 1080953530431176720) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 900803493189976088) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254295) (lf 8855446079352376918102) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880279) (lf 101165136543766) (lf 16577880279) (lf 16577880279))) (node (node (lf 828746454143238280) (lf 116559171977256) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228243487) (lf 7379472335485979164702) (lf 4228243487) (lf 4228243487)) (node (lf 123709890961617) (lf 15570526312) (lf 123709890961617) (lf 123709890961617)) (node (lf 3547567) (lf 16376004724) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3277079) (lf 127556637229126) (lf 1597573)) (node (lf 10551960982613777367054) (lf 810743593928343587) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 869299194305118384) (lf 864777994169139230) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892581) (lf 17181311131) (lf 1892581) (lf 1892581))) (node (node (lf 79791760605869320014209030) (lf 3178821) (lf 936845490657034278) (lf 79791760605869320014209030)) (node (lf 1400875) (lf 963886881576763476) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 7822230229749414133804) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282160193960214593576) (lf 7674674271766769500168) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1187857) (lf 3228023) (lf 1153055657374416952) (lf 1187857)) (node (lf 132503030849681) (lf 8855220860888101011472) (lf 132503030849681) (lf 132503030849681)) (node (lf 14027399313) (lf 7822320306140008218676) (lf 14027399313) (lf 14027399313)) (node (lf 141303419347121) (lf 792723703900438542) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 30238650327059) (lf 954870333587488792) (lf 30238650327059) (lf 30238650327059)) (node (lf 93696104730989123407757334) (lf 8264925054926368129048) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348761) (lf 828747552983023628) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248755897) (lf 828759098526203926) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 1409392645) (lf 3178789) (lf 135255768875116) (lf 1409392645)) (node (lf 1351717) (lf 864790095440904244) (lf 1351717) (lf 1351717)) (node (lf 11953868501719538221060) (lf 8265096195010743402526) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7852597349) (lf 1098997066737025112) (lf 7852597349) (lf 7852597349))) (node (node (lf 1006739467) (lf 3178833) (lf 7969930279830390702118) (lf 1006739467)) (node (lf 1351139264859291660) (lf 1080987063388209219) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 128107668906121) (lf 7896107278036934131756) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584194661) (lf 8560262102494514708488) (lf 7584194661) (lf 7584194661))) (node (node (lf 792713258540826760) (lf 116559171977283) (lf 1153051260267364422) (lf 792713258540826760)) (node (lf 7717969971) (lf 7896071233846752313360) (lf 7717969971) (lf 7717969971)) (node (lf 1744981) (lf 963880277192015926) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 91269397528596) (lf 16577880243) (lf 16577880243))) (node (node (lf 7895918115861830975622) (lf 89620801306654) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526453) (lf 7822284261949826400280) (lf 12953526453) (lf 12953526453)) (node (lf 119311441666201) (lf 1098963530759962638) (lf 119311441666201) (lf 119311441666201)) (node (lf 17181884654) (lf 107763145932836) (lf 17181884654) (lf 17181884654)))) (node (node (node (lf 7231862348606289805445) (lf 3326251) (lf 1044931881579905060) (lf 7231862348606289805445)) (node (lf 8412526040113556504708) (lf 117658683621430) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 954862082686615592) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 90169080578056) (lf 16443547845) (lf 16443547845))) (node (node (lf 11610988683) (lf 3440993) (lf 1071957878195994680) (lf 11610988683)) (node (lf 8707655931444491223180) (lf 6641539514444890226704) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129757137731780) (lf 864786790262161454) (lf 129757137731780) (lf 129757137731780)) (node (lf 1648378493627318318) (lf 118756651761676) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1220629) (lf 900827137522073616) (lf 1220629) (lf 1220629)) (node (lf 11363446580124630417428) (lf 6641539518842936737816) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 134704470204565) (lf 8265105220901695832128) (lf 134704470204565) (lf 134704470204565)) (node (lf 65428660084791) (lf 9076536755975767752724) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 10330573028832560988180) (lf 1008895937332641822) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1466523) (lf 810734797835272222) (lf 1466523) (lf 1466523)) (node (lf 15101305045) (lf 1044920335768289302) (lf 15101305045) (lf 15101305045)) (node (lf 3219847) (lf 127554489745446) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134610055) (lf 3211577) (lf 8560181053094384680996) (lf 10134610055)) (node (lf 1035923583015338118) (lf 1008911876090232867) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166964745) (lf 1080973869248479272) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577798375) (lf 8707601867903835865096) (lf 16577798375) (lf 16577798375))) (node (node (lf 96216999387275) (lf 3244397) (lf 140753864360052) (lf 96216999387275)) (node (lf 131403519221927) (lf 6420241635954756255760) (lf 131403519221927) (lf 131403519221927)) (node (lf 53331750363153) (lf 8265096203806836424750) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856946257) (lf 7969930265536739541004) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117108257235077) (lf 774708756306296856) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857885867424645268) (lf 1080947480969150488) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151126) (lf 698140414741495816) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577896665) (lf 127553416003606) (lf 16577896665) (lf 16577896665))) (node (node (lf 972878684850667656) (lf 123158389325864) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819226783) (lf 8855211861385427648542) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214430691536) (lf 2097307) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3293449) (lf 114361557975096) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 90117) (lf 3162383) (lf 135252279214136) (lf 90117)) (node (lf 19059081228) (lf 94568939175980) (lf 19059081228) (lf 19059081228)) (node (lf 175926223028280) (lf 7822203200455068467230) (lf 175926223028280) (lf 175926223028280)) (node (lf 843877) (lf 972867689868099620) (lf 843877) (lf 843877))) (node (node (lf 13356032135) (lf 3473723) (lf 8707908128071660404772) (lf 13356032135)) (node (lf 57727112241189) (lf 954873077803057187) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745221) (lf 1080981565829988392) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911015) (lf 8560036922513145774088) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938927759) (lf 3375473) (lf 1153029269094957112) (lf 96217938927759)) (node (lf 7010555477762724118670) (lf 7822194185559232315408) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396716473473078722576) (lf 864790088797044788) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1657386792662171728) (lf 8559964868217642598414) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 954862087250813074) (lf 810737553325326360) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 31339772698647) (lf 7379472332187444281368) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 882790748243132424) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577798361) (lf 17181098006) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 1204363) (lf 3391773) (lf 134154378182736) (lf 1204363)) (node (lf 104464276209806) (lf 900827139535339566) (lf 104464276209806) (lf 104464276209806)) (node (lf 1153027620096901296) (lf 1080950779504148510) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1990887) (lf 891820488761327684) (lf 1990887) (lf 1990887))) (node (node (lf 84122371432581) (lf 3342661) (lf 140749300875302) (lf 84122371432581)) (node (lf 11745468587) (lf 1080980469741125716) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125705) (lf 900814488306368556) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638241481) (lf 7674728314962298044424) (lf 15638241481) (lf 15638241481))) (node (node (lf 1224988445433233416) (lf 3449251) (lf 8560226106682844512324) (lf 1224988445433233416)) (node (lf 864788446912544912) (lf 7896017190651223769104) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 132505178546321) (lf 8265096207105371308084) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419117745) (lf 8560027918612425900046) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 47832446984199) (lf 1008895936929988632) (lf 47832446984199) (lf 47832446984199)) (node (lf 31339772813337) (lf 7822230218754297856024) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287234073) (lf 1098963530625744908) (lf 53332287234073) (lf 53332287234073)) (node (lf 1108019664322756792) (lf 7674674279463350894614) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 4630814725) (lf 3326245) (lf 135256305746036) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 963869282075574307) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15369576645) (lf 864785690750451752) (lf 15369576645) (lf 15369576645)) (node (lf 7315693605) (lf 78074452492296) (lf 7315693605) (lf 7315693605))) (node (node (lf 765696608578928779) (lf 3424599) (lf 8707908129171172032550) (lf 765696608578928779)) (node (lf 130303739125925) (lf 6420151563962208682000) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769480) (lf 8855392013067104190508) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726061) (lf 1153051256106614792) (lf 15906726061) (lf 15906726061))) (node (node (lf 936845489248239752) (lf 89619861667856) (lf 1153049061915164752) (lf 936845489248239752)) (node (lf 1089970077883973778) (lf 8265042144118633463824) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 12544308436063486623812) (lf 1080980466318344246) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7852564533) (lf 114359142055956) (lf 7852564533) (lf 7852564533))) (node (node (lf 1253401) (lf 900806791724818462) (lf 1253401) (lf 1253401)) (node (lf 516139) (lf 7896107267041817853976) (lf 516139) (lf 516139)) (node (lf 14564368537) (lf 96767426330644) (lf 14564368537) (lf 14564368537)) (node (lf 2105585) (lf 129753378816036) (lf 2105585) (lf 2105585)))) (node (node (node (lf 4764803079) (lf 3408175) (lf 9076626836764408348708) (lf 4764803079)) (node (lf 56628540153895) (lf 123158389325878) (lf 56628540153895) (lf 56628540153895)) (node (lf 14430036103) (lf 117653515976744) (lf 14430036103) (lf 14430036103)) (node (lf 7449944167) (lf 108860778528776) (lf 7449944167) (lf 7449944167))) (node (node (lf 774698310208405636) (lf 3162467) (lf 972891880533196880) (lf 774698310208405636)) (node (lf 25841409253391) (lf 7895918111459421437968) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040730823) (lf 1080959575597170734) (lf 16040730823) (lf 16040730823)) (node (lf 1974511) (lf 6125057699778824273932) (lf 1974511) (lf 1974511))) (node (node (lf 3556974613) (lf 963859940119330832) (lf 3556974613) (lf 3556974613)) (node (lf 103916265447589) (lf 7895918115857467949080) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002017000365523092) (lf 8855392028460266979400) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13798700558169410289718) (lf 1153022669609173012) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 119307280507029) (lf 94568939094056) (lf 119307280507029) (lf 119307280507029)) (node (lf 12685058221) (lf 963857187447570462) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 11141341222) (lf 6376054815) (lf 6376054815)) (node (lf 3318163) (lf 13154779204) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3457297) (lf 118760409858116) (lf 286739)) (node (lf 1302559) (lf 963864884028997667) (lf 1302559) (lf 1302559)) (node (lf 21475369016) (lf 810734797969588254) (lf 21475369016) (lf 21475369016)) (node (lf 942183) (lf 828753601303609382) (lf 942183) (lf 942183))) (node (node (lf 40133852274697) (lf 3375425) (lf 1153049058962374692) (lf 40133852274697)) (node (lf 31338833158153) (lf 963880277192015939) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933703852041) (lf 7084333445201925619756) (lf 48933703852041) (lf 48933703852041)) (node (lf 1908841) (lf 828759097586679816) (lf 1908841) (lf 1908841))) (node (node (lf 10671480971) (lf 3178869) (lf 1153035866164822072) (lf 10671480971)) (node (lf 8781505959783715618958) (lf 6641611572038928285712) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712273) (lf 1008905279020384308) (lf 1712273) (lf 1712273)) (node (lf 132507192107185) (lf 101164599672846) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1237015) (lf 864780748853870616) (lf 1237015) (lf 1237015)) (node (lf 65424633258023) (lf 8855211858086892765208) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108004270018969750) (lf 1098963530357309448) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17248985305) (lf 7231862349700968775702) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 1597587) (lf 3522845) (lf 129756868477016) (lf 1597587)) (node (lf 319523) (lf 963865983540813870) (lf 319523) (lf 319523)) (node (lf 614467) (lf 8265006123018195828766) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 1107993270875504708) (lf 1925315) (lf 1925315))) (node (node (lf 684626317392527492) (lf 3260743) (lf 8560118003799113007142) (lf 684626317392527492)) (node (lf 15772016811) (lf 1008923975214694486) (lf 15772016811) (lf 15772016811)) (node (lf 114912455598217) (lf 1080958476085542956) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 7674737322161552801800) (lf 7449976939) (lf 7449976939))) (node (node (lf 97316511015049) (lf 3391869) (lf 1153040265016705092) (lf 97316511015049)) (node (lf 1080969475564880016) (lf 900799095143579664) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14430150867) (lf 8855446060660679245876) (lf 14430150867) (lf 14430150867)) (node (lf 9445818463007429755056) (lf 828759097989333006) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 118207768879251) (lf 1080947480969371672) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953542185) (lf 864774695634255896) (lf 35737953542185) (lf 35737953542185)) (node (lf 12691792317210304249880) (lf 738675560569667598) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3113076) (lf 1153030366324899862) (lf 3113076) (lf 3113076)))) (node (node (node (lf 13221568645) (lf 3260711) (lf 6789149506826970382372) (lf 13221568645)) (node (lf 125906229502117) (lf 1008905279020490804) (lf 125906229502117) (lf 125906229502117)) (node (lf 14295801989) (lf 95661135872040) (lf 14295801989) (lf 14295801989)) (node (lf 15906709733) (lf 7674512142180183867400) (lf 15906709733) (lf 15906709733))) (node (node (lf 1140957189) (lf 3359067) (lf 1153055656166457382) (lf 1140957189)) (node (lf 103915728511117) (lf 7379382255796850196496) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906513093) (lf 810743594062610478) (lf 15906513093) (lf 15906513093)) (node (lf 15906676909) (lf 81373255860236) (lf 15906676909) (lf 15906676909))) (node (node (lf 5570224147) (lf 810727101253836816) (lf 1153055660864077932) (lf 5570224147)) (node (lf 29140480991253) (lf 8855391997673941401616) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308436063486509076) (lf 7822320312737077985344) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16443662517) (lf 134150351650836) (lf 16443662517) (lf 16443662517))) (node (node (lf 31337759301641) (lf 954852741804097566) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548467) (lf 8265096191712208519192) (lf 1548467) (lf 1548467)) (node (lf 8265118743802991411352) (lf 1044920335634071572) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 17248952513) (lf 17181212708) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2617434119) (lf 3277107) (lf 8560172045895129923620) (lf 2617434119)) (node (lf 88858040197222780681601030) (lf 900827140743299136) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166964805) (lf 954868679756480552) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986864231) (lf 134149546344456) (lf 7986864231) (lf 7986864231))) (node (node (lf 25840603750411) (lf 3178857) (lf 1044953872617767000) (lf 25840603750411)) (node (lf 11142328850567594852390) (lf 79168461406224) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15973613766) (lf 8265006131814288850990) (lf 15973613766) (lf 15973613766)) (node (lf 16040943791) (lf 7969732107153134878732) (lf 16040943791) (lf 16040943791))) (node (node (lf 5704425477) (lf 1008895936393117712) (lf 5704425477) (lf 5704425477)) (node (lf 103915996881045) (lf 810731499300388888) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106587159) (lf 8265105231896812109908) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023655) (lf 1153055654958497812) (lf 2023655) (lf 2023655))) (node (node (lf 119307280490633) (lf 105564055535656) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362592287) (lf 6641602572536254922782) (lf 4362592287) (lf 4362592287)) (node (lf 193520556818520) (lf 13288824902) (lf 193520556818520) (lf 193520556818520)) (node (lf 3449251) (lf 15570698344) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 3178773) (lf 17181474884) (lf 1138821)) (node (lf 1288081172555022350) (lf 1008900880973979692) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 141300197728441) (lf 7896017198347805163550) (lf 141300197728441) (lf 141300197728441)) (node (lf 942147) (lf 1044926383417786406) (lf 942147) (lf 942147))) (node (node (lf 79791760533807327459983364) (lf 3506497) (lf 828759099599945766) (lf 79791760533807327459983364)) (node (lf 10920724715757726105608) (lf 1080973874818842696) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 99135754527527676485861384) (lf 8264925065921484406828) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807456308923179341512744) (lf 1044931879700856840) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11745222791) (lf 3309941) (lf 1153049060304551992) (lf 11745222791)) (node (lf 132503030849709) (lf 7822203192758487072784) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174948497) (lf 7896071253637961613364) (lf 16174948497) (lf 16174948497)) (node (lf 141303419347177) (lf 135249460641806) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 30238650343447) (lf 900827138058944536) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104730989123407855654) (lf 7379481339386699038744) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106603593) (lf 10403020812) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443449529) (lf 9076536757075279380502) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 1409359877) (lf 3473695) (lf 130857453863016) (lf 1409359877)) (node (lf 1368227) (lf 1080959579020197934) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 8265042151815214858270) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 1044949473161969744) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900803498022609030) (lf 3162443) (lf 7674737338654227218470) (lf 900803498022609030)) (node (lf 59926403915789) (lf 1080981571400237142) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668971721) (lf 8265006130714777223212) (lf 128107668971721) (lf 128107668971721)) (node (lf 1941613) (lf 7969930263337716285448) (lf 1941613) (lf 1941613))) (node (node (lf 114908697043081) (lf 3506557) (lf 8560226107782356140102) (lf 114908697043081)) (node (lf 3557187603) (lf 1080943082922754064) (lf 3557187603) (lf 3557187603)) (node (lf 14430134419) (lf 1008911876090232886) (lf 14430134419) (lf 14430134419)) (node (lf 7986896947) (lf 6051207677487115059220) (lf 7986896947) (lf 7986896947))) (node (node (lf 118208171532435) (lf 783715955963707422) (lf 118208171532435) (lf 118208171532435)) (node (lf 11511025036863824265240) (lf 1008889885857595416) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311441764505) (lf 972862741193359374) (lf 119311441764505) (lf 119311441764505)) (node (lf 17249001663) (lf 91270471270436) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 11074183301) (lf 3162411) (lf 9002758795676143108132) (lf 11074183301)) (node (lf 1026919682631049378) (lf 109964249595958) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12027736550504451858498) (lf 963865983540641832) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443613413) (lf 7674521149379438624776) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887652990688889487364) (lf 3318163) (lf 972878686393663544) (lf 9887652990688889487364)) (node (lf 130303739076749) (lf 8855121781696298680336) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906513037) (lf 7896017207143898185774) (lf 15906513037) (lf 15906513037)) (node (lf 62129856897071) (lf 91268860657676) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12013723795) (lf 864770297587589136) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864357) (lf 711652306692849688) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771141) (lf 7896161332227578953792) (lf 134704738771141) (lf 134704738771141)) (node (lf 134705544077493) (lf 7231862348601457147924) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 48929945329673) (lf 963857187447791646) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564843) (lf 8855446045267516456984) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 738675561106538518) (lf 1810587) (lf 1810587)) (node (lf 3162371) (lf 108862791794726) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3424567) (lf 9076680879959936892964) (lf 10134560903)) (node (lf 88859811120685952352403462) (lf 963875879145439267) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 954873077803057192) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798631) (lf 792723703497785352) (lf 7986798631) (lf 7986798631))) (node (node (lf 9961448981879765196806) (lf 3342697) (lf 140753059053672) (lf 9961448981879765196806)) (node (lf 97318524510375) (lf 963849490866176016) (lf 97318524510375) (lf 97318524510375)) (node (lf 15973531790) (lf 8265042160611307880494) (lf 15973531790) (lf 15973531790)) (node (lf 1958063) (lf 140749300662284) (lf 1958063) (lf 1958063))) (node (node (lf 117108257235091) (lf 711652308504789016) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424759956) (lf 954846689523728408) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426781003799) (lf 698134917183275016) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577781975) (lf 108861718052886) (lf 16577781975) (lf 16577781975))) (node (node (lf 972861642219094152) (lf 116553870237736) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953575599) (lf 7822194193255813709854) (lf 12953575599) (lf 12953575599)) (node (lf 141302345474265) (lf 15838961772) (lf 141302345474265) (lf 141302345474265)) (node (lf 3178761) (lf 16510222454) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138823) (lf 3326231) (lf 135253218738246) (lf 1138823)) (node (lf 105014031999119) (lf 810743601377476654) (lf 105014031999119) (lf 105014031999119)) (node (lf 9445602264933595545776) (lf 900806791724974110) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1990885) (lf 882806692436803640) (lf 1990885) (lf 1990885))) (node (node (lf 79791760605869320014209028) (lf 3195205) (lf 972874287676063782) (lf 79791760605869320014209028)) (node (lf 3154485291) (lf 1008922875703066708) (lf 3154485291) (lf 3154485291)) (node (lf 110514274869385) (lf 7896017206044386557996) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789404873) (lf 8560117987306438590472) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9346855575561) (lf 3252619) (lf 7674737355146901635140) (lf 9346855575561)) (node (lf 106114751766673) (lf 810727101388193808) (lf 106114751766673) (lf 106114751766673)) (node (lf 16175079633) (lf 7896107282434980642868) (lf 16175079633) (lf 16175079633)) (node (lf 132507057660081) (lf 6789140487533087719438) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 47830836371475) (lf 963853888912646168) (lf 47830836371475) (lf 47830836371475)) (node (lf 93696104730988573316399126) (lf 8855220865286147522584) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106505241) (lf 882790748511567884) (lf 48934106505241) (lf 48934106505241)) (node (lf 15638143161) (lf 972874286602321942) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 2483134469) (lf 3195173) (lf 17181802604) (lf 2483134469)) (node (lf 29140078370853) (lf 900818892459933748) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953940559313576148996) (lf 8855392005370522796062) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047258181) (lf 1071984265065775208) (lf 7047258181) (lf 7047258181))) (node (node (lf 2885787659) (lf 3211601) (lf 8560226090190170095654) (lf 2885787659)) (node (lf 1351139264859242508) (lf 1080987068958376032) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 8560262142083443769540) (lf 8265042159511796252716) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584194605) (lf 1153040260990173192) (lf 7584194605) (lf 7584194605))) (node (node (lf 936828446616682632) (lf 684626310546522128) (lf 1153055658313941062) (lf 936828446616682632)) (node (lf 92487031301390908245950482) (lf 8265006115321614434320) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610181) (lf 1008916274136809526) (lf 64327403610181) (lf 64327403610181)) (node (lf 1108019665060905138) (lf 11812372500) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 963857191877664914) (lf 86865915330590) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12416622745) (lf 7896071238244798824472) (lf 12416622745) (lf 12416622745)) (node (lf 14564384921) (lf 698140415546802196) (lf 14564384921) (lf 14564384921)) (node (lf 140753999085758) (lf 108862657576996) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 1105927) (lf 3375405) (lf 140749300858916) (lf 1105927)) (node (lf 1368103) (lf 117653516083254) (lf 1368103) (lf 1368103)) (node (lf 12027736550504384708614) (lf 963869282075574312) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547813) (lf 91268592222216) (lf 16443547813) (lf 16443547813))) (node (node (lf 95117487743109) (lf 3473761) (lf 1107986675215024184) (lf 95117487743109)) (node (lf 8707709976289488486540) (lf 711647909585862672) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 120960239304844) (lf 900815587817996334) (lf 120960239304844) (lf 120960239304844)) (node (lf 16175194347) (lf 127552744914956) (lf 16175194347) (lf 16175194347))) (node (node (lf 1677893651) (lf 954842291477176336) (lf 1677893651) (lf 1677893651)) (node (lf 11363716797751741530132) (lf 711652307632373784) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9003002018649834406084) (lf 8855401031261475225664) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 65427854778423) (lf 9002758786880050085908) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 10330573028832560988168) (lf 1008893184392585246) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1400987) (lf 86865042800670) (lf 1400987) (lf 1400987)) (node (lf 1843421) (lf 1071941933532561430) (lf 1843421) (lf 1843421)) (node (lf 3227907) (lf 130853024677926) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208351879) (lf 3277113) (lf 9002902910864219226148) (lf 11208351879)) (node (lf 126455045701766) (lf 1008911880586788928) (lf 126455045701766) (lf 126455045701766)) (node (lf 57729259986953) (lf 963886874261880872) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 9002749773083725561864) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731956875) (lf 3260781) (lf 140753998577782) (lf 9731956875)) (node (lf 105015240155279) (lf 6641602564839673528336) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843385361) (lf 8855392014166615818286) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856913489) (lf 81373390077966) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117110136316053) (lf 774702703288090648) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772796967) (lf 6420241640352802766872) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748167) (lf 10402988040) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577896633) (lf 129752439291926) (lf 16577896633) (lf 16577896633))) (node (node (lf 972878684850651272) (lf 131952334995496) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564847) (lf 6641611579735509680158) (lf 1564847) (lf 1564847)) (node (lf 123709823844560) (lf 747687708499165220) (lf 123709823844560) (lf 123709823844560)) (node (lf 3326217) (lf 118759604551736) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 548869) (lf 3211535) (lf 17181376568) (lf 548869)) (node (lf 2326548) (lf 900814488306286627) (lf 2326548) (lf 2326548)) (node (lf 175926223028280) (lf 7895990176750040891422) (lf 175926223028280) (lf 175926223028280)) (node (lf 942181) (lf 1044925283906158628) (lf 942181) (lf 942181))) (node (node (lf 7305658333200028598407) (lf 3506491) (lf 8781695104366632828964) (lf 7305658333200028598407)) (node (lf 31338833174537) (lf 954873083104755784) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166948361) (lf 1080987063388209192) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781959) (lf 8707610875103090622472) (lf 16577781959) (lf 16577781959))) (node (node (lf 10671497359) (lf 3408241) (lf 9002902921859335503928) (lf 10671497359)) (node (lf 8781505959783715651750) (lf 7895981161854204739600) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712329) (lf 900818886352879668) (lf 1712329) (lf 1712329)) (node (lf 1657386792662138960) (lf 90169483231246) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 7822230218758660702340) (lf 810731500307120152) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65424767508519) (lf 7822194189957278826520) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108004270019068102) (lf 891797947497889800) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16577798329) (lf 6125057705276382412822) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1335435) (lf 3440925) (lf 135253889826896) (lf 1335435)) (node (lf 855771350710796430) (lf 954858784151683107) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1597507) (lf 7379562407478526738462) (lf 1597507) (lf 1597507)) (node (lf 1892547) (lf 972885282054144068) (lf 1892547) (lf 1892547))) (node (node (lf 110510650499205) (lf 3162439) (lf 7231952430489609371686) (lf 110510650499205)) (node (lf 11611234443) (lf 1080980466318344259) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147913) (lf 954857684640120876) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145161) (lf 7969876220142187741192) (lf 16175145161) (lf 16175145161))) (node (node (lf 1225023080250851340) (lf 3187075) (lf 1153035866970128452) (lf 1225023080250851340)) (node (lf 1080969475564880044) (lf 8264952072126085890064) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1728595) (lf 8855392017465150701620) (lf 1728595) (lf 1728595)) (node (lf 9445818464107210014928) (lf 8707601871202370748430) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 84023517546404981246148614) (lf 1008889885857701912) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953558569) (lf 7896017195049270280216) (lf 35737953558569) (lf 35737953558569)) (node (lf 12691792317210438565960) (lf 1107970729880502284) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1153056760108089528) (lf 7969822184643240591382) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 9463472261) (lf 3162407) (lf 17181868148) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 963869287243235380) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490495621) (lf 954857684640038952) (lf 13490495621) (lf 13490495621)) (node (lf 7852564549) (lf 6789041405042750504968) (lf 7852564549) (lf 7852564549))) (node (node (lf 1155085) (lf 3211609) (lf 9003056034351061729318) (lf 1155085)) (node (lf 103915728511141) (lf 6641512492847125954576) (lf 103915728511141) (lf 103915728511141)) (node (lf 8560262142083443753096) (lf 8265105209906579554348) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175177957) (lf 1153052355618258952) (lf 16175177957) (lf 16175177957))) (node (node (lf 1204243) (lf 774698303698001936) (lf 1153055658985029712) (lf 1204243)) (node (lf 1482805) (lf 8855337954478412857360) (lf 1482805) (lf 1482805)) (node (lf 12544182333624451366932) (lf 1008923970718318646) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7852433461) (lf 118757188632596) (lf 7852433461) (lf 7852433461))) (node (node (lf 13745439023113) (lf 900806791725080606) (lf 13745439023113) (lf 13745439023113)) (node (lf 417835) (lf 8265042148516679974936) (lf 417835) (lf 417835)) (node (lf 15101272265) (lf 828747553519894548) (lf 15101272265) (lf 15101272265)) (node (lf 2105569) (lf 130852890460196) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1543626759) (lf 3440943) (lf 1153022670682914852) (lf 1543626759)) (node (lf 30239724199943) (lf 131952334995510) (lf 30239724199943) (lf 30239724199943)) (node (lf 8486466154191170060422) (lf 123151745204264) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986815079) (lf 118756383326216) (lf 7986815079) (lf 7986815079))) (node (node (lf 1171471) (lf 3195235) (lf 1098992670099800144) (lf 1171471)) (node (lf 61026049810471) (lf 8264852992934283558928) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027382927) (lf 7379562416274619760686) (lf 14027382927) (lf 14027382927)) (node (lf 16175194287) (lf 6789140486433576091660) (lf 16175194287) (lf 16175194287))) (node (node (lf 5704458261) (lf 963849490866397200) (lf 5704458261) (lf 5704458261)) (node (lf 101716973625493) (lf 8264852997332330070040) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834291348) (lf 8265105225299742343240) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1684411688424226870) (lf 7969930269934786052116) (lf 1684411688424226870) (lf 1684411688424226870))) (node (node (lf 101715094462601) (lf 95668450738216) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564735) (lf 1008893184392364062) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1441947) (lf 1843297) (lf 1843297)) (node (lf 3326211) (lf 13288996934) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548883) (lf 3490065) (lf 127556503011396) (lf 548883)) (node (lf 34636696838159) (lf 963864884029186092) (lf 34636696838159) (lf 34636696838159)) (node (lf 106115691389105) (lf 7084360459103108497438) (lf 106115691389105) (lf 106115691389105)) (node (lf 843843) (lf 882796796832153638) (lf 843843) (lf 843843))) (node (node (lf 40134926016521) (lf 3408193) (lf 1153051257985663012) (lf 40134926016521)) (node (lf 57728185999397) (lf 963880284506996808) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874249) (lf 7379481350381815316524) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129453998121) (lf 882802293115224072) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11745222795) (lf 3195253) (lf 9002983986652628320312) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 783705503623921680) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174948553) (lf 1080962874132054068) (lf 16174948553) (lf 16174948553)) (node (lf 132507192074449) (lf 108861181181966) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 17044108140563) (lf 864774695835664408) (lf 17044108140563) (lf 17044108140563)) (node (lf 65424633258007) (lf 6641611576436974796824) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108003719927611542) (lf 1107970729612066824) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17248985273) (lf 7305649325995941199894) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 130856380121176) (lf 7158066364012550996100)) (node (lf 352291) (lf 1008901984982138926) (lf 352291) (lf 352291)) (node (lf 680003) (lf 8855301933377975222302) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 972886381565771846) (lf 1925283) (lf 1925283))) (node (node (lf 7379382255801213173892) (lf 3293511) (lf 9076626837863919976486) (lf 7379382255801213173892)) (node (lf 1417261) (lf 1008923970718318659) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 7379562415175108132908) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742763) (lf 8560181037701221892104) (lf 7315742763) (lf 7315742763))) (node (node (lf 114908697059465) (lf 3416479) (lf 1153049061109858372) (lf 114908697059465)) (node (lf 1080969475564863632) (lf 954842291477331984) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16309199059) (lf 900825483422728246) (lf 16309199059) (lf 16309199059)) (node (lf 1990771) (lf 140749300678670) (lf 1990771) (lf 1990771))) (node (node (lf 87421443301511) (lf 89620801191966) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953542169) (lf 900803493190090776) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709622509781) (lf 96767426281486) (lf 123709622509781) (lf 123709622509781)) (node (lf 3113068) (lf 1153035863883120662) (lf 3113068) (lf 3113068)))) (node (node (node (lf 10000375941) (lf 3309863) (lf 7231871364596804927524) (lf 10000375941)) (node (lf 125905692565637) (lf 1008913530995081268) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369543813) (lf 864786790262095912) (lf 15369543813) (lf 15369543813)) (node (lf 16443580645) (lf 1153002877594271752) (lf 16443580645) (lf 16443580645))) (node (node (lf 24740152582149) (lf 3391835) (lf 882806693846089784) (lf 24740152582149)) (node (lf 130304812916909) (lf 7822104113566684741648) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027366541) (lf 7084360467899201519662) (lf 14027366541) (lf 14027366541)) (node (lf 1080994218402152620) (lf 6051198665889813790732) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10109185075051545919507) (lf 810737552788455440) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 64324987412517) (lf 8265105194513416765456) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311307530437) (lf 7896107289032050409536) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443547861) (lf 135249863294996) (lf 16443547861) (lf 16443547861))) (node (node (lf 48929945346057) (lf 954849988058832926) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548459) (lf 8855392002071987912728) (lf 1548459) (lf 1548459)) (node (lf 778323) (lf 1098963531162615828) (lf 778323) (lf 778323)) (node (lf 17248821441) (lf 11812519974) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4764917767) (lf 3424565) (lf 8707745998485074772004) (lf 4764917767)) (node (lf 88859811120685952419553314) (lf 954868679756480547) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729259987013) (lf 963875879145439272) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 135249057988616) (lf 7449927751) (lf 7449927751))) (node (node (lf 25840603750407) (lf 3211625) (lf 1098997068146311256) (lf 25840603750407)) (node (lf 11142328842320922066958) (lf 864770297587630096) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 13960265870) (lf 8855301942174068244526) (lf 13960265870) (lf 13960265870)) (node (lf 16040943791) (lf 8560027917512914272268) (lf 16040943791) (lf 16040943791))) (node (node (lf 5704687637) (lf 1008885487811190800) (lf 5704687637) (lf 5704687637)) (node (lf 134702322458773) (lf 83566507917336) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254343) (lf 8855401042256591503444) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023639) (lf 90170020102166) (lf 2023639) (lf 2023639))) (node (node (lf 119309428007061) (lf 109962102112296) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228309039) (lf 774706000950558750) (lf 4228309039) (lf 4228309039)) (node (lf 193520556818512) (lf 13959913552) (lf 193520556818512) (lf 193520556818512)) (node (lf 3482023) (lf 15839133804) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 114362497499206) (lf 1204357)) (node (lf 1288081174635470870) (lf 1008913530458210348) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 141300197728433) (lf 8264952079822667284510) (lf 141300197728433) (lf 141300197728433)) (node (lf 548899) (lf 108863463579718) (lf 548899) (lf 548899))) (node (node (lf 79791760605864921497911300) (lf 3522881) (lf 882802295128490022) (lf 79791760605864921497911300)) (node (lf 10920940896786378440740) (lf 963886874261880867) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 114912455614661) (lf 8855220876281263800364) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282128667113555558440) (lf 140749300629512) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11745353871) (lf 3162487) (lf 1153051259327840312) (lf 11745353871)) (node (lf 106114751783057) (lf 7895990169053459496976) (lf 106114751783057) (lf 106114751783057)) (node (lf 15101206729) (lf 8265006135112823734324) (lf 15101206729) (lf 15101206729)) (node (lf 132507057856721) (lf 17181032462) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 47830836387863) (lf 954852741401444376) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104730989123407855638) (lf 7822203197156533583896) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106603545) (lf 738675560435449868) (lf 48934106603545) (lf 48934106603545)) (node (lf 17248887001) (lf 1153011674626949142) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 2483101701) (lf 3490079) (lf 135255500439656) (lf 2483101701)) (node (lf 1400995) (lf 98966985687092) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 8855337962174994251806) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1044953871208480856) (lf 1876069) (lf 1876069))) (node (node (lf 900803498022609028) (lf 3244363) (lf 9002902911963730853926) (lf 900803498022609028)) (node (lf 1351104630041640972) (lf 1080987063388209187) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 119311039013001) (lf 8855301941074556616748) (lf 119311039013001) (lf 119311039013001)) (node (lf 7584194667) (lf 8560226073697495678984) (lf 7584194667) (lf 7584194667))) (node (node (lf 114910844559501) (lf 3539325) (lf 1153035867104346182) (lf 114910844559501)) (node (lf 7717953587) (lf 7379562399781945344016) (lf 7717953587) (lf 7717953587)) (node (lf 16309182611) (lf 1080969471201902646) (lf 16309182611) (lf 16309182611)) (node (lf 7718199347) (lf 7674521155976508391444) (lf 7718199347) (lf 7718199347))) (node (node (lf 118208171532423) (lf 783713201077731358) (lf 118208171532423) (lf 118208171532423)) (node (lf 11511056563710483300376) (lf 1080947480969265176) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 15101272279) (lf 1044920335231418382) (lf 15101272279) (lf 15101272279)) (node (lf 17248936127) (lf 11812503588) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 13221666949) (lf 3244331) (lf 1153012775078117412) (lf 13221666949)) (node (lf 1026915284114751620) (lf 116559171977270) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027664485213765386246) (lf 1008901980485435432) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906676933) (lf 9002686722688942260232) (lf 15906676933) (lf 15906676933))) (node (node (lf 95117487743115) (lf 3375457) (lf 1044936280431722552) (lf 95117487743115)) (node (lf 6936768500368374268044) (lf 6346391609265000529936) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14832672909) (lf 8264952088618760306734) (lf 14832672909) (lf 14832672909)) (node (lf 1648379043718709350) (lf 11812306956) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 14161207443) (lf 864780748316999696) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864341) (lf 6346391613663047041048) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311307415701) (lf 8265096213702441074752) (lf 119311307415701) (lf 119311307415701)) (node (lf 1103514964915290292) (lf 8560027921910960783380) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 48932092846101) (lf 963877533244899358) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564827) (lf 774706000279437342) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 882790749182656534) (lf 1728667) (lf 1728667)) (node (lf 3187075) (lf 114360350015526) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3473719) (lf 1153029267752779812) (lf 11208302727)) (node (lf 95668720124038) (lf 963875884313002048) (lf 95668720124038) (lf 95668720124038)) (node (lf 44535120453641) (lf 963880277192015912) (lf 44535120453641) (lf 44535120453641)) (node (lf 6912794663) (lf 6789140484234552836104) (lf 6912794663) (lf 6912794663))) (node (node (lf 9961448981879698046982) (lf 3178861) (lf 140753327489132) (lf 9961448981879698046982)) (node (lf 105015240155303) (lf 1008885487810969616) (lf 105015240155303) (lf 105015240155303)) (node (lf 1712209) (lf 8855337970971087274030) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 1153022669072302092) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283283) (lf 89620398538776) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002839869819446395028) (lf 963853888912687128) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65427317907479) (lf 698136016694919176) (lf 65427317907479) (lf 65427317907479)) (node (lf 17249001717) (lf 114359276273686) (lf 17249001717) (lf 17249001717))) (node (node (lf 972878684850667668) (lf 123156241842216) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953575583) (lf 7895981169550786134046) (lf 12953575583) (lf 12953575583)) (node (lf 141302345474257) (lf 16375832692) (lf 141302345474257) (lf 141302345474257)) (node (lf 3211529) (lf 2097328) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204359) (lf 3408153) (lf 17181491270) (lf 1204359)) (node (lf 855771350710796430) (lf 95661135872035) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1153027620231151800) (lf 954849988058726430) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876163) (lf 972878684984377400) (lf 1876163) (lf 1876163))) (node (node (lf 84122371432583) (lf 3227973) (lf 1044931881714122790) (lf 84122371432583)) (node (lf 3154468875) (lf 1008922871206674499) (lf 3154468875) (lf 3154468875)) (node (lf 128107132035271) (lf 8264952087519248678956) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257865) (lf 9002839845076273135624) (lf 15638257865) (lf 15638257865))) (node (node (lf 44531361898509) (lf 3277175) (lf 8560181070686570725444) (lf 44531361898509)) (node (lf 132504104607917) (lf 7084360451406527102992) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101206673) (lf 8265042163909842763828) (lf 15101206673) (lf 15101206673)) (node (lf 141303419314385) (lf 7231862345302922264590) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 30238650327047) (lf 963853888912908312) (lf 30238650327047) (lf 30238650327047)) (node (lf 1515577) (lf 810731499434704920) (lf 1515577) (lf 1515577)) (node (lf 53332287332425) (lf 972862741059141644) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153056760913527000) (lf 1062946279149895702) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 4630618117) (lf 3227941) (lf 134156391448686) (lf 4630618117)) (node (lf 29140078338053) (lf 900827139937992756) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926681115941660810297348) (lf 8265105202209998159902) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 1108013062084804712) (lf 7047258149) (lf 7047258149))) (node (node (lf 5033287691) (lf 3244369) (lf 1153035864956862502) (lf 5033287691)) (node (lf 97318390292645) (lf 5829855753602429288464) (lf 97318390292645) (lf 97318390292645)) (node (lf 7969930299079227113608) (lf 8855337969871575646252) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13429734148749317144620) (lf 8707908112678497615880) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7674638247921714299016) (lf 734170311808974864) (lf 8560262142076933308496) (lf 7674638247921714299016)) (node (lf 12148170899) (lf 8855301925681393827856) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 1080973869248479286) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007157) (lf 101165002326036) (lf 2007157) (lf 2007157))) (node (node (lf 963853893275631750) (lf 864777994168983582) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12953526425) (lf 8265006119719660945432) (lf 12953526425) (lf 12953526425)) (node (lf 15101272277) (lf 10403086356) (lf 15101272277) (lf 15101272277)) (node (lf 17181884606) (lf 114360215797796) (lf 17181884606) (lf 17181884606)))) (node (node (node (lf 1006706695) (lf 3391789) (lf 7231952429390097743908) (lf 1006706695)) (node (lf 30239724216359) (lf 117660831105078) (lf 30239724216359) (lf 30239724216359)) (node (lf 14430052551) (lf 1008905279020367912) (lf 14430052551) (lf 14430052551)) (node (lf 15369543845) (lf 11812274184) (lf 15369543845) (lf 15369543845))) (node (node (lf 9731940485) (lf 3490145) (lf 140749837828152) (lf 9731940485)) (node (lf 8707709974640019669132) (lf 7084261372214724771856) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 129756332327052) (lf 954858784151748654) (lf 129756332327052) (lf 129756332327052)) (node (lf 16175194347) (lf 129751768203276) (lf 16175194347) (lf 16175194347))) (node (node (lf 3556941843) (lf 954842291477438480) (lf 3556941843) (lf 3556941843)) (node (lf 101716973740197) (lf 7084261376612771282968) (lf 101716973740197) (lf 101716973740197)) (node (lf 8117540287063797563540) (lf 8855446067257749012544) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1684411689229664342) (lf 7674674278363839266836) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 10330573028832560971784) (lf 1008913529518686238) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 855787295240175770) (lf 864777994169024542) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810645) (lf 1098963531296833558) (lf 1810645) (lf 1810645)) (node (lf 3260675) (lf 135251071254566) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355835527) (lf 3359035) (lf 1153030367264423972) (lf 13355835527)) (node (lf 1035923583015338118) (lf 1008911876090257472) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852101) (lf 1008922871206674472) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257831) (lf 1153011673687425032) (lf 15638257831) (lf 15638257831))) (node (node (lf 87420906365063) (lf 3162479) (lf 7305793459875714990136) (lf 87420906365063)) (node (lf 131404458762415) (lf 774698304369164304) (lf 131404458762415) (lf 131404458762415)) (node (lf 62128917192721) (lf 8265105211006091182126) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695761) (lf 82472901722126) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117110136283269) (lf 783709901133471768) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772796951) (lf 6641602569237720039448) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441748119) (lf 738675560167014408) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249001705) (lf 130851950936086) (lf 17249001705) (lf 17249001705))) (node (node (lf 1302683) (lf 783720904101576748) (lf 1302683) (lf 1302683)) (node (lf 1564831) (lf 783713200205316126) (lf 1564831) (lf 1564831)) (node (lf 140752589652184) (lf 828752501791981604) (lf 140752589652184) (lf 140752589652184)) (node (lf 3178765) (lf 127555697705016) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 155659) (lf 3244303) (lf 108864805060676) (lf 155659)) (node (lf 2326540) (lf 954857684640038947) (lf 2326540) (lf 2326540)) (node (lf 21475369022) (lf 8264925058224903012382) (lf 21475369022) (lf 21475369022)) (node (lf 827459) (lf 1071946881670430756) (lf 827459) (lf 827459))) (node (node (lf 1122313) (lf 3522875) (lf 9003056033251550101540) (lf 1122313)) (node (lf 57728185999399) (lf 954873077803057219) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259970569) (lf 6641611587432091074604) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 9002758780282980319240) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745239183) (lf 3457393) (lf 1153030368606601272) (lf 11745239183)) (node (lf 8781442908838841073806) (lf 8264916043329066860560) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1843409) (lf 954862082686631988) (lf 1843409) (lf 1843409)) (node (lf 1657386792527921232) (lf 91268994875406) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 954862087049461892) (lf 83566507876376) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 65424767508503) (lf 7895981166252251250712) (lf 65424767508503) (lf 65424767508503)) (node (lf 972895731106496662) (lf 972862740790706184) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16577667257) (lf 792723704437309462) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 1597579) (lf 3473693) (lf 17181573200) (lf 1597579)) (node (lf 1335331) (lf 954858784151855150) (lf 1335331) (lf 1335331)) (node (lf 565315) (lf 7822284265248361283614) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 1044942876092203076) (lf 1892515) (lf 1892515))) (node (node (lf 110511187370117) (lf 3211591) (lf 7674674288259443916838) (lf 110511187370117)) (node (lf 15772000427) (lf 1080980471888609364) (lf 15772000427) (lf 15772000427)) (node (lf 119311039013061) (lf 963864884029079596) (lf 119311039013061) (lf 119311039013061)) (node (lf 1080992019110461640) (lf 8560172030501967134728) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1225023080250851336) (lf 3219847) (lf 8560262135479863541828) (lf 1225023080250851336)) (node (lf 1080961229026328720) (lf 8855247882485865283600) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5839167571) (lf 8265105214304626065460) (lf 5839167571) (lf 5839167571)) (node (lf 9445818464107209818288) (lf 9076536752677232869390) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 84023517546408279781031942) (lf 1008913529116033048) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35737953558553) (lf 8264952076524132401176) (lf 35737953558553) (lf 35737953558553)) (node (lf 12691760790363645214744) (lf 698139315632504846) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1153055660596461752) (lf 1153022669743390742) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 10000343173) (lf 3211559) (lf 17181884534) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 1008905279020367907) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125907571875973) (lf 1008900880973791272) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852564517) (lf 9076437670186895654920) (lf 7852564517) (lf 7852564517))) (node (node (lf 1140957195) (lf 3277145) (lf 1153049059096592422) (lf 1140957195)) (node (lf 97318390243469) (lf 684626311821590544) (lf 97318390243469) (lf 97318390243469)) (node (lf 1486246156182241290) (lf 8855401020266358947884) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 132507057823917) (lf 1153055654153191432) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1543675923) (lf 774708755769425936) (lf 1153051261475323992) (lf 1543675923)) (node (lf 31339638579237) (lf 7896161305839299887120) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308436063486623764) (lf 1080981565829988406) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 13724904574675183108148) (lf 127553281785876) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 31337759301653) (lf 900827138461597726) (lf 31337759301653) (lf 31337759301653)) (node (lf 172627486720042) (lf 8855337958876459368472) (lf 172627486720042) (lf 172627486720042)) (node (lf 15101272217) (lf 882790749048438804) (lf 15101272217) (lf 15101272217)) (node (lf 2105537) (lf 134151425392676) (lf 2105537) (lf 2105537)))) (node (node (node (lf 2617368583) (lf 3457327) (lf 7305793448880598712356) (lf 2617368583)) (node (lf 56628540203047) (lf 900825483422728227) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646665) (lf 131948911968296) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 127552476479496) (lf 7047274567) (lf 7047274567))) (node (node (lf 25839664226311) (lf 3309923) (lf 1107999869354557520) (lf 25839664226311)) (node (lf 61026049777679) (lf 8855148803294062952464) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040730767) (lf 7822284274044454305838) (lf 16040730767) (lf 16040730767)) (node (lf 16175194287) (lf 7231862344203410636812) (lf 16175194287) (lf 16175194287))) (node (node (lf 46732801155093) (lf 963877532305375248) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025317) (lf 8855148807692109463576) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 8855401035659521736776) (lf 1761367) (lf 1761367)) (node (lf 2023667) (lf 1153040261795479572) (lf 2023667) (lf 2023667))) (node (node (lf 119307280507017) (lf 98966985670696) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362592311) (lf 1080950779504033822) (lf 4362592311) (lf 4362592311)) (node (lf 53332690018385) (lf 12349300792) (lf 53332690018385) (lf 53332690018385)) (node (lf 3350935) (lf 13960085584) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522833) (lf 134153572876356) (lf 77978150488493595035746308)) (node (lf 52228882882575) (lf 1008900880973791267) (lf 52228882882575) (lf 52228882882575)) (node (lf 141300197744817) (lf 7379508364282998194206) (lf 141300197744817) (lf 141300197744817)) (node (lf 942187) (lf 891803996086911014) (lf 942187) (lf 942187))) (node (node (lf 40134926082057) (lf 3440961) (lf 1153052357497307172) (lf 40134926082057)) (node (lf 57727112224777) (lf 1008916280780783688) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745161) (lf 7822203208151649861676) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282160193960349040712) (lf 936845488643768328) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 96217938911367) (lf 3228021) (lf 9076770962947600744504) (lf 96217938911367)) (node (lf 106114751783085) (lf 7084333429808762830864) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027399313) (lf 7379562419573154644020) (lf 14027399313) (lf 14027399313)) (node (lf 132507192074417) (lf 118756785979406) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 30238247673875) (lf 900809545872900120) (lf 30238247673875) (lf 30238247673875)) (node (lf 65424633159703) (lf 783709901670432792) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 140747891343368) (lf 1777753) (lf 1777753)) (node (lf 16443580633) (lf 8560027923010472411158) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1089541) (lf 3408159) (lf 135254426697816) (lf 1089541)) (node (lf 417827) (lf 1008901980485607470) (lf 417827) (lf 417827)) (node (lf 1614019) (lf 7822320294045380313118) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 1044943975603830854) (lf 1990851) (lf 1990851))) (node (node (lf 900799099506311300) (lf 3342663) (lf 1153022670817132582) (lf 900799099506311300)) (node (lf 59926403964965) (lf 1008923977362178134) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502109321) (lf 7822284272944942678060) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040960235) (lf 9002902895471056437256) (lf 16040960235) (lf 16040960235))) (node (node (lf 114910844559503) (lf 3441021) (lf 1153051260133146692) (lf 114910844559503)) (node (lf 1466419) (lf 963849490866290704) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 954868679756480566) (lf 14295916691) (lf 14295916691)) (node (lf 7986913395) (lf 1153022669206519822) (lf 7986913395) (lf 7986913395))) (node (node (lf 118208171548823) (lf 86865915215902) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339638497305) (lf 954846689523843096) (lf 31339638497305) (lf 31339638497305)) (node (lf 119311441764553) (lf 828747553117241358) (lf 119311441764553) (lf 119311441764553)) (node (lf 25502318700) (lf 1153040261929697302) (lf 25502318700) (lf 25502318700)))) (node (node (node (lf 11074117765) (lf 3326247) (lf 8560036937906308562980) (lf 11074117765)) (node (lf 125906229436549) (lf 1080962877555081268) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670170696942895236) (lf 900815587817930792) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 82472499068936) (lf 15638241477) (lf 15638241477))) (node (node (lf 3020038157) (lf 3490139) (lf 891813893100847160) (lf 3020038157)) (node (lf 130304007577741) (lf 7895891089861657165840) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906611409) (lf 7379508373079091216430) (lf 15906611409) (lf 15906611409)) (node (lf 1957999) (lf 6051207673089068548108) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 79168461365264) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412501) (lf 8855401004873196158992) (lf 64324987412501) (lf 64324987412501)) (node (lf 117112149942421) (lf 8265042170506912530496) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443547829) (lf 17181081620) (lf 16443547829) (lf 16443547829))) (node (node (lf 48932092846103) (lf 954870333990141982) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548443) (lf 8265105198911463276568) (lf 1548443) (lf 1548443)) (node (lf 190221820510282) (lf 1107970730417373204) (lf 190221820510282) (lf 190221820510282)) (node (lf 17248952513) (lf 101166210285606) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4765048839) (lf 3359031) (lf 8781532974780047196196) (lf 4765048839)) (node (lf 88859811084653856798556166) (lf 954868685058244672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 1008911876090232872) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 17180983304) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961376916589078724614) (lf 3260777) (lf 140751985311832) (lf 9961376916589078724614)) (node (lf 11142328850567594852366) (lf 900799095143464976) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130855843971214) (lf 7822320302841473335342) (lf 130855843971214) (lf 130855843971214)) (node (lf 1958119) (lf 9076536751577721241612) (lf 1958119) (lf 1958119))) (node (node (lf 83418980840614172431630340) (lf 1008913528579162128) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 6936804533563976614036) (lf 864774695634141208) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 8855446078252865290324) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 11812388886) (lf 16577781975) (lf 16577781975))) (node (node (lf 119309428007049) (lf 109955995164712) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228309023) (lf 7084324430306089467934) (lf 4228309023) (lf 4228309023)) (node (lf 193520556769360) (lf 14496784472) (lf 193520556769360) (lf 193520556769360)) (node (lf 3514795) (lf 15973351534) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3293461) (lf 118760544075846) (lf 1335429)) (node (lf 1288081174635470862) (lf 1080958479508570156) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 141300197695665) (lf 8855247890182446678046) (lf 141300197695665) (lf 141300197695665)) (node (lf 106994141370981130044981282) (lf 118759068229720) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79791760605869319544422404) (lf 3547567) (lf 891809494383247398) (lf 79791760605869319544422404)) (node (lf 10920940896786378424328) (lf 963886874261880899) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 119310502125765) (lf 7084360466799689891884) (lf 119310502125765) (lf 119310502125765)) (node (lf 13282160193960348811304) (lf 7231952413996934955016) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 6420178585566483398790) (lf 3211639) (lf 1153052358839484472) (lf 6420178585566483398790)) (node (lf 132504104607919) (lf 8264925050528321617936) (lf 132504104607919) (lf 132504104607919)) (node (lf 16174948553) (lf 8855301945472603127860) (lf 16174948553) (lf 16174948553)) (node (lf 132507057856689) (lf 6125057700878335901710) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 47832447000599) (lf 954846689523949592) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104703966975552176150) (lf 7895990173451506008088) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348809) (lf 96767426265100) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248886969) (lf 792724803948953622) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 4630585349) (lf 3522847) (lf 17181769832) (lf 4630585349)) (node (lf 1466531) (lf 864790088797028387) (lf 1466531) (lf 1466531)) (node (lf 11953940565910847266882) (lf 7896161313535881281566) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7315726437) (lf 1071975468972752984) (lf 7315726437) (lf 7315726437))) (node (node (lf 1138699) (lf 3293515) (lf 1153030367398641702) (lf 1138699)) (node (lf 1351139264859291684) (lf 1080987066810892384) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 128107132035209) (lf 7822320301741961707564) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742765) (lf 1153035862943596552) (lf 7315742765) (lf 7315742765))) (node (node (lf 114910844559497) (lf 3383707) (lf 1153040265150922822) (lf 114910844559497)) (node (lf 3691405331) (lf 7822284257551779889168) (lf 3691405331) (lf 3691405331)) (node (lf 8929188018558074372242) (lf 954873077803057206) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 90169885884436) (lf 16577880275) (lf 16577880275))) (node (node (lf 711652314142883974) (lf 810737553727979550) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106115288703129) (lf 7379562404179991855128) (lf 106115288703129) (lf 106115288703129)) (node (lf 14564384969) (lf 1071941932995690510) (lf 14564384969) (lf 14564384969)) (node (lf 16577847487) (lf 101166076067876) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 13221798021) (lf 3309867) (lf 828759099465728036) (lf 13221798021)) (node (lf 1026919682161262724) (lf 116553870237750) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12027736542807803314182) (lf 900818886352863272) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676901) (lf 1153003977105915912) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731940491) (lf 3408225) (lf 1062950678941237304) (lf 9731940491)) (node (lf 8707709976289488486564) (lf 6420178585559972954128) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15906414733) (lf 8855247898978539700270) (lf 15906414733) (lf 15906414733)) (node (lf 13503521126143666995246) (lf 101164465455116) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7748434236364146507923) (lf 900809545336029200) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 6420178589958019465240) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330671253) (lf 8855392024062220468288) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 9002749779680795328532) (lf 2023543) (lf 2023543))) (node (node (lf 48932092846089) (lf 1008893184392323102) (lf 48932092846089) (lf 48932092846089)) (node (lf 1466539) (lf 783713199668396062) (lf 1466539) (lf 1466539)) (node (lf 14765670554) (lf 972862741730230294) (lf 14765670554) (lf 14765670554)) (node (lf 3195139) (lf 118758396592166) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3178809) (lf 7969885242734605287460) (lf 13355786375)) (node (lf 126455515504802) (lf 963875879145463872) (lf 126455515504802) (lf 126455515504802)) (node (lf 57730333745223) (lf 1008916274136809512) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040927463) (lf 8560027915313891016712) (lf 16040927463) (lf 16040927463))) (node (node (lf 87420906365067) (lf 3195245) (lf 140753461706862) (lf 87420906365067)) (node (lf 97318524477583) (lf 1080943082922639376) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192777) (lf 7896161322331974303790) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946281) (lf 1153030365653811212) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516071190661) (lf 83567380332568) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857884217955877012) (lf 1008889885857480728) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 698139315229851656) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896681) (lf 118757322850326) (lf 16577896681) (lf 16577896681))) (node (node (lf 7969822186296669536392) (lf 123151745310760) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1581247) (lf 8264916051025648255006) (lf 1581247) (lf 1581247)) (node (lf 141302345441489) (lf 16510050422) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260681) (lf 107764488110136) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335431) (lf 3424537) (lf 118761215164496) (lf 1335431)) (node (lf 87421510402190) (lf 95668450803758) (lf 87421510402190) (lf 87421510402190)) (node (lf 1153027620231151792) (lf 963857187447685150) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876131) (lf 1044936279022436408) (lf 1876131) (lf 1876131))) (node (node (lf 110510650499207) (lf 3260741) (lf 1098975077242667046) (lf 110510650499207)) (node (lf 7181033515) (lf 1008922877850550356) (lf 7181033515) (lf 7181033515)) (node (lf 114912455614601) (lf 8855247897879028072492) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175145189) (lf 1153022668803866632) (lf 16175145189) (lf 16175145189))) (node (node (lf 44531361898505) (lf 3309943) (lf 1153030369411907652) (lf 44531361898505)) (node (lf 132503030833297) (lf 7379508356586416799760) (lf 132503030833297) (lf 132503030833297)) (node (lf 16174948497) (lf 8855337974269622157364) (lf 16174948497) (lf 16174948497)) (node (lf 141303419314353) (lf 7305649321597894688782) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 47830836371463) (lf 963877532842246168) (lf 47830836371463) (lf 47830836371463)) (node (lf 35737953558581) (lf 7084360455804573614104) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287332377) (lf 1044920335097200652) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153056760913526968) (lf 1107982275423682582) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 2483200005) (lf 3260709) (lf 135255903092846) (lf 2483200005)) (node (lf 55528894341157) (lf 954862087988478004) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940565910645915652) (lf 8855401012569777553438) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852630117) (lf 1108016360619688046) (lf 7852630117) (lf 7852630117))) (node (node (lf 9597722763) (lf 3424597) (lf 8560262118987189125158) (lf 9597722763)) (node (lf 97318390292621) (lf 684626310882066448) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560226109437932765320) (lf 7896161321232462676012) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175177963) (lf 9003056017858387312648) (lf 16175177963) (lf 16175177963))) (node (node (lf 936845489248256140) (lf 734173610343907344) (lf 8707836094666878156880) (lf 936845489248256140)) (node (lf 16308936883) (lf 7822320286348798918672) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610133) (lf 963886874261880886) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852679253) (lf 107762072190996) (lf 7852679253) (lf 7852679253))) (node (node (lf 963857191877664902) (lf 864780749256523806) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 105565532881048) (lf 8855301930079440338968) (lf 105565532881048) (lf 105565532881048)) (node (lf 14564368585) (lf 738675560972320788) (lf 14564368585) (lf 14564368585)) (node (lf 17181819070) (lf 118758262374436) (lf 17181819070) (lf 17181819070)))) (node (node (node (lf 1543577607) (lf 3457325) (lf 7969822192339821985828) (lf 1543577607)) (node (lf 56628003282983) (lf 123156241842230) (lf 56628003282983) (lf 56628003282983)) (node (lf 13490512007) (lf 1080962874132037672) (lf 13490512007) (lf 13490512007)) (node (lf 9003074085041038983332) (lf 101164197019656) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11611021453) (lf 3514795) (lf 140750643134532) (lf 11611021453)) (node (lf 8707709976289488437388) (lf 7379409277394614468624) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 129757137731724) (lf 963865983540707374) (lf 129757137731724) (lf 129757137731724)) (node (lf 16175194343) (lf 135249326424076) (lf 16175194343) (lf 16175194343))) (node (node (lf 5704425491) (lf 954870333050617872) (lf 5704425491) (lf 5704425491)) (node (lf 99517816152213) (lf 7379409281792660979736) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406036) (lf 7896161336625625464904) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1684411689229664310) (lf 7969822183543728963604) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 84122774184073) (lf 1080953531370700830) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559221) (lf 900806791724859422) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 1107970730551590934) (lf 6510338135) (lf 6510338135)) (node (lf 3285391) (lf 17181229094) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208417415) (lf 3391803) (lf 8560262117887677497380) (lf 11208417415)) (node (lf 31338833174565) (lf 1008913531800387648) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874309) (lf 1080980466318344232) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 792724803009429512) (lf 16577847527) (lf 16577847527))) (node (node (lf 96216999387271) (lf 3244399) (lf 7969876246530466807864) (lf 96216999387271)) (node (lf 131403519221903) (lf 7084324422609508073488) (lf 131403519221903) (lf 131403519221903)) (node (lf 1513262256791027728) (lf 8855401021365870575662) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1657386792662171752) (lf 6051207674188580175886) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 810731505810817156) (lf 783709902542848024) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 65424767508531) (lf 774702702415675416) (lf 65424767508531) (lf 65424767508531)) (node (lf 119311441649815) (lf 747682759421771784) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249001689) (lf 134150485868566) (lf 17249001689) (lf 17249001689))) (node (node (lf 1269907) (lf 810742494416699427) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 7084333437505344225310) (lf 1581121) (lf 1581121)) (node (lf 140752589652176) (lf 882795697320525860) (lf 140752589652176) (lf 140752589652176)) (node (lf 3195149) (lf 129754720993336) (lf 3195149) (lf 3195149)))))))
set_option maxRecDepth 524288 in
private def p37390 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7848f352c5885e4b12921c823105d1d96921889a8ec31d943058760a59700dc95352c580aa4b12964c22b0cea09c2963c67d04f54b16256844ea58722b4957826ea5831fec95fc889115e493a95ec4290ce215b422c52bb85f247c295cc1ef01654ade1fe91fea56b1cbc3b1528b91e21a5290bc38306aa485c94552b38022008432c8553089d0afe16582bf07b94ac68da88a6a55f234c42647d58faa2262956c6370d294aae34a92a9a45623aa953c4270c8a14ec21e52378862126c91b52a58b664a8e2958588a54314f421e529f8cb2154c91c5175885e45d294ec38f25154a6e93a8063253323c494bc0970ff3234c3fc529583ce01cc05852938d0a01dc232521b8452486a945c22b25154a461158385050e09c49208696900f246c403528f8afe1192946c015002206da924c22b050a09bc9248096a51719a40358270903308ac0a381c7070609c40d2884b0797240440c43798eda06ea1bac37907960dd2944c45d0b0917ee2ec85faa367020c8d952878c2e1d744728927122d4a1637187b8a37f0fec8df41bf837e3cf40e98ffa837f07440eb8f44837706fc00e81baa50741147e583571e9d4a067248e6b06ae396293fc231009e094293ec3eb0bc2480a93dc14f02fd49962e29264a4f30ae493bc93110bf242442f52758cce1a52939c29b05dd49c632e8258a4df153c2eb526d89fa1c0a935c0bf01c549a6085802ca4cf053c0dc52658fa21802479c88911e5498e32a91a2a4c31c443d34243845200ec1598242a4bf02fc08b522f878e48bc494518d83fa46342eb427d84661a1c13e4887878e225c4434873924621ca111c3f904454976296873a921b249c486525b846a0a94016523d80c648f292cc38504e1495e1f98418a4ab04040a052538fe61f563ea88a508ad494600f8632a49f19d422bc42908ad4936214806f08b124464808910a49708cc3418632a49345c43f9453782aa15f429b42798d0601d413c524780e20302922c095107720ec921c9270fe949068b888eaa47f48ac45c523d8852115c04a923b914a24943f945438a8624bc45fc923117d48e621784af246f012c22747378c661cdc2eb5235813a050a919c00f107224943e95231878e222c917c93710f948b611491ad048d24ae1f484028fd324ac3f488d70bd510ee213843aa457249445252299f6a3fac1418fcca44f174c26d52258452090a911c073015948865678ac703422af290fc08309d94876213863b08fe10ea90dc3510c7a00fc12252198c76120c34a521787662116422892510ed030615180c1022d48560a78180844b06bc112521387fa1efa901d2030bd548462ee844109b5483e1f78193042948361fb876724171f1c3de520987d2101a903c5df240b17b4901c4072403237446f8892a3ff07f411051fd8f9a1fae1fb87be8af315e43f58830884717ac29f820483131ba43df83d30d61060e0c180150311108611880490cb60d9c12b40b588460f2421040b3816a004405951fb80e602ca3ecc7f50faf003c3ec87d6a3f31d9c3de51f7861e466a40fc923103d47d61fd87c0a3e720dc3fb48178c7a090a13dc23304f51f8e3f18816a3e308cc33e8278a3df177426f51ed80aa06128f5d1d510f1231e49288ea8fbf1f7c46385a6a3cf053c0de487b920221ea7e9d1e700c2018c02e805b1e1a3f947e982f704eb08cc13a51e78242018402e91e71faa139478351e98992175a8f3c05b046646ca8f2c42f0462015c01651e38a56175a8f0c5dd0bad476e8ed869491fb249447e51df8fc6244a8eec5810bad36de6db85d6a3b7475447651d991a622828ebc72106554756493883a9187159c2d3484380a60db40c247e78fce210a061c20101850bce17a82f307b920de48088c6905b230c41647f1906e17b43f888e0a397472c41651d384fa1a0c34387c0a3a31a1c13d51cf846609f28e6c14f036d472e49b88d482e705cc0bc802ca39317742ae51c789ce13a480a51c5a35e17b28e1cfe71e1213947f251c18a0a3f9a111c1fd022a088a8dfc6f30f7d46f6119868904f946ee1f0841c9003246c40051b982de46de44f88159202205247cc91b11f146d6493889aa3671a2413d51b19046235a42ec92d10b946be8b388d6918724dc49447eb8fd6230a8d6c8a111a621028d5c5a72353226c49388c4a34f1a548d2c89b124e23b28d1c6af0d9946864368923125d467e1518304a33b4554499490782fa112c2b24703a3061aec49887030fdb1fb4483519b87c210628aec3b722b9466611a823707b9465e15182daa32b21144928898a3270a0c7e4517787ce45da8c8c88d104724b4411480da2fe100a3f7c7ef1019214e3ea88530541463e0878222a31b0554110518b8866175a8c4c0e104920b728c3c1590e7a157a8c2c6bb0571460e35d87aca3030a8c1f183dca2ff459c446517d86560b6a8bdc3e907ce336a8bcc25d1f9945de1988394a2eb19642275173907245c64928844a2df100c44ac7f11129238e3ea88e30c2d219e484886690c324dc430516d829e00b28b5c1fd044545a6295855e920b1c0c3d6890522cf24b4495516587d6101c8b1c21722c3222c8afc937105920d646f8834a2bb0f7c20c515b87c60b5a8acc3e922af101c0678893040e45563f78828a2a7033c103812522a3208c4968808a29f17841f58214a29b0e9c204c3e70811) (ReplayFast.packedGroup 6 0x4dae2e181f50ab21e8a9b4c383070a3e4a9b3c7e110994bd697a843aa6831c2435351fb80e64d048fd53659e3e11a478e53638fa622629b0c01503794b46782811d1da147ee8fd801500e606f403981e503ce4b447db4849909209ca9add1a526b54d4e9a9907908fe419a9afceed08fe3b9a9aec48908fa41aa9adc63b0d254d663408464a6af3c8c2398f1ea68f3c8c23f8f1ca09b413c23f904ca3f74d1c03991fb1f6d4d567e084891f7d4d4e239846920d54d1e039929525a24d0649384eca5a33efc7de8fc125a213bc7dd9341268b474c7da53418cce12249a58fb308ae4b8614392e124563f2447588dd1f961dd47e352d19f821224968532b80724c3629e8438a5d700e43eb52e59a7a2f1c1d18d1ea5a311942c1892d0d0224967828fc11f663f244928fc4a5873f042398fbaa5433efc2388fbaa34f00f431d91a724394a6e2ed85fea52341641439048a49313bc8e9c2f9231f1a0c8e75077a31e41dc2349068a31f11f42389066a2ef0ff48b54937902a003a492c0670df62492496c68908c9249e33d8464924b19a4948492380c2492248ec47b2535246e334932a921319b4961490780de4baa480c23323a523a603d934691cf01149a248df80e24d0246ec4772619234e33b930a8cd70e1433548d180d64b92467c06f25a1205e1148816919b1774483424184520902123c229048d09161148244886f109c21b4439884e10e221fc427087d232e1cf917684e708ac139426b845609aa22cc42908b109be115826e84db08ac13648bd87f2463a22dc42908b5225e24192a09057225c415480f912e203a441c8df1105053646f814c9113237c46e47dd91121f723f2c8890fc91fee44487fa90d7234c43547e191a61f82456c8d3115922c648488b090a32424428480b9212202a436c92310d92206496888090ab24b442a4885926e2212437c93710dd0cee480833a916f240448e44c79236131a408c91b102122d648d88bc8fff249c3ff487f924a21fa3e9c9250fa5185e47486169167239c30b45cf91a2173a442c8cb0b9d220e46785ce910323342e744c7916a131a43fc8b3098d21ae45b84c6878f22141e3485991020f1a42bc883078d215643f83c6867721ac19d42a190ae0a82408c85505411f7642c82a0829b20440a6400f8fba003a3edc7db001d1f4e3e9800e8fc31f8400747e58fca003a96cc06925b14b2603792c8a52710c494952d588f24b52938c23124e109e611982788487190c1214537886614da927c06f249d08960fe8224a4370a3490d51f787e647da9a8c07f04f5055e0ff815684ef08cc13b42598462096212bc23104ad094e118825284ab08c412a4465886211921a1c237068509461188250843f07f410f421d83fa08729a7c07f23a1160e3428582a69b01fc96352dd80f64b728dec08323794d2e034806f1e2d114e33384292556114a9a4c1a900594d1e09580aea68b04c4055532f89064cba9a1c07323f7079405842df83ca47ea138c66904564ca413842d985b20f3416f5341825602aa99fc6f70d1d4ce62e783c72672233a99ec12b25714a8602092a0a53b041c09f48c78cca4ca494e48a58cce22944639274a677012c058482990520f1c99cc8df11094cde1a28184909f222442752e3850e4b8a452c429114a11642b381bca66b07ac023932ca66749043495331809612bc94a532f808248648d292a0a42f0a1c90b532d80ea02c2995c28701364ca69208694a5534aa434953278fae229a992c2e101e14c8e119868704ed474611991d0a543109c31d92a0a643018434a92ed26254c7e8c88400a61f10a4987531d82a2175a937c55724dd10f6213843ca63708ac13852e3845619a497152c384564b6417392c2a4a7199c92953198236025298bc07f04f94c563338456a62700cc0e98096a6230434016530f8ade1162986c63924e923ce3fd88f30d254bb647987faa51f1bcc8fa4917828e07240d248e583d24bb2462c081251d160e21880810b06119240cc06b1031206e2ee855e8cd70a1403088c4801719ac3558763122e2484493888911ca206c30b800b03494c2e38786a691ef249c47b5309a57613ba983c6450a821d1a982c20b0371200e492880291ff246c47f530383d64bb2962c64f25894c063e485fea58b1554962487d926e21f41e352ff87ee1f2c20f52fd828e072429e804102dd4bee0e9853f0b4d4be61f18376a5cf4b9c96c52f7a5e6024a975c56f25d54bd63018456a5e71fec44488af08ab10a422a52eb88520a1433a92eb25a30e0c964489b884e075444d52bf83d6011c05651b380de4afc96448c9846646ca462c67301361cbc3b192d1109d15960ef80b08ac315842e88564913714f402085a7118a232449388d31136247c21e86050ec54b8603792e0a57f4afc42752f191421d1a977c3e105a94bb602380b0889f10bc22752eba55e1162974c45725cf03c440388a8a59f226c493806f259d4b96304860325c70e0c13852e1a57a4abc04d52c180c64b0404b409b8456026a96fc6ab0d790886110925ea51f19ec21884a1251d4b7617b91f0a5b71894313802ca55f4abc45652d98cda115a96bc7670c654b5603192bca5a7126435352d1911224828efc92711ca185a450d1df1141245649289148ecb1d9404952cf914e493a92cd2c10125026e339925881330264000809aa59b)) (q (ReplayFast.packedGroup 6 0x2082463c3f308391a5e1438fb68137001c24d80770946119c7de809b1236239c34b907f20d23e24775469780ee239c34b8fb9118e3f024bbc427028e14f43e988990871231e334921911da46d44e18ecf118e3bbc3c08ef08d2f01dc473806704563ee421386971dda047405c803d12ee226445c843909fe16442cf8b7492ef200c3e980ef028a4c1234bc66924324cbc47691b5259a1a5a48dc0070936128c0f48f511f7d026e00384a31f7e3ef400384670936019c2518c630136246c4bb81311f8219a483888ed11d646d48b8931b1d9a270c76783831dc93b367c5838320b925de48d809b00ee019c05580471f8219a4799924120e1246e03b809b255604c48f38fc10cd241c447691b51f724cbc34bc9c31d99026e04d891b0d2e41748319061118f18ec4634697a6d2073c5b6409b80ee019c11592ab0262479c82686971dce25dc83590891dda06f404d80b9007a05149b34ee78cd2019c826869712ee06f40a28ee71f0e4cbc1c28f589dcf019c11590731ea63b9c04d80b900724d9a955c07725534d840554c63800e019c24d846718c64aa47e0866920e223ac8b88fb725c63db2799c669209a4b8c7c5932f1e654aa60ef8f519f8219a47dc932f1e6d318e033849b08ce318c831908920e619a47c3932f26d2077c7ac4c638936119c7a8891b071e15c46314f518ce6019c24d84a308ce077c7a883851f723e1c7e052a188ae1bec95450718d2a18e431d90710eea41d28fdd2cf1385469e4759085a456493a83cc66708ae18ec955505f8c761a52826d0610cd23d427c9d1a9086d3ba62ed84d89dc73ba47718ee7249e18ec91588eb24e93e4603380b9023a493c45488070376082c0774f898cd2469a7c3c63b04e11a5e79b8fb703aa3efa003c00700ea1a5c05980b1008a3e1a3ead0611dca1f5482e4f87925a4dea78cc17502ad306e31c8694938700f490e4849871e4ad2003cf05000e3ed20d3c6450879001e7d991fb0d2e212400393551f7601a405981310232493c45388a9236a201c0d389c3043e306c61881931a71306e0cb81951835270e5e185770ade3f243c18fbe834f3b3c05c80f105ce3e4446986350c9e3e2c0c8c03d087506360cb8458800f3c148fd8849000e3e1c34b92291e31001e7d991fb0d2e21240c680b30232064478c81311f76270c032924f115222ac40383cb1f263e2407780f3000e02e412e81a726fa15dc3c38eee9f1321247de924f115622dc4538f8f085201948fd8fc10326065476893791f12011c7dc91751f8e3f2c3c092b51f91270e5e185770ade417c7e487871f7d06468fd8f6c831b212434b91fb1f7a01dc9ac80b301620464017804b008a011c10f8f6d00ca41340c68c31138a06444e180b91da106360328fc11f6606340ca8ed11f7208ac54580b926c5413603289911f663b447e2937901720b9c40280f09f273f049ae8fb69e332dc463a819718c121264248fbd0d2e3e4c9aa93650c9e4dac78c4f93a6ae4ddc9a348498d2e212403a892d1f2601d4058804501664c2409f4f93909201d449686971f7a4cec9a94f859f2603c2424cf8510923ed47de936d25413e164248f849f1f19a433a907890931a5c8fd8fbd00ee4a4c493935908ca19847c78065016202cc0258045023241349af80b9210a0b9c9bf80f1071e201c424537fa11211fc8395085a10a11fc8374f8fa6763e3a9bbc04b26e701dc058536f86aa3eda961c3f504391a5e34b84eca0bf3edc7d983831f6e3f047d982870cd2019c98d884d115a493c7dd4f51a0ba3d44830932f20bd1a5e34b92c302623ed2961c07725230114057507780ea02ba7c2d2c31f791a6694890568d2f3ef434b869923f607bc83b8f8509d94d8e9b1921ca6bb0a1c7d94f8580ee4a4c493892d26ba3bfc78d8f231f0a3c5a9aec91b1f6e3f047c28fb2938703bc4e18f92a0ef41dc950cfbb08d23ee283bc077124e3ee423f8fc09f27201c3ed4f8f9f1e11fc7c546998d323c127c4c03d0cce487495884588d331a649aa84ec8fab00f490e86670fa91a6634c84ec84f30be413c4925916a227234ccfbd0d2e1a648fd8077252624b49ac89249f0b0e0c1438c6092373e3c7c48f8b1f263e1431d8067123524967de907703d224947db50779eda3efc0328fc11e6e3ee47688fb3112e051c01c8427017208ac9b14699a0ee01dc493935d20d211fc83f46979e0a4a8434c864f26aa4dbc0f581ef253e3ef496884ef11a604fc34b536f8d32193c9508fbd25a24d548fd84ef11a604fc9bb4699a54247ec9b7937303d607bc94f84ef1eda3ef496881c30d2e027409f91d31f823cdc7db8fc7242e3eca34bc375163e3edc79b83551f8d180e34c86030d2d4df6767856f1dd54dce9b7937303d23ef496892a123f64ddc04e813f09de4df48e98fb2a6fb3eec214924f114e4de6033822b1e6e3b447b68147007202e43eb53739f7a4b449b792a126e601d49bc937ba49204fa9bcd1fb26ef2d049bacfbb1f7e15bc7b65373a6de4a848fd8fb31f6e4dcc1c18f6ca6e74dcc1438fc0a6e746cc7dd53718caa137a8bac55922e94dbe03b935909e14d5603b8926a543012c9aa864f089e170c9b7807725423ef29b7d36f009604fc057536fa6aa249c9b6c64f26d7234c27753559f7a4d5403b92c2a6ab3ef4961804b23f63ef423292930c32113c9b581ef26a9) (q (ReplayFast.packedGroup 6 0x4de612982510c3200448e75377901620ca22cc06108f219d404b923b08b146ae0ea853d008246ac21e53758ca24db60248254a6ab12949aa5369a56a0d4c8f5536783a241b441d8098a6cb010c95a91ad254d4d6e1c0935aa2db01e48b653638cea09ba9b0c63d006a1fd43f991d522e2205c122884905364d7a7e9c0971fa602629afc66900c2212498d833126bb0fb49adc2ef10ce215a0d3c541034d4d5e08c923c860301ec18053538cd21a529a5c34504891c3638686a6a68f00cc2428f90a68b196c129533b881e0f72969c64f25a54c2632e9308a5c7014c97148a98c9222a299bc04f02790dae029836b24f54cae029865b06da095a993c03303a22472920c2f724814c66018805d26314c3e0a7836503094c361b38256a613015c22753058062198c09086fb11e723cc04a52f589924bae2bd85d69dc73b8c122528b8ff24a2a950c663254145d602a9174a5c71944970c36504ad4ad61a992b4a5a324d43d752b58c8e0912955c6490875499e3369266a5531c8425486a6a4cf00c4090923ca49319ec3535241825e0c9a8f5d1eb07653b8e771816ea43b19bc13751fba10a1fca8f3c38318c1475e162827b0c32095c8d3c35d05e609d2162c2c506c609428cbc2bd07b90bee17d840d23ad463e018811b2113017496c907fa476024a839c7d320e31ff4069506f83ce488a836c04106a20912835c4b900924a52834c06b07064c6a775ceeb11d903c607880aea0c70f8c8cb504d81be13727dfc1ab02ad3eee03a92c69f73194412a47e7808619247c8835111461f9c1224f918a7a10f27c7d08510713e368d386929f171d442b04f8983be02aa7c3c073015d3d6632e82569eab0f4c16d4f53896e3d4639086a69e67197412a4f27858e0952792c1c91e471a5c2b787df8fbe22aa78fc147017200e478f4f2180e607940554f1f88524c9c34b4f1d8092094278dd21b0c7a476a78bc04b015d3bfe0208427028e24dc97e4eef8fca22bc22d4eed80ea02aa775d1d504893b9e03b84a5015d3b8e40a883e9d9b012c25880ae9d931a4c4768917a36a10ea477c63d0d2922ee45688f1117319a482f48a9808610f41228539266d2126334828904dd201e030828926251f56020930c86030c048c74763a6b6270a34bc06d261d16a639792a70ec622dc44f4501807a14022d2c5eb1102235a280c501117622e48da922b25e90da645b88ee828b4ac496c40f18b9202aa052c0752491001e052800700ea4d1422884ee814b001c4648fba8137469434740079f6a3c147d9809b01e2001c25c8fbf1f7a001c115806708ce493c45588370d2e201c45391b50852129425c8369109202940988ed10faa02e401e87d70872051429c818086d34b4402288e7003a01cc7b69375115216a42d281cf039214e429d8fb71e6e06141b48fc6915313f47e5871f17a2073c3cb8fb69093001c34b88070cea129425c81b910923db49ba8fb7039e2b3a403c4670972201c7df489d85c20c9a403d24f115620dc45391b50386201c0ef8f6d0ade169c29d8fc70f123f2a403cf371f96010495387891f8d1f5679b932b1da11a5e2588fb8837301cc95440f3868a0efa078c007013612947dd409b800e3ef404d80f101e63c5c7918f211e3e3e3c9a584af1e3a119c2e481b9026247ec76441b98c764b3c4e18ec9037223ac8b8922b08b2239c0398eff25c615dc78d87871e4d06e64bb868f24ea3c9437a8287059e3ca47668f1a81e703c404d80071f7a245c25d8fb308ce3e3c7dd924f245623ac0dc80f302324b447e08fb912ee18ec7e1868f059e1bd434b832c81e7119c92788a9100e1f547e08467249e48ac47588a9100e229c8da80671f1e25dc44e81311dc603cc07782e105ce000c90e906d20de0b3c38583269dc704c40f78ee31eda06540c98b2e9dc72b3c3c38f6d0aee3f2244ed24f114e46d47dc89c311391f560f7806700e6239c96887d501de02e444ec7991de11f5610581ba837306e47e0924f115e213c7c78fb700ce22749718f8a8373493c4548807115e10a4033822b00e6079c47392d10faa06e41438f911dc53b9620b871106553b3620b832c913b18ec143869511da23ac8da889d138601cc0f388e71dc5245e2578fbe81e33c147d9809b1f1e245c07841b980e6239c77680b901de082c0dc9267028a3d5401c87e4922f3ef40038467122e3b34424c58f000e119c7dd93751eda493c7e588ab116e2122767c823040921263c0878d1f9221247e34ecd80e6239c9688fbb0852493c45388a9100e019c1158ed1017203bc10581b924ce05149758f36922f001c0f281e9122d318e31c868e922f019c2c784671f763cdc9ba8f6d249e22ac1e58917071e3f243c08fca81e303c47e049778c6e1bf434740f1813603c244ec06722e248ac971924f1f1903c600384671f763edc970924e81373ecc04d8f04817b01ac971409b800e128c04d8fbf000e01dc2338fbd12ee02f447392d11f82019c76880b9138600f444c889d1006200445a80f101a6140417082ad0dea0c9434bc4171f9515ae1b4855a817b001c0f281e91f82019c11581c3084e119c7de8697018a3db479b8041112e14f40a38899113e1f4c41b80bd0ad51a5e2338f6d1da21a5c79b4977800e126c7dc409b81363f0234bc041017225da04dc697013515ae2d585a7040e179c2b5891b910a) (ReplayFast.packedGroup 6 0xa247054e039afe0a0c6be4e0185220a147094dc1851a0a446be4a5d9b120a2c70247df8e2e19f4a3243db840207f417b8116859f0b3c07142d38cae0b4c12a40078fbe001c7dd8de2800f001c6f3827f07b529660ff820114b2297401647df800e379c6f8828d07b737846d68de4800f175400381c303d207bc0f28dc107b608cc8e8945b0b124b1c700892d1c4637446f58def1b7a37a46fb806d0fbd380605392db04f50f6e00381e503de17541ed8e0128ae4d521edce011b820f6c7078e03000d383e0958de49c071e140f281ef03d2070c7668dd11bc637ac6f78dbd1bd237dc035846b0fbd0f6e0038e0109da192c1ed83d5096e1c543538de50cee0ef409b830d06553706038807500ee3704700cde51b7e36b46f04dc1a8aa13ca003c00703fe07f46e88073036d36b60248e0c8ad71c5c3259248800f15ac0598007008a011c0259227096a127c6cbc5d50316161c2e9855d1bd6365c6f7456b800e01146f2804b0ba604dc26d40078316174c2b58dad1bca237c6e080b111ce001c26d4dff83020dda003c5d5096212bca2d849b0b0e08cc6df80069b8707fc100862b0c5a00b26e0c0771bca237c2b584ec9b7f378c1418df09b5b38346f246218c421b322b5c56b026e37926cbcdbd267237a22b5c4cb0316174c2ea80b30156119c25a84b7093e016c03880750b0e15ac2ae8dc11b7e195c706825505a6365c7138dcb1c5e4ce471a4d97845619a46d68d971c2e385478f8dc29b7f17542e9855d0316161c6df8dff1c024ce470182831c69380671782831c0137fe6ff82831c4d36fe6e582831b7d383616493e69b8317542e9855d0316161c7088e0f1c1a370499cc56f0a7a07245e4420f841a083c99c530d8cb64c321b6c55906d93b8e32383571dc53d463288f5093fb033c4fe547f9076486a8b9d173244951f60999290a8f707fc1008233010600b2a3cd1d309e149169229224a8ef08040fe811705fe13aaa3ac29103960262a39c2f700f651b68e9946ca8e30a0404a4925924a10eaa37c63705121a4aa36d1bd09d551ae8b08404a8d3121c2478e24a60b123431e828f2609519e42f8890a4cf11d49335455803e008433b9454a683192c33b9340926f24dc0b754658c961a9aa31c76d0b09241e23c8906a8c307342b784589c47388ca30846d090638b2711ce231c4e11dc71254619c5e11ac71a545f886213b2a2ec43109d5516e0ff8201085e012c016545383fe08046ca91e528a51c2632586af0e121b32a2cd34d1bb510e68da87d702be10e2a2bc7850b11515632583d90baa1abc31987910f0a1ceaa29c031006e366a3efc53d0fbd51460d392cb1b9150b61e783d926f650b402983729b2b00d40188d9484b3014c12c544f92ce16444af52e980d24ba2a26c05524f50db61b68186a4971abc925544b8a1e050aa24c1c1119216122b5c1ff0ba617540c0856b02fd511e3fc88f1288b199434a544384920b52a1fc063051650faa20c285287f075c04b52db83fe080496d543d8e2a1a9aa1dc499124d50e637b8690a86b50d41215437a45a10eaa1ac8410ff23f4aa19c74b06e550c6a188057009635f2a18cd83009237faa17c5e1282550b60ff820104aa08c430e802ca8570fac20247df8ada1f7c95e5429810609ea1b3c36704a51b1635f86c50c65509e21984310b0d50961f383911f171014447c873111d05f60be8f8aa84706cc0da802c84b30db412c5421885e1362a0fc1af043d50760d791fea83750348d885eaa8335034a0bd1b10bd950562f78125101f203c4705413842e50468e585eaa81f1424278540d819e081a899d1231d6a11bc899512d890211fc7605083a24a3aa4246912ca0a3040423184ee9cf339e4841828920a1502e28584daa813194c36686290ea9096632d8258a80f0fec185c76d0f790c1e18583d3060d50160d585bb0b11500e3e1876d250950063b6928ea7ff1f249fdc6e527f54ff644a85cea7f70fec3df53f990c20ba29fbc3f708314fd62998156a7e7118c27653f1877a1f4420e53ef815e07e29f6c3df076e10729f5c07b04e94fa614d825d05d54f569ea892ea7cf195c12a53a782b24e9a8aec3f322b94f9603f91cca7c70f7c20e53e190fa216c15b53df877210729eec65704a54c0641a88688a37146c2ed9300a7b71f1c8df53d98a1604fa8aec31522b917f63e285fca7af1d141ad46e78a261b9c08384f0a7ab22fc2a353d38fc222ca9e8c6c70d8218ca9e7c7450f554bfe18e92fea7971b8c39340db81b64f2a9e6c2a30622041c37983fb06114f2e06a802ca79303ec06153c78caa113a9e2c80d0f554f0e20193c1a2fe1eb29dfc17b0abd0d6e1ad87aaa77b21cc41853bb84ee46f437784eea7731a0c13b53b78dca0fec182807b06114ed6140909c918320ac46053b387ee1f1c1f093b1877a10729d7c65704ad4eb635987aca7571fb438253a98a56161a9d3c73d06e54e9612e8392a7470c749d0c7cf273f0ef405a539d8a2218029cdc5110bfd4e660bd8372a72f1f442e385fca72b24cc44485e8a7270ee405a539187ee1f1c20f538f810247329c6c6bb230649dc15b48578662097442b886705d546860b1820486b746841ad538b87ae0b5a9c4c52b0ab54e1e1e982d6a70b16d42fe5383866221f29c0c5d90bf94dfe33e8276903b208c40e537d80a609429bdc65104a5)))) (q (q (ReplayFast.packedGroup 6 0x10026d3c3e7053610041e38da586f60ba26d1c65d089d0e662eb84c909e10e5e1cc83c1072d368601a863d1239367e29f835702dd212603088489b3b127ca3e48a9a36a47544544d9b8c6e4cfa6ccd3550c9e36566c792369b23193c24c8083089e249c6c7c5dd23c5363633e90771b17147c3534d8980e6053c0ef81bc9b0f1a5c95790689b0b376437b8dda9b070d5c1224d8180de4a826bfcdf31bca0b2432b83cf07b2226c1b982529afb4ccc1374271870609c26bccde91bde11ac6f54a5d8c9229726bbc1931ba129760218a5c921301bc4844d75808619249124d738042494252ec43b235a489252cc8c303a24a5c42048ff8c924d9a461c64920d922860b6816515891c5638a9464902718ec21d46d9a38a1eb2106c20d1bc90d9e28284ec85a70eec0dd42cf809e0b4a106cdf3041a0d9c16786d91bc20a046f146d98c960b2438b86211c1a1d94027871728ca141491342cf9b561f7c52c86d911420b3a36cca5910260d9c3ab87850eee1b6470682c9002250b2167c81314b238c400384a10fbe0b3c71b8dab0ba617546db846706ce230c6ca88ff039a516252cc67d14170be413b48ff80ba368471f811b20fe4af2461c67d1c1a004413d48138d9e1f7c6d588131143127427848139b56204a167c2cf026a135c25e48138d9e13ca167c2cf00a2134c25e46d99c0e38fc14587851c411aa647f86d886cf0d9c33e8dab119209dc2d4c2f909e50d9e00384a11b0e174c2ea8d7f0d5235e41b38d77039216a46c08dfb03ee09fc1c18e0d0eca50c42ae853d175d16a66bc8d771b0e07246bf85d50f0a16246c6838f0ae207cc5d84367800e1aa46bc8d7f0942361c1ea85d5113637ec3c285891b1a19cc1c7857106ce2964a2a87c086cf001c3c28d8d0942361c01780551b060d9c2d446a9800e1aa44098dfb1137014c706481389421e140f088128b531e442d48d8a902717540fe91cd037602042c246a9800e1aa43b28dfb0f2e363a3b2c0571c191aa60038d770942361c6c183670d521e446fd8e0d00221ddc6c08d7f03fe07f46c681c1070a19cc2b3889a8d530d9c00384a11b0e35dc02084271afe08ac38b864b1b1619149538899113e24443b287851b1a19cc397930711c60d5c3548e171af91d9600383cf07b237ec1b982c926f50d9e00384a11b0e119c235856b1b0908366f984a1000e07fc0fe8d990472195c70682c900a600440178253068a08341b394311b12361c6bb863b09063e4429e889f102a20dc97e8d79036e07040e188c286cf37c41448de2841b37cc6cc86570592094c1a28a5d06ce1284706805700a615840178011009e08e400385d51b8236ac8e8858910261d941068db51b66369c6dc8db128d2228496547659bb237546dd8dd71bbe377431d93470a7a1cbc978420d80ba083471a8e251b3a372471c9469023607143b29450841b08342b88e3d1c56373c31d9347114346dc97e420d83fa2284116822f1416274410693e0914322846e78d731b49228602e856103fa22846e58dcd1b8e3644a348665259614ec2d484270172228c61b81990fc922866b98d9f1b46366ca3492cb0e5e22826b9c1cd00ba046c05c8eff1c4e38a4a3492fb23e6024a409c5d50b1200bca188d871aee35cc6bc8d751b1a109c97e853d028e02e4032857110262a543e94d999b32388a6d5d47300f636ba1edc07b07b536660038dfd1b323714008807b1b56374c08c811b059e367a6e9c4a1000e37f46e08dd31b3238d46e280831c5e15bc23c8e05006a073402f92f69b8b12840038dfd1b82374c6cc8e05006a38d40e6805f0baa474471e85891b8a37d43f9809308ce11e44968e2e9beb48ac96a88c91c5d37160038dfd1b3204641ed8dab0236047c6cf84d31c6537060ff85d503fa01fc9a794489b5f04bc1ed4d99851e378252ec0071b3236bc52e8e129b5f36046e08d889b33001c70084a11c1a0b24029804f002200bc02b91d31bea1c6c9208d7b000e38046d78e0f00ba366471a8e1f1b3e389c24281d70172046c04990890fe638bc40193252379366602e9469052237146cc8e1b1c3a074c44b811b0ec937d6700801123a6380a250c007079e0f646fa8e0b0942195c70682c900a6094c1b9878f1c0251cc7084e019c0236246bf82871b0138466fa84a11c1a0044a3c4e0f9c420a4471d4daf9b6a0a446d744a19c1637d40038dfb28e6383c6c08dc109423622707cdf5000e382c6fd94731c1e12847094e0f9bea001c7058dfb28e62974250c7df094213b26fdcdfb1afa35fc13f8d809c1737d40038e0f0f36382a707c5d31c1a013c02b84da9c1737f4a399479243e37f2167c201059d380ea3984f09bfb38447018d889beb383c2878e0b1c46383c09a8dfd0cae383416480531bea1e6c3c7942c9beb094c1a2820103fe4794a298de91be236f41448291090e378c6f391d106ce37dc6fa872f034e228645093069bfb37f47114e0b9c4600447068e0a9bfb38543cd8dfc9b5736d41478daa9ba737641478dd29c47001c6bd4e1785921b32707c0071af61c6c70586571c1a0b240298253065a0ee41e783d906e61e3c6f382911be138067008e0e9c1738543cd84b31bfb1f7c6fdcdfd05160a146fd4dfd9c160a046fe4e159bc20a3c6f84e139c3e0a3c6fe4a5d85222972708ce111c260a047024e1185120a3c6fd4e0f9c3e) (ReplayFast.packedGroup 6 0x426084802ca90f187c30e83d7079a0aa41b9837100a652160b8802ca31b47fc8c681bca90750fc1eb83cd142952065d98d45032a3082a3ec33f0e7528561b8837300a60952508ca11142a18caa3dcca9074e2e22a39cd49074e2f4a55dcab7157618caa2cc6f3237e516436186cb28e55166a2c82a3255246fca39c505251e51743ba876b28e551e639e87aaa8e70f8c1fd94551b5e0f641188370822b0fec94b82a3022a51be701934f061951a63b691f4a8b70cf4016545984961a8c3a791f2a8af298c1d289f88f3f1d3c3cf545587c646048cc833f0c65514e1748389042137066e0940ca8a350c49e1544982f64a823f7c7ef11251a6e8948fd30d36511697d94418dc6143419193bea87f0c149558308a86b0144262543187d60f9c610542d809e3ee29d3c3e9274d4f9670a84c0a55701ec13d471ba322102a34dc71b14fe29ec34d86c10d8e4f9438c8daf25093cce78486a198de33ac69993eb22f11a6e38d839d23a233ac63793b7185603a43e183f10dc6143453d8a7f03124a1439287570d421a6c699863304ba1dc46ac85e30342085c9de839693470974783471b873a3ccc36086c727ca1c2c38d87190626484c942945d0f7e0f94200888b22be0eec6d789a313b228b49558a5ea7cf371c3b38daf1ae64f9a782cf051e220a3c1418e4326723c1aa02ced51fce047478453e7804a045a9f2c50d0dc64efe35287c30e514ede3e18dcaa74f0f9c670538b82423b529bbc1a1042123e683c8376907b23e441e537187ba46641538632a6cf092c16c5347a8d6483a8e8c3fb0dca0c4c151919f276e47443e04f338f861a943718f32a32f0f8c1ae91969fa73f4c9a3536384ba428a9a3c3bb18de2ef4699808925ae0cac675825d267f39747e6933980ea09d27e9cfd30d660e749e0840aa6670f14175532586523fd297ec32d1fe94a8622085c10ac14a5e1fe87c09fa70eec1ce840b111a208c96b832b1fda49c47fa878d0f321e5c7e98feb0dfa4702938c32b17a62ddc5cc8bb304ba3fd43cb8fcd1fd64ee437b8fee9fa7381c1028fd31add49463788632a2534a8489452258bba4892894d12924a233543598d1527824822928d2fb1a5649448e28c9ca4a3292452686c30d9636bc9475129a252345492886a50f864bec66a92970b921e943ab876d1a4e342c62e825d074a1004445886f072e068493852979a2a49443e18ba725fa1004942888b0eda457c94b8d26a5fb2e9c68a83a71a154bee3e191bea2534bec68a912919aa482444691671046292452692fd174e172410387ab018a1cf499287a70f461ec49838443248236ba992c6a306560b6412b8445260f141426e52fda41222348b3882325f944a668a8d2b22524bee6958c9d0d760cb47f65129a5f622348b392fb111a208c15192a91492293498385c9040a1eac3d681590e7a4c94947877d1b5e1ec422185611a46150429f91270dee44a2992c7a70f421a8c6d75307974e4bf670382050f56348c0ac873d1f2316fc7c852fb880e0f9c68552f187ce2032973c5e3042d4b4e1f58216a5434b4c3e192a0a5a70e7468a840b111a459c9d692d2a5b7141490852d7a51e1e048df52d39a2a34ac1ce840b111a459c969918319394b4e68a8d2b073a102c446916711222144411888b10c24b4c66a83e918ba0cac685825d040e1eb406282d904720a4c14a811b0dee0bc296ac50509bd4b4e9698781251d4b4e8df92cb86563fd2957c0e522d54aae074819304214aa637586b0a54334541ce9251250a342c3b68d270802222c8af8dcb243e305294bcddb24e3372c60a525187d20fac66a8dfb182949260c581f4a4830a9c3584f27809e3c9a912c44109b1487e0d085e30429485e0bd8560a3e7110c32f51c5a3064674a0651b78762102a83fc6bb207541e61eb82dca0db0b6416e82a306551b86430888a8dbb1b7437086329fa705647c8c4410ac13cce286872485570aac3584eff88ba162a280c4690a01367e01f8d9e9b1b12dc6c64d878cea361a6c0c4731b0138fe334946e9c7b0184a204e3b88f250fa71cc03b286938de03492e69c6b11cc950476388fe1d8a70bc46d20f1366e3318d9a9b23385c6c84d838c725112323c6471b0538ce29994049c6300c47e94807891e201a717c64f255138ae01d92aa9c53054c0de433b845e0cea150c22d05411f7611687dc90a708b44294811845a2042263c42b098d21ae215886a90ff10ac43f4e27838e485a6e2c5db1b89367603b8d9c9c47010c9554e2180de4d8a70fc67b25a5387624292ca834f01040d34e1b83c24f9245ec1fd1179385e218947a9c2b015c799492d810624b2709c05724e138461fa941c9c1f22549044e0b9046459c10293a70f55381e0b282049c0b141c2784e0387f2045410e4e01a6e2136a6fec5df0bd537ee3728df58f86484a2fcc5db0a0e17e22bcc5790429377e1d2840a9bbb085c9bb8126926f02e401c89369bb7178c0ca82149bb316642f74dd78636107a6eac0e5042d374e082916a9b9f0ff43de4dcd8ea24efa6e5c6e3242537261f1938b06e1371e377876b0f71371628384de9b8320ac49a87ac9b771db43d04db98eda1ee26dbc07b04f936c66d884f09b6b015493793c69b47137c02b85dd1b4536ce37486329b63497c03e84ea9b5f1dac96b4dab87fa484c3de86df25ad36961e283e71b4a)) (q (ReplayFast.packedGroup 6 0x1ba435854cf88ba12f2a5bd4b718a953361fe94a08da30a7c36882ee9e0b3c149bf8f06a9971d5c94254c98dc61efaa5dc0e928a506261dd8188a9670474813548397ee47146204db7821245aa0c4c18907f604646db94bb065a46fc379928f0eea1daca41943f28620a641e694b3080d521e8e28d48a9070fec94b88bd0ed6520ca43943e89df117427754c79192162aa62c5d109c1530e11c8374a8b708dca2d4e03835e380aa3cd19d040d36dea5d8119068a02840c48db707ce0fec15183e32862352452f8a631a7607f408784fb23021b3c37886eb067e241431986b304960b5c17f916a9b6f101c44681891b6e515e8b38823040e1eb406286b320c536de203888d22ce208ca5d8119068a02840c489f9a25251e41ba82c907c651e41b982371b4a0a8c954928f0ed636bc3538db7151e515c4fc868d1ff904563798114a9774bec0c4517da2ce208c1f18e0b040e1eb41eb917ca9270f8c125874f06e1514e8af886128a621f2a48c3d107920dca3f7c7ef024d4d260d69348a55f01c40574189a55e4e9ca488189080e22344119493297652f407494c0a55f0ff49579493a74e0624203888d10465244a5e94c12252524aa60d1c51925524e9d38189080e22348b39491104651e41ba82391122202c08c83450142524ca5e84fb024e023442e8c47297f1aec14d82b6a97b5034664517d818a1acc8be4db787c636946db8abaa92306246fad3a7080e22344118df5225305641024df5a74e0f8c203888d1046459ca3c8df507ae0dca785d4a7040937d61f1811906564eb4a4841898dc606226dbc33f286536c61fe92ae9b4b092c3a7837483130624072940e831306246d28ce122b232a26d3c3230e4d36960c48df51b4a1f0c3dc4da5a74e04646d28c93180e033ca0691531042208c27a915f111a0844200940f070636c46db8ed29b4b4e9c7858401074a1db46d28821225220cc41a88671b4e311a894d4bb27ce50346624da5a2be21846d2887d05362fdc9f38cc49e174e9c445888d22be218441194bb04224f9c785838305d21db414d8cc49e1721bc3ab8f0b200236dc8948fcf071221f2a5dd40d17ed52e6a068c92a96b50346545269822249a2a49d40d197506260c48ddd8f864a120c4cdf5274e1dac3b68277031237746708c0719fa524c0d085e3262f10047c3d161042937760748c2117ca0e9498b41898eda04641a280a11bea4e9c0c48ce1180e33f4a4981a1295210020c4c7670eda1dac3e18df5274e52d420094571f0e34ec52f8c211a8a31949e885e3011a377427a87250d3e06246d74f878eda1f0c08c83a5296e3e1c41754b797ca4f9c64054b58f8604644468f87904608140ac8f8707a21efa7c3c3e306de0dcc124877903f63e1c0fa54b3911a222c705949f865e21f2894c3c505ca0e4a480c0a122521e9434d8900a6230fc410b4901920236166598d7fa38a3572480d49f0de6527c480928f07f652c41518c2b1a660fbc1f18d5d14f629fc3ab9401237e35643ba85e303421df4a578215106221cc089830d04b60e6c1979181269e0dc46c28d7e8227044c98854b183fe0cf48c054ad9dfa0812a4fc901185633ac07494ac920329ec53f89010de6043a480cd3307fa2404a4f94b0920334cc1fe9297120252c66758c6f065645e2a37c6a30e9e1e8a087c1fd07fa460419e82a324264a5c3ba94af28de04260878108a95f09240bb8374a95b0cac799545da17a3eb41c1910a9e573cac9f59092a88b33ac6998c6f27d651061d493168f4b1e94a2253e781d20fc497353bba7d64eea9dfcf0b27d63f3a98bc25d1f9d3bf68ce87aa8143028498b8efd28813c4642f88269dfb02843d2c6e30d4a1f0c28b86c90e491b1e98b869b014252b4371850d277e0c8c360c7c3250a1d9c28686e30d4a1c946e3945d0d821b1c9e893e713b228b40748f111e1652bc78987a50b6e06ec77e838717660ec463254af8ed60de413b8efd1e0e0e0c1438c64a95b4edc05054ab87c61b1c12582dca7f34fe444554a9a2c20842a53d191080d52968b08406a9472234205549d88821372a4bce150ac14c5e97d80a0a38306847b846e187d20fac60340a181421a6c89486e1259652743be832b2381240698b890100f6087a9f2d16710464eb4a4b51c1a93a1dac8e0832b27c95286480807b22d54f9613b93e4a93b4a5ca4e93a7080e22348b387c107a252841e4832928f20dc41b980531f724702a50d3a7080e22341f18e0aa3833fac7f786fb238152766808c4107d24824074888b22be084410b818b0bc635c477fc5b71dfd526e3a786a304965162370d1290d36028496587b10d9e526c19493a7080e22443f686e1293a1a2c37f93b90d76324c654845f188d52769d38407111a459ca3c88230f461724a4e549f8602240403f821ca93b3f84a06947a8dc31b8412d93e48dc3332468083e90536482437082eaa9370cac9d38407111a459c9d68407111a526641183e3292f5244a4ac3d71c15524e62a83a519c1524616d948f818a081a8e7c07f239d52360448c84a8b31b2c8f953e59a023524642845f84ba0e9484940a18de644a434d9459237e4a3c3ba877d0efe088ca47832d0ed651a41fd948d287e521ca4480a108be4f92a47d459237e1dd4196876b07f6520aa46c3791fc23fa47b781cf1766522e5e781a116c952261eb83cd06e1) (q (ReplayFast.packedGroup 6 0xfb4699552987ee491aa60d4c11a01549e2e486a50f4d541ea838bbca81f497c008926a8d8f03c41a2811919661b1ca0783fd23fe1b8c28492970b0613aaa07cb891976022c08c86e30a12503c275807d022e004c056947b1cbd548607295138dc6503a740ce810e7a03c477e8cb319260fa4a84c40722fe1eaaa43c5dd09b150fe0458cbaa77f118427553b587e22184a8482ee8fb31f6404b53878d761ea277ecefd28194b461fb87cb08353c4678882b49d0303c47408119064e0f7c9fb52a9a90e32a28fbc28d2139454641592d09d07033c8a84e8187be0fdc8fb4e719d0239c41468e8290530fb441447bb8dbe1eea8fbc7cf083941663e594c8a093033c15dc82710be0aea799c85f05693c1e0fd81f10b7607022bcc5270bc615e240ec81d03b939ce46484f28d4334cc6378ceb0d423ccc8bc80e904ea30ac0d6821e9c83390482c93b51d2539067208289051e4122723c2831f9d39169c3841a9c873a54851828120b5390673982831cfd240600c802b03011b061fa841c81e303c41fd811901e20fdc1a289010d361b0467583fd185603a46998c6f2552097472080b31cb64fac7214e418776240636080f107ee33ac1fe8c2b01d20d144808d3318de4c8c9f5827526724aa47238e4500fe0e1c72049018d8203c41fb8ceb07fa30ac0748d3318de097448093bf1779240636080f107ee33ac6998c6f04ba0d1495483fd185603a408c89011cb6544c78349a38a621da43a5947c90234f4435886328b5320443ed411181d2268a087c25d1fbd03c608880f105461a1c087411181e2043c46482f70b51043e07888bd021e044407882a30d820d1408c831318de3574a1f8c2b1fa64aa46a784fb1a660fbc8fb88331016049c07294a18de60c328cfd2130f024a5a087c0f1021e22f6379919e821f1b0408880f1054634cc0878c2b07de47dc417928f0ed622f2954c119011a02246a78901177947dea0086f31ab20c342f18dd4917b1b040888a7f01e20a8c1f1882322ce382c10287ad07b2056435992a923ed043e08886c101e252c453d8a7f021e22f2a1fc22301e11a1e379928f0d0e50faa2ac5bb0b153aae2368eaa82230ee408851f79b4a51521edc4e90b1504468fb80f18d8203c41ed83b92a425284088552199d630ac0748f3282231b04a908ceb01e20444360952118dd549612e8e7eaa4747fc03c916aaa430ee41ed551fa4d20872a8ec0c124be0b6aa8dc45d09d5545e12e83a921250f6e36080f107b60f8c20c8c6f1fc2096c13b933f0cfa0a447f543db87c610641ed8cea9e0b011405643db87c610646378111a2f234ca078c0f102221b041dc8c6f19d6096c08c827527d601fc10e8c2b01d20f6c8cb8f04a9cb53947444111aa2e03c436083b919d634cc12e811906560eec5de80891cb60444615951b01d23c1a088c0b323fe3c840398015022206f2a8dc071022e004c46f551984ba3522a8bc0f10d820ee4637551589d24072a89c071015e54460098116a2a3081c8a88122a88b14fc49b4db39b8e36cc3df5441a8820a2c1428fb2a883396c13f8e58a4c340ac81686f72051491e3e393ec81e303c41f18f038f8e1072780c4fb024d0d86437882081e31b04a208c2b288a03c467580e918de34cc13b933904ea4fac33e807f06c206846ac850d8b7653a21b0ce411e020a4478140f18d8234cc3608c6f02320cac675825d01e23f3c72d808d0522353c3528fd881e31b046378ceb04ba510461580e902320cac1f18f071bc6491c038811724be0f7400994ab015e03c428686a50d92137490882dd246e0d8493084eaa88b33ac61580e9177a511412d93bf98de34cc1d493bea88b2ef46378ceb1a6651144d15441a9425102a87c15903ed54368578e8905164152a20c6c119d6510408c832b0d8234cc637825d14f629fc7ef871f2a1a0924a6bd1ff29ae45aaa86cfcf1fb2542e1468fb2a88352843608ceb18de2ef4a208d3287b70f6c6d455098d9e1efaa83c08b1a9d541603981bcaa070fdc20e550180fe474aa7fc079018153f69dc93230f7553ee03a827a8d830ffc36054f98a7e1eaaa7bc53b220553d60448e9487f30fe48c054f381663972a78c193072953be0c591fea9db23f447a54eba77246f49f584f282231a942db850d08ba130c25d804b0156044427654e9a64646f413a807f0b15539e044808b18ed539673e82831d81515e3e194c8a5af17748b4527185d20f141c84df59bea0ec41d38c649beb2ecc1d28b7693f302240468bc48d831b0496b89f8917b0fec45e91ff22d606f417f946893f31b046fa82232862101c44691671046515c0c48119068a1b1c4fc4df5a5f61b063608df502320cac7fa87991fd20e74205888d22ce208c0c483450d8e081405987ad1cba074c93854e3867a053c1b74df58d8237d2a28d17d11191b0608c81890f864edca0186e3250a4c8c7ef86c1073a1e1420590371116457ca5b945105121c94737850d01651b063e1928506f23e0c9918fdf0232401436083831a7602cc632808d1cdd51463599450a9c31b8c3e04f2d9de6046c79654df860213aaa6ece1506e9536e3a8817b06e941e61f1907906dd536635284c29b6f1bc48fa410f87f652c41dd810f0e9e52bc6db410f87f607f408786f10dd65152a6bc1a924d1535636482d89b57484c36d8daaa9a7138496a9308a9a3) (ReplayFast.packedGroup 6 0x2846e7875702320c9c05a839d10e241248bc8cd49e673324a468e8290e31a1c824833105760fb49d288711046487a15dc6870576324a436cbd31a563324a5e958b10da033c41383c51e65566611d8e7cab2f0e7c9e7917f12554e663a89398857708ec35d82baab2b177496a5593823202cc4fc8e6eab23088c19553b187ea4ec2ac7c3f523fd56361ff92fcab17321411d8cc8ab133804366558784763f2aac2c23b1f69560e4458406a9e333541cf8ce0a96f1da429885848e6f1a1439b47a9906221cc3d44dfb853621523d4c331074653c21a6d1670f52217442a834d056d1a1e3438c6f1bf62f941f594b7080e222c8af940118ca22f46404dfba96e04546fd5551875a1c6c8d0488f86620f9c204888f072553be8b08408a96f1a1c6fd80a10232315463783e92b061a1c08c92cb0d0e53bc6378c5507d2028462e94b722be222caa88400a96f500ca5b54ef8d0e31bc62a83e9014237ec08c94ef2b07101c446882322ce3174a398c7d040e1eb406286b301e21f0c224844b0656095c16c54ef9b9e1d5c1fe868718de31541f480a118ba3194a779542ab03551c417557f9f6e539ea7382049013551c4045543873e550aabecfe709ce45daabcc0d905b927668cc89d901d236a2ab1c025003e045a1e5c76d2ac506961e581a48d0f37ecabc830f07ee1a1aabdc3a3072955e6abc8dfb07c2028462e83f70f8e0c2c20e94b7077a20bcabb8b76aaf3315463283ed014231746328dfb07c20fdc8ff818b06621f1c6e78757083a0e741de839516ee21c4abbc823234155d635982d8a7070fb49c1557382c60d648d055718d9e0bb239dc77f0e75509619894248e771e2c39d5425873e50921adc74502ce0d6aab7c45d0985555e10287ab02b2555aab6d4d305b955aea39919d279d55a61d69567a63e46828b7d54722dd5596273821caac716c49515561856221f2491c4790cea248aaafd21305fe45daa5dc3f1014252ec685555d9b1e060aaadc34b056955668b088bcaaaf1cf4a98555584b6039418141d983b22092aa9c29b19c151ee1988d32a76b163c2b04a7f818a29fa954c25b0721372e2df87a68fcb05740b487e48f971f2c6e54dfb988e5034411888d1bf60e749da8be5255250ac63752a9988e51ec8df92a8a76b088c9544dfb988e5034411888d1bf62f949da8c6f2a9f0fac20353b5988e51ec05a93b5255137ee0508c5d0232553c6378dfb1fc255461cf8c64aa9f311ca3d80b52a9e4ed618b93b4aa9f311ca3d80b50232372c1934dfb864637ec196554d85aa195c178554b8ca2095a92ec74924b90bc6024825685db0bc41e182ecaa931124078549d8d66137228bc5172939551e4119167040a0d543d555439f16232aa79c67d2555539e1ab87aaa96b1d343d354838e1e484aa3dc7cf276951ce0b68204a7af05b49eb543f911a102290fd1a1281a2e22343c2a30d0d22f61f7921e8d0f1a1c45e486d90da503215dc0cf05765032824c0a11a16352465494b50d7608ec82453bd80ae3d62436c16306b320944368358883706842f18395277a08521f9c31707e6106a954c0a118ba311c62a8c6510530cc414d88292819488e9118d0b075634ca911c3a1074a34528e0c015003a02aa8a8c74d0c653f4e8a882069c8f391c7fe4d7f886610bc2ad418985663fb2091c04520ed02860918223014103c62ee84e081430464aa4818901423f4c6bf80f1068a046419694e729e535fe1dd80a083130ee4050c0f12a924aa405080f12a8e55240c48123290635fc911928f28020de48e09542a4474714a3940a18312551c0788345023232cc050811928f62e245fb943f0326397c7b8928d24450626aa380f1031232cc6bf9549a5f6048aaa3c12307f60f7c78153b5a38a32126facdf51a664ed45de55458a0a546a739ce730619550e6b891c5198955061438e88aa7f13c427985050b055236a468bd2aa7b19443268374a87f50fc5c4553b832e064c61e553988824722a9bd3bd072153662e494d8a4a31bb4928552b8a5616bc2ee84410ab5527e1f7949e9cb71774a984e59809a013c1ba46a193f21a6e7338e5b05063962091d52b023203c4191952b0d42048c1a2811929ce397434d80b2a9cf046434d89f929ce2dda350c0f10232062419186a0aa570ee4091550790465032a60c5330bad51eea3d8cb2a97320c40ecc81f03b14ed61d48c6e9e2302040de4e81906a0f1a50ac3710cae285242dce1509b91b1e86890d90df64352091c85b0246456408c885b07fe062407886c7065251ec7f046c790b6048c8ac885b07fe06243634a7f8d661e9628491ee82470ffc0c480f1192652e406788271046202c44694c117320ffc08c8a7f0f4a45dc67980e50116048a53fc6e1080d216e74080f114fe4ed46758cb3019e0a6ca06885b2a563c441e4950701ca03a48b58c2aaa0f0a6c413885f230a3574405811902461e94a83553584ce09949e954c380f206da42dc82110b6080ca6182b49e230dc41b9823902b23c4282cc3f720b154ce14d82b4a76b0f7c9da55318b6245a2788cf110405530e0ac94c2aa5f0f7ca81552d89b2014493553b587ee3c0a53fce8101e254a46758cb3281a033c14d8821104e217c15a823906ea05dca95837107920a6c067940d104e217c8c28d5d104229ec53f93b529ae30aa9dac0e90f864ed2a95c32f10fa))))) (q (q (q (ReplayFast.packedGroup 6 0x47c603d91f0a6ef22542054da1851e368271dc0351c751bb61f79376824704c40914647807e191a155c6ed0555566e01a8fbca6bf0a249af536185124d82452c06f114910e6213843890af0fb442b4f1f80d23c7aa2fd45f1a96167c5db545f8b4616745dc54138afe504a75cc64f0932113a752cea508fe3ae2873c17b0ea2517c873549782f61d44a4b94daab1b563454685911511564e2e485bb08c9536e1dd94daab1b165c2ce8a98aaeb4c7c1034fbf82e23efa746ce8d212a0a148664aeb81d22baaa5dc3eb1bb55256a4a82daa90b03a498854138102119200dc01b0022038a830d0610bd92b2ea098acb0b322d02481d4851205439e1f194bb1b920dcc1259574a1cb4264639859118e942662ce859718f5204631982a710213a3e30c84648cd74344747909921ce19ac872558b87a20f241b85575867e1b72aa9c5ef2402102aaa1c151030152ee11894ba831306247da553b897e10bc2218632a827168ca09525787be495a78cc52f1e31546672e8feb05123f32890c4872241544698482c709b952f607088f909b9240e4818acaa97708d416b548ba6121372a42c5a30b3a2b3270bc0631c2d504e2cb8ace9f7f14cc7df54118c9a19441b8510fa21e2ee42cc8d52a21f167c2c88bba9f4b3e94887838f215123e602b88f8a74b17843f8821281bb03740164f19867a3c629c5c3f118994db632b936c9f7f0cf47df4e479c8e3eda009c0130022045a9b8d29707fa160c8ff535d87c64dc2949c59124f9487e0239485016101660bb8058a39701dc855c049015d41868e58214a0971784a0882149d370fac8b14e7780924aba73acca128362ca2738ce771d3639d4141828f1ce13a6e73b8291050e39c273ace750512412a73bce771d3609fc1458e709d3742ac1408e9a9cef418482782851ced42760bb817124d123e61f1805100aa23e2749cfe72716397273fce93212642741488e7e9d27487c74982871d15487e144828521a945fe19e817102ad454613f8fb49e1345fc2054ed58bc2085a6ebc5ed2396085a670cbd7074a2ff2575c3f1285d2066337881894c70fb49d24a478bc20faca0949f987620e9c57549038b3e2cfa248c5a3011613e424847ef8fde102a45ad473248622f2436c105283d21a600e8011030d21961f8921e8e931d248a8483581be142c8f74701820a45da1cdc3c90f790d2615d91bf29160d24695870107363272380c3f71bad0e6e8df8cd518ba1fac36783f70f7a342c1859223182a0fc412e935d10c2240c434883510ca21cc431885d0536291c52587571a4e06842f183970736086419b80e501d603b435d9185297e031401d828d0fb61c0445a850b09da13fc09d846725250d268df83f72916375c8df948b24460fdc4fc830b1e120ef4a5d94bd10da0e845318ce119520fc411d86bb069121b68df87bd0eae52ec1858ed5237e53f47e7825d10da32a2a5ecbf7180e308411d829b0d760cc41f693e0a977319462392fd18a93c260dd8f08a91b0fc46ed49f9a37e34043f5948b244631041f88c8507ee1ef43ab86cf1a9227e41d08331274a21d4433935d1992375e1f08dd6a9170aec57a8b17164a0fdc3de87570fd61b3c59883a106620fb412e93a510ea219c17582ed05320a6c0728b0707c2054c572833110e20c2c5a6415383fa054c10e47af84760a6c3d7535d85360baa3d7c6bb27c10d26a5f935d10be0d2449887aea90349fc26e538d84760a6c9c654599046459c10387ad018a55d29aec6bb10fa4f8449483530f5d4bf614d83ed06621aec43e93e1104224a43d783570409488e1fa8dd2a43f457c437887d04220b8c1c8519da33a460a8e0d32327721ee28bcc0c509c13c265188f829dab33546038ce11b0a33f2518ca3129011ea61f787a89c53192c8d14a59806e2962013d563004e18ca6e8c0712a2202b26cbc3831f41054e0a983dc9ae7008ca614a63aaa632a2518d53b291528b69118c6518ba0e7c63749f99a02546464249d987fa0c2c0de46a187ce550a15dc2bb1fe91a1e76a8e5d02363c22260c1e523fd106e02480aa8047008c00e8116804f35cc01381168577046415d8343a37e0caa15dc2bb07ee0c3c350917913b20af43de823107ee0c2c1de81bb073a02843ab87670f0e1e1420d8db307c21a1c1fb80a10232093432e83432b26130426289dd89c61faa1a1d1c101560d0c0bf807707ba365c6e849d987ee1ef415d830f07ee45e4a7e83bd073a1a8418583e101421d5c3b3877b0f0a106c4ee811913b2558c6d949d99b66276451649dd8d0e277434d945913f1277608c94590165001e00382dc883727745268a3114c62abc1f8841a8d430fdc18582bb061e0f84343811903fa373c90994cd22f21e1c3c283bd22ee548c8ff84e709d206f4714801507ba02ac15e84c30d4145e615d904987c2540a39cc3fd255645aa20dc3310835054e0a9873885770aec08c92fc8e731ce41a14f3385364d726c2c33110e30fbc20d42bb82320aec05a91bf064d0aee1de81192b1a361443891bf057521b635d823b1ffe4f747db42bb81420fdc3de93230576327466a8c1505365034a5d8820857721b408c8687064e0aec8bc904890db1a1c0508bd31a560ebc436487187ee47fca9191772426373c0508687060221c4aaf80b506161e140de9229002a0942438d17701ca3ccc90986870602) (ReplayFast.packedGroup 6 0x1a7c325864f0412395463c8d51075635a46b18745223135a69c495030ac205646b485df282e08126b4d3811ad139563be87830eee1e1434f864b0c9e082474b90671ec6395474e50a5826e02ba72ac77d0f0a194432787830d46439472a90a52221395634f82091ca94396881835320e93a7672a9111220211ac24285dd290e441474e8d9d09c13d8e833877d0eee1e141d591190efa1e0c3c2864b0d461944327906707563d8a833c7830c9e1df43c286a30ca21a7c325820918e2419c633839f1ec7444488193891ec5429623e8f6388d612147b150678d3e08248338c709d2f1a7c1048e9718e231fc3a2906798ce0e7c8244e978efa1e0c3c2869f04123a5c6ab8e5520bb44442ce85f91ab93a5e3be87830eee1e1434f864f04121a8c3288e970756444423e846b090a3d8c824c77d0eee1e1488c4f639d3e442c832910706ae01dc7b180470a1602ba74bce971aae0eac8814e978e8a44041d58e55874234d2639d067090a232482e828121492b2e74b853b1d390c9e0ac856084130824327864b0d3e194435187850eee1e0c3be8acb064e395463991d90efa1e0c34f8acb064e412487251d98efa1e0c3bb87850d46194434f864b0c9e082456583271caa31cc05991d927da1d1468f51d98efa1e0c3bb87850d46194434f864b0c9e082456583271caa02cc9f68d1f22320e8469e4e559f624764948853b20923954848828b2231395673e8e9d04fe3a1c9a78e55039e07e45e350498b3a41228ecd5bb1f6214e491691d91ad233242d0909903f256b42c18d2b20ce56628ecc59d2b5a43f6ab58d1e864f2b2c104864f0c961a7c32886a30f0a1ddc3c1877d064e3ec487e93651ac648b48ec8d6ea6cb570405a5291ab7e3aa287ecfb126ca15840ac9381252243f4102882311ae4e242f685df2a071db46b3538989ea521a87ed50303f2160c83393892b5d419e242847921fa0a2c83355afab5e39f413f8e9eab5f5434754892d08d63ac2a81d3892b5e0ed45e885972a0556be5e38d670b32540e9c09290a6cb358c5a5808d1d76358c2fc929123b3165c3b68d6ca09317e494843278c9e192c3c2877d064e31cead79048864f2b2c104864b0d3e194435187850eee1df405993ed064e4d9469291d9061e31ca8eccb4b1986476411d80cf1de14d9635180b30c9e192c3bb878326ca0f84ae343278d3e1e143be832726c91b063608327816a0f8419353658f0a1df4a815147a28e452a948c2bb16a1476600d9290a19704c426e5099979a2f4c2ce8bc6a093137409880b495971df43c286510c96082456593651d8642648644247808609fc12390cb1947210429d91d9087d2b2e3be87830f0a1a7c34587770c6a1a8c328864b0c9e08248728acb0d76328c82495b2848f091c13f8353219556f6ad590b704fe441a7c9cf930b4d56ce35d8e452b7a56cc58084fd0eda32e42ef8591196e177427080c5282e081aad9c6bb2b7a165c2ce95c52b66571c3b68cbeab8f17742b0817909c2006c05755c596064e2458255bd85762c1a651c87b245a02d49f695c1069202d418a8ca309ee56f4ad795b89947328c65b8591197157062ee9487026a1382651cc8d29d2043c6514acb8d762b2c43d922d2b8232ec5c185990b3e32e49c48cb6ab8357045c485970b3a2e1c9c48b84ab8717742ad55c18b4616842cd8cc127123312916c51d1dd12b2e35d80b3159648b4ad983b5158156ce35d808d1d5239f474f8ec7008614ec1a995b6a45b02cc35d8b83245a2c02565c0b30d760f8463995c10bf2570c565922d2b660b7427094890bba2e84ab58bc0ab6713f406295b3040d2b2e48193891595570e15d8b42ab830c3c05995bdab7a1214adfd0750516440a916c0891d5239f474f8ec7008614ec21b83af245956f67548e7d1d3e11ac13f8eb1237a3a22addc31b18e556e67de9125228a56d4021853b2b6f48b421f55b59f7a45141a9910aa1934454846827f219156be09b80b4a6cb423414591149f6344447d89080a1cb082432887850f061df48889081051609fc75d90c1213319e4a7d4fb185163aea104c7830efa17e41044e458bb617f2639c3e11c890ed61da81d7090a440a1dacea91d3e11ac0e78eb10b06395a104c68b0efa1e0c3bb87850d46194434f864b0c9e0ffc31a9365076a3ec435d95af041214e43b690e484130ffc7d886bb2b5e42640628c730ac20564a4384f5041256ce41387ed0e0a1b3c3f5509989c21774639cc730eda4262ad7c2bb188e2bd443dc0df06360b621dad12b229256bc29c912b0e8a1504888908107fe010c122883f108221ec8ec8e23076a070c7b395b11d76011c058801d030156c623781cb226e160c7d753658efa1e0c3bb87850d46194434f864f0c6a31e464293652b6231fc8a487452b5a317aad8cc79190a4d9489585392b5f42048a4911100864ad48d6d1ad087d4d962ce859718fe4e246414fb1a2964454846912f06a6010c9b2846b256a44e441f858310f63ec40e783b4a28f451c29d912eab5b0f7cac5841ca7db562c9f653898bba4e22ad5d07d08d641d2ad4c3cd07921394739516983260fbc82545ad8bb216b48b445e98bd246bc3d555a7877a1f3ca9355a591ae568e4119167040e1eb4a4ec0c52939568610292430429376e8d092431bb5567e35d93c1a782101aacec1fd1b1d4f569e7874527a9)) (q (ReplayFast.packedGroup 6 0x98c104864f0d3e194431a87770cf21df4ad58a690e7204dc195832d05c20ab4107846b008635d4651913a841f447c8988353048220e48b88e21041d29a623e8471223d1ce6892846b226905f6123814b01ea098c0be864f0c96194435187850eee19e43be85830e7253ec534847d1f7a010c565945d1f5a45140e793689597098c123877d0f0a192c327817d01ea1a8c2c18739029619e4a7d8a6908fa442a534cfa9216229a41c1910294d3449427b8ee918c91ce6401814b04121a7c09b832b0e720cb2401c0f50c9e192c32887850eee1df4534887923aa2b2c88a908d225e200c8a54acb82961df43bb87850c6a1944327826301ea091c534887923aa317c86f847d1595317ead590df08d6010c88392b5227529a6534824701ea098c32786510c6a1e143bb877d2b56404c2358043220e44ec65192b49597416c0218243048a3bcc6ce95b494d319e40a594fb0d46160c12380f50ca21e143bb877d21463e8486e905b21f2073c1c1835307650d0e3a3860b20d1091e3c1877d21de192c327814b048e04dc86542478296091c104864f0c961a7c195832d1dce1ce402284dc848f091c3be8783226d091e3be87830c9e098c0a5912b08d243bc1238137203d091e3be87830d3e082407a814b04c619e4327912b08d2091c41c917121de0cac1708e211ad1091e3be87830eee1e14328864f01ea44ac12383429007010c95a4343a102010c86e92b521d9091e0a580f50c9619443c18247026e04c47de913f04863be2123c77d0f06194434f864f041203d4895832d055a35d4840414b8c9e1e0c3be814b22561df43c1814b1d761df43c187850d46098c0a5911101ea19443bb803708de4204ad891491a864da20a5c0f504c605f4327864b0ca21a8c31a87850eee1df40a58ec3090a44ba0a5c14b08f2121488181d7223e44c483a8583006a3ea49b48383119242c20a5c6bb1cfa3b1c754853b1aea010c8d640f584c6193c32887850cf21e0c3be80f502964a447d8848508d639f413f950d28523ac20a5c77d0f06052c07a86510cf23954840414b81ea193c32886790efa052c83a827f041f53ec858414b82fa052c35d80f504c6193c32886a30c6a1e143bb86790f061df423e846b2b7253ecade824720aa160c6ce84e509c60d0c7788f291f2a01ac847803d07060b9c337843f232a09ca0a5c64b0ca21e1433c877d29f6432207ac2630c9e1e143c1877d2222440c2428e9f04c61df43c187770f0a192c888864f220611ac23e842702fa194435186351d2e442c8839065222a13942c18d9d0452010c35a86bb1e5e3e9c2718ef5087e019405c9117119222643e990af100621fc0a5814905ce03d4429820e94cf3edc7e782811cbd1ce6151864b0ca2367427195a905b90d0e83a90910a764202131c17d0412193c325869f0ca21a8c31a87850eee19e43c1877d06861ce41318c571d5e0e9468242638efa1e0c33c87770f0a1a8c328869f0c96193c104817d06861ce41318c61073e440c88a90650d762972131c17d0efa1e0c33c87770f0a1a8c328869f0c96193c10483430e7218d41d590dd2206446488a9065084e1d0435a82291c46226491588e314d242bc1318a670ace33ba534d2ab11924c8c797910705f24b6488b4a67850219d474f9355220d1ce631a8a6918d2343c53387571a5a0e8419891112206446488a906515961d0435a8d4b1c46177444c855b11c614ac1318d4d215e1ce44388c24868718d462f8d2d18d252241a28eaf07522edca6d8d4b228e1aec6568dc907c60b7406f834298bf0d1431a8c5f1d5e3d8c63083b117593d8e1d283a716e13abe881911520ca1aec021943698bf0dd40ac94db18be0f9c7854e979596444262fc5f91a760814411888d11ae482462f8c7319df1db469c4c738b2237f262fd1bf19dd0ed63d6893322aa08120bec2090d3e1a8c0be83b518f235441d28d3c876b1df4327901302fa1e14328877718be52241ba86a30c3e18741da8c731d2e11ac242853b1ec63abc73d827f11923a1a7b1cf6300ea01dc85a827f20f53d8e02380af243e035c9e44e9798e605f43be87830f0a194433c8e969d3b176c9c24e97a1023ec472ac27f1ad353ec8604c73876a1df43c1869f18e631fa6a1d1370b0623247d78383218131fe3be8783206131ce2ce85f919090ed6328869f0412317c0be83b518e6536c63f83a51a8531ce328869f0412317c0be83b518e60e941d38b7898e7319c1d88bb4876b31c46ab94db177e0ea469a417d98be1df43c187850d46194434f864f041244448818c73076a41746ab94db02fa35a2639c77d0eee1e1432787830d461a7c10491111aa239546b18acba9ee44621dacc5f0eee1e1432883750efa1a8c34f864f0f06444472a83b502ee440c23e846b090a442c8838e9f0a163b9a1dace9715962f3488183b5008e35a2565cc731596011c6b491029d2f31fc2d08b789cab1e0c3278c5f02fa1ddc3c2865129b61df4351869f2222440c1ba81591ad234f42049191040935a62358485220e4dcc74f4c5f8d3e08246b48d1718be39543c1864f1d2e1a7c3518d691a3e1df43c2864b2222440c23e846b090a442c8838e9f1b3a03c274bc69f1ad2317c1048d170efa1e0c3c2864f1a4a3a5c72a94f722213a5e34f8d6918be082468b90491cab0e946864d698efa1e0c3bb87850d46) (q (ReplayFast.packedGroup 6 0x403e21784330bba156ca4384db0e7a1acc0628fd29f63459c411842f0f56081439e81590a7e15845444faf8a8210fa4e1c045286924364e1847f0135183e47688f7121a1af4307874698b331640b28b6a9f5b01d44724f7380be3dca0c6d1712456063498d4fab8dfa31e27d4c063006a49127d3c63d0d253dce01a81cb0516025a71bc0b9023638da7b3c541034e0d548dc41918c8206422b7cf672052407c23990168adb15b47b98571203515b62b7856d1f013cfe7d38f3f0a763d2a7d3c53f0a7a403a7cac14724653e262e185609ecf3d9c810847720293d9e244847120313d8e2348f2fa59e388a796c4b10c9e234a794c1ef0161249649291b511da25da77cc0731f1135f614480611af9204e47691b510253bde95391a524313bd624f813723951406034811d0a013bce0349314800323b447591b524560002778c1cf1e453ba62b38d889d8f018c01981d1012d3b1696781a69d87014c9704ebb826e02ca758c09b08751c3633b870c8013242c48788e3100200240694eaf8d561bdc35e4273909e09ca754d2f3012d3a5e029930e831f063c3eb4e958f321caa744d1fb26251cde21887369cfb18dc48e436d80ae0db272bc0310242025272ac637287139363b78584924b18fc29d84368a07190449285029c3301d485543f38f9e0ee41f94e098c7611b493a4dd780da15dc22d400188d2190422b80010875361e37c86ab05661af26bec6691af935d634d828f05123eca6b4d1e31259350e1f58331080221944454d0582ca07647034cef89fa03a462f4ca387d617849024c698d761b6262fc5e11bad098e13186790d4d2db644688931046459c4448acb88461eaa534c3fd248d21e60b28205236231ca43bc3f72415192632495b6907709fc6c3456580e6011c2b24739a3aa4ad21d9c83b25690d0e1c183b310ee0d0c8b888d0868721e443b890d22e20d0a305c60b0e8d169e33c85a7002209ec3be878302fa169c39c805500961ddc3c2805700a219e4233884516da38bc5348e9521c211e48774a6981ea19e4353877d0f0605f453487850b06139456581f70a263cb455f4b6d94d20dd42338c5f08a2160c0fb8b6b16da56d46a1848b1d8e0d4c73e4c5f98be31a489b8475228131a623c848b2269317e75d8eb708e23ac2534ca691d7607547264a6983ae07447b34845aa1a0a1413f8e7c8e73169c00b801901ea19e423386a702fa1e143bb87830efa29a442280470092317c9aa87690dba204427886330e7204ac38b80b30556004c70883228e730dd42b0873921d2437c233847d22923d9c8408d4306a615046834c5f8e7244d488f847d226d29a607a867908ce1a9c3c1877d0e4229a44648c6894d3169c53480f50cf2119c353872100921e0c017877d18be31a687790e108d6437a62fc0f50cf21a9c390817d0eee1df42c185130166070c87c90a320b63e841c18cee94d303d433c84670d4e1c843c1877d18bd169e07a867908ce1a9c3be878314d2169c422872118bf2b2c86f848521dd2b2e07a86790d4e1c8462f4845908a3aa475d847d1d6d2116422848b090a4492422d12b090245022d3c77d0f0619e43bb80f502fa29a456584670d4e113c2ee88451d76452489b8d910b0643047d7828503960e0c6518c6909ea137c87785a7210200d49b44ca38e2e43ba422c46701ea1df43c1867902fa29a456588450916075c634cc6901ea19e4353877d0a1243a2634c0f5089e177433c86a702fa1e143bb877d1c5e1c5c89a914509be160c6c885a728ba42f4acd8fbd050a4da2422c0f5089e177433c86a702fa1ddc3be8ec71d6236442c18e891cae073c035838318be38bc2b5870f09be3b142d3866f1cfa0d4c13f83b3108a4c6a62fc77d1d292b2e23386a71596317c23884791d6e38bc74a4c5f9d7611d4284914095972b2c75d846f22552b2e23584791d5129a63c1877d14d22b2c818846b20251ce639c912b08d2450239cc45108e21ce2565ca6901ea19e43c1877d1596447c89b847d0e723d4c8704acb9dce03d433c84670d4e144c53487830efa40c4809847d204d29a607a867908ce1a9c3be844f0bba29a45658c5f0a3e137c38b8c6898bf03d422786790d4e05f43bb877d1dce41dc76680b3216e44ec77b807303863eac1c18ca326ea317c01d8cef84fe4da2651c77d0bba19e436490e11c5e137a565ca6908ce03d422786790d4e1e143be84cd09ae2b2c62f93752a96169c06f872701664abc8734acb88ce29a456584d702fa1ddc3be8ca3055a037c77390771d9a02cc85b913b227201cc0e1863f06a63eac120838323d5328e2338a69099a328c77392af09d9328e565817d0f0a1df409880d7016a407407a844f0bba10bc3bb878300ee4d54058953102e6525c63fc9e913d60e7c4f34c69a1c238646cc4acb8cf205f43be8acb0262037ca7d937518be09fc8514c5f9c12366483e4acb9dce41dc85b827f20fa169c8704a698efa29a463f8471099a409a534c46701ea113c2ee86790d4e1e0c3be8a6918be2b2c3be878314d243ba62fcf5321dd29a6233847114d203d422785dd0cf21a9c3be90e915971c5c26f4a6981ea19e428486a6900700d4a3845a7858e3852123c1cd0ade169a107c2c72859082633a924c82fb1df43c2900481eb1e143be864f04c6091c0be80f5220e11ac88140f582fa200c123814b01ea) (ReplayFast.packedGroup 6 0x187640693ce8beb02a40fd45f387ea4f7a2f8c3b927c517a68d885ee8aef39bc1408fde8adf13f42f64563a882299a28ac8d722ce4f3a238c3ab081510fe273860088670f4c20c443186424e82217c6631ca910961f092fe826719c46eb402b80861922010d00b202e11bc73240198bc20fbc830400b886210bc01580190042002c6bc8deb08d217c2005c133004210cc212800b0be6175a005c4310e3a002c2b74425886617d42eb4133804210c480e862b08d617c481840218bd210c42179013200e37a423889592015006601584670862008400c842f0c5e002c09990072012403423d8e61015e04dc7f14133805618bc005846700421094237846b08da40848148e670ac63ff421f80c50266081c95f882310563d1c46b89350bde1eac1aa8966887f00ac212846d0c5e002c233846b205211bc73385631ffa008400c8edb007a15dc95f906f015a3d1c7bc81c3028e10fc46b85ef12ce25bcab58515153d10fe51e9547237210fa2bbc02b084a11b4317800b0a16408221fd167147a1eac322843e8ac7008400c8f28884b00ac23384310c5e40540059019090e398c2188021003202bc09b8fe48017119c312861d0862002c80a85632039002e48084670c4a18742128021003211bc235895f204e40c473785a70f1e1e6c8239045200a1914397870d287a02bc0589295208240ec09681c31f063c5403283870aee002a4afc90108d6119c312861d0f2a158c80f490188ce189430e842f2026158c804462f805610c4217862b0c5e1e5438e900708e2402a38ec47d08d2405a317c431085e18bc8038473201918be234847f203118ae218842f202611a480e45f7890e3aaa2b1c71d0d4d14564af85dd0c56189430e862f085e1454270873d1dfa1e2c50886c90575145621784330bba158c27081590d660ed2281c22d045e21521f9c3f119dd084e1ef83f28057084c28185f71326266428a8a9f2ad6416c4b38901133e2a7c218802b003210bc25e80a9134e06040b28f64920326644c985150a06084c4cf89c71e86172448049c7953e05942e489a6933f264c28a8999153e55ac4b3850f042517c62f88ded12b2409a28ac5150425266610985bf12bf10bc21991c91446257a4c9c5f70a06084c4c985ef0bda163c82d85df1332141480749998b1e10c421994631531264e109842f11ae208c8b382070f5a031435993068bef084c28285f692bf17746bf45e98bd2412421785f51bd2462a2fbc5030bd310bc80445158a2a267a281c2130bd2140c2fb858f0b6e17142e485bf155e269c54f85270a8925662f9918a8a8b381c0b28825117e15122fbc5e90b1e17dc46b85b712b1107e1ef841e8a07084c2f484f5085e140c4cc89932b4a163c27a84310bd625642f085af139e13ac27686e3020a2a9c27e895e933313d44cf4993953e177483d4503842617a42c784f50c56189430e802b003218bc21785392ad628f446b89930b6e17244ac818112ce269c08c8e0702ca20ac49a87ad0d66413450886bb0a06010c12a8f3692b325642f549938b8a17a627a8431085e12ec35285e909ea10bc21884bd004200644c980ab1332267e2ed907a933313d431586250c3a18bc55d89a70c56189430e862f085e403c54f8e07105624d43d691830d664134508499389ea10bc21885e9097a02a483d85db12ce55ac8078a9e92cf25bc0508a4c8bd313d421789672b4a17a24b3c4330862518c4acc5df0bc213d421889d509d613b43718105156613f44b345e989ea10bc21884bb097a17ac2f486a5201e264c54c8ab30b3e13f44ac899e932716442cc8aa7133213f44acc0a9289d17a6218843328c5084e2188a53151e084c4ac85e909ea13f42f38a928bd3294c54785e9086210cc4c985ed0bbe518c54649938bd210bc46b882322ce3ec410287ab02b21cf42b08a89147a42022fbc4f5085e568a109ca53151e17a41098a890bee3ec446b89930bda13d480749938bc21c044e345f79326235c2ee85f68bcf1b8c275421394a62a3c2f4842f0426402c51e88d70bcd28f64119167040a15043d5499394a62a3c2f3c5ef0bd613d451e42138a72294c54785e9086210cc7d8859f2b1a41f4417899309ea179c276858710da03940c58213138d294e2ed850720f5288e39e8159295917a62c785e88bef10bc219882322ce08143d581590e7a158a2f8c5f71bf217c22f4c5e9147a13d452989c703fa17c454785df0bde2a3446b88e10446208c44a8a231b1e08149048a8902ca29ac708899294a717842838a8e947b10c4217907b0bb62a3c2f089c709d613b408286cf0dc603944ac8a9309fa2414a4e94148bd3294c27a8a3d1fee17c454785eb0bd23f4446b85dd10462a242a082048be317c48c54ff789ea174c7e88a8f0bee37e27e8c42f086617ac2f488d70e7a208c10281590a82158c5444a3d947a294e217907b0bb62a3cad285ea947b28f454785f7209128f627a842f0bde235446b915f1046459c10387ad018a1acc0788a891c0e264c2dd8a8d147a271c45e8a52947b13d42f788d7104610bc8b387ad0d66081c06280f11512381c4c9956b147a0eec7fb90130efe294c80883851fa24a5c1809176a10310bc805507d8a723ec42cf958d11ae264c2f685e1284e06bc4e3507b885e508426d90758d66419e062905da8f21eb282dc53b0a7a52b2824c42f2025)))) (q (q (ReplayFast.packedGroup 6 0x1d540c2898312f2265437289748e3b1f442de939c830b00a400b817f0c3e18c43aa871d127e0612290c52124c924fe30f8017003e119c04780b1089e263a38ec61f0c621d544f8871d13cd24f611b83f707b91926324881d9c8a00a4547801702fe17f43e8861f003e18c411885bd0b6a17143aa8185037a113c056958f131e2a14547894d127a45cc49f46498bfa0f8411a82310636037c16a45fd951e187c00b80290c6205fc2ec8755103a17f451f81651cc2262a2fec163003e00a47a587450f8a259c0db8a550c92272a2ecc5d90b7a17f2730c7c512cd2a1604592831305263e1188e611c924a047358541147d061600b8029030a187c3188755131e28ec542871d82ce1c72010ce63004147de19582d8a3db141c94d481d951e20744ca4967803e00a44b34d758c4e187c1198017003e08c405786a70d3735d434d8fd905023f028f5c6270c3e08cc1188fcb1fbe0a0c14090371fea3d4c73751619f9640141a89160a3b308143d594e726dd46e641191672a8e55fa8cac39f232946b651a91a5874a279a8cad459287d42de4119167216d462e4b880e91465461e8b388232a8e539c832517392c6376c1f78950a2db0cc49eb4cef99de4f3a8b0c3532959262e3e2881d0052005c0bf9161147226dc70383eb1046223451a898b080145863a2861f0c6214e43aa8f6a903b55ac4c145a18b4220728a8c3a107562942677c935112a33ba4c5d15107460e7c4c5515193060e9c51c514b802e00a411b823106e20dbc3a88180a2931aec5274a019402058c4bc506186a63bf23e4c7c913e93d767ae8fe09f4708cc1188ed11da609fc76b4e9b9d36102a4d4c6bb135137ce6f082b31be51b9611d86e49e6b10448cc46af8232005c00f82310466510405780c51e6a046400b801f046208cca2080af018a09fc14686af1fb13d76119823122a23f3279acfb3050e3f04357cee71d9a12dc26e87170d5e13aa74cc0cf13c5394e198957a9c9701e404084ec86130c247298fa303a23cd2184c3091c96072c7ae4309838e071474c430386124184181480f824e203c2f6514781422d0a1b3c45d06cd07660ec8204a28b0faca529484a2831f1474e51178f7217f430085d1222d44fe28584dea277165c89cc4f90bdd44de0ca85992095087e082821ea26b203c09351318b6e4a22897c533036616223b8c7730ee218ca896c5991bf944aea82801520dd44963f493cea23f11742c35119877607d288bc4e30b0944563e683f70f79442e41191672aad3b3e0ac8ece8abf157ca26855aa20f457c8a7510587d652e410a51039046459c10291870f5523060b688c0a2031bbc374863285a300d4140806122e64c6a161c2c305a20f72876d2c926b63882873c387070642827cbcf9f070a3e5a357c6770c964d043578f53094a43b4873801f2202466416686cca20351dc27650e78d5e18cc90690e7065543b617e83f70655439e17f84ec887b199c31d846d0d1d00f601e843c809b02fc026800aa1cb38549b684dc8e371c6ca0650cb8d5e1a0431950c9a04a3c4c08f8e6c926f081449b8206a183208449490b7840e1eb406286b31b8942d62ed939aa1631ba42784a0b812e4bb46c146838d06282a005c00b22d942ae005935c9023002c408509d8016516a848c00b21391d260058748a11f002c9a4508d8016494236ec00b0db936ce0058db2a103002ca8f507d8016535a089c00b022541ee00592688213002c0844dab801636aa6d7c00b1b5d4186005924aa0b7002c9e850498016508a0b9c00b02e51b1600586c481b7002c06d50298016496a319c00b0c6500b6005802c9dd719a4030863d051600d4814931b2092025c1d18eeb26a5412631e928aa05319a431e828b265140660309361100504b609692ae9b2b01dc24d8d9508c9182e31c860b1835405e08f923c83c7053c0f1857f1e21401e03f821b2399398e8038e6308d63982803c48508f2401a80ac55523d9403e0368e34a01b149c9ea500b806a017c04b5009a36a388a454c14f03be011c4544ff7873e10227e8c311015d248e0eb89228e27192c3894fc7981e3ec6ab58c2e8e271c4c3664f658cb21e8a7acc6bb1845200e030880285bf04ac16f4f3782624ae2794cdfb11193b6e1f58eaba94e081a750c3ad13a936d626f8db509b5399e27e9204879b0f5c1e6836e9cab015c70a90631eb1052e33c814b0d4d037600580d701b938467b88e5f038a3cf262cc16318b137b68878d551ab216545de4ddf8a1e13126ebc4fd2aa535fe27e85ee9af33b3c46b4cef875a101252cc28b14b12aee044812695673f7481f82e71e252a7e2918a9e955f5394140828f218d15de2bb8fca9527541c46b46998d322a4c13f91f6954f1e548234845908a401254fc6a50e512a66239848d1d412a4e849828321a92a3e2e38e44951b17a48d04a899046081a2ffc7c50bfd29ae411948e94cf44b48414a53820645da526c3a3081255dc4464a3d873e2846a7788bc93ab52ec8b0942a939f0fa42ef85992405271eaac8dde934f22f44cfd161241126660d08f829327484c3bf929692df11ec75147838f2a1e0c6e7481d9c0e059440e496793b24ada315c3fb0c55257e900840492b30ff418549018ea2170c90b48c1a8e623042a3471d8e8a3d2a372c7451f8d19260c98f308c5f142c0a1462b8dca0c22312c3fd2839) (q (ReplayFast.packedGroup 6 0x447a3afc3f70f8e0c2a399c75710ed1cc6a6d8e1512011c5e4af85ea8dcb0fac9c5460581be53521a3c23512790bf606f82d885cb0fec1ee42e384663f7c1188fcb05ce3fd478a831f025604a40978e6f1dc2409c1408061260a278c81b82b30e2e40ea08fc3e907fe0b8437a811f05c6374c6fc82371fea08c47e583ff0c4e187c318832921561eda171c6f504663f7c1188fcb003e00a408f830b0f7a07043d98f83135a0b8c2f085e307362aaa171d2091116457c1198fdf07d2085c171887d071227a2120c2351bf208dc1ee823107be1b9450d841122c1047e08f86cf003e00a412083fd1b7226fc5288a7503822662120c2331fbe047c1b882e71e2a0b9436783e5003e00a417e92091116223443e916704823e0c10d8db90381090608f82331fbe19bc1188fcb00d60e240a4931b108e212c8ea88b70e66411c4c7834706761814398938704811cce399875e86e3047c3678370931f047c1f2817d206e25d637b93c28f670a0c13f817d206d0e1637b93c086e30fec1fe8db9143e26cc00f80290382266451442fd84623f2c1198fdf023e0f948f5827f204e1be49e1411f823e410408f82fd081e3fba17ec11f07921ecc81f83fd04623f141198fdb07ca0bf4800838514a20dc43dbca45147d0bf61ce87c50f2e1e343cc8a7b206640f481682fd077627ac4ba89ad13d227d40c98d9685fb08c47e282331fb6005c0148a3f06ae3d244c7817f1cd2070c0308035091e282a08fc7b51fea0bf43db83fd07ee047c81b83e504623f2c1198fdf0c4e187c52f91eb05020cac3538e6f094a04ac2764a5fa08e08cc7ef832b216a27ac4f489ad1eda0e1452f411f9fea08c47e582331fbe0a0c1f282fd07ee0ff43db90471f3e39bc01a8e9b1ed604641949563055a3c5440b811f1072409c84284e320393e7e195904704663f7c0958f151edb27ac4f289e905c60e2c91892089ed708c47e5863d00c200d474d944701293a6e23d848d203a138c8134a5f8816222c8af8e9b042217841c78a5e8dcb1b940c44f69a3263f727b0c3eb0bc2328c203811d22c53d6ea068a169407033c5014a39a316277a51ad15114720e9451a4f09802e007c0558a5512e92a6e06f82dc94f708cc1188fdb1f8a0a0c8194a4987fa103c52484f50a2204dc52a89eb135a328c4fa4a4994921ed42784a49881e0f941e4812b025208d411882dd01ca04145244a55846608c434d87970ac5292635987ad1252457c524823304624f0453d89eb1c8a1a6c3cd856294934f0476a89be948b3c2c1ab9508947f1d5451c4a3b846608d411b8de326763f7a4f8c4171fbd255e203888d1046081c06288931112542439e93c10d663c2c0ac85df1bfa16a42c7856112ae110454849579cce56544ab41d982c607624dbc7430e82185a4c1c3a5080924e641188d722591d56113839b149228d48d283e708124f0caba888d11261acc06288890bba03c4220910b147629142d4c5971bf914860329444844f187c31887551536089c51f85a90a42260c1028823111a453451a45a9852626dc51a83e7235a10145b685df0c4a2912149c3eb0bc22db420342278052005c0c38231250655ac11389f107563cf41d582311f6e0eac1ab8f090f55089eab589390466089c118839d0f2e27c452a83e708120cc49e193c52aea222c446889110fa18fc3a0882322ce214415880bb0d5a0814a73803902ba16a444794250526413c02f866527a516a612e82610b513d5e11982311f921a6c7d9838f03ca3db254dc61f0c621d540148017030e0e6c119823114922a6c3a2816d1eae3d6c7b589f507560a0c7b087971ed1288e1f3840914464f122d6c73d0b593e5e78491829d9f101c51195089bff1f143b691168ef30fa4acf45fd846e08c497c439b87fe17f472287c50b8e1de41cd8dfe8ef3005c01482310b8e16f40c087789bff452c00b8029046e08c42de87931bfd1de63c3877906e910fe8bb85c7087d288e39e888d1d9e0dd21b8c23704620dc4511836e9ebb08cc1188f5d245239ae3cb8ff49cc70e7c730d2f10f55365e2f093169aef16449014cef9f420e3c87d43c1a146365c86e435b99de0f041ad4a8586620d6a500c5e1241d25e60fe897893cf4c7c70349cb832634122d6c1590b5926a685b888c932b13f4903498b8b3e17aa4bcc3fd233114864bc8521132925e60b28163147d24fe49f89791f2e3e624bcc38f21ce424a49fd0db21ce3e7a38ec5e12909192614d922e83130fdc0c44413877210620c4c189127e259c4bc864907be104c11982310e3a48a400f80170162263c3528f3b1352058c8a4441392ce1924209939e8c9308d411b864892f3259c11a801f005208dc4c583b707be25e450183dd03fa26c40db8d769317259c11a8237131619224c7c017005207a40bf498b8826005c014939f02fe28047a749678f8e02d249fc93f1fe91c76014801702fe1c744f3493f831208d411b8649082608cc118856313c61aec3e789fa831337940c49198903b11fc7644189831208c411992290c5a187c00b801f103a3fb47e68f5d0d9a0a041de86a50162397240ec2311f6906261ef89e313ce005c014818902fe1c764ba81631e750626316861f04620ef49d086cd1ffe3f0c0c483531fa51b9611a823707c219266f283dc8a4305b44c141858bfa20742908649151e187c31882310e3a) (ReplayFast.packedGroup 6 0x4b241bd90ec9b473fcc6d6865d1e4e368a096c2d1206a199c32e8ff31e4e3b7c0258f4d095604dc0968e19015e3c4c7ee807304563c7c7c04eafa49e3f72744c4cb207138fe31b8fb69b1b133476f4d818aa64c22469d03909964092168c2d11fe51c36844903e85a32a9c168466d88ea405a168c2d11e26193c7a68df7205e1c347368d99009612c4469901b207e10a4034866d103213346c681371dbe3f740578039017208ac0398f810ada051c77748199bee366432784b126d51c3681782d11e9a00cc0e988191e26193c6c08721099a12a43868e1f1dbe40fc80d8479231d36067898087204a4324245883d2036387c38f9046907b017404987f32456493c8448fdd257640fa40ccf4d205e074c01982d11e26017404388191f02020403f901b1fba11e441e90c924b120f632784cd09521c3476f918f207d20667a6902f03a600cc1688087031607cc043902f05f63f242568fdd010a0a0433d849916e238bc2459024895b3c4c02e80870cfa020c717901b0ada432423c92f685f70044043902f1e26083c76f811b05f602142c5856d0cfa2b3c717813a85f7083c706867b093238bc6d142d19e9a0b44008807900e201f403d8f811cda406c7ee81c5006612b47e48ff31f72552c553902f1ed611e417d923b04110b461688643954e40ba168cdf705a23f24396901b258e3f7402b8f4d0c8639b401981d308f23fcc7dc954b23f60bee1078edf00c237dc71e809320060464090919705f64092396c499124e363c984464390b23fca168cf4d05a23f7429bd2dd1fe50b467f988591cda0a04168901b093213a4272903f204a20640948edf107a15ac81c42d19fe621647368281007e08a43278df7085219d46be9025099a12a476f84e7207e360471f8479205e1e6c80184cb2072190c15982430d560b4441c88e307061cb47c08eaf089614dc8f44e3f85024b026c0c1d103a63ecc8014d7d8cea3fcc42c8e6d0502206423a9356895b3fcc42c8e6d050200d4327801100f201f47c0901b28c240bc25692c52566113c7a690430a7207140a38ee293db421480d48199fe6088481a88591cda0a0401a881913da1264256901b205e51847c08d7d1e9a01540a78d810ace11640e185850a5606026c0cff3044240d442c8e6d050200d44f68499203612b481794611f0220646be8f4d029e01846c087f3012e070c0de4d819fe6088481a88591cda0a044f68499203620648424d7d9fe6088481a88591cda0a0481780611d1127b611090351fe6216473682811032193c6fb8aef13da048476f8051017e1354227802d11fb14bc2eb481988ce11d4245901b205e13a449388c5258a1e6c81f85671f023d3440c900290b301c40958ecc84433fcc7728edf00a204a426b90390dfa0884736807110b2119c057485980e23fcc0948051050619a431e869311d6421447e901a84433b9476f8ff30252135c81c86fd050619a431e80e51bee018401a848d1dd638fc6be900311da23ac47882e123aa45c43fc8817048a4c6c04b82af06620fb442c885526be1354439888d1b02394c200901b031607340cb807d044240bc206849725d63532772c0e51dca39b4030848d02424c1480c4ee5850618f47f980710256012c7e9901b00de38d481f82ff1e2e12bc46f902f0506406c037863d1c6a40fc2398ff31f8a400c77290469f8b0a0c334883b1e363f127e9c04b1fe604ac03888fc9f8b3d340ef8f809f87139480d4fb79dbe135c81c4fb38f3640ba7d7c4e320493e7e271903e9dd34ad463ac78f208522a645488a71dd2082252fc58b0ada31d247ec49b015d10f61488e6c800309e481f866320060a347e48dad20721bdc47e84af094612d4808901b204a000421e48fd851a3f246d6903908ce09e481f82cf1c2a366c15688ed11ee297a167d02f0d16119c80882cf203612ec33381370dae3f7413c903f11fa400c1468fc91b5a40e46cd88ed11d646d491588970d2e3d345288f8091fb09e481f866711fa011c7a68897113248ac96c82f79e260bdc99c48fd9dda3c840e181e91f023c8c29e8f4c8daf199c14182871f92400c0248dad08423c8481c90431f0214ec34b8f23114e07248da8f4d03220d9476f82c71e390b3e233849f204a0b3c7ee866905060a1c7e490031b5a108481c892520850b3e03b863b04f246f481f82e10df6198c486868f1dbe23b447588e7236a23f444b86d71e9a1aac0f4903920060b3c1468fc89edb199c704932f11d63d349158a510d2e3e027b5c07900fa15b22a3c16d0a8d3be629691e09de703d4a5a45a78f42169c3d34eaf889e13242a6c54d0bad3a6e1aa81d116d53a5e00a8011037939a6024932c9b0f19dc328930a907b190c121883d1b0d37361f5959e927324e48d04dab85b2365e9de84dc98ff13f46514aab911622348af8823229e07241024a7b85224c9a138c06b04e117ce1ef85f287f307f41fc4a7580823eba52fc6371d5d17de23f85f6946b28d463f4605863e1812528c0471df107860f08e96945311cc77942f18ca20bc250fc6c32481286e115953494170fb4a2949bfaa464632447c06126c110e6020843890230e7c4474271850e09c236ec6dd10212666164951091ff0a2c47f498f8b8637324afc3bb273124f63e18daa9097142c6c784ed040207fc23180dd005a112c91347b78a1613c23d9c52b0b5e))) (q (ReplayFast.packedGroup 6 0x3e04464935100fe1864966844f0a9e3932096c1c31b42201a079c06d1cda00d4028803322ea410c31c806101e6070c0f6902f091e4a649a940f39fe601b4736803500a200cc8ba90430c721a2c096902f091e4d4c476879d23aa105c0798244825b04b40368e6d006601546fb8555089e186409a847b091a406c81292f508c904d601980550aaa4f1c81c806d1bee04d40c684c9263904d673680610cd200d4028803322ea410c31c902504421bf486488f2825b01b473680510066015400e812d203602047c0818f026a40ba0c7c48f039a2dc20c6c055026b15540c0412d803a0184334803500a200cc8ba90430c7211ec5b8812d204a04d478980791f0207340c6902f10724d2c80a41359fe604d4577811b1b1904d608c81351f523b7c1598e88825b19a401a891c80db08a4028803300aa3eb49a188e503d23f747c0805b00e201dc0598f1320363fcc2148ebb0262409476f8473145202e401d8b71114e063c8d940518066014480180571f920a3c1418e6d1f5a3f7202bc65d1d850146019805505220a341438e6d1f923f74734865d261205ec12b403385a240d47f98033200609bc0288291051a0a1c7368fc91fba012c32e825500ea3f4499c405180a2406c13780571f0201b410d803320063fcc16890351e9a04b48218a7b1c4e39b47ee804b04f241dc81f81371c6a4092096c26f00a2406c0199003025a0b4481a8f4d253e154c736930908f63b1ca3f8fc884df014480d8033200604b416890351e9a119c2578e6d0522018c1a8405780ae086e09682d1206a18f431c8fc91b02410a02bc051203600cc801812d05a240d47a68a7b266239b2028c12d1bee125c02885511f910146096849700a200cc8018ff305a240d47a6863d24360a348ea88ed00ae39b4025929f20861a4410d8f811c4e3f7434494fa843741bca0981370d02409437d903e80af0144019900305a240d44648fdd0c1e3baa028cff305a200fe01f903480673fcc1689035006600fe33386ad203500ce0968ff305a240d47a68df7007e3f7410d8e6d00a200cc7e480570cba23248eb8f27203601ec03f8edf08f63c4c7c08683023607143864051807e3f74096821b1cda0b4481a828f00a1086e02584af03de4cb2028c12d00a21e4c82140519fe600fc7ee812d05a240d4028830108f6201a028cf4d0c8e475447682d111de40d201fc2d1206a3d34115821b1f920a0c46988f71cda018401f80511dbe09bc8218647107221043fc8e572632409478990851f8509be3c9812c807f08ac10d8fc905a240d414188d311ee39b40308f4d007e04b44f78edf04de410c32c8553089e125c253901b204a499c336888f1cad09be03082d1206a0a0c7a68647107221043fc8e57204a09bc4f649ef8456086c7e482d1206a0a0c46988f71cda18f47a689ef2086476c32349ef85a240d41418f4d007e04b432c8553089e133424b902520362476110866d1e2523de7a6803f025a3fcc02584af253e4cf40f7933101623cdc4f790431e263e0402d8edf0c8e02e47ca48d384363f240968ff305a240d430783019cda012c180460f85a240d4030847b091a406c812826f899640e413782b31b1909be168903505063d3401f825b102e20e48b8826f09c61394559421b825a37dc10d84670aa34c242a8854c8603119c0f780b11d7601dc81284732035086e02b8ff31c1a197412a812d05a240d410d82891cda12bc91c88352571086e7f980570cba09546fb8257232e383481c8f271dbe4c34821812d05a240d47a6821b1cda12bc95c81ef1d760c7c7d59024843718e403080390d2a23ac47891710ff209bc04b809526320b840e181c502323c4c7c0821b1ae504b67f982d1206a3d34817812d1cda123c180901b0c1e400c35688d31f92015c98688c920863f7431c82892641234e16890351fe60c0480d86ad205e04b4736848f1e9a18f414788d326423f72469c301100f232480d46ad8cd21ab2307c30120360b4481a902f025a39b42478ff31e9a0a443078fc91dd63c6c356cfdd0cc640fc17c91bc8c1f0b4481a902f025a39b414883012036123c7f98f4d11923f7433488070ff223c4956860320721bd416484cb204a1bec931903e86033d34817812d1cda0b4481a848f00c60c04801829106a3494c763430185a240d43338f4d205e04b473681d3091e00cc7f98df706023f2402b930d208618e429f891d1e4a0a247c08fdd00fe475a180c1d31b4104b6817812d1f920c0480d82d1206a199c307863d1fe63d341a890030d5a22b447886950d1e0a0c7ee8279207e1bec6cd88d28d5b0b4481a866700963fcc34b8f8126863c84255812b0c6f40945148f1286a30a3478d4301a05e04b47e48f4d05a240d47f9804b0c1e126c1808df70c6e400c14683511e36315c33087a30e9e365231bc077015e04c476f812b1e2602e431e803f04524d0c7c0814700ca18dc1418fdd04f213c231bc9ef0fae232447693531fb9183e0258ff305a240d423384770912406c812830180ee4292096d02f1fe60b4481a812d08ee122480d8ef5204904b68178ff3025a406c77a849b1b4504b67f98dad207219740258257068a095415682d1206a18dc7a68667025a409437e830120061084821853f0c1e318a180c6fd0cce18dc34788ed11d623dc8b8922b0d7a4b7c51486ad207e3c4c1808fdd050e) (q (ReplayFast.packedGroup 6 0x14413b40579ea23fca028d003006a201c33e800b202200dc2378ff305f21c847a8903f0d4e3f2496c864d114e1ce482140318062406c04192c68077410c019c789208d00c633e827729e6400c7dd8e6d006a119c0198030806b37dc1458fc91fe6014c7dc954b05ea0d7c8c040339f7639b403184672006002c80884b3205e115445388af236a1fec70e8e3b20864cac7e440319cda018c0059011006e43249798094803b4024453400b801639b40189035003a3eec7ee401d806600c481a92c5205e002c73684b1003a406c12d806f0cea15947c0856d1fe62164796881915663aec0f4845b200622bc1c182728063002c736803b095600740288ff3006202947ee4031807600d445688f100623f2431e846705064d4a028c0311f92007480d800b1cda00ec25590251fe618f4019805500e208840958fdd0156294413c81e91f0240fc000900e806b002c736803b09564094257902f08ce007480d866700661a5c5148f811e2629440958ff2806300ec233801d2036199c0058e6d095e40bc0188f810d2e22b447884ab204a25dc81c87651fe500c632e800b1cda00ec233801d2036199c01980551bee053c03981df23ca02dc0188fdd0156095412b836b023240a41af83dd200e4ce478982e125d100c60058e6d007600cc0a781df0062410c31c807308ce007480d88a5050e015c80140318ab2210a00ec00b1cda37dc6cc849b007640d2005cdf700a240d401a8fc9003a3e04005901b01021cb2005c03300a240d401a8fc925c6400c6fb8055003a3e049a68fdd050a018411592c5205e075c1188159085211e40368f13009a002c76f80b7006238c43ec892308b21fd43f985690ffe45c4964838106f6053493793090952409409080d305360f1a036c0351f92014481a8033003a3e049a68fdd0cea4b14817847925c6400c1428909207e19dc7f9820f1c5e3b7c81280310cd900760198051206a4b1481780351f924b8c80181d7010e062c0fc801d2036241c7ee92c700f60bec7f9401d8066014481a92c5006a3f249718087031607e4817900303ae193c02a8df709321cb46c89175089e00747ee90430a720a141a1834502fd00d60198051206a193c02a8df7006a406c24c8098806b00d40198051206a4b14817808708f201b41408ff31fba4b7433e934d1e2638bc7c090c9039a12b441e406d8066014481a92c5205e11e40318451006a01b47c0856d039a3aa2036c06d1fba01449a6903480db00cc02890350c9e01546fb806d204a12a404cd26f089d01b601a803300a240d4962902f28c219d47c0866d1e2601e46be405180da3f74464901b0076119c04380330886026481280f31f920144761807b00fe400c78990c91f0228a491d947481e701b47ee88c92036199c14780350cda3c4c03d8050813300ec2338033094e1334265902f1dbe40e404c8fc9051e38e40e18108813300ec2538443088201b47ee8087006601540288ec3003a01fc0fc818080db00ec23380330cd20a2403680990fea1fcc8ea922b088203cc2538495099a132c817901b1dbe40e434b82431f0207847e440f38076110c036803301e63b0c7e440f3a04a02643f9917110920b843fc88f10fea475403682890cd200ec2338087006a205c7d382211fe60ab437a86fd208e40e420b84d702760ca204cc061051200ec2338087006602647e480351006025c0e180f3094e40bc084c1cd1f020154220921481e7409411090c8813301b402b803280db0a24334803b08ce00cc8018eeb1fe63f2411880f300da3b7c1638259208618e460d827111d63e04915804d099a119c04390c9249e026480d81d7092e40ba079c6690076119c01987f30ff245c447880bd18363e04821814f06d901b6018806108ce395c71e9025094e40ba028cff3006601546fb805105220a3c80191d71f91014602891d3207d0146464901b0cce021c01d84670d1600cc02a8df700da40bc26180512006475c7e484cd1dbe03cc7c081cd0d2e48ec80540f3846600cc02a814f1c3609d417081091c6e3c4a036c0630076129c8128e3524ce38fa028c03303ae36847e4865d1e4e226c76f9039006239f201dc03300aa45d4821863900a201b401d8e6d01e63f2401a92b523aa23b409693c7207210bc81f818d0c0649d437e8134831b11ec24681359f5e406a096c0f31f9201b401991752086014401d8e6d006a4ad48ea88ed107e24441a985390aaa182c247902e81e700cc8ba806d073a1a2c98485550f4500ee079803300aa01d401d8fc90cba4c2412b817b016100ee096902f01e601b4028803322ea410c6fb81350aae00ec8ea88ed11ba35a480d403b806645d482192b50076063209ac03301e6014402a93c7207204d4121818d9dbe048c7f94135806601549e3903901e601448ea88ed085e40fc13c8ff2825b03cc99a803281e700cc8ba904300da18e47ee812d0aaa4c247e4813504e23bac7c08e6d03be03ca09ac033025a15549848fc91fba01b40289175208604d4736847b006a406c95a81e310723e048b880bc826b3f74019812d0aaa4c247e48ff300aa4f1c81c806d00a207ac0798f81017a211c8ea82431dbe04c4059412d80da0e74345803322ea1e8a036c033200601b402b8fc880db01b480140f380aa4852036c0f31fba01b4736812d026a1e64823413580a200cc02a902f031e) (ReplayFast.packedGroup 6 0x2c8088897113248ac34b92d91f020b7c789409180da406c01a8fdd1fe63864024802b206a002c8088279024623a409b903f1dbe01c678990250df61402036c03500af23247ee403d808e159401681510b1100d601590350016404433480351f92012401e828720063fcc2108dad208640e402b901b00ee3bd4058902503de249481740578016404401a8fc9005640d401e8ff31b5a40e402b8edf032222649158049050e400c9a18f810cd21a5c81792b9267a04dc31b4057806a3f240159035007a0a1c8018ff30016404402b8f370262406c36b902e807b00d47e4803d00c740e4028cdad1fe500f601a8fc9005640d4334800b202218ec01e869311da46d40c88edf00a2406c02bd1cb02623fca028c00b202200ac81a86690c763e3401ec0351f92012401590350016404437e8ff3204a3bd409b901b015e00f48da81911dbe0b1c00d403d80de229c98a4035805640d4141807111da002c45c90108067002c808802b206a0a0c45d403183ce44aa015c00b202200c47ee80511cda00ac0198fc91fe600d47a6803d03d2015c47280b300ee04c480d8edf249e4ac4715405780623f740198fc900a239b4015800b20221294797901a807b00d47a680331f9200ac0288e6d00623f740059011200609fc02b902f007a129480d883b11523e0201ec0331f9200c47ee900304fe00d47a6802b00a239b42b2803c80af00cc7e480311fba400c13f80511cda00d47a68047005612e494a803da3ce3e0201ac0311fba00cc7e4802b00a239b40059011006a400c13f88c30fce20e4817922b0972015c0494033806640bc3cd803c80bb051481f403d80a239b4019902f20d63e0401e8f4d028e002c80880410056400c0e38f6718e900f60288e6d006640bc8358f8109724dd401580311fba4b8c0f5900301660e0c5d68c61076234b418d8ff280670144736805d20364dd4118802b00623f7400590110b1e00cc7a692e32656018c82185670b16191429d820900e6053c52888a701b646d401e4033806600ac005901100da400c82186452356159c048406d80a239b402e901b005600c47ee800b20221084036403d807a3b7a048c0511cda00c47ee805d203600ac005901100c63d34019806d9d8a410a031d00300623f740288e6d00ba406c33a802b0016404499590430a763bc46c48f8080bb0bc49ba865104624d5433d84a50d4e268c36e402b80a239b4005901108ce2a9c817847d08d6409480d867b00563f243288d8b239500ae0288e6d00164044553902f08d6406c23e90251b3a3b7c233867b0e2a40e41598ff3026e3d4c773864d008e410c79f8f4d06ae00aa02bc00b2022010c0188fdd04fe01447368077118a4c0c3c78f811e9a410c0e381470a823b8a028c06d00623f74030800b202200dc142805700a221343fc88ad1c7a025c81781cb1f022314049405780ba3f24005901108ce11bc240901b204a19ec02b405180623f7414280610016404401b80511132228c3fd8e3d012e40bc0e58f81118a27b2028c0311fba0a140059011006e01447c088d108750146005901100a2406c02e8fc9118a40bc70e904326561f547a6405180ba3f2411880311fba0a14030800b202200dc4678e211f020b8403188af0ff638f40288097012a40bc7a681c30232014c0a7809120f635ca048c05d1f9200c47ee828500c2021c86480910966361c7f9406380623aba02ec05d00c61fd4038d1b500e1024e927901a81233f7481f8ab3243901c60058e232021018e0188fdd0016404402e8285006e38f47b9902f1f02231480d80311fba3e3c774405d80623f7414280610016404401b846f090a120480d902f204a23142728f810f1e0e0c82192b5107245c413584e3156501462378ec6806319f4005901100623d347dd8e6d00a202447e48ff325ba1c84789805d00c6400c52c828b08ce11bc24286a7203640bc326953d0106410cac98e9a80c702447e480711f7639b40188f4d269a018c3cd87911f02227c8179043028e20546cf40919fe602447dd8e6d25ba083c789811b1dbd024602880711f7639b4005901100623d34020867d1fe64b74789805d01221fd43fb91b523aa20dc031900301263f247a8846709661274817901b0a7a091c8448f812a0240fa049c28b1185024600590110126024423384851ea240bc7e4879b0516400a028c0511fe5017e2e481fa80a300c47a6800b20223eec73690250902017c028900311fe3f24038804125ba083c7898edf00ba02e404987f5236a10ec304843880bf14dc86440519f7639b49a68f8100be002c808848100e200c47a6804101261fd48da81a700a101c67dd8e6d00623d340e2934d1f0100ee13c903e806319f401894fb1cd900c6018902500164044043803709024d347c0805f00763f2497192c72656400c03d9043039643243228093122e1fd201dd34d1f0200c4812803b00db00d4801403b801640442408037013200ea018c03100e212cc24e806d205d02667b9828b076501c632180310ace24b4036d34d0ad9018e00590110f361e448178e1d208501463c89042806300c401ac797208d00c633e800b2022400c7dd8e6d006214dc7898051204a43242408063006a2bbc0a083190fbe0be463c90390df240fa031c00b2022120402e8037237a473c80d8f8103964bda028c5371e2600c47dd8e6d0cfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd1a028c2071042457c38e89df03fa0fd48cc404f805200dc00b802501c6285c0678d932332103c77040438052010454080370c5a187c11980170462009420883df07c2293c36680e3142e3d6c53280cf10420cc476e8ed11dae3b4c157838110f9010601483ff0082328cac889de808300a401b8041080e22348b393c10d660ffc313861f0c6208dc27a84f91522489455193cf149e2db42f089df03fa0ff411190ab065101061f38a64807f3cd47d1402980a2013c020805307f600a44f58d7513d6189c30f8631046e00fc8cc82bf21560b3451f956b2b2a29ba014c05307f6013c0288041006e0e6c0148979233200fc4fa8c7f135900fe1188de1046600fc3cb8dbe80530fec1198235059a0b2c1f18a3f044e554478480432942170c00b801f00520bfca34928f2b2a07043c093ee808708c48bb82ff146a467c021405380820caa028c04f008200dc8f682bb09fa409c8f589eb204e47ac1188fcb1bf208cc7ef86270c3e18c411b811f06e2466415f90ab059a3b8451f903b048645845228839073a0f9c8b8840b04da2244334866f2755013e196804180820f8400b802501c610542088037200a3b843578e9880830d1c1fb8f03082e37e201dcda9233100de01d803712aa103420884171bf2466201bc03b073a00dc02083e712a101064b88403111a459c1cd9183008225ac4a383cf07c6089c6c7895712c50106201888d22ce1eb4411823504621acc35d8947291e0b7201dc943006e00ec4aa8231065a01041f1894d0756010e8dc94a2808300dc01d832b007e0fec8cc403f846608c46f08de304fe379a01dc7c72a5e25341189160806f08c401b831d1286251c01d894d04761f3c7e5403b806e0f7c4a183171292254412e8a3a806f250c4aa8233002e007c118803b015602bc3528037044e0eec72383a512a100de00f8017006e25244a18313007602bc0558947004a038c11894db0a2e253438c9586807708cc1188a550aed00de4aa83e905c208c4203888d1046459c4a18323040a1eac0ac873d0bfa2534a73928323b21e044a8871f1eae0efa01ace1500a61582019c52b0b621184726402f9cd65462015c249213900460a380650fa5002e03280b91f0900060059011005640d4000846d08fe121c80d90251cda00447f988c91dea3da2008c02b206a002c8088001090e39b423f902508da406c0088fc91dea3fca008c011200600040059011005640d423f902508da406c0368483205e121c736802f03ce07ac7c08f4d243620e48b8906900ad00be00890030002119c0059011005640d423f902508da406c03684871cda01dc241902f1fe6232409b8fdd257e02b47a68015243620e48b890691f0215fc0de4011805640d400590110002121c736847f204a120c817846703de3aec7f940018056002c00890111cda00dc81a88130056002c7f9803f2022000482f903480233fcc000800b202200ac81a863b006640e400890250dfa00d4349881d0ec623b4475802f0082010c76f91b522e23d347e48131058e10dc12c8f1d208629441b2853b1f02400c81780bd03d63bb47ee4035805640d4334866300763f72008c001006a00ac81a800b00224042019cdad1f92013c81f82791fba00cc01590350cd2002c8088043000200d402890431dee40bc251809280a31c2c00590110002194c8d182ad14b9013e00590111b5a3f240218001005640d431d86631d9200ac81a800b2022000401a86fb204a004625a8137093e40bc7b6901a800300d401590350016004481c8001207e013c73680510df63fcc81284b5059d013e0278fdd005640d46fb8291051e3fcc80180911f9101460089039009e3f7401a802b206a002c808807500a23f241468ff320060b3c25184b503de406c81288e71dbe140417b40518022018a027c02b206a0a241418e6d00a23f22000c02b206a3fcc0008fdd05120a0c7368dad1f9100067f9802b206a37dc000809104f23f241478e6c80233fcc01a800b202200ac81a863b00223f741448283050e39b47e49003059e012421081ef094612d446f90432036409478986fd145214044538edf236a0b1c93f8a7506ca3d32008c0350016404401590350c760004008803f1f920a3c73682cf00ea09e40f788e7096a40fc76f90250dee2432008c0350002002c808802b206a18ec6fb801123a640fc33186f723ae013c76f809b0321000601590352006000421e4011805640d400590111bee004403d807501063c4c736901b0522400c03882c71dbe1a0c02e819080e30b14128825506ba18641798276806b002c808802b206a18ec01a8e6d006e01c47f9803f1d6237dc01590351fe60a4480182891fba0a3c7e4809120721bdc341903e8123195c1648e0d04a600441b191a680e3002c808802b206a18ec038901b01221a543568ff28123002c80880351cda00dc0158813206901c60059011006a39b40158e17206901b601590350cc63e7a01fc02b007d00d604880351fba01d49818f4d00e201b480d802b206a002c8088e0911da46d40d390430f16411a048d02f00e200ac81a806d2036199c005901114be15949978f4c80e301b480d80351fba00ac81a800b202202447e4828d1fe6400c13c8123207e3b7c04a902f03de4cf475d8070812b00d47ee802b206a02447e4828d20063eb47a68ff304f240fc036901b0cce) (ReplayFast.packedGroup 6 0x139c271896d01d23c32113c2310646178c55682ff14fa0bec50983eb280228bc9e086b3241222344118207018a0cb4102950907920f4c1ea87b505ba363caa28a9d133214fc285822712d90cb63b6940304620c2c15d83c907a60f544b682dd05b6363c285913f13321744898432384620bfc53e842b085a2214445942b14c20e944fb42ff84621f1c1fb85f105fd090e2ee8242860302a418d814285f70fac11885e32b3e0bec55642ff8f8e41641a442fba8062ae217cc50524490bde3a8944885eb14ac1b39539009a484216fc2f50b3e0b7a17ac9970b322a5a179ca710b3e2632171c2e30b3e16643af8a9685c7265c3af82df8b22267216bc76d0a56094c2c242c589fa0b144b242d18fc6244c3a342cf94ee164453842cda9da4b7a165c7451cc50b1627e8d8f12b90ace6c78a40855f03941b3428b81fa274c6bf88d711c2459c44a91832412283408a8a2a844f08c40508a4b044e363c54e42738dbe36e211bcd8f025208040ff8de9020208da07ec5e104e103de07e80f7005909be13791e084e310b421585a484df14bc049426d80ee3a3c91b426b84ba0e5a12cc7cd23d9095648d820484a745dc2749370848f459c41182050b5a1eaa120c2411b1d090e8f1852b040207fc12181b108c64ea2121c071005a112c2ae424183fe080421384291c5a38942318237889600b211ac51d0bb617fa119c3e91352101a110c221150d08c63e291ec84530ff404b4227884e10b49e787450a8508860f78990841f083c4b9421b809601dc056420f83de2732104d2250d66419c90841ed83da1eb20f7c427085a15120f6c6b3244907ae3b6928883c7171472241e1815204ea0eec089075e07720efd1131d820a1486341a7a3420d847294191885610b4440418fa63e080a0c6c59f279e4f5449985cd1112262a0c4cffb070e3dda0c2c63914f505fe1e182b11d5505ce703859f0bd1054628384ec829b451c68e41458f2e3f82081c103060d04d609a816302da2f0209acba102ca3462096c67901ea3d4a01ec5d109bd001e003803c8253001c425404d800e0132091c0072195047e00391008227001c3b840dd800e0372088c0070db90426003953a81e7001c84840db800e1d2205bc0070e6d02ae003908e814b001c846409b800e36ca04cc0072101025e003907c812b001c0894093800e41ea048c0071279020e0038dae80f7001c82d4075800e4122038c00702e501b600386c480c7001c06d404f800e18ca016c02d000f001c7ae804e80bb1db494b40578dc61ca2029c4f718d1013e02789eb00a60f9c4f44053809e27ac003823100a6278c2038fb5278222341598a8880a7001c118840728b22232027c007046a08c40c4804f07c241d416b404f800e08d411892ef0311010e38f9482804f39e401390c305023af2013c28f05063a1200bd08314ce450c2438eb6800f009c0298007009e27ac4fd80170c5a187c08f89e50622010a029c027000e013c00b862d0c3e0c6c4fd804393c61b3483f4027800e005c0138043062227ac4f283e900a61acc9e089ea80a7037c11a8231106a0b741f182268087005c02981070085014e013804f0649009e003804f002e18b430f83150636105420789fb13c6279436680270d760a6c89f87ad018a49e2003c04f002e18b430f805300ba04c4003831b082a103c3668027227d001e00b805d0262015c003806c80af013c029805d00ae018c036c01700ba04ac02780430649018e00b8a49046e189c30f8631215646641668017026e189c30f8233046228d472386a70962413202bc01700ba04c4095813700a6013c313861f082e010c02b8325000e4664166904d1b2a13b2003c23504620f3c0034057802e103c02b405d94aa014a02bca490649014e029804f002e189c30f8233046204dc28786a700a1014e11982310aee005c02786270c3e04ac02986a7094a13b2029c23304623f2c81b82831fbd013ea898017063e0c64118812900a6013c4f180571f963b8438582b32075015e4f282e32081014e0298017020a03941908319009e26b437284071116457c10b85e10f91014e00b8321009e27aa028caaf29ca4154144908a809f005c0958233046215dc38f869a808708cc11a83fb294100fe8a68193295100de3f78809024d00a68af90c0804f174c8cc40258bc2451200fc4fd18d1005e014801f0f9e00a400f831d062e00dc31686270c3e08cc00b8631004a010c013805101c6013c01f8a03022227f201fcd93007e10347d1404f846626c44d9804f1371014618e831713ca26b44f1829b01d227a450588212819010e014801f07ea0c7418b8037002e00940718042809f033c12e8ed2808708cc7ef82411dc23a6412e8a0280834e549e7401f803e01040148233002e08c47ef8fcb13d615dc8f58283206e1c3c77384ea803f010401482311f96010c189801f13ca0fa4a848a451e161cf43aa81590bf9007e02082311f9608cc7ef8017003e15dc8f58283204e40dc7738ecd203a3d8c8094043808246fc19140418f8600a201dc5df1aed00a60148041156e00ec1cd8a80807700a40208ab700760f7c0c2403b805218b4313861f0c620d1c0fe83d500860c3c0138a390075010e316861f002e08c401286cd01c6285c6f98d92808300a40208a81006e08d41188043009e0c3c4fd8a3300a2031416e86b3041a)) (q (ReplayFast.packedGroup 6 0x453c27b815903922db439e8b41159e4a845a3428b87ee1ef457982e126463f7c12e8b2e84e3208446a8929040e17b43d580c509ea108c8f78b4681fb00141f8905d0f5a24a4499915f22aa085c10a820500ca03ac07e425587e202642128b391e16542465193c124fa056429f873d09ea1acc2c78b470dc61584275872509e201f4a1d4227962a08963e291be829346fc58a4099960a026459c83eb2b3e2d3c0a485e1169a4ffc85b8b1502ff22349044149800a0facacf8b4f12c2089458a93ff169a101ca8493c124063c2c445888d02fe2aac8af882310aa085c10a820702920d3c290422587d64824445915f04433754a894099960a089404c8b2320b22d3c8c18931126624d442f9155040a08841f8829b297e0d2c4434225960a17845a685db23fa416428386e9169e1aec82e80c52b12371204cd059169e460c49489311266217c8aa820502b20264110d3db162902668af83df07e20a6ca5f821510fa08e4197836f076e02620f7d20f159d06460028205040e03f60a3803920e502665978193159d00d612893450069003618783b924ad0026437886107ce0974938400581fa00340028099001229c49048223144d002600280fd03de0d7400480fd0c4a06420f7c0fd03221db494b809907fa07bc0d782250b760f6a10dd4cd127d07be0068227131a0bcc0f741918132001400682270322177c53b8a5b07ce101a0c8c00d044e10b421585a5110a0b3c41088d512521eac2118a5707ce260c4f940998132567407e4099800a03f400682270132177c53b8223241228aa04cc227085a10ac442882111aa24a41c04009a412088c4bf400581fa07f4113842d0856222c04c8191000a22142ef8d8f133900164468823044e46844498889225a081c06281910a722244458916701fa18543098427000a1834303861108521eac3d687470d664edc10d8ab123060024aca84911515086e3068613044e224c444912d0c0e064429c888d104646848b387ab0e8e242c48a875d0eda00020c8c09901fa224c444819112b222344118207018a459c3d686b30f561f0c3b6929703fa003430a8613000a183430386110436265c55291a123060acc3a38a09134600241f1811f0232092c836421b844e026407e8893111206444ac888d22ce1eb435987ab0e7a208c10287c30eda4a5c1ae94730a7e26144d585ef1346460c27b811f12f60884351824b23e5064611382df1bfa2a5c1ae899c8133026444691671046222c07e83fd044e10b421587ab040a22142ef93b7283a03f40068227152e29dc558853f0e020a2c4b24099911a459c41180fd07fa07f42e187ab040a1cf40ac856123c24a84224844b1df214bc049811f013213cc2c1929681fb03f4113842d085606444e985df27fa03f400689c113760dac2044191832203f410d4191911a03f4411820522ce06443d5853f139a083e2ee910a832303f4113819113a6095444688931046459c44482070f5a17bc06286b309ea137c8f785d1041e16ec3b694032512278427b89c484ab03f40c889d3043700344e09401241226d20c8c2270bbe09c2006c191044e10b421582c50ebe003407e89d303230fdc8b584290f8e5454909400d8b1e06440e182270c260034002842d0c0e10ac2ef859104aa220c49987ab0e7a0ef43e387a70f4205f41aa82d102dd064610d82e3044e10b421583010b9e220c0c8882b1266235c1c0c2070f5a17b41b1c0c50d660e6a180c21b05c6089c2ef83010b461d7c1208a8a8437086c113842d08560b162d285df01fa1d7c4e9421b8436089c216842b0b4a177c91182c506c61d7c4ce43638f96089c216842b0b4a177c213842903de2a5c552822309fa289c2f788db11621244543836708ba14144f993eb14ae097485942c5844e10b421585a50bbe1d7c4b242418a0a082210dc227085a10ac2d285df01fa0c0416289d301fa109c2148d8f048208dc2d78941138a37ac6f4808b043635ea162c227085a10ac2d285df084e10a41b187cb0ebe2ac42ee82c50bde235c46d882322ce22c410387ad0922031435992d515150d8e113842d085616942ef81fd2446363c4b242c5844e07f429c85df24460b12180c2270bbe03f44ce959d12e503f611380fd044e1784216842b0766173c4418191105624cc46b82070f5617b40628423070229c41b182e309ea089c8c184fd09ee28244ae8301150d0f1e327811e876710ac21682270bc2220c49993ad044e1784215842d0b9e20ac10380c50322235c2f6839b89ea47ba1c0c42b085a089c2f085cf112a553a171c2e3044d0dee10380c506e31eb435991ee86db1d44a95436b874a26ba1b1d05915490d86906809b1de61ef21afc5c307762404a6d87510cba1e8404186db143e38521aec2270b3e07ba1a8c0c5068f1acc89f4255885a10ac12a43438882377a196c25d05290bfe298947c85f716cc121422784620bec4b680a11496089c1118a2f05fe29f41f483fd03fa48249e0956b111a1acc54e88230bba3be48f082070a5e031427083238892112c08f826f013254fc94b42fb8e02089e11889db05fe29f41f583230bc60bec5568a130eda50045179209278222343598823040e0814062832d0f820f241e9822705b50cb60ac8231280228bc37786e9065a137c2ee8a9d28e6059452589a50776268c6d2804e865b08c44ed84290a16) (q (ReplayFast.packedGroup 6 0x1ad44708cb114e60f8c705832f1a620fbc00c8c5f110e01940a383b7881e0a82171c2e320b20eda211c209186109161f08244876f00a46748d59076e30a438e882f1046108ca068cb0884700a46748d59076e30a438e915f11aa20bc8b388230bc20b8c36482070f56108c06287a51aa50ede9db82e385c60eda22ac417238227c2171c45505c60042236d3bd09c10b8e1de802907ee1f1c15d91bb05c60c042f08cff198e1166a42924328190a46148954088ab0044206c3bd0f8e1b021dbcd59005233a41db8c29065634c4a66840d1f9900fe1f5803e88a710dc21d443d82ae00b21d9c3eb07650046118802a800b0014008400b800a002a21dc005136d10e60028936886f00143f2442f800a286a216c005288910ae00287da801f00140074429800a1f4a213c0051165109600291de8843001430b4411800a238a207c0050fc10fd600287d686970014943431d87d60fa460242f3aad6304a15cc08b1e01091618e92d081b70594ad0402b85e6088c0158bcf01b6356401480a11a4e0eb467e83e92acd089e1f38cde819b567c7cb926d23061aec1e183b1075a24c4499885f0fda222415c82b70e0e35fc066863d048a198c2d191da83df1dd494b402b81b60bcc01481ef00562eec5e891770696089a1e7c8d711c2551c9bb434b83fa0fa4904950927823c2c44688930d66208c44482071afe031429f8bc901e2112c137402b85e6088c179802903de45dc95b81fd005633fc27e817319ee3a5c137402b85e600a406d81ef22ee03941a583cf07d24824ab4950927823c2c446889111261cf435981591046202c4448207018a00ac69484fd024e074c6bf402ba2ee042c1fe952307c641b4195802b08360dcc74984e7233d0f3e01483f506520f3a1fad1c522b233fa1e7d17703fa331c64884fd07d205ccaa88fe72a1232fc64d84e70e7a09bc4c988cc86970ff40148d5b09fa05cc6a983138bba26fa113c223172d07be9db82f281b700a406d834a83730cc453140db81b6088c17940db85e61f1ca6680db172e2ec40dc8ba516ea09741d08226837300a45d887c7242648341fa83b920b22f4427e91c5170e2dd412e90bd0136559412581b91089036e01487c724261b3c43b876b299a48341fa9059062613f41e7809b0dd203d420781ef19a6337cab5833107461b2c06d8cf683df03d431a802909fa1dac3e389050d6610442108425075209740f7442598b655ac19883a318f6036e06d957288431f1c05a90e9214643cc3c389dd04ba43bc87085a308a51046684956b151a34fc2d184491a721414a43440fa38a326c653956b06620e8c4828cbf2ae61acc06dc0db089208e432f431390ee1d5c67f8d47079e0c4c694882106620e8c4378a6319050f3e3e385f286bb08245e14313a34234a2179c02905e60c4c6ac8bcf0142349c61e83eb2ad10c4e179802906ba0f3c2f0831307d6399c97d8bd11a8e0f761d39346862700a4179835d079e17845dd83dd19620c4c6ad84fd0bda23548af920f1a610c4e1c08313054618ac07293a5032634c21eec5e1003e4bec6ad43cf98522d8c379928f237e1f0c61f8c1f0f021df41d383e720020e147fe43b387ce307a1aec02907ba17841ae83b707d60f3a1aec02906ba0e6c2f08ce90e3a457c46a85ed070313d403d435d80520ecc2f0838106b9103612e8c6c87bb00a46148b63180a48241f488932782222435983dd187e35fc2cf85a3186e0be461843dda4120fa49e086b3111a208c1038e07018a1e9461b407b8f8601ea1edc029281a2fd21e7c0251cce33fa1dbcce907e6356a1d9cbbb004a2e5a1cdcf611db50e06067941b28323b6c88785a309ea0dae1048d4c86bb32448a28cb085e70bcc014834ba0b21f1c15d42f3a7b600a482c834b05e617841ae8cff09fa17b446a915f241e337a1aec3f30e3a20bc411940d2342331c69483e1061d0d2e60283f717c6307c12e87c729fa3f7a187c3f70f8e4f7a180c5e107e6007c64842f3972e0fcc5e842e3987e13f45fa86bb0fd61b3c48242dfa7d609d403f92c2858b20348c1428b8eae5382138c7c7273d09560dd8f6e82231ea4907402980522b8c1118b1504aa2ce41458b05022248244468823040e03141f493c10d663c2c0ac9509111609c456781fd058a0b44591956b069e2d1c43e8ef90532047c3588083252d0b464118207018a0f8c1dd832b29290b3e3de876701350b161598b232ad655245a342b387763692145c25516720fa40148ae307fa567ca2b8b4e84e300a457183fd04aa2ce40fe917704462c541f495691646515c5a792092b3e542478593c1111a2c1439e81650d66208c1038b47018a177413788f909c109560148ae304462c543e3828a844f428c0f7c9f1215d044601493b715c503f61f4920481331a944934029805217845a68099167208cc113407ba50a1b8c3b38dc700f6044434f8724813300a42f08b4d0f9a46fc12a8b14805303f45a6802916720fac1198b15294a085c07286f31c0900a6014809907c207ba12ac7cd051507be1fb93f103de2cba07ec09904aa2c5415183fb01fa2ce41f594a5042e03943798e7284ab0fc404c82ad12c203f459c94a52412453c10b888d03230194075814881fb1f1c07e41499046064207ec14901320ab44b083f104aa2d3c07e86b3051609c459c915f19463c2c904950924fa) (ReplayFast.packedGroup 6 0x1134126865e817b138c27380ad8a86021624c80d9005901a6034845d0eda16dca008eff251252dc0aa83671ae64a5c04984e70dd2047c223849f097501a60c185670eda50040008069120602147a28f4f0f2a1e2c3cc8f471e963cf4332872f0eba248448f884f115a02b47988133017a3d048de8f38815b3d142b3818b0afe14dc7a084b908b653340378f38810b22845668163164101a63b681830a8a01a42c785ef11ae208c8b380ad02ae16342e88135010a139c3e083c907a61eb410386b3018a55b20c2d309278e0b72042c18302ae1db42c685330a62500427986ef0966061406c80e1005a02cc13b8084830b1744a6991f6826b13b4a6f813482af50043b691bd08c2118c2bd813509ca138c6dc87c1143e1e543c583d107aa055c24892eb073212cc02784d10cbe093424c4135a04e3d0c7ea8f750f2a1e2c3cc90212046389c7fc40ad80d2060c2a28185280235cc946857f0afa41bc27680ad0bae37e46de8deb1af61e5409a847b1be102b6946906f1ae61344039c32b0d0d01a60c18545030a1db400094010ace01a42c4858b0a6246f423084b300e614f47bb901f1fae40ac27284e3071e19cc787902d0ec21aac17386a9123101ce8de8183026a3d0c7988f3909ca138c1c78efb1e920b9c66d40698a8a50043b681831ae64a340348f0f203e3d1409a80ad0b0a05540db80731cca008408d84cd1db102b66f7808123ba02b42688e6502363b62034d28d280235cc0c585450eda00040c1856728be14f48bd81351e863bec1298f4100d219c495e88ab116e1d743b0872f0032132a129cdbd0102477405684d11c92046c76541858eda45dc4ac810b252e094c95b80750a86163c3ca878b0f3206122a2c4f909fa347c6b192e51aa20d6c5e3418589ce03948e38f432042408c7fc8185095d150e07086ef0eda52dc2c2811f09661134a62453d8bca16742d1909916c20fcc5ca42e585460b921e3c45d2a36533c1e384c28a6f412c1f583f1161d12e625c8adc8a434a5c3888dce8a3b01e48e6451786563a4a280d3c1184d135e9e08c248997542461242bf857e0fec19544c995be167457044b995c22b6c1658ad8896b17442c444b38d961b0c0274499893200b2236d3af08d90a4614881de895f44d42f744ad8f161e641b944ab87a6092ca5584a986560b52253d1330bee25bc88d41b5836a126403a44a3a982024a24fc69d0d46013a0c6c4610ede162a0b3c1670319127622495c2893340a406144918a621cec2c443b383620eca23fc25d07210f6e29585dd131d0ece0d5802c860316ec88c42e387462a12166c5e10fe21c72145cbd10b3e35b211fc85d07d20a6caad8dfa847b08f411f846e84cb05547884263aa8e50aa04dc74d013607be08f81ee84431e842d382630f4d00de35994c4802300dc5478010806f00dc1ff82e2806f00a401b82e30442099461e80a11a4e0fac203888d1046459cab582070f5a35ac06286b301e20aac94784490105088601b92fb04ca0b8c0148037051608841f5847e851709941718029006e1bcc94791bf0766287c203877501061dfc445915f051613d427e84f1187e039476a428b880e224c4449509194617bc78581590a7e30dc224856084cb088c01b42278f86549a110c4071116457c1108ca30bc213d410b80e50de613c2110cc3f2b3e2fd201bc01100520b8c1108cfd044e30f40508d2701d20fa4203888b111a54249e0915f10461d1435982111ad6062c2e18207040a03140ac85dd09be07cc27a8087006d089e11082e30052089c01480a11a4e0ff495b818b1a8a0a2c350422799fa35c46a2917701ca4adc0c583e9155202849048d2711162234a12839f0d422184411867304ca1d5c36892970d9e0bbc9e28205053a114a110c2e3044e4edc110831d2782542431f82cc85a3142403d42cd8dc60ab437a87c320821aac8e08fdf0cde0b3436a422785c600a4113831d080e22348b38301063a101c4498889111a208c9e086b32a1218fc39e8207040a03147b0815913a230fc6bf86b50b1e14fc61b80f110361124296811f143e020c02780010cc21cbc1a5422785c600a40fe82d1044e1262168c2d105c600440fe849085a30b8c168801084430c74203888b22be223441183db0bc20882180c30119fe009461f4301a3060c045fa4499aa12101c39e88931112455c7858cc702b235fc2c7853f092a32fa24bcc130e8a30da248c491044f0fa411344918052542478584070e7a05644498889092e35fc2c7853f0932124424a8d3e8933125467b44979a5255ac6b685c3092912460148407111a208c10380cb018e224c44488910fda222c4378f0b02b24f04a84863f0e7a13f435a8d7f0b1e14fc24a8a951a421d041a7815d06aa12441c94495864615821c9c42f072512461a586d30cca1c12168c491044e4f0420386b305a22232248d20907d222349e086b305a10c8e8f0852f1df20ff419143b7a4ee4612171c2e327b60eda243c317274111fe61f91c517e911e6435842688df103c21343b785c64bec6ac8a7305c60b8400880291ab613f41118c290bc2007c2f688d711c2208c36c8207040a1ad406380cb08de0eec6988d1307de0064198815d18be221c03283b688df17842f688d71046081c06286d90d660b842378d132ad646e46a98473a77a03c2237c5e10bda235c41182050db2)))) (q (q (ReplayFast.packedGroup 6 0x426a16ece47057f0afc143950a857f3f0413f8fd885231414259922483bf077c1488e9f051242ba146cfbd057e0a3413f90ba857f442414190a6837f06fc7248e5f03aa39920c7d351298d005e3af8016831320bc8af882322ce060646a8aca82af3a440e78e508267097460e410d893e130a085c5d105ba12d2070c2db0cae0b52060d1bd0f2a1df433e91cf0b1502be2dc911e808f011c93d4075891e120c7514017802e501ca0192cb002f500400b4021931646c470340178f8602bc00b876d0002008406080e1159218941dd85bb07b62b745948075021a2cdc59a818b0b3a0622070c0af002e05cc59b818f07960db456e818b166a168c29b40c1815e2cf400b84f703022cd2010c017015e0afc08580750266008203ac5bb00e9008600b82bf021616ec3128fbf015e0f8c0ab818b0362038492f80c101ca004c0c293a5184a309c2ce901f095e13940438020857f005c0c782e68217005c08581818b6e01d2085c0af021604ce27e84f91aa1042e00b810b015e517c3b6838f0f2a1e643c5800113460f8c15f83d50612163409985330026139c0c087c107a212b2184cd7306f10afe4d18ff9057e3dd41e083870046004c6e88bab03020c2215fc57f1ae613b2131c3e3231102bea009403002e02bc6fc89a30eda1ee43de83d307a20f8c6e3811f0966092c25582bf22b502be085801704c61e543cc878b0eda16dc2dd85b10b1e02bc09980e5004637446b98013148e060455e89f91c2104ce2dd85b113460f041bc83d509e61634099811f2a8636921eac46109c6287c3e0804f0496562a1bcc5bb0b62268c2bf837909e6369408f43c189da13c4230811f0966092c1958dc887331d3c34f87a681c30eec1f18085049203840bb83cd0951098e1cc8157002e02bca018075073218941ed8fbf1346062c0d8832b04c613d408684c91fd1098e1f183c124be547413193bf09650f0604284f101c2098a1ccc01728061db41cc852b031e1d441e58081239a206a1ccc01700ea0e6203cc3e707d22c3203ac76d134601d41b385051dfe07ac22e807924be02b21ccc0af12060e3e1958fe886f34a3490a42d98ea61272040c52b0b0a020495140af85b202bc173c5b1002e1d4429583db10361db41e582dda71e161216cc0af002e063e0fe85b10ea214ac40d926f2b8502bea008017015e268c1f1876d0f860c2c3dc827307a20f4c1f286db009e092c3a794ab29260ddc062839d02b2063a057c10b073602bc16bd20904fb101c13bc3e717f902be4468823040a056410380c50736042c00b876d13460f8c1958ff504c655143e08a1f07a20f4c1f284ab009e12b416d82d508c206343598249261213cc03c84d7015e0082131c6ef023e12cc9b3425387ce2e3a085c01700eb268c3b69177252e042c27386ef023e12cc3a792b7297a01d2121c44b01c213720fad54711ad07ce3e189588357352ca398d0e825b142427541218bd251ca08dc8d711c222541314017a806005a05ed56b1a1d01ce01680e11b55005e00b85b10a5607ac00b83cb0b6201cc12185b10a560de46c785dd07b20f542af925d0f821d3408f40738b620b5a034c1ab03620ecc8149578802f01a400b8073017a11742dd94b709721db477f818b021a13d4a8d83c70dd2047c0f2849f1eca12ea086c5e10bda006446a9107165102f603980690b76005c0ab818b0972500429b85e1017a167459b8b4b162613dc07e40bd967e55ac58f40738c4a01a200bc0690b76005a02ad21307fa559200bc0bd00e601a40e1818d002e52dc2c58587096614cc8188f83203a01540c38f4f03ea1dec3c29045206e14fc23b86671e45015607080552989005e05e818d00e601a40e1856708ba118c0868017206204b4719824d0ed212cc81d811b09a21354813901309f213f432090fd1f25046e770811b1e2a139401184dd204e4c2409082d91fa239ba08dc11b1fea39bc7e8832a825b061c04292af03e5005e0348073017a043422e8463031a070c2b38e03025a44bc126876904fa094c26884d5283e12cc2748a1f009e03d413b877b0cb64abc00b805106560f0463042778c6a197c73b82c7002e43bc86f90f90a763e4a129c18d08c604b489787690966380c22e825309ba1394a0f4253a61247da096c093010904360c680e1021a1da42598135206201547708f152026137408d84e31fea39bc820812d008e0124a7d90371e9e3f2c7ef866305064cba09ac4b301c2139427484dd143e1134027410d81c212d42c481350a621134259804f09be138c50f40bd80e601a40d881ab017a0ecc042810d259502f63b68069035e01cc0d881ab01c23b84a0087b9002602f4a598f1480e701a40398156849b07fca6041578eda162c0c6876d0b1214c425985d5096a38cc2318157010a025427284a324be137a0abc76d031a038402a8135896a1624270853109650156025805503e501ce03481af00e611741b38505296e04d41d980d903d602b62e8824c80e701a40d781b1035601cc05694ff026a025492f8187255e055a126c4eb1c02047a0abc1fb0f020cac2c28e930ba2139c23687c107920b5209ad401002502b605684f280e701a40d781b10b0201cc057804928020384009832b280a379416c84cf0bad01ce0d781b1035601cc1d9808501b2139404a851680e75004070801300e504ce377811f0966) (ReplayFast.packedGroup 6 0x99c1c5872f10aa0a7c1a5420d8bbe0f9c1d384d083d3168c89c412f8a3e037c3648d970c0903deac193c32ac255d2028c0a303d210f2021c5f120ae1a2c78e93791cfd009e2458027020a0ba2013c0f71a2a30ac144831101be33ac1f882e901ca04bc01386b3209a20d489f84351aaa4f3c3a2816d125224bc8af88bf0a92152c2e685270b1e08646ac818b0eda12d2013c0f70086357468a8289062233ac63782e901ca04bc0958c2b07e208343d68929126221843f6823f1aaa009c36782ef05da1bfc1e2828727ad009e07b8d1505120ba4097812b00860c446758c6f01ca0834615823f1aaa1d149dd84eb00a241349de8e1f004d014663782c9058215ac0288e710f1a0a02160cc6f08ba135c6ac423f81be177441a91e109b60b04297844b047d0ba607b82891a2a0ba435988352ad63552174c0f7051231bc10687ad1266455428584ed09e21a04306823d906a3be4259406b87e20a6c35d918320ba03241a68929126220bc431887d10be084493982e90da20cd419994bf00d61b4c11e45218bba47bc93184da89af0fc468a8a2d1a660cc412e84a3834254dc37643478662097445e81a12a6d03de3808a2d01ed090e2f1819187d64824445888d22be085c0c8821481ef03dc60a83eb0806222c1218c9d062222348b3882322be1eac3d682050d66142c41a8d230c1e14fc5d38c5d19aa342c9dd85d304ba16ec7eb424381ee30541f58043058a34aa11fc50b279216b409d40f7945a128c188840b111a208c8d093a7068e128c205888d22ce4f3c44580df06224adc2ac818b047e06a48bb80f701ca4f0c359824318fa33e40048d40847f4f3c5e585dd047d128e1a3822300860c921a3c28906221b841448043080e22348b393cf1046222c43080df055a046428184a30f5a1eac10382050d6a1ae43a0803902ba0d3c43e80bb01a61ff4214841110a609a436982ed01da0d1a251cd6f06a34eb441a4347987217741a387ac8513010c2e783248507135c8bb404380860c6466a9521063e327414d8d1507d231745168d0b125609749fc404380860c6462a831f188e31bc1f48a2d0bfa1512021c319063e010c1448cb319d630ac11d829b07e20a0c3e18a2d0c210a0e359947b27c1010e28f831f256e0a3c290828300864d3c30187c300a10a263e1828907560c7c18c861104760d446498ca90946175c5c446118a3e0c7c301861120c90a261d58319274e100c446916727590a061408e7b210e0a24829461580ea185230fd2130efa4a5a2acc12f22ed0a3e095917685071c2c38c921285030a04141828f1d0d0a0686282811d7d122e190855880eb122c03a8484891711f4244848b1d4d184637186108c2f3d1479881cd1c9118567528eb286a30d445fb43698cca1cbc1b48d828c272fdc1a88c148c231f0c39287850f71174e2e98c1487eb3a5c93d40ef820e0294183406780ce0fd4077436986d21d72307cd2319aa0fa44f3458d87661632306cd5528e63452305c07f03f11826054944a800b001483846078a460502301ce13290117f662e833118c917ce192813e8be343549bd90568baf0fa41cf8a3d08023314446882328e60bec660435184762f9215bc44b09b5099615b8351056908760fe8105043a142c2eb826509d908fe285832309b5048e4d1812282d7051c0b5800a8407208c11f82028bd34c0493945cf820e173a2f3c34f1bf5174e68588bd1a4d173e37987b68b670a6c9049467056d16962ca8d048843198421044a3992632a40c984a2815702ac05185a486070f5c19f83028b5f08ec63245ad820200b2055cdd3043e0f4c0d481ad0156018c9e445a5843e04140d481ad00c604e22c5c2a729a1161e44685568b072f941d28c208b030274016457f823e1f022bec3bb00bf02a402f457b82e205dc01641e18a1e07822b6c18b2a1d0d56198815d0e820d543a1885507220a7c21742ff905a22f2152c11305fd08be15293c8845b08b4117887c8ad31f14909455d83763e822acc7c70691155e1f489828aab1d1446045539c2a404a2a8c7dd0875153e1f4839f06621516794892a8a8722f45e8453d88c2013a241cfe91fd6120c7f14485a24644f42428eb48a6f051c21c45318f8a501a28bc3a52ae913be34f804e89570e9c7c584aa89cb144c2f344e3832e065460c41d9832e0e8c0ec44e18ea2372a03dc51300f5135e07282ec89ab0f94a2b447f917a32821e6c3ed08fd0af615e83cc89a3166438b447f875211fa044c19701110fd61fa8804899f0fc489b44cd89ee17ba1eed2a90619073e1f583dc838f17841f581cf0bd61c5c0e3904a83b70f9c4f3408981120ea40ed44cb8bc2007a25dd1af2305075654985ee839f0754555942b1042073c88341d5840a2aac0ea942a89730fb49f444af83165682255c3a904d5071e0e38d7880130e9400442f58b5e0bd2066c4fd01990d6e1d6835a864707f4191435f8f860d7a0f5c5b703d5126e00b801084db126c13642738f8609ca187c3df061d12a608c801689470e7c6a1449d87d64c5a24cc1c318b112461f483eb1811123e22e850f09d911de28784ee888f0f8c9f2441b874a2d4a1eac9a30e9e013a0dac1b52a310f06a398ad8815f0ecc05741b5883648a20d9c21d036606d21c7d4c52b850de615280c2812747fc0d9809286133a44869828521350b9e86990eb050e)) (q (ReplayFast.packedGroup 6 0x154562849b0bbe44b401088d71642208c068d167040e0e2c3d6405583de01e401580d10936177c00b8b9f20b22ea427e85ed11ae459c1fe87c710ee2dac9918b9d04ba0b3c3d590a3217a03d439e845500aa14143d3803103bd034601581ef01a2049624d912d11b2207c46b8823241a21dc3b584b30b32177c0108205040e031404984990112341a068c02b03de01e424d912d11b6202c8bb80e50bbe4edc68b84fd024a0ae40628d0f25b6019e0108d10805707bc03c820b00562b1457d8b1d05361d7c3e380291636484c89683ed0d9e235446b885510c2208c19b820701920344033402b83de01e49db826f0bca00ac89688d71046459ca068879040e1eb464c838b818a1acc049402b80561d7c64b91c51a2d09be5628ba9238a2df20f7c3fd1ba609bc07981ee84df07bc53481ef00f24edc1948625299a0eec8bb80e50022177c7e68fe1071609741428b291d063282127c4fd22a507be380801c83670ff402e89a303661d3c08f41bd83fa363c0f7410989fa1b642f686b311ae29aca62401d861e0072049c32301e100de10387ad018a00da00ec079003a4edc95b801707fa548c0de814f07c607f48bb8e9706560cf413785e51bda3fd42568fe8803b17949db8329003a01e47fa83fd2a464adc8bb89bf037a3a5c2e885dd067a053c9358ded1fd2264c3c1878b0b961cec3cc86e90dde13a4273810921ca0dd200ed17707fa159c02e89a30eda024ca66811f09d2139c000844d049e3f347f28fe71fc63ed4339806f08b611a400e438b95da310c00f8c7085ef0bdc6a843698b22165c6a5420f9aae083c6ad42f58a0a0bd43d9434d89f2506203cc70100f10ba629182e8866b037c364948b0c090cce22388d685d302a4a6c42c18582146419982e9172d0cce2cc85a319e10b061608b9704120ba62cb8b92858316642d1820919e105d678c817502aa206a0d9c1050a1613b423084b303650a2e064806685134ccc1e642298b3a13320d9c0df020a142ca5e81b2843f1464104421d87d20874a848f0b240614fc5c2959f179908761f4802124061664145959f197d07be1fe85dd043906d61dd836e835b147c42d41a9820a21b410f81a9035a142c27680dd09e207849ac406785d60bbc1158066835f235c2d4416fa2ce07b2079d17707fa0eec114809701e652bc159874b03dd01e60da816f00f206bc24d85df05122c2c1f4920301fa165c2c884f5163e0824590428989fa0a2490383e719950a2627e83e9240d06be0da816f00f206bc57d8779161506be0b781b500f206bc133d1c5190d06be27e83e9240e189400840798dea0eec0d7826700f2101c44683e307fe0cac9f242678936177c37a83ff04a713f410dc6d90bda1acc46b832b293107a61f38e66835f094c0d781e915f106be37a83ff0652094c27e81af0022177c903801f07ce32220d7c3bb035e1db402e821b0d9e1c0c644425383fa0fa420388931112567ca84873d0c4a00442ef8c731cce17ac581858f02f612520f9c625047d05be0b781b503e64edc66b41f383e6126c0488ce307ce177c90192052782165c2c884f50d6633d49128cfa83e74edc58c8c9522ae0f9c671416f83e6126c0b782530bbe0fa49db92072782480c27a84f90d66164468f92251a4905be0f981b5077605bc1338b3307c60ffc1958af727ca161a133c1b5012207ca114c3fd04520b3a0b7c1b503e60eec1f1849b055a070c0b74091812208a61598177045105be904888d10460fa42ef92030b2254249e0863f1126222c7858e0b040e0cbc06580c710fa0a7c35e88f511f621fc40a88830a5205ba0f9c26703e6094e9db8b2683e7099c1f481b503e6101c44988890c4a00446398253169507ce0da83bb07d202440f987c300220e642ef858f2405099e0da93b707d207f4904888d1126208c444940d2a123c2c39e81590c4a00446fe8c730b1e125466142538646240211fc5df002106d613381b5047e2b0c1f492092b3e224c56083fd1112126c00b8c7306262b3211fc267036a13f411f828916f6126c12992068513094cacf423f87d213f411f9207093508fe1f484fd0bca08fc903802a850f0c8c9da423f87d207f43bc92092a12363c4498b85111235fc0e8c53f1e1506d613381b503a207a457c849b041a2c320f4c0792b3d074637a83ff03fa0fa4904959f2a124f0444688930d722224896801109360ca43b689591b1e2bf4a668b03074e167c11f85ef0f321e5c37e90ea836b099c27e81b50936177c2cc8dd91bae235c4119177040a03940e8880e836b06d413384fd019a1bd41ff832903fa17948bb817301ca323c6c7802b0bbe16644078fe9011616fc64641b584ce13f437a83ff07d24824a8492071122224c008849b0fda222419481e900ba1b3c38280110eda0ff4a66868b2a4600040da836885031d4472d4267a76e099c5698b9b176a48241f6888d1126459c4448281240e31cc27a84f9179a07b45e342819736482444588610bca00ac24d805d17161b3c25c8b7884cf4edc1338b3319c648248ac889319562224896849a84cf4edc1ff85e507ce0834015849b0652533402e89590eda1b3c1338b1922ae3252133d14d111621841f383a72786398431f820d0936223411f879904ce2c2425c8af684cf083424d85e5005607f48ac8c4904ba363c84d859f198508fe84990db0a06) (q (ReplayFast.packedGroup 6 0x314056442d925224cc8af9155042a15b410242af803a024421380170bc20fcc57f8b290536460c029892914160abc59a42ef8b76143c1774427884e142c4d18bdd29d6306412e842d0b763f5427b82ef184910b65ae8fdf1bc60ea46c78fcf184e1e642cf8fd6884f005c56e91c517dd10362f08459167909de1f885e1209650bc2f5806501d6235c8b3827687332a0c1c0cdcd03210cde1f8836701ca267c10b429388ba02a41b384bd020203ec19b4277a3060522122d59f17e5066628593f2824b45645fc4091803202440928199199a0ef4122827704fb0c6c1384277803a00645fd85e11616335c27e85ed04ee23548af88bd199509de00c8199199a1d7c669419d81be18220ccc019003a2fec1f585e1143202440e194a5229e085c0cc888d16da208c0b9419980320074aa78bfa824b007400c8bfb0bc202446438125199a0ef40cc8b0b0862335c0299183199e24cc02f91552251066600c819919a604946668c87003a2fec2f08091003e335ca0d8efd0b2e1cf4ad38cce83330064092875f1999049600c8c87003a2fec2f08a190122070c1f5959f19ae0e6cac18b0b22be147c8a78217024a334c9498cd102e6082441181af199d049600e801917f60facac1915f229e062c09283cb19a1049600e801905262fea073c69b0f2e15da042c59d04a501e62fa80a902b212bc0fc4019861e0062031c4fd00f1006600e8091024a018c07383eb0bc2070c1498019143a52948a7821704ee05ca00cc091003a049403180e7052600640cc83eb0bc20eeca52914f042e22f40c580e519ee3c640bd85c30ea2233404281f68333024400e812500c6039c14983eb0bc2070ca52914f042e062c0cc819d0796289421c827790462234aa74019893609dc1af827d19ba06841c0801884fb4a4c24d427789360fac2f0827719c6399c586427787d60746a5288bc81cf018c073811914420ab40e88ce702f61d441ed92a119d2339466c85970361074608c8a21055a07446748591036233620e8c11914420ab41dd85bb13461db466c81b10b3a3394a37811f2a8906c61f785e10bd6412ca1788d7033a208c0a480b9040d039e031849b04ee06c41af87c301ce339a0d8c063093609dc5878ced09fa006466c406397fe018c1af87c305be09f4601406397fe0eec0318c0317fa33841f393c308121acc446883522f9018e5ff827d0eda2ff41f3806319c207449e2406397fa005c7df83bb073206c4031822f19c20ecc1248a2287332ff42dd83bb28aa46f46708fa481cf2ffc26a859101cd09de0d08cd8824b0074048873104ee04942f083990f860b7c2068cf719ba068424e83a518a110369498cdf077640141d28c52873304941f58399052604921cccc8f2b3e33ea1b6c3bb0eda51543d184b509be136472c8eb8824b04943988ce6824b322c2f0836d024a1f0c16f8ce918e60e2e46a915f117a3362092cc8b024a33b42c785910b3a31a46748ce509ea268c177436d8bc22c3c00f8ced0f860b7c1c5801084ef2ffc5f4836d04ee300ca6d835f047230248c1959f12620f0c2ee885f04c909de5f4827718121f0c16f827d980a31cc470889504f90db65f48bff15ae0db43e182df00220e641af8c028733177c1c5c59128350db6604827784ee567a0b5c3eb0bc2235446b915f104605aa19bc44500590bbe05483c682d7453c10b816b04090b7e1dd827304ce36e4160c6db07a905ae0b5820684cf16ec6dd4253a30607be27b9394837b392c84e41b3842e05ce03285370409021604e808481cf532c2bc409181222e3400e8bfb01ce334c2cc91691995039e3af8091199a02445c6801d038e2fea048c30f012200745ab8b9107d61784073897d294a453c10b806516d23c2ca848b8f028e10b428b40e7a4062e42048c01d0122039c5ff8bfd041a500c6024091803a0244073c0e70b32168c2cf81c719d233941b68ce6824b1fa4092409197fe05cc60185dd01222f5c8db888d1126442c4448c05058237f2048cbff0122126c1068bfc82e730242cf887902e6301427a81b309ee268c60085b706ce0f1c0958fe883672b5c27e8c08824b33b48c18c8a81cf17842f588e1112a45a466c91b7189502465ff8ad7181203345f440798342006202ac6b3106900ae27b8c00803b00740d4801d005601e402a8ccd04de01e4015801d00aa33345858c87281a20ac49a918320b2335a02aca6907762c3c02a849b0122177c1298cec80ab2c3c64591c5276e33b200ec07900564edc00e80552446333202ad22319da015464580e7037a339a073cb9110f206cc67440559722460c4999155037a381c673401d805600745c68b0b276e335c02a812504cd01569db802b00f22e4402a80110b322c3c67684fd0bde236c405917701ca2aec6264055961e33b427e801700ba322c367870280571c040f7807900560154073826f1639039e02a802b03de01e424d93b701ce09be1f087c72761039e68b85df09fa17b446b9167104623544308a370db2081410387ab0d6a1acc35c8039018a031c0498d110a4e22040af873f10d6131c213842b0da6039c0efc26905d901560f7807900aa2c7457d829b03be2c9c8bb8b1b01ca0fb48c1892910c20bbc36787c70fd5077e02a81ef00f22c743e78ae916360b7c0874055805601e40f793b7081a325c68b84fd1b62454a015c1ef0056) (ReplayFast.packedGroup 6 0x2e041f594a5117a2dfa154cb55238a173c55e40f99b9a47142e78ac8815b0c3c0a080f9068a023c13581c7015a32c42cc9169194102b68c18c69126613d4444912d015a17aa07cc345011e06cc187814104d603e45fa8bef041a2fb2135c5df0b9e00420a0c3452802023a07cd18318d2014c49984f51112262c8968423186d035e1f583ef1755030e15480f901ae030a07fc0ff06050126024933682730504269813883db0c4415183e3288506ce1a28223011d03762ee810101f6037415b802c811f0c3c047410f9876460c5f940f19f063dc420b8f6e811f00cc00e8091011e03c40f6810f0f86159c0dd8f830342261c0d9410f81e200740f6808f0066177c04887c316b60abc5b0875104d6163c2cb8b5f0d4a1e74991810f16a509ae1f4826a855f0fa42ef859104d7106c38b41ed812203c400e8b5d011e00cc2b385e503da163c2cb8ded176e1a943a88b5d0f862eac15784e10f3a0684418839d0eae21cc1358b6e83db0fc482581a1175503c604780330122007489688e1112a48242b387c30376138c7c1408f8066024400e808f01e20a4c0f642df979a087c5e3429387d2177c93e85912412529444692e7052608520f6c3e90bbe0b7c904920301fa22342cb84f522ce07b45af42df87d2177c6bb8b6081e3159c2f28b5d177e26241f98ac904ee165c6f6821f176d023e4e78599099e44b461688d711b621e441191671162309c10387ad018a1acc0788bdd086a110461284f7011e1a3424942af96ba22f45d542939046140c0b94033861e00ca0c6c18d0d4d00f608080fb00790996285831b01be050c117824d81461602122c159050108de28585dd046e04a46c7824d086a040406e9226841f0a6c1db9182836717841f492092b0622345b6915f104606cc8a741358bc250bc82585eb236205ca019c033026a004404cc7c30a3e544c37192851b8e040427587670132083a10ec82322ce081c53f87ac841f01b439241818a3e037c18f81758c120cd209ad403006504ce5f9859d17e104963e182de80d316e4149403381220074019801100d2356c61f85e107d2071c5e883bb024a331c90493c116da1acc41a8d6c824b17841f4829b24123b3c4468b6d047221746b685dd04c901a601980110122007403483f1024a49f42c7813307763c2c20381591116457c924914e8267178408c8133055a071c4cd819082670fc4203888b22be453c2f08217111a208c10e8539038e266c0b9412587e2004408c8a7304ee163c28580ad0776049465880df045e04cc6a994db12021d440ba883523ca0b2491a413380220fc408c8a7304ee163c28580ad0776049465880df0bc216746a6949b015210b43d587ad0e7a1acc2c592d5010617443d1947d093d04962f0801100a6460c6a680a9085902b62f28bbb1bda168c1b54069802230a41f48f0b2412567ca8493c111262fd4359850b111220d45f193bb186e307c29f816504520e9412e8b6318620eec2e490a8807b028c0164033803a024401e80ad00d2268c0198fbf0b760f6c2f083e92412328c44584f522be085c8a780e5031613c42768463055e17848a28b6d169500ce01985e107d2480c9048aab16da2f32034c0ad024a04d42858c3b03022d9c7df83bb0b760a4c03483e917f2101c9e08ecf111a1acc11c930910ba04cc26e418187d2279c1d88be6824b005c0928ae682670314a9940ad985a0fc42f080ad0266085c0728367033204d42858d511aae13b42ce802108c22efcac98fbf07760f1a099c82f22be208c8b38181041d02b600b840d196900f6048801d015a268c01e81331f7e16ec1228069093509161f985e1066e0fa4651840709ea13dc445915f042e453c072818b09e213b42318245055f03743b6811f096a3802122cdcd160104ce01e85e1066e00cc09984a9055e0912175c4f719450abe2f08b6d241104ce1f4803d0bc20cdc09983f3048b328c27b83988267480c2cf859d2b3e2e0a01ec03d07b616ec7df83e902660a4c0349209111a224c8b38889055e08a412242afa3062fc2099c3e9002e0ca47f48f0b2b3e542429f8bf2807b0fa43b68033055e126c06f850b000204cc27b82eb0a0230bc359803d03d50bae24d850b01be0f8c01983e906da4824a8493c111161cf435986f910c252f482684df05d6174414c81eb030904ce3b6800107d253ac7ea836d02662f821b6c673045654249e086b90e7e1ad41a542af80660fa4904888d1046459c1578e0704890abe8c18b54815b00740488427015a0aba149c50b052504d63a8852b0b6217742ad8435046d02b61f889a30eda00cc0568fbf077616ec17783c700d204d4697837d195d04d62ce8d2d06fa32b2034c9a30b760eec7df80330a160f8c09a86ef0dd2047c1ea84b3049652bc034836c826b037c117850b0f6e4144275802d08c204d21bec3f10bc20a6c8c18929085a457c43e9339042a0df41c4838d21590f1e3b6850b1346412ca17818b01ca063425a85890f6e066485883d50baa047c06e87a31b6a54f2056c0ad00671db44d187510a5616c40198d8f119a020416c8dc3009d02b62858119134610e406f83c714da09dca2f81eb08ba02b21e3c9a30232142c2f0802113122dbca758277175609742c7945f1f9a0d9c09583c6887310f45368439195d10f62f0802113122e0421cc2770d76517c82e81eb08ba))))) (q (q (q (ReplayFast.packedGroup 6 0x356c1b38d5082e700640d5882b126a05cc1b39183195905ce0b98cb0835706aca3983671a2503de08c801901c603dc5368d5704ee339a07bc5e10bd6235c8b38823003251cc07b409baa26026a056c39f0159026e145809a809b0cc4026428baa9e2234651882309ea081c06285cf0be5096e0548325027907fe1fd91f5061a1d5c12d88108137544c08c8045013607fc2e7850b09e21b3cab58bf31806482414d83e9111622347858861040605a40ae828a83ff006460885910b3a304c1b38c0e813701140ff809b1bfa17bcab58c3b186e13dc1b38c2e83ff006460b8beb0b9e07ce3bc809082f302a430340f79a2e460c64b40e3981a55ac613409b91ae2384411889528e611c45f04045808a025e0fe8ef907fa026c1fe8097017f05e42258f88809b0e7c07b4045835207cc1578223056201146578c8f0f8e53346528fdf04ba3112022c1a9055e088c00e82b103fe0ff4067941b003e163c15b83bd0f8e47fc8b58ee1017e038c026804503f50ade9db8d5683ff2c0c59b81ff16590ac63128223055e06a400885df05622c0c64783e91cce4edc66142b18bbe0ac400f9159276e33ea158cb1307d24edcacf8b4a855f1894111801d0352089e00882138a2a31ca0ffc331165a45dc07287c7273e484caaf86cf1e662c4a0e8cb2723062bea0d6c23b2a6505ee2c8900c82e7460c6ad40858bbe0212053c0dd09e100ee0ff88fc803305cc1a280a70066159c00e801900760c3c0d681d10b22084c1a280a7006607442cb830f003200ec0b985df003a00340bd875129b608e411383e9240a16cc1b182ae844f4a846124213984e0fa4acf8099187507460d6830f068a029c00c803b02e600cc2ef8567003a17ac46b88e122ce22549049183013230b20d6c345014e00cc00c801d0bbe00340b9803b061e06b42f588e1112a4824a0d8adc835b16443988c2722b22b8201dc173068a029c01985df003a0064006830f17de00ec5f9817b0ea20d7c5fc80fd09ee3e445f8403b82e60d14053801d061e2fbc00c83e9007600ca0b9c1ad056e07441a280a7006616442cb8019001a0eec2ef873107e2070c15487ab23061cf40b98d4b044e355a0e8c2b7035a0d1405380190066177c2b385eb11c2225415892090132084a0b9d209232205ca0d6c345014e00641f88033001a0adc17287310b22159c0d681d119490b961f885df209617ac0d088e11c1e328215bd52900190ac61f885df0bd6412c47081a1112a482473a42afa412519ca9942a9925224cc8af9155055105ce1f585e12b0605cc88342a9842a05ce8af8217045a05ca109c8d511ae457c8b391831a6a22f46ad40a7801a1cc405341b395fe15bc65a41ad995e1644658416b9876164461f40a7814e06b40b582230b9e2b520d8c47f196105ae0d680a705c20d1400681c3036205ac2e781b283db208c8b394f9040906ce2c78b030b2216741dd802903da2c020b5c3eb0bc217ac523904b11ae208c281816b02e506c60d680a7001a06c42c781b322ba32bc1dd85910b3a32c40f68cac83672c0c57f85910ebe00a20d8c1ad014e173c4a281b115f906b697d8223036606b405385cf15ce2b848c18933111237f411486f30052551456f41ad855206cc2f085eb11ae459c411800d040e081406281590f561eb439e86b304260eec0d68374842706cc2f085eb11ae208c8b3927d0f561cf410281590552029c00683bb04260dd459b85410f86154a155c3bb134616ec3b694690de21bac05283d52a7a1e8a154c1b3014e17842f588d71046459c3d6927d040e0ac48c188d5001a173c59e83bb07be382ca4f8b32836706cc05382230552173c57042a9801a0eec2c885cf0b1e13240f6802883674bec05385cf27b600341dd81b31b9a2cdc2c89401005106ce2c78b4b0b22167401481ed1689029e053839b055217840d985eb11aa457c08c9401002222f49ed8ca08553029c2f0941b0367029c0d9811907365004008859127b632ba0d9c0a727b61784a0c839b07f6515c27e8119055e355a053c119014e0aa2086c75f17e9029ea06882b126a046415b82130366163c111800d238a370408786b30b2216741558011186a268c7df80a70a0a117408642b782320aa41118dc1238a4bec6168f5907ce455a157c59104190aa611181b30b1e00341dd8bf30266164400881ed93461db40f6946883674f6c0d9941b0bbe0836a00801083db51bc05241b384462fbc00683bb17aa2fb41d28dd7200a1f0c5fc40a7814e02541b340d785f60042056c1a1093900360568345011e4f341a2808f015a47441a2808f015a003424d85df01fe06cc0f680d7041a2eac5648063177d08361cd81d1158d07b65b38b5d157a07a45ad40ff868a023c05680ff01c30feca5883e3062203846f282e481ff06cc1a2808f015a003424d80170b3206ec07f81951f063ddc3bf928e81ff166489688d911c2207c44a80ff18322b740448bdc81ff102c8a683b117b503861f182a30622037c06181ed05b6038407f802c828306ec7c140f996c6165c5af40ad815a0d1497d808e815b06cc18780ad01f22d9c5df83eb2b06457c8a78bb50a86062c2f0876d079600045e68b6d070e50aa07cc0ad061e050407c81c71ab616648b48d3481f306cc1878141015a30b461f820d184502b618781b3068a023c056814105520d1404780f9170e) (ReplayFast.packedGroup 6 0x2c6a087c0130ebe043c0118226821f008c087812882d743fc88685411ebd04b69be8f1d03f504a600c80110bbe31cc46b916728360742011c0130862008a087c75f0025008e009875f004501e6ac38bde8047043c03c80230026011400c956b0bc203dc0948d5f00a635b2094c5971ac6460c494915f117a34da087c0790046004c022816b0f8e4e7c18a810f0b222f849c68c02821f2f8c9c68c0480f3004c3af8019008a004c011810f0bc2163c0e183bd0f8e4e7c18a809107e201e4110873d28121eac81d82a90d761644694410f982216443af8c128047004c3af8022810b17846bc85ea8047004c2188023021e021208bc5e12249043e2f08013077a1f1c2f581f520090216011801300321f1c9cf831501220fc41fb83bd023253f4802904b1fbe08ac1c182771a19008e0098045003203dc0428fb1004624bc45f810f0b9a177c61b84970a8d043e1298c3f042630ea042cc131822305c0428c0e81ef0ef402f85c9015221a40fc814f038102de2ef85e11851026e1098d5680fb084c65b40718b761174a5b82ee80d730ec1098c16804700648c187ab021e1d1460b401380d603dc04d80450032142409481730026177417d86e3025a01f4011940f022e1e9470082010d7e02dc6ee40238dc604b403e85dd007614248df928f012a1a14225846509b613642e089c30d7e1c4a009c01901ca1f0c97d80130046503c11f818700e105ce28480e3041205ca094c09900d501c67708f4f02da0872035c0f70136011400c806b196a30b468b85e12ad6355c0d58b3d283213d427c81a480d703dc04d80e5008a01ac03885e104b604a457f81b307e62354645915f280206c2094c24f18d2014c27a812884b7011404d80f700d606ae2ee803b01b901c6022809b01ee01ac0728bef049e460c56e893300e206ac44484cd184901ae00c80e300d6325cab58cae80d70394127806b020e2c74ab58b3680d708fcab58a6d00d6339a11fc5e11a2202440c4931081bb142c06e421d966e033c6574203812251cc67341a584123542038c50b01f6040406e80710882170429791c881ef03dc2f082b1013503de07b8045003209ac0d28beb15aa2fa41f492091e1622340b6821d17e60abc17d823e834b03dc022826b0032069416b888d104650341e0825a834b080c0d28ad884d7011400c82b517d609ac5fc82b7043a223215bc2b5056d08764119473043a2fca135c04501ee0ad456a801917d613f415b888d1126208c44494730bda09ac5f942b7808a00645f58ff717d909ae17d826a856b4bec07b804500320adc8ab82b4856f011407b801907ce0adc101c1a504050ade00c8c0a856b080c56c40f7813603dc2f082b181ca459207bc09901ed04ceab58c0281ef026c0228019020e03dc5f58be907d23c2c0b6850b17e6177401d80dc81ef041c07b850b020e0114099888d1046459c1039473018a460c1b88c3a82673fdc9048bfc81ef011400c80f7182d0266a0180988137544c04d412984122cd204dc129008a026c00c813317de2bfc64b8cb50bc213f42f688d511ae457c4119473195e0bec0d841338252026c09985e10562506c00f941909ea13e46a88367002216441048d568563178400c8b3d163a31a427a84f7166a55ac1048b36826704a4022809b185a471456e41298252026ca89839b008a00640d28bf917d613f415785df00220bec1b38bf302660482157c39b17f2399c1f38bec834b0e6c067940d22ae1c6c41383c307ce217c15a9061181504a6a89809b034a2c2400c8afb02520fac6518f0b09ea13dc0b68b0104122c0a0d2c1c3013604a415783eb0bc2328c93e8f0b080e13d40b4815d11162234278915f10461bcc8a78217040e4c9403280c90f6208b4000800b001e15c42a781a4855f00646e68b268253026c094425b843a2b82101cae71f2e0e7c56d4129808a006456c8ad515b601361f3804c813704a404d41af86623a0445e4173984a0bec10e81af185104a628986e309e1026e094809b02e6096c101828b846e356a12dc1730252026c12d850b046e13c46588597051632b212dc09b0a16096a002c0eb000905ce0b985e10bd6235c411809b0bba081c062850b227e380485886cc851702a422085c105f21c246ef42038b2e087c6a841738252026c0228173035708dc6148597043e30920b9c045025230b45f7809b046e30a425d8dfc8253026c0b982b1025206ac11b8cc68357165c10f8cbc8253026c0b9828b0b9e0ac400c81ab0a1604a42788cff1a5248244468203018a14820d5c58f00320abc51e850b09e206ac2cb8d3c8563173c145817301360ac415b82eb043e08dc65c42b78bc2163c08c85970a1613c415b81ab815211040d542b7991a28140c842b19b9a0a2a157c597043e347a145c1730136011400c85cf0516305c5fc84911812101c785888d0bce5422145c0450bba142c12d8be92412087c4468bf12216165c5fa425b89e21484062919d040d07ce6078597182505ce93e817283570be471484c482e7173c04d804502e6124490185df05f630fa0b9c5cf013601140b988e1097622549048be882e701146fe85ef09ee04a410f8c3081ef07cc5f5409baa26173c04d804501ee05cc6ab8caf233a32bc0228c270bc2096c6a98207018a06aa12dcd5706ce014c6a541ab8a16165c12d8d4a82e703dc2ce859102e6)) (q (ReplayFast.packedGroup 6 0x4d443a885710ce0a6417680e502a505d65c58b9b10522ed20b9c71d01d20fc42f44147868a08e49de8327026504d61d081b882670d64102412181220fb403c802b174606842c887330af103e607b80f8822f16640ec40f7874203da07cc8b516e503ae03680ea81ef0fc41a340eb8e4e1cac36d84ee81bb159c2f28ded177200ac2938554814f148401d80a6817b1dac3dd4069801601a45c240ab80162d5c1f482130bbe159c0058b61030e17ac10f80f880d3002c0c385a9043e2e0a015c079003a2d62005c01304fa000a002c5dd06360f841de841907a206ac1e980df05aa099400a846c8007004c9e6800300561784009801f023202ac0228173001601a400285ed0bd6019405780bd2ad616440198d12817b0fc402280690a16037c6a980bd105e20cc418882322ce219c4398205040e1eac3d680390e7a1acc37c913f209a162c2e88443010634bc0d080dd05da039407584f106aa047ca3e8d1081bb097463540bd917a34ba057c0912ad6339a032cd570b22356a005c01302e602ac001802b0bc2007c08c80050bda17ac1b4800b006613dc05e8d4a800b178446a88d722be208c1018205040e0fc401c822d042a001410b400b9aae16746a8400380560fac2f0801f023252948a7821700ca3c2c2038147111622341168823032205241038003001501a60578068816f0fac2cb85a9023604d2020c0912ad633ea015c01300560c7c18881a901ba30b40558c270082159c0388033184a303427b859d0241010606e81a90156309c009802b063e30b41888045016e30a42c880df0a16010427b8c25042630341dd811703c10106613801317ba2ffc0208c0d077630649dd825d217a42e42e4879513320a3206ec1a9002600ac188831f015604cc1f48407111a22444498851111203742b3807100663f1c07b956b0452305a07bd1671046304461d8be1183a551ca73868d0659037609983e9080e224c444888d1e16056406e80f727825424359873d02ea13dc0c080130a1601146398dfd182230bc2c783e3077652f405481f7037a382a0bacc3f18e630ea07bc13307d2101c4488851111a3c2c0b68c3b13922f849e095090dfa1ad403040dd880e224c444888d240a17bc2ef81ed186d02ae039801280c3551c1a7835710aa0a5414b829d00c2097c229407381be142c2ee88350076380436180dd010613c4377811f047a0f6492e402b80264f3400980ab005601cc613801301c600cc1dd833318e501ce00980ab0056037c6f292db106a363c61280f70d6630a405b8c2d0f5a165c0f7402b8a16004c055802b02ea05ec2ef8033026601cc03882f282f7004c099817b241222345b68199182105ee1f48013068a48249e0888d0d6651649de904c82eb004c01581750a1602ac0bd85df00663f1c09980732ad6167460b8c1309ee16ec871407387d2142c0558045186e03543b693c11c661acc039417b826603f40bd920909ee2db4617417b987630d42ce817a826704cc04841758a16037c0ba402b8026037c6f280ab25b620d46c780f70d6600ac2ef831d278100ae3d68933126a222444a85ed241200ac60441ab87c6257a0ccc3bb088d06261f485ed030f235c8b788e0830300cc60940af802a02ba0bdc3e9240503de364883501ed05ce364818101be147c8f7412d808a16b2057c533015d045e02f81010af50436188929c81ff0fbc25140f78a3e0cd203ac58f00e9036630d82a48077177401d40d582020662047c09119a9007e156801e80fb070c07f4079868a023a019c3450065014e06c8378808b0354117402387da0e4a003d303000d004e0098023077a170c022401f80260ef4011801f0b8201161fb87c706c1007e0298045002601e482c940d1042457c38e85e1003e4f6c67a4079808a004c011807900a6170c1de8019163e177403e87cf0ebe2cac00888bd105e208c8b391872206384c01b407d804601e40228053168a0bec8c180111252457c45e8b2a80a7004c03c80450046170c1de801900a61f3c2d3873d0f5624cc44485a9030d014e2e183bd0bc20d3402982fb0022165c2d488d70f8e551c8884079802610c4009802307ee0ef42e187c704421d341674045808a416400940458046090403c8023008a01f45738c3509f207542cb80d680fb01e40098045030e177c00f8adf0b2e05ca03cc023043e004c011804500320ef42e1875f0f8e40c409681f31f9601e411d859717c5008e0099059004601140868bf300fa2c0c0098cc307e64f6c647407d802610c40118045021a006464c8013022e1d7c65f80f70b2e01f208bc013004601140868bf3198604645038277191e0c54138410d804604340bd81b1002606ac08b85e10026006457d81890e3a121c04841b182f610c4009417b80460434ab58019193e004c0bd8afb07e64f6c048417b803227fc00981190ebe1f1c64d939f0b220c5413b8090821f13f4a0b410d8046004c022801917d605b40bd810c8047043c0118013008a06cc0d890590bc2503400f882122be1c749ed8cfa836341640d841b395c206cc82c8b4a8367460c494818722be22f459641b19876007c2ef875f186d043e0878013004606ae2c881878ebe0042029cb2700a62c7a0b9c25315cd043e009810f0f9e008c0b980110b7640c20b9c023008a00642ef8c7311aa235c8af8823283651cc56c8129917a) (q (ReplayFast.packedGroup 6 0x13f407291531702005c24d831301b9000e03193b700c601a404b80610042000c009849b042604542ef801f16960104550920907d2222c4468187240a54249e08f0b10c2208c89d84f50e861d041a786b302d205741038d6310aa162c06280c7023a0a7c26e86bd088623d4041842908224a5c134957080c3004c08a80970042000c009849b0bbe05ec1098b1312b60fa490480fd2a124f04785888d11221ad437e885100c22bc2034c0630042000c009849b0bbe04541098097013602240578a6d09fa17b436c88d511ae1ae435a886f1046459caa38205040e1eac0b4815d069e031c3a08d2f07da008c1aa875b034611ba031c0690132018a034c10f00c701ac005806300d2029c5b1956b046e2d82053c00b0bc255ac08d85ed014e2f3411b8bd0814f0fac2f0850b0016529427b92d301ca029c11b835c814f2f242478bc080d301ac2e7800b00c6084c055811b0b520b7c03182130b9e02ac1f585df0016567c0348073022d01ae010806300d6004424d940100260ca46f28d8f014e55ac5b040a78bc20482035c0630bbe01ac0538abd02f62d9a053c5df015a0e6c563406b814e4a3c8df87750de6084c2ef8063068a004c15180b702e605ec035816f184505ee27e83cf0bd905ce00982a3251e46fc3ba86f315c22b6c0b7c0bf007602540ff40b7814e4a3c3b3876b00c60e6c2ef80ad0026084c596894f052202dc59540a78bbe018c0538121157a2d9c5ab84fd031104861cd8ad312760e0456140a78bbe0d140538121079e16a42f684f509fa01ac1048c348243084c2ef8ae715c22b5c0c484f509ee082456f40a78736177c0568013023637f42d48b330bbe02b41f594a5229e15c4000876b0ece029c1488b2a80c7018c04c8063021f0084036c2d100d9018e0108063021e002c5df8109aad60422087c49b00262e045648b5d09962efa031c0210426018c0058bbf02132ee400580210b9e024c0398b91018a083c5c040638042084c08483fb237e4a3c37987570eea1dfc3be806316ba309c00980bf00760a8c04a8e7280c7043c03181ab1a69018e10985df00c613f42f686d911aa1acc8af82f924c222f42cb8d2c821f06ac59440638112018c69741098042084c2ef81210bba043c5ae8add137a30b400985c309fa17b436c88d511ae1acc35c86b51046459c881858b040e1eac29281090a5a031c3a08885089211e4330804e821f043c59e8ced15d60b342cb84f50349043e08780c525b604d4672838b0b5104d61f9895304ee165c59a410f8bbe04d4587810f040d04d61f9895304ee41742cb86b305f22cd2090cce7013602241f98c26822f2d840568bae81e32b045698f97073e2b1a036c7c325f601b2053c2130bbe029c5708c0307d2399a053c2130bbe0fac0568e671659024e28580730132029a044c213166d00869ed8020810b004c00c8b7d158a2ea42658b588043024c0e180790112021400e8091023241643af80f11a52304c52185e104ee00842d18d210a16082468d40f1a0b2133c43c912d182e304446b882322ce081c3d69183018a1acc5f5847310f5021604981c300f2058c3e3875f010a4adc1fa8f4e810b1d7c04991a1105624d4410915f2ad6058c078808920b2045c8c1850b0242021450085a31a7e082469c4121986e01cc5fa4117987e28046a340f19272024a044c08901e20072044c093038601e407880910ebe00442ef859902f62bac2f588d9103e2f640448c0a81e3024c3af89390021024e078922302e6005c00885df033203c400e83f7022e048427e87c710ee1d5c16786350bda084c36c88d70d661ad44118093172a081c22485dd22f1024e2ef85ed0426235446b886f22ce1eac3a088232a8e0814103816902ba0d3c06280c70046024c5d74121833203c400e834502e60f841fb8ac30f8e21dc9098ac7157e1d5c3678134822f05cc00b8011033203c400e83e120b20fdc56987c710ee484c367811681f30fb41aa40f1833205cc1f083f701f202445ab956b172a048400b849b0f8e10740dd8b8f073a0684078412180e605ca07cc19900f205cc1f0905907ee03e408c849b0bbe04841f984fd16b21b642f686b50d72235c41191670f8e4e4410382050f56107406580c702ba1d04a7e8b5b085e27c2090cba916ce084c166871d179a13d427c882f02de2f1a07cc19900f205cc1fb87c70ebe0604a7e831b036203e45d280732ad62f2207cc07901f22e74039812081f3084c03980f9175d06c65a9936316b506669d9817382e6004c82c819917362dec8e29223158506660b9922302e600740cc801303fa06c4560956b170a0c8c6c791e10022177c08441b182e600740cc80130d76460c14d89291b824e0c5634199802641645c5819924462b4a0ccc29b20b250344109383176905ce3e388770eae1fac3af905903621b3c009801903322df45ac898117522e940b985e107e209dc8c18591055106c60098b9b16ae2e3c5cb8b7b05fe460a0ccc01303322d545ad92fd16cd06660098199170e2dfc0d5c8bd2b0236120ccc01307e21b3c14d81730302142c0cc9183041e24a449980c5270645542909473175d06665e881af176906060dd92211f0505ee2678ad880db142437192851b8e369c3b3806c82a7006c782411782a6166408b91a102c6319c412881f03b9054e3ab834517362de45da813584ba) (ReplayFast.packedGroup 6 0x25460b81ab0f8a0ff406d8ba9014234a42ca92b72a4627640a781651e8a17140188d1f0116392214fc701164d036e0d585c70121002e00588848137178c0ca80da812b026c0d580951d3a34a204ac0951a2e06ac15294bb17520a7c2fc42a5905e208c0d585f903560a7c5d48e070b7a349214fc5c70355025604a91ed03550a761e9954d00f9000e00186e0804f000c01342978006160a0a6c00302990a560018a308527000c15d4291800628b2146c0031be90a2e0019430850f000c9d3427d80062d9213bc003141d09ae0018b8884d3000c4b4426580062cc212fc003162d096e0018c9284a7000c603424f80062e62120c00309fd08fe0018ab4845f000c5a8422b80062cea114c0030b55089e0018d6a8443000c685421f800634ea10ec0031a65086e0018d60842f000c5a44213800630e2107c003179508360018d408413000c6aa4203800633e2100c003198907fe0018d6483f7000c6ac41f9800635c20fbc00313ad07d60018c3283e7000c61041ef800630520f4c003185507860018c4083bf000c57241dd80062ef20ecc00314f107560018d4e83a3000c6ae41c7800632720e0c003164906f60018ba68373000c69141b38006349a0d8c0031a2906ae0018d2a834b000c4d0419980062f3a0c8c003176506260018bd2830f000c5e2418180062c1a0bdc003195105d60018bf682e7000c659416f800633220b3c0031981051e0018b76826b000c640412980063172090c003188d04760018be48237000c6324117800631ba087c00318f904260018c8481fb000c57a40f1800631da076c00315a1038e0018d0081bb000c67540cd800635ba05dc0031a9102de0018b42815f000c68e40ab800633ca053c0031975028600191411a55026e00187c51a55025600187d11a5502460018e451a5502263b98db6810b000c59d8b31073e2c9203ec3c91ea901ae00180670e0230ac68a8d5919d60fc40358cb3053606bc699406b80063454699833100e6355451693d680d3037c317406780061c0454780671a4e30546858a2d1421019e547870100ce046403493cd00d500ae0d0915f10de00aa035c003286201ac1cf8c211b9a32a2035c003058a01d45fb40698e022a3c033811900d2000c1569431004e0464035807529e201e6aa3817e80eb50acaba93c52786222c44687410e861ad4430822d104608140ae8169069e21f405d80d30ffa10a4429841101da1b4c0ef406b800655ac6108c39073e0cc48ca8e630b861cf40a3406980061b84acf8bf7198a324c507824280cf000c5478701013235c46958c41147a3522032c0032ad63582031d0931192433a030c0030d3631da02ec003193a187466040418c2a01d402084850902449a020c48d224100ce00186128043000c0108b2480571bb4aaa8390804b000c0504021a79e2d2200fc3311d021bb200bc003002d00761f4946b27cd00662f19144802f16bc654401380060d22006d4ad0e7a157a005d1671046081c3d587ad0a06031c31f84788007000c04c810f0007000c006800b00320feca5882a3237e4a3c37983bb0ed61dd43bf94af012a0c349a794fb03f1000e00185cf0015000e00b8003003a002c00f8013175200841118c1680430fac89b820c803f000c00e8b27002e002c1cd8115182d007600585cf0006005c005801f044602140e3801c803f005c005849b0bbe007c001811515b207a4605401f8936177c001801707d652947338128803b02140208ad8802f000c0108017181a088c00540178016173c00180210bc2345c58e84fd099617b464b88d50936457c45e8d028017000c00e8091002e007c0058079004a00ac904888d1126208c444912d182608dc7038c10804b007c00580790006024400b81c70bc2002c08c83e913022ea4acf8190803f005c001801d003e01f40128ad9182e00cc24d8041819a2faa012c003003e01f4048801707d217840129145164e567c57d401f8006024400b83e9003a007c01580130936177c020920724124f0473384f509f21acc5b68c3b244a30d2020c5df07d22b9c90293c1240613d427b86b30b222b7c9128ae0803f000c0488017003e0a4c24d4025802e000c0488025055a17844a58190806702441f4801d15b2265460b401f8bc2006400991451589005e0018091003a008400b800b00f230345cf85e1099e344c11b8066802f000c048801d0042005c03e8d17181a0fcc58e40178006007401080170bbe021400f802b185a2b7460684fd0776086a00fc0170ace000c0488021003e0fcc5758bbf1a2e165c17b8064803f000c00b809100422cf44a9813504ee14141048591166d005e00180210066126c0098b9e8007000c04c810f0007005caa88002802f005c38080031272005c010801f0516000c8d0882b126a24e400b8021230601cc11b8cb0803f000c8d081671042457c1a2802101c6280469740178006005c49c820c802f008400181c3068a24e40b1801109360ca46f2955d1e75000e03193b70006088c031400380c61c0400b800300c6008400f83cf0082004424d805d065205d427e957c808355ac2ef913b0bda05ec5e384f504122f3200fd56b002e000c0318ac301e22b341f4849b079e3c2ca8485df0bd6056439e8286802f000c0318021177e007c1118016803f000c0108108802f000c0108bbf00c60ff41058ac922ee)))) (q (q (ReplayFast.packedGroup 6 0x208c7038213040603340c9825d2786014437c8fd480ef0c4428593bb01be1c0401f822f0636016414681a7043a4f0c4f386b3106a083202cd1ed1b8a1e64164879505b9012e3cc8fde807f391401f828f063600fc06a831100aa012c06e83b100064f044f386b3106a080a02ac31b0622045c0308003278205943598835021d012e18d803f009607a41f8831b01aa01540fd948d013620bc104916706a1015618d8137026204ac06a808709e208dc1b38279041201644cc81d5057e1682025c22f007e04dc098812b004e035418883b100060154276807701ce117427880b100961374365812281cf4f0c4f386b3106a089a02ac31100060ec48db888b111a457c8b3948d13ce1eb402a821281ab04ac09b822f063e0c4418d82ad023206940ee824f09e209e406a836703320a3c121827c81ab051c0c4812b026204dc0c3868d00b2091c7ec405989e23cb49a084dc807f08bc188831b007e0164722850b01be0774127814702760fa408093c10d66413441a930928da039a02cce4500b1020e1f58f0a80b3046c041831b063e08bc01f80d506ca0f8c02c814b0f2e371c3de946507a62a6a02cc31b0622020c0ac870100c208bc08d80d506ca016413a869a80c3045c0018f0a80b31c0408d808306360c44117803f01aa0d941ce8159020a46f4231869b00c204d408b811d0b36178c02c9104820b040415240d58e020a3472f8ffb039a3dc40dd80d52399020e0e281bf023608bc0e482c70592092c124850b0276041409681550376162c04189a30a7a16120e4c50b045e0c440e48601277609320e4c3e3045e1e341bb83d1067a374ca6182d327e606da08dc22f0636009c28885fb03060efc0df403f807e3914013403f9c8a00fa073c0e70ac500fe117831f06220c6c06f850f0276041408081c902b208f4072828d034e47340e9836504ae039c08b811b007e047212bcf0b03b9074e7b882952ade05f477f41c9847a07240df824f028e091c02f41c9847a09343cb81eb098655bc2748045052a3df47ba86fb1ef1071630b81c9038a074c7bb41c99cca072472741eb8376530c29981ea849b3d3c73790311fbe074c1278147048f09740c8423da37a47c4261422f800a39142e3800483e3129c0f8848108d23ab20f8cea708ea44720d3c28b01ba0fc40f441118222223485b822e8223069c59e822f02222b9c3e283fd16661efc8a6843f15a5069e12c822e822308bc2ed822f02222b4c9cb81f0822308f40d3802902223a8459e4111834e00a42f1823d045e44543ab81111665069e599819307de091c59e823d045e069c3ab9114848f2ccc11e83ad03260cc4117914d111614c44328b18847b00c418781f1967a0fac11e84071116457c01881f1048e00a445e8b32848f101c44688232a121cf411782471696381c56983bb04cd08f6117956b16962ccc7fb8a3d111a091c00841f18f8a08ba0f3c3df082506d63c4958a83571aec1f383a7278506a61f594a525cd0676a7d860b04f506568e28188830b088c0f741518f8e0a4a09ec151027905c618781c082a30c5c0b88151082a004a0a8c7c702a105c63e3817082ef0a641e283dc82e30f7c0a8c8c7062e105c0a7c3b9002504f609e813f861e009a09ec25f0f8e4164149410d8a0e176ca968dc4820f006c9ac815081df186431040db8f8e004a051d56b041101ce0ef80252ad607ba032c4470241017e1468fce80b3051c0ca811c80a30834087820304ba0a22022c1e103f202ec0e889c70211005606e825d0439001e03280ae800b011402f80db013a028c12680050c3618a41a0801507664fd40898006802b011406d824d000a14d400a805f00b202741a080510c46142c23284ed020e01ac1f093f6800b017c00a807301b6028c02f805901be142c30c80ef2816113c17d810d000a01aa077c0db0146016430c8257013a017c00a80df0a1601142e8813d027e24b4077806b07c20b541eb83d3083201460f28050827f011428580db0146174409e80df002a016430c825709da041c03583e105aa0ef4219413d88c2163433f84ea81b7005403440739bca142c11e84b301be06ac26e405f802a067202cc01501be142c0a180df002a142c02c805f01b613aa02fc045049a00546f2805f0a5e478202fc04501be00549ec8101015209347df9355020e142c02c91bd053e028c84e83e31bca09b426d85d122fe079c9a194e306e60b0c39e83e52a1209c408b820903aa07ec2c982e680b301140bb8171049a04b409e401581be142c0228027002a05dc0b8824d025a04ea00ac0270776005428584ed004e06a41f18101025607c402c82c929c63c1a02cc027057a142c1f180df106a1374131805f0309005600a82c9027d00560a7802707c6037c285804500e604ec00a810100b215ec84e81b480e704ac27840158352037c01383e30a16011409d81010af601cc1dd805f1e0e0af400a8184829f009c06f850b008a13a40a7813a854b142c276414f815202741268fbf26b104fe0a7850b01be011441a84dd09da04ec09f824d04da3efc013414f829e0a7e28580df09ba20d430481aba6120bf20a7c101008a009c2bd850b106a037c0a7857d1331053e1dd907881b70f8c159811f067e0eeca1940a18a264f2a04ac1fb117a0872048c4b10096113a018c1ab006216f404840319a4a025460b829f0232) (q (ReplayFast.packedGroup 6 0x1640ee404b897e012c0034085810a05d2014c82322ce0dea003c007005208c40ea402980521f448f68029a0b21f1c0a880b70e0207d405283ef0052061c0c983f7061607fc6ed80890bc6026c05788312b42086c1ef841f077221cc0ac8751027a0dcc078832f079900a63e391ed014e02dc01487c7281a209c42f80cf029a4e7c07881ad0279029e3e3813f273d00a601480a6800f001c1f4840701562232003c0bb0e02035c00380ad180102ee003823301ae001c05d8a8f172502ee06b8b110176070c37a800707fe0cac62780b30f8a53d205dc007014a03840718e450b7a16d42e38d63002202ec5e340e38a36001a070c0070bb2001c04c80e10132358c00380a501762a3c5e340e1a282359a06bc225000d034e283810d09be041c70240aba16e001e00383e907d602ac11181f4800f034c0a680b7004a55a40038407030e0bec445801122be025c04480a481a7035c38081f507d6002406980052b3e029a06bc0a501a6035c070812503fd0386380808922be222c37380ab0aae03c206bc0d301ae0ffc436806681af02bc0fa80a5280628f40ff40d38e02061c05283e7074e4534445915f13ce086c044823703fd0336a018008819333bc85140bb832e0e9c2d240b981720ec41d781b08173045c1d68128807300640de816d041d00660b180e6801f178c1f581a9080e3c2c9e095091116223435a915f045a208c10a8207033e066c05c8039001e0524207842b00320a84263885511021cd41a7833a815b26a4aa740a5814a34b412c821e814b087c11290b702fe336a044c8bd03e902160028079804a0082014c7c70052017e002802080534e8c14940218052022402f826f0052022402f822b04ca0084079808480430f9c201888d22ce025c079802080bf099401481fd01da01e411583e7074e0ff44f382170bba017a03cc17100f20d1406d408980f2022406d808904ca01e40048181045602141f382c48113099404483e507ce0fb4115813d03cd022603c8009030200a41fe959f04561f1c20f889d027901e69db80298052416403680298112077c014825f00f20eec187825f001208ac6e6920928a2060203cc1df0382036c1f880090456373403c8074805302240ef940127b600a411585e304ca029405681c0814b0fac13280fd074a3c2c24e8a1102b2062c18080108113022407681df014a1d7c18780291bb60702052c08901da077c036822b001255a40e080c904be02ec10b80a50052178c0e78264814b268ca34852b0b620b6405240bb8176279a064d569038209a41c085e31e1600440ac810081770ec407e408983be0fbc1324063804e3f82026c7c30011005e00b8220808b07a40d888b5041100c68fc80ea801301140188009068a004a022c7c70063074400480bb07ce0134ab48188801300c41878031001207e402681d10312011444688231c0e081412280cc808b01340c4914d0175002608480bb009a06240cb8031004a04440e883a70b4a159c1f3823f229a4f0c9e29575008a222c446863f10de208c102816102b6018c3ac875b0e8e242c487841110021adc069816f0172038400480e280c700c405d804d03120e9c1f3823f072e12ac1ca826101c60cbc19c83f90e8e05bc48580c90851013602683bd0112018c0884089817603dc018802701ae022409b8103060e078407283fb07de0c1414c801f280207e209bc0e3027602ec1f680f700620cc4026839d1bf6223449583bd03a1035e37980d681ef0eec02640d78d9e038c02680bb077600c40848857053604ea044c08901ae14340fc40d78112013408494cd03c2038c05d83bb01ee00c2044c0d7011216ec3b6818e81af294c0f0804d077a0eec09b404d8296074405d804d01ae04440d580e302120e9452981e107ce009c0aa84008357052c06b8111009a00fc17083248297013406b813f0221035e14987c700c50136138804d00c7009403181e1017607440188331073e4f5c04b80cc80c7046405d81d1004a00c4198839f27ae284406b80cc809b02ec13881d107ce044402680310e0207840318155029610020aac0bb111622348af8823117a08140fc81590555018e13881d10386038c05d8109074a117c12e855727724dfc99c8f2b00c6223486c90d51d16208c23d918f040d052e1d28108809b09c40e880bb009a04ee002816e826f07441f581f90062019c6ed818882630094051412d845600942ee80a28257071c35d8030824700fc192411b874e0eb411041058ebe01dc3128223020a06f4047822103620fa41d389e72b3a06e2082c625020a07740c882cb2b3a083a082c22300ee07f40828d8f01450416143956881cf05940dc40778ebe4edc073862500ee009438080ed04ca04440d5818081cf1c0408a862503fa0094076826504be0fb43af8077074e039a080c1650502085a073c9e71b1e085a06ac08f28e6080a051c0a3036101de10e870103fa363c104822b0c4a077401282e30361017e6c789be80b306f41d5814680ab00fc8cd40518f8a0b3a025c1f1094e17dc54c403f84620144188850b277600fc117831b049e051c0c8825d0096017a028c70100a208c402a40518622142c9dd80df007e016403b83110a164eec06f8701007e163c18f831b00a220d42ee84a10a9a502a028c1a7075201440f480b193960822028c3a90802222c446886110de) (ReplayFast.packedGroup 6 0x69402887c700990146025800100620024127811904fa000c0cc85e3034a023c026c38103b900c63e1804d0a3e00c2025c24f04fa0084a2b8037800606642f18293228a1f1c0ee401b83fa006c9db811501661c04127802105261f1c0ee9209004a22340de882322ce4f3c1078323006e478200dc04b003609aa025c0b700370ff43e287bd216a15a40f185db0006014428380d31c0203d432a801b02a64d6402540b7a76e1c040ca8020816745dc2ed85ff09ce15a2057d1d10011027e0f788bd04410116022821c81270884ab5820c812314ec70e91a90121020e91f8092807f2f840418c27007e084c4d4840a81070964109403f874a3072013c17b074a0482000c00101320022000c001004e0c3c17086f50161000601f813d00021c040f4817501060a5c16240838e020a2c0f44001807e0004013809f07d6553c9e0959f2a122234359873d1046020c1038e0702b20314285826b09ba0eeca6e409f827a173c06e407582e605ec1008a1102e90006001813f000200243808027007e027c39880750411027e09f80010e020a3414a81bb013602dc14680b10012009c3a88f191ee23e0c06187990f2e23347bc802d000e027c1a1409b822e02cc0a3407582ce37341094001863200fc0138321276e000410e820903f607a439881a103761f0c7c14001834e1bd405787510e620a3414a81bb08023dfc7c18f7111161c4438c871f0f321e04391822d1efa3dec7bc8f7700023dd431f86ab0cc601d4397842511da026a057c2130406083408782270bc602ba05bc20f0412084c4ea8226816704d44ea811c815f06847c38556814b426c84b80772129026e233868e8127119c120409188ce08a2046c46708ad001e346800681030234003407788d6001a03ac489000d01ce1f781ae803f0fbc00f4071a0b2036a033c3ff00cd01b604c806c80cb00fc17e404d8f8602f201ec62901b100ee3278090800745043b680030b624a8c0408105007a00ec0db403d85f6000e0828002801b01cc1094003801a0134010803d0ebe1db4a0094030006101c445888d22be208c8b380d500ca01c407481ef279e084a038c009000601c40c5821103e607bcacb821280e3515477f8451000e13ec05891c280cb101c448880b1116457c004803904ae018c07482110572062c77f800680c7018c0f7400d8ebe0134010800d05f604c2006c75f007a028c3af803d036207740b1804d0eda16c4951852b025a0032031d56904f901760d8821d22da082202cc11b00b10136a00804d000a013401e802701be024c04d404d8e0200f43af8291034e013402e825b27861aec066405d807a01343af870100c6069c14885bb29d21db403285bb004e0174090817b254a00d422f81e500ea390a032c779019901363af870100c6069c2dd94e9007a009c10e811701ba05cc0d880150662428c3d7804c80c700f43af83bf0522018a01ed4032282019438080710ebe00f4145839d080a222c3b680010ace01dc9e2830b0e7a1e5ca00800901623fac7f8822d0cca18e4397834b0d6a4f0a03bd14100ca0024380875f007a01c4145839d07f602c47fa87970f6a3fac4ba8fee80e345040328701007a1d7c05781e880cb450403c403da28201e43b680770f721f041e4803d07a20dcc3c4875106de12b4a0080710e0201943af80b7000e4c24058848280ef450403880090e025004032803d13461d7c3b680b1023e1d3ca9e8da50f4601dc0524071807a1f0c6dc830b01665242032c75f2282019401e82ab0c4a04943b6821d01ba00240d385bb29d202c408b825d212642841bf8071000a05ca038c649230501968a0812500121d7c312803d0556069c2dd800529d202c4203888d2b3e01940bd845f04b500f68a0803d00f201c48a0803d0b6e01e4380876d28de268c08f80b78eda11dc0f58efe807b500401e4077851a43543468061822e04746e68120807b450405d80b70f861d7c05880610172268c08f80b7007a45043e180090ebe033c06080770d664ee434c8117034e4f02067c0090cae030614690d121ae1bf486a40b980c200f48a080b70f8600243af80b1051a1b1a030d14100ee00f405b87c30eda1e5403087c107a20f24a0884f10a3a0632030c795228201dc4d1876d023e193c325810b09b100f68a080b70f86001c0ac89a30ebe1db42b385bb00f21c040d380cf007a03043c480d1023e193c05880610172159449f8f0b04390346828857b01f613c201ed14100f23efc2dd89a30eda1e8c3a79175023e13c401e8040819f450405dc50b00f102e61848e8d08fa19aa05bc9a30eda36e418583d10792047ca08879e816709cc16040b1864a00fc19540af87760e743af80b10b6202ba058c75f1bfe5004a7480dd05c201e410e811704ba048c7e640af8b1e16d40ee80b1043902b63e3808e8157012c2748728814f055c0eb81cb1f35010602084c5000d027604e925480eb05d40bd812107d604641d28a111cc21014100873d111a16ec05381c700ea0132053c823040a05641dd873106ea059c70a81ed02d502962db80068137060c01c8f3a811f1bd49c980128117022c82c8151011700940d8808b07d20fac0c2808e811700940d881c30232101c445888d22be208c70381b9013607bca5d81b305ea363c003808b016635ea04dc0250362101c44688231c0e03440dc40898172))) (q (ReplayFast.packedGroup 6 0x1600d800505e20c3c007800d00160084000828d0006007a007c011001d001600c8005002a005c3cb8012802f0054007800507c2006c00580210002015406f829c802b001400580210002079c1dc81b501690016007801b010e002c010800500160084000828d28b222349e6800d0016008400081a7080a4cfc00a8116801f003c3e3801b26ea002c01080011f6a0064014817d001e43749cf87910f360ee40128031002e4b5c02380c88053003c00d80190016008400080290c9603bc38486a7096e12943e390a321ee43a4870866f00de01da014c01b26ea002c01080011f6a0e740078019005e00a413f90a30f12427c1a9812b07be562c20c402f80160084000800f0f8e43d200fc025052a06ec3cb8f98801f006c001935526ea002c010800100323ed4004800d00c2003c1ce828d052209fc0548731214600ec3ca801e801f002c0108001028a003a011c00b0042000c035800d0032002401180850022096c0b982770402178c1c0402d801a06ec14a800b0042000401287970f2a029c7cc40238032002400691831252457c011809503d1008e00c8009001a0a2cacf401b8046006c00c8797029d006e00d801900120034030800b0042000403440238046006c016800d023a045c1f586b3278100b600580210002259a011c01b0046002c01080510053002c00c800900421aec03281208047002c010800100d2002c01080010a16016200dc00b004200040178fcd1fc20a1472e40198036002c0108019025d006e00d801980160084006800100321f0c001835f0045006e82c800b0042144c000801b0f86000c01c8089003a00a40168e1304a23c74024937b015500b6005800d004200047da802d006500e6001800b00e20082016c9d5005900a600d90590052002c0108513000205cc0d895850072384c9ee8f1d26f63a54020401b80160084001801b20b20034044809a805b0804ac281b28053002c3738020804b003402b4023852a157200fc04d04fe0292008c00b00bd003e005802100023fd2006c00b0e020082005c00b20b201b4005c15100160464006802901b9003608c800d07fa0b84a66800b043a003c0ee8011068a0a4c08b82910086097484984c10f1a1e5c3cc9525213e390484d8081277a024484a4011804a002c0a881b08017003c004811907fe003400e8025001608841f384072a124f04445888d0d721ad44308823040a081c06580c7012e06e40f6873f02be088ca6680d5085e0a0c00486cf070a187c4c990be80170ffc08c800f003a0094006800b012e024a005c00302320e7c204888d1046459c445886f00120f9c19880110f561eb48e28205040e08b442a86b502d20574063800b05421f74207843b03461d6c465400b9046081c063820502ba05a48b387ab0e861d044378331004603e42ba875b0ae6002a007c01f0416003a00fc1190006054400f81e907fa070c09689be803f007c08c81510053088c006401f850e0112007c15102320036010802500060044004800d01ca007c1458407111622348af882322ce027ca39800f007e07dc03185dd238a081c10287ab0f5a170c0ba80c702b21cf43a087430d661ad48818053017e1584297852d005a112402d858b086e1084027400f801228f48e2800e803f0394012821d036207a445e81a107de01cc074882f10620374aa3887307f61bcc0bb400d8042009400180110012003401481d9043a06c40f488bd03420fbc8e28331003e178c41795a11046459caa3816902ba081c3d587ad10e203fc06387410e861ad43ad842f0aa100a6012828b0352101c0f781f3111a2244411880b040a398c01481590e7a13d47c8812701020472006c00d035200f203bc0830119015e14a8140808b55a4045403d80f2011200cc01900f600043e192852992015c05083d107921e143bb8a14803700043e1803d0a26139404e8dc708c9006600193b700ee006c14a81bb003101de00180718f8610c49fd806a80af000428980568033060c00c8f3080b350b40a14035806a5612028c0011fd9013686690cf00ee434a000c2350001010e11180b0807b2a7c0bc84e905d100e611d8042806f1c040e186f5000200dc0f98039006200fc0b28e07076a208c35986bb111a05d48a680df20c607a408e825329d60ee4a8b40398e02070c11b8294806f1c040e18295032600dc0b28237041900de0c9870103860a5437a80011bca00dc6c78030806f0ed435d817b00021acc06f807d00ca52b439e83e304960b6c153803d022615fa018c031041e55ac0de4031806200e401b804d0116381c01088210e02457c04f80030365013601c80312ad600de004820d03720ed419883a302661acc35d823902ce21ec0a880208063028c02c8031006e083452681b8806f0d6c0ed82208063064410782cb03790076118801b8036000c13e8199006209ac025824f009a008401b81dd00f2016400e403784fa093c026802120b200da026c001009a1f1c1fb841f00e1013612781dd01321de4004404b84d609f402586e7001201346e681dc809b012c3738009000202b2025d3db0006066413e81dd00f206f451e81908063000c0cc801b04fa0ab401891d1015e012c0108079052606f43e381dd147a003a025d3cd0063000c0cc827d049e00c41fb81dd134e0642018c04b000200c40048119049e09f400181990bc6) (q (ReplayFast.packedGroup 3 0x1bcc2794011800e0034005802100020e741de83bb00ce0fec0d8821d022e07ec02e83310b86004401a8074802300340f483ef0016008400082a3005624a43d687ab0d661cf406f80651caa0e3a003c023001600840008270800b001400c80090016008400086991cfe02a49b6800721e10016002937f0022001400680130006012c7dd802c8027002c9e680208023001433e801100260ef43ca819c8027002c010801100024e7a008c011000a3eec33e94f304f601fc00180190012003400580210002003c0f48173043a07ec35d81a102723e72007c0190012003400780271b9a0a5a007c00d0516006400482c500e9) (ReplayFast.packedGroup 2 0x280030bfe0002002c5070001000e2ed8001803200140e1800d0012002c0108001000600dc12a4005800600740058021000209c40088007001a0064004801300c2003c0f4821d03f605cc1f781a10bc6460c35d8929000a457c464821901ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37390 : (runProg 6 (evenMask 217) (s37390,get4 s37390 0) p37390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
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
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h62 h63 h64 h80 h84 h91 h102 h103 h124 h126 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u14 Z1510 14) 29) 62)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s37390 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3375,(R (R Z7440 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4318,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u30 30),Z5225,(R (R (R Z1627 u16 16) u24 24) u30 30),(R (R (R Z1627 u16 16) u24 24) u30 30)⟩,⟨(R (R Z2486 u80 80) u111 111),Z6366,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨(R u65 Z129 65),Z3593,(R Z7551 u64 64),(R u65 Z129 65)⟩,⟨Z992,Z4538,Z992,Z992⟩,⟨Z1831,(R Z5403 u84 84),Z1831,Z1831⟩,⟨(R u113 Z2613 113),Z6807,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3823,Z7694,(R u103 Z333 103)⟩,⟨Z1193,Z4803,Z1193,Z1193⟩,⟨(R (R Z2053 u38 38) u39 39),Z5577,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R Z2863 u24 24),Z7057,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R Z507 u78 78),Z4069,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1365,Z4955,Z1365,Z1365⟩,⟨Z2230,Z5986,Z2230,Z2230⟩,⟨(R u124 Z3085 124),(R (R Z7305 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3451,(R (R Z7462 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R (R Z773 u80 80) u111 111),Z4377,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z1657 u80 80),(R Z5253 u91 91),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2511 113),Z6518,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z176,Z3639,(R Z7576 u24 24),Z176⟩,⟨Z1065,Z4657,Z1065,Z1065⟩,⟨Z1852,(R Z5443 u91 91),Z1852,Z1852⟩,⟨Z2666,Z6839,Z2666,Z2666⟩⟩,⟨⟨Z366,Z3857,Z7741,Z366⟩,⟨Z1247,Z4831,Z1247,Z1247⟩,⟨Z2074,Z5632,Z2074,Z2074⟩,⟨Z2885,Z7088,Z2885,Z2885⟩⟩,⟨⟨Z531,Z4101,Z531,Z531⟩,⟨Z1415,Z4981,Z1415,Z1415⟩,⟨Z2257,Z6086,Z2257,Z2257⟩,⟨(R u124 Z3101 124),(R (R Z7342 u24 24) u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z44 1)⟩,⟨Z905,Z4443,Z905,Z905⟩,⟨(R u102 Z1749 102),Z5303,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u49 Z2528 49),Z6732,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3715,(R Z7617 u64 64),(R u65 Z232 65)⟩,⟨Z1125,Z4736,Z1125,Z1125⟩,⟨Z1868,Z5489,Z1868,Z1868⟩,⟨Z2764,(R Z6873 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R Z404 u80 80),Z3983,(R Z7802 u64 64),(R Z404 u80 80)⟩,⟨(R u93 Z1299 93),Z4862,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2156,(R Z5688 u91 91),Z2156,Z2156⟩,⟨(R u62 Z2953 62),(R (R Z7193 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z564 u91 91),Z4211,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u29 Z1473 29),Z5014,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2283,Z6182,Z2283,Z2283⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R Z7405 u16 16) u80 80),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3536,Z7516,(R u1 Z91 1)⟩,⟨Z944,(R Z4495 u91 91),Z944,Z944⟩,⟨(R u103 Z1808 103),(R (R Z5353 u84 84) u91 91),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2575,(R (R Z6783 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u102 Z292 102),Z3764,(R (R Z7659 u24 24) u64 64),(R u102 Z292 102)⟩,⟨Z1148,Z4777,Z1148,Z1148⟩,⟨(R u102 (R Z1975 u101 101) 102),(R Z5527 u91 91),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u103 Z2819 103),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u14 Z470 14),Z4025,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1342,Z4930,Z1342,Z1342⟩,⟨Z2186,Z5769,Z2186,Z2186⟩,⟨(R (R Z3022 u60 60) u63 63),Z7245,(R (R Z3022 u60 60) u63 63),(R (R Z3022 u60 60) u63 63)⟩⟩,⟨⟨Z594,Z4239,Z594,Z594⟩,⟨(R u93 Z1528 93),(R Z5201 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2386 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3325,(R (R (R Z7423 u16 16) u24 24) u80 80),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3393,(R (R Z7445 u16 16) u80 80),(R u1 Z14 1)⟩,⟨(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),Z4343,(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5231,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2494 49),(R Z6398 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z158,Z3613,Z7555,Z158⟩,⟨Z999,Z4564,Z999,Z999⟩,⟨Z1835,(R Z5419 u91 91),Z1835,Z1835⟩,⟨(R u113 Z2617 113),(R Z6817 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z340,Z3830,Z7706,Z340⟩,⟨Z1198,Z4809,Z1198,Z1198⟩,⟨(R u103 (R u102 Z2059 102) 103),(R Z5592 u91 91),(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨Z2867,(R (R (R Z7070 u16 16) u24 24) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R Z511 u78 78),Z4077,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1374,Z4961,Z1374,Z1374⟩,⟨(R Z2238 u111 111),Z6006,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u124 Z3089 124),Z7309,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3456,(R (R Z7468 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4398,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5262,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),Z6558,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z185,Z3645,Z7581,Z185⟩,⟨(R u93 Z1082 93),Z4673,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1856,(R Z5449 u91 91),Z1856,Z1856⟩,⟨Z2681,(R Z6847 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z382,Z3873,Z7750,Z382⟩,⟨Z1251,(R Z4838 u91 91),Z1251,Z1251⟩,⟨(R u45 Z2096 45),Z5639,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2891,(R Z7094 u64 64),Z2891,Z2891⟩⟩,⟨⟨Z539,Z4106,Z539,Z539⟩,⟨Z1421,Z4987,Z1421,Z1421⟩,⟨(R Z2267 u60 60),(R (R Z6110 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R Z7361 u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3501,(R Z7489 u24 24),(R u65 Z64 65)⟩,⟨Z926,Z4450,Z926,Z926⟩,⟨(R u102 Z1755 102),(R Z5323 u84 84),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2532 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u14 Z255 14),Z3730,(R Z7626 u64 64),(R u14 Z255 14)⟩,⟨Z1134,Z4740,Z1134,Z1134⟩,⟨(R u102 Z1961 102),Z5499,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u102 Z2776 102),Z6887,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u1 Z420 1),Z3994,(R Z7831 u64 64),(R u1 Z420 1)⟩,⟨Z1311,Z4884,Z1311,Z1311⟩,⟨(R Z2161 u46 46),(R Z5698 u91 91),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z2975 124),(R (R Z7198 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z569,Z4225,Z569,Z569⟩,⟨(R u93 Z1484 93),Z5036,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 Z2288 124),Z6206,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨(R u127 Z3298 127),(R (R Z7409 u16 16) u80 80),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3542,Z7524,(R u1 Z101 1)⟩,⟨Z955,Z4515,Z955,Z955⟩,⟨Z1819,(R Z5363 u84 84),Z1819,Z1819⟩,⟨(R u49 Z2579 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z308,Z3774,(R (R Z7666 u24 24) u64 64),Z308⟩,⟨(R Z1169 u24 24),(R Z4786 u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2022 103),Z5536,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u127 (R u103 Z2827 103) 127),Z6950,(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨(R u14 Z476 14),Z4029,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1349,(R Z4938 u84 84),Z1349,Z1349⟩,⟨Z2191,Z5779,Z2191,Z2191⟩,⟨(R u124 Z3028 124),Z7280,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z605,(R (R Z4266 u84 84) u91 91),Z605,Z605⟩,⟨(R u29 Z1555 29),Z5208,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z6310 u16 16) u80 80),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3331,(R (R (R Z7427 u16 16) u24 24) u80 80),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3408,(R (R Z7451 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R (R Z745 u13 13) u16 16),Z4350,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1643,Z5240,Z1643,Z1643⟩,⟨(R u49 Z2500 49),Z6422,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z162,Z3617,(R Z7565 u64 64),Z162⟩,⟨Z1009,Z4574,Z1009,Z1009⟩,⟨Z1840,Z5425,Z1840,Z1840⟩,⟨(R Z2650 u60 60),(R Z6822 u24 24),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u103 Z344 103),Z3847,(R Z7717 u64 64),(R u103 Z344 103)⟩,⟨Z1230,Z4816,Z1230,Z1230⟩,⟨(R u103 Z2065 103),Z5601,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2875,(R (R Z7076 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨Z516,Z4083,Z516,Z516⟩,⟨Z1381,Z4968,Z1381,Z1381⟩,⟨Z2243,Z6034,Z2243,Z2243⟩,⟨(R u124 Z3093 124),Z7316,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3463,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4404,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5271,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2519 113),Z6586,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3656,(R Z7596 u64 64),(R Z191 u84 84)⟩,⟨Z1105,Z4679,Z1105,Z1105⟩,⟨Z1860,Z5458,Z1860,Z1860⟩,⟨(R (R Z2731 u101 101) u125 125),(R Z6855 u64 64),(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩⟩,⟨⟨Z391,Z3877,(R Z7767 u64 64),Z391⟩,⟨(R u29 Z1255 29),(R Z4844 u91 91),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),(R Z5657 u91 91),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2902 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z547,Z4194,Z547,Z547⟩,⟨Z1430,(R Z4996 u91 91),Z1430,Z1430⟩,⟨(R u124 Z2271 124),Z6130,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u127 Z3242 127),(R Z7391 u64 64),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3512,Z7496,(R u65 Z68 65)⟩,⟨(R Z930 u84 84),(R Z4470 u91 91),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1765,(R Z5333 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2552 113),(R Z6767 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u14 Z264 14),Z3741,(R Z7635 u24 24),(R u14 Z264 14)⟩,⟨Z1139,Z4746,Z1139,Z1139⟩,⟨(R u102 Z1965 102),Z5514,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2791,(R (R Z6932 u16 16) u80 80),Z2791,Z2791⟩⟩,⟨⟨(R u65 Z441 65),(R Z4002 u91 91),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1321,Z4894,Z1321,Z1321⟩,⟨Z2173,Z5713,Z2173,Z2173⟩,⟨(R u124 Z2988 124),Z7204,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z579,Z4229,Z579,Z579⟩,⟨(R u93 Z1489 93),Z5043,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3309 124),(R (R Z7413 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3574,Z7528,(R u65 Z115 65)⟩,⟨Z960,Z4527,Z960,Z960⟩,⟨Z1823,(R Z5369 u84 84),Z1823,Z1823⟩,⟨(R u49 Z2589 49),Z6793,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3799,(R Z7673 u24 24),(R Z323 u39 39)⟩,⟨(R Z1173 u24 24),(R Z4792 u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u111 111),Z5545,(R (R u103 (R Z2027 u101 101) 103) u111 111),(R (R u103 (R Z2027 u101 101) 103) u111 111)⟩,⟨(R u127 Z2831 127),(R Z6958 u64 64),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z488,Z4034,Z488,Z488⟩,⟨Z1355,(R Z4942 u84 84),Z1355,Z1355⟩,⟨Z2199,Z5853,Z2199,Z2199⟩,⟨(R u127 Z3037 127),(R (R Z7296 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4286 u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1567 29),Z5212,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2472,(R (R Z6326 u16 16) u80 80),Z2472,Z2472⟩,⟨Z3339,(R (R (R Z7431 u16 16) u24 24) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3427,(R (R Z7455 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z750 u13 13),Z4369,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R Z1653 u80 80),(R Z5247 u91 91),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2506 113),(R (R Z6490 u24 24) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z166,Z3632,(R Z7570 u24 24),Z166⟩,⟨Z1042,Z4652,Z1042,Z1042⟩,⟨Z1847,Z5436,Z1847,Z1847⟩,⟨(R Z2654 u60 60),Z6831,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z353,Z3853,(R Z7731 u64 64),Z353⟩,⟨Z1237,Z4822,Z1237,Z1237⟩,⟨(R u102 Z2069 102),Z5610,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z2881,(R Z7083 u24 24),Z2881,Z2881⟩⟩,⟨⟨Z524,Z4096,Z524,Z524⟩,⟨Z1385,Z4974,Z1385,Z1385⟩,⟨Z2249,Z6058,Z2249,Z2249⟩,⟨(R u124 Z3097 124),(R Z7332 u24 24),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3488,(R (R Z7481 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z883,Z4426,Z883,Z883⟩,⟨(R Z1734 u38 38),Z5293,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2524 49),Z6642,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3689,Z7605,(R u1 Z195 1)⟩,⟨(R (R Z1119 u24 24) u30 30),Z4695,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z1864,Z5467,Z1864,Z1864⟩,⟨(R u62 Z2745 62),Z6863,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R Z400 u80 80),Z3947,(R Z7790 u64 64),(R Z400 u80 80)⟩,⟨(R u29 Z1267 29),Z4853,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2136,(R Z5666 u91 91),Z2136,Z2136⟩,⟨(R u113 Z2934 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z560,(R Z4206 u91 91),Z560,Z560⟩,⟨(R u124 Z1452 124),Z5005,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2277,Z6158,Z2277,Z2277⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R (R Z7401 u16 16) u80 80),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨Z87,Z3525,(R Z7506 u24 24),Z87⟩,⟨Z934,(R Z4490 u91 91),Z934,Z934⟩,⟨Z1789,(R Z5345 u84 84),Z1789,Z1789⟩,⟨(R u113 Z2556 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3760,(R Z7639 u24 24),(R u102 Z283 102)⟩,⟨Z1144,Z4771,Z1144,Z1144⟩,⟨(R u102 (R Z1971 u101 101) 102),(R Z5521 u91 91),(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R (R Z2813 u39 39) u63 63),(R (R Z6939 u16 16) u80 80),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z459,Z4012,Z459,Z459⟩,⟨(R Z1328 u30 30),Z4924,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2182,Z5738,Z2182,Z2182⟩,⟨Z3015,Z7213,Z3015,Z3015⟩⟩,⟨⟨(R Z588 u16 16),Z4234,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1494 93),(R Z5195 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),Z6270,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3320,(R (R Z7417 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3582,Z7533,(R u65 Z125 65)⟩,⟨(R Z985 u84 84),Z4533,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1827,(R Z5378 u84 84),Z1827,Z1827⟩,⟨(R u113 Z2603 113),Z6801,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z329,Z3813,(R (R Z7686 u24 24) u64 64),Z329⟩,⟨Z1181,Z4799,Z1181,Z1181⟩,⟨Z2048,Z5567,Z2048,Z2048⟩,⟨Z2843,Z7009,Z2843,Z2843⟩⟩,⟨⟨Z500,Z4062,Z500,Z500⟩,⟨Z1359,(R Z4948 u84 84),Z1359,Z1359⟩,⟨Z2212,Z5966,Z2212,Z2212⟩,⟨(R u124 Z3081 124),(R (R Z7301 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4296 u84 84),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1593 93),Z5218,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2482 u111 111),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨Z3357,(R (R Z7436 u16 16) u80 80),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3382,(R (R Z7442 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R Z4322 u91 91),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R (R (R Z1628 u24 24) u30 30) u64 64),Z5228,(R (R (R Z1628 u24 24) u30 30) u64 64),(R (R (R Z1628 u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2490 49),Z6374,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3594,Z7552,(R u65 Z130 65)⟩,⟨Z993,Z4561,Z993,Z993⟩,⟨Z1832,(R Z5404 u84 84),Z1832,Z1832⟩,⟨(R u113 Z2614 113),Z6812,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z334,Z3826,(R Z7696 u64 64),Z334⟩,⟨Z1195,Z4806,Z1195,Z1195⟩,⟨(R Z2056 u38 38),(R Z5587 u91 91),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7062,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z508 u78 78),Z4070,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1368,Z4956,Z1368,Z1368⟩,⟨Z2235,Z5990,Z2235,Z2235⟩,⟨(R u124 Z3086 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3452,(R (R Z7465 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z4384,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R Z1658 u80 80),(R Z5254 u91 91),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2512 113),Z6534,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z178,Z3641,(R (R Z7577 u24 24) u64 64),Z178⟩,⟨(R u93 Z1070 93),Z4658,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1853,(R Z5444 u91 91),Z1853,Z1853⟩,⟨(R u124 Z2668 124),Z6840,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3861,Z7742,(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1248 u84 84),Z4832,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2075,Z5633,Z2075,Z2075⟩,⟨Z2886,Z7089,Z2886,Z2886⟩⟩,⟨⟨Z532,Z4102,Z532,Z532⟩,⟨Z1416,Z4984,Z1416,Z1416⟩,⟨Z2260,Z6090,Z2260,Z2260⟩,⟨(R u124 Z3102 124),Z7345,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3496,(R (R Z7486 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z906,Z4445,Z906,Z906⟩,⟨(R u102 Z1750 102),(R Z5316 u84 84),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2529 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z244 u101 101),Z3719,Z7618,(R Z244 u101 101)⟩,⟨Z1128,Z4737,Z1128,Z1128⟩,⟨Z1869,Z5490,Z1869,Z1869⟩,⟨(R u102 Z2770 102),(R Z6877 u64 64),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R Z405 u80 80),(R Z3986 u84 84),(R Z7807 u64 64),(R Z405 u80 80)⟩,⟨(R Z1304 u91 91),Z4863,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R Z2157 u46 46),(R Z5689 u91 91),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u62 Z2964 62),(R (R Z7194 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z565,Z4213,Z565,Z565⟩,⟨(R u29 Z1474 29),Z5015,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u124 Z2284 124),(R Z6186 u24 24),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z7406 u16 16) u80 80),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3538,Z7520,(R u1 Z92 1)⟩,⟨Z945,(R Z4496 u91 91),Z945,Z945⟩,⟨(R u103 Z1809 103),(R (R Z5357 u84 84) u91 91),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2576 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3765,(R Z7660 u24 24),(R Z294 u78 78)⟩,⟨Z1160,Z4778,Z1160,Z1160⟩,⟨(R u103 Z2009 103),(R Z5528 u91 91),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u127 (R u103 Z2821 103) 127),Z6946,(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩,⟨⟨(R u14 Z471 14),Z4026,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1344,Z4931,Z1344,Z1344⟩,⟨Z2187,Z5770,Z2187,Z2187⟩,⟨(R Z3023 u60 60),(R Z7247 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z595,(R Z4254 u84 84),Z595,Z595⟩,⟨(R u93 Z1531 93),(R Z5202 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2395 45),(R (R Z6298 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3326,(R (R (R Z7424 u16 16) u24 24) u80 80),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3395,(R (R Z7446 u16 16) u80 80),(R u1 Z15 1)⟩,⟨Z724,Z4345,Z724,Z724⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R Z5235 u91 91),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2496 49),Z6406,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z159,Z3614,(R Z7556 u64 64),Z159⟩,⟨Z1003,Z4567,Z1003,Z1003⟩,⟨Z1836,Z5420,Z1836,Z1836⟩,⟨Z2628,(R Z6818 u24 24),Z2628,Z2628⟩⟩,⟨⟨(R u103 Z341 103),Z3842,(R Z7711 u64 64),(R u103 Z341 103)⟩,⟨Z1199,Z4813,Z1199,Z1199⟩,⟨(R u103 (R u102 Z2060 102) 103),(R Z5593 u91 91),(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨Z2870,(R (R Z7071 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨Z512,Z4078,Z512,Z512⟩,⟨Z1375,Z4962,Z1375,Z1375⟩,⟨(R Z2240 u111 111),Z6018,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u124 Z3090 124),Z7310,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,(R (R Z7469 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4399,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5263,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),Z6562,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3647,Z7582,(R Z188 u84 84)⟩,⟨(R u93 Z1083 93),Z4674,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1857,(R Z5450 u91 91),Z1857,Z1857⟩,⟨(R u49 Z2682 49),Z6848,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z385,Z3874,(R Z7753 u64 64),Z385⟩,⟨(R Z1252 u84 84),(R Z4839 u91 91),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u109 Z2110 109),Z5643,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2892,(R Z7107 u24 24),Z2892,Z2892⟩⟩,⟨⟨Z542,Z4107,Z542,Z542⟩,⟨Z1424,(R Z4991 u91 91),Z1424,Z1424⟩,⟨(R Z2268 u60 60),Z6114,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R Z7369 u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3503,Z7490,(R u65 Z65 65)⟩,⟨Z927,Z4451,Z927,Z927⟩,⟨(R u102 Z1756 102),(R (R Z5328 u84 84) u91 91),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2549 113),Z6756,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u14 Z258 14),Z3733,(R Z7631 u64 64),(R u14 Z258 14)⟩,⟨Z1135,Z4741,Z1135,Z1135⟩,⟨(R u102 Z1962 102),(R Z5509 u91 91),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u102 Z2779 102),(R (R Z6902 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u1 Z421 1),Z3997,(R Z7847 u64 64),(R u1 Z421 1)⟩,⟨Z1315,Z4885,Z1315,Z1315⟩,⟨(R Z2162 u46 46),Z5710,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u124 Z2976 124),(R (R Z7199 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z573,Z4226,Z573,Z573⟩,⟨(R u93 Z1485 93),Z5037,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2290,Z6210,Z2290,Z2290⟩,⟨(R u127 Z3299 127),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3559,Z7525,(R u1 Z102 1)⟩,⟨Z957,Z4516,Z957,Z957⟩,⟨Z1820,(R Z5366 u84 84),Z1820,Z1820⟩,⟨(R u49 Z2586 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z314,Z3793,(R Z7667 u24 24),Z314⟩,⟨(R Z1170 u24 24),(R (R Z4787 u84 84) u91 91),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u111 111),Z5537,(R (R u103 (R Z2024 u101 101) 103) u111 111),(R (R u103 (R Z2024 u101 101) 103) u111 111)⟩,⟨(R u127 Z2828 127),Z6952,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u14 Z477 14),Z4030,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1350,(R Z4939 u84 84),Z1350,Z1350⟩,⟨Z2193,Z5838,Z2193,Z2193⟩,⟨(R u127 (R u124 Z3030 124) 127),(R Z7291 u64 64),(R u127 (R u124 Z3030 124) 127),(R u127 (R u124 Z3030 124) 127)⟩⟩,⟨⟨Z606,(R Z4270 u84 84),Z606,Z606⟩,⟨(R u29 Z1556 29),Z5209,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z6314 u16 16) u80 80),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3333,(R (R (R Z7428 u16 16) u24 24) u80 80),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3412,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z20 65)⟩,⟨(R (R Z746 u13 13) u16 16),Z4351,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1645,Z5241,Z1645,Z1645⟩,⟨(R u49 Z2502 49),Z6426,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z163,Z3618,(R Z7567 u24 24),Z163⟩,⟨(R Z1010 u24 24),Z4576,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1844,Z5426,Z1844,Z1844⟩,⟨Z2651,(R Z6823 u24 24),Z2651,Z2651⟩⟩,⟨⟨(R u103 Z345 103),Z3848,(R Z7722 u64 64),(R u103 Z345 103)⟩,⟨Z1231,Z4819,Z1231,Z1231⟩,⟨(R u103 Z2066 103),Z5602,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2877,(R (R Z7080 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z518,Z4084,Z518,Z518⟩,⟨Z1382,Z4969,Z1382,Z1382⟩,⟨Z2244,(R (R Z6042 u16 16) u80 80),Z2244,Z2244⟩,⟨(R u124 Z3094 124),Z7318,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3464,(R (R Z7475 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4406,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5272,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),Z6606,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3661,Z7597,(R Z192 u84 84)⟩,⟨Z1114,Z4680,Z1114,Z1114⟩,⟨Z1861,Z5459,Z1861,Z1861⟩,⟨Z2734,Z6856,Z2734,Z2734⟩⟩,⟨⟨Z392,Z3878,Z7770,Z392⟩,⟨(R u29 Z1260 29),(R Z4845 u91 91),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2122 109),(R Z5658 u91 91),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2908 49),Z7174,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z551,Z4198,Z551,Z551⟩,⟨(R Z1437 u60 60),(R Z4997 u91 91),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2272,Z6142,Z2272,Z2272⟩,⟨(R u127 Z3244 127),(R (R Z7398 u16 16) u80 80),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3517,Z7498,(R u65 Z69 65)⟩,⟨(R Z931 u84 84),(R Z4476 u91 91),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1786 u39 39),(R Z5334 u84 84),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2553 113),Z6771,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3756,(R Z7636 u24 24),(R Z270 u38 38)⟩,⟨Z1140,Z4747,Z1140,Z1140⟩,⟨(R u102 Z1966 102),Z5515,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2794,(R (R Z6933 u16 16) u80 80),Z2794,Z2794⟩⟩,⟨⟨(R u65 Z446 65),Z4005,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1322,(R Z4921 u84 84),Z1322,Z1322⟩,⟨Z2176,Z5732,Z2176,Z2176⟩,⟨Z2992,Z7205,Z2992,Z2992⟩⟩,⟨⟨Z580,Z4231,Z580,Z580⟩,⟨(R u93 Z1490 93),Z5047,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),Z6238,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3317,(R (R Z7414 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,Z7529,(R u65 Z116 65)⟩,⟨Z962,Z4529,Z962,Z962⟩,⟨Z1824,(R Z5375 u84 84),Z1824,Z1824⟩,⟨(R u49 Z2590 49),(R Z6794 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3800,(R (R Z7677 u24 24) u64 64),(R Z325 u39 39)⟩,⟨Z1175,(R Z4793 u84 84),Z1175,Z1175⟩,⟨(R (R u103 (R Z2029 u101 101) 103) u111 111),Z5546,(R (R u103 (R Z2029 u101 101) 103) u111 111),(R (R u103 (R Z2029 u101 101) 103) u111 111)⟩,⟨(R u127 (R u103 Z2833 103) 127),(R (R Z6981 u24 24) u64 64),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z489,Z4055,Z489,Z489⟩,⟨Z1356,(R Z4945 u84 84),Z1356,Z1356⟩,⟨Z2205,Z5954,Z2205,Z2205⟩,⟨(R u127 Z3042 127),(R (R Z7298 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4287 u84 84),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1581 93),Z5215,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2473,(R (R Z6330 u16 16) u80 80),Z2473,Z2473⟩,⟨Z3351,(R (R (R Z7432 u16 16) u24 24) u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3430,(R (R Z7459 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z767,Z4370,Z767,Z767⟩,⟨Z1654,(R Z5248 u91 91),Z1654,Z1654⟩,⟨(R u113 Z2508 113),Z6494,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z167,Z3633,(R Z7571 u24 24),Z167⟩,⟨(R u29 Z1044 29),Z4654,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1848,Z5437,Z1848,Z1848⟩,⟨Z2660,Z6833,Z2660,Z2660⟩⟩,⟨⟨Z354,Z3854,Z7733,Z354⟩,⟨Z1241,(R Z4826 u91 91),Z1241,Z1241⟩,⟨(R u102 Z2070 102),Z5611,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2882,Z7084,Z2882,Z2882⟩⟩,⟨⟨Z525,Z4097,Z525,Z525⟩,⟨Z1386,Z4975,Z1386,Z1386⟩,⟨Z2251,Z6062,Z2251,Z2251⟩,⟨(R u124 Z3098 124),(R Z7336 u24 24),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u1 Z41 1)⟩,⟨Z894,Z4430,Z894,Z894⟩,⟨(R Z1735 u38 38),Z5294,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2525 49),Z6658,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3690,Z7606,(R u1 Z200 1)⟩,⟨(R (R Z1121 u24 24) u30 30),Z4696,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z1865,Z5468,Z1865,Z1865⟩,⟨(R u62 Z2749 62),(R Z6868 u64 64),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R Z401 u80 80),Z3973,(R Z7795 u64 64),(R Z401 u80 80)⟩,⟨Z1278,Z4854,Z1278,Z1278⟩,⟨Z2150,(R Z5667 u91 91),Z2150,Z2150⟩,⟨(R Z2942 u125 125),(R (R (R Z7190 u16 16) u24 24) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z561 u91 91),(R Z4207 u91 91),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u124 Z1455 124),Z5006,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 Z2278 124),Z6170,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7402 u16 16) u80 80),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z88,Z3527,(R (R Z7511 u24 24) u64 64),Z88⟩,⟨Z936,(R Z4491 u91 91),Z936,Z936⟩,⟨(R Z1791 u39 39),(R Z5346 u84 84),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2557 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z285,Z3761,(R Z7641 u24 24),Z285⟩,⟨Z1145,(R Z4772 u91 91),Z1145,Z1145⟩,⟨(R u102 (R Z1972 u101 101) 102),(R Z5522 u91 91),(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨(R u127 Z2815 127),(R (R Z6940 u16 16) u80 80),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u14 Z460 14),Z4021,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R Z1330 u30 30),(R Z4925 u91 91),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2183,Z5739,Z2183,Z2183⟩,⟨Z3019,Z7224,Z3019,Z3019⟩⟩,⟨⟨(R Z590 u16 16),Z4235,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z5196 u84 84) u91 91),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6278,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3321,(R (R Z7419 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3585,Z7536,(R u65 Z126 65)⟩,⟨(R (R Z986 u84 84) u91 91),Z4534,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1828,(R Z5397 u84 84),Z1828,Z1828⟩,⟨(R u113 Z2604 113),Z6803,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3814,(R (R Z7687 u24 24) u64 64),(R u103 Z330 103)⟩,⟨Z1182,Z4800,Z1182,Z1182⟩,⟨Z2049,Z5568,Z2049,Z2049⟩,⟨Z2846,(R (R Z7038 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z501,Z4063,Z501,Z501⟩,⟨Z1362,Z4952,Z1362,Z1362⟩,⟨Z2217,(R (R Z5970 u16 16) u80 80),Z2217,Z2217⟩,⟨(R u124 Z3082 124),(R (R Z7302 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4298 u84 84),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5222,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R (R Z2483 u80 80) u111 111),Z6350,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,⟨Z3359,(R (R Z7437 u16 16) u80 80),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3384,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z7 1)⟩,⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),Z4329,(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),Z5229,(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2492 49),Z6378,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z139,Z3595,Z7553,Z139⟩,⟨Z997,Z4562,Z997,Z997⟩,⟨Z1833,(R Z5408 u84 84),Z1833,Z1833⟩,⟨(R u113 Z2615 113),Z6813,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3827,Z7702,(R u103 Z335 103)⟩,⟨Z1196,Z4807,Z1196,Z1196⟩,⟨(R u103 (R u102 Z2057 102) 103),(R Z5588 u91 91),(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7068 u16 16) u80 80),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z509,Z4071,Z509,Z509⟩,⟨Z1369,Z4959,Z1369,Z1369⟩,⟨(R Z2236 u111 111),Z5994,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u124 Z3087 124),Z7307,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3454,(R (R Z7466 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z776 u111 111),Z4393,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1659,Z5258,Z1659,Z1659⟩,⟨(R u113 Z2513 113),Z6542,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z180,Z3642,Z7578,Z180⟩,⟨(R u93 Z1076 93),Z4659,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1854,(R Z5447 u91 91),Z1854,Z1854⟩,⟨(R u124 Z2671 124),Z6841,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3866,(R Z7747 u64 64),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1249 u84 84),Z4833,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2083,Z5634,Z2083,Z2083⟩,⟨Z2887,Z7090,Z2887,Z2887⟩⟩,⟨⟨Z536,Z4103,Z536,Z536⟩,⟨Z1418,Z4985,Z1418,Z1418⟩,⟨(R Z2263 u60 60),Z6094,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u124 Z3103 124),Z7346,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3498,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z62 65)⟩,⟨Z907,Z4446,Z907,Z907⟩,⟨(R u102 Z1751 102),(R Z5320 u84 84),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2530 49),Z6737,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z247,Z3726,Z7620,Z247⟩,⟨Z1132,Z4738,Z1132,Z1132⟩,⟨Z1870,Z5494,Z1870,Z1870⟩,⟨(R u102 Z2772 102),(R Z6880 u64 64),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z406,Z3989,(R Z7816 u64 64),Z406⟩,⟨Z1307,Z4864,Z1307,Z1307⟩,⟨(R Z2158 u46 46),(R Z5693 u91 91),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u62 Z2965 62),(R (R Z7195 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z567,Z4215,Z567,Z567⟩,⟨(R u29 Z1477 29),Z5016,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 Z2285 124),Z6190,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7407 u16 16) u80 80),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3539,(R Z7521 u64 64),(R u1 Z99 1)⟩,⟨Z953,(R Z4498 u91 91),Z953,Z953⟩,⟨Z1815,(R (R Z5358 u84 84) u91 91),Z1815,Z1815⟩,⟨(R u49 Z2577 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z300,Z3767,(R Z7664 u24 24),Z300⟩,⟨Z1161,Z4779,Z1161,Z1161⟩,⟨(R u103 Z2010 103),Z5532,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u127 Z2822 127),Z6948,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R u14 Z472 14),Z4027,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1347,Z4932,Z1347,Z1347⟩,⟨Z2188,Z5774,Z2188,Z2188⟩,⟨(R (R Z3024 u60 60) u63 63),Z7265,(R (R Z3024 u60 60) u63 63),(R (R Z3024 u60 60) u63 63)⟩⟩,⟨⟨Z599,(R Z4258 u84 84),Z599,Z599⟩,⟨Z1553,(R Z5203 u84 84),Z1553,Z1553⟩,⟨Z2435,(R (R (R Z6302 u16 16) u24 24) u80 80),Z2435,Z2435⟩,⟨Z3327,(R (R (R Z7425 u16 16) u24 24) u80 80),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3397,(R (R Z7447 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z741,Z4347,Z741,Z741⟩,⟨Z1637,Z5236,Z1637,Z1637⟩,⟨(R u49 Z2497 49),Z6410,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z160,Z3615,(R Z7560 u64 64),Z160⟩,⟨Z1004,Z4568,Z1004,Z1004⟩,⟨Z1837,Z5421,Z1837,Z1837⟩,⟨Z2647,(R Z6819 u24 24),Z2647,Z2647⟩⟩,⟨⟨(R u103 Z342 103),Z3843,Z7715,(R u103 Z342 103)⟩,⟨Z1200,(R Z4814 u91 91),Z1200,Z1200⟩,⟨(R u103 Z2062 103),(R Z5594 u91 91),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2872,(R (R Z7073 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨Z513,Z4079,Z513,Z513⟩,⟨Z1376,Z4966,Z1376,Z1376⟩,⟨(R Z2241 u111 111),Z6022,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u124 Z3091 124),Z7311,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,(R (R Z7470 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4402,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5264,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),Z6574,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z189,Z3649,Z7586,Z189⟩,⟨Z1095,Z4675,Z1095,Z1095⟩,⟨Z1858,Z5454,Z1858,Z1858⟩,⟨(R u49 Z2688 49),Z6850,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z386,Z3875,(R Z7758 u64 64),Z386⟩,⟨(R Z1253 u84 84),(R Z4842 u91 91),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u109 Z2115 109),(R Z5653 u91 91),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2893,(R (R Z7117 u24 24) u64 64),Z2893,Z2893⟩⟩,⟨⟨Z543,(R Z4190 u84 84),Z543,Z543⟩,⟨Z1425,(R Z4992 u91 91),Z1425,Z1425⟩,⟨Z2269,(R Z6122 u24 24),Z2269,Z2269⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R Z7376 u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3505,Z7491,(R u65 Z66 65)⟩,⟨Z928,Z4452,Z928,Z928⟩,⟨(R u102 Z1757 102),(R Z5329 u84 84),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2550 113),(R Z6763 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z259,Z3735,(R Z7633 u24 24),Z259⟩,⟨Z1136,Z4744,Z1136,Z1136⟩,⟨(R u102 Z1963 102),Z5510,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z2782 u126 126),Z6903,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z429 u13 13),Z3998,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1316,Z4889,Z1316,Z1316⟩,⟨Z2164,Z5711,Z2164,Z2164⟩,⟨(R u124 Z2986 124),(R (R Z7200 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z574,Z4227,Z574,Z574⟩,⟨(R u93 Z1486 93),Z5038,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2302 45),Z6222,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u127 Z3300 127),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3566,Z7526,(R u1 Z103 1)⟩,⟨Z958,Z4525,Z958,Z958⟩,⟨Z1821,(R Z5367 u84 84),Z1821,Z1821⟩,⟨(R u49 Z2587 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z317,Z3794,(R Z7670 u24 24),Z317⟩,⟨(R Z1171 u24 24),(R Z4788 u84 84),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u111 111),Z5538,(R (R u103 (R Z2025 u101 101) 103) u111 111),(R (R u103 (R Z2025 u101 101) 103) u111 111)⟩,⟨(R u103 Z2829 103),Z6953,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u14 Z478 14),Z4031,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1353,(R (R Z4940 u84 84) u91 91),Z1353,Z1353⟩,⟨Z2197,Z5839,Z2197,Z2197⟩,⟨(R u127 (R u124 Z3031 124) 127),(R (R Z7293 u16 16) u80 80),(R u127 (R u124 Z3031 124) 127),(R u127 (R u124 Z3031 124) 127)⟩⟩,⟨⟨Z607,(R Z4274 u84 84),Z607,Z607⟩,⟨(R u29 Z1564 29),(R Z5210 u91 91),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z6318 u16 16) u80 80),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3335,(R (R (R Z7429 u16 16) u24 24) u80 80),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,(R (R Z7453 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R (R Z747 u13 13) u16 16),Z4352,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1647,Z5242,Z1647,Z1647⟩,⟨(R u49 Z2504 49),(R Z6458 u24 24),(R u49 Z2504 49),(R u49 Z2504 49)⟩⟩,⟨⟨Z164,Z3619,(R Z7568 u24 24),Z164⟩,⟨(R Z1011 u24 24),Z4649,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1845,Z5427,Z1845,Z1845⟩,⟨(R Z2652 u60 60),(R (R Z6828 u24 24) u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u103 Z346 103),Z3850,(R Z7726 u64 64),(R u103 Z346 103)⟩,⟨Z1235,Z4820,Z1235,Z1235⟩,⟨(R u102 Z2067 102),Z5603,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2878,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2878,Z2878⟩⟩,⟨⟨Z519,Z4094,Z519,Z519⟩,⟨Z1383,Z4972,Z1383,Z1383⟩,⟨Z2246,Z6046,Z2246,Z2246⟩,⟨(R u124 Z3095 124),(R Z7319 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3465,(R (R Z7477 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4422 u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,Z5273,Z1712,Z1712⟩,⟨Z2522,Z6630,Z2522,Z2522⟩⟩,⟨⟨(R Z193 u84 84),Z3665,Z7602,(R Z193 u84 84)⟩,⟨(R (R Z1116 u24 24) u30 30),Z4693,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨Z1862,Z5460,Z1862,Z1862⟩,⟨(R u62 Z2736 62),Z6857,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z395,Z3879,(R Z7775 u64 64),Z395⟩,⟨(R u29 Z1261 29),Z4849,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2128 109),(R Z5659 u91 91),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u49 Z2913 49),Z7180,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z556,Z4199,Z556,Z556⟩,⟨(R Z1439 u60 60),(R Z4998 u91 91),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u124 Z2274 124),Z6146,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u127 Z3246 127),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3521,(R Z7500 u64 64),(R u65 Z70 65)⟩,⟨(R Z932 u84 84),(R Z4486 u91 91),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1787 u39 39),(R Z5335 u84 84),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2554 113),Z6776,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z276,Z3758,(R Z7637 u24 24),Z276⟩,⟨Z1142,Z4769,Z1142,Z1142⟩,⟨(R u102 Z1968 102),Z5516,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2808 u39 39) u63 63),(R (R (R Z6934 u16 16) u24 24) u80 80),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4006,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1323,Z4922,Z1323,Z1323⟩,⟨Z2177,Z5733,Z2177,Z2177⟩,⟨(R Z2997 u126 126),Z7209,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z581,Z4232,Z581,Z581⟩,⟨(R u93 Z1491 93),(R Z5193 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),Z6254,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3318,(R (R Z7415 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3577,(R Z7530 u64 64),(R u65 Z117 65)⟩,⟨(R (R Z983 u84 84) u91 91),Z4530,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1825,(R Z5376 u84 84),Z1825,Z1825⟩,⟨(R u49 Z2591 49),Z6795,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3810,(R (R Z7681 u24 24) u64 64),(R Z326 u39 39)⟩,⟨Z1179,(R Z4794 u84 84),Z1179,Z1179⟩,⟨Z2030,Z5547,Z2030,Z2030⟩,⟨Z2840,(R Z6991 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z495,(R Z4058 u84 84),Z495,Z495⟩,⟨Z1357,(R Z4946 u84 84),Z1357,Z1357⟩,⟨Z2208,Z5958,Z2208,Z2208⟩,⟨(R u124 Z3079 124),(R (R Z7299 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4294 u84 84),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1582 93),Z5216,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2475,(R (R Z6338 u16 16) u80 80),Z2475,Z2475⟩,⟨Z3352,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3433,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z25 65)⟩,⟨(R Z771 u80 80),(R Z4373 u91 91),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1655 u80 80),(R Z5251 u91 91),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2509 113),Z6506,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z172,Z3635,(R Z7572 u24 24),Z172⟩,⟨(R u29 Z1056 29),Z4655,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1850,Z5438,Z1850,Z1850⟩,⟨(R u124 Z2662 124),Z6836,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z357,Z3855,Z7735,Z357⟩,⟨Z1242,Z4827,Z1242,Z1242⟩,⟨(R u102 Z2071 102),Z5612,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2883,Z7085,Z2883,Z2883⟩⟩,⟨⟨Z529,Z4099,Z529,Z529⟩,⟨Z1413,(R Z4979 u91 91),Z1413,Z1413⟩,⟨Z2253,Z6074,Z2253,Z2253⟩,⟨(R u124 Z3099 124),(R Z7338 u24 24),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3491,(R (R Z7483 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z900,Z4432,Z900,Z900⟩,⟨Z1736,Z5298,Z1736,Z1736⟩,⟨(R u49 Z2526 49),Z6666,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3691,(R Z7611 u64 64),(R u1 Z207 1)⟩,⟨Z1122,Z4734,Z1122,Z1122⟩,⟨Z1866,Z5469,Z1866,Z1866⟩,⟨(R Z2757 u38 38),Z6869,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z402,Z3974,Z7797,Z402⟩,⟨(R u93 Z1286 93),Z4855,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2151,(R Z5668 u91 91),Z2151,Z2151⟩,⟨Z2946,(R (R Z7191 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z562 u91 91),Z4209,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u124 Z1458 124),Z5007,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 Z2280 124),(R (R Z6174 u16 16) u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),(R (R Z7403 u16 16) u80 80),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3528,Z7512,(R u1 Z89 1)⟩,⟨Z941,(R Z4492 u91 91),Z941,Z941⟩,⟨(R u103 Z1796 103),(R Z5347 u84 84),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2558 113),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3762,(R (R Z7642 u24 24) u64 64),(R u102 Z286 102)⟩,⟨Z1146,Z4773,Z1146,Z1146⟩,⟨(R u102 (R Z1973 u101 101) 102),(R Z5525 u91 91),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u103 Z2816 103),(R (R Z6941 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u14 Z465 14),Z4023,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1335,Z4926,Z1335,Z1335⟩,⟨Z2184,Z5743,Z2184,Z2184⟩,⟨(R (R Z3020 u60 60) u63 63),Z7240,(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨(R Z591 u16 16),Z4236,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5197 u84 84),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6282,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3323,(R (R Z7421 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3589,(R Z7538 u64 64),(R u65 Z127 65)⟩,⟨(R Z988 u91 91),Z4535,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1829,(R Z5398 u84 84),Z1829,Z1829⟩,⟨(R u113 Z2605 113),(R Z6805 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z331,Z3818,Z7688,Z331⟩,⟨Z1183,(R Z4801 u91 91),Z1183,Z1183⟩,⟨Z2050,Z5572,Z2050,Z2050⟩,⟨Z2852,(R (R Z7053 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z505,Z4065,Z505,Z505⟩,⟨Z1363,Z4953,Z1363,Z1363⟩,⟨Z2219,Z5974,Z2219,Z2219⟩,⟨(R u124 Z3083 124),(R (R Z7303 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4314,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5223 u91 91),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R (R Z2484 u80 80) u111 111),Z6358,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨Z3372,(R (R Z7438 u16 16) u80 80),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3385,(R (R Z7444 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),Z4341,(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),Z5230,(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2493 49),Z6386,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z141,Z3596,Z7554,Z141⟩,⟨Z998,Z4563,Z998,Z998⟩,⟨Z1834,Z5418,Z1834,Z1834⟩,⟨(R u113 Z2616 113),Z6815,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3829,(R Z7704 u64 64),(R u103 Z336 103)⟩,⟨Z1197,Z4808,Z1197,Z1197⟩,⟨(R u103 (R u102 Z2058 102) 103),(R Z5591 u91 91),(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7069 u16 16) u80 80),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4073 u91 91),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1370,Z4960,Z1370,Z1370⟩,⟨(R Z2237 u111 111),Z6002,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u124 Z3088 124),(R Z7308 u24 24),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3455,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z30 65)⟩,⟨Z830,Z4395,Z830,Z830⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5261,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),Z6546,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z182,Z3644,Z7580,Z182⟩,⟨(R u93 Z1077 93),Z4660,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1855,(R Z5448 u91 91),Z1855,Z1855⟩,⟨(R Z2677 u84 84),Z6842,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3868,Z7748,(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1250 u84 84),Z4834,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u45 Z2084 45),Z5638,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2890,Z7093,Z2890,Z2890⟩⟩,⟨⟨Z538,Z4104,Z538,Z538⟩,⟨Z1419,Z4986,Z1419,Z1419⟩,⟨(R Z2266 u60 60),Z6102,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3104 124),(R Z7352 u64 64),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3500,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z63 65)⟩,⟨Z908,Z4449,Z908,Z908⟩,⟨Z1754,(R Z5322 u84 84),Z1754,Z1754⟩,⟨(R u49 Z2531 49),Z6746,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u14 Z249 14),Z3729,(R Z7622 u64 64),(R u14 Z249 14)⟩,⟨Z1133,(R Z4739 u91 91),Z1133,Z1133⟩,⟨(R (R Z1894 u38 38) u39 39),Z5495,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2773,(R Z6882 u64 64),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z408 1),Z3990,(R Z7826 u64 64),(R u1 Z408 1)⟩,⟨Z1309,Z4883,Z1309,Z1309⟩,⟨(R Z2159 u46 46),(R Z5694 u91 91),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z2970 u60 60),(R (R Z7196 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z568,Z4216,Z568,Z568⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),Z5017,(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61)⟩,⟨(R u124 Z2287 124),Z6194,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z7408 u16 16) u80 80),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3540,Z7522,(R u1 Z100 1)⟩,⟨Z954,Z4513,Z954,Z954⟩,⟨Z1818,(R (R Z5359 u84 84) u91 91),Z1818,Z1818⟩,⟨(R u49 Z2578 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z306,Z3773,(R Z7665 u24 24),Z306⟩,⟨Z1167,Z4780,Z1167,Z1167⟩,⟨(R u103 Z2013 103),Z5535,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2823 103),Z6949,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z475,Z4028,Z475,Z475⟩,⟨Z1348,Z4933,Z1348,Z1348⟩,⟨Z2189,Z5775,Z2189,Z2189⟩,⟨(R u127 (R u124 Z3026 124) 127),(R Z7277 u64 64),(R u127 (R u124 Z3026 124) 127),(R u127 (R u124 Z3026 124) 127)⟩⟩,⟨⟨Z600,(R Z4262 u84 84),Z600,Z600⟩,⟨(R u29 Z1554 29),(R Z5204 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2440,(R (R Z6306 u16 16) u80 80),Z2440,Z2440⟩,⟨Z3328,(R (R (R Z7426 u16 16) u24 24) u80 80),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3399,(R (R Z7450 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z742,Z4349,Z742,Z742⟩,⟨Z1641,Z5237,Z1641,Z1641⟩,⟨(R u49 Z2499 49),Z6414,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z161,Z3616,(R Z7563 u64 64),Z161⟩,⟨Z1005,Z4572,Z1005,Z1005⟩,⟨Z1838,Z5424,Z1838,Z1838⟩,⟨(R Z2649 u60 60),(R Z6821 u24 24),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z343,Z3845,Z7716,Z343⟩,⟨Z1229,Z4815,Z1229,Z1229⟩,⟨(R u103 Z2063 103),Z5598,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2873,(R (R Z7075 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨Z515,Z4082,Z515,Z515⟩,⟨Z1380,(R Z4967 u91 91),Z1380,Z1380⟩,⟨Z2242,(R Z6026 u64 64),Z2242,Z2242⟩,⟨(R u124 Z3092 124),Z7314,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨Z35,Z3462,(R (R Z7472 u16 16) u80 80),Z35⟩,⟨(R u49 (R u1 Z850 1) 49),Z4403,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5270,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),Z6578,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3651,(R Z7587 u64 64),(R Z190 u84 84)⟩,⟨Z1102,Z4676,Z1102,Z1102⟩,⟨Z1859,Z5457,Z1859,Z1859⟩,⟨(R u113 Z2708 113),Z6853,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z389,Z3876,(R Z7762 u64 64),Z389⟩,⟨Z1254,(R Z4843 u91 91),Z1254,Z1254⟩,⟨(R u109 Z2116 109),(R Z5656 u91 91),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2895 49),(R Z7127 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z545,(R Z4191 u84 84),Z545,Z545⟩,⟨Z1427,(R Z4995 u91 91),Z1427,Z1427⟩,⟨Z2270,Z6126,Z2270,Z2270⟩,⟨(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R Z7382 u64 64),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3506,Z7495,(R u65 Z67 65)⟩,⟨Z929,Z4454,Z929,Z929⟩,⟨Z1762,(R Z5330 u84 84),Z1762,Z1762⟩,⟨(R u113 Z2551 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3739,(R Z7634 u24 24),(R u14 Z261 14)⟩,⟨Z1137,Z4745,Z1137,Z1137⟩,⟨(R u102 Z1964 102),Z5511,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2787,Z6918,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z434 65),(R Z4001 u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1317,Z4890,Z1317,Z1317⟩,⟨Z2171,Z5712,Z2171,Z2171⟩,⟨(R u124 Z2987 124),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z575,Z4228,Z575,Z575⟩,⟨(R u93 Z1487 93),Z5042,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),Z6226,(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,⟨(R u124 Z3308 124),(R (R Z7412 u16 16) u80 80),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,Z7527,(R u1 Z104 1)⟩,⟨Z959,Z4526,Z959,Z959⟩,⟨Z1822,(R Z5368 u84 84),Z1822,Z1822⟩,⟨(R u49 Z2588 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3797,(R (R Z7672 u24 24) u64 64),(R Z322 u39 39)⟩,⟨(R Z1172 u24 24),(R Z4789 u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 (R Z2026 u101 101) 103),Z5544,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R u127 (R u103 Z2830 103) 127),Z6957,(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨Z483,Z4032,Z483,Z483⟩,⟨Z1354,(R Z4941 u84 84),Z1354,Z1354⟩,⟨Z2198,Z5843,Z2198,Z2198⟩,⟨(R u124 Z3033 124),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z611,(R Z4275 u84 84),Z611,Z611⟩,⟨(R u29 Z1565 29),Z5211,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z6322 u16 16) u80 80),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3337,(R (R (R Z7430 u16 16) u24 24) u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3418,(R (R Z7454 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R (R Z748 u13 13) u16 16),Z4354,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1650,Z5243,Z1650,Z1650⟩,⟨(R u49 Z2505 49),(R Z6466 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z165,Z3620,(R Z7569 u24 24),Z165⟩,⟨(R Z1015 u24 24),Z4651,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1846,Z5432,Z1846,Z1846⟩,⟨(R Z2653 u60 60),Z6829,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z347,Z3852,(R Z7729 u64 64),Z347⟩,⟨Z1236,Z4821,Z1236,Z1236⟩,⟨(R u102 Z2068 102),Z5604,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2879,Z7082,Z2879,Z2879⟩⟩,⟨⟨Z522,Z4095,Z522,Z522⟩,⟨Z1384,Z4973,Z1384,Z1384⟩,⟨Z2247,(R Z6054 u24 24),Z2247,Z2247⟩,⟨(R u124 Z3096 124),(R Z7320 u24 24),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3467,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4425,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1733 u38 38),Z5292,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2523 49),Z6638,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z194,Z3668,(R Z7604 u64 64),Z194⟩,⟨(R (R Z1117 u24 24) u30 30),Z4694,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z1863,Z5466,Z1863,Z1863⟩,⟨(R u62 Z2743 62),(R Z6862 u64 64),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z398,Z3881,(R Z7781 u64 64),Z398⟩,⟨(R u29 Z1266 29),Z4852,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2133,(R Z5665 u91 91),Z2133,Z2133⟩,⟨(R u113 Z2933 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z559 u91 91),Z4202,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1451,Z5002,Z1451,Z1451⟩,⟨(R u124 Z2276 124),Z6154,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u127 Z3255 127),(R (R Z7400 u16 16) u80 80),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3524,(R Z7501 u24 24),(R u65 Z71 65)⟩,⟨(R Z933 u84 84),(R Z4487 u91 91),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1788 u39 39),(R Z5342 u84 84),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2555 113),(R Z6778 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3759,(R Z7638 u24 24),(R u102 Z277 102)⟩,⟨Z1143,Z4770,Z1143,Z1143⟩,⟨(R u102 Z1969 102),Z5517,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2810 u39 39),(R (R Z6935 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z455,Z4010,Z455,Z455⟩,⟨Z1327,Z4923,Z1327,Z1327⟩,⟨Z2180,Z5734,Z2180,Z2180⟩,⟨Z2999,Z7212,Z2999,Z2999⟩⟩,⟨⟨Z585,Z4233,Z585,Z585⟩,⟨(R u93 Z1493 93),(R Z5194 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125),Z6266,(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125)⟩,⟨Z3319,(R (R Z7416 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3581,Z7532,(R u65 Z118 65)⟩,⟨(R (R Z984 u84 84) u91 91),Z4531,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1826,(R Z5377 u84 84),Z1826,Z1826⟩,⟨(R u113 Z2602 113),Z6800,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z328,Z3811,(R (R Z7684 u24 24) u64 64),Z328⟩,⟨Z1180,(R Z4795 u84 84),Z1180,Z1180⟩,⟨Z2047,Z5566,Z2047,Z2047⟩,⟨Z2841,(R Z7008 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z499,(R Z4059 u84 84),Z499,Z499⟩,⟨Z1358,(R Z4947 u84 84),Z1358,Z1358⟩,⟨Z2209,Z5962,Z2209,Z2209⟩,⟨(R u124 Z3080 124),(R (R Z7300 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z615,(R Z4295 u84 84),Z615,Z615⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5217,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2478,(R (R Z6342 u16 16) u80 80),Z2478,Z2478⟩,⟨Z3355,(R (R Z7434 u16 16) u80 80),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3434,(R (R Z7461 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R (R Z772 u80 80) u111 111),(R Z4374 u91 91),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R Z1656 u80 80),(R Z5252 u91 91),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2510 113),Z6510,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z174,Z3637,(R Z7575 u24 24),Z174⟩,⟨(R u29 Z1057 29),Z4656,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1851,Z5439,Z1851,Z1851⟩,⟨(R u124 Z2665 124),(R Z6838 u64 64),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z360,Z3856,(R Z7740 u64 64),Z360⟩,⟨Z1243,Z4828,Z1243,Z1243⟩,⟨(R u102 Z2072 102),Z5613,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2884,Z7086,Z2884,Z2884⟩⟩,⟨⟨Z530,Z4100,Z530,Z530⟩,⟨Z1414,Z4980,Z1414,Z1414⟩,⟨Z2255,Z6078,Z2255,Z2255⟩,⟨(R u124 Z3100 124),(R Z7341 u24 24),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3493,(R (R Z7484 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z901,Z4442,Z901,Z901⟩,⟨(R Z1737 u38 38),Z5299,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2527 49),Z6694,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3710,Z7612,(R u65 Z221 65)⟩,⟨Z1124,(R Z4735 u84 84),Z1124,Z1124⟩,⟨Z1867,Z5488,Z1867,Z1867⟩,⟨(R u102 Z2763 102),Z6871,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R Z403 u80 80),Z3982,Z7798,(R Z403 u80 80)⟩,⟨(R u93 Z1287 93),Z4861,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2152,(R Z5687 u91 91),Z2152,Z2152⟩,⟨(R u62 Z2952 62),(R (R Z7192 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z563 u91 91),Z4210,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R (R Z1460 u84 84) u91 91),Z5008,(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨(R u124 Z2282 124),Z6178,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),(R (R Z7404 u16 16) u80 80),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3531,Z7515,(R u1 Z90 1)⟩,⟨Z943,(R Z4494 u91 91),Z943,Z943⟩,⟨(R u103 Z1798 103),(R Z5348 u84 84),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2574,(R (R Z6782 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R u102 Z289 102),Z3763,(R (R Z7651 u24 24) u64 64),(R u102 Z289 102)⟩,⟨Z1147,Z4774,Z1147,Z1147⟩,⟨(R u102 (R Z1974 u101 101) 102),(R Z5526 u91 91),(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u127 Z2818 127),(R (R Z6944 u16 16) u80 80),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u14 Z466 14),Z4024,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1341,Z4927,Z1341,Z1341⟩,⟨Z2185,Z5768,Z2185,Z2185⟩,⟨(R (R Z3021 u60 60) u63 63),Z7241,(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨Z593,Z4238,Z593,Z593⟩,⟨(R u93 Z1527 93),(R Z5198 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),Z6286,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3324,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3591,Z7546,(R u65 Z128 65)⟩,⟨Z991,Z4536,Z991,Z991⟩,⟨Z1830,(R Z5399 u84 84),Z1830,Z1830⟩,⟨(R u113 Z2612 113),(R Z6806 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z332,Z3821,Z7690,Z332⟩,⟨Z1184,Z4802,Z1184,Z1184⟩,⟨(R (R Z2052 u38 38) u39 39),Z5573,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R (R Z2862 u24 24) u64 64),Z7054,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z506 u78 78),Z4067,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1364,(R Z4954 u91 91),Z1364,Z1364⟩,⟨Z2224,Z5978,Z2224,Z2224⟩,⟨(R u124 Z3084 124),(R (R Z7304 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4317,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,Z5224,Z1606,Z1606⟩,⟨(R (R Z2485 u80 80) u111 111),Z6362,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,⟨Z3373,(R (R Z7439 u16 16) u80 80),Z3373,Z3373⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37390 ok37390)
