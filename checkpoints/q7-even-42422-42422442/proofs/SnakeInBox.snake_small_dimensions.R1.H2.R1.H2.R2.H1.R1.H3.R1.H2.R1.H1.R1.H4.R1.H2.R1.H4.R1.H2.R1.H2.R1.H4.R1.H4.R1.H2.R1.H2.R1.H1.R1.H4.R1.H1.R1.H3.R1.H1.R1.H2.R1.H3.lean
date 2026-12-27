import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s28311 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277173) (lf 57349) (lf 57349)) (node (lf 8412490009117514285188) (lf 105557411610648) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691389105) (lf 1130534357481406472) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315497005) (lf 129751499767816) (lf 7315497005) (lf 7315497005))) (node (node (lf 13745036271623) (lf 85768349966364) (lf 13745036271623) (lf 13745036271623)) (node (lf 130303739125925) (lf 819747501761806366) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162573) (lf 1153059502846640142) (lf 59928820162573) (lf 59928820162573)) (node (lf 2007225) (lf 129753513033766) (lf 2007225) (lf 2007225))) (node (node (lf 711647915559436422) (lf 98966985932852) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93089501971846011145191444) (lf 139649252048992) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 679963) (lf 16509747227) (lf 679963) (lf 679963)) (node (lf 3408145) (lf 9445795929609149972560) (lf 3408145) (lf 3408145))) (node (node (lf 100066162565254) (lf 92368640786448) (lf 100066162565254) (lf 100066162565254)) (node (lf 516147) (lf 7527136373262611120182) (lf 516147) (lf 516147)) (node (lf 1876069) (lf 1071957876786708536) (lf 1876069) (lf 1876069)) (lf 3547567))) (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 1035927981128999074) (lf 1144026463994478616) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1630403) (lf 1130500272888872972) (lf 1630403) (lf 1630403)) (node (lf 17047609578) (lf 8560226075896518934540) (lf 17047609578) (lf 17047609578))) (node (node (lf 1138699) (lf 10603749406) (lf 1138699) (lf 1138699)) (node (lf 61026184060971) (lf 98966650126366) (lf 61026184060971) (lf 61026184060971)) (node (lf 8707854107422429315212) (lf 1130534358286712852) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2089087) (lf 134152767569976) (lf 2089087) (lf 2089087))) (node (node (lf 10035244958226898321416) (lf 105559559266368) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 31339772796967) (lf 864785692898099244) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321749) (lf 1098968479434702884) (lf 6510321749) (lf 6510321749)) (lf 3440927)) (node (node (lf 1302683) (lf 9664053264) (lf 1302683) (lf 1302683)) (node (lf 2056371) (lf 105558888316992) (lf 2056371) (lf 2056371)) (node (lf 15906676933) (lf 1107993270875504708) (lf 15906676933) (lf 15906676933)) (lf 3408207))) (node (node (node (lf 9463472261) (lf 79170474893328) (lf 9463472261) (lf 9463472261)) (node (lf 128104984289445) (lf 11275567132) (lf 128104984289445) (lf 128104984289445)) (node (lf 126457193447558) (lf 1130537656284774412) (lf 126457193447558) (lf 126457193447558)) (node (lf 7852433461) (lf 135249460641806) (lf 7852433461) (lf 7852433461))) (node (node (lf 81000833945388945089052676) (lf 1376419) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737416622125) (lf 94569274654764) (lf 35737416622125) (lf 35737416622125)) (node (lf 12322920488879004368910) (lf 1130517865746268182) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 9408965512754617893054) (lf 135253889826896) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10134659219) (lf 10939531350) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 1144014369366392878) (lf 135802102669463) (lf 135802102669463)) (node (lf 778327) (lf 1071947981182058534) (lf 778327) (lf 778327)) (lf 3457325)) (node (node (lf 10551960965571011592206) (lf 9664380944) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559221) (lf 17046683734) (lf 12953559221) (lf 12953559221)) (node (lf 16040927463) (lf 1130531063778312272) (lf 16040927463) (lf 16040927463)) (lf 3440987))) (node (node (node (lf 2617434119) (lf 13087014936) (lf 2617434119) (lf 2617434119)) (node (lf 1417261) (lf 100066027552796) (lf 1417261) (lf 1417261)) (node (lf 1712265) (lf 1130504671069667342) (lf 1712265) (lf 1712265)) (node (lf 140204310421687) (lf 7305658333195195957270) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 112711552966797) (lf 1144008874291871788) (lf 112711552966797) (lf 112711552966797)) (node (lf 7717969971) (lf 100066833203254) (lf 7717969971) (lf 7717969971)) (node (lf 12544200348022960848916) (lf 13154607172) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3416479) (lf 9445561724836340236336) (lf 3416479) (lf 3416479))) (node (node (lf 98966046916740) (lf 918813493921251344) (lf 98966046916740) (lf 98966046916740)) (node (lf 1405154423445291032) (lf 819754094670823476) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 942183) (lf 1062946279485440048) (lf 942183) (lf 942183)) (lf 3473719)) (node (node (lf 1351843) (lf 94569274638360) (lf 1351843) (lf 1351843)) (node (lf 8523341871) (lf 10402988040) (lf 8523341871) (lf 8523341871)) (node (lf 24160051302) (lf 1130538761970434152) (lf 24160051302) (lf 24160051302)) (lf 3309923)))) (node (node (node (node (lf 548871) (lf 3277175) (lf 548871) (lf 548871)) (node (lf 30239724199943) (lf 6442827800) (lf 30239724199943) (lf 30239724199943)) (node (lf 869299194305118384) (lf 698136016963354636) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 130307833233580) (lf 91268860657676) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1188959098322862084) (lf 1144021518205829148) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 103915728511117) (lf 11275583518) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939107644646129676) (lf 1130500273425743892) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1908921) (lf 101166881374256) (lf 1908921) (lf 1908921))) (node (node (lf 86871016292486) (lf 107214464090164) (lf 86871016292486) (lf 86871016292486)) (node (lf 103916265447589) (lf 94563771727916) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810635) (lf 17181925504) (lf 1810635) (lf 1810635)) (lf 3522835)) (node (node (lf 31337759301641) (lf 11275468816) (lf 31337759301641) (lf 31337759301641)) (node (lf 11584834534455200006170) (lf 918834385313693750) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 7047258149) (lf 1153059505665212472) (lf 7047258149) (lf 7047258149)) (lf 3293509))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318121824421) (lf 704536) (lf 97318121824421) (lf 97318121824421)) (node (lf 11953940565911115702338) (lf 1130511268005314572) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7986913395) (lf 6051207674188580175886) (lf 7986913395) (lf 7986913395))) (node (node (lf 11476770955) (lf 107213927809068) (lf 11476770955) (lf 11476770955)) (node (lf 61026184060943) (lf 864777995645616158) (lf 61026184060943) (lf 61026184060943)) (node (lf 6376005703) (lf 1153059503249293332) (lf 6376005703) (lf 6376005703)) (node (lf 14093889002893308969054) (lf 114362363281476) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 114908697059469) (lf 112163272949836) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424767508519) (lf 112161729380396) (lf 65424767508519) (lf 65424767508519)) (node (lf 6241820749) (lf 1130500274633703462) (lf 6241820749) (lf 6241820749)) (lf 3178789)) (node (node (lf 10478164980977407000588) (lf 98965710602256) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9224227824150015983770) (lf 12885688384) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15369543845) (lf 1044943975603830854) (lf 15369543845) (lf 15369543845)) (lf 3375445))) (node (node (node (lf 10000375941) (lf 13087408144) (lf 10000375941) (lf 10000375941)) (node (lf 128104984289417) (lf 94568469331996) (lf 128104984289417) (lf 128104984289417)) (node (lf 13356277897) (lf 698139315632504846) (lf 13356277897) (lf 13356277897)) (node (lf 134706416615604) (lf 96766955749396) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 112709673787531) (lf 94568939110444) (lf 112709673787531) (lf 112709673787531)) (node (lf 1369121227842879504) (lf 1144008874627416108) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6510223377) (lf 1071941933532561430) (lf 6510223377) (lf 6510223377)) (node (lf 70927023611969) (lf 134156257230956) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1220629) (lf 786467) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 12885426222) (lf 135801968320663) (lf 135801968320663)) (node (lf 778271) (lf 1107976778201088038) (lf 778271) (lf 778271)) (lf 3457327)) (node (node (lf 105014031999119) (lf 774704900767711256) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685058205) (lf 137998775836694) (lf 12685058205) (lf 12685058205)) (node (lf 16577847527) (lf 1098992668690514000) (lf 16577847527) (lf 16577847527)) (lf 3318163))) (node (node (node (lf 9597689991) (lf 139648916504600) (lf 9597689991) (lf 9597689991)) (node (lf 26941055082509) (lf 864776896133988380) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 1130512367651176462) (lf 1663051) (lf 1663051)) (node (lf 2023669) (lf 96768029491236) (lf 2023669) (lf 2023669))) (node (node (lf 7527046286980976582794) (lf 105564055535662) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16308936883) (lf 105564391342144) (lf 16308936883) (lf 16308936883)) (node (lf 65427317907527) (lf 16845946950) (lf 65427317907527) (lf 65427317907527)) (node (lf 3547567) (lf 9445624779629170049080) (lf 3547567) (lf 3547567))) (node (node (lf 30238650343447) (lf 5829873768000938803216) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639157) (lf 864790090273521716) (lf 12416639157) (lf 12416639157)) (node (lf 1925349) (lf 1098975076504469552) (lf 1925349) (lf 1925349)) (lf 3359035)) (node (node (lf 1351717) (lf 11275075608) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 792718755695558664) (lf 17114341567) (lf 17114341567)) (node (lf 7449976939) (lf 1130537662727225452) (lf 7449976939) (lf 7449976939)) (lf 3260777)))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (node (lf 10847144912193109418018) (lf 100061329932312) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1153027620231119024) (lf 698140415009931276) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 130307430383788) (lf 134149814779916) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 92918464454791) (lf 89620801241118) (lf 92918464454791) (lf 92918464454791)) (node (lf 6936768500368374268044) (lf 9371720695450234617886) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 891797948303196180) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056427) (lf 129754184122416) (lf 2056427) (lf 2056427))) (node (node (lf 44531361898509) (lf 864791188510081078) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322458773) (lf 7527082324569524437036) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827019) (lf 1130511269615927332) (lf 1827019) (lf 1827019)) (lf 3375389)) (node (node (lf 1261038683667218452) (lf 774698307187736592) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1548443) (lf 12214517814) (lf 1548443) (lf 1548443)) (node (lf 7852564549) (lf 1044942876092203076) (lf 7852564549) (lf 7852564549)) (lf 3293511))) (node (node (node (lf 2483101701) (lf 107213659176976) (lf 2483101701) (lf 2483101701)) (node (lf 101716705222823) (lf 711654506118758428) (lf 101716705222823) (lf 101716705222823)) (node (lf 15369609413) (lf 1130517865075179532) (lf 15369609413) (lf 15369609413)) (node (lf 16443662515) (lf 90169483231246) (lf 16443662515) (lf 16443662515))) (node (node (lf 24740957888523) (lf 100066833752118) (lf 24740957888523) (lf 24740957888523)) (node (lf 61026049777679) (lf 112160789856286) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449698375) (lf 792718756635082774) (lf 7449698375) (lf 7449698375)) (node (lf 14093884494345342271550) (lf 129755660517446) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 97316510998665) (lf 13691543628) (lf 97316510998665) (lf 97316510998665)) (node (lf 34638307581975) (lf 11543511084) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241755165) (lf 891803996086911014) (lf 6241755165) (lf 6241755165)) (lf 3309861)) (node (node (lf 103914386137229) (lf 100065222246416) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575901) (lf 13690912844) (lf 4362575901) (lf 4362575901)) (node (lf 7047274567) (lf 1071965573368102982) (lf 7047274567) (lf 7047274567)) (lf 3539285))) (node (node (node (lf 13221666949) (lf 94568939094040) (lf 13221666949) (lf 13221666949)) (node (lf 8560118005452542083208) (lf 85767544487964) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1630345) (lf 10403037198) (lf 1630345) (lf 1630345)) (node (lf 69826975031351) (lf 140747421515796) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 95117487743109) (lf 819749701120606252) (lf 95117487743109) (lf 95117487743109)) (node (lf 106114751766673) (lf 11274977326) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839167571) (lf 16845668388) (lf 5839167571) (lf 5839167571)) (node (lf 3162371) (lf 140753461313646) (lf 3162371) (lf 3162371))) (node (node (lf 46731190542357) (lf 17046683683) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076626847213796245654) (lf 688174) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12987084341976450695248) (lf 882802294390292528) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3244337)) (node (node (lf 999903581552459926) (lf 85768349646872) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592311) (lf 138004547862555) (lf 4362592311) (lf 4362592311)) (node (lf 16577781927) (lf 1153059507275825232) (lf 16577781927) (lf 16577781927)) (lf 3473761))) (node (node (node (lf 10134610055) (lf 878296495806578716) (lf 10134610055) (lf 10134610055)) (node (lf 59926403915789) (lf 10469670940) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 1130531059349127182) (lf 13758980235) (lf 13758980235)) (node (lf 2023657) (lf 129753378816036) (lf 2023657) (lf 2023657))) (node (node (lf 25840603766799) (lf 376867) (lf 25840603766799) (lf 25840603766799)) (node (lf 29140480991253) (lf 112161461026892) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104422856248672278) (lf 16846225512) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293449) (lf 8560226106682844512324) (lf 3293449) (lf 3293449))) (node (node (lf 47832446984211) (lf 85771570872336) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115288703145) (lf 112162266251316) (lf 106115288703145) (lf 106115288703145)) (node (lf 1892547) (lf 882806692436803640) (lf 1892547) (lf 1892547)) (lf 3522875)) (node (node (lf 99517413531813) (lf 819749693805658136) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581121) (lf 1130511267736879112) (lf 1581121) (lf 1581121)) (node (lf 16040943819) (lf 1130538762373087342) (lf 16040943819) (lf 16040943819)) (lf 3506539)))) (node (node (node (node (lf 1204359) (lf 3473789) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 105559559241752) (lf 127005875314855) (lf 127005875314855)) (node (lf 581699) (lf 738675560435449868) (lf 581699) (lf 581699)) (node (lf 69826438291503) (lf 9445480640251838119948) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9731907717) (lf 86867056287774) (lf 9731907717) (lf 9731907717)) (node (lf 8707709974640019669132) (lf 1144001175226794014) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 1044920335634071572) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1711438234930479164) (lf 108863999754296) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 26939175837705) (lf 12215148598) (lf 26939175837705) (lf 26939175837705)) (node (lf 9002839869819446395028) (lf 9371756731943835041836) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056395) (lf 1130531060825522212) (lf 2056395) (lf 2056395)) (lf 3490077)) (node (node (lf 253979) (lf 819734300642885648) (lf 253979) (lf 253979)) (node (lf 1564827) (lf 139650191573046) (lf 1564827) (lf 1564827)) (node (lf 16443580645) (lf 1071964473856475204) (lf 16443580645) (lf 16443580645)) (lf 3440973))) (node (node (node (lf 4630618117) (lf 89619861717008) (lf 4630618117) (lf 4630618117)) (node (lf 128105521160359) (lf 819747501627588636) (lf 128105521160359) (lf 128105521160359)) (node (lf 6912925767) (lf 1130533258238197772) (lf 6912925767) (lf 6912925767)) (node (lf 2007157) (lf 114358739402766) (lf 2007157) (lf 2007157))) (node (node (lf 42334217707533) (lf 13087604820) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943850287122169870) (lf 1144001175227121694) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7449665551) (lf 1130511268676403222) (lf 7449665551) (lf 7449665551)) (node (lf 9445881521099734106334) (lf 127557308317776) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 936845489248256140) (lf 10939531348) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 101717107957927) (lf 12080021550) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510338135) (lf 1044926383417786406) (lf 6510338135) (lf 6510338135)) (lf 3309863)) (node (node (lf 990895282651873420) (lf 918813495263854608) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 499765) (lf 786516) (lf 499765) (lf 499765)) (node (lf 7449927719) (lf 1107994370387132486) (lf 7449927719) (lf 7449927719)) (lf 3473751))) (node (node (node (lf 1543577607) (lf 100066497314840) (lf 1543577607) (lf 1543577607)) (node (lf 3154485291) (lf 98966515908636) (lf 3154485291) (lf 3154485291)) (node (lf 1908933) (lf 1130494775464869902) (lf 1908933) (lf 1908933)) (node (lf 17114783987) (lf 129752439291926) (lf 17114783987) (lf 17114783987))) (node (node (lf 112711552868493) (lf 94564442988588) (lf 112711552868493) (lf 112711552868493)) (node (lf 105564995911824) (lf 918833291304992820) (lf 105564995911824) (lf 105564995911824)) (node (lf 64327135158293) (lf 11812429872) (lf 64327135158293) (lf 64327135158293)) (node (lf 3285391) (lf 9445561718239270469668) (lf 3285391) (lf 3285391))) (node (node (lf 99516339626117) (lf 711647907975200784) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558581) (lf 786478) (lf 35737953558581) (lf 35737953558581)) (node (lf 1585337444088922192) (lf 936845489918836784) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3506485)) (node (node (lf 303139) (lf 86864505847832) (lf 303139) (lf 303139)) (node (lf 4228309039) (lf 1130480481410842632) (lf 4228309039) (lf 4228309039)) (node (lf 197919140266084) (lf 1130534363923857512) (lf 197919140266084) (lf 197919140266084)) (lf 3162467))) (node (node (node (lf 13355901063) (lf 810737553593761820) (lf 13355901063) (lf 13355901063)) (node (lf 90673421238057828838834188) (lf 1144000075715575836) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 42336231399437) (lf 1130534357884059662) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105589) (lf 96768163708966) (lf 2105589) (lf 2105589))) (node (node (lf 81604190059559036492267526) (lf 139648916504622) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 31339638464533) (lf 1376340) (lf 31339638464533) (lf 31339638464533)) (node (lf 761931) (lf 15973179502) (lf 761931) (lf 761931)) (node (lf 3522827) (lf 8781713137456840015942) (lf 3522827) (lf 3522827))) (node (node (lf 819742003734659206) (lf 7084261372214724771856) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 516157) (lf 1144013269855027252) (lf 516157) (lf 516157)) (node (lf 1925283) (lf 936849887965347896) (lf 1925283) (lf 1925283)) (lf 3440961)) (node (node (lf 99517413499013) (lf 94564442800152) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806492703664705601592) (lf 1130531058946473992) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315742797) (lf 6124994647185017716744) (lf 7315742797) (lf 7315742797)) (lf 3482023))))) (node (node (node (node (node (lf 286725) (lf 3309941) (lf 286725) (lf 286725)) (node (lf 8412526037914533249156) (lf 112155286683672) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197744817) (lf 1130537656016338952) (lf 141300197744817) (lf 141300197744817)) (node (lf 13429720636300764741676) (lf 135249057988616) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 13745036271621) (lf 10940022812) (lf 13745036271621) (lf 13745036271621)) (node (lf 103915728511141) (lf 864783498035593246) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928551661581) (lf 738675560972320788) (lf 59928551661581) (lf 59928551661581)) (node (lf 2105577) (lf 134151559610406) (lf 2105577) (lf 2105577))) (node (node (lf 79174434898054) (lf 98962489376803) (lf 79174434898054) (lf 79174434898054)) (node (lf 93091568025198314593337364) (lf 17047027838) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 614427) (lf 16510050422) (lf 614427) (lf 614427)) (lf 3457297)) (node (node (lf 819742003734659206) (lf 819747500822282256) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 516139) (lf 864791189785149494) (lf 516139) (lf 516139)) (node (lf 7315726437) (lf 1130534360702631992) (lf 7315726437) (lf 7315726437)) (lf 3178821))) (node (node (node (lf 1597579) (lf 3408255) (lf 1597579) (lf 1597579)) (node (lf 1035920284480454790) (lf 688152) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663171) (lf 828747552983023628) (lf 1663171) (lf 1663171)) (node (lf 17047609574) (lf 8707800028486463782924) (lf 17047609574) (lf 17047609574))) (node (node (lf 1006739467) (lf 13087522846) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994343) (lf 7527091324072197799966) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854109071898083468) (lf 1098963531162615828) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 70927023792239) (lf 135252279214136) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 10035389090457605750796) (lf 12886237248) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 65424767508531) (lf 105564659515436) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510321741) (lf 1107975678689460260) (lf 6510321741) (lf 6510321741)) (lf 3473695)) (node (node (lf 1269907) (lf 1143993478645399568) (lf 1269907) (lf 1269907)) (node (lf 1400987) (lf 12885590080) (lf 1400987) (lf 1400987)) (node (lf 15906676901) (lf 1130538759554515012) (lf 15906676901) (lf 15906676901)) (lf 3440975))) (node (node (node (lf 10000343173) (lf 79171280199696) (lf 10000343173) (lf 10000343173)) (node (lf 101716168319113) (lf 1144006674798854172) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027382981) (lf 1107970729880502284) (lf 14027382981) (lf 14027382981)) (node (lf 13724904574675183108148) (lf 8781713106670514438158) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 81000834017446539126980612) (lf 1597608) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941189365777) (lf 918828893258481708) (lf 26941189365777) (lf 26941189365777)) (node (lf 1712209) (lf 1044920335768289302) (lf 1712209) (lf 1712209)) (node (lf 2105473) (lf 140751448047696) (lf 2105473) (lf 2105473))) (node (node (lf 12013707411) (lf 13087014998) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 918839882200645678) (lf 100617327796375) (lf 100617327796375)) (node (lf 8523604055) (lf 1130534359494672422) (lf 8523604055) (lf 8523604055)) (lf 3506477)) (node (node (lf 10551960982613777399830) (lf 9664462864) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559213) (lf 17046683744) (lf 12953559213) (lf 12953559213)) (node (lf 16577798375) (lf 1130533262801600592) (lf 16577798375) (lf 16577798375)) (lf 3473755))) (node (node (node (lf 4764917767) (lf 1335320) (lf 4764917767) (lf 4764917767)) (node (lf 26941055131685) (lf 9371765730346996776988) (lf 26941055131685) (lf 26941055131685)) (node (lf 15638077577) (lf 882790748645785614) (lf 15638077577) (lf 15638077577)) (node (lf 140204310323383) (lf 9445480645749396258838) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 6346382602072256233604) (lf 1144021519279570988) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 92487031301390908245950482) (lf 12215189558) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12544308438262509879316) (lf 16845930564) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3449251) (lf 8560226095687728234544) (lf 3449251) (lf 3449251))) (node (node (lf 810733704834072708) (lf 79171279847440) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1405158271937331224) (lf 100067638165556) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 843843) (lf 1130533260654116912) (lf 843843) (lf 843843)) (lf 3506487)) (node (node (lf 1368227) (lf 11274666008) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 16845438984) (lf 8523341855) (lf 8523341855)) (node (lf 24160051300) (lf 1153059508886437992) (lf 24160051300) (lf 24160051300)) (lf 3178857)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 376856) (lf 56628540203047) (lf 56628540203047)) (node (lf 9445602264933595545776) (lf 1130481581190922252) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1067481769849749676) (lf 96766418878476) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1188963496369373188) (lf 107213659291678) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130304007577741) (lf 1144006674933071902) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871749) (lf 1130504671472320532) (lf 130305886871749) (lf 130305886871749)) (node (lf 1153056760913526968) (lf 107763951239216) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1187857) (lf 12080930868) (lf 1187857) (lf 1187857)) (node (lf 101716973625493) (lf 11543101484) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056413) (lf 747687708499165220) (lf 2056413) (lf 2056413)) (lf 3408153)) (node (node (lf 31337759285257) (lf 6641602564839673528336) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564861) (lf 918834385984782390) (lf 1564861) (lf 1564861)) (node (lf 7852630117) (lf 891820488761327684) (lf 7852630117) (lf 7852630117)) (lf 3342661))) (node (node (node (lf 1089541) (lf 3539327) (lf 1089541) (lf 1089541)) (node (lf 101716168335525) (lf 786456) (lf 101716168335525) (lf 101716168335525)) (node (lf 11953868503918561476612) (lf 891797947766325260) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 13651122103080490516530) (lf 6493929531958414721038) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 11476787339) (lf 11275624494) (lf 11476787339) (lf 11476787339)) (node (lf 25841409253391) (lf 864777996316704798) (lf 25841409253391) (lf 25841409253391)) (node (lf 7449747527) (lf 738675561106538518) (lf 7449747527) (lf 7449747527)) (node (lf 14093889002893308969022) (lf 135253084520516) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 97316511015049) (lf 112155958018083) (lf 97316511015049) (lf 97316511015049)) (node (lf 65424767508503) (lf 94564443127852) (lf 65424767508503) (lf 65424767508503)) (node (lf 761941) (lf 1130504672680280102) (lf 761941) (lf 761941)) (lf 3195173)) (node (node (lf 10478164998020038606868) (lf 7084369458605781860368) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548349) (lf 1144019866924875840) (lf 1548349) (lf 1548349)) (node (lf 1892455) (lf 1130531063107223622) (lf 1892455) (lf 1892455)) (lf 3391829))) (node (node (node (lf 11074117765) (lf 89620666875928) (lf 11074117765) (lf 11074117765)) (node (lf 6789194545579406164104) (lf 9371720694350722990108) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1712327) (lf 1130484879860072462) (lf 1712327) (lf 1712327)) (node (lf 2023543) (lf 129752305074196) (lf 2023543) (lf 2023543))) (node (node (lf 95118293049483) (lf 107213926809644) (lf 95118293049483) (lf 95118293049483)) (node (lf 1369129474381414416) (lf 98967321215022) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 53331750395921) (lf 1130534358420930582) (lf 53331750395921) (lf 53331750395921)) (node (lf 8657838145) (lf 135255768875116) (lf 8657838145) (lf 8657838145))) (node (node (lf 15944596496403) (lf 1335392) (lf 15944596496403) (lf 15944596496403)) (node (lf 7010591510958326464662) (lf 112155958018094) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8523603999) (lf 1130538757541249062) (lf 8523603999) (lf 8523603999)) (lf 3506479)) (node (node (lf 122606218043535) (lf 85764994203672) (lf 122606218043535) (lf 122606218043535)) (node (lf 12684992669) (lf 2056219) (lf 12684992669) (lf 12684992669)) (node (lf 16040911047) (lf 1130537660848177232) (lf 16040911047) (lf 16040911047)) (lf 3375457))) (node (node (node (lf 10134560903) (lf 92369916755996) (lf 10134560903) (lf 10134560903)) (node (lf 59926672416805) (lf 105563585773596) (lf 59926672416805) (lf 59926672416805)) (node (lf 630859) (lf 936833944174329870) (lf 630859) (lf 630859)) (node (lf 16577896633) (lf 101166076067876) (lf 16577896633) (lf 16577896633))) (node (node (lf 7527046286980775231620) (lf 112161125400622) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8929043885775664726162) (lf 12886278208) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426780905495) (lf 13959913552) (lf 65426780905495) (lf 65426780905495)) (node (lf 3358983) (lf 8707800052675719594040) (lf 3358983) (lf 3358983))) (node (node (lf 47830836387863) (lf 756690508969115664) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115288719529) (lf 864790090944610356) (lf 106115288719529) (lf 106115288719529)) (node (lf 1876163) (lf 1107982275759226928) (lf 1876163) (lf 1876163)) (lf 3391803)) (node (node (lf 10773348927599370608674) (lf 1376280) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12819292319) (lf 1130500272620437512) (lf 12819292319) (lf 12819292319)) (node (lf 7449960523) (lf 1153059509154873452) (lf 7449960523) (lf 7449960523)) (lf 3309929)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (node (lf 10847144907794593103878) (lf 100062001020952) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1153027620096901296) (lf 1130485979237498892) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1957999) (lf 135249326424076) (lf 1957999) (lf 1957999))) (node (node (lf 9731907719) (lf 810737553727979550) (lf 9731907719) (lf 9731907719)) (node (lf 8707709976289488486564) (lf 864777994169073694) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629957) (lf 1130512368053829652) (lf 130306960629957) (lf 130306960629957)) (node (lf 8658002029) (lf 134152230699056) (lf 8658002029) (lf 8658002029))) (node (node (lf 26939175854089) (lf 918834390481076278) (lf 26939175854089) (lf 26939175854089)) (node (lf 6936804533563976614036) (lf 810742496564248620) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056415) (lf 891802896575283236) (lf 2056415) (lf 2056415)) (lf 3391773)) (node (node (lf 1261038683667218440) (lf 94567664025616) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 2056381) (lf 1144014369366655030) (lf 2056381) (lf 2056381)) (node (lf 7852564517) (lf 1130531062973005892) (lf 7852564517) (lf 7852564517)) (lf 3342663))) (node (node (node (lf 4630585349) (lf 774708755769425936) (lf 4630585349) (lf 4630585349)) (node (lf 97318121824393) (lf 7084261378811794538524) (lf 97318121824393) (lf 97318121824393)) (node (lf 13758931077) (lf 1044920335097200652) (lf 13758931077) (lf 13758931077)) (node (lf 16577880275) (lf 96766553096206) (lf 16577880275) (lf 16577880275))) (node (node (lf 42333143932939) (lf 107214598897718) (lf 42333143932939) (lf 42333143932939)) (node (lf 91276186993368266130636814) (lf 10603888670) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5033746447) (lf 1130500273559961622) (lf 5033746447) (lf 5033746447)) (node (lf 141304358953199) (lf 130855172161606) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 114910844559501) (lf 13691805772) (lf 114910844559501) (lf 114910844559501)) (node (lf 65424633159703) (lf 139649520484396) (lf 65424633159703) (lf 65424633159703)) (node (lf 761885) (lf 1130512369261789222) (lf 761885) (lf 761885)) (lf 3326245)) (node (node (lf 846763051944411276) (lf 9371765723749927010320) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 532541) (lf 13690994764) (lf 532541) (lf 532541)) (node (lf 7047274535) (lf 1130534361642156102) (lf 7047274535) (lf 7047274535)) (lf 3359063))) (node (node (node (lf 13221798021) (lf 107213926793240) (lf 13221798021) (lf 13221798021)) (node (lf 8560118009301034123400) (lf 10469359644) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1712325) (lf 738675560569667598) (lf 1712325) (lf 1712325)) (node (lf 13798732086116386390102) (lf 96767089967126) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 112709673787525) (lf 918828892922937388) (lf 112709673787525) (lf 112709673787525)) (node (lf 106114751733905) (lf 11275075630) (lf 106114751733905) (lf 106114751733905)) (node (lf 7718232147) (lf 11141341222) (lf 7718232147) (lf 7718232147)) (node (lf 3187075) (lf 135256305746036) (lf 3187075) (lf 3187075))) (node (node (lf 46732801155093) (lf 17046986878) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651826838) (lf 139646433132590) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401457348688) (lf 1130511270421233712) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3162419)) (node (node (lf 999903581552459918) (lf 10469212184) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592303) (lf 138005084799003) (lf 4362592303) (lf 4362592303)) (node (lf 15503777959) (lf 1062977065811017832) (lf 15503777959) (lf 15503777959)) (lf 3490145))) (node (node (node (lf 11208351879) (lf 89620667023388) (lf 11208351879) (lf 11208351879)) (node (lf 90671650296583557193433100) (lf 10469687324) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1679437) (lf 1062934733740933134) (lf 1679437) (lf 1679437)) (node (lf 16577798329) (lf 134151425392676) (lf 16577798329) (lf 16577798329))) (node (node (lf 2080514063) (lf 1335342) (lf 2080514063) (lf 2080514063)) (node (lf 64324987412517) (lf 112161461108812) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038389123694614) (lf 15838576667) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3326217) (lf 8707800059272789360708) (lf 3326217) (lf 3326217))) (node (node (lf 47832447049751) (lf 756691608480759824) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526453) (lf 12080283700) (lf 12953526453) (lf 12953526453)) (node (lf 1892515) (lf 1130511270958104632) (lf 1892515) (lf 1892515)) (lf 3350935)) (node (node (lf 95119098552453) (lf 918828887084204056) (lf 95119098552453) (lf 95119098552453)) (node (lf 70922862534705) (lf 891797947497889800) (lf 70922862534705) (lf 70922862534705)) (node (lf 16040943787) (lf 1153059509289091182) (lf 16040943787) (lf 16040943787)) (lf 3244397)))) (node (node (node (node (lf 1335431) (lf 3506557) (lf 1335431) (lf 1335431)) (node (lf 127004935774343) (lf 12885426200) (lf 127004935774343) (lf 127004935774343)) (node (lf 614467) (lf 747682759690207244) (lf 614467) (lf 614467)) (node (lf 8523735087) (lf 7674638245168773726220) (lf 8523735087) (lf 8523735087))) (node (node (lf 11342520453) (lf 107212987613214) (lf 11342520453) (lf 11342520453)) (node (lf 8707709976289488437388) (lf 7084360459103108497438) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8117504253868195217548) (lf 1130531059751780372) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1711438234930348092) (lf 114361557975096) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 44531361882121) (lf 12214362166) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002857884217955877012) (lf 819749696624312364) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1663131) (lf 1062939682415673380) (lf 1663131) (lf 1663131)) (lf 3522845)) (node (node (lf 221203) (lf 918813493921431568) (lf 221203) (lf 221203)) (node (lf 2056383) (lf 918839882737614912) (lf 2056383) (lf 2056383)) (node (lf 15638241477) (lf 1130534361507938372) (lf 15638241477) (lf 15638241477)) (lf 3457357))) (node (node (node (lf 2483200005) (lf 819744752043212816) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402121) (lf 918826693429919772) (lf 128104447402121) (lf 128104447402121)) (node (lf 5839052807) (lf 1071941932861472780) (lf 5839052807) (lf 5839052807)) (node (lf 7852679253) (lf 129751902421006) (lf 7852679253) (lf 7852679253))) (node (node (lf 42333143932933) (lf 11275624534) (lf 42333143932933) (lf 42333143932933)) (node (lf 91277957943850287122137102) (lf 10603986974) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12322920488879407054918) (lf 891797948437413910) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 9445881521099734106302) (lf 129756331606096) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 936845489248256136) (lf 13087014996) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 101717107957911) (lf 918834384642424878) (lf 101717107957911) (lf 101717107957911)) (node (lf 794719) (lf 1130531060959739942) (lf 794719) (lf 794719)) (lf 3326247)) (node (node (lf 8117414155484147122316) (lf 112159850332176) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094009373) (lf 139646433230932) (lf 4094009373) (lf 4094009373)) (node (lf 7986798663) (lf 1130538759688732742) (lf 7986798663) (lf 7986798663)) (lf 3490135))) (node (node (node (lf 2617319431) (lf 112163272884248) (lf 2617319431) (lf 2617319431)) (node (lf 11611234443) (lf 9371756723147742019612) (lf 11611234443) (lf 11611234443)) (node (lf 1613961) (lf 792718756098211854) (lf 1613961) (lf 1613961)) (node (lf 16577880247) (lf 130851950936086) (lf 16577880247) (lf 16577880247))) (node (node (lf 95118293049477) (lf 11543085091) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466419) (lf 98967321575476) (lf 1466419) (lf 1466419)) (node (lf 64327672045637) (lf 16845766704) (lf 64327672045637) (lf 64327672045637)) (node (lf 3293443) (lf 9445525690541763067942) (lf 3293443) (lf 3293443))) (node (node (lf 810733704834072708) (lf 92368640606224) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 31339772813337) (lf 139646433230894) (lf 31339772813337) (lf 31339772813337)) (node (lf 1585337444088905808) (lf 1130517867491098672) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 3359031)) (node (node (lf 319523) (lf 810734797835190296) (lf 319523) (lf 319523)) (node (lf 4228309023) (lf 1130481580922486792) (lf 4228309023) (lf 4228309023)) (node (lf 197919140266084) (lf 1099005862830047336) (lf 197919140266084) (lf 197919140266084)) (lf 3195235))) (node (node (node (lf 13356032135) (lf 819744752848519196) (lf 13356032135) (lf 13356032135)) (node (lf 97318390292645) (lf 139648446742556) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551710733) (lf 1098963530759962638) (lf 59928551710733) (lf 59928551710733)) (node (lf 17248985273) (lf 107763280150566) (lf 17248985273) (lf 17248985273))) (node (node (lf 87420906365067) (lf 819754099167117364) (lf 87420906365067) (lf 87420906365067)) (node (lf 64325255864357) (lf 11275075670) (lf 64325255864357) (lf 64325255864357)) (node (lf 761883) (lf 16846274670) (lf 761883) (lf 761883)) (node (lf 3195149) (lf 8707908152260916215888) (lf 3195149) (lf 3195149))) (node (node (lf 86871553228934) (lf 7526983229984559317008) (lf 86871553228934) (lf 86871553228934)) (node (lf 499763) (lf 12080382004) (lf 499763) (lf 499763)) (node (lf 1990851) (lf 1130517868027969592) (lf 1990851) (lf 1990851)) (lf 3473729)) (node (node (lf 125906229502117) (lf 11543085080) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806492703664705601584) (lf 1062934733338279944) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7315742765) (lf 7305586267904576503816) (lf 7315742765) (lf 7315742765)) (lf 3424627))))) (node (node (node (node (node (lf 90119) (lf 3211639) (lf 90119) (lf 90119)) (node (lf 8412526040113556504708) (lf 5637521432) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557171377) (lf 1130538755527983112) (lf 106115557171377) (lf 106115557171377)) (node (lf 130307900154029) (lf 7305658325498614562824) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9739988966106397196292) (lf 10469531676) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318390243469) (lf 918826693564137502) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344237589254090412032012) (lf 747682760227078164) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17248886969) (lf 135251071254566) (lf 17248886969) (lf 17248886969))) (node (node (lf 86871083442314) (lf 98966986031156) (lf 86871083442314) (lf 86871083442314)) (node (lf 101716973740197) (lf 810742494416715820) (lf 101716973740197) (lf 101716973740197)) (node (lf 12765570287955020955674) (lf 16846340214) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3490065)) (node (node (lf 13745439023113) (lf 918826692624613392) (lf 13745439023113) (lf 13745439023113)) (node (lf 516123) (lf 864791190456238134) (lf 516123) (lf 516123)) (node (lf 7852597349) (lf 1130537659237564472) (lf 7852597349) (lf 7852597349)) (lf 3195205))) (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (node (lf 8486322021408760414342) (lf 139646433132568) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1728707) (lf 1130504670935449612) (lf 1728707) (lf 1728707)) (node (lf 139654017663206) (lf 8781587004781436207116) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 80396297311661228071944203) (lf 1144003926154002462) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 26941189316623) (lf 100066161770526) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436432455) (lf 1130537656821645332) (lf 5436432455) (lf 5436432455)) (node (lf 69826975227999) (lf 140749837434936) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 79724190736521) (lf 13087801408) (lf 79724190736521) (lf 79724190736521)) (node (lf 34638441930791) (lf 918828887621337132) (lf 34638441930791) (lf 34638441930791)) (node (lf 794717) (lf 1153011673150554139) (lf 794717) (lf 794717)) (lf 3490079)) (node (node (lf 1269899) (lf 7084360451406527102992) (lf 1269899) (lf 1269899)) (node (lf 2056363) (lf 105559559422016) (lf 2056363) (lf 2056363)) (node (lf 16443547845) (lf 1153059506470518852) (lf 16443547845) (lf 16443547845)) (lf 3457359))) (node (node (node (lf 11074084997) (lf 107212048171024) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160357) (lf 6641602571436743295004) (lf 128105521160357) (lf 128105521160357)) (node (lf 1630405) (lf 1130538755796418572) (lf 1630405) (lf 1630405)) (node (lf 16443662517) (lf 82473304375316) (lf 16443662517) (lf 16443662517))) (node (node (lf 86321394720907) (lf 139651064332414) (lf 86321394720907) (lf 86321394720907)) (node (lf 35737416622097) (lf 94569275064364) (lf 35737416622097) (lf 35737416622097)) (node (lf 6510223437) (lf 1130531059885998102) (lf 6510223437) (lf 6510223437)) (node (lf 8658083937) (lf 135255500439656) (lf 8658083937) (lf 8658083937))) (node (node (lf 12013723795) (lf 704579) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418967) (lf 105558888153134) (lf 135801968418967) (lf 135801968418967)) (node (lf 6376054815) (lf 1098969578946330662) (lf 6376054815) (lf 6376054815)) (lf 3359023)) (node (node (lf 10551960982613777399822) (lf 1143993478645809168) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559197) (lf 137997836312584) (lf 12953559197) (lf 12953559197)) (node (lf 15638257863) (lf 1071971070926241872) (lf 15638257863) (lf 15638257863)) (lf 3490139))) (node (node (node (lf 4765048839) (lf 548888) (lf 4765048839) (lf 4765048839)) (node (lf 59926403964965) (lf 7527136358968959959068) (lf 59926403964965) (lf 59926403964965)) (node (lf 1908873) (lf 1130511268139532302) (lf 1908873) (lf 1908873)) (node (lf 1144050111280365750) (lf 9445525681745670045718) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 7526974222789667537028) (lf 98966985670702) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282405043) (lf 1144014372185554998) (lf 12282405043) (lf 12282405043)) (node (lf 65426781003847) (lf 13288128539) (lf 65426781003847) (lf 65426781003847)) (node (lf 3482023) (lf 8707800048277673082928) (lf 3482023) (lf 3482023))) (node (node (lf 98966516703364) (lf 9663873040) (lf 98966516703364) (lf 98966516703364)) (node (lf 106115288719541) (lf 9371765743541136310324) (lf 106115288719541) (lf 106115288719541)) (node (lf 106994141370981130044981282) (lf 1071953478740197424) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178809)) (node (node (lf 1400995) (lf 112161460944920) (lf 1400995) (lf 1400995)) (node (lf 12953575607) (lf 1130493675550572552) (lf 12953575607) (lf 12953575607)) (node (lf 1908967) (lf 1071986464089030764) (lf 1908967) (lf 1908967)) (lf 3211625)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 56628003266567) (lf 12080021528) (lf 56628003266567) (lf 56628003266567)) (node (lf 1153027620231151800) (lf 698139315498287116) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 130307833036972) (lf 101164465455116) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 1188963496839159814) (lf 774708756708950046) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 130304812884133) (lf 774706003098042398) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323589) (lf 882790749048438804) (lf 130306155323589) (lf 130306155323589)) (node (lf 2089211) (lf 108863462883376) (lf 2089211) (lf 2089211))) (node (node (lf 9346855575561) (lf 13087703092) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025317) (lf 1144008871808188460) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810587) (lf 792723704772952100) (lf 1810587) (lf 1810587)) (lf 3424537)) (node (node (lf 10330428896601853558792) (lf 6715389541134645952528) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548467) (lf 112162400469046) (lf 1548467) (lf 1548467)) (node (lf 7315693637) (lf 1130512371275055172) (lf 7315693637) (lf 7315693637)) (lf 3162439))) (node (node (node (lf 872488965) (lf 100066497421366) (lf 872488965) (lf 872488965)) (node (lf 92919941079177) (lf 139646433230872) (lf 92919941079177) (lf 92919941079177)) (node (lf 11953940561512599404548) (lf 1130512367516958732) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577896691) (lf 6789077437138304417806) (lf 16577896691) (lf 16577896691))) (node (node (lf 7453250302387237781643) (lf 98967322124340) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 105563719991326) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436399631) (lf 747682760361295894) (lf 5436399631) (lf 5436399631)) (node (lf 14093889002893308837950) (lf 114362497499206) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 114908697059465) (lf 112156629106755) (lf 114908697059465) (lf 114908697059465)) (node (lf 30239992635415) (lf 11543412780) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241820701) (lf 882796796832153638) (lf 6241820701) (lf 6241820701)) (lf 3227941)) (node (node (lf 10478164998020038606860) (lf 7527091316375616405520) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575925) (lf 139650862661696) (lf 4362575925) (lf 4362575925)) (node (lf 7449944167) (lf 1062958374113345606) (lf 7449944167) (lf 7449944167)) (lf 3424597))) (node (node (node (lf 13221601413) (lf 11275624472) (lf 13221601413) (lf 13221601413)) (node (lf 8560118009301034123428) (lf 819740897712652316) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638077639) (lf 675618011243266062) (lf 15638077639) (lf 15638077639)) (node (lf 69826975260759) (lf 134150351650836) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 112710479093899) (lf 810742501865848876) (lf 112710479093899) (lf 112710479093899)) (node (lf 106114751766697) (lf 100066832859182) (lf 106114751766697) (lf 106114751766697)) (node (lf 14027432081) (lf 1130538756467507222) (lf 14027432081) (lf 14027432081)) (node (lf 17249067201) (lf 140753327095916) (lf 17249067201) (lf 17249067201))) (node (node (lf 46731190509587) (lf 786499) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653869361651925158) (lf 13690830894) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17114587295) (lf 1153012772662198299) (lf 17114587295) (lf 17114587295)) (lf 3522863)) (node (node (lf 855771350710796430) (lf 810733698323546136) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 864795044384964764) (lf 137999849668635) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 16040911015) (lf 1107999867945271376) (lf 16040911015) (lf 16040911015)) (lf 3408225))) (node (node (node (lf 11208302727) (lf 107213659275292) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416781) (lf 918820091662532636) (lf 59926672416781) (lf 59926672416781)) (node (lf 7181279307) (lf 1130517865209397262) (lf 7181279307) (lf 7181279307)) (node (lf 2105591) (lf 108862657576996) (lf 2105591) (lf 2105591))) (node (node (lf 7527046286980976582788) (lf 112163272884270) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1482805) (lf 1144019869743693888) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672326) (lf 16846028880) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3178761) (lf 9445669815625443835960) (lf 3178761) (lf 3178761))) (node (node (lf 47832447000599) (lf 6346382602065745772560) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953526455) (lf 105565196386356) (lf 12953526455) (lf 12953526455)) (node (lf 1876131) (lf 1130538758212337712) (lf 1876131) (lf 1876131)) (lf 3473723)) (node (node (lf 10773348923200854310916) (lf 139649252048920) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 17114325175) (lf 1130504670667014152) (lf 17114325175) (lf 17114325175)) (node (lf 13355938164705535279146) (lf 1130537662861443182) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3342697)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 10847144912192639614982) (lf 12214255640) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1597507) (lf 10403020812) (lf 1597507) (lf 1597507)) (node (lf 69826438324271) (lf 140746884644876) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11342520455) (lf 819744752982736926) (lf 11342520455) (lf 11342520455)) (node (lf 8707655931444491223180) (lf 86867861422110) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 936833944576983060) (lf 130305886822541) (lf 130305886822541)) (node (lf 7852630109) (lf 135251742343216) (lf 7852630109) (lf 7852630109))) (node (node (lf 44531361898505) (lf 100061195821110) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002857885867424759972) (lf 810742497369554988) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1826971) (lf 1130512369127571492) (lf 1826971) (lf 1826971)) (lf 3440925)) (node (node (lf 1269787) (lf 9371720687753653223440) (lf 1269787) (lf 1269787)) (node (lf 1564851) (lf 12214599734) (lf 1564851) (lf 1564851)) (node (lf 6778560549) (lf 1062957274601717828) (lf 6778560549) (lf 6778560549)) (lf 3375437))) (node (node (node (lf 1409392645) (lf 774698305241579536) (lf 1409392645) (lf 1409392645)) (node (lf 128104984289447) (lf 86871887822876) (lf 128104984289447) (lf 128104984289447)) (node (lf 1026932878448541828) (lf 1130531059214909452) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577880243) (lf 101164599672846) (lf 16577880243) (lf 16577880243))) (node (node (lf 24740957921293) (lf 112163273637964) (lf 24740957921293) (lf 24740957921293)) (node (lf 91277957943850287122169894) (lf 86867861749790) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7449862215) (lf 1130504671606538262) (lf 7449862215) (lf 7449862215)) (node (lf 141304358887615) (lf 135253218738246) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 792713258540826760) (lf 1144026468625399884) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 93694038668630720082395158) (lf 864790088797028398) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832738461) (lf 936839992360697894) (lf 14832738461) (lf 14832738461)) (lf 3162407)) (node (node (lf 990878240020267148) (lf 864770298930003984) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094074925) (lf 139651667968076) (lf 4094074925) (lf 4094074925)) (node (lf 7986864231) (lf 1098987171132375110) (lf 7986864231) (lf 7986864231)) (lf 3408215))) (node (node (node (lf 1105927) (lf 10939121688) (lf 1105927) (lf 1105927)) (node (lf 8560118009301034107016) (lf 1144000075715166236) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15638077637) (lf 1130493675953225742) (lf 15638077637) (lf 15638077637)) (node (lf 13798732086116386390070) (lf 101165136543766) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 95118293082253) (lf 918841537910636588) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318323159184) (lf 1376302) (lf 97318323159184) (lf 97318323159184)) (node (lf 5839151123) (lf 16845684774) (lf 5839151123) (lf 5839151123)) (node (lf 3195139) (lf 140753863966836) (lf 3195139) (lf 3195139))) (node (node (lf 46732801187861) (lf 17046683715) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 704558) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585337444088922204) (lf 891809493645049904) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3375413)) (node (node (lf 8191210140077751713934) (lf 92369580179480) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 138005219033115) (lf 4362592287) (lf 4362592287)) (node (lf 9076870068535266164902) (lf 1130533264412213352) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3514795))) (node (node (node (lf 13355835527) (lf 107212853067804) (lf 13355835527) (lf 13355835527)) (node (lf 90673421238059478307651620) (lf 1144000075715493916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388921869) (lf 1130533258372415502) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023609) (lf 135250937036836) (lf 2023609) (lf 2023609))) (node (node (lf 3154255887) (lf 548910) (lf 3154255887) (lf 3154255887)) (node (lf 64324987412501) (lf 13691584588) (lf 64324987412501) (lf 64324987412501)) (node (lf 778333) (lf 15838961772) (lf 778333) (lf 778333)) (node (lf 3358987) (lf 8781587035567761784900) (lf 3358987) (lf 3358987))) (node (node (lf 100615985488019) (lf 711647909048991760) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416622761) (lf 98962489655348) (lf 12416622761) (lf 12416622761)) (node (lf 1990891) (lf 891813891691561016) (lf 1990891) (lf 1990891)) (lf 3375425)) (node (node (lf 99517145063557) (lf 94563637493784) (lf 99517145063557) (lf 99517145063557)) (node (lf 11806208975238779568176) (lf 1130512367248523272) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9224444023324234301610) (lf 1130538762775740532) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309933)))) (node (node (node (node (lf 1597575) (lf 3539325) (lf 1597575) (lf 1597575)) (node (lf 127005875298439) (lf 112155958018072) (lf 127005875298439) (lf 127005875298439)) (node (lf 680003) (lf 1130494775330652172) (lf 680003) (lf 680003)) (node (lf 139654017663206) (lf 9445525676248111906828) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 11342585993) (lf 86867861594142) (lf 11342585993) (lf 11342585993)) (node (lf 26941189349415) (lf 7527082316872943042590) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707800064226900869260) (lf 1130533258775068692) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1711438234393477180) (lf 129754720993336) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 44533509398541) (lf 13087719478) (lf 44533509398541) (lf 44533509398541)) (node (lf 9002857885867424645268) (lf 100067101294636) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224371956932425629850) (lf 1130533259848810532) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3359007)) (node (node (lf 221195) (lf 79170608939024) (lf 221195) (lf 221195)) (node (lf 1466539) (lf 918839882871832640) (lf 1466539) (lf 1466539)) (node (lf 15638241445) (lf 1098986071620747332) (lf 15638241445) (lf 15638241445)) (lf 3490125))) (node (node (node (lf 4630683653) (lf 918813493921341456) (lf 4630683653) (lf 4630683653)) (node (lf 101716705222821) (lf 92369446404124) (lf 101716705222821) (lf 101716705222821)) (node (lf 56630687883271) (lf 1130534357749841932) (lf 56630687883271) (lf 56630687883271)) (node (lf 7852679221) (lf 130851414065166) (lf 7852679221) (lf 7852679221))) (node (node (lf 42334217805837) (lf 13087604822) (lf 42334217805837) (lf 42334217805837)) (node (lf 91277957943849737030778894) (lf 1144001175227203614) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12322848423588385046542) (lf 1130512368188047382) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 9445881521099733975230) (lf 130855843250256) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 936845489248239752) (lf 1597524) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105015777091751) (lf 100062001020974) (lf 105015777091751) (lf 105015777091751)) (node (lf 8523620447) (lf 1062940781927301158) (lf 8523620447) (lf 8523620447)) (lf 3375405)) (node (node (lf 1302559) (lf 79171280338960) (lf 1302559) (lf 1302559)) (node (lf 499757) (lf 17046683732) (lf 499757) (lf 499757)) (node (lf 7986798631) (lf 1153059506604736582) (lf 7986798631) (lf 7986798631)) (lf 3359067))) (node (node (node (lf 4764803079) (lf 10939432984) (lf 4764803079) (lf 4764803079)) (node (lf 15772000427) (lf 7527091322972686172188) (lf 15772000427) (lf 15772000427)) (node (lf 15637979273) (lf 1130500273023090702) (lf 15637979273) (lf 15637979273)) (node (lf 17114783927) (lf 135249997512726) (lf 17114783927) (lf 17114783927))) (node (node (lf 112710479093893) (lf 11544059948) (lf 112710479093893) (lf 112710479093893)) (node (lf 3691421747) (lf 12080971828) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 16845832248) (lf 64327135043605) (lf 64327135043605)) (node (lf 3318163) (lf 9445561719338782097446) (lf 3318163) (lf 3318163))) (node (node (lf 85771907383428) (lf 79167924404240) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953558553) (lf 17046683694) (lf 35737953558553) (lf 35737953558553)) (node (lf 843877) (lf 1044931880975925296) (lf 843877) (lf 843877)) (lf 3408183)) (node (node (lf 352291) (lf 918821190502694936) (lf 352291) (lf 352291)) (node (lf 8523341879) (lf 1130484879457419272) (lf 8523341879) (lf 8523341879)) (node (lf 197919140266084) (lf 1130537662458789992) (lf 197919140266084) (lf 197919140266084)) (lf 3228003))) (node (node (node (lf 7305658333200028598407) (lf 918841536836894748) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318390292621) (lf 774711505488019486) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162629) (lf 1107970730014720014) (lf 59928820162629) (lf 59928820162629)) (node (lf 2007273) (lf 108862791794726) (lf 2007273) (lf 2007273))) (node (node (lf 87420906365063) (lf 864790095440904244) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325255864341) (lf 1376342) (lf 64325255864341) (lf 64325255864341)) (node (lf 778323) (lf 16375832692) (lf 778323) (lf 778323)) (node (lf 3244301) (lf 8781713142954398154832) (lf 3244301) (lf 3244301))) (node (node (lf 100066162565266) (lf 86871082516496) (lf 100066162565266) (lf 100066162565266)) (node (lf 499755) (lf 1144013269855109172) (lf 499755) (lf 499755)) (node (lf 1990819) (lf 1130531062167699512) (lf 1990819) (lf 1990819)) (lf 3506497)) (node (node (lf 6641602578041397330052) (lf 1144008871808172056) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11806492703664705568816) (lf 1130533257969762312) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7315693645) (lf 90169080578056) (lf 7315693645) (lf 7315693645)) (lf 3178869))))) (node (node (node (node (node (lf 286727) (lf 3252619) (lf 286727) (lf 286727)) (node (lf 1368103) (lf 5771739160) (lf 1368103) (lf 1368103)) (node (lf 141300197695665) (lf 1153059502443986952) (lf 141300197695665) (lf 141300197695665)) (node (lf 130307833233612) (lf 90169349013516) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 9739988966106397196292) (lf 13087506460) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130304007577765) (lf 92369580720158) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947084) (lf 1130494775867523092) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2105529) (lf 140748629475366) (lf 2105529) (lf 2105529))) (node (node (lf 86871083442310) (lf 98962489499700) (lf 86871083442310) (lf 86871083442310)) (node (lf 99517816152213) (lf 918828887084220460) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827037) (lf 17181139072) (lf 1827037) (lf 1827037)) (lf 3522833)) (node (node (lf 31337759301653) (lf 92368641196048) (lf 31337759301653) (lf 31337759301653)) (node (lf 417835) (lf 105565330604086) (lf 417835) (lf 417835)) (node (lf 7047258181) (lf 1130538758749208632) (lf 7047258181) (lf 7047258181)) (lf 3227973))) (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (node (lf 1035927981061849222) (lf 6443155480) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613893) (lf 882790748511567884) (lf 1613893) (lf 1613893)) (node (lf 1990771) (lf 81373390077966) (lf 1990771) (lf 1990771))) (node (node (lf 9597722763) (lf 94569275613228) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060967) (lf 7527136360068471586846) (lf 61026184060967) (lf 61026184060967)) (node (lf 7449747531) (lf 1130538756333289492) (lf 7449747531) (lf 7449747531)) (node (lf 69826975227967) (lf 108864805060676) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 97316511015053) (lf 1144019866924638272) (lf 97316511015053) (lf 97316511015053)) (node (lf 31339772698647) (lf 918828887755554860) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321693) (lf 792724804284579878) (lf 6510321693) (lf 6510321693)) (lf 3522847)) (node (node (lf 1286173) (lf 810727104206766096) (lf 1286173) (lf 1286173)) (node (lf 2056347) (lf 12885606464) (lf 2056347) (lf 2056347)) (node (lf 16443547813) (lf 936857584546742342) (lf 16443547813) (lf 16443547813)) (lf 3539279))) (node (node (node (lf 13221568645) (lf 10939924496) (lf 13221568645) (lf 13221568645)) (node (lf 128104447385737) (lf 7527046286976412385308) (lf 128104447385737) (lf 128104447385737)) (node (lf 15637995717) (lf 1153059502712422412) (lf 15637995717) (lf 15637995717)) (node (lf 16443547829) (lf 90169885884436) (lf 16443547829) (lf 16443547829))) (node (node (lf 95117487743115) (lf 94561087356963) (lf 95117487743115) (lf 95117487743115)) (node (lf 35737416605713) (lf 11544100908) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436448785) (lf 1130533258909286422) (lf 5436448785) (lf 5436448785)) (node (lf 8658083905) (lf 130857722298476) (lf 8658083905) (lf 8658083905))) (node (node (lf 14161207443) (lf 1597526) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 105559559241774) (lf 105015642742935) (lf 105015642742935)) (node (lf 1040479) (lf 1130537658029604902) (lf 1040479) (lf 1040479)) (lf 3408175)) (node (node (lf 86441664369572064459407374) (lf 139647641436176) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685058221) (lf 137998641618964) (lf 12685058221) (lf 12685058221)) (node (lf 15638257831) (lf 1130534362313244752) (lf 15638257831) (lf 15638257831)) (lf 3539291))) (node (node (node (lf 79187223900077411688054791) (lf 1597464) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 33538393350181) (lf 864776895999770652) (lf 33538393350181) (lf 33538393350181)) (node (lf 1044949476048404616) (lf 891797947900542990) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 17249001717) (lf 9445561710542689075222) (lf 17249001717) (lf 17249001717))) (node (node (lf 7527046280383705464964) (lf 100066497314862) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148170899) (lf 105564391260224) (lf 12148170899) (lf 12148170899)) (node (lf 47834326425623) (lf 13288824902) (lf 47834326425623) (lf 47834326425623)) (node (lf 3514795) (lf 8781587024572645507120) (lf 3514795) (lf 3514795))) (node (node (lf 1237015) (lf 1143993478645219344) (lf 1237015) (lf 1237015)) (node (lf 101717107974313) (lf 7527136372163099492404) (lf 101717107974313) (lf 101717107974313)) (node (lf 1892581) (lf 1130534360165761072) (lf 1892581) (lf 1892581)) (lf 3277113)) (node (node (lf 1466531) (lf 11274993688) (lf 1466531) (lf 1466531)) (node (lf 12953575583) (lf 1130494775062216712) (lf 12953575583) (lf 12953575583)) (node (lf 1908905) (lf 1130534364192292972) (lf 1908905) (lf 1908905)) (lf 3228009)))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 10846928735012479320070) (lf 918834384642424856) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1153027620231151792) (lf 1130484879725854732) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1067481769849749676) (lf 129751768203276) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1188963496839159812) (lf 878296495940796446) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 130303739076749) (lf 94568603549726) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 1130511268542185492) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056435) (lf 127555160834096) (lf 2056435) (lf 2056435))) (node (node (lf 26939175854093) (lf 1144013272338382900) (lf 26939175854093) (lf 26939175854093)) (node (lf 103915996881045) (lf 7084360466799689891884) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827027) (lf 882795697320525860) (lf 1827027) (lf 1827027)) (lf 3490073)) (node (node (lf 1261021641035644936) (lf 7527046280379342618640) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1548459) (lf 12214501430) (lf 1548459) (lf 1548459)) (node (lf 7315693605) (lf 936856485035114564) (lf 7315693605) (lf 7315693605)) (lf 3211591))) (node (node (node (lf 1409359877) (lf 1597475) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402149) (lf 17046683672) (lf 128104447402149) (lf 128104447402149)) (node (lf 11953940565910645915652) (lf 936833944040112140) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443662547) (lf 8707538820807587446798) (lf 16443662547) (lf 16443662547))) (node (node (lf 1155085) (lf 107214464679988) (lf 1155085) (lf 1155085)) (node (lf 34637770711055) (lf 918821191174160414) (lf 34637770711055) (lf 34637770711055)) (node (lf 7449747471) (lf 1130494776001740822) (lf 7449747471) (lf 7449747471)) (node (lf 14093889002892771967038) (lf 127556637229126) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 114910844559503) (lf 112163273048140) (lf 114910844559503) (lf 114910844559503)) (node (lf 65424633258023) (lf 11543429164) (lf 65424633258023) (lf 65424633258023)) (node (lf 761933) (lf 1130511269750145062) (lf 761933) (lf 761933)) (lf 3260709)) (node (node (lf 85837127663780156267462668) (lf 819734303461523472) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575917) (lf 112155958083660) (lf 4362575917) (lf 4362575917)) (node (lf 7986815079) (lf 1130533262130511942) (lf 7986815079) (lf 7986815079)) (lf 3490133))) (node (node (node (lf 11074183301) (lf 13087604760) (lf 11074183301) (lf 11074183301)) (node (lf 8560081976655523119240) (lf 864776894657445916) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1908935) (lf 698140415144149006) (lf 1908935) (lf 1908935)) (node (lf 69826975162455) (lf 135249863294996) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 86321394720901) (lf 810742495423397932) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318390276241) (lf 112161460944942) (lf 97318390276241) (lf 97318390276241)) (node (lf 14027423888) (lf 11007123492) (lf 14027423888) (lf 14027423888)) (node (lf 17249059008) (lf 135255903092846) (lf 17249059008) (lf 17249059008))) (node (node (lf 29139004497941) (lf 1597536) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925142) (lf 6443139118) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17047478430) (lf 1130504673351368752) (lf 17047478430) (lf 17047478430)) (lf 3178801)) (node (node (lf 999886538786652302) (lf 918820090991050776) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564735) (lf 138004279394331) (lf 1564735) (lf 1564735)) (node (lf 16577781959) (lf 1130538760359821392) (lf 16577781959) (lf 16577781959)) (lf 3440993))) (node (node (node (lf 13355786375) (lf 774708756574732316) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723173) (lf 112160655638556) (lf 59927477723173) (lf 59927477723173)) (node (lf 614411) (lf 1044920335231418382) (lf 614411) (lf 614411)) (node (lf 17249001657) (lf 114360215797796) (lf 17249001657) (lf 17249001657))) (node (node (lf 1171471) (lf 10939531310) (lf 1171471) (lf 1171471)) (node (lf 31339638579237) (lf 112161461010508) (lf 31339638579237) (lf 31339638579237)) (node (lf 12617996332616565440534) (lf 15570526312) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3211529) (lf 9445777902016500924472) (lf 3211529) (lf 3211529))) (node (node (lf 30238650327059) (lf 702640709794234384) (lf 30238650327059) (lf 30238650327059)) (node (lf 12416639145) (lf 918833285802065972) (lf 12416639145) (lf 12416639145)) (node (lf 1925351) (lf 1153018270220419099) (lf 1925351) (lf 1925351)) (lf 3506491)) (node (node (lf 10773348927598900822020) (lf 94561087356952) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17114325151) (lf 882790748243132424) (lf 17114325151) (lf 17114325151)) (node (lf 16040960235) (lf 1108016360619688046) (lf 16040960235) (lf 16040960235)) (lf 3457387)))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 1138823) (lf 1138823)) (node (lf 100616656707719) (lf 105558888153112) (lf 100616656707719) (lf 100616656707719)) (node (lf 565315) (lf 16845471756) (lf 565315) (lf 565315)) (node (lf 7449960495) (lf 7674593209172499939340) (lf 7449960495) (lf 7449960495))) (node (node (lf 92918464454789) (lf 864777994370547742) (lf 92918464454789) (lf 92918464454789)) (node (lf 8707709976289488486540) (lf 10603577374) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629901) (lf 1130517865612050452) (lf 130306960629901) (lf 130306960629901)) (node (lf 7852630077) (lf 140749300564016) (lf 7852630077) (lf 7852630077))) (node (node (lf 44533509398543) (lf 100066497658934) (lf 44533509398543) (lf 44533509398543)) (node (lf 9002857885867424759956) (lf 98967589650476) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728667) (lf 1044925283906158628) (lf 1728667) (lf 1728667)) (lf 3473693)) (node (node (lf 237595) (lf 810727101253926928) (lf 237595) (lf 237595)) (node (lf 1564843) (lf 1144014369366736950) (lf 1564843) (lf 1564843)) (node (lf 15906709733) (lf 1130533261996294212) (lf 15906709733) (lf 15906709733)) (lf 3391821))) (node (node (node (lf 2483134469) (lf 878296495001272336) (lf 2483134469) (lf 2483134469)) (node (lf 101716168335497) (lf 92369446092828) (lf 101716168335497) (lf 101716168335497)) (node (lf 1630279) (lf 1062934733606715404) (lf 1630279) (lf 1630279)) (node (lf 9224480056519836713138) (lf 108861181181966) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 42333143965709) (lf 11275624532) (lf 42333143965709) (lf 42333143965709)) (node (lf 91277957880799342247591950) (lf 10603905054) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 6375923727) (lf 882790749182656534) (lf 6375923727) (lf 6375923727)) (node (lf 140203773386943) (lf 140750776959046) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 7674638247921714299016) (lf 10939449428) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 93696104730989123407855638) (lf 98962489376814) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826911) (lf 1130517866820010022) (lf 1826911) (lf 1826911)) (lf 3211559)) (node (node (lf 990895282651873428) (lf 105562780467216) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094074909) (lf 139646433149012) (lf 4094074909) (lf 4094074909)) (node (lf 7449927751) (lf 1130537660177088582) (lf 7449927751) (lf 7449927751)) (lf 3424599))) (node (node (node (lf 1006706695) (lf 98966985670680) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 810733701276532764) (lf 1400875) (lf 1400875)) (node (lf 14027366537) (lf 747682759824424974) (lf 14027366537) (lf 14027366537)) (node (lf 13798700558169410289718) (lf 108861718052886) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 112710479126669) (lf 94568939520044) (lf 112710479126669) (lf 112710479126669)) (node (lf 105564995944592) (lf 139649252048942) (lf 105564995944592) (lf 105564995944592)) (node (lf 64327135158341) (lf 11811553307) (lf 64327135158341) (lf 64327135158341)) (node (lf 3219847) (lf 9445480653445977653284) (lf 3219847) (lf 3219847))) (node (node (lf 99516339626131) (lf 17047249022) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515577) (lf 139646433148974) (lf 1515577) (lf 1515577)) (node (lf 12987084341976450695248) (lf 1130512369932877872) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3424565)) (node (node (lf 1335331) (lf 774706000279355416) (lf 1335331) (lf 1335331)) (node (lf 8523358271) (lf 698134917183275016) (lf 8523358271) (lf 8523358271)) (node (lf 1908841) (lf 1071984265065775208) (lf 1908841) (lf 1908841)) (lf 3539297))) (node (node (node (lf 11208417415) (lf 810733698323603484) (lf 11208417415) (lf 11208417415)) (node (lf 90673421238059478307651596) (lf 10469769244) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551710789) (lf 1071941932995690510) (lf 59928551710789) (lf 59928551710789)) (node (lf 17248985321) (lf 140748495257636) (lf 17248985321) (lf 17248985321))) (node (node (lf 3154370575) (lf 1597486) (lf 3154370575) (lf 3154370575)) (node (lf 33538930286629) (lf 1144026466813460556) (lf 33538930286629) (lf 33538930286629)) (node (lf 761939) (lf 16846258284) (lf 761939) (lf 761939)) (node (lf 3457291) (lf 8707800060372300988486) (lf 3457291) (lf 3457291))) (node (node (lf 100615985488007) (lf 6641539514444890226704) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953526441) (lf 12080300084) (lf 12953526441) (lf 12953526441)) (node (lf 1925315) (lf 1130512370469748792) (lf 1925315) (lf 1925315)) (lf 3408193)) (node (node (lf 125906229469349) (lf 94563771711512) (lf 125906229469349) (lf 125906229469349)) (node (lf 96718788228421268288241712) (lf 1130517864806744072) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1941613) (lf 1153059509691744372) (lf 1941613) (lf 1941613)) (lf 3285391)))) (node (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 819747502366670982) (lf 13690830872) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1614019) (lf 792718755963994124) (lf 1614019) (lf 1614019)) (node (lf 16040935654) (lf 7674737324360576057356) (lf 16040935654) (lf 16040935654))) (node (node (lf 756683911430455428) (lf 10940039198) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941189349391) (lf 810734800788160542) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898132620) (lf 1071941933398343700) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1711431637323710524) (lf 130854232637496) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 44533509398537) (lf 1144014371850010678) (lf 44533509398537) (lf 44533509398537)) (node (lf 1499191) (lf 9371765739143089799212) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 1071946881670430756) (lf 1810525) (lf 1810525)) (lf 3408159)) (node (node (lf 1286299) (lf 79171280027664) (lf 1286299) (lf 1286299)) (node (lf 1466523) (lf 112163071557696) (lf 1466523) (lf 1466523)) (node (lf 16443613413) (lf 1130537660042870852) (lf 16443613413) (lf 16443613413)) (lf 3359055))) (node (node (node (lf 4630814725) (lf 918841536031588368) (lf 4630814725) (lf 4630814725)) (node (lf 97318121808009) (lf 92369446502428) (lf 97318121808009) (lf 97318121808009)) (node (lf 12027736550504384708614) (lf 1098963530625744908) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852564533) (lf 134149948997646) (lf 7852564533) (lf 7852564533))) (node (node (lf 80999653353768227677749252) (lf 1376291) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 139648580960286) (lf 1450033) (lf 1450033)) (node (lf 12322920488879407054862) (lf 936833944711200790) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 9445881521099197104318) (lf 134154378182736) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 82814444134824463330082835) (lf 139646433132611) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101717107859607) (lf 12214255662) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510338079) (lf 1130533259983028262) (lf 6510338079) (lf 6510338079)) (lf 3391789)) (node (node (lf 10551816850382935736334) (lf 9664364560) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 499741) (lf 786518) (lf 499741) (lf 499741)) (node (lf 6912794663) (lf 1044949473161969744) (lf 6912794663) (lf 6912794663)) (lf 3391835))) (node (node (node (lf 2617368583) (lf 10939531288) (lf 2617368583) (lf 2617368583)) (node (lf 1053936882281627786) (lf 819740900531290140) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1908945) (lf 828747553117241358) (lf 1908945) (lf 1908945)) (node (lf 16577781943) (lf 140747555733526) (lf 16577781943) (lf 16577781943))) (node (node (lf 112711552835717) (lf 13087637548) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691405331) (lf 918834390816620598) (lf 3691405331) (lf 3691405331)) (node (lf 12544308438262509879364) (lf 13153894427) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3350935) (lf 8707800042780114944038) (lf 3350935) (lf 3350935))) (node (node (lf 98966516703378) (lf 819734300642705424) (lf 98966516703378) (lf 98966516703378)) (node (lf 35737953542169) (lf 7527091336166825705524) (lf 35737953542169) (lf 35737953542169)) (node (lf 827427) (lf 1130531061630828592) (lf 827427) (lf 827427)) (lf 3424567)) (node (node (lf 417827) (lf 10603446296) (lf 417827) (lf 417827)) (node (lf 4228243487) (lf 1130485978969063432) (lf 4228243487) (lf 4228243487)) (node (lf 197919140266084) (lf 1108013062084804712) (lf 197919140266084) (lf 197919140266084)) (lf 3260771))) (node (node (node (lf 1122313) (lf 89620667334684) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 92369580310558) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 1130538755930636302) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443580601) (lf 114360350015526) (lf 16443580601) (lf 16443580601))) (node (node (lf 711647915559436422) (lf 864790088998453300) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 64324987297813) (lf 1376352) (lf 64324987297813) (lf 64324987297813)) (node (lf 778267) (lf 16846323828) (lf 778267) (lf 778267)) (node (lf 3162383) (lf 9003074071839315427408) (lf 3162383) (lf 3162383))) (node (node (lf 100065692762246) (lf 774711504548495376) (lf 100065692762246) (lf 100065692762246)) (node (lf 499739) (lf 139650057355316) (lf 499739) (lf 499739)) (node (lf 8929278100447367282850) (lf 1130533261190987832) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522881)) (node (node (lf 8412526040113757855906) (lf 100059182383128) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11806492703664571351088) (lf 1071941932593037320) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7315693613) (lf 107761266884616) (lf 7315693613) (lf 7315693613)) (lf 3195253))))))
set_option maxRecDepth 524288 in
private def p28311 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f9e2c185de8aeb17242ba86649fcb0a9c1094fe38c5a16942bf4fd786663f5a3f6c7730fda176a275c5bb09d610fa7f0cfcb00ba1fac378c08b06a71f24378435186a20e541a94fdf808204947db476583b21d927ebc1db1fad3f760ed8329042a3e442f04fdb802200340bc4fd9801a05ea7ebc5b300c2085218ec65d02f90c6618e838d06313d560cc853d07c61ab478a81c2900b01ec7aa46538aca194c3ed880f10093f5636586c716010606285850707da1af20bec181003205f27c0c65d1f013f4e76a8e7705fe39427e8c1e1009607f27e7c3d50a7e1d9a308c14102b5183600f80cd1e4d15a630885690c193f3629780b91cae180413b881990321d063fc87409f9716c42ef4fc984b20ae27e3c5a904093f1605380e29f8705040bd4fc18d1a188278fcf1f05713efe3b987ec9f7b131c5d941ed83b200dc13881ec9f7705040b04fb9814e040a7dbc0a701cd051e0d081470a393ed6081825b014e0a627d9c2cd1f630ddc2084faf90561dc61c487810ee13eb619b88250ebf202c3af4fab883e169421a41b9833e06e27d4c37708113e9e0d2819f01c91ffe40787fe8203029c0804fa583ca096c0144fa39e1e056a7d0c3290429200620c8065087d1cbe39787f710013e7e1c883a305213e760f185cd0afd3e6e10a8f998c461bb27cbc0890e571cac7cac80f0ddd201e3f38751900e1d427c9c5dd04263e4631187e29f1f20343a74f8d8032007c0804f8b89be3e2640b87ad90161eb2319c57f0d1e18cc28e481387a60fda370c8130dc21f342aa469987661a62216c41708591e36406878c9f0f143428d849a9f0b07640f64f83882e161c216476585f2162401d81ee86c30d8439a880d0ec93de60a0815c8d7f07441f78620890b11ac291848481db15341f786be81d303a400780ec9ebf132c09147678ece1552757c19907b605a40e14e9983320f7c07b81c49cff0fa434686590d9a1af273ec3d31ef1395e1de86010d3927b62ab876787f61c363e987d50ef907460d081d08db315140cc816b03821b5e27884138dc61c820b2cba90d8e2f0a0afc15f00220592208c4130716104236ac00b0dae1b52083c079020d143e34686590d7a143c31b46c18aae11063578363903e1f2a113c80b0e19041e21085cf088100260f1833f04720892003c05900b6017402b810b0102046400487671c6e395c7468e7d00aa078c67482270b5617442e68eb3000e087c1a38106839716240f64107820e072c36089e30c3627b2003c0551efe3abc0038001045208c473686d91d31089e02a8f7f1d5e078c00380011cfe088c1138e9904520d247368eb50b1216bc1b14e7f83c63e0a3b3c4210236016c02a844b1ebe39fa36cc58906c7177c3f287e90dae1b64395876703da0d8c13083f105ad3e0e118833f04493e061f686ba9eff078c2e3823504453df62d685e09ef70b941a64f7987660fea758c80d0fc539ee0a0817e891b1a3436040099ef20c7c08c811b00b6017402a800700023ab47468e7d03c6089c10f85670ade16ac2e685c704523acc7578e6d0b1200242ef8e7b0fca1b5c39581ed04c209c42468eb09ef33de402d811b089639fa7bcc31f00aa3d727bbc41f03c2014c014448d891a182a401cf730bbd1b7636e88029eeb31e463b851c9ee73dbc3f24f718f921e227b7c80f0e55050e0a183a89ecb0504399c04f06220582004c5ad0b0e001c00080090bbe02e43f681ed0dbf1b7c39940ad834a02b2413cf4318b51c767b2871c8f4b209c3d24f6d9eb220427b5c68d044e17342e886c09cf73a9c7ae8e7a9ed3078c1134f67828205e23cfc79f1ecb20843e54f63884211027a7cf4f0aad3d862108f5f8ba611027a6c19f1e993d760f185d3044d3d6e1e2840e8f0f1e1c37ec8070df900262d680089e97067c7a54f5990421e7a3f9c8070fe53d5e40787849eab174c1124f538fe6201c3c347b390421eca7a8c7050f991b9637287a48e7f205439f4f4f9e361f323ddc7d50f751b8e37187b68ec71eec3ea87628f471d7c40587a29e9b14d47a5c3c503713d263c487c90e613c1e29a8f068d771a3435d4009801200042c3842d1e8f177c7a2c785101e1f927a1c1a1034a04027a0c5ef0c113cfe3ab880b102d15d62ba861c9e7b1c0440d4f3b903e20421bdc37b066d3ce606e81b89e6f07940f383a89e470f447914f359e520fe2389c7770e0b205438946e78dce1c12799c1f1078e0a420a3c14703a13cc621184250a393cbe26884e29e5b13442784f2b832e14cc0d54f299e361dda793c1b9036a0f240b04f2585720e1c19b4f2385ba0cda3ecc5330d35188e40687348c4318842b78622820b041400b81068eff20ac1fb86e98dd21dfa3a6c6e90e991b4e36987d90ac93c7e78f86ae904f1fe44134f2185723c7e41387498ff21d223a2c8210e893c760a0802883a706840e94f1b902a204a78cc7751e2f208438e4f1590521c963ea8724903f208440f4f13815e0a5a788c38d06993c3e1b88f0d87821022785c5650fc620343ec4f0987f6207c41087749e0f067c07083cb03713c161e983b1032e0b041fd80b50efa06b4380c6e70e310ffe0cb80b5035a048c38988150e010ff629d8556836f067c0db437987fe0de41fe455b832e149c1d881aa8ab3066429f83d5038513d62ad84f50ab13c0e1ae83d107f917d62fa83a30a39) (q (ReplayFast.packedGroup 6 0x42be11e830d040542b601685ad023642ae3f68088a1530ac479350a7830a022a852c587214710bc216852909a24286243879b0ed541ce11790729fcb16e47f2509f848a167484ec30b0405426e2dc87d2a13311cc84bc595085942462dc802d021a42427c9c5951f254256172834ea12716e402d811521230ac43fbc0891f32084a184c2830fee159c1018201060a09ec1d4833d043d0a0e141830903f9423e2e98222a11b09ec1d4508b80d242260928fb8a10f00dc1348f84a10b00f417c81eea1071eb43b65081807e41e40f7507fa0ca1f92403c2c9100e178283ec24700da41ca83dc59d040141e67b787e51f9541de3c586df03dd41d640181caa0e7171c11150718b52080a837c5a9040141b61428200a0d701140fe50698b12200a833c06d0466027a832cf6f03dd40fe193903ea0c700fc2c485dd0fca3d5c7b7842d1f0a11cc1308fdea06716242ef4f91807e40cc0f745098b663e42251c75d066d127624e8509094540c631181031fee007c81850618b0e404c7364fc38b9a3da214dc14105363f0a82fc3eb069d41763f28f57098e3e0a410c8211c61416e2aa86f90f9941662b78606a0af0f9c20750558b823fe23c3c58d014600e413680c30f0e10b2829c47d1f0541461f683a890431144410504f8e0a156a19dc33b02fd400603090009f233e4479c45e38bc63ce2826cf570fca1782825c3ef209315340e95047863e0852822c7e31f95410e2f787c8a0831fac2f045e38c46178a81fc587042940f62c285de9cdb00e4736503b8b2210ba81cc16d087d40ae2c387e090432084737501d878a06da802c3e703993f8e119806d1015178e3f185e18bc615742f04fdd8a9a0752056c47101593f366898d150a393e4e23f842c9f233e447914f6b9e46161c01e87e51eae10ba79cc05f20393c9e2d982129e47161c2ee4f119e22102a736c47f1f0520862568e6c902b0314014480f88fe00e42c3880d9e8e3e0a405c5cd044520262c38fca8ff719dc20847f98a4e15523fbc23104451fc62d98fdc8fdf067c79343ff87760ffa3f0c5b31f251f7e2d9902a86c3016c1b047dd877a3f323edc1e31ed517d634885f48fab015c80e47d380b63fd23e4c41f1fc51f1e03287da89d7106427547c580ca40120e5c1d90395121626284848357065c0d541bf833206fa0e2c19903891f0e29a8f3883d707640f541ef83b207ba0d6c197035906be0cb81ae8353065c0d44429882e10a2215c41708551e061ac8f22838f06640e341c38332070a0e0c1990381083e0ed820e887f106421f421383b6084a108c1db042104fe3c0813e8dd71e0437547278f021c9a38dc7810e351c1e3c087068e131f5438447af8faa1f4a3cec7d50f5d1dce3ea879c8e1f1f5438746f38ee61bca36dc7c90db51e463e487908f7f1fe43df46d18ff21b423cdc7f90f351c0e3fc87028c57202c315475790161d5a37cc8150df11bd640a86f48f2f20543cb475390421d4a052c8210149019e41080668eb720843ad47c18fee202237dc80f0df50b8e40682e280172034005462b8ff618aa2f6c7f10bd91efe3f785ec8acb1f842b247bd8fbe15923b7c7dd0ac914163e385048edb1f04282476b8f8614123a9c7bd0a091c263e285048df31efc28243898ede0e2237bc76d07111bd63b5838885c71d4c171413f8e1204fa052c6f501491bae37c80a48da31bdc05240678dd6019a005c6d100151b6e36d800a9fef01947fb4fc783c23f1a0f6c58f03d93a662a48e988c6f1a3c31b425f83ca097a35cc68d0d711af634686bc8443078c11041b3833e06ca0dac19f036906ee0cf81ba840b0784102420383c2080a0ffc1e103fd08060f08200843f078c10f4435883e10d2175c1e705d507f60f081fc839f06840e741d5834207520e6c1a103991f661df87d8801301dc0044f7f80e63dfa076c68d01d93d7603d8f5ca06f0e741cb834c853703ec01442158b66076c39d8214852b0a541c7829aa06b14141c490350f893ac62f786068e6b16c439a8eb11f951c6638c8389206b1f543b7503385da058239ac1db0e6a0854818c31f02fd0ce619c83a89f27076c1538f92a05f05fc816c01f02051b0629e86c0a0571cec2de422383c6088a306c5350c191eae40a87aaa05308c440250278e260fd2812c0791ec1408e03d8f60885f105c217502183b60852800c1db0b66400280fc10d011120160f188049fcb076c7f247b78a0a1edc40587c0900b0cfc402501d8b663fd280dc587203316b42ee50178232022280ac5851f95404e7a28fca8fdb1fb43794fbf9f7e1bca808cf990109403e2c884dd0c850d8619483610b791bfe40686fea01b09b42c684831ffd402e7c782c8a013007c084476990421da41c44ff583b63fd2803c597011d40161938ff6a0070f0c1484f8f9f1e1cd2800c327042916f60ed85bc9fff17a43014fed8ae215cc01447db88320ccc2758ff71fda1e423c4c80f0fb61592112c1e304491b7636e87889ffb029c09381029f43076c02d85bd8b7a3e82047c5ef0c1502360468001011d3fee20b8033085d3fe62f7861e9f2b1c1438f47859f2a1e127fbc1db0b7e0852004c5c700113e6e0ed8189064e3e6c0464ff5854a084a7f9c0491ef13fc63f185dc9fdf0fbc2a681d08e771fb439d4289851209f41d44fed8f921ce27f5c51109313fa6145849501cd) (ReplayFast.packedGroup 6 0xe8c14b851b034614340d281a11ac2307c6b28d0d17d209c4250841f0052078c69391730562042462d487187220e8c14b851b034614340d281a110e2358460f887d1a1a09c45f484a1083e00a40f1888d1a4e229c46581ed1aaa1ca42df80650c46084c08480f718b52fa66868271034606944698481090635646a8841f0052078c22b8455049e229a43ecc1f1ac20e441d182970a36068c0cf850d034a07847bb9187005212846a884210906163401c8d5511aa21f405a883f085a02743c58be90de645f28c8cd2d054a318a8c7cc1b18123064152826b22e5461e0d181a5230d21c643881a3034a4614135826d18320784014918d8aee15c430f518b834a068408451899f3202228c3c20103c215ac014518587220e8c14b81a3034a237446f8028a3070f541fc48d38346069446988d5005146068c0848108fa309a8c0cc2f0906363a447c1a111aa223c07b8c6309063022438c1a3034a30dc438802903c2346c134839107460a5c46e48cb8892111c127487187220e8c14b88711a7a30dc30981a50342107c2108d951b5a00e42df80651196346c13485951f0a460439448cb9a7a10846d680650b7e107c6ca80390ad606940d082011196374c1238bfb0232022437691818c463fd40848c72919734f42108dad00ca16fc20f8d95007206540cf858723023dc43c8842f085a39b421f852908f213442a086f90f4212fc1528875017a232a8c0c5bf0fd617728bdc12d01fd21c628d81a30a1a06940f18029083e10842b584a122f630dc6ca8dad007221c468d8201045a08bc5fd8dd3023245fe02e85b1219921c620f8d950072067c13488d510e202dc41bc8371ba6107c6ca859504d200e42108dad115208ec8bb8bfa906f20dc2108dad039622a4398809d06a62fec8bec05d011145ee8ba917984d6237a8bbc05d21e545d62b58421083e45d413688dea2eb068c0cf8c27185630642c68201045608b41178c2317ae30cc019805d0b6217743f583530116062c0ae8c0ca2e7068c0d288cb119200a28b8c26b183145be0b581c0a2db174c03d8222a2d702f40d6479b898a148c05e81ad0f3645828b4c6cb0a4a3cd434e516787a20cd41fc91658ebe1de28b1c5272201453e188914ea2c3148c89c4f1f84b203d478f515f8a4e454278fc2c307c2186c78f515d87d605dc0e6515b8a4e45448accf510aa91c1e27a81230e0e1f5a8abc0dd037545560e291538e3a15528a8c3bb016a06b27c4c52b0c821a7c7c48f2e9e173c2c2ee514d875e0b048a6514f8b4e081272bc5231e9e395a8a6c25904ed452e30d82b8a26f035c0da4f218c363c84358421f80e6087a40bd137102d45261f1854b0d5d451e2d182008e9b0ae43a684bea22f052488b514587ca10227d7cfaf0d59450e1e0840ca2831d6415c513f86e610323d3c3770f4d07fe2d181fe8f3b197435e475d8dea1d7419a47598e4a1d2a178c3c5221106be17881ae8eab05240d9450181ae3d32181c3030eaa1d643b4879d0a02138a89ec52f1cad44ee3208f3ea27311ac24351378f5a138a89ac6db0ac944ce1eb86aca26313142a8512f8772190434d512d8f7613c2063c0d1018e00a2895c2cf03e2092a894c2e5062d449e213849a8e131c2440d43518c96059c1a85125842e0d2a891cf290d391d8e3b18336a243036409e4f3f87723cfc34d511f8ebe1c823d8c71b0f61443e2a4910ea23b168c101511b877e14cc2fb869ca23307c418a51178c720c5a88ac0d50365444e23584bea2231ebc2a8510f81ee071a886c6cd081d442e1f2836d081144261f2836d0819441e2a3846b21f944162fb8296a207186c3575101829e06aa87fcf9503553cfe79f8302a1fb1abc3d284bea1f70e7414950f98ca21ab27afc2dd0ed139861698af48f4f0b4c208474d8e9a1e9a0c6ce6103191e6e3cd87168f771eec4144f0d81aa06e2730c7050e1538161f283651e1937ee1b684109bf3013c0fe495d82ce192c1a74959817203c416181c51ebe1c0c39146f78dee256403280631bf1256637b8e0500c237ea37bc05900b6017473046d18b2a421a237c95d01ee2562198c05702260212196c18b210a1cac0464267828201240b0426383b2106437786ed1ede188c3c68f851fee10fc133826306620cb40b886f70daa11bc3684f1d80e23c7287bc11f011943d62df8212a1e7421c08c8f96a1e30d4c3f5903ca1df0814070815ea01301cc7e1418380e240240c150ed8b1200c437786ed1ede188c0e581ef1e4e0ed412c90e8a1d700c408c8f972189001e0458007011943a62d9805b1e4e408416e83d921cf0ae43a486f6a1cb16cc81950e381120d4c3f58fcaa1c304f44c2503b89ba40ea86fc0331fc143767ab805b03b600cc2c386d5085e10b42378529097e1b943b550db80e6202a86cc5b30bbd1cf60b786d4855f162401885b300ae1bbc3768f6f0c46072c0f787d51e4e408416e83b505560abc3b4873d04ed435e20183a8a13f013c84f4f918b2a3e4286ac13b01d1434e02785a70622080a868c4c51455433e01990cd8112432e1a987eb1e4543262c48fcaa18f1614017818b1fc143162c49086a18716a40298434a183410404650bf811241061a99040a17b16c401890bb8b1242aa85cc5f304bd42de019808aa16b16242d68803210d42ce2c49018a1631fb480fc02d00ae407a402c22b1009))) (q (q (ReplayFast.packedGroup 6 0x2241a987eb1e4632ae2298d0e986f33642258c3717af042c7a18bd6993333645f0800518e632ac64c8ca3183216240188d1b06a61fac6d685dc995734f46ca851b0a1a06940d18d3d1eee126c00285a303c22f8466c8c73084200a465585ef0c1607cc4c48f63a31604da655ccd917c231cc6558d3d99b22f8469e8cce9bdf175c28d85150a1a145c7e690eb216a016c02b80591b6234c46338cbb21b63f0c6f2c33f04a9374e6c58bfb1a1d36562eb81a3034a3ddc2334cab9a7a10840d181a503c23ddc014804f1b2a36646468f7d005a1f943f58f5706a602144388caa9b2b10840168dd30fca1fac7ab83531b2a39b40428871197d374e7918dad8b563d8a6cac1a3034a07847bb8029009e32547368c8c9957068c0d28cab197e3ddc7368cb69a7b43ac02b805910e2462c6274d1b8112016468d4ca3993210840d181a503c2168c7bb8029184e00ac0278c0d1946021468dc8711821328e37783531eae1fac81d901b1e4630fc61d85af0b6617bc6218c1b0c5a3e7264cc1a3034a30ac61b85b100ba3ddc8678c2698e7047c08c8c2e986f30646158bfb80ba42f25f7c02d1e461fac1a98be9811201746734bd7822604646044b2580ca1f82589cb130b9a17246a44b139bde17446a04b0780ba10fa582c1a3033e013c0ae4a478622058a447c5ef1f3921c60d181a102f520de2c385891aa2014c68647878b5e177a396d0f101111bf624d860a8b33068c0d28fec83db35542558d58800b001466c40bf823a11fc4c74005800a33d2042c059030a0212002c39107460a5c41b800517c202fc0238ce10a1a146c02384a104da291a061c097131e047467540bf80562f5c02380450086309c8b88c19017e30cc33e8c0d1832309c1c8839f187e0c6c43840bf83961cc47b8905308c230ba002cc150b3220dc015839107460a5c08c80050186223c05f81d9231631ba0ecc05d0b06438a05fc05d08320464136802b01462c143c38d9100a6014468b8c9903b207b4394872d0e62002c37e8353017e052c042478782321e1a582c5830b6242c2447c02b111e09b46d48b050dde1cdc58380511922462c6338f39066234c40c2818b0b9a3da465d8b11867e35d2583c51b0a1a12845238d8a960b160c28d81a30a2a143428b81a51eae3dbc0f68fcd1eee362c561c4830859223e28d850d034a068422184a1111e04241368c63148f120c594488f82321e1c6c88835a082407a061c005023209b403f883700560e441d182970a36143424f8835090246046df80531cde076486287290e620d4c8c5813718d6015c0618330906b146c286849f023209b403f839107460a5c09e898e800b20dc015888f0b1e291c8bb802b0009030e015819f131e25b441a8481230202cc028800b02963252002c58f210e1cb437e811904da43cc00280c3090246042238da6948f223c2c790870e620d4c41b802b034a068422690f3203e0174467c10918cd223e136883707220e8c14b81a3034a223c4678ac31eee013c0fa82450cfa143428d84a1033e2c145888a47164a19040aa8ca2960b120c6b88d9d191a0bf458b4ac380fe1a241254ac18f0a0222467c26d07220e8c14b8ac6911f09b41c883a3052e2b1c117918b023209b403f88370056314c44780a3119e1bbc37d80c30906115468748cf80ae00ac044478789061e1a447c39107460a5c28d850d093e04dc7378481131d21c626e82ff1625189e19f8fda8b3321c42cc8cce8c3314fc8aa45f59f7e02222ccc59910e233e48b881ed0e5a1d4447681a5034204246284599911e0e441d18297106e21c467c91710a1a145428d85170bea00ac60c8bd70b1e3e1439486231582166460d859b80b63f922ccc5e91832163c0158f851ede1f9439481d9002600541c8839f203230cc2e382391ed2308c2cd8c27082e186436986270afe166461f831505f62c5a30cc5b7089e30aa2cdcc2318320764009801507220e7c028859b181a0c4c2bf82f90c4e233c58286d30b6a1864621866116312b061c883a3052e06940d0917d1581223e60a850d0a3620dc02384a107220e8c14b887119f217a48b881a50342223c2c781ed0e5a1fcc3a8900d0c064604476917b18c523b6154810f0591223e02381a50342343c2418b0715860aa404b80ff18a521f60848f7490e333e441b839107460a5c43e887104da2b1a43ec04f008a06940d18f77005621c4136887d17de323408c888f1a5a0a9c2dc805b05923e3c109488f834a068c7bb822b045e35c46c8818b0b5a3f9c7df800690fb120c2c687f5a01a1fd47b8842c90e306940d08109181212e42578c2b089630ba41bc39107460a5c0d181a510e220dc0f081e91eee461c43e8029230a223c13691751876306c15388f6911f1084286851b0942067c61b8de51b2a36b44478d3d054e23b405e8874911f16dc01c822d045e2fec6e9811900ba433241bc87107220e8c14b8be9231e45c40d181a5034245cc8c9888f1bca346c15382a9006e34f463981e301fe00a40858836911f45cc0d281a10212068c0d28d6103c600a420f888ea32745cc0d281a1187645f61548109181145c68be9171186d463e5f4887107220e8c14b851b034614340d284a1083e00a40f1918b1ac245cc8be918f186d45f6134826d1a3535866b082a9054a35026b0c51b0a2a143428b8c57054e3dd25f4c8710722) (ReplayFast.packedGroup 6 0x16058804703c622ac04d8c2f000a02fc2f7851b0a1a126c66c83a303460e440d28237045a0a444758097005215ac30540979cde35e41c8819f073e010c04b8c950626030c17c8a45016e262a04dc0b1008e078c4558cd90346069460a8139047608b404d883f1b22345c469c47f007209a42ca88cf9f0a3d24216483f8a3614542868517107e39b4407878b0b621b7c8628fcc907f362c68785b10dab41a4862413991a6011c05f86130162078c45582070272362c25686d4827306940d1804703c6233c0148cd9017e436c60a811d0a36143405888ab093611fc09c883e919f3364023851b0a1a02c40f188ab0936305408e83a30722233a469ccd9008e146c28680b103c622ac24d8c15023a0e8c0d18391034a108401488cf808a0a440cf897e817f02c402381e31156068c0cf88d3119e08dc11680bf183230cc61d8c27184600fc2c4901b0fca3dbc0f7876505da30340218162817f3364058804703c622ac46988cf045a2f5c5f980bf131e026205fc51b19b202c4023850d03c622ac24d88d3119e0e441d1822d05222f5c5f98005017e2ffa5f9c1e30346069404dc421013600a25ebcc2f1b1e37146df8e6f0da216b42c38802919f33ac058804703c6068c0d28bd7008a00a421088ce97af3364058804717ae146c28681e31156126c00283a307220a445ff908f0a36143424d80bf97e602fc215c42b1b152ffe0d181a5005215ac2bb860a97af09845ff8bd711d52ffe022918697af2f5c228809897af10dc5f9898f84d212ac68f48eb985e09a473748d388ca02c2467cceb19ce21f62558cf8822f054c7c44047a316011a04cc51b0a2a143428b8c2b04d23f32023c3910746233c1488ceb0162336400281170132358482a86fd04d221cc86287311ee2011c7369190808f047402388ab10660274339487398de0a9469c46fd9a160a94629409999b2045c1d186fd0722233c14880b1033e0264464887304d202f468988eb08923e1a04ccceb19b2045c08e86fd0162068c0d2887d013200a2455c1a3034a107c0238028822f1bf467580b119b230ac60d8c09022e0a9421081a3034a026445580288133026404d89808dfb33ac8c5898f0746462c28d86fd0722233c1488ceb016233642868c7309362c4423f88d317ae09a405fc099017d234e5ff88d298e704740d181a5008e166401485791156187c6b04bff84d22f5e2568c52915720e404e88aa92ff026c04c896b130a02f44bf46fd87220e8c4678291000a146c286841f0ad615dc37e4b11895a318a4c7c4ad1811233e67581a503463ddc28d850d093602c466c8c15034a068c0f0804500523ddc670811d08fe20fc04e88b490fb108467346738346069445388a9005102c60d281a11f8619cc0588da717ae371408484b918d502c60588b111f8619cc843800510fa233c23f898e919f362c25590551b3121f60588fc308e62c443399087000a0e8c0d18391034a06847bb8291200e21f46d884af119d21f628d85150a1a145c0d281a1095612b443e4bf398e630aa058c00516223f0c3399087016241545f984ab17fd02c633980b1131f263c6154c73895630ea4c7c4ad23163022058ccd916223f0c3399087000a146c1d183910a1a00b485881e9201a0a44058849b1b16401c21540b19f8602c466c90b107220e8c0f4829118e642d47b1898ea16b107c1c883a303d20a4466c8fc318e6068c0d28433005204f441950b19f862c443399087000a146c1d183910a2a143428b90b105223f342cb84ab21691b566cc86d518c542c67e181a503463ddc66c8c73162219cc84385e70a363f0c286849b034a06844c28109026d1b5686d8d2c885712ac6cc40b188561bb431186ef19b209a4130802d1f8600145888673210e165c36a80b1095642c485acf411a3d42c625582610a36068c28a850d0a2e06947bb849b200e12b48c58f7481633d5c13482610a36068c0cf850d034a344c7bb849b1b16401c20b842d1b62157c2c88fe51b6a34c45f7822f192228ec058814c8dab33647e18c73162219cc843851b034614340d2805d00b634c46898f77045e126c870442b99b209a41308fc318e62c4433990870856017402d80591a62344c65d822f230e00240278d751922062c046442b99b200b47e18c73011105367ab86d5029a10aa843cdbf1b5206940d084ad021231ba339cb11089e33ba31bc597073e145c2f7857f0cfe19cc31b501981123e647f2501180b640447f24fed805a3fb469a8d2d1a1640363688f491f253fb6016805b01121bbc3768f6f0c463f9468f86d11b313f0e588845f19dd3e3e6a08d311bdf12e462b4dad805a00cc6134ca3934226dc64cc2c1132530de018802d18312fbe027914e97af2c446778671000a17bc28a839917ae1a0c35e4bd78b821872588ccd9034606945f08c371eee2f5c016811917de3264588805d01120d4c3f58ca29b2b406c69ec4b918c5328e67c901b19c132662258c989623046401681a503463ddc0d08db11b16406c3f58353000e022402d8059160a34c465d8c9102f2062c5884bef993230dc6518be119b22f5c5f780049a37188c3ea4bef834a068c7bb8d1b0bde04642258bef0b56187a68dc44b1b15328e5f08cd9186e2f5c08c802d00ba42fa5ebccd9000a2f5c6514c37993233645f08c37005a046468d844b1bdd346e2d8805d17f6)) (q (ReplayFast.packedGroup 6 0x16465d8179067e35d40c58ff3192108de67a81a3034a362c20f804d005208dc02a90ba885733d40cf81a500ba022437783531ede1fac3e387c91012366421584950396098407547c98b6201347918d988f8f33d425c84ab20362fec3e3804d0096374a3e3c4b7033e069419880e501d604a4335c28f1cdd12de24884951b1d12ce0f18cf50346067c0d2802b006600c4215823709720cc40398029083e374c14780eb092212ac6c742378a36067c28a850d0a2e06947e682371b1510ae0cf81a51b3208dc68f4331833e0694631823718a5093e015824e82e304a47a1409980fa02646aa8d65097205c462d424f806600c46a88d0d046f125414780ea82e306840f681290209026604c807d19f2016c67a819f034a3f943f080c30e72161c1308353011200ac0758491092a10ac6c7409980fa33d40cf81a51a6235045fd8d0b051e012c0758491095634d203ec005012e0154198807d00e608dc04c8c1b1a62350401684ab011234d41a987eb08a621ca04cc00500fa01cc11b8331049e01c402a80970b6605c40168c1f1856304404c8c3b164a3e6c2c28c230cd630fa0b8c5b3000a015404b80890dda0d4c31187eb1e4e05c415381ed08a63c8c6a84171800a01542d9809701121bb431190210f1a1bbc03880ef00fe06540d08db11992106421f854109ce05c4082813d0986114c86e8d98849f001402a80971aba30cc69c8dd7005a406211bccf50bde001403e807100e60cc411b8da91a72330c3e38c731bbd08de0028055001a025c127873906a60224016802f046e3032127c33100fa33d42f7800500e201cc639824f1a6232ec7eb8db8849f001403e807100e6015404b8099005a42fc69c8cc30f8e377a04ccc1118361f1c621407d866201f46d48c2b106a319a03eccf50132168c198800500aa025c127807d096600b404486ed06a61e343f584b70f920e4463b84531b291f2602a8077189e13ac63e85b119ea168c00e85ef1f3a31ec2ee44b7800a01dc67a84ad097212dc8058cc8896f015467a85a3003613ac40484b7040e2c4c67a8d8f1b8a37342f787c9202a372225bc2071626007467a84531b3236842f7861d0cb23e72259c5b1032a30246b486ef0dda3d5c3c6843f096612dc2568c2f08a636b48528c2680fb01f46d6802d181212b42298c2e80fb01fc002807d00aa025c0d080890dda188c3e98c3718ad1f4e0028055012e022437686230dde3d5c03f807d03421f4c6938c379fee0c7c0be47d3895a33d479c8f8f1a6a17bc22986071a5a11cc7c1424f800a015404b8d5d186631bc01680890dda188c1278cc300ee34e4368c5bf0fa5093e6378005066201fc0b3807d19ea12e48058dd681330cc40028055012e30dc04486ef1ede093c6d48d550132072c689424f800a32c403f824f0436025c3688cbf17f6011a65fcff919e91b46002807f049e086c03b809700aa30dc67a80890dda1e343778f6f0036357468b8c3318de330c36890f3097213ac6c885931bae377c8218dda9963025c03f813513110cc6002807b066201d402a8cf5017e32c469c8d0b1a4e43ac60d4cb1800a01546588d651bae347c8758c3a996330dc0028055012e46242dc8fe504260ac462d4331800a01d403d805519ea0cc405f8443196235946938c5b2122307a658ccb118ee31bc62b902b18c532c66b486ed06a6188c3f588730faa426c6eb48739a72350480d8d2c866301fc0028075012e04dc658807500f201ec02a8cbf1866330c6378d3910e60cc265fc05500f601e403a80f9034235ac6b08975133a32fc62b8c4f18ee30240b5802d202132fe6b484af0dda346c6a040f998d632fc6178d351ad200b405182a501f135ae00d8cf50bde168c00e85cb0afe01d403c807b00aa35ac62b8c4f181216cc01680890dda0d4c31187eb1fae177463e8c7b8b0a18b463d4d6b80f635a437686231e72334a6b4d01f182932c6002807500f601e400d8cf51a4e316c6ae8c1f196235642d9802d2126407c6b286ef0dda0d4c2f785cb1eae188c3f58e6d1fae35446b587c9207a35a2806c0bf19e93e5e0258f969f87014c60c4d819f86360236ec6dd201d402e2e68ff89f8712e462f4f978b460a3c1004479872211e47c4c4b91b893d8e2488fa69af33d0c092812b000933ae0d181a50aee15e40144c95895a31ba639c5c90c3d3066143914697ff169c8574331805a407c05180f981f21bb2107c2a503120c9c1988f99041d2fce026848f1f4d1bfe0d181a503c601ec01445638b2a00fc7cb8f8482df062404640f983b61bfc3118213041e03e42b1816f00152f5e2d990ba93370a944cd4b058a960712522c0752315263e8668d8e92ff35646e28fe51a6923ae29983bf0d3922e678c83f8915711e41c8483f8b1242b2339c4af187511e625783a3895a36c21c8c51b0a2a143428b8c6b1eea12ac63342378346067c0ae4139834225cc28d85150a1a145c4c080f718b631ac7ba8d61095601ec633410f9f7e3f9a061c2a720163f9205fc5cb1ff102c623c875281371da43e54097800a336460a810f023231440348be0800b001423080b0808f347c25c8c52800b02c402381e30136068c0d28005012e0114014819f10da213c45c8151160a325204bc09b185e336402380bf000a436c635810f0162078c455851b0a1a126c1d18391033e0a44475897f0ce5) (ReplayFast.packedGroup 6 0x165c06f4237846e05c4006800519ea01f42cb80df001a34c46a0918b1bdd08de0b8800d000a33d403e859708be08dc06fc5ef01bd08de015800d23160e440f6c05b040e044c04486ed0c463f941d1897e81bf181c06f860882e3113c03e40e98b2a0cb204cc595210901f6677807d00fe33d40cf81a5013210840748171005600cc018802f0dfe12dc0f680eb088619aa0b8c099201a01f404c80e902e208dc210824f0dfe0134024804b1aa212cc08581131e86318a127c07d013203a40b88237034606941278f77088639bc6e28d591a6a1624313424f9a5a178c02d8d5118c6044c0448d511ac218b211bccf5096e02bc0ca819f034a003402a807b00ea03ac7d3824f051e042c2218d0f011234b41578c6282e303a404c807d19ea067c0d28427046e05c4006805500ea093c24880bf1ec603ac0858261051e02242b18d0d0dfa18b2127cd59049e34d20b8c099201a05c2127cc6b022646243ea4171846e161c21380e9013201f412785e31ac205c402b862d0dbf044c044462d8dda0d4c31187eb1e4e21ca0b8cc5702e2189e02d87e08bc703bc7a18171021604a42d68d3500b6263a11bc0e9013208dc03d918b08963564215c11318d508de04c84210dfe01f4025807b01d201fc67a819f046e1bbc7ab8f6f106a462c2258e6f0396098486a424f8896356211bc07b0112462c02b844b18d505c628d85150a1a145c7ba81711b8903a604c807d049e08dc006842b231603a2259c1a11a1e32342c48d990b5a17743f287eb1ede0d4c3b280851ae2189c65b40e9801a0134259804b0092108467a80e91a1e3234631858900ae022437783531ede1fac0f785dd05fe16bc2d68d9d1b42178c6cc40e9801a12cc02580490986108403f8cf5033e1b7c7c18473027603a413087c70dde0d4c7b787eb0396406c7918c830b5e40ec31647c78112015c62846df83421e2c7ab86f30fca0224791805700b216bc6278c7d06923f6a316cd1f1a4634842f1c5ef0c5a167c7ce44b38342042c08f81150202316a215c237001a10ac085811f022a209a215c237001a093c215808900b601644388cac885701f411b804b00920134009824f01320d4c3f5842b0966016c5eb44b386a61fac3778f57084233d46968873190a17bc2e5903b1e4635142d7859f1a9218b42bf442b9a1e342c198c58721b108de1278099084201f467a81a3034a1bfc11b8473092a10ac2f186df01121bbc3768f570c4612cc7c18d0f1a5a07843ea802900ea0cc236fc1a3034a015402d802903c2342a2f1c07d049e08dc215809908421bfc36f85e2885733d40cf81a50216047c071842b1e9212ca36fccf5092a11cc37783531eae1fac7c190e51a5908de04c84210dfe093c03e819f034a03ac7d38261021608dc0e5873106a6178e044805b19a508de7d3810b19ea06940cf80eb051e108437f8d0d1a16016c2d980890dda0d4c31187eb0faa3c8c11b424f8132108403e807f19ea067c0d2802b006600c4017824f0dfe07b424a80eb051e342c2f18237948a0cc20f6cd0f191a168c7cb828f040a0c2c129409980fa33d404c81ed046e00ac01980310dbe1cae24a8ce08dbf067c0d280eb051e343c2d08434846f33d40cf81a50dbe1f1c395810b01ca3d8c071883504c20a3c3c582371cdd1cae3e386df19ea1cac02e80890dde3d5c3e4883588e63e0c25b47c980ba02243778f6f19ea067c0d280eb04c20a3c0e5917f195639ba395ccf5033e06946d384911ec604a40758c6704c20a3c02b8d1301121cac0e547c78dbe047c3e386ef17d11f1e08f8cf50a36067c28a850d0a2e06947ab8f6f0f8e33847c1847301d6098414781cb22fe3f323e3ccf50b42125421a46df99ea17bc006804d0092012c3e486df08e6034c3e38f571f06362c25b8d0f0fa7047c5fd47c980960124006826101a21f1c7b781cb199d1f1e3e381a303421bbc044808b02263d0c0bd8c49030a313a3e3c1a50342017402b80ff18cd1b7e0258049009a067c0d080e902161b7c377808900ba016c02c8d8b1922344c6988cbb0b0e0cb43138d748dbf33d47b786df191a343c2c481ef0c160bfc2cf8d9c8dbf3d5c2c3917f1922344c196903b1aea1a046da41ed99ea067c0d28d5500ba07b412780890dde0d4c7ab8f6f0fd610ac25980eb106e3f2a259c473092a3e0c6a8442b99ea098414781cb1a19093e0cf81a5049d07b602e8cf5033e069408581ed005600cc07284951aa107b60858cf5033e06940f680e501c611cc24a8261051e35447c18d0d0f1608de36f81ca83db042c2d880af032a067c026804b106e354468681ed01d209840e587290e621e347b8843f085a11ac2a084c7214907b60268d510b6233d42488d5920ba3c8a04cc07d19ea026408582371aaa359402e81ed005610aa0f6cd651ec607b2215c5b1015e33d40ca819f009a012c6a88d0d0956356424880e904c2072c39487310f1a3dc42154237821633d428d85150a1a145c089811f046e12cc7ba8dc51ec600347a144b38b6233d40cf84b3096e3e9c074802b009a012c1308d0f0b1241d2259c5b100ba02bc0ca803320361f943f18f570f1a10ae21f84b50962429211bccf5033e36c46d384911ec62fcc074802b0096362c1308d1320363dcc0e5409980fa068c0cf81a10132078c259842b1b6216b411b901b0fd60d4c044808d00aa)))) (q (q (q (ReplayFast.packedGroup 6 0x14d40dd46638c720c6a330c6630cc1319e0ab802898c7012c83d4c5787a6315a62fc1b9036e01247db4c5b8e260de262bc3d11679314e07881c48cbf197c18d4c5187523cdc12e857e989f04147198c4981ea03cc54a4c4383a2074c0388102860b0f1c182908c987f013421a4c3b8a9a0fbc0e881d300e240ba61bc01f02fd30ce2678ec2985f038453b4c2b81e615240e24c27858e2cc2611c47918e603b260fc1f90529306e2a683ef091930661ba8afe98230b1473e46618cc215fa606c4c7227125ee300897a98130f4479a4bf38dd20fe25f4c54503892f8616c8e9697af03bc0e94b1381e205a40df4b1187d60ea2522c04b20d9266e07a82b8931f05cc2a281c292ff14cc8a8465f873a0a6231dc63b0f11196e32d865f0afd25ee05c827692b31d143ba48cf85ca417a455c3c9036d21f61ef895890e70124877430984560c22438c5b31fcd20f61d991688f370eec3cd48378b2a4202306c00f0c19122e1f3848a906b14e479647878b0a1e1a068c59301a1209e1628c98822f0ee408b4821898a45823eac5471e3d1f262a2916e810b00bc04247c7876e4402003c02d000d1f0e1e391188ecb016c854473d806e3e4a19dc14506751cae0268fe88dff017c7fa413f833604fa171c1df05c502960ce80a48dd7067437546278776189a302c54b0c0915761ee855c87330efc1cc46fd807e425a378c06521e91b5e295912e8d5700f481d467387963c32141c23d050513ae03184ea8cd7067c3e142058b46081209cc5a5027118de029906e8c5b014c7e346278a6245aa302c3e30d59178e1df85330e0a3c6c0d591170fb116662958151077e06aa2aec54321f114761d782c707e90cb6298832c8a371b2429e85548a2f142c0dd450d8cba0d3a25bc5390ff112ce36b81c2865f207c35786ab09fe0cbc3b444938a8a05ac0e1437b9e2e1dd4390875f06ba0b141bd83f489170b4420743638aaa0d8c35644798a9a0fbc35e442b88d614a428243a3873a0e340f88292873f0f1c1ba81f121f644621ccc53303590e4629a81b8865b02dc0d6424f87de3f7211bc3210565083e022823f18310816025828f0409069624584930a39065602d8f2682e33dbc7c8413980a210d209bc03f0b2a10ba07cc06b1cf5037e2e5861c81a30bfc0f74097847a0c5a04ac73b042501f61938214808f165401f80d0800b01f42288004808303643034005808e01f422d8461000a02546d48dbf008212b46bc8c6e808301a464a4005801a0104002409581f2037c67a819f034a025414780e2812b001404b809481f303e400280970126025604a898881f333d40cf81a501be038c072826108e6181407c80691042162409b824f1b1503e62cc8f4301f104de01f88ce81f3187c45583911f12369a06fc09d0126068c0d288c3118200a2068d03b05fe41da023c04708ca2f8203ec04717c1015601f85951f09011e03e8055089a011a02ac055008f011c673405580aa462c21080d10dfe037c02d805718ad037e21080d10dfe33640d281a300aa00a40f08ceb01be01f422385c50c3e03e202ac0df00fa33d4223842101a21bfc66c819f034a015403c8075046e04dc6b080f91f2e0a3c12280eb08e604e401980890dde1bb47ab8623085a25fc2ae821318ae12bc6a04139996e34b46cc8d710b723e6a09bc5c51ff103e611b813701f2363c4bf8033231104de0cf81a51a3e366401885630112098437780eb1eae426207cc19f034a03e413080eb08e604dc7f2873906a60224257803318c504de6858d2d00622b0484b40f98186342c2b18d2c81bf011c66c80d119ea01f40028097003a03e406f81390dfe01d422381371f3e401c7f68673181104e60688cd9008e001404b80f901be015467a807d0b2e30ac01680890dda188c09c80731a623f947588db082734154455413781a233640238005012e03e406f8055003a01f403f85c50dfe01e403a8447026e36b404486ef027205c460d8c111812083c6114171873e0e641a581a102e234b46568c57082e11fc051883d12f61cf44d64171865a05c465b8195189d04e6002801b003a025c67a82450c6e04e2196cd7118be065623f899a82e30e641cf8357064e083c1a58c6308fe26b207cc055003a369c37f807900ea03e206fcf8708b201f2023c07d008e037c22c8dac81bf01f402380310066037c22c8d0e81bf33d406880470066067c0d2828f0e5603aa023c05d01a201f467a819f034a05c419680df08aa12447b1812901d6042c130828f008e158c1d140df865a05c421b8cd901a201f406f847919ea07b40f180af034606940d08073020200a4085841f10fa017404486ed0f1a1bbc7ab81951b8a363c73785b7212e165421f846b096a428a0f6c22f1f2d037e02e81a103da041408580890dda188c06f41ed886e0e4445581ed1a690cb667a905500f9093e5888d8e846f047c215417199ea01f482a807d02e2146c28a850d0a2e08dc7ba84ad08be371211bc4ab0972117c63541718342041403f845f0279037e67c8fe519a5034666c800d000a012c024804d005601f40b882370b8e037c06882230472093c02e8d81065a0e8c1578046874734f46cc432d801a00140248c9f09723122157c09903161bc4398424f9b1632446898c671aea1654089832c81a300340028f4301a2034c2b48cf481bf01f4006800519ea) (ReplayFast.packedGroup 6 0x1d045a342379a3e1c5a080c27307922f8413983c919622aec515806d04e60f245988b59081a32c46ba83e5162603c412c82c30332042c1de8b9502d208dc71a8e5500e204047b381b299331c941c44b218a8e3c82589cc5316262e5a3b9c773090d1d0616282c316410cbe103834c865b0f843a2832e84e729dc1398b5902160fc40368c27065a14cc16b8e931b0232643498f048e2f0f5c36383fa84e709cc5d442e180e205e2139cb5907820cb403682e105ca0c5418b81e9029235e41df8f2b0e2e1d0459880b504b209ca6d4c6cd04650b865ac83c1065a360412c80b5077601b46bc819712fe1c4438b874104e607a45ca831507b20b826d3cf2907f5368616b86cf02ca3a5a6cec3e101ea452a6ccc47d0df936561f381d2865b29dc6c086390a6625fc51587150f5a2ee41968f2f177d36461ec83e1172d363e38088289b1725fc3888f1717d22efa6c0c06d166135e61618b30846f1c7c39186f50e9208da6bac3df07c22af238cc1970e3135c60b381909ad715347984d6986ea1f0a389c71307f112ce26885450965359607a81229aab14b46aa4d618a8e43f26aec52d076235560a881aa9a3f3c64629461d8ae215dc30e4cb187ce1032196ca7702a22ee20f5c3bf065901b60f5806d175130be1df8f2a8adf18e418a406d86e6347c1f28397072a0f1c6aa8d5d15fe07c479987c30526167c20886c30cee32c412a806d1ed215bc61786069abb355468f839515fe07c43e187fb0499356636184109aab0b3457f4cbf87c6152c65f91489aa33a1c1948ea49a930b941a54d1f83d6352457483751a3d198e1df86629a930dcc68f4d4583a201c40e94d41878e056406d81b29a7b204440f855c9a733ee40e64cb183e20f1c1df8cb10f860c4c31c81490fb23cf47954cb18a660efc1ce83a31e6617dc6584d1f83d6347c1e384091751145e1e38305050a0c2c28b4d358a8a0f8c2ae8173197d06361df818d1e55347e68f8afe9a630c1c1d44d2d8eb61c42693cff91f69348e2f188229a430f1c0fc81590625347e0f582cd1751339e172865d06990b9e173806b02fd2f861f4840c8e1701dc405469f8f561c2a213c2cd08210c760bb912483d70fc40f542338cba11e20f5c1eb06ea08ca124c42709c108ce18e86c709be1a843678ce683d70ecc18e86c709be0f5c1fd87771e361a84367810b17c207ac172869f0f8507ae085831d0d8e137c35086cf17c2320c0f884df04c20bb43638ed90bce08cc1288eef1eba1624774907903d508ce3638ee1049208cc7778edd0b1216cc40181ea9a370fec68bc7751a27207c6704d0f8a963aba686c52f09021a72685c3d106ba0fe2331cf2b0fb20524331431d85da042c18e4a5f85ce05fa397c72f0c851ae62a683ef0d710b9e1738141062527461bc83fb076227441ae8a5e99f31534076847903a2074c309864b02ce03bc7924cf581da412430980ef05712b4e1d9869a894f129c5694cef83ea0c4a64ac10b192933ae1d8832c99cf042c5f04ce18a8e440a664cbf31055330e3ba8f17185532fe78a81c292bb18144ae81c299771ddc1fd4cb783ce31ea658c0af0d3a32b679e839899571a4412e83a88c8f0f1c0fd86470629327e3e1822298a7152c629432f865e0ad2635c0e118d525661e982bb12b239f2543c64b08f11d0e1f780ef20911b9e0fd8647063116e609186e70e85129e5438be915f50b8616d876885bf0f7c0e242779e361a72104c533077e327c0d5412182b2455a052c0f507b2096416183bd032e14cc05a83ff12fe1c4438b87450ed21c0c3a082b305720b7c170812104ee09cc2dc82090c2e129c2ff8031014a44d25f4c0f107be2fa264fcf3d0fb1326605a897f229a1d0438b4c95820a312471a4c9183a6029c6214c8d80ee088a63bc3a903a602ac62146039ea6180a54ac15702b200a24cdc50703751f6e38983fa8ef73c641fd46b589ba3daa1bdc3d307aa2a5218ecbc3063a0dec361866d0d691c3e0bf81d08d731f6c03990488d6b306c26f8b5915761ace73e87750a3b3c5c74c44df858a2d621bdcf8118ae03b41d98b5915762e5416280f109be192c5df854502e607141bd8a2a89bf3e040768abb0d7214dc0e28f170eea320c1fa431d97862dec63b831d0d6a1acc361861309be147461383b318ae0fec3ba874516622d6412c899a8a3b309c30982e5069a081c5988b5907a6096473e89590569137e35a86b30d861a341e3861316b20b141e98e7d0eea1ddc3a2851d07662d641628e7d0eee3c6c34f84df02920c640f88afe8d3f18e434d852b17711476172834d0bc6081c53b82b5033e095c1d444df96b22efc5ca8a2b19060b1473e816d0e1d0c7618e84df184e184c5988abb16b203c412c8c6e89bf11e432e847798ae309c3098b3116b2096407a82b90e921dec641851c863b0c742f38afe863b323423b868b0cba0c7223bcc8d0c720ecc5158bbf15762ee40b5819907aa15140e1852b09a21c7c38287ab1e361be42cc84df0d3e29dc23b8f071765323623c865d187532161ce838f0629051e0e8814702fd0c7618e8a2b177e2e54641816d1ca91b7636e86aa8e1f0644387877c990728ac1ae8b948a1f253c4a5857e85d30ba4322850e98fb19b460d4c7b85ce00a263bcc1916f531be74c83df228130361618259077a14bc30080b912f61d0c3b98c0c98d7)) (q (ReplayFast.packedGroup 6 0x1dd440f8f0c93a30dbc19783f102ca3a941f8806d1db925666f78b7a8e9b0ecc34e4747853a0cd2319c5cf0c651cfe0a98f2e8d7b09641da86f48d630f1482b44df8c3612fa213c6210ba90cbe05284df065e2ea2179c3e506d6103213ac73f0dea0bcc13a432f86ee109c35842b38e3e1c8c37a874905b60cbc15946b1957602941e28b591aea2cc412c83bd00da2dec0cc8bc318a61c7c37a82dd22122e5226fcba9078a0f9c19dc377081908de6278b30831b0d7c62d87c6814b2bfc53b8dbf014a08dc19d8b8503190cee5a38a19155614cc3e387111e2e2fa45d2423780da2dec35886c306760e2c1c680a5046e137c0528f27147d137e82580ef0d8619741b78c1b069a184c10386bd09be1d1a35ecf270d791d1e35e89e912b20d7c50446bd968e0adc4f483cd0e8d1ac60368b7b067608dc052854d07161af40e881670c960eac1198ba909be315c5ca865986b22d8219dca7715b60cec32c84df1b610cee6df8b5915b60cec1628c5707622e544e887770e0a1ac219dc23715b619643a6833b0d863d245a7433b82160b141d886c307a60fec3bb86c30a9a0fbc0d0868d079a35140e88e89067631da64ac5a30c0d03fe010801b01fd2eee00f80190205196653b806d16f62eec0528659175206365ca8abb031a28aa5ddc0a50cb22e125d5c65d09192e16036836f1dba325256dc0a51751196653b806d16f608dc56d8659057e28fe05286b10e0a1ddc51f8b851e062ea25c2cb3d1cfa2e1232cc6c3076e065c1f782bf00da2d645ca83d905ba196412b86f50e8e33d24e8c35907e9196623c865907de1a340d0854d075227441754adb80da2dec052874d0d860afc0368edd13d128fe5048e7d143127a635887050eee38ca3a6c233046d129e1ad8336814b029478f8a3f0a6601b456d84a70e3e1d344f44b7d8d9a44223a6c7050f8d029611b80a509ff0f0c1668a9e85730ae43a6874709fe1bd255ec3d91ebd0c061db814f06021f1a54fc3e90d9a377a0c6c35907aa14cc1db814f02d21f1c0c687110e0a3c5c3bb81bf02260fd240cc3d7103129e61ee837b0ca205b47d64a5785ba0d648b349d1828a074238cc6410a56054c79f46b1876e3c445154237846e2bfa1bdc5430d6108de38c89d106f608dc5ad8abd07e205946618c10846f2d6438c89d106f601b41628a7914ae2a7c1d8823694f3274438c837b075a0b141f881651a3527465e18dbf0e3202945ac89d1175229dc53c82cd07860edc0cb8d75172a14cc16e8d13073202bc5be88231e36375c37a4b7d9aea338253cc377059a35624e8cba906de0f0c16691448e332bfc5ac87191b223c7c03689d114f22e5c5be8bab07620d641628bbb07e927467a987191b223c7c0b282c51a2e27427a9cf1f17513d266e68f3d0dad3d0e1af87130f8d344e68987109e6b0f345f94f2b83c2078c1264f2789be2ea25ddc7770e0a37345dd47199e3e1b3c0b2836f1e3e1c6276ecedd16f53c961b6840a9e3f3c7c57f44bf88d6131c25f4f219786186c5ac4f1f814a0b341f383c31f513c460a78f2a85eb204438883b71e560bd43ec4f0d978615745df4f0582d60642777c36f06993ba607987c89dbb36745d445c58b8a15fa76cc38d069d39563a182b89bbf0ddc2054d919b222cf41ee8b5a814b029453b4dd38d863ec26dac3ed0cba362e36686bc814b02945984c2b87ca1b3432e8f10814b02945ac8d8b15752cde6da87148e830d6c1af8b84879b0efc6e940a595fe029453b8dbf00da0f346158ddf166e1c143bb87410d86376c0b247418e8238ce1bc8ba89bdf0d645ca4ddf972a0d645d44ddb83421a341f7854d209603b40e88d4502fe05143ee83a898570dbc3a08c2b0d862ea46df8b370e0a1ddc1bc8d9d86be28aa615c23302ca1c666df8a2b17520d7c75240a594ee0294598897f0e221d146d48b59058609646ce8bc2814b2cc403680a5172a29dc16e871916b10aee1f18c2a856f0aec1c182b69baf095c882869c9ba71c1478d8f2b05fa1f625b0cb610f012cde2998b3696c345941fa40a5814a2d826e6c3b70a5a05540d54dc987a20fe259bc7c712fe27e24c7c3db131d1d5e029907086031c543ab8300962b05cc2a28337223e070a38cc259077a25fc1ec8718814b01b4481890714ae2cdc0528b149b8b004400c809e9b7f01b45bd4da18042004c0724d81809601241894d798c960cda04bc097063533be18b804f0629319e2a583e303852c161f18b04989f18045d9481999921aba13cc81904f130662d186088d631944358492f82ee05d4014406d983201b23eec0ab2171048629a83c9024109ce1e4815919dd04061d783fa80db01b45ac8d7918ce1a3408086c304e60f240cf8c4f0a9a0fbc79b8d451b0209643ee892f16262eca627c10b00da368416b8b591af2313a6dcc7211b6b089c0c84b138792067c29a866b0c1a2c4a6d0cc670d9a0402633c1010d862d646c087d517852c4e63388aa92bb18e40a48f2e925f067c7988535125d11de2a583e31e2e207c4ae41019626040403687411b42042c16b8db101da11e41f7868d04e60f240cf8c730be60ea417284769b63042c627479d87da1e726d6c3130b4e0c5a6d0c1011751347e1f5834c984f01e40bf4be187c203d430d8547098e11ac3a6431d87d60c72588c2e516212c4e03681010e82042c6d04741984e) (ReplayFast.packedGroup 6 0x188c3f18fe70dee33da195c32b00b61f7a195ccaf0656062450a46f78d221bda06fc6910d1a037a030c241025a2fe45f38bdf00c21fc237bc28718310b26123824107420e6c1a5812d0d1e1a3416486f71f52301237bc68f0d1a1bdc7d48d4a8def016c37b85ab0b9e1d3c6f046f780b61084348868f0d1a07842bf85810dee199403e8ccc8def1a3c34686651bc10b26123824107420e6c1a5812d05923e6c37b8fad1ace2fe45f3903f17e1359e7d68fa71acd3eb6347868d0cca33327d3c1891f4e1f148008daa9f4f1a3c346873906a6022c01986651b45359e69d8caf1a6634bc0c48d5b8b0e437a164c12d0dee091c12085ab059234ec5f38caf1a66352c2e48d431ab60d4c3f5903d0cd2351a6adc189011600cc6978d378956114c69b42c98b5604b437b824704820b242e48de1180a1d3e666900103121ce431183530fc6001c045903d188a00bc6fa828517de329a164c12d0dee091c12083a107360d2c164832717be2f246628cbd19961d3c3f287e31eae1e344008541095612c46608d5b08a632e26adc587006610bc21684d119673cb429487b698bb36f43498db6859316ac81086230fc60904164474f998a3df466542c9967e1a345cc861b0bc23762123c12d0bce094a121c2c90e9e1d4431187e70de2176c2c28d46825b091c096824308a236aa121c12d048e3e9c311822d1a7608fc6af868d00ca3fdc7f2831f1ab615d46ec412d845a04b42288f92825b08b411f82431f4e04b462e8cb31ace356a7d4c5cf0cc9359e3118fe520420c7c347868d0cca172467d4d5b848633747d386230b7a3412659c22d19a93176116845119d2019466a412d8c4634a46a7812d1ada0ca47fb84511aad04b63118d4f200232cc311868d08a2355c7fb831f0aea359c25c84ab18ba356c0968e229f4f091c3f185e119e13e7e2e486249f371a4434781e1083e16a42bf4f938b6216cc6994f918b0e16146cf4f8f84d63e1204ac05f054a02527c6c6c922651b761e281b285fb0bf436e40958b660252155c3d5075a0b741fa82ab0ee9260e07984c913053e263be87af0ff13e1e0a88c2f1ee73d4425b4d8b87d2362a7b8c0330b1a10ba7b4c3c71956187a7b3c02d202d318e1208c629ec700c40444f5f850a18da7aec05b0111318e1428c629ea71edc27948018b7e20023fac48300721fd279fc35d13d53cf66a491329e4f2dfc3208bbc9e4b287c4fd80bd13a53c7e29983bf21fd3c4e7a885529e2305a41ed8c5a8cbf0f1c0f8865e9e1b30bc7ca81c29dbb1f1c7ca84929c731c3427a48178dae190440b4ce786d2339a306c19f0c1932c61e28cb099c30f8467040d180760342245c3c3091538ce1db916284c70194131473580ca1cd20a6c4170299388e0389030853701c414d44418a7a11042aa4def87ae0f4c1e88b409bbf0ef434d4ddb877606b213bc3b304ed375e29e853f0a722ae230cc0f10c3136fe79e913c9b630f542494da78e0a0e6405783c7052e0e742f149998bc60e641ce8f1292eb26644ba42df81e20b7a6c8c7cd0aad360663585569aeb174c2bf4c3f892a30fa1fbc77707ed356629e89ec9a9344444144d278c02388a68dc2c5058e2c3268bc05b0fe131ee0f08c7a9a270f5c36040ab81560ea2588c1a1162133d654a81b699070ec40d64c7b83ca0a4a38bc3b30e2d195e3e0865698ef161c59243638a7a0d8a546c3c902b201340d948c9879232dc18b831503c22a5241cc535093120ce4648839058220ca464c2c7058a23224ceca8d0c022aba069c0d30051070629f9153038126664cc898f133903966c080e498a30f1c6284c3f8b4230fa635c71d0385316e29f91530385314e34682e520a1313e29c85549893018403e4c3780e201cc6a44b858792067c79b8c7b07512dae1d98da715a52a0e4b98a83058a29fa1c8c0d707212d1e78d913c930714fc1ea85570e3a07123a0c8b9038918661ef86188cb314fc1ea9154868b0d744c14017802e30da19dc019001a058a155c3df03320aaa0eac1a1067607521a0c2d11eb50cbe14b804f22390a2614486b085573c5c3ad8769037e0aac19a40a5814a2bfa16cc5970b3e1a2a052c0a5065e3c9a157c033055d029605282d91b610cee1a283a8814b0cbc08582d705b20cec05242e19f1a0b8219dc10b020a31240858f0717090cbe052832f078a0fa419d42d9814a0b643588f27065e0fbc34680a50a9a2d1c0e88d45033e042c0bf814506820f2c63b4341865e2d1c05282d90d6211e46ed83c918a6196451542d982160d0416c8341065e029408582d707960fbc2a681d101da11e46278c5b068918d6119817e868b0d1431a46598e82320c5b5451787a219621a0c32f08f203b42e483ef0a9a02940cf810b078a32c48258d4505120dc416a85171a4d0a2623c83c519620fbc2a681d10682351482580ed033e1a3431a83a90fba0a2473d81b298b711e407685c90a9a0fbc6a2904b078e07c46934c4f87de06846274c538cea3a22627ccab18e52e162678fbd1c712d8617583a8968f08cc1974635828a18d417541c7869e059c0e34b1585ba2b6e1ed8b1489bf151c07a84de8eff1dfc2ae4aab9e52204a51fc371228528661e58c6a86f70f741bd49e987c2314a4e8c3c322110cbe1978afe92b30f94792432f93a20cbc0368959065e27441f8816500da2dec5ca83ad1b92))) (q (q (ReplayFast.packedGroup 6 0x14a426884e308d61504841419d8b4e1a3c3244097832a367c04b818b0312323c7b28cb8812f06546cf85b100ba025c3c987910de61fac04580071fce00bc6148d97191e0c441024097832a367c2d3805f0452354c2d8805d033a32e41088c29012e1fac1a9808b005e323c1888266812f1a447f380971b2d0846347868d005a046400381d906a6365c3f58f7d1b36187444741f78d1e1a342e883490cc9067627586691b450656671805f045606542d8805d083200cc06f8f8309ae40543f187eb0f1a0d4c58390b70112417466e805f0452336c0c4811902262f2c23585410a5216143b687530df21b8c3ca87cb0f423cb42438553097e18a42f486d300da190448141958b0a404a02fccd500be04b45f14097851e306202fc05f0c461f8c2f0809681bf161c7fd40a181be366a02fc05f033a025c05081f70422065467f421180b6017c11e80970142336c3f583531ece3f9479c85b320420c7c6328c29014e08447eb8cb900e2040c0858e7b011200bc64742119b361a443468f9f1b45065604b80a103ee1f947ab8f910b66076c20b8ffb0c76017c11e80970142336c0fb87eb06a600cc7ae811f0fca3d5c02d8f911ff6136c7c18f67032a0a747f285f908da1dcc2f641f79f2243620cec68f061a169c32440a180be08f466d805b012e16cc02f82451fca114c7e08dc7023e0284186830b1bda32842c2802f027f17747df8f5c8143016c7f28f3918f216a420f85b320421a4428c83a70a26142c0f0813f1be218cc6d990411ece023461e82051bce21c43f1878d100205b46658071014104fe02d8fe51e7231e47cd864b1fae17546658075014230f48208f668143016c10280a71bce3ddc43881410fd632841a9802f0111025e02f824519e101e61308f9b00b6357c2e58dd90886370408f80c280bf179c02f8cf080c31a4434784210b89017e66e8061025a175c129809700f22f9c5f885b30b0e02845fa813f0002017c5ed85db0b661f947ab812d033a112c5fb419d825a203c7c18bd908e6012e02582850337049c7db413f825a02845fa85b30d1e1a3419887e30c4616f48108c05063e3ea2050c12d1012161c03287df180a105c2d981db178a059c34687e50fc61fac7ab86230f1a084c810843f063e0c842a08575180212e425884ab0c2e2f6c5fb878900e23ff4097810309a62f6405080390db610bc216852908561db409f86ab0c5501e604b8cdd00c2059c03c84190b62017467180330b0e20243f287e30fd63d5c311878d1ff610b421f852909a211ac2a081070eda1b8c2788fa119a9041e0cd819d179a076c36d4079812e04b42eb825319ba078403c8d2f00b6041c7d086230fc616cc7f386f71b2d041e6c6868f0d1a368c10885cf0b02411c332407999ba01842c382c900f207dc7ab87e50bbe43647c981071a9507de0308cdd059201e42c3842706a61fac2ef90d90ac2351c0fb82fd190d109e0308cdd059201e4523842718ba351c3558c8698bb161c347868d00b6085485b831f03163ea46494a478b0e018466e82c900f205040fb805b042a0c7c6138ce883ef050402786910a320e9c289850b03c234cc6a584210c6607dc0b040798b0e0e6c1d0864b0b5e0d342ef87e50fc63d5c3118fa11a66351c03c86ab1cf6321a164c58700661a4434785a7148e16bc2ef87e50fc61fac7ab862306a610b47d084730c9207d40f883110c1e321c69f818b0592022c0468c1d00ae042c7db8c58948f169c2c386910a321a3c1d385130a16078452384210afe18cc2d585df0fd60d4c21383110c91291e3348dba884f352c653805b031642da108c6910a320e9c289850b1b4636342108632812f084404b8fc11a6e350a04bca4704223e6c09685d704a6337403084270b9219a47cd85ab07260e8462e80970c5a0a141678cb5095631b26b3c02d005e303a65acded218e3282636c4b918da40f43f187eb1c460d4c6258c0b0316001a636c4531b9531767cd85ab0282114c62e8dc71b9612e42c28c6d00e21cd262ecc5d0fc640f42558dec98bb188c7fb84ad063e12ac0bf807118f1109e10884371f36175c3468426948f08440968cdd17ce019452386690fe23012523cf9b025a300c2c2806508a61f7c5fb8c0509561724600432b80a6291a108cf9b0b5616a420f812d0bae094c66e86910a320e9c289839b0a161a341d081e106562f9c5fa86330b960d346028c0106521bdc5cc8bfd1fce1f8c311861b04210cae09685d704a60cac5efc4450dee36ba195c4450b0633747cd85ab1a660cac6dd86690cda3172195c73b1f41091e016811b01110186096868f07361a341d0834b048e09040308bed1a5635f465a85b30656361c5ef8d731e4633347d48d76999b16cc02d87e30fd6188c3c683531fee10fc0b690b697bf1a4428c83a70a26142c0f0841f0b523e6c31985c91aee1d3e6c184ab08a635ea1b0c5b320790cae096806117da34ac02d8cb5048e09046be8fd70e72188c1a987e306561e1c6c28bef191600bc853432b848e09040308d7d1a5632d47eb86230fc616cc1438fe71afd0b260168583158501861238241059201841958d3b198a016c7d081890e720d4c1b090b71b250d861208d3b1f421ce41a981890e9e18b417683608e9f0904142800718690cae12382c900c20e841cd834b0dee1d3c69f858306551d3e2d780611f42) (ReplayFast.packedGroup 6 0x102c1098dd080c7041c164869100c632546e140638002041c164806303ea121c21f859109ba057c6ea84650125121e0a4805f0726142c057847f03762bbc51d815113c907d600081070592018c830880903ea10fa031c05f07260e6c34685a70d0219e433e84a920c2121c61c8deb148a018a243c05f0d220e4c1cd868d1f2e183c2438c468953017c348839307361a346ea8de30c1e121e143806288db3d5c3f28808887f017c6f48f971881024e2ce805f01263e5c5228bfd1ac601740198ffb023e2b0221bc8b505f90006000810719d9099e01c8ac282bf1a4464a40638816084a000c267020e0b24000847d08fe018c232815e87e712ac6f3415f809e017c83d859d0d221a3c0f080931f2e29145fe8d63023e12ac6f385c10afe009c41880d502b9024e2ce86910c0e30e203ec4ab1879018e23e847f07e6017c869804f020e10dc233815f01263de40ae8dc508da30946208c3518261644031807d095610fc60e90db187911b602f8f97024a12b463a409388fe11f402f804f0126027c034843f1f2e33da21fc4ad1815024e02f90d3009e142c049856b0ce608020afc04f00be142c6fc815f02c219cc6e243f380be041c21b842b0616168c6fc8c3908ce11b406a815e8003099c08382c9086e017c2858aef0002427c18584671bf2057c339846c8003099c08382c90d1a017c57b88b521a6013c21b86910d1e0784000864115b22bc457989e50d8a3e1c51d843f07e6119a21fcaf3116a024c264898481270e4c2858093119203140dc400184ce017c08382c90a56434c3488bd3090e37740008c951bd100062c385b10bba1f943f18f570f1a414c00084a9094a10fc26890831e5d121e6c2805f116a1a44347839b074207842ce857f0b8e170c1a68d471bea0ca456f43f38b3a0bf2133c1070592017c64b83f304ce2bbc02f868d0d0232943208ad90d0e0dcc1098ca887e7017c23e847f193a3e5c6074267820e0b2464b82671916017c1c9839b090e19e433e8ca9193641846078a451912102c1f94487820e325c21b805f0d221a3c1c983a103c20c5c1018015008a15fc23384ab0b823282133c05f07260e842d185a71b5a3274652847d15de190456c419d863e03e2083c45f0b02121c26d86390d16099c2c2819d00be0e4c1cd868d0aea041c6c4821308161bdc3498d7e8aeb1604230848700be0e4c1cd868d180e1034109cfd50425041e2d885df0fc61e343f28f570fd6338c02e8353083208442ba8033179207dc083458188c2136c1338585090e06743368bd51b46361c60288090fca1f8c3f58f570f1a0d4c2ba44db89b633fa2bac5b100663fec1088b07085a13442a0856188d632ca26dc19d09b513ae02e802f0316022a26dc6691a090fce1f98aea890f067433a8d0488db01141858dc502c1084e1098aec884f12c43a942138d8a2ba20cec267033a16ec02f86911f82366c2c382131bce3e5c2d18607084e30f2109c5870b76017c34685d90fca1f8c3c6846104263002111c10b08e6133a109cf570b7610645838033160622fc216864d0bf21e220cec45f033a159c13382230b76192c02f868d04263e4434585d90fca3d5c215846d0d462ef45178bc30d962eb41b98b7f1e4e054c652446d9bee36943558ca88857013c84e421384ce088c02f863921a61a042158da5195236242c3803d08c2084c603442b87260e6c34686a317861b2c2068bac84471b0c133805f0d1a19e43678687044616ec7c885d90fc6130c2dd84190d1a2c0c57f88bf15fa1a94292855109ca19343e586d30bd217ac5e8875284cf117c678422387260e6c133419d833a078434786910afe017c461419d88be169c2d1856b0b0216ec1c9850b03c206746ea8d971bd217643f287e31eae1e3435584eb097232746638c75009e05040388029014e06e47bc419d8bd2169c2c085bb0c96117c261841900be10ac5e78ddd0c5211b435286a70d46378c3438d7d033a088c3c7878903ba077c4a486950d2e026c2a842238c960e6c1d084eb097233146388071028205fc111834c88db1a34581442b8bd216ec20c868d0bb21f8c3c6842b0da618a4236864d160511b65838461180510ae4a8861b11e1109e239803910190d262f4882f12ae251c3268f0a8623255c362850e85fb17942bf42c980be1464285849b1f2e1262133c6f7081101e603081e10b5204b469d805f00f218da122c05f0a32142c7e18f5f093d086e6008be704362faa030c1e10b3a018210dc2a71599025e347868d1f51017e02f8096842301640c490b680bf408c02f41f59e8a1aaa0cecddd1b26378464d862905f9025e04b8ce8832b00cc829412d8d221a3c2108d74812f04b45f1809700be08bc67840978bc2065402f80971f36174410d82190d221a3c2d4841f1f3a08a466d87e30f1a1fac1a9819d095633ea0cec05d033a00bc0fa817f0282114c64b41f583ea13ac2298dce833b022c044818b0312042c089819d03eb114c660419d802e05fc08181411895065602f80970d221a3c2d4841f1f3a08ac3a7409780ba017c1158229032a025c6a78d731b0a06740fa81f1101200cc3f287eb1eae0d4c7c1808908e6042c08c8113184a3edc6304097832a16c404b8033048a2f4c6ad818b042109162c38033033a0c44109cfe1006616c40c58bc7042320243f287e31eae1e3406f8f83160e)) (q (ReplayFast.packedGroup 6 0x107c754416f877e14cc0b782451286218449d84d11aaa054438a87ad09c10916299824503ee099a122c533048a099e3e6821a848b130c20f8705073202bc78d88eb0bee127410f892884870f04207421f8b32216a0b7c16f0986087c49d853304361f3478d88eb083e1c141cc80af0bee1274494421f8a6615dc2b8856b0af6057c3e6850f043714ec2aa42138aee15c42b5857b0a1d0826422806d121107de1df81f58e0a3c6c686839883b71314499416f88fe11f408e415f8e0a3c6c61784dd0fb104b631c81490411047665688ea81870cf419c40a182a6053c51e409f80ae0454044407d80b201f2049c6230f1a40e4810407d8062062404540798b1a099a031c4ad1c8101862c78f8e800f00fc21740018002001c676405f8216388a000c4530001001e003845b0001001e04f80010b52017c0318007085601f404980a100c201e47e18dd4814300047cd85ab00be36bc6d58c931f2e3f0c2e085c7005e30b46ab8db303ea34ca049c07d00be00042d4800708561d5c1868063013e3e6c2d5863704c2107c348868f012636bc6db8c931f2e3f0c2c2802f185a0a1c6ab813f0bb634cc3f387eb1f3a1d441a98db311da02146348cbd067e087a049c445000101f602f800100c6027c31b82611f362ff45fa8f971f8601842e58bd917d62fe4600811d086e201a003c06300023e6c2d4841f00be1a4428c83a70a260e6c28583a103c201f40038bf517da04b431985cb17ce0d3460283290435001e03180011f36001c2e98ce8800f01f4143806300be000431b82611f36001c03c8dab1aae34cc2e0805b018636ca003c07d050e018c04f80011f3616ac02f80931f2e001c6168d571aee34cc016821300b61fc41538dbb0b9236ca003c5d7050e00047cd85ab00be18dc13085a900a6107c3488519074e144c1cd850b0742078431985cb069a057c12180071a9e360c0fa8d2a800f107c0508d291a86178440387e70fd60aa43a8835318b20b2c003816f03160d14657829b190d028602d87f11ada030c6f8409380be000431b82611f3636bc6b18d3f0b96016c0618de680fb018c04f8bdf0001018e2618001014201f4143805d00023e6c0318691083e1a3c2d48f9d0b8e027c02f80930956379c7cb8c3d0bc200b42fa407d8d22000420f868f0b520914031c07d0d1a188400085a900be1a4434781e10956018c6ec407d83b607dc04f805f00ba41041438089005a01f47cb83f2850f027c02f811f0236358c7cb8c2083b7175c04f80011f36017c2e481db00ba0a1c69f8d291f2e047c12190be850f000402e8f9b0b92027c1438cdb023e41047ae42878bae00042d4805f005e090c7cb8ecb193a1fc42158d7e848700042d4805f005a359c215815e83b700047cd85c90c26106404f85ab00be1d5c176863704c216a45fe8bc517d62f9c6028f9703b601945ec87f1023a2fb4186842b18062f7431487870b0a090c3f287e3053a1ffc3c4878d0c86200429584d909d212943df876a848b3e740fbc4ab1801057e61a8c1d188a345c61241079b1e338204fc4c30002028402f8aff0992000402f86370bee0e941c9809f052d028612290c2813f017c000863713120364861409389563762000c2fd2046027c17e8061000210fc04981070b06057c6a98d2f00b61f84050415f887e027c00082fd00c2024c08381951eae1f944388cd4820f364c6af8d3b0066163423e811f012f0a1c2164093813e0bf40308001087e024c6c98d3b0066163423e805b085a1e2c379808905fa0184000843f09860b2408a811b18e2012c61a4093813e000421f84c30592017c348868d020e34bc2d9805b10e21f8c3119021012e12046148a450096159c63287650125025e18f82fd087e130c164805f0d1a2bdc04b8da30ca22bc2083c001013e10fc8268194813f0bf40308421000210fc26182c90d221a3c0f081070952365c6ea803308fe161c61c815f1bce172c2bf85a71bd2027c69f85b300b604fc6b1804b18ea0454396413f8b66047c09f409f89520bf40af8de700be027a0afc4a905fa057c69f805f22d9057e254843f020e365c23f8c3905fa01846ea8587000200cc26182c900b6424c3f08c750096358a083c2fd087e130c164805f03c2057c6cb84870b46041c0968d531a5e0a9c567415f85fa018421f84c30592057c23641f5854e084a0afc001006610fc26182c91f061e2c7ab86f30fca057c2c381f521b234fa0fac2fd0002078409685a71bd21e1c765867503ee07d46bf446d82be3752000c00119d210fc26182c908da11440af8bfc895310fc26182c902bd121e21086910d1e07846cb8d9b0b46172c2bf446d99c610fc23e84c30592017c57a409f80f6202a035c06b013d10fe676844b05f910de153916d17cd0bf60008ce8850f1e147ae42138232016c3fb41f58422331a083c6910b460a1c30740938c4a366a000c00119c5018e46182fc8003041c164805f0d221a3c0f0806301261674000847d086d00060498001020e017c33e8dcb09ba2be2049c063000200f408382c900be024c2d381f50b62084c35a8dca842711b482941f59b82377423e84dd15dd024e03181070592017c04981f51b81024e03181070592017c04981f588fa2bd2049c0630b1a041c02f8093148a30c42368266812716c4000810700be0e4c1cd868d1ed613746e586810cf2) (ReplayFast.packedGroup 6 0x147c2938673110d008e0b788a3129e14fc12f8287129e076c280802282df0a1c00a848b0d8605bc133434599c217d20b7c2870aee15ac280860707ce005414382d1078610242b580d50aea1b7414a816f08550b2e2838c42850f253c24382cb129e0b24143430d8a76154a165c42f129d0a1e4ab8287002a3c1c1334287929e14f4499852304bf155c3e5881f19c223da011c023110d00761f2801c843f0d947bd41b79d0a3b3c1588e4082bf0354148410982d20a1a04ec53d0689009e362913c802b253c00a80238592057a00ac015110d00761b29094802b0274280821f0b8a14d41e28577004e007400a802304be040c0db816102124014588817e8213253c243854e813b027408484cf05a6230a084c3c522160c344a782c90aee15ac304809d0986009c00e81090a760e940bf900505963962084c3c5013a009c00e80150046105436e816106e6042420443a590b6395c429439b87d21aea04ec8df013a0e6c1d2809d002a008c0718423083e174441c43a5815e02744a78421083e140444385270a76376c38287cd084a10fc23385550906049c1d244838d8618da21fc125074910962a9894e874b463433284ab095a38f21d0d18d08423adc2558ed08737107c2e8849c81cf1b8434e409d8aee15ac2108015083e008c1cd860b087e119c1d08e6f040208b404e823f01ce120c21284991de238841d28ee2884b46347128ee704da109224cc583002a008c07384211266237c42480b91c3e386c5928e1689074634210841f1dee3bf47798efb1dbe31dc7724425a31a107c77a8015004623544548483013a039c71243a1883e108421f85770ad6182c1cd830d084a3bdc7798efb0d0e19e477583a11dfd10962bb856b0c16109221fc6830aee15ac305839b084b253c1868f010593121c16443a58b1a1fd21cdc1db129d04261f3810886930f8430d80f51ac1087e289850b0d1a087c34182c9087d087e2bb856b0c120d241d28473073610942398001083e087c6a991791a21087e000918d0842087c24c8db31a2a16b42f2421f8b1a00046ec8d191abe1bf4135821e893316c42c685e5101a0004019846117c91096000918d0842107c6d78de71a3a365c6ea85b70bc90d261a485770ad6182467b434986920e6c09782bf074a03bc261850b0d1a253c211841f0bee128405782c90e0e212220ac015004604a407343a58aee15ac30780010d1a108420f82c9061a36bc68e8d971bd61a0c34386791baa35fc6f483a185f620da1a4c42107360e842e88daf0842000468a841f1b1a16548c68db30d1a10541648dbd08be36ac33685ad069236ea1d0c51308464634000850b0d1a15dc2b58415083e10941d08c551eea31942db85950c120b2463a8c810d0631c4336834918fd0e86000918d09720e6c1c9868d0742009c00a82c91be6117c23086870cf237646008d83062a058465a439b8aee15ac285841f08460e6c30484988737253c2bb856b0c1e142c1cd830d1b850a4e1d282928ccb46342108ead1c6e12bc75946378d121042319c52b09a2054c40b462b8f6e3cb2312c197071118763648d128bd70f7436045e58b0e00fc40645818846107c2c045d18aee15ac304429380020a4a1ddc3bb04da06b22ddc15f1111160629a85808ae30f142044487804e0074243854d07de15c436685ea8ae3249424385bb0a3e0fbc2a6868d0ae200744a385390ba208cc32e86c30aaa0ecc2f287cd0b8a3c6c49e869b0d3a1b5c31c830d121a0da47bd82e5193d174624383ef0a9a009c00e870e89370ecc3b34487890e126c30e45cf8a4e173a2bdcdb11e32460a24dc60304ce14ec2e88423083e035c29a849b098615ea301c6cb124917460ed857b90ce228c49289470a4a176a1cdc423083e130c1cd44878d9a0fa424386cd0c3a1e9c1f486030d1a17442bb80270af6008c0cf83c51eb61034168837304be2d8230ec42f114614fc433884901e6251c3e48f170f9624f429085528c2f1b2c4c146038d9a15dc2b8861f1f01179644385e5124917d60af88748bdb31f407645eb8c6a07422f2c6cb02bd176e2e58db08bb31b2c56945d58e1a0fe22ddc1a10b751746445852510da22cc42788bd07b63b7445743ff8a4e0ffa2e7c5531ea238ca2e5c71d0aa517160cf85351e61170e1ef8edc8b7b02bc6ed45bb8d1a35aa271cdcd0f62138a2d5c6411c9915d60138015079615d22d3c2c10b3b096407b8c6e8b03035c24d457f86b638b22bac0d502c206ca28cc2d30a1b0dc420841bb8a6a035c0dd44e98a6a44da26ec2e507da143226dc3a30f8513661d98d0a895314ec2628e56894b0f9c89f448786e6450a240cf5109e911b61f08440887f34246838f30886f18043cd442f899221221f9c7cd1e361b5a1d3c3ed19cd0e6e24c81da868b132c2ab433d8a7a3e3219ccefd1df212b47214311926a44f4471430d9266180446f42fd924a1b244ab42cb923a05a40b6889a859315dc2b8856b0af60c4214ec6cd09150a1e29f83db1b01099e0af8886848b12ac767421f8bd2180a109cdbf0c4d057e0af821284130f0417283650bc505be16781f10529057e0b7853307fa08243e6815f1279082649e824502de14cc7a4821f099a082429d85570f9a1c142cc8866843f05bc2998197042614ec2ab87cb0f9a1c1478d8c2f07321f6447584d90ea611ec10f424582de))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22b44268111829e39241358e4681430ddc4604005800a3cdc1e283c102220bec009802502b6028442642fb878a0f041bb857903c6004c0f080211e5610443cd8677084e038c0928e911d3a39c47408ec91c760bec15288e482230f141e08013004a044446688a710de3e8c3d088508223078c0f0811106ee092a3d0c5790ada053c3048e4a82230f141e083ab0026006c012886b115a0444208836d02b62134458814f02fe22ec0b68e44822314cc2bc856d03c21b0c475881b0e0204440d6479b8af2109c0f08e0f1d3a1044738826d0cee233417d8ec889c7134427146498af215cc2b6857d0a1d16ae42b8155109502862b6857d0c9222dc45680a10b551e662bc856d03ca07846d086070531010663d804105211e560a7887e82f7078c00d802503ce05ec68f817e8d5315e42b68f070796181c63d434d91ba44f4498434b8bce3caa17cc6d71e520b22138c15102a621e2128c54502d61aa20d8c3b71e850436009802503ce07840ae831281ff042c2bc856d0026006c0f381e1004204343cc81b10c7203fc18a86610782038c70386091c1e237413582d71c1503fe485879903c6006c01281e701fe05ec1f5834d0cda042c009802103c204343cc81b105f2038c012801b04a2230407f817b1962119413840ff82161e640d881e103c6079c1a583eb01fd0be670382fb1c1903fe07f82f901e607843cc81b1021603fc17c80f511210be671a82fb1c6109463cc88c1021607840f1824b04a20b5c0f181e707ca19c41a641b1821606c41f287991182179c138c2d71e5506c60d881e30f32079c334834c83631e64086810b0026079400d81e703c200847088cfd1d4233fc73980e304e219843cd8e930f2a0ea40d88e4d05f2233416388fc8f2b078c74183eb01fe1e5471f479b8042004c085810d1c22038c67f827105ad1e661b788c08f2b20cc15288e884e3067c3ca41118c1209b2086c8dd022204343cc426d84da39c41348e9084db09c41368e688f33042c00d81e100421e6413881031c611e6600d8021020638ea088c5790ada1822086c111021a15e42b6860903c21e641388dfd08c239ba3ccce0108c23aea3cac3e5078a3cda253c2dd094d1e3e26489648f13434450f4785966e30ba3bdc8b903851dce29586f88edb0f54162877b05bd1cee28e87108e1b2cfc5ca873b136213243868b8707a60b143b6473b8e762e3a3a8c3d3167d1cee5ca87510a761a3c3e587cd1e2e207c78d86d716c60f2459f8e9919c22a945cc83ef0e760e445c6476d972a1c345c383b30ea238e41fd476b82d6316a3b2cd4919c11d5e3678e968dc318043704751972a1c343a7c6cb170d1cb6160881285770aec38e83fc8e1b2e5438684c509922e3428089b08e1b1c34552872d09ea1f2c78b8e99167d1cf63ea8b1c8e5b1b0c1e2872d0e7a10341bb8ae28e7b26c43868aa507d22e6459f80f10c42041430d8e3c8e5b1cf41f4872d17311cf636183c50a022e3420782d1163a15a4300870d154a28545c8817d02d6396239dc9190dae44f45b18b1d0ce603546a085070366074c0e880fb00291c3639e8b950e761c343e5881f167e1b346708b988e7b2e5439d870d0f9a3c6c5c783c50dae12945b1473b972a0f1436186c517321294144472d8d8a2e52386c70d171d1c3e2928c4e8e1b2e4437bc5390d1d007e00f80190cc11b861d9912307f51b7e36482c8851b3cbc14684928d4b1b2435246b58c361b02354c3d50d4f36e40e146a587ae0d8a271c52d02aa138a259c16b09650a363d6872085030a0414683a8812f00cc04b46a3814e012400a4697871606e234acaff0d962baa349c03b0bba3dac3f2815320c91a4602b86de890f061424341159d82390408a8e028d1f14842aa42218a7e31ac2a940c38b9a030c110467582523eda00ac0151e39199600a8cf48cc30054464465b802a314232cc015196d18de00a8b848c1f005454a4603802a24ba2fac0151625179600a86608ba3005444745c5802a196a063c015018d0a6e00a829a8b7700547d24029802a00a22cbc5b300b616240188597204216ec045835b20fe43622ddc5890fd9165e2d985890e75066e145819a8b03016c87684228aef0da47bd4575845245b22b5c11f2181039e292853d01cd153e33c83148937134424cc52b102d121e01880590115120e0008cd082e305040218170887f0d646e4442f962e18045b844278b2e1822212c73d0f0a091a211c05b1ec5108635e8776883f163401f826b20e910565aa861b1781001e01f8f571ede001c32081ee87fb13241fe438f86be15ea0d4c1510351034e1ce838f0625032600a80c901a50e9600a80cf10290e860088fd8868b338478a8e9883b71eb43cc416f8a86134429085510f96207c3d986ad0d5213b41c28426802b00540b78603129d05be4a78015124a05bc0ed8849068a0b1447b434587ae14f4292849a862313d43e5881f19c10bf682787cc85930eb41af83f8850f0ecc7e7425f8cb23f3c154844083b7253c12f81da84cf149430d844084bf121c00a82fd04ce1f2c3e687d7103e3c6c37482870a4a097c47b8ce107660c445698e7d0d3a15d431c82bf0bee0e7c4624287868a16ea133c487002a0bf429d85250aae1b3c1d0425f899a16020edc0151249008e2558ec0802b253c1648015129e008c0b7c48712ad00561438015129e) (ReplayFast.packedGroup 6 0x3b2c2c480ef1a0200c443887e50fc63dbc31181cb03de09bc13290e909563ad403a8fb8812f03bc0328d0108b6380c02d811b107e1602032c0971c06019405fc4511d69025e05f8ec504c63aac2ca805b00ca3ad42268ec1023e1efc04b85631d9e11cc23e8261200e3b2a05fc2631d56165402d80651d6a16cc20f87e11d9602fc76742638062019475a82631d8a1624221813f1d81098e03284471d69024e3448ea280cb024c0328e0308ba118c76040658126019422a8ec104c6384c01b81190b1e1ec476590551d9d115601880930956047c76784230b821bbc7b780611ff23b2a131c03101261154755859504c61ca43c180611f0a1bf4765826108e615a2131c5bf00ca188c7f286ff1d9e39043108129014e041408180711fdd024e0328ec50b12098c7018031027e00dc0498ec084c73b142df845d1d821b5476280939c2616242df80651a021f6470180310fbe188c3688e410252029c08180711cba024c131808a8fbf16247f847d98b12411433ec62321163ce4720445d8b7e12b4720845d1d8a1b5433e445d895a390422e867da116384a22ec8d308ba3aaa0cec67d1da505c62df806502e21cdc0ce90208f7f047c3d847bd89561ede2278eb48f63108c7cc859a8f4316b408f84ab21563ad402c90251cb91e562578e408ee310941578e130ea31a8c7274697839e0734283869680230044006817e8e6b0b3c890452d9ee638ca0aac15509350ffe26483fe85030004140438f875a0e3a0d4c52d035112961e084a48e33016c7b347138a7e21f230ac65d0c2901ae021806a803f004400f421f87ca087a26ec36909b90e4e3868a6085270e4c14946ad87b233e213ac3b504e9051e6a281468d0b016c876414d807a0532332c3c90cc9145e1d685168cf70eb452b4677877a25ea182c0010609195e1f08b20806f00dc879430980020c2231fc36d185517562ea85548a3b14743e5404191ba01042bc856d057e0f0c63d81e503c20a4431f86568ce307940f3868d07d20ea232bc2bf03ca07841e18291015e31ec2fb8271823a220a020c8dd1246010447982c5108d010615f8041078e07840f2815f04e119261ab8bf28c7f0384303427784ee1dda0afc3cb02bd0aa658282a92291176630d8ed0808315e42b681e503c20102271c4c91ac90ffe16180f507fd109e441915f11b90e2e1eb86c91ab10dc6265893083570ec429881aa8697078c0f281e719a63a1c66a90d68633053c3c242718632220c1a5890b1e9209c42ad87050f9a12dc49b434b8632220c4828f4912710c6644186cb1282241449c864109c50a8667088f2821b14941fe40a185420fea003c10d0142001a136c6870c7d075e33b867b1e55001e00380250026056c1388e4882bb1c14719410d800e0dd479580a1002600940f0810d0cee057418c410d821a0e2c0f18ee103ae19c47bd41d792320d7443140a1800a0282003c0130036008400383751e5619f4330400783c6006c01281e10bb209b41a581d71d2e39e47498e690cde1a142c98e951d1e1e1c3f287e3000e188c7458fd71196394c39a8e8c86671494150426d83c209b442f88d7120a0d7c199836f1d1239ac13584268667241442f835f11ae0ccc48b82dd06e223bc3248dc919ae1082213c5791e56109c74e426d921609b4431464987a20f4c473426d86be15e42b681e10c121924795836f11ba09b432b883d07a21d4232bc1e10f36035c703826b1c15192634486831d490be617c83810e3118fe3418f2a8c2b078c0f383ed1ddd176600286811e5619dc0508e9683af00140eb45b58a7e3aba2d5c5250bb10fd616083f4879f0ec43898d5c86e3235c16088ee86670eb41d788cc85f714f435742a78a4a2daa150c77d0f5e0ff2138c2710b562172138c2710f2a24020ebc8331245028647988dd0582248a002c1e703c200141c580a106e60c5446087fb05f5028600283e51232075c050800507d20f3c4a988f30332237448582dd077215e42b9856d0afa09643b8881d0a1e14943628dde83af00141f3889e8143192400283e507d20f3c3d881990a7e028448788e1123e23e41dc825905ba1bd438f8eaf10d105e629f82de81431ec43d08649000a1b1405083e511ce0f9c00d802502f221540b48e5e8143192436287b10a7e1e84292800507ca0f9c1e781d70036009405086ad229218a42da8615121618fc0bc82a110b220b43de876b0cad0a861dc81e305ba0a8476d83331cc90a860cc81e303c20a9c1508ed71cc61dc40b4881d10a209ac34e40a18f62192400283e510521c94050837111f50286414872513d2208c78d8705000a0f9405088d11076009c48988590a0238cc43d40a190521c944118199000a0f3c16e86bd01411ec63d086490a4a00141f283e907ce0f3c0f181e1111a224c452889511220ef429e86c505ba09643d888110d3a186c35788230d7a34941358d6e8f63207c3b486af1ade0a9c6a647a1800a0f9c44f88dd121600141f48953000a0f9448c8199000a1b0c47982dd079e1af44118ce086e3343c42b40a19a1e2142002c0a1000a0e4c20442fb86e23caa088c37308110016002811111ba1e841e083c506ee0bea3d0c8dd000a07940f383a903c2333c1358cd88223237408884088f3718044984111800a0f041e28013004a0784485888302b6044443142fb804a004c0ad81e110d6)) (q (ReplayFast.packedGroup 6 0x3a140328e9500b600cc2128d991c263b2c024900703363b3c8498e4080470024742805b001e3aac1ab803300fe01f40448e5d08be3b0408a817b0ee100260118e4f001e3aac004822f1cea165411d8e03006608e475182351d2a078c0168eb500ba00dc709802f0dde3d5c7b786fd00c2015401884731d9609847609007048900be0078eab00661a4403e802e8063003c7558009045e39d42ca82351d2a08ec701802d1d6a017401b8e130066018402a8ecb04c212442b4402d805a1bbc7ab8f6f089a00241178e750476380c0298ec0805b008c727800f1d56002411d8e03006608e475182351d2a08bc73a81e30d2201f47208e5d089a1a8c76088d31c25008e0078eab001208ec70182391d4608bc73a80990e620d4c2758eb5089a008c074400988be3b0400490db0061002604680230012023c09d895a801300b4727800f1d5602347018ec10046002475180e91cea023c01e8f7f18c639047098057014611fc04386ef1eae1bec21680c10abe0532011cec11c06047c08a8f7f1d2900260468e030012397402c800f1d56023c0168e4f007a021c3778f570d56008a047c08d1c0600b4727818b030a3a8c0048e5c811b41f473a802d1c9e067400780471d5502167f18ece805b00b403dc4651c0500b622f8ec1001e3aac03f8033005a397402c807b1cea427c83990d31d4601cc7698189022a164404386ef1eae10b423e847f1d9607b4709407b805a397422f8ec1012601f43778f571ede014e0078eab006616547c28261085a11cc6cc8ecb200e00c63de8ece805b171c64640238cfe3b4a007c08f0236003c74284451d6a114c76080231cea00b403980628047003c74284451d6a12b4720807300a61f4c74a400f88a601ec21880310dda188c011807f001e01440428e7508560c2c11e862d1d2a3c1c39a8f3902c60cec8168e40810b00c41a987eb21c901ee01883530fd6003c09c83611da500c603f807b1cea108c2298ec10062045203dc023001e16a4215830b047a3a5438c8e1310e6430a011c00f1d46008c2cb8e951cea0784042807b1c260a145f78ed30b0a312472e86a3011a123c861408d9c823b042568456810b16cc00786ed06a6188c3f59001207a3974769814102722fbc783832a80f7016c123826e80473a8c2eb807f001e0afc0118e1300f63a1412985b30b2e1c6473a835321a6021203dc4451d6a01748758e75005a01cc03b8e411cba062422a4023801e01ec222802280f70afc2eb807f1d463a1412985971cea07848698ed30b0a312404a802f9cba1a8c72040239d6a3a8c011802d00ee0232011ceb500463b3c15f85d700fe095486d841f1c8100b60298e95088a3ad402e85b103c6003c6818d050b5201ec75180231d9e00bc709802d023207640448ecb06a617443f5903d1da604e45f786310c5e069414086b70c4100be75a802f011b39740c485b108a630fc7608ecb021e43da017c00f00a20504014802f218502163f5903d1da501ee115842a80a7111475a80531d9e202c1148e7508a63b042568e4117f6042c04b4053888a3ad4011c453004500be3068f78801f111475a800f1d4611647628e4f08b60214701400f805e3a5422c8ec5001e01362d8807b1d69003e0178e951a0634140078e850462013473a80530b520a0c2ba830904023ad4039827b1c82030c131404d83921a04769400f9c9e023473a845b1c0602ac007800d009a384c3408ed301a21cc41a98423203e042c0818e408157023473a84591d8a116c701805b005e34040558e13088a114c75a8ec1095612b434282468393116476285890392393a055c08d1cea116476285891c9e02ac76981c990060342055c4591d8a169421a848f088a3b0475a803100c502360178e9500a616a411e82011a06080c1828a451c262ffc76984591d8a393c046808f88b6380a046c58500b600d42ef82150fd60c7c1a9808b0112407c0c2810b1c8239740e482e080f716cc2d68e851d9e01ec118880a810b4104275402f88b600ba01dc103039202aa017ce0300763a1402d84591d8a393c01784531d82047c85f403b88b23b14727802f011a3b2c01d8eb503b2047c137403b88b23b140478ecf0b5a02347658583007639d472784430bba3b043f583530109023e0468ecb08b23b1401d8e75044a390472790db04563a8c0c584470b62043c275408d811a402c767408d88b23b14820803b1cea393c1378085823e12ac042808d1d6a39740c588051d4500ee1128e4108b23b14727803b00ca1624742833f1c06112476585a108ba1f947b790c50396384c130804d092a19d40478ec10f423b3a22ecec508c601947428ec508ba174c7fc44499c0601947428ec5007607a415f80610e623dbc1a987e52066121c2d68e5d1d9e436c6f29008867f3b1419f8f6f0fca1124231d0c91d690cfe86281cb00c2384c1308ecb092a3f7a112c33f0226089222ed0b31d9d089622c8ec5044a39d45fd8457888a3ad2112ce4f044a00bc19f4225844a0cfe70184491d6a12b422b8ec0844b11647628e4f022611540c581851d4639741128e851e721ce41a98f5c844b0cfc115880500ee089475a85cd04c5115620f84479d6a110c2b58ec0883f12b4137c4531d81098e25c8ece82371164762409782363ee47094031812e384c018908b1c0500c604b8e1300ca3a5409380a70e56) (ReplayFast.packedGroup 6 0xbe00285c480530014063401b800a0a6a009c0050051001e28381d0800b001446080070025001600980051245001e002801b0d5200bc00340258c023b2a002c01b0d520012009c8c10036004c0028031078602bc63d85f704e2006c6e94013910600bc49188c10036078400980251d2e39dc01c8040804b006c0f381d71ad2001a009c02f1182006c009802502b6242c1368e51029e218a01cc26904d60472018c01b03ca0784801800480430f241c8401b804200c400d40378a761d9a00dc01b118100ce1d98f8907f5006e4918033057e006c4a982a110561ba438b401b806e3fbc00d80250c2a05fa01bc8f3124600cc15f86b3113d00ce010802f00630b4c460402f8af215cc2b6857d0a1e1b2c491402d8a7e1db2007c81f1e2e152c00781c2805714947a786d680470f1c6294021908e0afc010837d07660efc1de8923110623740168f0712a623cc5f089308043252c42385790ada078c0118923005600840cf83c51e0e00b430480ff11ba254c48c86c50a7a0d2c0178f37080610041f38ea51aa2227c1938f54805f0f742418bcb1a1233dc132840719ba0ca41908fae8043008c491802f00420b3446040219106211c009802101c6237405a8c15182e19c479b895308061b1470a402f9106065c0118923108e15e42b681e300260784010840507820f0c485860901c603fc46e8427123202d438882dd1c1e381c7068e0904ca0c943b4402b908e15e42b68607126200ac3628953005a220c6d080b7182a383c338879b07862372016c19f078a19c2015c84706e215b42bc86070a4a0afc0f281e10056067c1e286710696254c29e85570f9a1f4478d8703069a0a6447980af02460f8415886c0805724c4441821311ba0f0c3cc40238a4a211c15f86cb01420f4c479400f86a21812004c34706860ea2001c0091d8a4104004800f000600ac2338ec11d56380c019809f1c8201d4011805b1ec23a12011c00f000600ac70180231d463aac1088e5d00663b0404f8e410116091c0c58e1302f61d42011c009001e000c01584671d82008c74a8eab1c0600cc762802f006200b43f287eb1eae0d4c7c181951cda02242398ecb1c2600dc08a402d8012003c0118e95005e3aac7918ec48057003c75580091d8a161c2258eb50b623d1c0018e0308963ad402e800f1d5600cc015808900123b141118f8280570024762844b1d6a16c400790cb1d55008e0118e850006380c0078eab006600b43f583530d223904039800900563d84233402b80463a140018e03001e3aac019802d0fd60d4c3488e4100e61f947ab802b00f2384c0538129020500ae76584c300463a140018e03001e3aac019802d0fd60d4c0048ec50fca3d5c7c180df0fc61e34680900b1d9e16b40158529006601745838089096a12c42688119214100b600485e11d89008e0018e03001e3aac01980091d8a161c09f8ec1004600ae2258eb48047000c701805b00123b140078eab0066008c3f187eb199a188c1a98e5d1e72022402f8e40804700240118ec4800700ec01c8ecb00563a540018e8500ca39d402281e100123b142d9800f1d56203c01685091c263ad47208125014e0814147806f1fbe3f1424b86648073002476280031d0a16cc0158e95001e3aac2c385dd012a1f947208f5700d201e48448e128007002476280030b6202fa001c003001e3aac0048ec50b0e203423984611d8211f44078ecb1c26114475a84ad1c82418c7ef828f1ce9000e0078eab007200fc7098e75045a3e5c765800308fa00ea001c00f1d56002476285870072384c01f8e75045a3e5c76585dd0fca3d5c01e8e4f21a63b4c0018417085218ec2f4845108c23b3c75a8ec121b6018a015c00f1d5600247628587008e3b2c2308ec108fa012c2ee880d101e1f8c015803d007e384c3118e4f1cea04c4142823f20d601ac1858e5d1d4640048338e848097002476285b30b5a021474240478076083c73a804b1d9e3f8c74280091d8a16cc0078eab009a3b4c0238e4f08a23ad425681711c8204ac08286210a9a1afa026c5ef001e3aac01f859f001e3aac0048ec50b0e203440784731c260a2c305404b801e3aac1078e7500123b142d684611d82203c70990630f2900ee2308ec0806f003c75580091d8a161c018804b033642dc73a80490d26393a018c05b00b23a148148e5c805f00240268ec4805b002476285b3001e3aac2c38fcb0fc6203c33e8e128047003c1988eaa801301ec04980091d0a016c0078eab006634040118e75005a1cdc39c8f5706a61e44045818b0312393c72e8141089e1ccc75a8ed3100216442a0842d1ff611ac29484d70c5500b60048e8500b6003c7558033005a1e0c3c586f3011602240c4810b006239742278e231d6900b63db80231cea0024742805b001e3aac0198d031a0a1f147fb8e5d063e00b43c986f309d60224727810b009e05040b08307061e00bc018c07f08be0452017c07100760b82016c0091d0a3fdc18f86f10f8a39740118e75100200b476590551d9e06dc2cd861b03063a5460d8241160500b62a0800f1d5600cc680858d1ee210b4268856080470024742805b001e3aac0198d010b2a0abc72780230dde1bb47ab8f6f0c461e3437e813700aa07bc294826105de0bdc0168ec1089a3ad43788ff71002096419284d10a8211ac81a402d801e3aac37e84730012))) (q (q (ReplayFast.packedGroup 6 0x131425e422f8a4e1484533422d8a7a3cf2115c4c5137508a612e8296809f0a5c14a804f0b7508961628a0a842b436c10a41919fde059c3aa81908447130c2ab421585ca0d52108c3d70dbd083e333866f062d0816323865a84070004698420186ba0d7c5b2406382a6018a0f7c3ad087d076e06581da83db0d742ea41e789961b3c61941e586be17520f1c6c5157d00ae29d84c50055078636289c6822b0f8408a41618d8a28ba00cc2cd0a19003600c800d02c1017e1d8805e83b7036c00941d982a606420ebc36703e20b9458880d3063a348412d8157002501ae0f58f5100d504fe1eb813e83ab10cc24e4195832a3ffa0e5c0c31e9907260c18188836f1c144cc41ad8a06439a0d2cf9522bd06762a3881883370f5c1e88b92832b1fcc0ca406599c22f02005c06500150656032876e831301942b2418580ca1b4a0c1c0650db505ee032865282e3096c01d41639e2e03720adce9916a9043e166810e829b14cc3e3405980b22efa02ecf1b0e9a1a6427d827480b32704264805d0d960ecc4e0852516aa14ec02c413f87a62d5a02ec05d174d04ee1ec84a680a70b1c02941398d962e9a02ec05d177d04c626f87a519c1046e1f386b10d0e15c202ec11b00ba027c0988a28826f32ac0ea8bbb05d504c66d48b55172229cc1df813114e6065c1ec812b16ee1c4416e876904b22bf427f8b2e82631b34252412b96ee38cc539405d938204942928b5500ba2f02092c6c5178101be264806e8237270408d8125144e2e9455a806d07aa2dd405286c30253330c16441259382149455b861702362e9a08ec6cb06663042016c3b30059046e5df89c102362adc0928b55023a13fc57e411d938205e43918703165e0b0c3898bb1023a3d32092ca2916aa14940bc8a730e3e1c148af87c7165e2ddc1e1812387d21b3489f411f85ca178a08dcab717821b1408d411d815e138a06fc36501bd046e1a28b54813f1b3404f4117878a443208ac61b098a441a087c3e506d615c2081c71f0e421bd43af874681ff0f5c1d78ce105823c22074c4c50c361872071c2f50d79037e1e082e50bc6023a06ec5330e2220441dd88ea81a3148c8984099872e11da047c71f10461814633864b02ce0072032c08f00ca25342938197083a106c04c905a818f1c443e58811073234342ab408f929a1b140478954813314ec4a6408f81ba25344a28539011e192c06388a101320342063c94d0a72107420c80c6811f25344a2853901ba1b0c23c808f114103763618065129a149c0cb841d0836246c3ce82330a6e141439388a11d3223d2068c0650a66065c20e841908363d4a066c03b0399032613b82c8818f05cc4c7841309e5030e06680dd002501861ac806081830f2c88a40bf8d3e064205cc3d10ba902de6488f4c80cb01944a240b5a27a0b0455540a18f9a0282055c697014703f407d8012811f107420c808e814313242a9406580ca219204bc3c516f901ee07e915c80cb22144a6853900ca01ec0b580970142107420d85250d96028c82d40a182ce225c7f789270d8a149420b841d0832106c050905a814f1ebc086409782d622640b38097078a05b41f3900503a2141c7a58915013b049c885409782ce05ac04b8539013a4014450409d8832106c07788410992027427a409791423fbc362893e80cb253429c8417083214940508064811b1494365855481171b3c052407b80f602340558881113a02d404580971085022e05b892d0a5602e4283850b014e241c08b808b0c021b0c36388d909162482053d0c3082e10741e48a8d1f56029c3d484e102920c6c0d98395073a03146a28636817314ac20b841d083619cc46c8601022e241c1e488ab0372052405784e103b6122205bc097108614041c8892107921b1c3198906812f14ac20b841d014601b404b89070f52054c27040b5816a105c20c8ea708a237fa05ac08d0a56028c2a18417083a025c03287a9016902ae04680a3015502d60c284e0815714842a1841d08361b1482d40a7812e028e20b8419014333942228cde813f1294144408d80f6255404688a0813b1e7c25e408d811a03b430984790c96107420c841b0a8213b43dc86e50e861302046c6cd0a561b0c20b841d011a13843d587cd0dee2532046c52b0d86022c20e84190836027447f8907076614e4347905b0f961f5c1c287b30dd2023204ec94d0a721a3c20e841908361f2c3eb87b30ea61ba4277838506fe059c0b6818707f21374488409982ce3fba04bc41d0836150c3a9409585a23812049d149095e2c12032c41d08320192047c173131e104c277408d89de061c1fc408b882e107436b86411f1502263258ada810f0ec41af90270f8d02160b6851680cb01943da84ee80fb1c140f5407b8a8a066420e841b0ee61ed420e841902d613ba03cc0f501e62a5a03ac2e506ce09cc18e801280e73c5c40f82a880df017427c834880d714bc362809c80d31f1c69684a680cb106c20e86f880c71b5c24c881b09fa1ebc347406187663024569405f8fb606b2016c6cb005901761f084c90d69016e240859880b30f4c16289ec80af148c04e40558172096416185b90ced014e1d7838a809b0f2c0dc404b85ba44ea023c6cd0735011617f872f03dd001600286a2808300141d2403f800a032200ac005002900f6002860e807700143014039800a17d2018c0050bc9) (ReplayFast.packedGroup 6 0x82678d83b30b561a742ea86390bee0d5c26d8da7147107d6172851b0f9a3c6c1eb853d076616ac2ea863906ae1f0c4c041eb85ca0f1c1f883b31cfa16ac34e85d5057e18e42fb835703ce1f0c18a829304fe2c4454141e7878e0ecc2d5869d0baa18e42fb83572252007c14b804f072e40dc03b909483bf0f5c17a41dd8efa1ebc06840b180020fc436785230a361f5c37482110f9a3c6c352864b07ae14f41d9869b0baa18e41ab868b0bce2b72032c1dd03be189443b400180ca00040f389b68003019400080590162271c29c84cb085502c605881eb16060f9c166844c83d707ac0d38351157d07ae0878b028163271c265852300b214e42a987cd0e0a07ac53d406b81621382000c065000201aa072c6512259000607280010996148c29e8e5707762c2a000c0590a4614f42aa87cb103e157438683c522160b340fa83c5221644241b6819f05ca00042a741f58a460eec291853d0aaa1f3478d826881cb148c1dd89a080d70194035853d0a4615543e68f1b01ca132c0fb913d12d9039603280590a4614f42aa87cb103e157403580e503ea395c52441f58a4614f42aa807d80fa1f32072c5230aaa1f34382837f1cae10c4104896c80d7016403584cb03ea25c2035c0590a7a148c2a887cb103e157407289b100d60e4a072c059062214f42918551042601ac1a7836d0f9a1c141e183e703420b943238cab005e181c467817702ea0394166827a81cb0a4c58880e5183e16ea1a7ca590c6629c2188c3c30a7a148c2a887cd12e2173c1b6811f135107ce14b8295073a096c0f9803b069d084e02c8523089228d4035897c80cb01941888bad0426112c2018414889b0ddc2b8444b822210562548b3282132aa40848b8286230c4429e844a88070f9c06a86730dba141c6a28e7b03a10c4603284150a461c341ee8403082a1c342918310882b044429e85230aaa1f3478d844d227a2c2a201c65106c504d689e8b2e82230f142014065826a019420a8bad0a72148c2aa87cd0e0a0f9c53d87c70c4e2dfc59983c105a2044220ac065082a14e4225c44d1691105629c85230aaa1f2c40f855d082a113459f44158a7210542268a52882b148c29c85550f9a1c143138539080a1134585406580ca2f02188c4c5082a17aa032c53d01a21f2c40f806516a904d609a821397822afc291810116b9031e5c88eaf1e2e031c53941cf94e6084c59741358a4604d45d384491559073622584ba826b04d426283110a46112454b41358a4604d455b8f11172104d66eb85230aaa1f2c40f813505a215a431084151d8e45244ce41358a46375c2aa87cd0e0a381409540f9839e03e409a41b587d6074c0e685070369113629184c50ec905be328816e836b01ec0ba80410fde04d402181b4889713943a9444987c61daa223cb931e222ae20fac1f5096d04061ef876a81bb1dd406e8100886b0d7c21a444587a20f5455144438a4a3c445c042f98762149c29f83d50aaa175417c8c5a887f1f1c5b3443586ba2d7a219cb5f1c6629720ecc35b03b110c64b687c7131510b63628b328857395c5994429860e395c591442789522a3a212c7c715410d263e587cd1e2e1c1475783488847184c14440c7877e148c063441f8f8e2d9220ec4a91491106e5de802b16fd10660778114882f1b145ae44138f4e09d20afc3970f4e057a203c4c51e250cbe264826482bf0f1406a815f065e1b72202c3c308070b4488544018a4a0eee30d846c874b03d4383438b9f7606ca1bfce5713190d563e5861306a90df629d8f5101a10dc630d8abe86c344f454743559eb20a221a9d13d16190cfe59c8e3314a506f629181bd067e282a1a8c523145e3c441c9434d8f963c5c74c8a8886970b4c78743498726189c58e4347951e189c51a43438a76034219fca9706773c4459f430f8996259217ec74305110be60c382fc845b1b2411641d78796075a153c6cb054d0a661af82f885230a64085829085131314144422b899208aa101c30f04050596122816482470f04091433187de1ab2155c35905550cae1ea877a81cf1b1407343298a8a176a193c3d307a22cea192c3d307aa2a5a190c525051d0c6e2648960862f0f5c30d852708810c2e29383b10ba90c260a78f0c83eb0efc0fa87cc860f13145cf430586be0eb440c41c9873223ac05d80b30bf217f40e443039486292c5318a5b15a607c41ba82e5078e15ba074c52301d10bfe51987c715350bde31387c7161d0bd61d983f885df0b044fd42eb89b20e4a170c3c707a60ec41fc89ed06ae0ac615f81b6855f0f4c160810085530ebc39640b5876602d2150c53b05121b943e88550853719041ad82dd02a60c0a0acc3c902b206ca14ccb4905862c8a148c827058e2c2a147c3b30ba906de78d911b036d0a2e4b7814f132d0a2629d9112850b149478842838a0e3faa114cff904510a062f18a4284f729040f58af4845308a430f42778d8a2ef213ac6c5160509c607a8656849b07cc126425384a62a5a137c56720b1068e78b87cb0ff103961ce825b01c9050e0d1814284db07c46428f3284d32b4436b8aca84cb14fc2e5817884c70a5c2d1829084a701bc55f400180020f0c13d90d6848f1b2c4db42458d961b145d64241844e35c211fcb4902f22ab211ec7cd0e0a08ee5358ba30b32286a11cc68f1ea2166211ac4cf04563b0a118c53b08d6)) (q (ReplayFast.packedGroup 6 0x3c4461d897880a700040298fef02120b3c5754109878e1ae457581f106ea0b9c12540538352014a026c123000100c601580010a4600c402681090a7215543e78227022e26ac4d2816d03b226d208bc523018e2e1c7888aac821301344e08053018f03541e58fef00220e2a029c523098a0422026c523009a14e42aa87cd0e0a0542018c02b0002014c01880c70a46027c29c85550f963c5c4ba810109fe25ca063c3e905a2045a029c001005600c402985230a7215543e68705135238cc27f896a80a700040188053053a024629185390aaa1f34382809080a7148c08081bc80630fa44e082d1022e00c414e8ab6806314fc063402b8056014c0f389b700b600041f6868d078e0b940cf83a904b600c41b484dd074e0c4c646821d007900c602d80d507da1a341e382e5033e0ea412d8cab03f600c41b490951ef6323410e85cd007a266c24641e780a62e9c29181c98a7208f42aa41919e361c1433140ab82022ab204ac1f10d1a0f1c588825b07da0b940d08cab03f607e4018803b18360854127405380560b941e3800107da1a341b28053012a067c0588d210752096c055819112f902560158053012a00041e383650a4614e42aa87cd05ca06446d485e312d10646291805782022682029c02b012a2702026c52306fa0132015c0010056014c0c8865d00ae306c30980010a460c1c82580ef0541015e0d4805683230d5c00083ed0162061627f898881630b442b8405787960d5c1f689c101622d1406a8ae70cba066c1678aa91fde306c0f9905502ea412c805824d0145014e29180570a7215543e6870500a60542055c03b1fdd014e00080530d9a08d202bc057000100ae00080ab030a00ac4db85230a7215543e78227079603540c881a98a462ab40808b48805700ac5b4419b8a7e1474068402b80562e820c2c00100a61b341b684cf04563bb2058c053138102ae00080b10a4614e42aa87cd0e0a02ac6d4815196da38cc535406b832e13440d4815100d502c64e08ba707da0f0c168840906d62bf2055c52300ae02ac02985390aaa1f3c11387cd0e0a02c44b487c712ed02c6080828b1e0902ae29c85550f9e089c3e6870505fe04047828b35029e293a048c4251469015e4e083430a461f34382804d00a70f0c16886cd12b1013653487c716d1000602b8001009a132c27a87d70dd21f3478d805318220d4a02bc001009a132c27a87d70dd2015c0d382eb00ae0f2c000804d0216016426584f50fae1ba43e687ab0a46014c0488c1115ae019c5a940918002014c048835f16fd02460008053009a132c27a87d70dd20de41628b5c809b015c02980010a4601340488bc10a7215543eb86e91bde02c458f82af1681024629180911bde02ac02c89b3016314e41ae828e81570f2c06a80ab0a721dac2aa87d70dd22afc6a086730366141c0ab80a301f20afc1678f0315c902ae06a83cb1726111c1ae8d41036613640a481570ef2090405540919bde080429180910a720a3a048cb7905322eda026c05700a60004058804d0a462f0429c85550f961f343eb8f171e361ba46d88091030a265415789a2830b01ec1728353055e2b242d58e7d06ce09cc31c82bf0cc203ec0da40b18002014c02b804d0a462f0429c85550f9a1f5c78d86e906a60f4c15782c91631024654882af153101362918bc10a7215543e58f171b62106c02689c680cf0b941b381f1062625743e1404d80b62a2c06a83cb1a8201340d9807b0a16055c2dd8b1080b70354167836703e23ccc069825b007a024410b912a80af014c53d80530002015c5e085230a7215543e6870500a6189c599400b8a7215543e68f1b0b561f5c37487af0f960f4c73e83f90316061c00540578a46016c02b8bc10a72019c52a83b11bde15543eb86e90f9a0fe43b3835d057e0822033c53900ce0ec453d40678aaa1f5c37483d307f20d745cc40578402015c29c85550f9a1c1403383d1083e298a033c5550fae1ba416485d50762296a02bc19b00ad016e033805b0a4614e40588a550a4614e42aa87cd05ca0f1c1b485e281630b9418f855507a61f3478d82ed04c20c0c2aa87cd0e0a0f1c1d8855b0baa05241ab831303e20a0202dca75098a016c5db406780ce148c29c85550f9a1c1405840e7887610e426981c881632dfc7198a7a80cf148c5bc8a7506fa1f1a005c6430ffa0614171800b071210f4106829f00cd015e5bc81b114e9014e00080b101ce084c02b85230996014c0fa40578a46132c0858059045a1944386810b00b2148c265832900ae1f5c3748211045a192c1b48a97119e05d40bb81db03cd084e00080e700ae1f343828ceb14a6084602b87d70dd23042073c0010a46146c3e68f1b227a000407381f581d22c2a0f5d13d1611077e5398627165d039e058800101ce148c0ef86a50a3619443eb86e904261c3410841df8a4609a40ef81a705d5077e29e852317220d740ef87770efa1ebc2ab81f714e5039e00080b10a4609fc02c80e70a361f5c37487cd1e361a94325844907ae14f40f581f484ff02c400085230a361f5c374827f01cd05c60b888ce81cf148c28d87d70dd21f3478d83d70a7a0ecc38b80e70b56175415f85f70c720d5c6d384db148109fe06a81e78a361f3478d86a50c960f5c29e8717057e079a134c77d0f5e146a109c2bf0e2d0846291851b0f9a1a9432883d70a7a) (ReplayFast.packedGroup 6 0x409281711762313c0c9814b0f9a02545cf87d70dd22ca41578b4c812b0b9404a83c70321052e29280011762313c3e687050295064e292800102e22ec40c4cc4f0f963c5c5588db1173d060e32e8c1b074e173417281a107da3da20b8c001176205441b282e50782149462787cd0bc629ba0a8c52500022ec462787cd0e0a1494537814b8f8e2dc2092c001024a2ed2072c53d07ba194407284f706c504ee0008b9e82571b0c88441258a4a000436283bb1699047e31c8022823300045d840e58aba05b407241138d861292059c43f14c900961b4811e80030004365802481073c6403ec3af07a60fd2012c0010006009403e83070272069c361816504660e4c0b684790c9614e429185530f961ecc7968ba280fb00043618003004a059423c864b027208cc035cb8702da08ec5d187110f6620d2012c0030002009404f86c319620ddc13a4025804a000c00086c300d601f426285390a46154c3e58f59010603b203eca73086e2cba035c00300021b0c245822b00060004361848b00b214e401285230aa61f3438284ff04f62622012c0010006131409285390176009436184a50255009600080bb024a14e400186c30a46122c0f084cb00fa154a001c001016600940358aad027205ac361852300062e1c1ed8307044101ae0358ab7022615a400086c302262a3c30082f102fa1c340b68e58822713fc544406b898a0004035853f078a1b0c291855322120d22035c3e900021b0c291834100b208ac0b586c307d20d0429f855304421f2c1ef8f170f9201e44d040038cba3e040358002804b02cc0128aad000202cc012813902d6148c183822107be2d22012c1190ad2000408985390a4600942038346804b044c2628024826b3e041d3870b09b90096361802480d7184c03540258a4614e42a983490cba3e0430981230a7204ac524806b004904ae29185530f9a1c142e78627162d046600081130d8627440918119146a2a840058aa48233148c0b584c504420f7c1ed8b3e82270fa455b811303be131429f85231e25044e55b80590d860b444e8824302263e5409541138a7e3abc5c840e7829e2cda068c3c1221102ce00080b3024902ee3628a7a8167078c0b58523098a08841ef83e316b902461f4865d22120db476c406b833214e4291846b098a154c3e58f59039901960b686511e5901361ef828c8057190439f4023878e06841f5836905ca44a467783151956191c101802f02e1002e0b6835b0631000601180010056002c026806b00ca148c62787cb1eb2069c04882ea8107184c17e406b805601342918065189e1f2c78b8db1084d01961a187cd1e3604d2026c00b0002148c032804d0efa1ebc6278082809b0004015800b00ca148c04185390aaa1f2c7ac80b300d6148c29c85550f9e089c3e687970fae1f2c0d382eb01762ce41af804d06f101ae346806a81771a3432e81d709ba0e9c3858c1a80d7069c175806b1cf902ce0188091a096197407784231835020e02c803120961974077853b01a20d5460d4065801600ac01180650056000435084cf04563b0c34386830cf219b474d8eb91d7e000c1ae86290b5e19543e087e90f0d019629180650a7215543e58f171b622a5c29185390aaa1f2c78b8db1034e0f4c16482eb1542016c544406596aa14ec06887cb1e2e0192040c2911945013634686e900d63d6429c852311e226842358ad503ae2ce41648383070a01343a9406b87a60b14164898903ae26a2032ce99156d013626984d5009a064c04181130232020414482310dd6208424285e90b6e060c2c6818880630f2c06a8030804714ec0ee400b80161074005802b0002073c0328523096e1f3438281ab02960ecc3eb86e91a16189c3e58f590a72131458e865d1836184c3828c830c4e3c6c0cb874d08f6236c01186f880cb073c25b87cd0e0a189c17c8a8e801700ac000800b0275008e07384ba8017148c29c85550f9a3c6c2d586390fae1ba426c80910016008c1758b3f03ee0b82011c1a100460da404a8c848017148c29c85550f9a3c6c3a685f90b56162c1d987d70dd213643d587050f5e1f2c19f83d30592019452c846b032e01ac2ad8c83017602cc82d814b0015024629185390aaa1f3478d85ab0c721f5c37484d90f963c5c6d88091154a2a5c1b482e50f860d32005c4d3001504ee29d80d10fae04ec37482bf1cfa2d5209dc7cd0e0a3c6c29185ab0e9a04ac57e86390bee0e7a029cc730c3e173410f402b800200ac08580530a46016426585390aa61f2c7ac85ed0c26042c02c85390e8612fa08bc16d0275042612d8023002d014e015810b00a601645568523099614e42a987cb1e2e3ba2029c10b0002132c3668c32809b059c273824f01de08c2015c04d0056148c5d385390aaa1f3478d913d1645013602681170056014c08485390851045e0158053174e0426000809f0212148c29c85550f9a3c6c1b08101098a395c58541098a7603443e587cd1e2e3c6c0f58e9906c1014e015852300a6270429c85550f9a1c1478d913d0861014e015852300a60424000854d07de3fbc6a285690d9a36a43d38d8b0c6a3b3400881fd028219a47e9842e82132e9c29c85550f9a1c1417b8a6a80a700ac0e785390a46024408085550f9a1c1478d8a530f8e10bc47540319fde412c008801b036500ae0158031009a000429180531356)))) (q (q (q (ReplayFast.packedGroup 6 0x7c01b803300be025405c818313d60f1c1ba809680bf00cc02f8f0713a6017c0c183d30d9603a41c9405f8d96060c06c805f01fa1b2c1e98a1514523cfc29c832081fb2bf40f68ae281d30d740df405f86ea03a2019c033012a1b2c030805f13a502560ac809480671b2c010803301fa39f43be87af0a76023207ec2c1149100ce29d8032814705ec3b3403f899a03f4051803f03a900ce1e983f1035605ec01941ab8762149c1e982390ece0b04596419380c228ba02fc1a707a60fc40308f2502f6017c50f403787e2091401b40e9859e034a01bc03701d2064c0ca8f0714f5065608c8a2e832703a4517813b977a14ec11c40378d9600da074c3f10d9e073201bc01f006e0f241c8811901d2046407f813b144100de1e98037032603fc53d419384ce292a01bc3b3006e0c5c59940e993e603a44fe40378582149c1e98036823f132c50f411d8f9a0ac43b3409783e2025a061c5f30432187a03bc06f16fd01d6264830c803f0ecc3658525003e2594505822507a6016429c8766803f0474365852500c2047c4d08b3906d2007c02c854d0cba060c26e83a70a72313c0d58b0b02ea01dc3e6915b0f563c6c52981930b560f2429a8075018617dc31c8b5103ee44a208fc3b30d9614941e981951352016429c8c4f0f9a1d9c78d8827023e16aa0cac6cb0a4a07ea00fc6cb00c211cc292836905ca016462787cd0e0a1eac78d81930b5617dc31c858b004606541eb8b0d15ae25fc18e8a550792048429a801f0cc22d4c89480c303ef11c42688149049212820cac53907661b2c29287671a360b1c1b18441118e193c32685e9032904760fb8965023a282a0fbc6cb0a4a07dc4d88b3f03f730443be87af03f3313c02c41f780b207b629c83d107661b2c29281ec837f14ec1904103833205a408181bf054a0a7c3ae41f5942628b43288a2683e70b647a041df8d8608cc0b241af8a660ed405e81df227a204440d87690e0206ba0f7c2dd07b21af425140878a66021a0f5c3df221d077e30080bd04f244f20eccfd103b106f67fc85671e8105c60ef8ba916f636740b882bf06f21ddc78d86d7177105c65bd81650d860afc34a82cf02e23fbc07684790466059c309864b18ae2cc45ac8b9504b21e043b087491ca905c634a82cf075a059436182bf16622aec5ac8325033209640b8836f07da06f20b8c695059e05c20f3c12f2095077e1698afe81231b3404841dd82d20aaa0b8c171157502b603287bb06f50266093904a80270044308400f9e2e02640078b05042e03bc01f80ad002501962a18064819b0fac06641d98c5a07fc25041d78eb23f220b8c19902e1020e0418e9880bb0ecc1ac805d07ed073e1eb877e80bf14c402f41cd8c4217620b8cb5916622dec0b88b9481330e7404c41c78f460cda0e0c3ed175506f632e8f810f3a184c29b80f721ce0acc16d81c683570fb47bd90950e161232079c0f501e627620d4c3b9077e27320c8cd0d08ea1c220c4cd3d227905ee1778a1a825b27fc3288a0681a707c4799826d025a034a039c3d70e221c140398cba827714bc09d417187a60d6416e842100f90546664913282973a644ef413b85820f4c370411981720184092800102762e3408c809f156216d478b87cb0a7e0fa40a5822b0a4a154a0a5c1190d8639847ad413b8002018408c80b902570f1409540b980c2000405c81198d962e7a073c6c3046502e60928123000202e402c853904562dc42e78a6e8173018436180b9094a02e40928fef02ce01843618525000208cc3d380e715bd02e609283e900c21b0c00080b91cc2090a073ca6f16e2031e1ad80b2817300045d8852514de2dc455885c3169902ce07387c6812f15341f78fef1a8a297a04ac3c90d1a0fbc2a680311fde351482580170022196431b803d0fba03b41078c1a80c30464292804500c2313c3eb86e9000213645cf4061800202545c64045806a048c0924035806a016429c80950002018404b8b5f16ce14941d98044812f01645c6809703de1df43d7870e80c30544092809f006a016404a8125000205f40d481910d9a01841ad8e6706ee14947888a8480c32a8c4d6852501e60702022c435017100d604a8125027600d40638fef02ce025409286a10002027c0228539173e10d41938320808b24ac5c48b6f173a2c9c5a5852506b60f6441e80610cf60b042ff85fb0c7a082c0bd8516806b1494092813b012a00040a58539189e1f2c3e687d70f661c1437480350166136421940358a9a0fbc6c586cd20963fbc6a2864b09161e9c07d8167002239ec79684f103fa19a40758e5109a639dc76a8e15006a164c022414b8002025409d8125171229b45b78e33029e1c143bb84d9173a1b348258fef1ca2004400d413b812a05f40928001029606440d4813b02e2111421a8188835305b40b58aa283232d7c1428a9c831314e41d685250ba905c62218aa682972e245578b6f077205a41ad853f06562e7409dc6cd1cbd025e5ce8b670c662e6a04ac14b024a025404b817102b2016429c80010a4a04ec0c18081076606243b3413b829604ea0accfef00f6412c0ba804102b2028a0b8c14b000205c438787d70dd206445cf41938a4a1d320c8cb71059206261e98b4c82e32dbc0318bae829704946d4809680a71b347c085f300a5025e2928001024a02545d88097031102560008a6f0a4a) (ReplayFast.packedGroup 6 0x4760888ba2814f029c40d411187e61bda049c7110e0a024c6c8410d85ba32644c740f38f963c5c072ce991691024e78b881f012502ae1d68359039d025e0d28be880bf13dc36c40538232030a001c2ed000500b62938523139d009679d833c803f0c3c18d4003805a000c0b08123003d000e00c800f0006007c016812300a6017c04b83c113be28bc01289d2812f017c280811113be28bc4fd8a1f168e023a02fc52500be277a029c12306e6277c02983e505ca025c3e586f71445014e4ef853900a63c5c29287cb0f1e155a04bcf1708ee2fa44b3407781e611ba02fc3df00ee316a029c98f02f2257a016c019003e003c001802d024604640f180530a0202ec1ef84930e3e1c142cc827680a7048c0f181e10a4a019a016c003001e044c00f8019001e00b40048401157d00261e0868d001100b600f80190006048c55280e5157d007e0018539001e006400f80530186286c1e9802d00be274a040c5e704a900b650d83d30186277c292802d12ca316c4f5817300b61c32029c053012a0f7c365809509261c7c382816b023208ec3d58095033214e40708535143214940a4822109862e8c268877309c211a489340538102014c08983d30a4a313c3eb86e91cfa28d415f80968103149405540539e0e046200fc003001e006400f817b0186286c1e983b307f61dd478b814a803f007c029809507be124c38f87050d9608ea029c5250202014a00fc10d003e02041228112803f007c061c6cb1435007e0bd810d003e286a040c10d0792044c06186cb0101030e36183c9033e04d41d38c5301863e02040c16b023205f408e82d70102394a08ec16b07be124c3928199034e14e40dd81490d4e0e4c5d18b23077a12cc12c83230711044e2928100821b0254292805380a6313c3eb86e91cfa2ab203bc1731429000e00c8077021a11cc1f880031451043600c800f00ee2adc08680590d860f043628bc106e60fa420582d315f90436057810d00b21404539410d87be14fc07b81a30389042626480fd8a4a0992058cd2319c102be0308a1c812f0f1c1d987cd0fae19240db405f86160d5c02f4077827201da04ac6cb155901de0078019174e01dc55b408d80c228a203bc3b30a4a0f4c5148f1118b6097c5c8816709ba2f02037c0d90529014e55682c1151d0096012808e801313746da83a700a61454004405f87660f1c292811d0119007629282ba801f2ce400e805f001d019e01a8ee880bf048c20b401d801e00645058123152e1494788853f0a4a15543e58f1716ba0f8c1b18c670c96059c00e8b3e801f003c01cc6cb1691003e5058019001e2a5c5a482f914a5003e03080190072017c54b8525079206ec0ab81210a7e15543e58f11167e0da45ae8ad507c6003a02fcf0701020b5c3ab40398032149454b853f0aaa1f2c78b833b09ba059c2ac8b48806b1c7403a401f8a4a0a1a00cc01f003200d459c803900de048c07e40399692282c010812314a612943618b5d0a7a08e45a8403580322ce403b8019015e03f45058417134200d41e0803900b202543e587cd103e1eac033802500bd019e52a80e50a4a293451b806714a100e6529852707fa1f34382915f161500d601a803900b22d4436180970ded02be0918076812b294c25b8b5480ef006400f8b4880df28040008b42807304ec01c4033843215da00cc033012a01bc00c86cd0f4e2b72019c095003201bc03580770a0200ca03bcb7f16ee338441487af096e2962037c077003201bc04a80a1878615346da8e7f0d9a362c2a683ef0d1a0684611825d026d01de00c89a90032007c037807700b2296458b85270a72457c38280a0812b006400f8b6c80ef027c5b6400d9f76003469c406f803201ac03b89a880d71b145bf406585862c5a013c3e70ae1006600c801f004e048c50d8123012a2e9c03286c303be2a1c0354065845e0722013c02702460062013c0190a9a0fbc00f81a120963fbc6a28c4301de2eec31a86c302fe04241d381c10102081c30982b70e961ebc08689b68033007c00c806500de044c037802707ce0d2c520402780de009c2808194804f1404092850107ce0dcc0588ce110463c6c013406f943604940108a6a80cb006400f80650d86129400f8019048a019603280af00de26da057cbad00cb019451789d312ca14f402c80af0a4a047c3b240af80723c1c09d878f0faa27d40b789f080cb018405781830072016409d8ce100de2094371839300ca26fa0c1c0af00de25c2057c06106e60f9c53d85711e9a0afc05789c709920e9209dc3e706ca30dc8ae403587ce3c1c3588a3f05a9006600c86c3094a091200cc01f006a0062074c207057900d601a80e91435009e4fd8027143d03a61f3834b13d500d629383bb0275006601a81e1006a0ffc3618245085a006413a4035806a271c67088290f5e149c0fc40358a4e0ff43e68f1b0e0a01bc1ff8034806f04940b0403596660efc1cc8c2f0d361a7405781490c7217dc32f8b02803f007c59c801f006e1b2c01a8a0c806f1b2c01b801f07a614941d98a591e0e14ec3b382c1162d00de365801f141a2ddc7c38b7280670494506401f8066007c01b80e901fa025405c89ca81fb049450540e9834e02e450540978f96207c02fcb5d0aba2cfa01bc01f006600dc0108a52806f00cc36580370f9a1c145058d5d16a100de293821a8067)) (q (ReplayFast.packedGroup 6 0x23401a871f070e09641e68adb13e100d61ef809b018500ae280802480170004089897680030004015800b00320252000c035099200ac0008246806b0004015824700161494132800e805700ac3618035007212940f14039806a00040f0852500160cbc0074035824600ae015800b00322a82015c00b00d600ac27f8adc8057002c0078001001601ac02c8035141a00ac29f86c302f203c40328f17008e1f2c309839b0992192c02f8552806b002c58b402b801600044d4401f8d860342005c00b048a002c00081e10992002c00f86c300560ddc65881e3082e000407e81e08057002c13a401f8016105c005800103c202ec36182751f660ffc216400b8002002c00f80590d8611e43258233026e091c01c802b058a02143a7402b801600e400581370002007c02c86c308f2192c1198b8705ba05b41ad83d900562e8a00fc00b000214943658247006a08fa005c01f013e1b0c11980010016016427f89eb1482014c571400b8d86007c07686130466027c000805900f20ee402a82dd00160f6403b805309920204524407793a601dc4fd4079800225c44b280531361015658e839307fe2cfa00fc07f034e02441c9801f09fe000402c8099151213240b983db0a4a0882023c17901e20f7c0eb401f8122000404c807f00b2069c1c9809706ee0b541ab817d05da007c082807900aa14d40b98b151c56192c6c580470a2206f40ec8e2f1c5209ac563409782fa041403c809713be05b42bf409782e638b41ad8a0b015627ea048c12b00ff01fc000805909fe1b0c4e880bd015d01fe000805901321494048809700fe28d204bc097149202ac52940978146170c04b89fa8123000404c82ed01c6031c048810500f2053c1d086111c4d02ae0bc871f07be066404b811f0d7902660008185000226844be89c1132609641ef83b50d86026c04c89b08137066408640999342264c4be8f810c26167415f8dfa80ef0edc0cb915f04b22af4388407585e60b5202aca7f000204144ea8a8105ba0f640b6852514fa0ee407a807504b2313404d401f8a76046400f807713c6015416f871f0132283c60689f081330f7c0cc82dd0d7a278202ac9dd00aa275a040c0f504b20b0c0d682b88003000404086c30f4e2bf2040c001027101fe4ef8053154900ae3b188348003000404c86c308250006055809900021b0c6d489d106da3e043ce865d0a0e1444015800f000614e43618a59141a2a840f98527017205ac1ef81c304421c7c2618b170e0a16f424f402b8002026405580e30a4e1b0c6d489d10cba3e041b681f30f3a000c29c80c7017238cc0a785cf0e2a130c11382830c5a00ac0b585c3031e2b5403f8080805738cc38a87ad00562aca063c6c31f02184c6d489df1416031c4fd40e38d863e0430989d11b52294c5248a35018f09642ce83df1d3203dc15f87230c7e1d2407440ab800602ac5b180ab0032000c04c800114b2283455085b50e3e1c1456e82d3153e0eac6aa8b728157000405580ae81872a9450a80c10725014e2938052815702ac04c80010d861e9c05e40c187be05ac18440bd9482149c4f585c3151102ae04c83e90d1a0004361854d08f203b47f78c230f4e192c0b385f1028e02ac057cb3f0017282c0058a528157147c57183d9148201a44f540a38a4e282c59f8053001d026600080990006030c29386cb16922db402985c3170e077c04a40998d9629aa046c98f1d3227fa029c16d018d013635e871f03d5000600085010186059400186c300a6025429286cb16922db45d181530c820132029cfef046600de27480111f75000601b80530d860fa47ad82d30002046450f4001800227aa02ec5070371013e00c8025009e274c0aa8a22809f13a40a480bc8083065c411881f01c500b607b8740804b00940308a1f03360172012c0c1004a00b404f80610f1214ec09a8a0b0aae1f2c40f8ce1145d00b60308161004a026405580af00b9009603089df00c2286c0308161005a0eb4012854d1fde0fbc6a281350a761e2450583d313da0afc020817a804b01840b08025011a018409a83ad0a72282c1e980a2804b01840b0802d009e0092060c06113bd00b6030816100c2286c01680610a761e244e980611416155c1e9813a81330b4403080ab0132079c50f80610f1215a44fd8f251a4d02f624d8a22809f000c03080c101aa19cc167814913ca279c28380bd01de1a5c0e98fbb07d60042020c0c100620504075804101820f2c114826f009d03ae2a681c0804b01840b080611452018450f80eb004a28bc0da8419141503ae03080c101aa19cc0a48507017a03bc0da80f8817b126c5128115140902be7f78167209603ec077854d00c2287c6d486cd1b161ae4008848b082203b432580eb06ae184c05740ab80ba064c030802d0a761e243b2405d80c2282a012c05d017a01845178061015601840128a02817b018450d40ab82f602ac50a40af815e065c0968259017a06bc70c82a31c3904b64f8828905ba0f640e340af93920a247b6913c804b018450089ef025a009489e405d80c2281c50b89f7015e04fc50882590c020b0402e4161800600644ed415786e22a5a0a5cba31e922db209dc3b70f9a3cd43eb404b8a56012a09bc0c3145500ae295802a803f007c515402d817200b209ac52514550006239800082430ee414d411f85ba0e4a040c2d30101) (ReplayFast.packedGroup 6 0x282003c1b9000e141c6a24043815a024200dc3e700363fbc00a83c500863c1c02386c30016004c01f87d50031011e03a840e8087006c01ec01500770f9c0e883c5200a141c62f8f4b177602e400c401b878a006c6ca85070a263d2c80e8049007602a45888fba803705d40bb81cb00fe006c36e81db1fbe0db405285691d3a38040c58e4a80370db400d810f0055006e04f83c507ce1034361801b000a06e428f8177002a01640ba81cb0ad202947078cf31d7602dc02a8079012e02442a183bd09a2064200dc177002a05d40e584ce802b0f1400a809d003606e42838d95025e442a00ac015007a401200ac0150806140401e8d952096141c80e8141184e010c09980270d621b0c1bb806b008e019a021c621015602942b48338807b0054093811a802b0f9c1e281b30372141c6ca81d101f6004400a401b87ce0f1403d809d036606e42838d9503a203ec00d803d0086029c09e409d878a033c062809d0199001e0d981b91cf6001a016c02d0141030e1f38d95002a074205ec10b01960f9c165901c81770f9c1e2819f017636540e88145002a0ea4285901c81770f9c1e285070a26050c80e40b983b60fc407080b70216133c00183e71a8a153431080ab1d7902de263805e816718840558ed0815f3a640094001800207d2055c0011e41029e0008170814b000411b406d800201b2051c00113f1028600089ae813700044cf40998002282204bc001137102560008b3c812700045cb4091800226f2046c001169d022e0008bbe810b00044d34081800228b203fc001145501e6000899080ef000458d406f80022caa035c00115f5019e0008ac480cb000458040638002261a030c00112c5017e0008bb280af00045ca405580022712029c00116b500b6000802d167901460008a76809f0004045404780022b84580818915e5011600080a4807f0004598403980022dea016c001005a2e5a01ac2c304b209c2016c131171500ae0008afe804b150c899401d80022aea00cc0011385004e0008b58801f00045dc400d84b2195a005c0011785000e5d48001801e14f401a8003003200040168025006a004c01580030016049400c82ed0019004e01a801300060064007853d16920f5c292801c806b004c505402594a6004e29280010776003e0008003003200e4031800b177900361f38535078a3d3480e866b0019000e0058001004a000c0078a9913b214f40098a31005b149c8ac8e32802700940058003153214f4000801313b2003c0158a93075a0d7c40c800b02ad000e0128003154200fc01a802d07c20094005800102ae0bec411815d146900fe0018025154200d4016853d004a0004009803f00562ab201fc61b060900d601289de805b00940058abe804b0094016800f0a7e000401f80450a4e00d2022c013005a009401f852514a60f8c5a8853f0056003c000868f003a03ca01fc02d14150096012802d80020d14001802d007200fc0058b7e807f1cec719402d805a002c53d402d80020d14016401d875a0072016c0130056000c005802d00162eb2016c03916fe00041ef853f075a0d7c0164039801628ba01ac0931c65007600081e48027002c000801304a625f4009c001002600740128109002726840008345002500960058b5c8027271c005c00b0032000c55080010006002c0078a0d0a4a04045bb400b806a000401280610026149c2968e330e362074005835f036206341c082bf060207a447585f704d601bc597400b8026002c00082ed029500d6012803506be00e47f781670026149c059401380260094000806314e100e60128001007214b402c4039804a00d4009805900020e3c51a4025800200947a48a22804b274c009c0010026009406b803905da149401f8063008a3fbc5a884e91f760f4c02882c901921df42fb853b0f5e088c24e4045800200fc0318ab3007e00e41af80010a7e0f54190403f8002004c012803900163c1c50583d302f6288c32082a68027011401c8001008e013c1af80630002004c01f404f808e000451180a70dad011e000896500c626fa022c05900020444783800100c2288a01fc33306f100e60008035004a00e42a683ef1fde412c6a28f0709d205040bf80eb037a00fa01cc00b174e002c0008525189e1f2c78b80e5155900d6005805900020472009c9bf058e2cb2005c0350006002c00c800f0a4a2ddc00081011541002e0008035008a002c280803914e6000401a804500161404001814f0d9a011c1198fef00263942023c0351c661c4478b803902b62ada01cc001006a011400585010a5a18cc36687a71479002e02c8001006a002c00c852507d201142a680b70a5a313c3e5875b0d9a08cc6c5864b14a6045c1c9400b806a000c01c800f00b2002c0848aa08073000401a80590a4a18cc01c8067156500e6292800100ae25f201ac03500720a7401a803900320bb40504039941600e40158525008e259201cca0b0a4a00e4023c0010c32277a01cc003006a0f0c506896505a22a7c05e8a28806b00d404f8a0b006a00640008003035227ec4e9803912ca013c5144039832e09648af8711157a1b341198a148057000401540358d9a14ec00189df141627ec12c8039077a28a41788035141900e60018a0d0002274c4ef8a0b13f600e43098e9902c6167201cca0b07363e04325800113a60edc4ef853b1452))) (q (q (ReplayFast.packedGroup 6 0x2402b83d1001a01fc018808700a1006e004805700060f4400682ed00fe00fc16081dd003a006c00f80210d86011400c808700a200dc7f740218006002402b800d00fe00fc16081dd003a007c1f7854d07a20d6c15487750e8a1d6c04581170c96306c3098bd71f91007e001800900ae003403f82c104b20eb41ad800b02ca0aa43ba80ab0659006e02f80030012015c006807f007e0b041ad80b5001a0bb43618045003202942b4802e801b00e4006801b0d8601b400c85190055006e03680190782002402b802b05a62a7c005834b07ce007469a808a802301fc004805702da022a006c03900060ecc008808b001a002402b807f06ba0f4400f801b00a20f3c007401f80060ecc045800d0012015c03f816d0d86007c16d8021007e002402b807f06ba0f44009807d01061dd400e875b1af211e2010c00900ae01fc001835d01160ecc00686c3003e0b6c1ca8027073a0e340b680210049009e004805701da1aec044801c804b01b400c8027073a00ac1d18eb101b23cca010c06d0032009c03f82630dce03540a4878500a1007e36180030766022c006868d0012015c03f835d0026007c3ba8f170e8a1d6c6d8801d03420fbc076847905d21724102803f05820cc200fc0130012015c03f808b02da000c1ae807d005600fc3e183c703e218e4189800f029214ac05f8f2e803701b400c83b30012015c03f835d09b215ec3bb801d1e360084018805f227a00fa008c03906ea00aa006c00900ae01fc001835d0016059432885430035001e028800900ae03541e581b3000e003a004c00d0032007c00e802500060f540088009007204a403f400d801200e40128003075a007c00e801100fe00341af816700850096012803d07ca0024053857100a214cc009801f003a00e403f85c30115009600f801d00320114366800b002200ca00fc01f1b5201fc00880090072000c14c800e803f004c00f8051001600440048039007a18840558ce11d3e0f34411401f803e00040278018803f00b400480a700160fac0088039007a15c42028013015601442a3803f07c201043574011801200f436180450032029c00880e708220592008c0090d86011400c80a7007200f400e801102ca0f942b880af00fe00d40284011803a002436180450032029c01c803d07da022c2a280110ae2004c03f80c100a10046361801d0012011400c80030cba3e040c08613002219cc00f401180060f54045803900a214cc76e807e801301b417280190012000c00886c302ca039c7c0879d07da0e9c00e86130b9a14547b4801f807e169c009401180da0064004801100a201fc01d801d02b21b3c05940118022007401d807e8023022c009806d0032002400182e5007a0f4c00f80110c961974012800a802300ac01e83eb1ef6081c467817702ea01b400c800900060f4c014803f01ba0b0412c8745056a184c07580108053009c01480d2803f208c40f801e802301b400c80090d9e002c00180ab0c4203fc6f98011007d00ee03680190012000c1d982e5007a0f5402480510076011c00586cf18ce3a940c38c2f00e6004a024c06d00320024001808b1b623c5c3ba802b00b600fc1578012808f01b400c800900060f5426e816705ca00f401d8549038500ee38f8f17003f178c06e83c7007d0026004800b003e004c1e082e5007a00ec00e80010162014201dce05004e00fc06f808f00a23c6c280913d00bd003601e8039014e011c00e800d07ca15c4028814d00761c42006c047003a00e4001808b001a003a023c0471fde00b2023c3eb014e00e401e857100a2004c2088fef029a1b0c083800a80871524195403d86de00aa01dcf17015d00d60a78f1e80670d14009402f814e3a42016c0ab0c421b3c0b28ed0804f0b3c01540238a6601a200dc3d702a1005e08181dc802b14cc0d8401186ce0b941f581a1078e008c65586470c8a00bc019865a801b0d7c0a98250800f052402540058d9a002a000c3e7002a006c0028007002e310c2a6800d013201840408001006a028a006c01b002a016400680110142010c04d4011801a0f9c00a80590036001c00b8c430a6e059c02286c3004e004404a4027808a1b0c00680050036005402c861b0faa01dc056803a801b0f9c00a801b000e005c621854d0015001e7f7800d004e001c1bb8064800f00147f78007001a1ac4361803d003600b439e8094807b026404087d50145003680280ef1fde001400d82bf008e00f404c8081000200340514047800e00147f7801b0126025403b87d50d86011201ec0151fde01640b686210156396a016c02d002a01640b6800707ce074429b80050ca2157441286e31e5a00ee3ea806e805b005402c816d07ce074429b8fef00a60046328855d104a1b8c796808c800f3fbc00d801500c20124050400580360f9c1e280050022036c02e81d0800b0054783801b07ce0f140028409059a00f400b8063078a001c0a080c301720172003c0bd0db9001600a8f0700760f141f3801b000e032c00a807f005a0014038901d017a076c28f80a1013602ec04883d904ae04841b98084805b0f141f3801b000e0054783807f1b2a412c283901d0282011c13e86b10d8600b405c8049802a016404d80550087186c0214047878a0f9c00d8007002a3654283901d0282144c825835700b201fc0cf83a905b602e4055800b14f2) (ReplayFast.packedGroup 3 0xf6c001800d05da011400c80a70a920c24028815f1eb500060018007008a000400c848b007d001e00386cd000500060038003000201440cb800900ae01fc006835b08f2192c00881ef0025001e00180070d86011400c87a70055001e0058003000201440098ce110461c14006814d00fd000e009800d00060eb4004805700fe0d6c007801d000e002c0b280ab0339003e00683ad0012015c1e8807f06b60b7400b40078036002402b800307a2003403f800f058a006400386c308f2022c018864b02da008c02840078012015c1e8807f001a0d6c00a8006801f006c001800d00fe022c00f8019008a1b0c319800e803f)) (q (ReplayFast.packedGroup 1 0xc00280070d86002402b807f000200740b483db033200341ad82dd197e319c38f87210ebe0ee419a86f5055a004a003c00900ae01fc000801d02d2) (ReplayFast.packedGroup 0 0xc01f800900ae01fc000801d02d20f6c0cc800d05ba01340094003800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28311 : (runProg 6 (evenMask 217) (s28311,get4 s28311 0) p28311).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [12] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h56 h62 h80 h87 h100 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u100 Z2276 100) 108) 124)
  have u106 := (R u124 (R u108 (R u100 Z2282 100) 108) 124)
  have u112 := (R u124 (R u108 (R u100 Z2285 100) 108) 124)
  have u76 := (R u124 (R u108 (R u100 Z2288 100) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s28311 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3847,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z932,(R (R Z4968 u76 76) u87 87),Z932,Z932⟩,⟨Z1637,Z6016,Z1637,Z1637⟩,⟨(R u62 Z2754 62),(R (R Z6788 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z146,(R Z4171 u112 112),Z146,Z146⟩,⟨Z1128,(R Z5196 u20 20),Z1128,Z1128⟩,⟨Z1940,Z6168,Z1940,Z1940⟩,⟨(R u124 (R u108 Z3094 108) 124),(R (R Z7418 u16 16) u80 80),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4442 u106 106),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1328,(R (R Z5411 u20 20) u112 112),Z1328,Z1328⟩,⟨(R u45 Z2308 45),(R (R Z6341 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3393,Z7811,Z3393,Z3393⟩⟩,⟨⟨(R (R Z563 u76 76) u107 107),(R (R Z4785 u20 20) u87 87),(R (R Z563 u76 76) u107 107),(R (R Z563 u76 76) u107 107)⟩,⟨(R u29 Z1473 29),Z5654,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2522,Z6518,Z2522,Z2522⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z984 u87 87),(R Z5028 u76 76),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6056,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2837 u87 87) u103 103) u120 120),Z7010,(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R (R Z2837 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z194,(R (R Z4239 u56 56) u120 120),Z194,Z194⟩,⟨Z1152,(R (R Z5243 u56 56) u120 120),Z1152,Z1152⟩,⟨Z1975,Z6220,Z1975,Z1975⟩,⟨Z3211,(R (R Z7441 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R Z374 u16 16),(R Z4535 u112 112),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1362,(R Z5459 u112 112),Z1362,Z1362⟩,⟨(R u45 Z2330 45),Z6390,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3463⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4822 u56 56) u87 87) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1495 93),(R (R Z5732 u106 106) u107 107),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2554 113),Z6562,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4023 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1028,(R (R (R Z5084 u20 20) u56 56) u120 120),Z1028,Z1028⟩,⟨(R (R Z1817 u103 103) u107 107),Z6092,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u62 Z2965 62),(R (R Z7080 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z269,(R (R (R Z4298 u20 20) u56 56) u120 120),Z269,Z269⟩,⟨Z1203,(R (R Z5313 u20 20) u87 87),Z1203,Z1203⟩,⟨(R u39 Z2003 39),Z6264,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z3263,(R (R Z7466 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4674 u107 107) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1396,(R Z5531 u87 87),Z1396,Z1396⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6434,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3531⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4890 u56 56) u107 107) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1527 93),(R (R (R Z5859 u56 56) u107 107) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2602 113),Z6608,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4104 u76 76) u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1095,(R (R Z5134 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6128,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z3038,Z7323,Z3038,Z3038⟩⟩,⟨⟨Z293,Z4366,Z293,Z293⟩,⟨(R u29 Z1267 29),(R (R Z5358 u20 20) u112 112),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2158 u44 44),(R (R Z6310 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3331,Z7642,Z3331,Z3331⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4742 u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5593 u112 112),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u49 Z2496 49),Z6474,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3577⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4937 u20 20) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1568 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),Z6668,(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3855,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z953,(R (R (R Z4974 u76 76) u87 87) u112 112),Z953,Z953⟩,⟨(R Z1653 u80 80),Z6030,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z6933 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z4188,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1135,(R (R (R Z5204 u20 20) u56 56) u120 120),Z1135,Z1135⟩,⟨Z1949,Z6188,Z1949,Z1949⟩,⟨(R u124 (R u108 Z3098 108) 124),(R (R Z7423 u16 16) u80 80),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R Z4452 u112 112),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1344,(R (R Z5425 u87 87) u107 107),Z1344,Z1344⟩,⟨(R u109 Z2315 109),(R (R Z6348 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3410⟩,⟨⟨Z573,(R (R (R Z4795 u20 20) u56 56) u120 120),Z573,Z573⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5674 u107 107),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2526 49),Z6532,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1016,(R (R (R (R Z5043 u56 56) u76 76) u107 107) u120 120),Z1016,Z1016⟩,⟨(R Z1733 u36 36),Z6064,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2895 49),Z7054,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4256 u20 20),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1158,(R Z5262 u107 107),Z1158,Z1158⟩,⟨(R u39 Z1982 39),Z6232,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R Z3232 u61 61),(R (R Z7445 u16 16) u80 80),(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨Z383,(R Z4596 u106 106),Z383,Z383⟩,⟨Z1369,(R (R Z5477 u56 56) u120 120),Z1369,Z1369⟩,⟨(R u45 Z2334 45),Z6404,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3488⟩,⟨⟨(R Z693 u16 16),(R (R Z4834 u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1499 93),(R (R (R Z5743 u56 56) u112 112) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2558 113),Z6578,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4036 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1034,(R (R Z5098 u56 56) u120 120),Z1034,Z1034⟩,⟨(R u100 Z1848 100),Z6102,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R Z7190 u16 16) u80 80),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z277,(R Z4314 u87 87),Z277,Z277⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z5326 u20 20),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u39 Z2039 39),Z6278,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z3274,(R (R Z7480 u16 16) u80 80),Z3274,Z3274⟩⟩,⟨⟨Z459,(R (R (R Z4693 u56 56) u112 112) u120 120),Z459,Z459⟩,⟨Z1406,(R (R (R Z5538 u56 56) u87 87) u120 120),Z1406,Z1406⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6442,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3540⟩,⟨⟨Z767,(R Z4906 u76 76),Z767,Z767⟩,⟨(R u93 Z1532 93),Z5890,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2612 113),Z6618,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4118 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1107,(R Z5142 u107 107),Z1107,Z1107⟩,⟨Z1871,Z6136,Z1871,Z1871⟩,⟨(R u124 (R u108 Z3081 108) 124),(R (R Z7399 u16 16) u80 80),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z297,(R Z4378 u87 87),Z297,Z297⟩,⟨(R u93 Z1287 93),(R (R Z5368 u20 20) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2206,(R (R Z6316 u16 16) u80 80),Z2206,Z2206⟩,⟨Z3339,Z7704,Z3339,Z3339⟩⟩,⟨⟨Z518,Z4751,Z518,Z518⟩,⟨(R u124 Z1443 124),(R Z5602 u107 107),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u113 Z2507 113),Z6482,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3589⟩,⟨⟨Z883,(R (R (R Z4947 u20 20) u76 76) u112 112),Z883,Z883⟩,⟨(R u93 Z1583 93),Z5982,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2682 49),Z6680,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z958 u20 20),(R (R Z4996 u76 76) u107 107),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1657 u80 80),Z6038,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z6943 u16 16) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z173,(R Z4198 u87 87),Z173,Z173⟩,⟨Z1142,Z5221,Z1142,Z1142⟩,⟨Z1966,Z6198,Z1966,Z1966⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7429 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z357,Z4471,Z357,Z357⟩,⟨Z1353,Z5434,Z1353,Z1353⟩,⟨(R u109 Z2319 109),Z6364,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3451⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4808 u112 112),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1487 93),(R (R (R Z5694 u56 56) u107 107) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2530 49),Z6546,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3988 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1020,(R Z5059 u87 87),Z1020,Z1020⟩,⟨(R u100 Z1750 100),Z6072,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2928 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z255,(R Z4266 u20 20),Z255,Z255⟩,⟨Z1167,(R (R Z5281 u56 56) u120 120),Z1167,Z1167⟩,⟨(R u39 Z1989 39),Z6246,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R Z3237 u61 61),(R (R Z7456 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z391,(R (R Z4606 u56 56) u120 120),Z391,Z391⟩,⟨Z1377,(R (R (R Z5499 u56 56) u112 112) u120 120),Z1377,Z1377⟩,⟨(R u45 Z2338 45),Z6414,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3495⟩,⟨⟨Z714,(R (R Z4845 u56 56) u120 120),Z714,Z714⟩,⟨(R u29 Z1503 29),(R (R (R Z5803 u56 56) u107 107) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2578 49),Z6586,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4062 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1039,(R (R Z5108 u87 87) u106 106),Z1039,Z1039⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z6110 u16 16) u80 80),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z3018,(R (R Z7201 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z285,Z4322,Z285,Z285⟩,⟨Z1241,(R (R (R Z5333 u20 20) u87 87) u106 106),Z1241,Z1241⟩,⟨(R u45 Z2084 45),(R (R Z6296 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3317,(R (R Z7485 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z472,(R (R Z4717 u56 56) u120 120),Z472,Z472⟩,⟨Z1410,(R (R (R (R Z5568 u56 56) u87 87) u106 106) u120 120),Z1410,Z1410⟩,⟨(R Z2456 u44 44),Z6454,(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3547⟩,⟨⟨(R Z773 u80 80),(R (R Z4916 u76 76) u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1554 29),Z5934,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2616 113),Z6628,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4132,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1114,(R (R (R Z5174 u56 56) u106 106) u120 120),Z1114,Z1114⟩,⟨(R u109 Z1906 109),Z6148,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R (R Z7406 u16 16) u80 80),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z308,(R (R (R Z4405 u56 56) u87 87) u120 120),Z308,Z308⟩,⟨Z1315,(R (R Z5384 u20 20) u107 107),Z1315,Z1315⟩,⟨(R Z2212 u44 44),(R (R Z6328 u16 16) u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3357,Z7742,Z3357,Z3357⟩⟩,⟨⟨Z528,(R (R Z4764 u56 56) u120 120),Z528,Z528⟩,⟨Z1450,(R (R Z5621 u56 56) u120 120),Z1450,Z1450⟩,⟨(R u113 Z2513 113),Z6494,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3596⟩,⟨⟨Z920,(R Z4954 u76 76),Z920,Z920⟩,⟨Z1606,Z5992,Z1606,Z1606⟩,⟨(R u113 Z2719 113),Z6696,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3877,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z971,(R (R Z5007 u76 76) u112 112),Z971,Z971⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6046,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2805,Z6970,Z2805,Z2805⟩⟩,⟨⟨(R u100 Z180 100),(R Z4227 u106 106),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1146,(R Z5234 u87 87),Z1146,Z1146⟩,⟨Z1971,Z6210,Z1971,Z1971⟩,⟨(R u62 (R Z3180 u61 61) 62),(R (R Z7435 u16 16) u80 80),(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨Z365,(R (R Z4498 u56 56) u120 120),Z365,Z365⟩,⟨Z1357,Z5442,Z1357,Z1357⟩,⟨(R u109 Z2325 109),Z6380,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3456⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4814 u87 87),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1491 93),(R (R Z5704 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2550 113),Z6554,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3994 u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1024,(R Z5076 u20 20),Z1024,Z1024⟩,⟨(R u39 Z1782 39),Z6084,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨Z2946,(R (R Z7074 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z263,(R (R Z4288 u20 20) u106 106),Z263,Z263⟩,⟨Z1172,(R Z5302 u107 107),Z1172,Z1172⟩,⟨(R u39 Z1996 39),Z6256,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z3258,(R (R Z7462 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z4654 u106 106) u112 112),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1388,(R (R (R Z5517 u56 56) u87 87) u120 120),Z1388,Z1388⟩,⟨(R u45 Z2383 45),Z6426,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3505⟩,⟨⟨(R Z721 u80 80),(R Z4871 u112 112),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R (R (R Z5843 u56 56) u106 106) u112 112) u120 120),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2588 49),Z6594,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4074 u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),(R (R Z5123 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6120,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u124 Z3026 124),(R (R Z7302 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z289,(R Z4351 u112 112),Z289,Z289⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z5343 u20 20),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2146,(R (R Z6302 u16 16) u80 80),Z2146,Z2146⟩,⟨Z3324,Z7521,Z3324,Z3324⟩⟩,⟨⟨Z502,(R Z4734 u76 76),Z502,Z502⟩,⟨Z1414,(R (R (R (R Z5577 u56 56) u87 87) u112 112) u120 120),Z1414,Z1414⟩,⟨(R (R Z2460 u16 16) u44 44),Z6462,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3569⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4923 u76 76) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),Z5956,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),Z6660,(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4138,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1120,(R Z5186 u112 112),Z1120,Z1120⟩,⟨Z1931,Z6156,Z1931,Z1931⟩,⟨(R u124 (R u108 Z3090 108) 124),(R (R Z7411 u16 16) u80 80),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨Z321,(R Z4418 u87 87),Z321,Z321⟩,⟨Z1321,(R (R (R (R Z5399 u20 20) u56 56) u106 106) u120 120),Z1321,Z1321⟩,⟨(R u45 Z2299 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3370,Z7787,Z3370,Z3370⟩⟩,⟨⟨(R Z559 u76 76),Z4773,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1468 29),(R Z5642 u107 107),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2517 113),Z6502,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3616⟩,⟨⟨Z926,(R (R Z4961 u76 76) u112 112),Z926,Z926⟩,⟨(R Z1629 u16 16),Z6008,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u62 Z2742 62),Z6766,(R u62 Z2742 62),(R u62 Z2742 62)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3848,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z933,(R (R Z4970 u76 76) u87 87),Z933,Z933⟩,⟨Z1641,Z6020,Z1641,Z1641⟩,⟨(R Z2757 u56 56),(R (R Z6791 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z152,(R (R Z4174 u56 56) u120 120),Z152,Z152⟩,⟨Z1132,(R Z5197 u20 20),Z1132,Z1132⟩,⟨Z1943,Z6178,Z1943,Z1943⟩,⟨(R u124 (R u108 Z3095 108) 124),(R (R Z7420 u16 16) u80 80),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R Z4449 u112 112),(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,⟨Z1330,(R (R (R Z5414 u20 20) u56 56) u120 120),Z1330,Z1330⟩,⟨(R u45 Z2310 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3395⟩,⟨⟨(R Z564 u107 107),(R Z4787 u20 20),(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u29 Z1474 29),(R Z5657 u107 107),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2523 49),Z6520,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z985 u87 87),(R (R (R (R Z5038 u56 56) u76 76) u106 106) u120 120),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6058,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2838 u87 87) u103 103) u120 120),Z7011,(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R (R Z2838 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4240 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1153,Z5249,Z1153,Z1153⟩,⟨Z1976,Z6222,Z1976,Z1976⟩,⟨Z3216,(R (R Z7442 u16 16) u80 80),Z3216,Z3216⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4538 u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1364,(R (R Z5460 u56 56) u120 120),Z1364,Z1364⟩,⟨(R u45 Z2331 45),Z6394,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3464⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4825 u87 87),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),(R (R (R Z5734 u56 56) u106 106) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2555 113),Z6564,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4031 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1029,(R Z5087 u20 20),Z1029,Z1029⟩,⟨(R u100 Z1845 100),Z6094,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2970 u60 60),Z7163,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z270,(R (R (R Z4300 u20 20) u56 56) u120 120),Z270,Z270⟩,⟨Z1204,(R Z5318 u20 20),Z1204,Z1204⟩,⟨Z2030,Z6270,Z2030,Z2030⟩,⟨Z3264,(R (R Z7467 u16 16) u80 80),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4676 u107 107) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1400,(R Z5533 u87 87),Z1400,Z1400⟩,⟨(R u45 Z2394 45),Z6436,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3533⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4894 u56 56) u112 112) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1528 93),(R (R (R Z5865 u56 56) u112 112) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2603 113),Z6612,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4106 u56 56) u76 76) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1096,Z5137,Z1096,Z1096⟩,⟨(R u100 Z1863 100),Z6130,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z3043,Z7331,Z3043,Z3043⟩⟩,⟨⟨Z294,Z4368,Z294,Z294⟩,⟨Z1278,(R (R (R Z5359 u20 20) u56 56) u120 120),Z1278,Z1278⟩,⟨(R Z2159 u44 44),(R (R Z6312 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3333,Z7661,Z3333,Z3333⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4746 u76 76) u112 112),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5594 u56 56) u120 120),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u49 Z2497 49),Z6476,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3578⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4938 u20 20) u76 76) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1569 29),(R (R Z5972 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),Z6672,(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z954,(R (R (R (R Z4975 u56 56) u76 76) u87 87) u120 120),Z954,Z954⟩,⟨Z1654,Z6032,Z1654,Z1654⟩,⟨(R Z2783 u120 120),(R (R Z6934 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),(R Z4192 u20 20),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1137,(R Z5207 u20 20),Z1137,Z1137⟩,⟨Z1956,Z6192,Z1956,Z1956⟩,⟨(R u124 Z3100 124),(R (R Z7424 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z353,(R (R Z4454 u56 56) u120 120),Z353,Z353⟩,⟨Z1347,(R (R (R Z5427 u56 56) u87 87) u120 120),Z1347,Z1347⟩,⟨(R u109 Z2316 109),Z6350,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3433⟩,⟨⟨Z579,Z4800,Z579,Z579⟩,⟨(R u93 Z1484 93),(R Z5675 u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2527 49),Z6534,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3641⟩⟩,⟨⟨⟨Z35,Z3886,Z35,Z35⟩,⟨Z1017,(R (R (R (R Z5047 u56 56) u76 76) u112 112) u120 120),Z1017,Z1017⟩,⟨(R Z1734 u36 36),Z6066,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2916 u61 61),Z7056,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4258 u20 20) u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1160,(R Z5263 u112 112),Z1160,Z1160⟩,⟨(R u39 Z1983 39),Z6238,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z3233 u61 61),(R (R Z7451 u16 16) u80 80),(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩,⟨⟨Z385,(R Z4597 u107 107),Z385,Z385⟩,⟨Z1370,(R (R Z5489 u106 106) u112 112),Z1370,Z1370⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6408,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3489⟩,⟨⟨(R Z694 u16 16),Z4838,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1500,(R Z5746 u112 112),Z1500,Z1500⟩,⟨Z2575,Z6580,Z2575,Z2575⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4050 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1036,Z5101,Z1036,Z1036⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6104,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2999,(R (R Z7197 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z281,(R Z4316 u87 87),Z281,Z281⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R Z5327 u20 20) u87 87),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2045,Z6280,Z2045,Z2045⟩,⟨(R u62 Z3280 62),(R (R Z7481 u16 16) u80 80),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨Z460,(R (R (R Z4694 u56 56) u112 112) u120 120),Z460,Z460⟩,⟨Z1407,(R (R Z5553 u87 87) u107 107),Z1407,Z1407⟩,⟨(R u45 Z2398 45),Z6444,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3542⟩,⟨⟨Z768,(R (R Z4907 u76 76) u87 87),Z768,Z768⟩,⟨(R u93 Z1534 93),(R (R Z5894 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2613 113),Z6620,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4126 u20 20),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1108,(R (R Z5144 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6138,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u124 Z3082 124),(R (R Z7400 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z298,(R Z4386 u87 87),Z298,Z298⟩,⟨Z1304,(R (R (R Z5369 u20 20) u56 56) u120 120),Z1304,Z1304⟩,⟨Z2209,(R (R Z6318 u16 16) u80 80),Z2209,Z2209⟩,⟨Z3340,Z7707,Z3340,Z3340⟩⟩,⟨⟨Z519,(R Z4752 u20 20),Z519,Z519⟩,⟨Z1444,(R Z5603 u112 112),Z1444,Z1444⟩,⟨(R u113 Z2509 113),Z6486,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3591⟩,⟨⟨(R Z905 u20 20),(R (R (R (R Z4948 u20 20) u56 56) u76 76) u120 120),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1591 93),Z5984,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2693 49),Z6688,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z959 u20 20),(R (R Z4997 u76 76) u112 112),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1658 u80 80),Z6040,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2787,(R (R Z6944 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u100 Z174 100),Z4202,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1143,(R Z5224 u87 87),Z1143,Z1143⟩,⟨Z1967,Z6200,Z1967,Z1967⟩,⟨(R u62 Z3169 62),(R (R Z7431 u16 16) u80 80),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z359,Z4478,Z359,Z359⟩,⟨Z1354,(R Z5436 u106 106),Z1354,Z1354⟩,⟨(R u109 Z2320 109),Z6366,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3452⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4809 u56 56) u120 120),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1488 93),(R Z5697 u107 107),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2531 49),Z6548,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3990,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1021,Z5062,Z1021,Z1021⟩,⟨(R u100 Z1751 100),Z6078,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2933 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z256,(R Z4268 u20 20),Z256,Z256⟩,⟨Z1169,(R (R (R Z5294 u56 56) u106 106) u120 120),Z1169,Z1169⟩,⟨(R u39 Z1990 39),Z6248,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z3242,(R (R Z7457 u16 16) u80 80),Z3242,Z3242⟩⟩,⟨⟨Z395,(R (R Z4608 u56 56) u120 120),Z395,Z395⟩,⟨Z1380,(R (R Z5505 u56 56) u120 120),Z1380,Z1380⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6416,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3496⟩,⟨⟨(R Z718 u80 80),Z4848,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R (R Z5807 u56 56) u112 112) u120 120),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2579 49),Z6588,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4064 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1040,(R (R (R Z5111 u56 56) u87 87) u120 120),Z1040,Z1040⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6114,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R Z3020 u60 60),(R (R Z7295 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z286,Z4334,Z286,Z286⟩,⟨Z1244,(R (R (R Z5335 u20 20) u87 87) u112 112),Z1244,Z1244⟩,⟨(R u45 Z2095 45),(R (R Z6298 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z3318,(R (R Z7486 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z475,(R (R Z4718 u56 56) u120 120),Z475,Z475⟩,⟨Z1411,(R (R Z5571 u87 87) u106 106),Z1411,Z1411⟩,⟨(R (R Z2457 u16 16) u44 44),Z6456,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3553⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4917 u56 56) u76 76) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1555 29),Z5942,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2617 113),Z6654,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4134 u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1116,(R (R (R Z5179 u56 56) u107 107) u120 120),Z1116,Z1116⟩,⟨Z1924,Z6150,Z1924,Z1924⟩,⟨(R u124 Z3087 124),(R (R Z7408 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u39 Z309 39),(R (R (R Z4406 u56 56) u87 87) u120 120),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1316,(R (R Z5385 u20 20) u112 112),Z1316,Z1316⟩,⟨Z2215,(R (R Z6329 u16 16) u80 80),Z2215,Z2215⟩,⟨Z3359,Z7743,Z3359,Z3359⟩⟩,⟨⟨Z531,(R Z4768 u20 20),Z531,Z531⟩,⟨(R u124 Z1452 124),(R (R (R Z5634 u56 56) u106 106) u120 120),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u113 Z2514 113),Z6496,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3613⟩,⟨⟨Z921,(R Z4957 u76 76),Z921,Z921⟩,⟨Z1624,Z5994,Z1624,Z1624⟩,⟨(R u113 Z2720 113),Z6700,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3878,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z972,(R (R (R Z5008 u56 56) u76 76) u120 120),Z972,Z972⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6050,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u39 Z2807 39),Z6974,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u100 Z183 100),(R Z4232 u107 107),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1147,Z5236,Z1147,Z1147⟩,⟨Z1972,Z6212,Z1972,Z1972⟩,⟨(R u62 (R Z3181 u61 61) 62),(R (R Z7436 u16 16) u80 80),(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨Z366,(R (R Z4499 u56 56) u120 120),Z366,Z366⟩,⟨Z1358,(R Z5449 u112 112),Z1358,Z1358⟩,⟨(R u109 Z2326 109),Z6382,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3458⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4817 u87 87),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1492 93),(R Z5718 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2551 113),Z6556,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4002,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1025,(R Z5079 u20 20),Z1025,Z1025⟩,⟨(R u39 Z1783 39),Z6086,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u62 Z2952 62),(R (R Z7077 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z265,(R (R Z4290 u20 20) u107 107),Z265,Z265⟩,⟨Z1173,(R (R (R Z5303 u56 56) u112 112) u120 120),Z1173,Z1173⟩,⟨(R u39 Z1998 39),Z6258,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z3259,(R (R Z7463 u16 16) u80 80),Z3259,Z3259⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4656 u106 106) u112 112),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1389,(R Z5523 u87 87),Z1389,Z1389⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6428,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3506⟩,⟨⟨Z722,(R (R Z4872 u56 56) u120 120),Z722,Z722⟩,⟨(R u29 Z1508 29),(R (R Z5846 u106 106) u112 112),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2589 49),Z6596,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4088 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),Z5126,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6122,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u124 Z3029 124),(R (R Z7303 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z290,(R (R Z4353 u56 56) u120 120),Z290,Z290⟩,⟨Z1254,(R (R Z5347 u20 20) u112 112),Z1254,Z1254⟩,⟨Z2153,(R (R Z6304 u16 16) u80 80),Z2153,Z2153⟩,⟨Z3325,Z7577,Z3325,Z3325⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4735 u20 20) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1416,(R (R Z5580 u87 87) u112 112),Z1416,Z1416⟩,⟨(R (R Z2461 u16 16) u44 44),Z6464,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,Z3572⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4924 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1565 29),Z5960,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6662,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4142,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1122,(R (R Z5189 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1934,Z6158,Z1934,Z1934⟩,⟨(R u124 Z3091 124),(R (R Z7413 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z328,Z4422,Z328,Z328⟩,⟨Z1322,(R (R (R Z5403 u20 20) u107 107) u112 112),Z1322,Z1322⟩,⟨(R u45 Z2301 45),(R (R Z6336 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3373,Z7803,Z3373,Z3373⟩⟩,⟨⟨(R (R Z560 u76 76) u107 107),Z4775,(R (R Z560 u76 76) u107 107),(R (R Z560 u76 76) u107 107)⟩,⟨(R u29 Z1469 29),(R (R (R Z5643 u56 56) u112 112) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2518 113),Z6504,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3617⟩,⟨⟨Z927,(R (R (R Z4962 u56 56) u76 76) u120 120),Z927,Z927⟩,⟨(R Z1630 u16 16),Z6010,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u62 Z2743 62),Z6770,(R u62 Z2743 62),(R u62 Z2743 62)⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3852,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z934,(R (R (R Z4972 u76 76) u87 87) u106 106),Z934,Z934⟩,⟨Z1643,Z6024,Z1643,Z1643⟩,⟨Z2770,Z6809,Z2770,Z2770⟩⟩,⟨⟨(R Z162 u20 20),(R (R Z4175 u56 56) u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1133,(R Z5199 u20 20),Z1133,Z1133⟩,⟨Z1946,Z6182,Z1946,Z1946⟩,⟨(R u124 Z3096 124),(R (R Z7421 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R (R Z350 u87 87) u103 103),(R Z4450 u112 112),(R (R Z350 u87 87) u103 103),(R (R Z350 u87 87) u103 103)⟩,⟨Z1335,(R Z5418 u87 87),Z1335,Z1335⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6344 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3397⟩,⟨⟨Z567,(R Z4790 u20 20),Z567,Z567⟩,⟨(R u29 Z1475 29),(R Z5658 u112 112),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2524 49),Z6524,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z986,(R (R Z5041 u76 76) u106 106),Z986,Z986⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6060,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2839 u87 87) u103 103),Z7012,(R (R Z2839 u87 87) u103 103),(R (R Z2839 u87 87) u103 103)⟩⟩,⟨⟨Z218,Z4250,Z218,Z218⟩,⟨Z1154,(R (R Z5254 u56 56) u120 120),Z1154,Z1154⟩,⟨(R u39 Z1978 39),Z6224,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z3228,(R (R Z7443 u16 16) u80 80),Z3228,Z3228⟩⟩,⟨⟨Z380,(R (R Z4540 u56 56) u120 120),Z380,Z380⟩,⟨Z1365,(R Z5474 u106 106),Z1365,Z1365⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6397,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3465⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4827,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),(R (R Z5738 u107 107) u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2556 113),Z6568,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4032 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1030,Z5089,Z1030,Z1030⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6096,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u124 Z2976 124),(R (R Z7173 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z275,(R Z4312 u20 20),Z275,Z275⟩,⟨Z1209,(R (R Z5322 u20 20) u112 112),Z1209,Z1209⟩,⟨(R u39 Z2032 39),Z6272,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u62 Z3267 62),(R (R Z7477 u16 16) u80 80),(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4679 u56 56) u107 107) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1402,(R (R Z5536 u87 87) u107 107),Z1402,Z1402⟩,⟨(R u45 Z2395 45),Z6438,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3536⟩,⟨⟨(R Z748 u16 16),(R Z4897 u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1529 93),Z5874,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2604 113),Z6614,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4107 u56 56) u76 76) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1102,Z5139,Z1102,Z1102⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6132,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R Z3051 u107 107),Z7342,(R Z3051 u107 107),(R Z3051 u107 107)⟩⟩,⟨⟨Z295,(R Z4370 u87 87),Z295,Z295⟩,⟨(R u93 Z1281 93),(R Z5362 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2203,(R (R Z6313 u16 16) u80 80),Z2203,Z2203⟩,⟨Z3335,Z7662,Z3335,Z3335⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R (R Z4747 u56 56) u76 76) u120 120),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1440,Z5597,Z1440,Z1440⟩,⟨(R u49 Z2505 49),Z6478,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3581⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4943 u20 20) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1580 93),Z5976,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u124 (R u100 Z2662 100) 124),Z6674,(R u124 (R u100 Z2662 100) 124),(R u124 (R u100 Z2662 100) 124)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z955,(R (R (R Z4987 u56 56) u76 76) u120 120),Z955,Z955⟩,⟨(R Z1655 u80 80),Z6034,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z6935 u16 16) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z4194,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1139,(R Z5216 u107 107),Z1139,Z1139⟩,⟨Z1962,Z6194,Z1962,Z1962⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7425 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z354,(R (R Z4456 u56 56) u120 120),Z354,Z354⟩,⟨Z1348,(R Z5430 u87 87),Z1348,Z1348⟩,⟨(R u109 Z2317 109),Z6354,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3434⟩,⟨⟨(R Z586 u16 16),Z4801,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z5676 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2528 49),Z6536,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3927,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1018,(R (R Z5050 u76 76) u112 112),Z1018,Z1018⟩,⟨(R Z1735 u36 36),Z6068,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2921 113),Z7057,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z244,(R Z4262 u20 20),Z244,Z244⟩,⟨Z1161,(R (R Z5264 u56 56) u120 120),Z1161,Z1161⟩,⟨(R u39 Z1984 39),Z6242,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z3234 u61 61),(R (R Z7453 u16 16) u80 80),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z386,(R Z4603 u112 112),Z386,Z386⟩,⟨Z1374,(R (R (R Z5490 u56 56) u106 106) u120 120),Z1374,Z1374⟩,⟨(R u45 Z2336 45),Z6410,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3491⟩,⟨⟨(R Z695 u16 16),Z4840,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5749 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2576 49),Z6582,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4058 u20 20) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1037,(R Z5103 u87 87),Z1037,Z1037⟩,⟨(R u100 Z1850 100),Z6105,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z3011,(R (R Z7199 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z282,Z4318,Z282,Z282⟩,⟨Z1238,(R (R Z5328 u20 20) u87 87),Z1238,Z1238⟩,⟨(R u100 Z2069 100),Z6288,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u124 Z3297 124),(R (R Z7482 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z466,(R (R (R Z4695 u56 56) u112 112) u120 120),Z466,Z466⟩,⟨Z1408,(R (R (R Z5555 u56 56) u87 87) u120 120),Z1408,Z1408⟩,⟨(R u109 Z2424 109),Z6445,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3543⟩,⟨⟨(R Z771 u80 80),(R Z4908 u76 76),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1552 u126 126),Z5902,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2614 113),Z6622,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4128 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1111,(R Z5159 u107 107),Z1111,Z1111⟩,⟨(R u45 Z1879 45),Z6140,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R (R Z7402 u16 16) u80 80),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z299,(R Z4388 u87 87),Z299,Z299⟩,⟨Z1307,(R Z5372 u20 20),Z1307,Z1307⟩,⟨(R Z2210 u44 44),(R (R Z6320 u16 16) u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3351,Z7711,Z3351,Z3351⟩⟩,⟨⟨Z522,Z4753,Z522,Z522⟩,⟨(R u124 Z1446 124),(R (R Z5604 u56 56) u120 120),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u113 Z2510 113),Z6488,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3594⟩,⟨⟨(R Z906 u20 20),(R (R Z4951 u20 20) u76 76),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1592 93),Z5988,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2705 u61 61),Z6692,(R Z2705 u61 61),(R Z2705 u61 61)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z960 u20 20),(R (R (R Z4998 u56 56) u76 76) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1659,(R (R Z6042 u16 16) u80 80),Z1659,Z1659⟩,⟨Z2802,(R (R Z6945 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨(R u100 Z177 100),Z4206,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1144,(R (R Z5230 u87 87) u112 112),Z1144,Z1144⟩,⟨Z1969,Z6202,Z1969,Z1969⟩,⟨(R u62 Z3175 62),(R (R Z7432 u16 16) u80 80),(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨Z360,(R Z4487 u106 106),Z360,Z360⟩,⟨Z1355,(R Z5438 u112 112),Z1355,Z1355⟩,⟨(R u109 Z2321 109),Z6368,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3454⟩,⟨⟨Z618,Z4812,Z618,Z618⟩,⟨(R u93 Z1489 93),(R (R (R Z5698 u56 56) u112 112) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2532 49),Z6550,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3991,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1022,(R (R Z5069 u56 56) u120 120),Z1022,Z1022⟩,⟨(R Z1763 u106 106),Z6080,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2934 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z261,(R Z4280 u20 20),Z261,Z261⟩,⟨Z1170,(R (R Z5298 u107 107) u112 112),Z1170,Z1170⟩,⟨(R u39 Z1994 39),Z6252,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z3246,(R (R Z7459 u16 16) u80 80),Z3246,Z3246⟩⟩,⟨⟨(R Z400 u80 80),Z4620,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1381,(R Z5510 u87 87),Z1381,Z1381⟩,⟨(R u109 Z2364 109),Z6418,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3498⟩,⟨⟨(R Z719 u80 80),(R Z4852 u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z5813 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2586 49),Z6590,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3718⟩⟩,⟨⟨⟨Z88,(R (R Z4066 u76 76) u87 87),Z88,Z88⟩,⟨Z1041,(R Z5114 u87 87),Z1041,Z1041⟩,⟨(R u100 Z1856 100),Z6116,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R Z3021 u60 60),(R (R Z7296 u16 16) u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z287,Z4336,Z287,Z287⟩,⟨(R (R Z1250 u87 87) u120 120),(R (R (R (R Z5336 u20 20) u56 56) u87 87) u120 120),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u45 Z2096 45),(R (R Z6300 u16 16) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z3319,(R (R Z7487 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z478,(R (R Z4719 u56 56) u120 120),Z478,Z478⟩,⟨Z1412,(R (R (R (R Z5573 u56 56) u87 87) u107 107) u120 120),Z1412,Z1412⟩,⟨(R (R Z2458 u16 16) u44 44),Z6458,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3563⟩,⟨⟨Z776,(R (R Z4921 u20 20) u76 76),Z776,Z776⟩,⟨(R u29 Z1556 29),Z5946,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2626,Z6656,Z2626,Z2626⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4136 u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1117,(R Z5182 u107 107),Z1117,Z1117⟩,⟨Z1928,Z6152,Z1928,Z1928⟩,⟨(R u124 (R u108 Z3088 108) 124),(R (R Z7409 u16 16) u80 80),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R u39 Z310 39),(R (R (R Z4407 u56 56) u87 87) u120 120),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1317,(R (R (R Z5386 u20 20) u56 56) u120 120),Z1317,Z1317⟩,⟨(R u45 Z2297 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3361,Z7744,Z3361,Z3361⟩⟩,⟨⟨Z550,(R Z4770 u87 87),Z550,Z550⟩,⟨(R u124 Z1454 124),(R (R Z5638 u107 107) u112 112),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u113 Z2515 113),Z6498,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3614⟩,⟨⟨Z923,(R (R Z4959 u76 76) u106 106),Z923,Z923⟩,⟨(R Z1627 u16 16),Z5996,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2731,Z6704,Z2731,Z2731⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3879,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z982,(R (R Z5023 u76 76) u107 107),Z982,Z982⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6052,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6981,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u100 Z186 100),(R Z4235 u112 112),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1149,Z5238,Z1149,Z1149⟩,⟨Z1973,Z6216,Z1973,Z1973⟩,⟨(R u62 (R Z3182 u61 61) 62),(R (R Z7439 u16 16) u80 80),(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨Z369,(R (R Z4500 u56 56) u120 120),Z369,Z369⟩,⟨Z1359,(R (R Z5450 u56 56) u120 120),Z1359,Z1359⟩,⟨(R u109 Z2328 109),Z6384,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3460⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4820 u87 87) u107 107),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1493 93),(R Z5719 u107 107),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2552 113),Z6558,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4013,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1026,(R (R Z5081 u20 20) u106 106),Z1026,Z1026⟩,⟨Z1785,Z6088,Z1785,Z1785⟩,⟨(R u62 Z2953 62),(R (R Z7078 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z267,(R (R Z4292 u20 20) u107 107),Z267,Z267⟩,⟨Z1174,(R Z5306 u112 112),Z1174,Z1174⟩,⟨(R u39 Z1999 39),Z6260,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z3260,(R (R Z7464 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨(R Z405 u80 80),(R (R (R Z4660 u56 56) u106 106) u120 120),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1391,(R (R Z5527 u87 87) u112 112),Z1391,Z1391⟩,⟨(R u45 Z2385 45),Z6430,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3527⟩,⟨⟨Z724,(R (R Z4884 u106 106) u112 112),Z724,Z724⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R (R Z5849 u56 56) u106 106) u120 120),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2590 49),Z6600,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4094 u76 76) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),Z5129,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1860 100),Z6124,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u124 Z3032 124),(R (R Z7305 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z291,(R (R Z4354 u56 56) u120 120),Z291,Z291⟩,⟨(R u29 Z1255 29),(R (R (R Z5348 u20 20) u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,(R (R Z6308 u16 16) u80 80),Z2156,Z2156⟩,⟨Z3326,Z7587,Z3326,Z3326⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4737 u76 76) u87 87),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1419,(R (R (R Z5583 u56 56) u87 87) u120 120),Z1419,Z1419⟩,⟨(R u49 Z2490 49),Z6470,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3574⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4928 u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1566 29),Z5964,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R (R Z2651 u20 20) u36 36) u56 56),Z6664,(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R (R Z2651 u20 20) u36 36) u56 56)⟩,Z3769⟩⟩,⟨⟨⟨Z139,Z4156,Z139,Z139⟩,⟨Z1124,(R Z5193 u20 20),Z1124,Z1124⟩,⟨Z1936,Z6162,Z1936,Z1936⟩,⟨(R u124 (R u108 Z3092 108) 124),(R (R Z7414 u16 16) u80 80),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z331,Z4426,Z331,Z331⟩,⟨Z1323,(R (R (R (R Z5404 u20 20) u56 56) u107 107) u120 120),Z1323,Z1323⟩,⟨(R u45 Z2302 45),(R (R Z6338 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3375,Z7808,Z3375,Z3375⟩⟩,⟨⟨(R (R Z561 u76 76) u107 107),(R (R Z4780 u56 56) u120 120),(R (R Z561 u76 76) u107 107),(R (R Z561 u76 76) u107 107)⟩,⟨(R u29 Z1470 29),(R Z5646 u112 112),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2519 113),Z6512,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3618⟩,⟨⟨Z930,(R Z4965 u76 76),Z930,Z930⟩,⟨(R Z1631 u16 16),Z6012,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u62 Z2751 62),(R (R Z6779 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3854,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z936,(R (R (R Z4973 u76 76) u87 87) u107 107),Z936,Z936⟩,⟨Z1650,Z6028,Z1650,Z1650⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z6932 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z163 u36 36),(R (R Z4176 u56 56) u120 120),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1134,(R (R Z5203 u20 20) u112 112),Z1134,Z1134⟩,⟨Z1948,Z6184,Z1948,Z1948⟩,⟨(R u124 (R u108 Z3097 108) 124),(R (R Z7422 u16 16) u80 80),(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨(R (R Z351 u87 87) u103 103),(R Z4451 u112 112),(R (R Z351 u87 87) u103 103),(R (R Z351 u87 87) u103 103)⟩,⟨Z1341,(R Z5422 u87 87),Z1341,Z1341⟩,⟨(R u109 Z2313 109),(R (R Z6346 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3399⟩,⟨⟨Z568,(R (R Z4794 u20 20) u112 112),Z568,Z568⟩,⟨(R u29 Z1477 29),(R (R Z5659 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2525 49),Z6528,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z988 u87 87),(R (R (R Z5042 u76 76) u107 107) u112 112),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1712,Z6062,Z1712,Z1712⟩,⟨Z2893,(R (R Z7038 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z221 65),(R Z4254 u20 20),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1155,Z5259,Z1155,Z1155⟩,⟨(R u39 Z1980 39),Z6228,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z3229,(R (R Z7444 u16 16) u80 80),Z3229,Z3229⟩⟩,⟨⟨Z382,Z4551,Z382,Z382⟩,⟨Z1368,(R Z5475 u107 107),Z1368,Z1368⟩,⟨(R u45 Z2333 45),Z6402,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3467⟩,⟨⟨Z671,(R Z4833 u112 112),Z671,Z671⟩,⟨(R u93 Z1498 93),(R (R (R Z5739 u56 56) u107 107) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2557 113),Z6570,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4034 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1031,Z5093,Z1031,Z1031⟩,⟨(R u100 Z1847 100),Z6100,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u124 Z2987 124),(R (R Z7188 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z276,(R Z4313 u87 87),Z276,Z276⟩,⟨Z1215,(R (R (R Z5323 u20 20) u56 56) u120 120),Z1215,Z1215⟩,⟨(R u39 Z2034 39),Z6276,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u62 Z3268 62),(R (R Z7479 u16 16) u80 80),(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4680 u56 56) u107 107) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1403,(R (R Z5537 u87 87) u112 112),Z1403,Z1403⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6440,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3538⟩,⟨⟨Z750,(R (R Z4900 u56 56) u120 120),Z750,Z750⟩,⟨(R u93 Z1531 93),Z5886,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2605 113),Z6616,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3741⟩⟩,⟨⟨⟨Z113,(R (R (R Z4108 u56 56) u76 76) u120 120),Z113,Z113⟩,⟨Z1106,(R Z5141 u106 106),Z1106,Z1106⟩,⟨(R u100 Z1867 100),Z6134,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u124 Z3079 124),Z7352,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z296,(R Z4374 u87 87),Z296,Z296⟩,⟨(R u93 Z1286 93),(R (R Z5367 u20 20) u107 107),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2204,(R (R Z6314 u16 16) u80 80),Z2204,Z2204⟩,⟨Z3337,Z7663,Z3337,Z3337⟩⟩,⟨⟨Z512,(R Z4750 u76 76),Z512,Z512⟩,⟨Z1441,Z5599,Z1441,Z1441⟩,⟨(R u113 Z2506 113),Z6480,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3585⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4946 u20 20) u76 76) u107 107),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1582 93),Z5980,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u124 (R u100 Z2674 100) 124),Z6676,(R u124 (R u100 Z2674 100) 124),(R u124 (R u100 Z2674 100) 124)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z957 u20 20),(R Z4993 u76 76),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1656 u80 80),Z6036,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2785 u126 126),(R (R Z6941 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z4196,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1140,(R (R Z5218 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1963,Z6196,Z1963,Z1963⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7428 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z356,Z4466,Z356,Z356⟩,⟨Z1350,Z5432,Z1350,Z1350⟩,⟨(R u109 Z2318 109),Z6362,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3437⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4804,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1486 93),(R (R (R Z5689 u56 56) u106 106) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2529 49),Z6538,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3958 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1019,(R (R (R Z5053 u56 56) u76 76) u120 120),Z1019,Z1019⟩,⟨(R Z1736 u36 36),Z6070,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2927 113),Z7063,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z247,(R Z4264 u20 20),Z247,Z247⟩,⟨Z1165,(R Z5279 u107 107),Z1165,Z1165⟩,⟨(R u39 Z1987 39),Z6244,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z3235 u61 61),(R (R Z7455 u16 16) u80 80),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z389,(R Z4604 u112 112),Z389,Z389⟩,⟨Z1375,(R (R (R Z5495 u56 56) u107 107) u120 120),Z1375,Z1375⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6412,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3493⟩,⟨⟨Z696,(R Z4844 u112 112),Z696,Z696⟩,⟨(R u29 Z1502 29),(R (R Z5796 u106 106) u107 107),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2577 49),Z6584,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4060 u20 20) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1038,(R Z5104 u87 87),Z1038,Z1038⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6106,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z3016,(R (R Z7200 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨Z284,Z4319,Z284,Z284⟩,⟨Z1239,(R (R Z5331 u20 20) u87 87),Z1239,Z1239⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R Z6294 u16 16) u80 80),(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R (R (R Z3314 u112 112) u120 120) u126 126),(R (R Z7484 u16 16) u80 80),(R (R (R Z3314 u112 112) u120 120) u126 126),(R (R (R Z3314 u112 112) u120 120) u126 126)⟩⟩,⟨⟨Z471,(R (R (R Z4696 u56 56) u112 112) u120 120),Z471,Z471⟩,⟨Z1409,(R (R (R Z5567 u87 87) u106 106) u112 112),Z1409,Z1409⟩,⟨(R (R (R Z2433 u103 103) u107 107) u112 112),Z6452,(R (R (R Z2433 u103 103) u107 107) u112 112),(R (R (R Z2433 u103 103) u107 107) u112 112)⟩,Z3545⟩,⟨⟨(R Z772 u80 80),(R Z4912 u76 76),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1553,Z5930,Z1553,Z1553⟩,⟨(R u113 Z2615 113),Z6624,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4130,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1113,(R (R Z5161 u56 56) u120 120),Z1113,Z1113⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6146,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u124 Z3085 124),(R (R Z7403 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z300,(R (R Z4402 u87 87) u112 112),Z300,Z300⟩,⟨Z1309,(R (R Z5383 u20 20) u106 106),Z1309,Z1309⟩,⟨(R Z2211 u44 44),(R (R Z6326 u16 16) u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3352,Z7722,Z3352,Z3352⟩⟩,⟨⟨Z524,(R Z4754 u87 87),Z524,Z524⟩,⟨(R u124 Z1448 124),(R Z5619 u107 107),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u113 Z2511 113),Z6489,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3595⟩,⟨⟨(R Z907 u20 20),(R (R Z4952 u76 76) u87 87),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1595 93),Z5990,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2708 113),Z6694,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,(R (R Z5006 u76 76) u107 107),Z970,Z970⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6044 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u39 Z2803 39),Z6963,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z179,Z4211,Z179,Z179⟩,⟨Z1145,(R (R (R Z5231 u56 56) u87 87) u120 120),Z1145,Z1145⟩,⟨Z1970,Z6204,Z1970,Z1970⟩,⟨(R u62 Z3176 62),(R (R Z7433 u16 16) u80 80),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z363,(R Z4494 u112 112),Z363,Z363⟩,⟨Z1356,(R (R Z5439 u56 56) u120 120),Z1356,Z1356⟩,⟨(R u109 Z2324 109),Z6378,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3455⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4813 u87 87),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1490 93),(R Z5701 u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2549 113),Z6552,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3992,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R (R Z5074 u20 20) u87 87),Z1023,Z1023⟩,⟨Z1765,Z6082,Z1765,Z1765⟩,⟨Z2942,(R (R Z7073 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z262,(R (R Z4286 u20 20) u106 106),Z262,Z262⟩,⟨Z1171,(R (R (R Z5299 u56 56) u107 107) u120 120),Z1171,Z1171⟩,⟨(R u39 Z1995 39),Z6254,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨Z3257,(R (R Z7460 u16 16) u80 80),Z3257,Z3257⟩⟩,⟨⟨Z402,(R (R Z4650 u106 106) u107 107),Z402,Z402⟩,⟨Z1383,(R (R Z5516 u87 87) u112 112),Z1383,Z1383⟩,⟨Z2382,Z6420,Z2382,Z2382⟩,Z3500⟩,⟨⟨(R Z720 u80 80),(R (R Z4855 u56 56) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z5842 u106 106) u107 107),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2587 49),Z6592,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4070 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1042,(R Z5122 u112 112),Z1042,Z1042⟩,⟨(R u100 Z1857 100),Z6118,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z3023 u60 60),(R (R Z7298 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z288,(R Z4350 u112 112),Z288,Z288⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R Z5339 u20 20) u87 87),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2144,(R (R Z6301 u16 16) u80 80),Z2144,Z2144⟩,⟨Z3320,Z7500,Z3320,Z3320⟩⟩,⟨⟨Z491,(R (R Z4720 u56 56) u120 120),Z491,Z491⟩,⟨Z1413,(R (R Z5576 u87 87) u107 107),Z1413,Z1413⟩,⟨(R Z2459 u16 16),Z6460,(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3566⟩,⟨⟨Z830,(R Z4922 u76 76),Z830,Z830⟩,⟨(R u29 Z1557 29),Z5954,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2628,Z6658,Z2628,Z2628⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4137,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1119,(R (R (R Z5183 u56 56) u112 112) u120 120),Z1119,Z1119⟩,⟨Z1930,Z6154,Z1930,Z1930⟩,⟨(R u124 Z3089 124),(R (R Z7410 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u39 Z320 39),(R (R (R Z4408 u56 56) u87 87) u120 120),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1318,(R Z5389 u20 20),Z1318,Z1318⟩,⟨(R u45 Z2298 45),(R (R Z6332 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3366,Z7771,Z3366,Z3366⟩⟩,⟨⟨Z555,Z4771,Z555,Z555⟩,⟨(R u124 Z1457 124),(R (R (R Z5639 u56 56) u107 107) u120 120),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u113 Z2516 113),Z6500,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3615⟩,⟨⟨Z924,(R (R Z4960 u76 76) u107 107),Z924,Z924⟩,⟨Z1628,Z6000,Z1628,Z1628⟩,⟨Z2734,Z6708,Z2734,Z2734⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z983 u87 87),(R (R (R Z5025 u56 56) u76 76) u120 120),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6054,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2836 u87 87) u103 103) u120 120),Z7001,(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z2836 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z4238 u56 56) u120 120),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1151,(R Z5242 u112 112),Z1151,Z1151⟩,⟨Z1974,Z6218,Z1974,Z1974⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7440 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z372,Z4510,Z372,Z372⟩,⟨Z1360,Z5453,Z1360,Z1360⟩,⟨Z2329,Z6386,Z2329,Z2329⟩,Z3462⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4821 u87 87) u112 112),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1494 93),(R (R Z5721 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2553 113),Z6560,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4016,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1027,(R (R Z5083 u20 20) u112 112),Z1027,Z1027⟩,⟨(R Z1789 u36 36),Z6090,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u62 Z2964 62),(R (R Z7079 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z268,(R (R (R Z4297 u20 20) u56 56) u120 120),Z268,Z268⟩,⟨Z1201,(R (R Z5309 u56 56) u120 120),Z1201,Z1201⟩,⟨(R u39 Z2001 39),Z6262,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z3261,(R (R Z7465 u16 16) u80 80),Z3261,Z3261⟩⟩,⟨⟨Z429,(R Z4671 u106 106),Z429,Z429⟩,⟨Z1394,(R (R (R Z5528 u56 56) u87 87) u120 120),Z1394,Z1394⟩,⟨(R u45 Z2386 45),Z6432,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3528⟩,⟨⟨(R Z745 u16 16),(R (R (R Z4885 u56 56) u106 106) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R (R (R Z5853 u56 56) u107 107) u112 112) u120 120),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2591 49),Z6606,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4102 u76 76) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1091 u87 87),(R Z5133 u112 112),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z6126,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u124 Z3034 124),(R (R Z7306 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z292,(R (R Z4356 u56 56) u120 120),Z292,Z292⟩,⟨(R u29 Z1266 29),(R Z5354 u20 20),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2157 u44 44),(R (R Z6309 u16 16) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3328,Z7607,Z3328,Z3328⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4739 u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1425,Z5589,Z1425,Z1425⟩,⟨(R u49 Z2494 49),Z6472,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3575⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4933 u56 56) u76 76) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1567 29),Z5968,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),Z6666,(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩,Z3771⟩⟩,⟨⟨⟨Z141,(R Z4162 u106 106),Z141,Z141⟩,⟨Z1127,(R (R Z5194 u20 20) u87 87),Z1127,Z1127⟩,⟨Z1937,Z6164,Z1937,Z1937⟩,⟨(R u124 Z3093 124),(R (R Z7415 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z347 u87 87),Z4427,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1327,(R (R (R (R Z5408 u20 20) u56 56) u112 112) u120 120),Z1327,Z1327⟩,⟨(R u45 Z2305 45),(R (R Z6340 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3382,Z7809,Z3382,Z3382⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z4784 u20 20),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R u29 Z1471 29),(R (R Z5649 u56 56) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2521 113),Z6516,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3619⟩,⟨⟨Z931,(R (R Z4967 u76 76) u87 87),Z931,Z931⟩,⟨(R Z1632 u16 16),Z6014,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u62 Z2752 62),(R (R Z6783 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩,Z3843⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28311 ok28311)
