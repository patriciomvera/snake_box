import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s29213 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3482023) (lf 548875) (lf 548875)) (node (lf 1044936280432255140) (lf 918833290231250996) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1630279) (lf 7822284277342989189172) (lf 1630279) (lf 1630279)) (node (lf 8389501005) (lf 1071984262045827080) (lf 8389501005) (lf 8389501005))) (node (node (lf 10537246859) (lf 963856087936163868) (lf 10537246859) (lf 10537246859)) (node (lf 11879702701) (lf 7822203199355556839452) (lf 11879702701) (lf 11879702701)) (node (lf 14430134419) (lf 138001057775624) (lf 14430134419) (lf 14430134419)) (node (lf 139104664330421) (lf 114362363183136) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6641530511650192507012) (lf 963869287243235380) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653868811560468630) (lf 9298023791147809767454) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827019) (lf 91269867700262) (lf 1827019) (lf 1827019)) (node (lf 8389402689) (lf 8707908134668730171440) (lf 8389402689) (lf 8389402689))) (node (node (lf 999886538786652302) (lf 1135030262339436640) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559213) (lf 8264925065921484406828) (lf 12953559213) (lf 12953559213)) (node (lf 942187) (lf 1062977065811017832) (lf 942187) (lf 942187)) (node (lf 3359031) (lf 1099009158747635800) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (node (lf 59926672416805) (lf 1135012669415194688) (lf 59926672416805) (lf 59926672416805)) (node (lf 5973254153) (lf 9298023804341949300790) (lf 5973254153) (lf 5973254153)) (node (lf 1135037413527748780) (lf 8781713106670514438158) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 2080497675) (lf 878307491057238046) (lf 2080497675) (lf 2080497675)) (node (lf 12148170899) (lf 9371810766343270563868) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 138005219033096) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577650871) (lf 7305703376888051138596) (lf 16577650871) (lf 16577650871))) (node (node (lf 87421443301511) (lf 1135007172595253302) (lf 87421443301511) (lf 87421443301511)) (node (lf 106115288703129) (lf 918828893258481708) (lf 106115288703129) (lf 106115288703129)) (node (lf 6241820701) (lf 1130531061630828592) (lf 6241820701) (lf 6241820701)) (node (lf 3293449) (lf 8781695115361749106744) (lf 3293449) (lf 3293449))) (node (node (lf 1466531) (lf 864776900563173404) (lf 1466531) (lf 1466531)) (node (lf 4228309023) (lf 9298023798844391161900) (lf 4228309023) (lf 4228309023)) (node (lf 1876069) (lf 891795194289242120) (lf 1876069) (lf 1876069)) (lf 3408193))) (node (node (node (lf 1105927) (lf 98966986489908) (lf 1105927) (lf 1105927)) (node (lf 8707655931444491223180) (lf 1144052854018785404) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939107644646129676) (lf 9298122889031309770816) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449976881) (lf 891795194289324054) (lf 7449976881) (lf 7449976881))) (node (node (lf 11812323468) (lf 123156577935456) (lf 11812323468) (lf 11812323468)) (node (lf 134702322573461) (lf 810740302507048990) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215151126) (lf 1044920335231418382) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16376463544) (lf 1098992669294493732) (lf 16376463544) (lf 16376463544))) (node (node (lf 7896026205551422750854) (lf 1135012670153392192) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 417819) (lf 1144013272673927220) (lf 417819) (lf 417819)) (node (lf 6510338135) (lf 107760394633284) (lf 6510338135) (lf 6510338135)) (node (lf 3440927) (lf 8707908145663846449220) (lf 3440927) (lf 3440927))) (node (node (lf 8412490009117514285188) (lf 1134993977717522462) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592289) (lf 8264952088618760306734) (lf 4362592289) (lf 4362592289)) (node (lf 15369543845) (lf 882802288551657480) (lf 15369543845) (lf 15369543845)) (lf 3539279))) (node (node (node (lf 1006739467) (lf 138548666662979) (lf 1006739467) (lf 1006739467)) (node (lf 97318524510351) (lf 963862689703706652) (lf 97318524510351) (lf 97318524510351)) (node (lf 1504253957554880526) (lf 9298167936022699835476) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 68727329169461) (lf 1071939182068957206) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 29139004465171) (lf 1135001675037114412) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424633159703) (lf 8264925058224903012382) (lf 65424633159703) (lf 65424633159703)) (node (lf 778333) (lf 101163324604448) (lf 778333) (lf 778333)) (node (lf 2089087) (lf 8707691961886615994416) (lf 2089087) (lf 2089087))) (node (node (lf 85835946946058649289785356) (lf 963886881576763476) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1400987) (lf 1144026466813460556) (lf 1400987) (lf 1400987)) (node (lf 1144037465621446814) (lf 1071965573368102982) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3440941) (lf 8781695123058330501190) (lf 3440941) (lf 3440941))) (node (node (lf 8486322024707362447522) (lf 954857689203769388) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 680003) (lf 8265060175009817395246) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 1098986069003108360) (lf 16577781927) (lf 16577781927)) (lf 3473755)))) (node (node (node (node (lf 1204357) (lf 3277173) (lf 1204357) (lf 1204357)) (node (lf 7181033515) (lf 1135006072345428020) (lf 7181033515) (lf 7181033515)) (node (lf 126458200121538) (lf 9371810779537410097204) (lf 126458200121538) (lf 126458200121538)) (node (lf 110016824868412175078228012) (lf 1099009158747635720) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10537246853) (lf 1134996726765027356) (lf 10537246853) (lf 10537246853)) (node (lf 106114751766697) (lf 9371729701549977747484) (lf 106114751766697) (lf 106114751766697)) (node (lf 64327403610195) (lf 138001997414408) (lf 64327403610195) (lf 64327403610195)) (node (lf 69826975162455) (lf 108857557303328) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 7822230220957683957892) (lf 1008913530995081268) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 171528109367350) (lf 9371864810638310735902) (lf 171528109367350) (lf 171528109367350)) (node (lf 2056403) (lf 1062940781927301158) (lf 2056403) (lf 2056403)) (node (lf 3195139) (lf 8781713125362212110384) (lf 3195139) (lf 3195139))) (node (node (lf 35736342749213) (lf 1144037461594194016) (lf 35736342749213) (lf 35736342749213)) (node (lf 12685058205) (lf 7084360466799689891884) (lf 12685058205) (lf 12685058205)) (node (lf 1990885) (lf 1130537662458789992) (lf 1990885) (lf 1990885)) (node (lf 3178809) (lf 9076897092324469669996) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4630585349) (lf 3359103) (lf 4630585349) (lf 4630585349)) (node (lf 90673421184014633310388236) (lf 1008918476918358092) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 876619) (lf 9298167919530025418806) (lf 876619) (lf 876619)) (node (lf 8523735087) (lf 1071938082556870676) (lf 8523735087) (lf 8523735087))) (node (node (lf 3154370575) (lf 963857187447791646) (lf 3154370575) (lf 3154370575)) (node (lf 8929043885775664726162) (lf 9371864809538799108124) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269653364884) (lf 792718755963994124) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310323383) (lf 9076590807967389319204) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118207768879239) (lf 918839882200670272) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416622745) (lf 1135001675372658732) (lf 12416622745) (lf 12416622745)) (node (lf 15101305045) (lf 882806690289319992) (lf 15101305045) (lf 15101305045)) (node (lf 3424531) (lf 8560181070686570725444) (lf 3424531) (lf 3424531))) (node (node (lf 10773348923200854310916) (lf 1008892088639291420) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8523341855) (lf 9298077842039919706156) (lf 8523341855) (lf 8523341855)) (node (lf 7852564549) (lf 5905842184) (lf 7852564549) (lf 7852564549)) (lf 3293509))) (node (node (node (lf 4764803079) (lf 105563317362752) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 6641539521041959993372) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 9372081002112122585152) (lf 130306155323589) (lf 130306155323589)) (node (lf 893033) (lf 1107967979624333334) (lf 893033) (lf 893033))) (node (node (lf 13960085644) (lf 783720904101576748) (lf 13960085644) (lf 13960085644)) (node (lf 134702322458773) (lf 954855490583167006) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068487) (lf 81372115107860) (lf 135804653068487) (lf 135804653068487)) (node (lf 2089211) (lf 9076861023945032040484) (lf 2089211) (lf 2089211))) (node (node (lf 101165338640532) (lf 1144019866924638272) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564861) (lf 1008906383364194358) (lf 1564861) (lf 1564861)) (node (lf 778327) (lf 1062957274601717828) (lf 778327) (lf 778327)) (node (lf 3244321) (lf 9076861041537218084932) (lf 3244321) (lf 3244321))) (node (node (lf 30239724199943) (lf 100066833662006) (lf 30239724199943) (lf 30239724199943)) (node (lf 96716463925156082222497824) (lf 7527091332868290822190) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7449927719) (lf 1071953475719790600) (lf 7449927719) (lf 7449927719)) (lf 3473749))) (node (node (node (lf 11476787339) (lf 734173611149213724) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 6420241642551826022428) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920488879004368910) (lf 9371954913417183887446) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 13724936101521842143284) (lf 1071946878649925664) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 99516071190675) (lf 918829986596020270) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957911) (lf 7084360459103108497438) (lf 101717107957911) (lf 101717107957911)) (node (lf 761883) (lf 129752774836256) (lf 761883) (lf 761883)) (node (lf 1148555360443678910) (lf 8560172052492199690288) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 121506572181645) (lf 1135023662652096579) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548349) (lf 1144030864859971668) (lf 1548349) (lf 1548349)) (node (lf 6510321697) (lf 127557308735592) (lf 6510321697) (lf 6510321697)) (node (lf 3359023) (lf 129756331606104) (lf 3359023) (lf 3359023))) (node (node (lf 97318121824421) (lf 1144008873553674284) (lf 97318121824421) (lf 97318121824421)) (node (lf 1728707) (lf 9298113871936450363438) (lf 1728707) (lf 1728707)) (node (lf 15638241449) (lf 1062958370958917640) (lf 15638241449) (lf 15638241449)) (lf 3375457)))) (node (node (node (node (lf 1204359) (lf 3309943) (lf 1204359) (lf 1204359)) (node (lf 11745452171) (lf 963870386016665654) (lf 11745452171) (lf 11745452171)) (node (lf 1035945575395639430) (lf 8265105214304626065460) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104127590605) (lf 891789697939456012) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13758603405) (lf 774708756708950046) (lf 13758603405) (lf 13758603405)) (node (lf 864788446912544936) (lf 7084369465202851627036) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 64327403610181) (lf 16845045768) (lf 64327403610181) (lf 64327403610181)) (node (lf 17114783987) (lf 129756331606048) (lf 17114783987) (lf 17114783987))) (node (node (lf 47832446984211) (lf 864791194952532022) (lf 47832446984211) (lf 47832446984211)) (node (lf 101717107974297) (lf 8265105202209998159902) (lf 101717107974297) (lf 101717107974297)) (node (lf 9224371956932425629850) (lf 828759096714264624) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3449251) (lf 8707746009480191049784) (lf 3449251) (lf 3449251))) (node (node (lf 1297089473536073758) (lf 1144052852273938499) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 16980091037) (lf 9371756731943835041836) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 1108015261108060268) (lf 1990887) (lf 1990887)) (lf 3359035))) (node (node (node (lf 4630814725) (lf 3473791) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577771) (lf 1008922874964869204) (lf 130304007577771) (lf 130304007577771)) (node (lf 15772246155) (lf 7896125303430559924288) (lf 15772246155) (lf 15772246155)) (node (lf 140203773452463) (lf 8707754996888236507156) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671480967) (lf 1134996726899245086) (lf 10671480967) (lf 10671480967)) (node (lf 31339638464533) (lf 8265105201110486532124) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254355) (lf 1062934733606715404) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577896633) (lf 882795692824231972) (lf 16577896633) (lf 16577896633))) (node (node (lf 100615985488007) (lf 954870336271843392) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416524441) (lf 1135002774884286510) (lf 12416524441) (lf 12416524441)) (node (lf 14832804045) (lf 1130531062167699512) (lf 14832804045) (lf 14832804045)) (node (lf 3375389) (lf 114362363347012) (lf 3375389) (lf 3375389))) (node (node (lf 125905692598437) (lf 774706007527227422) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114341567) (lf 9371900847131911159852) (lf 17114341567) (lf 17114341567)) (node (lf 16443580645) (lf 882795691481792520) (lf 16443580645) (lf 16443580645)) (lf 3457357))) (node (node (node (lf 10134610055) (lf 116559172534356) (lf 10134610055) (lf 10134610055)) (node (lf 25841409253391) (lf 7822131141761518780444) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886822541) (lf 8265105227498765598796) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657385143260479536) (lf 828744800714293270) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 82814444134824463330082835) (lf 878307491996762156) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9002839869819446395028) (lf 1144006674933071902) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951382) (lf 1062934734143586324) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389566573) (lf 891803991590617126) (lf 8389566573) (lf 8389566573))) (node (node (lf 253979) (lf 963882483530252364) (lf 253979) (lf 253979)) (node (lf 2056381) (lf 963875884648546368) (lf 2056381) (lf 2056381)) (node (lf 778271) (lf 114362498113606) (lf 778271) (lf 778271)) (node (lf 3260709) (lf 1062963874557165638) (lf 3260709) (lf 3260709))) (node (node (lf 10847144912192639614982) (lf 123156577845344) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 106115624304824) (lf 7527136368864564609070) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040927463) (lf 1062950674377408520) (lf 16040927463) (lf 16040927463)) (lf 3424599))) (node (node (node (lf 24740957888523) (lf 878297595318222876) (lf 24740957888523) (lf 24740957888523)) (node (lf 8781505959233624260750) (lf 7527046286976412385308) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167571) (lf 85221680726024) (lf 5839167571) (lf 5839167571)) (node (lf 139104664576181) (lf 114361020842016) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 86321931657349) (lf 1135002771931029550) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802102669479) (lf 7084369466302363254814) (lf 135802102669479) (lf 135802102669479)) (node (lf 614427) (lf 882795697320525860) (lf 614427) (lf 614427)) (node (lf 1040509) (lf 8560181059691454447664) (lf 1040509) (lf 1040509))) (node (node (lf 990895282651873420) (lf 1008923970718318659) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8389140541) (lf 1135030262674980960) (lf 8389140541) (lf 8389140541)) (node (lf 123709958095056) (lf 138004279394392) (lf 123709958095056) (lf 123709958095056)) (node (lf 3506479) (lf 1071984268622545000) (lf 3506479) (lf 3506479))) (node (node (lf 101716705222821) (lf 918829991696367662) (lf 101716705222821) (lf 101716705222821)) (node (lf 97926681115943859833552900) (lf 9371909855430677545006) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040960235) (lf 127557308317704) (lf 16040960235) (lf 16040960235)) (lf 3195235)))) (node (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 918839887301017664) (lf 1417261) (lf 1417261)) (node (lf 7047159879) (lf 9371954894725486215220) (lf 7047159879) (lf 7047159879)) (node (lf 1135037413930598604) (lf 8781713105571002810380) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 112711552966797) (lf 810734798842003486) (lf 112711552966797) (lf 112711552966797)) (node (lf 7717953587) (lf 7822284264148849655836) (lf 7717953587) (lf 7717953587)) (node (lf 102762974708232082422267924) (lf 138004547862536) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114783959) (lf 1108015258624950304) (lf 17114783959) (lf 17114783959))) (node (node (lf 10256777044239291965446) (lf 954863182198366262) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 101717107875993) (lf 9371954882630858309662) (lf 101717107875993) (lf 101717107875993)) (node (lf 8389402717) (lf 114361021718576) (lf 8389402717) (lf 8389402717)) (node (lf 3178761) (lf 8707755016679445807160) (lf 3178761) (lf 3178761))) (node (node (lf 417827) (lf 774704908015599644) (lf 417827) (lf 417827)) (node (lf 4362592303) (lf 7527136367765052981292) (lf 4362592303) (lf 4362592303)) (node (lf 1925315) (lf 1062926485121237000) (lf 1925315) (lf 1925315)) (lf 3506491))) (node (node (node (lf 11074183301) (lf 89620667891740) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511117) (lf 1135024764043100246) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124504285601153092) (lf 8265096213702441074752) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139654017663150) (lf 9076861015148939018260) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 11879440525) (lf 94569275613228) (lf 11879440525) (lf 11879440525)) (node (lf 93089501971846011145191444) (lf 9371954881531346681884) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426781003847) (lf 792718756098211854) (lf 65426781003847) (lf 65426781003847)) (node (lf 135256306679992) (lf 891802892078989348) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 7895918115861830975622) (lf 1008911876090232867) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516147) (lf 954862088324022324) (lf 516147) (lf 516147)) (node (lf 14832738461) (lf 891820486613844036) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 1044942872669519940) (lf 3490077) (lf 3490077))) (node (node (lf 125906229502117) (lf 918821195603345438) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819226783) (lf 9298167914032467279916) (lf 12819226783) (lf 12819226783)) (node (lf 15906676933) (lf 1062939679260966920) (lf 15906676933) (lf 15906676933)) (lf 3408207))) (node (node (node (lf 13355901063) (lf 117657945423939) (lf 13355901063) (lf 13355901063)) (node (lf 91277957880799342247591950) (lf 9371657643955939688476) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854107422429315212) (lf 9371954907919625748556) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880275) (lf 8707754997987748134934) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013723795) (lf 963864884029186092) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 8264916051025648255006) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401685) (lf 1130531059885998102) (lf 5973401685) (lf 5973401685)) (node (lf 1139548161054703804) (lf 1071947978161979430) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1269907) (lf 1135019267223158860) (lf 1269907) (lf 1269907)) (node (lf 2056383) (lf 954875282463555660) (lf 2056383) (lf 2056383)) (node (lf 15101321375) (lf 138001997561926) (lf 15101321375) (lf 15101321375)) (node (lf 3309863) (lf 1071965570348023878) (lf 3309863) (lf 3309863))) (node (node (lf 127005875314855) (lf 810742501127651372) (lf 127005875314855) (lf 127005875314855)) (node (lf 1597507) (lf 9298023799943902789678) (lf 1597507) (lf 1597507)) (node (lf 16577847527) (lf 107758045659144) (lf 16577847527) (lf 16577847527)) (lf 3293529))) (node (node (node (lf 42334217805837) (lf 864776894858919964) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362477615) (lf 9297933718055750565916) (lf 4362477615) (lf 4362477615)) (node (lf 14430150867) (lf 137999849668616) (lf 14430150867) (lf 14430150867)) (node (lf 16443547861) (lf 101160975794208) (lf 16443547861) (lf 16443547861))) (node (node (lf 117108257235077) (lf 864790088998453300) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925158) (lf 7527136360068471586846) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810635) (lf 1062939682415673380) (lf 1810635) (lf 1810635)) (node (lf 1040449) (lf 1044931877553242160) (lf 1040449) (lf 1040449))) (node (node (lf 86441664369572614550798358) (lf 1135024766928781398) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4094009373) (lf 7084333445201925619756) (lf 4094009373) (lf 4094009373)) (node (lf 15101296848) (lf 130852286480472) (lf 15101296848) (lf 15101296848)) (node (lf 3424565) (lf 1071984262045827160) (lf 3424565) (lf 3424565))) (node (node (lf 828759099802173604) (lf 1135002773810544686) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 954875284410613892) (lf 7084369478396991160372) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040943787) (lf 130849266401288) (lf 16040943787) (lf 16040943787)) (lf 3285391))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539313) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 954862087250280500) (lf 1400875) (lf 1400875)) (node (lf 712775) (lf 7896071253637961613364) (lf 712775) (lf 712775)) (node (lf 8389500973) (lf 1071986461069115400) (lf 8389500973) (lf 8389500973))) (node (node (lf 11610988683) (lf 1008895937198424092) (lf 11610988683) (lf 11610988683)) (node (lf 106114751783081) (lf 7895990175650529263644) (lf 106114751783081) (lf 106114751783081)) (node (lf 8929188018558074372242) (lf 107762541953032) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298262528114529304756) (lf 107758045659168) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7822122132367603810436) (lf 963869282075697204) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515577) (lf 9371810767442782191646) (lf 1515577) (lf 1515577)) (node (lf 2056415) (lf 137999850078246) (lf 2056415) (lf 2056415)) (node (lf 794689) (lf 8781695110963702595632) (lf 794689) (lf 794689))) (node (node (lf 999903581552459926) (lf 1135030259721961539) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559197) (lf 9297942734051098345516) (lf 12953559197) (lf 12953559197)) (node (lf 106994141370981130044981282) (lf 1130533264412213352) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424567) (lf 8781713156148537688168) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 3473789) (lf 872488965) (lf 872488965)) (node (lf 59926672416781) (lf 1144019868669952064) (lf 59926672416781) (lf 59926672416781)) (node (lf 7046995977) (lf 9371810780636921724982) (lf 7046995977) (lf 7046995977)) (node (lf 1957999) (lf 9076861011850404134926) (lf 1957999) (lf 1957999))) (node (node (lf 3154239499) (lf 918821190502998046) (lf 3154239499) (lf 3154239499)) (node (lf 16308936883) (lf 7822338307344378200092) (lf 16308936883) (lf 16308936883)) (node (lf 134704470204565) (lf 698136016963354636) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310421719) (lf 792723700276658212) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 100615985504407) (lf 1135007169977540662) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953526453) (lf 954857690277511212) (lf 12953526453) (lf 12953526453)) (node (lf 8389369933) (lf 1062946279485440048) (lf 8389369933) (lf 8389369933)) (node (lf 3195149) (lf 9076861034940148318264) (lf 3195149) (lf 3195149))) (node (node (lf 1351717) (lf 918820096091717660) (lf 1351717) (lf 1351717)) (node (lf 8523341879) (lf 9371810775139363586092) (lf 8523341879) (lf 8523341879)) (node (lf 7047258149) (lf 1062931982679457800) (lf 7047258149) (lf 7047258149)) (lf 3440961))) (node (node (node (lf 1006706695) (lf 98966247596084) (lf 1006706695) (lf 1006706695)) (node (lf 8707709976289488486540) (lf 756691609286066204) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249124504285601103884) (lf 9371909865326282195008) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 909417) (lf 1044917583901622294) (lf 909417) (lf 909417))) (node (node (lf 13959807116) (lf 123156577386563) (lf 13959807116) (lf 13959807116)) (node (lf 101716973625493) (lf 819747501761806366) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215052822) (lf 1062934733740933134) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1024123) (lf 1107999868549251108) (lf 1024123) (lf 1024123))) (node (node (lf 101715094462613) (lf 1135012667535679552) (lf 101715094462613) (lf 101715094462613)) (node (lf 1007667) (lf 864791195288076342) (lf 1007667) (lf 1007667)) (node (lf 794719) (lf 138001863344196) (lf 794719) (lf 794719)) (node (lf 3473695) (lf 8781695121958818873412) (lf 3473695) (lf 3473695))) (node (node (lf 8412526037914533249156) (lf 1144001176972279838) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362543153) (lf 9297969756748374245422) (lf 4362543153) (lf 4362543153)) (node (lf 1892455) (lf 891809487940616200) (lf 1892455) (lf 1892455)) (lf 3375445))) (node (node (node (lf 9597722763) (lf 138551552573564) (lf 9597722763) (lf 9597722763)) (node (lf 97318524477583) (lf 1008898685977493532) (lf 97318524477583) (lf 97318524477583)) (node (lf 1504262753647902734) (lf 9371954912317672259668) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 13724936101522781798452) (lf 9076861016248450646038) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 46732801187861) (lf 1144008871808360492) (lf 46732801187861) (lf 46732801187861)) (node (lf 93694038668630720082395158) (lf 9297942726354516951070) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 761939) (lf 107760394469408) (lf 761939) (lf 761939)) (node (lf 8523800687) (lf 8781478938181588418608) (lf 8523800687) (lf 8523800687))) (node (node (lf 85837127663781805736280084) (lf 1008922875703066708) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2056363) (lf 963886879764824148) (lf 2056363) (lf 2056363)) (node (lf 1843297) (lf 1130534361642156102) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 8781713137456840015942) (lf 3457325) (lf 3457325))) (node (node (lf 8486285992611741450374) (lf 963864888458526764) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 9298077843139431333934) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 114362497417224) (lf 15503777959) (lf 15503777959)) (lf 3490139)))) (node (node (node (node (lf 1335429) (lf 3211639) (lf 1335429) (lf 1335429)) (node (lf 11745468587) (lf 1144013271600185396) (lf 11745468587) (lf 11745468587)) (node (lf 117661100425350) (lf 8265060178308352278580) (lf 117661100425350) (lf 117661100425350)) (node (lf 139104127639757) (lf 792710503452639244) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11610988677) (lf 1134992876326379548) (lf 11610988677) (lf 11610988677)) (node (lf 11879686313) (lf 7084360458003596869660) (lf 11879686313) (lf 11879686313)) (node (lf 64327135158341) (lf 13959913480) (lf 64327135158341) (lf 64327135158341)) (node (lf 69826975031351) (lf 1044943972181000224) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7822230220957885309060) (lf 1135006070465912884) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 171528109367348) (lf 8265096195010743402526) (lf 171528109367348) (lf 171528109367348)) (node (lf 1728667) (lf 1130533259983028262) (lf 1728667) (lf 1728667)) (node (lf 3219847) (lf 9076861030542101807152) (lf 3219847) (lf 3219847))) (node (node (lf 53328528793629) (lf 1144037459110920259) (lf 53328528793629) (lf 53328528793629)) (node (lf 16980091061) (lf 7896017206044386557996) (lf 16980091061) (lf 16980091061)) (node (lf 1876163) (lf 1130538761970434152) (lf 1876163) (lf 1876163)) (lf 3211577))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 90673421238059478307651596) (lf 1135019266484961356) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 614411) (lf 9371954895824997842998) (lf 614411) (lf 614411)) (node (lf 909359) (lf 6493992585651732906004) (lf 909359) (lf 909359))) (node (node (lf 9961448981879698046982) (lf 1008895937332641822) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1482805) (lf 8265096193911231774748) (lf 1482805) (lf 1482805)) (node (lf 1098995421161226388) (lf 882790748511567884) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204310192311) (lf 936849888569131044) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118209782161559) (lf 918841539252813888) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288604825) (lf 1144008874627416108) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101305037) (lf 1130512370469748792) (lf 15101305037) (lf 15101305037)) (node (lf 3195157) (lf 8707755023276515573828) (lf 3195157) (lf 3195157))) (node (node (lf 10773348927598900822020) (lf 1134992878205894684) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953575607) (lf 9371864818334892130348) (lf 12953575607) (lf 12953575607)) (node (lf 7852564517) (lf 127550328406024) (lf 7852564517) (lf 7852564517)) (lf 3375437))) (node (node (node (lf 2617434119) (lf 107215269855296) (lf 2617434119) (lf 2617434119)) (node (lf 26941189316623) (lf 6715326497336932417564) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724033677) (lf 8265096220299510841420) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315726385) (lf 6493992586751244533782) (lf 7315726385) (lf 7315726385))) (node (node (lf 1204243) (lf 878297596391964716) (lf 1204243) (lf 1204243)) (node (lf 6936804533563976614036) (lf 963862689837924382) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 792718756500865044) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056435) (lf 882796792335859750) (lf 2056435) (lf 2056435))) (node (node (lf 12349284502) (lf 1144021520621748288) (lf 12349284502) (lf 12349284502)) (node (lf 1548467) (lf 1135007172930797622) (lf 1548467) (lf 1548467)) (node (lf 8523604055) (lf 1130533261996294212) (lf 8523604055) (lf 8523604055)) (node (lf 3178789) (lf 9003083072441500418116) (lf 3178789) (lf 3178789))) (node (node (lf 56628540203047) (lf 112161461567564) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115557171377) (lf 8264961095818015064110) (lf 106115557171377) (lf 106115557171377)) (node (lf 7986798663) (lf 882806686598234120) (lf 7986798663) (lf 7986798663)) (lf 3539285))) (node (node (node (lf 13624270987) (lf 711654507528044572) (lf 13624270987) (lf 13624270987)) (node (lf 7010555477762724118670) (lf 6641602571436743295004) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15101206733) (lf 9372081014206750490710) (lf 15101206733) (lf 15101206733)) (node (lf 16980549875) (lf 91265370996768) (lf 16980549875) (lf 16980549875))) (node (node (lf 117108257235091) (lf 918841538044854318) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802102669491) (lf 8264952079822667284510) (lf 135802102669491) (lf 135802102669491)) (node (lf 778315) (lf 130850138996768) (lf 778315) (lf 778315)) (node (lf 1148555360443547838) (lf 8707746005082144538672) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 846763051944411276) (lf 1144030862041055299) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362575925) (lf 1008923975550238806) (lf 4362575925) (lf 4362575925)) (node (lf 6510288929) (lf 138004280246376) (lf 6510288929) (lf 6510288929)) (node (lf 3408175) (lf 130855843250264) (lf 3408175) (lf 3408175))) (node (node (lf 128104447402149) (lf 810743600639279150) (lf 128104447402149) (lf 128104447402149)) (node (lf 1613893) (lf 9371900848231422787630) (lf 1613893) (lf 1613893)) (node (lf 128108541542568) (lf 1071965570347876360) (lf 128108541542568) (lf 128108541542568)) (lf 3408225)))) (node (node (node (node (lf 1335431) (lf 3342711) (lf 1335431) (lf 1335431)) (node (lf 15772016811) (lf 1008906382290452534) (lf 15772016811) (lf 15772016811)) (node (lf 5973270597) (lf 9298122882434240004148) (lf 5973270597) (lf 5973270597)) (node (lf 139104127590573) (lf 8707754992490189996044) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13758734477) (lf 774706001822973982) (lf 13758734477) (lf 13758734477)) (node (lf 1466419) (lf 8264961085922410414108) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 127553751547912) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880279) (lf 130849266401312) (lf 16577880279) (lf 16577880279))) (node (node (lf 47832447049751) (lf 864791188510081078) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639157) (lf 9298122870339612098590) (lf 12416639157) (lf 12416639157)) (node (lf 1810525) (lf 882802294390292528) (lf 1810525) (lf 1810525)) (node (lf 3482023) (lf 8781532985775163473976) (lf 3482023) (lf 3482023))) (node (node (lf 303139) (lf 1144052856904466556) (lf 303139) (lf 303139)) (node (lf 9298023808193998979228) (lf 7084369473998944649260) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892547) (lf 1130538762238869612) (lf 1892547) (lf 1892547)) (lf 3391803))) (node (node (node (lf 10000375941) (lf 3506559) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125901) (lf 1135023664531472468) (lf 130303739125901) (lf 130303739125901)) (node (lf 1053954476615417994) (lf 8265060184905422045248) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139654017663206) (lf 1044916484390453268) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 11745222791) (lf 1134993975838007326) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864357) (lf 9298122869240100470812) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254343) (lf 1130533258238197772) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577798329) (lf 8707745998485074772004) (lf 16577798329) (lf 16577798329))) (node (node (lf 118208171532423) (lf 963875884313002048) (lf 118208171532423) (lf 118208171532423)) (node (lf 7084382990303170461848) (lf 1144009974139043886) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 16980353237) (lf 1062950677531951160) (lf 16980353237) (lf 16980353237)) (node (lf 3391773) (lf 1044949475913433156) (lf 3391773) (lf 3391773))) (node (node (lf 125906229469349) (lf 810734804546256926) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819292335) (lf 8265105209906579554348) (lf 12819292335) (lf 12819292335)) (node (lf 15638241477) (lf 891802890870751240) (lf 15638241477) (lf 15638241477)) (lf 3490125))) (node (node (node (lf 11208351879) (lf 116558433779779) (lf 11208351879) (lf 11208351879)) (node (lf 61026049777679) (lf 7895918118056491204636) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132676) (lf 9298122895628379537484) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7986913395) (lf 882787996242837526) (lf 7986913395) (lf 7986913395))) (node (node (lf 10134659219) (lf 918828892922937388) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 6420241643651337650206) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108003719927611542) (lf 82471626735638) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 114852565098911132447113276) (lf 8707755006783841157158) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 221203) (lf 1008918477656555596) (lf 221203) (lf 221203)) (node (lf 1564851) (lf 1008911880922333248) (lf 1564851) (lf 1564851)) (node (lf 8523603999) (lf 108857557303323) (lf 8523603999) (lf 8523603999)) (node (lf 3309861) (lf 1071971073811923014) (lf 3309861) (lf 3309861))) (node (node (lf 100617059377319) (lf 138549740634236) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115624304816) (lf 7822284274044454305838) (lf 106115624304816) (lf 106115624304816)) (node (lf 16577798375) (lf 1071957873766367240) (lf 16577798375) (lf 16577798375)) (lf 3473751))) (node (node (node (lf 42333143932939) (lf 819744752848519196) (lf 42333143932939) (lf 42333143932939)) (node (lf 1450033) (lf 7822194192156302082076) (lf 1450033) (lf 1450033)) (node (lf 7718215763) (lf 85222217662472) (lf 7718215763) (lf 7718215763)) (node (lf 16980549861) (lf 1044931877552914464) (lf 16980549861) (lf 16980549861))) (node (node (lf 99516339658901) (lf 1144009971319988270) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669463) (lf 8264961087021922041886) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608356753915930) (lf 114360216412196) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523849825) (lf 8707755012281399296048) (lf 8523849825) (lf 8523849825))) (node (node (lf 8117414155484147122316) (lf 1008923977362178134) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074925) (lf 1144037461929738336) (lf 4094074925) (lf 4094074925)) (node (lf 15101313244) (lf 129752774836312) (lf 15101313244) (lf 15101313244)) (node (lf 3522863) (lf 1071986467645800556) (lf 3522863) (lf 3522863))) (node (node (lf 128104984289445) (lf 954858788715397166) (lf 128104984289445) (lf 128104984289445)) (node (lf 125908377247941) (lf 9298167915131978907694) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906726091) (lf 129756331606024) (lf 15906726091) (lf 15906726091)) (lf 3309923)))) (node (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 954868684320047168) (lf 26941055131661) (lf 26941055131661)) (node (lf 5973270537) (lf 9372080995515052818484) (lf 5973270537) (lf 5973270537)) (node (lf 1135037413930598572) (lf 9076861010750892507148) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7527046286980775231620) (lf 819741998096760862) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3691405331) (lf 7896071240443822080028) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726246480931749908) (lf 130852286480392) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783927) (lf 6494001601647080685604) (lf 17114783927) (lf 17114783927))) (node (node (lf 87421443301523) (lf 1008906383028650038) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416639145) (lf 9372080983420424912926) (lf 12416639145) (lf 12416639145)) (node (lf 6510321693) (lf 96767425839152) (lf 6510321693) (lf 6510321693)) (node (lf 3211529) (lf 114361558040632) (lf 3211529) (lf 3211529))) (node (node (lf 1351843) (lf 783712107270357020) (lf 1351843) (lf 1351843)) (node (lf 4362592287) (lf 7822284272944942678060) (lf 4362592287) (lf 4362592287)) (node (lf 1925283) (lf 81369766199304) (lf 1925283) (lf 1925283)) (lf 3522875))) (node (node (node (lf 13221666949) (lf 85772108062748) (lf 13221666949) (lf 13221666949)) (node (lf 130303739076749) (lf 1144031963297857622) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249052438445024641036) (lf 9298113881832055013440) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139654017630382) (lf 738672804677025814) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 14026924173) (lf 105564391079971) (lf 14026924173) (lf 14026924173)) (node (lf 93091568025198314593337364) (lf 9372080982320913285148) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426781003799) (lf 882790748645785614) (lf 65426781003799) (lf 65426781003799)) (node (lf 16510779576) (lf 8707755005684329529380) (lf 16510779576) (lf 16510779576))) (node (node (lf 7896026205551489900690) (lf 1008911880586788928) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516139) (lf 963869287578779700) (lf 516139) (lf 516139)) (node (lf 16980353181) (lf 1130512371275055172) (lf 16980353181) (lf 16980353181)) (node (lf 3522845) (lf 1062957271447437380) (lf 3522845) (lf 3522845))) (node (node (lf 125905692565637) (lf 954849992622374942) (lf 125905692565637) (lf 125905692565637)) (node (lf 17114325167) (lf 9371954890327439704108) (lf 17114325167) (lf 17114325167)) (node (lf 15906676901) (lf 1071946878649925640) (lf 15906676901) (lf 15906676901)) (lf 3440975))) (node (node (node (lf 13356032135) (lf 123155503644739) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943850287122169870) (lf 774711505353801756) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5033746447) (lf 9372081008709192351820) (lf 5033746447) (lf 5033746447)) (node (lf 16577880243) (lf 9076689879462610255894) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161207443) (lf 1008900885470511148) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508519) (lf 9297933719155262193694) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288983) (lf 1062934734277804054) (lf 6510288983) (lf 6510288983)) (node (lf 1139548161054572732) (lf 9076861025044543668262) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1269899) (lf 1135019264605519939) (lf 1269899) (lf 1269899)) (node (lf 1466539) (lf 963882481718313036) (lf 1466539) (lf 1466539)) (node (lf 17114587351) (lf 1044943975603830854) (lf 17114587351) (lf 17114587351)) (node (lf 3326247) (lf 1098987168514900038) (lf 3326247) (lf 3326247))) (node (node (lf 100617059360903) (lf 819749700382408748) (lf 100617059360903) (lf 100617059360903)) (node (lf 565315) (lf 9371810776238875213870) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 1044942872669356040) (lf 16040911047) (lf 16040911047)) (lf 3359067))) (node (node (node (lf 9887652997285959254020) (lf 918820090991370268) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362477613) (lf 9371720694350722990108) (lf 4362477613) (lf 4362477613)) (node (lf 16309199059) (lf 96767425511432) (lf 16309199059) (lf 16309199059)) (node (lf 16443547829) (lf 1062950674377408544) (lf 16443547829) (lf 16443547829))) (node (node (lf 117110136316053) (lf 918833290969448500) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651925142) (lf 7822284265248361283614) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056413) (lf 792724804284579878) (lf 2056413) (lf 2056413)) (node (lf 8523620417) (lf 1062946276331159600) (lf 8523620417) (lf 8523620417))) (node (node (lf 86441664369572614550798350) (lf 1144031964036055126) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8389107757) (lf 7527055302971760164908) (lf 8389107757) (lf 8389107757)) (node (lf 942181) (lf 130850138996824) (lf 942181) (lf 942181)) (node (lf 3473717) (lf 1071986461069115480) (lf 3473717) (lf 3473717))) (node (node (lf 1044931881915957412) (lf 1144009973065302062) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1026932878448541828) (lf 7896026217641687826484) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9224444023324234301610) (lf 134148203937800) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375473))))) (node (node (node (node (node (lf 1106053) (lf 3178869) (lf 1106053) (lf 1106053)) (node (lf 3154485291) (lf 963869286505037876) (lf 3154485291) (lf 3154485291)) (node (lf 6912925767) (lf 8265006135112823734324) (lf 6912925767) (lf 6912925767)) (node (lf 7315497005) (lf 1099008059235991560) (lf 7315497005) (lf 7315497005))) (node (node (lf 13758472331) (lf 1008892084880957468) (lf 13758472331) (lf 13758472331)) (node (lf 11879702697) (lf 8264925057125391384604) (lf 11879702697) (lf 11879702697)) (node (lf 1744981) (lf 138001863180296) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 1044942872669356064) (lf 2023543) (lf 2023543))) (node (node (lf 7822230220957885309074) (lf 1008905283517022260) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737953558581) (lf 8265060166213724373022) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826971) (lf 1044926383417786406) (lf 1826971) (lf 1826971)) (node (lf 3162371) (lf 9003056039848619868208) (lf 3162371) (lf 3162371))) (node (node (lf 999903581552459918) (lf 1135030264486920288) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 16980123837) (lf 9371729710346070769708) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 1071984265065775208) (lf 1892581) (lf 1892581)) (node (lf 3473719) (lf 9076861061328427384936) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1409359877) (lf 3506557) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 954875281389813836) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047159817) (lf 8265060179407863906358) (lf 7047159817) (lf 7047159817)) (node (lf 909419) (lf 747678904554356756) (lf 909419) (lf 909419))) (node (node (lf 2080497671) (lf 954849988058832926) (lf 2080497671) (lf 2080497671)) (node (lf 12282388627) (lf 8265060165114212745244) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364932) (lf 738675560435449868) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204310421687) (lf 8560081973902582349860) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118208171548823) (lf 1144014369366499382) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716973658265) (lf 963864889532268588) (lf 101716973658265) (lf 101716973658265)) (node (lf 6241755165) (lf 1071953478740197424) (lf 6241755165) (lf 6241755165)) (node (lf 3244301) (lf 936857587298123844) (lf 3244301) (lf 3244301))) (node (node (lf 55528894341157) (lf 954848893110747164) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228243487) (lf 7822338316140471222316) (lf 4228243487) (lf 4228243487)) (node (lf 7852630117) (lf 107756703186952) (lf 7852630117) (lf 7852630117)) (lf 3473729))) (node (node (node (lf 1543577607) (lf 100065759223862) (lf 1543577607) (lf 1543577607)) (node (lf 8707709974640019669132) (lf 6346391615862070296604) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082885) (lf 9298167925027583557696) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449944113) (lf 1062931982679539734) (lf 7449944113) (lf 7449944113))) (node (node (lf 114361021612172) (lf 138549740724348) (lf 114361021612172) (lf 114361021612172)) (node (lf 134702591025317) (lf 864783498035593246) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038389123694614) (lf 1071941932995690510) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1040507) (lf 1062939679261392932) (lf 1040507) (lf 1040507))) (node (node (lf 101165338640532) (lf 1135014321366990912) (lf 101165338640532) (lf 101165338640532)) (node (lf 1007659) (lf 954863187835650102) (lf 1007659) (lf 1007659)) (node (lf 8523620447) (lf 1044942876092203076) (lf 8523620447) (lf 8523620447)) (node (lf 3490079) (lf 8781713136357328388164) (lf 3490079) (lf 3490079))) (node (node (lf 8412526040113556504708) (lf 94569275523116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362543137) (lf 9371756733043346669614) (lf 4362543137) (lf 4362543137)) (node (lf 7047274535) (lf 96762929217544) (lf 7047274535) (lf 7047274535)) (lf 3391829))) (node (node (node (lf 11476770955) (lf 139648916717694) (lf 11476770955) (lf 11476770955)) (node (lf 131403519221927) (lf 1134999475544096796) (lf 131403519221927) (lf 131403519221927)) (node (lf 1504262754990112782) (lf 9372081013107238862932) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 13724936101522781667380) (lf 114360215437344) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 10182981059645553156100) (lf 864786796906020910) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 93696104730989123407855638) (lf 9371729702649489375262) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761931) (lf 108859906113568) (lf 761931) (lf 761931)) (node (lf 115457101795695841518534718) (lf 7305793455477668479024) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 85837127663781805736280076) (lf 1008922871206674499) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2056347) (lf 1008922876038611028) (lf 2056347) (lf 2056347)) (node (lf 6510338081) (lf 1130538759688732742) (lf 6510338081) (lf 6510338081)) (node (lf 3506477) (lf 9076861042636729712710) (lf 3506477) (lf 3506477))) (node (node (lf 8486322021408760414342) (lf 1008900884732313644) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630403) (lf 9371864819434403758126) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 108857557303304) (lf 1908841) (lf 1908841)) (lf 3539291)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 11611234443) (lf 864791194214334518) (lf 11611234443) (lf 11611234443)) (node (lf 126457193447558) (lf 9298077846437966217268) (lf 126457193447558) (lf 126457193447558)) (node (lf 139104127639725) (lf 1071933684510359564) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13758472325) (lf 1144000075715338268) (lf 13758472325) (lf 13758472325)) (node (lf 12953460909) (lf 8264952078723155656732) (lf 12953460909) (lf 12953460909)) (node (lf 46734814781461) (lf 16846028808) (lf 46734814781461) (lf 46734814781461)) (node (lf 13798732086116386390102) (lf 1107994367903711264) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1237015) (lf 1144013272338382900) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 9298113863140357341214) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056395) (lf 1071947981182058534) (lf 2056395) (lf 2056395)) (node (lf 3260675) (lf 7305793459875714990136) (lf 3260675) (lf 3260675))) (node (node (lf 53330676293663) (lf 1144037463741677664) (lf 53330676293663) (lf 53330676293663)) (node (lf 12684992669) (lf 8264952087519248678956) (lf 12684992669) (lf 12684992669)) (node (lf 1876131) (lf 1071986464089030764) (lf 1876131) (lf 1876131)) (lf 3277113))) (node (node (node (lf 2483200005) (lf 3408255) (lf 2483200005) (lf 2483200005)) (node (lf 90673421238059478307602444) (lf 1144026465739718732) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15772262603) (lf 9372080996614564446262) (lf 15772262603) (lf 15772262603)) (node (lf 8523735087) (lf 882786896731209748) (lf 8523735087) (lf 8523735087))) (node (node (lf 10671480971) (lf 1008893184392585246) (lf 10671480971) (lf 10671480971)) (node (lf 31339638579237) (lf 9298113862040845713436) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269653250196) (lf 1044920335097200652) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9372058511608756486326) (lf 7305793448880598712356) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 100615985488019) (lf 954868685058244672) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526441) (lf 864786797241565230) (lf 12953526441) (lf 12953526441)) (node (lf 16980386013) (lf 101165472350264) (lf 16980386013) (lf 16980386013)) (node (lf 3162391) (lf 8781541999571487998020) (lf 3162391) (lf 3162391))) (node (node (lf 99517413531813) (lf 1144000077460652060) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575599) (lf 8265096202707324796972) (lf 12953575599) (lf 12953575599)) (node (lf 6778560549) (lf 130849265942536) (lf 6778560549) (lf 6778560549)) (lf 3391821))) (node (node (node (lf 4764917767) (lf 112160387203139) (lf 4764917767) (lf 4764917767)) (node (lf 61026184060967) (lf 7084261378811794538524) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323533) (lf 9298113888429124780108) (lf 130306155323533) (lf 130306155323533)) (node (lf 892977) (lf 936838892513165334) (lf 892977) (lf 892977))) (node (node (lf 1543675923) (lf 864785697394393132) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 1008898686111711262) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951430) (lf 81372115566612) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056427) (lf 8707745999584586399782) (lf 2056427) (lf 2056427))) (node (node (lf 12349284500) (lf 954875276826345539) (lf 12349284500) (lf 12349284500)) (node (lf 1548459) (lf 918839888374759488) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 1071964473856475204) (lf 6376054815) (lf 6376054815)) (node (lf 3195173) (lf 114362497564742) (lf 3195173) (lf 3195173))) (node (node (lf 10846928735012479320070) (lf 116559508078676) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 869299194305118384) (lf 9297978763947629002798) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7986798631) (lf 891813885987192840) (lf 7986798631) (lf 7986798631)) (lf 3359063))) (node (node (node (lf 7453250302387237781643) (lf 92369916755996) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715651750) (lf 6715389547731715719196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15034097868) (lf 9372081019704308629600) (lf 15034097868) (lf 15034097868)) (node (lf 16443662549) (lf 828759092217905184) (lf 16443662549) (lf 16443662549))) (node (node (lf 99516339626131) (lf 954858784151855150) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802505339063) (lf 9297969747952281223198) (lf 135802505339063) (lf 135802505339063)) (node (lf 680011) (lf 792723704772952100) (lf 680011) (lf 680011)) (node (lf 1148555359906676926) (lf 8781532981377116962864) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 990878240020267148) (lf 1144030866671910996) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575917) (lf 1135024765116842070) (lf 4362575917) (lf 4362575917)) (node (lf 12986944728738600517664) (lf 129756331991148) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3440943) (lf 134154378182744) (lf 3440943) (lf 3440943))) (node (node (lf 128104984289447) (lf 819750799894036526) (lf 128104984289447) (lf 128104984289447)) (node (lf 5704884293) (lf 8265105211006091182126) (lf 5704884293) (lf 5704884293)) (node (lf 1925227) (lf 1098987168514752520) (lf 1925227) (lf 1925227)) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 15771984011) (lf 1135007171857055798) (lf 15771984011) (lf 15771984011)) (node (lf 7047012421) (lf 9371909858729212428340) (lf 7047012421) (lf 7047012421)) (node (lf 130307497500845) (lf 1062963870664851468) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95118293049477) (lf 878296495940796446) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691421747) (lf 9297978754052024352796) (lf 3691421747) (lf 3691421747)) (node (lf 102762089264516544363790356) (lf 138004279394312) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880247) (lf 1062977062656868384) (lf 16577880247) (lf 16577880247))) (node (node (lf 10256632915856606773254) (lf 878307492667850806) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115288719513) (lf 9371909846634584522782) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321749) (lf 1130511270421233712) (lf 6510321749) (lf 6510321749)) (node (lf 3514795) (lf 9002893914660080746552) (lf 3514795) (lf 3514795))) (node (node (lf 319523) (lf 711654513232298012) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 8264961094718503436332) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 882782497342062600) (lf 1892515) (lf 1892515)) (lf 3440955))) (node (node (node (lf 11074117765) (lf 3539327) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 1144030863786229844) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 9298077853035035983936) (lf 1679437) (lf 1679437)) (node (lf 1144045712696983726) (lf 1062930883168370708) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11745353871) (lf 1144003926154002462) (lf 11745353871) (lf 11745353871)) (node (lf 64325255864341) (lf 9371909845535072895004) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106488855) (lf 1071941932861472780) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443580601) (lf 8781532974780047196196) (lf 16443580601) (lf 16443580601))) (node (node (lf 118209782210711) (lf 963875879145463872) (lf 118209782210711) (lf 118209782210711)) (node (lf 499755) (lf 819754099502661684) (lf 499755) (lf 499755)) (node (lf 14832803997) (lf 1071957874639224888) (lf 14832803997) (lf 14832803997)) (node (lf 3440925) (lf 1062963874422947908) (lf 3440925) (lf 3440925))) (node (node (lf 125905424130181) (lf 819742003801014302) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819292319) (lf 9298122878036193493036) (lf 12819292319) (lf 12819292319)) (node (lf 15638241445) (lf 114360215437320) (lf 15638241445) (lf 15638241445)) (lf 3539277))) (node (node (node (lf 13355835527) (lf 116561320018004) (lf 13355835527) (lf 13355835527)) (node (lf 91276186993368266130636814) (lf 8264852999531353325596) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8117504253868195217548) (lf 9371909871923351961676) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577896691) (lf 8707745990788493377558) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 918841537910636588) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 7084324430306089467934) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553853078) (lf 882787998591647766) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664527069) (lf 114360350081062) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1286299) (lf 1008918473160097859) (lf 1286299) (lf 1286299)) (node (lf 1564843) (lf 1135012670488936512) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 108862053744710) (lf 15101321431) (lf 15101321431)) (node (lf 3162407) (lf 1044943972181147718) (lf 3162407) (lf 3162407))) (node (node (lf 96218610196615) (lf 139649252262014) (lf 96218610196615) (lf 96218610196615)) (node (lf 106115624272048) (lf 7896071250339426730030) (lf 106115624272048) (lf 106115624272048)) (node (lf 15638257863) (lf 891820483057057800) (lf 15638257863) (lf 15638257863)) (lf 3490135))) (node (node (node (lf 24740957888517) (lf 819740898585133084) (lf 24740957888517) (lf 24740957888517)) (node (lf 35737416622125) (lf 7895981168451274506268) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704933395) (lf 90170355646472) (lf 5704933395) (lf 5704933395)) (node (lf 16980549845) (lf 1062946276330831904) (lf 16980549845) (lf 16980549845))) (node (node (lf 117108525703317) (lf 819754099167117364) (lf 117108525703317) (lf 117108525703317)) (node (lf 135801968418967) (lf 9297978755151535980574) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827037) (lf 138002669273124) (lf 1827037) (lf 1827037)) (node (lf 8523849793) (lf 8781541988576371720240) (lf 8523849793) (lf 8523849793))) (node (node (lf 1302559) (lf 1135024764781297750) (lf 1302559) (lf 1302559)) (node (lf 4094074909) (lf 1144052855092527228) (lf 4094074909) (lf 4094074909)) (node (lf 123709958095056) (lf 129750627352664) (lf 123709958095056) (lf 123709958095056)) (node (lf 3375413) (lf 1108015264664830060) (lf 3375413) (lf 3375413))) (node (node (lf 128105521160357) (lf 963865987970154542) (lf 128105521160357) (lf 128105521160357)) (node (lf 117111747289221) (lf 9371954891426951331886) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906726059) (lf 127550328864776) (lf 15906726059) (lf 15906726059)) (lf 3342691)))) (node (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 963875883574804544) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047012361) (lf 7527136373262611120182) (lf 7047012361) (lf 7047012361)) (node (lf 1067481769849749676) (lf 78071231414286) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1171471) (lf 864780749256523806) (lf 1171471) (lf 1171471)) (node (lf 7717969971) (lf 8265006121918684200988) (lf 7717969971) (lf 7717969971)) (node (lf 102762974726248130400518164) (lf 138004682096648) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577781975) (lf 936839992964333604) (lf 16577781975) (lf 16577781975))) (node (node (lf 100615582834835) (lf 1008906378532118582) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639129) (lf 783720904437121068) (lf 12416639129) (lf 12416639129)) (node (lf 6241820749) (lf 138000521166896) (lf 6241820749) (lf 6241820749)) (node (lf 3227913) (lf 1062950674377670712) (lf 3227913) (lf 3227913))) (node (node (lf 1368227) (lf 810733705034629148) (lf 1368227) (lf 1368227)) (node (lf 8523358271) (lf 7896071249239915102252) (lf 8523358271) (lf 8523358271)) (node (lf 1990819) (lf 82465519747080) (lf 1990819) (lf 1990819)) (lf 3350935))) (node (node (node (lf 13221798021) (lf 86871619690526) (lf 13221798021) (lf 13221798021)) (node (lf 6936768500368374268044) (lf 1135030261601239136) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249124496039062568972) (lf 9371900858127027437632) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449976937) (lf 792716001010778134) (lf 7449976937) (lf 7449976937))) (node (node (lf 14027202703) (lf 105564391891008) (lf 14027202703) (lf 14027202703)) (node (lf 93091568025196665124454420) (lf 774711505488019486) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215151174) (lf 882783600545136654) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135256306679992) (lf 114360215863332) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 7896026202252887867526) (lf 1008911876090257472) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1007679) (lf 1008905283852566580) (lf 1007679) (lf 1007679)) (node (lf 9298167940976408625308) (lf 114362363895876) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3359007) (lf 1071964470836396100) (lf 3359007) (lf 3359007))) (node (node (lf 6641602578041397330052) (lf 963857191877132318) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325151) (lf 9372080991117006307372) (lf 17114325151) (lf 17114325151)) (node (lf 16443547845) (lf 891803990382395400) (lf 16443547845) (lf 16443547845)) (lf 3457359))) (node (node (node (lf 891803995751956615) (lf 123158389784672) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 91277957943850287122137102) (lf 864783497901375516) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449665551) (lf 9298122900026426048596) (lf 7449665551) (lf 7449665551)) (node (lf 9224480056519836713138) (lf 114359276339222) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7748434236364146507923) (lf 1008900880973979692) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508503) (lf 9371720695450234617886) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510288981) (lf 1130534358420930582) (lf 6510288981) (lf 6510288981)) (node (lf 1139548160517701820) (lf 7305739412282139934768) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1286173) (lf 1144026463994478659) (lf 1286173) (lf 1286173)) (node (lf 1466523) (lf 1008918477992099916) (lf 1466523) (lf 1466523)) (node (lf 14967038111) (lf 1130531063107223622) (lf 14967038111) (lf 14967038111)) (node (lf 3375405) (lf 1107994367903858758) (lf 3375405) (lf 3375405))) (node (node (lf 127005875364007) (lf 864785696656195628) (lf 127005875364007) (lf 127005875364007)) (node (lf 581699) (lf 7822338317239982850094) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 1062957271447273480) (lf 16040911015) (lf 16040911015)) (lf 3391835))) (node (node (node (lf 9887797112474035109892) (lf 954848888547205148) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 97318524526761) (lf 6715398554930970476572) (lf 97318524526761) (lf 97318524526761)) (node (lf 14295916691) (lf 138000520839176) (lf 14295916691) (lf 14295916691)) (node (lf 16443416757) (lf 1071957873766367264) (lf 16443416757) (lf 16443416757))) (node (node (lf 99516339626117) (lf 918833285130903604) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076626847213796245654) (lf 7896071241543333707806) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810587) (lf 882796796832153638) (lf 1810587) (lf 1810587)) (node (lf 1024097) (lf 1071953475720118320) (lf 1024097) (lf 1024097))) (node (node (lf 86441664369572064459407374) (lf 1144031961552699459) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8389107741) (lf 7822203208151649861676) (lf 8389107741) (lf 8389107741)) (node (lf 942183) (lf 138004682096728) (lf 942183) (lf 942183)) (node (lf 3506485) (lf 1099008059235991640) (lf 3506485) (lf 3506485))) (node (node (lf 1044936279962468516) (lf 819754098428919860) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1026937276495052932) (lf 8264961099116549947444) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941613) (lf 135247849783304) (lf 1941613) (lf 1941613)) (lf 3408241))))) (node (node (node (node (node (lf 1138821) (lf 3228021) (lf 1138821) (lf 1138821)) (node (lf 3154468875) (lf 1008905282778824756) (lf 3154468875) (lf 3154468875)) (node (lf 5839052807) (lf 9298023803242437673012) (lf 5839052807) (lf 5839052807)) (node (lf 68726792233005) (lf 1108015258624950280) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95118293049483) (lf 1008913529384468508) (lf 95118293049483) (lf 95118293049483)) (node (lf 12953460911) (lf 9297942725255005323292) (lf 12953460911) (lf 12953460911)) (node (lf 48933972369477) (lf 108862053597192) (lf 48933972369477) (lf 48933972369477)) (node (lf 69826975260759) (lf 1071964470836232224) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7822230218758660702340) (lf 1008905279020490804) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 171527639580724) (lf 9298077834343338311710) (lf 171527639580724) (lf 171527639580724)) (node (lf 1728715) (lf 1130531060959739942) (lf 1728715) (lf 1728715)) (node (lf 3187075) (lf 9076843016143592292400) (lf 3187075) (lf 3187075))) (node (node (lf 8191210140077751713934) (lf 1144037459110920227) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058221) (lf 6715425585324827770924) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 1130534363923857512) (lf 1925349) (lf 1925349)) (node (lf 3506487) (lf 9076870070726705397868) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483101701) (lf 3539325) (lf 2483101701) (lf 2483101701)) (node (lf 90673421238059478307651620) (lf 963882480644571212) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 630859) (lf 9298077847537477845046) (lf 630859) (lf 630859)) (node (lf 1040495) (lf 81369766297620) (lf 1040495) (lf 1040495))) (node (node (lf 3154239495) (lf 954870333990141982) (lf 3154239495) (lf 3154239495)) (node (lf 16308953267) (lf 9298077833243826683932) (lf 16308953267) (lf 16308953267)) (node (lf 990909030104334484) (lf 747682759690207244) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204310323415) (lf 9002803831672416895012) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 100615582834823) (lf 918839888039215168) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416622761) (lf 1008900885806055468) (lf 12416622761) (lf 12416622761)) (node (lf 8389369885) (lf 1107982275759226928) (lf 8389369885) (lf 8389369885)) (node (lf 3162383) (lf 891820484265033796) (lf 3162383) (lf 3162383))) (node (node (lf 10773132750418740527108) (lf 963856092365504540) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8523341871) (lf 8265060173910305767468) (lf 8523341871) (lf 8523341871)) (node (lf 7315693605) (lf 108856349032456) (lf 7315693605) (lf 7315693605)) (lf 3547567))) (node (node (node (lf 2617319431) (lf 105564056256576) (lf 2617319431) (lf 2617319431)) (node (lf 8707709976289488437388) (lf 6420178592157042720796) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886871693) (lf 9371954901322555981888) (lf 130305886871693) (lf 130305886871693)) (node (lf 909361) (lf 1071939182068498454) (lf 909361) (lf 909361))) (node (node (lf 13960085646) (lf 139649252352126) (lf 13960085646) (lf 13960085646)) (node (lf 134702591025301) (lf 918826693564137502) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116164807) (lf 1130534357884059662) (lf 135804116164807) (lf 135804116164807)) (node (lf 2072827) (lf 1071946878650351652) (lf 2072827) (lf 2072827))) (node (node (lf 10268885140) (lf 1144019869408149568) (lf 10268885140) (lf 10268885140)) (node (lf 94905178124558540946620442) (lf 963870387090407478) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338079) (lf 1130531062973005892) (lf 6510338079) (lf 6510338079)) (node (lf 3522847) (lf 9003074065242245660740) (lf 3522847) (lf 3522847))) (node (node (lf 1368103) (lf 95668787150894) (lf 1368103) (lf 1368103)) (node (lf 4362477601) (lf 7084369475098456277038) (lf 4362477601) (lf 4362477601)) (node (lf 7986864231) (lf 1044931877552914440) (lf 7986864231) (lf 7986864231)) (lf 3424597))) (node (node (node (lf 13624254603) (lf 139648178307139) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971407) (lf 1144006674798854172) (lf 131403384971407) (lf 131403384971407)) (node (lf 1504262754990080014) (lf 9298167937122211463254) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 13724904574675183108148) (lf 90165859352608) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 86321931657363) (lf 864786790463569966) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730988573316399126) (lf 6715425577628246376478) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1007709) (lf 8255111200) (lf 1007709) (lf 1007709)) (node (lf 1148555360443678942) (lf 882802289893998640) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 85837127663780156267462668) (lf 1008922877850550356) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227824150015983770) (lf 1135023665605214292) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321753) (lf 13959913560) (lf 6510321753) (lf 6510321753)) (node (lf 3522861) (lf 127557308317784) (lf 3522861) (lf 3522861))) (node (node (lf 8486322024707295297670) (lf 1135001674298916908) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 8265096203806836424750) (lf 1663171) (lf 1663171)) (node (lf 15638257833) (lf 1044943972181000200) (lf 15638257833) (lf 15638257833)) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3277175) (lf 1138823) (lf 1138823)) (node (lf 15772000427) (lf 918834389742878774) (lf 15772000427) (lf 15772000427)) (node (lf 1035945575395639430) (lf 7896161325630509187124) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 130307900154029) (lf 8707745985290935238668) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11611119757) (lf 92369916772382) (lf 11611119757) (lf 11611119757)) (node (lf 12953460905) (lf 9297969746852769595420) (lf 12953460905) (lf 12953460905)) (node (lf 64327135158293) (lf 10402594824) (lf 64327135158293) (lf 64327135158293)) (node (lf 13798700558169410289718) (lf 13959364640) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 30238650327059) (lf 1144013269854871604) (lf 30238650327059) (lf 30238650327059)) (node (lf 101717107974313) (lf 9371900839435329765406) (lf 101717107974313) (lf 101717107974313)) (node (lf 1663131) (lf 828759098861748272) (lf 1663131) (lf 1663131)) (node (lf 3293443) (lf 882806687940509752) (lf 3293443) (lf 3293443))) (node (node (lf 53330676293661) (lf 1144052854756982908) (lf 53330676293661) (lf 53330676293661)) (node (lf 16980091053) (lf 9297969755648862617644) (lf 16980091053) (lf 16980091053)) (node (lf 1925351) (lf 1099008061853302892) (lf 1925351) (lf 1925351)) (lf 3326265))) (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 963886878691082324) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980235) (lf 7822338327135587500096) (lf 13758980235) (lf 13758980235)) (node (lf 140203773485231) (lf 891794095985967124) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11745222795) (lf 1008913529518686238) (lf 11745222795) (lf 11745222795)) (node (lf 64324987412517) (lf 9371900838335818137628) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 1130531059214909452) (lf 1761367) (lf 1761367)) (node (lf 16577896681) (lf 936856485638996004) (lf 16577896681) (lf 16577896681))) (node (node (lf 118208171532435) (lf 954868679756505152) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953526425) (lf 1008901985317683246) (lf 12953526425) (lf 12953526425)) (node (lf 15101304989) (lf 138001058037816) (lf 15101304989) (lf 15101304989)) (node (lf 3277079) (lf 9002902928456405270596) (lf 3277079) (lf 3277079))) (node (node (lf 95119098552453) (lf 92369581178910) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575583) (lf 9298113870836938735660) (lf 12953575583) (lf 12953575583)) (node (lf 15906709733) (lf 792723697592205320) (lf 15906709733) (lf 15906709733)) (lf 3440973))) (node (node (node (lf 4765048839) (lf 112163273506892) (lf 4765048839) (lf 4765048839)) (node (lf 61026184060943) (lf 7526983236581629083676) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306960629957) (lf 9371900864724097204300) (lf 130306960629957) (lf 130306960629957)) (node (lf 860209) (lf 7305658333195195957270) (lf 860209) (lf 860209))) (node (node (lf 3422740499) (lf 864785690951942188) (lf 3422740499) (lf 3422740499)) (node (lf 9002857885867424759956) (lf 1134999475678314526) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 999917328870719638) (lf 1130531059751780372) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2072701) (lf 8781532975879558823974) (lf 2072701) (lf 2072701))) (node (node (lf 237595) (lf 963882476215304259) (lf 237595) (lf 237595)) (node (lf 1548443) (lf 954868685393788992) (lf 1548443) (lf 1548443)) (node (lf 1040479) (lf 1130534361507938372) (lf 1040479) (lf 1040479)) (node (lf 3227941) (lf 1044949476047650886) (lf 3227941) (lf 3227941))) (node (node (lf 10847144907794593103878) (lf 117659019706454) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 869299194305118384) (lf 9371765740242601426990) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6912794663) (lf 101160975794184) (lf 6912794663) (lf 6912794663)) (lf 3408215))) (node (node (node (lf 1155085) (lf 878296495806578716) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651726) (lf 7084324429206577840156) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728595) (lf 85221546491912) (lf 1728595) (lf 1728595)) (node (lf 16443662517) (lf 882802288551657504) (lf 16443662517) (lf 16443662517))) (node (node (lf 117108525670547) (lf 1008901980485607470) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107859607) (lf 9371756724247253647390) (lf 101717107859607) (lf 101717107859607)) (node (lf 1007691) (lf 1130500274499485732) (lf 1007691) (lf 1007691)) (node (lf 9408965512754617893054) (lf 891809489148756016) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 990895282651873428) (lf 1008923975214694486) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362575901) (lf 1144031964371599446) (lf 4362575901) (lf 4362575901)) (node (lf 123709958095056) (lf 127553751547992) (lf 123709958095056) (lf 123709958095056)) (node (lf 3457327) (lf 1062977069367787624) (lf 3457327) (lf 3457327))) (node (node (lf 128105521160359) (lf 864786796167823406) (lf 128105521160359) (lf 128105521160359)) (node (lf 55531042086981) (lf 9298122879135705120814) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449976939) (lf 13959364616) (lf 7449976939) (lf 7449976939)) (lf 3162467)))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 8633859947400709554314) (lf 1144014371111813174) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 4765294601) (lf 9298167918430513791028) (lf 4765294601) (lf 4765294601)) (node (lf 139104127393965) (lf 8707908114877520871436) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112710479093893) (lf 810737553727979550) (lf 112710479093893) (lf 112710479093893)) (node (lf 3557187603) (lf 7527136358968959959068) (lf 3557187603) (lf 3557187603)) (node (lf 102762974726248130400632852) (lf 129752774836232) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783975) (lf 1071984262045827104) (lf 17114783975) (lf 17114783975))) (node (node (lf 10256777044238822162438) (lf 918834384642531382) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953526455) (lf 9298167906335885885470) (lf 12953526455) (lf 12953526455)) (node (lf 6510321741) (lf 891809493645049904) (lf 6510321741) (lf 6510321741)) (node (lf 3547567) (lf 891813887195267128) (lf 3547567) (lf 3547567))) (node (node (lf 352291) (lf 92369446961180) (lf 352291) (lf 352291)) (node (lf 4362592311) (lf 9297978762848117375020) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 76971719622664) (lf 1990891) (lf 1990891)) (lf 3473723))) (node (node (node (lf 13221601413) (lf 139651063988259) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577765) (lf 1008923974476496982) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551661581) (lf 9371864829330008408128) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407344877742) (lf 1071938082557329428) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 783713206178758790) (lf 1144001175226966046) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64324987297813) (lf 9298167905236374257692) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254295) (lf 747682759824424974) (lf 65426915254295) (lf 65426915254295)) (node (lf 16510779624) (lf 936857585150640164) (lf 16510779624) (lf 16510779624))) (node (node (lf 6715326495144419672198) (lf 963877535526600768) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499739) (lf 918833291304992820) (lf 499739) (lf 499739)) (node (lf 16980353229) (lf 891820488761327684) (lf 16980353229) (lf 16980353229)) (node (lf 3473693) (lf 1071971073677705284) (lf 3473693) (lf 3473693))) (node (node (lf 99517413499013) (lf 864778000074801182) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325175) (lf 9371909854331165917228) (lf 17114325175) (lf 17114325175)) (node (lf 16443613413) (lf 90165859352584) (lf 16443613413) (lf 16443613413)) (lf 3359055))) (node (node (node (lf 11208417415) (lf 117658684162134) (lf 11208417415) (lf 11208417415)) (node (lf 91277957943850287122169894) (lf 9297870667660967264284) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898132620) (lf 9298167931624653324364) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443662515) (lf 891795195497594902) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161191059) (lf 963864889196724268) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 7527046288075924013086) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 85222218203158) (lf 53332287348821) (lf 53332287348821)) (node (lf 1139548161054703836) (lf 1062940778773020710) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1302683) (lf 1008918479804039244) (lf 1302683) (lf 1302683)) (node (lf 1564827) (lf 1144019869743693888) (lf 1564827) (lf 1564827)) (node (lf 17114603743) (lf 108859906261062) (lf 17114603743) (lf 17114603743)) (node (lf 3260711) (lf 1062958370959065158) (lf 3260711) (lf 3260711))) (node (node (lf 127005338443943) (lf 783720903363379244) (lf 127005338443943) (lf 127005338443943)) (node (lf 106115490054320) (lf 8265006131814288850990) (lf 106115490054320) (lf 106115490054320)) (node (lf 15638257831) (lf 114362363183112) (lf 15638257831) (lf 15638257831)) (lf 3539287))) (node (node (node (lf 42333143932933) (lf 864780749122306076) (lf 42333143932933) (lf 42333143932933)) (node (lf 3288719405) (lf 8264916049926136627228) (lf 3288719405) (lf 3288719405)) (node (lf 5839151123) (lf 91269867290632) (lf 5839151123) (lf 5839151123)) (node (lf 16980549813) (lf 1071953475719790624) (lf 16980549813) (lf 16980549813))) (node (node (lf 99516071190661) (lf 864790095440904244) (lf 99516071190661) (lf 99516071190661)) (node (lf 7010591510958326464662) (lf 9371765731446508404766) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810643) (lf 1044925283906158628) (lf 1810643) (lf 1810643)) (node (lf 1040481) (lf 1071971072335527984) (lf 1040481) (lf 1040481))) (node (node (lf 18144022421519) (lf 1135024762163740739) (lf 18144022421519) (lf 18144022421519)) (node (lf 8389107765) (lf 6715398563727063498796) (lf 8389107765) (lf 8389107765)) (node (lf 15101313232) (lf 138004547862616) (lf 15101313232) (lf 15101313232)) (node (lf 3391797) (lf 1062977062656868440) (lf 3391797) (lf 3391797))) (node (node (lf 128105521225897) (lf 1008901984243941422) (lf 128105521225897) (lf 128105521225897)) (node (lf 1026937276964839618) (lf 9372080992216517935150) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040943819) (lf 129749620555784) (lf 16040943819) (lf 16040943819)) (lf 3244397)))) (node (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 1008911879848591424) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047159877) (lf 8265006136212335362102) (lf 7047159877) (lf 7047159877)) (node (lf 1135037413930401964) (lf 8781532962685419290638) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 25840603750411) (lf 864777994370547742) (lf 25840603750411) (lf 25840603750411)) (node (lf 12282405043) (lf 9298023790048298139676) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 135250333057032) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781943) (lf 7231916400593078714404) (lf 16577781943) (lf 16577781943))) (node (node (lf 118207768879251) (lf 1008913531129298998) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288703145) (lf 819749701456150572) (lf 106115288703145) (lf 106115288703145)) (node (lf 8389369941) (lf 1044931880975925296) (lf 8389369941) (lf 8389369941)) (node (lf 3260681) (lf 1071957873766629432) (lf 3260681) (lf 3260681))) (node (node (lf 1400995) (lf 819740904289386524) (lf 1400995) (lf 1400995)) (node (lf 4228309039) (lf 8265006130714777223212) (lf 4228309039) (lf 4228309039)) (node (lf 8929278100447367282850) (lf 747680004065902600) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375425))) (node (node (node (lf 882795696851353733) (lf 11275624600) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 8707709976289488486564) (lf 1144037460855996512) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124504285601153036) (lf 8265105220901695832128) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 909421) (lf 882787994900365334) (lf 909421) (lf 909421))) (node (node (lf 14027202701) (lf 116559508168788) (lf 14027202701) (lf 14027202701)) (node (lf 93091568025198314593222676) (lf 783718704742776862) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103366625961301253300994070) (lf 85221681332238) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16510681272) (lf 1044949473765949476) (lf 16510681272) (lf 16510681272))) (node (node (lf 7896026205551489900678) (lf 1008913531800387648) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 417835) (lf 1135006073419169844) (lf 417835) (lf 417835)) (node (lf 1826911) (lf 107762542116932) (lf 1826911) (lf 1826911)) (node (lf 3408159) (lf 1098986069003272260) (lf 3408159) (lf 3408159))) (node (node (lf 8412526040113757855906) (lf 1008893188150919198) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581121) (lf 7084360467899201519662) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 1062940778772611080) (lf 16443547813) (lf 16443547813)) (lf 3490127))) (node (node (node (lf 145136138895364) (lf 138549405089916) (lf 145136138895364) (lf 145136138895364)) (node (lf 97318524510375) (lf 954855490448949276) (lf 97318524510375) (lf 97318524510375)) (node (lf 1504262754990112838) (lf 9371909876321398472788) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 2007157) (lf 1062931982679998486) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 1008913530458210348) (lf 1220629) (lf 1220629)) (node (lf 65424633258007) (lf 7084333437505344225310) (lf 65424633258007) (lf 65424633258007)) (node (lf 1549291054346977364) (lf 96765278027808) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 9335178535360133824700) (lf 936849889374437424) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 18143888187405) (lf 963886874261880899) (lf 18143888187405) (lf 18143888187405)) (node (lf 2056371) (lf 1135019267558703180) (lf 2056371) (lf 2056371)) (node (lf 17114587295) (lf 1062958374113345606) (lf 17114587295) (lf 17114587295)) (node (lf 3391789) (lf 8707908146763358076998) (lf 3391789) (lf 3391789))) (node (node (lf 6715398561535624495238) (lf 918828892184739884) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 614467) (lf 7896125293534955274286) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 1071964470836232200) (lf 16577781959) (lf 16577781959)) (lf 3440987))) (node (node (node (lf 9887797121270128132100) (lf 954870333855924252) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 106114751783085) (lf 7084333436405832597532) (lf 106114751783085) (lf 106114751783085)) (node (lf 16309215443) (lf 101165472088072) (lf 16309215443) (lf 16309215443)) (node (lf 139104664461493) (lf 891820483057057824) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117108525670533) (lf 954862087988478004) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651826838) (lf 8265006123018195828766) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827027) (lf 1130512369261789222) (lf 1827027) (lf 1827027)) (node (lf 1024065) (lf 1098975073886994480) (lf 1024065) (lf 1024065))) (node (node (lf 855771350710796430) (lf 1144031966183538774) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559221) (lf 7895990184446622285868) (lf 12953559221) (lf 12953559221)) (node (lf 843843) (lf 138005219033176) (lf 843843) (lf 843843)) (node (lf 3522869) (lf 1108015258624950360) (lf 3522869) (lf 3522869))) (node (node (lf 1044936280432255142) (lf 864790094702706740) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 8412670172895966150788) (lf 7527136372163099492404) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693645) (lf 1062977062656868360) (lf 7315693645) (lf 7315693645)) (lf 3457393))))))
set_option maxRecDepth 524288 in
private def p29213 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x65426a440d89e61f4440a87de87fb3adc75f85d507ca131c1fe8ebf0d663b0c20682e10b9a065402586b51d82194c75e84b70d1e203c3fc875703a11d56818805e898f3ebc726440d9d7e3adc2ea83e5081a3a72204c04b20c10ff68478e9d1d563adc6da909100b2393416c83fd1d86011c81e8755102e1e2473243fda122004c0028db51d7e3adc2ea83e519ea33cc75e84211d5e16cc1fe83fb0a62102426384c90d261444216859e88133adc1f284091d7d1a8602385cd0d41424675b8ffb1d7d423e75f8eb7211b1754845c3e5081b016c20650898ba217aa15ac2b520553ade75b8ebd083636d2815c2db205640f2393c8170e4d421e2ab85748f2320ac3c883468e5f1cbc3fc871e88131754204506b832a41aa842c5af20e93f662cb863690270b64836475b833a3f62350d03d0ca61a3c409875a895b1a8417e44ab895613dc25650838d42134a840c3e307f941fe29a816ca0fb161c31b472d902e1cb2130c3e3006e098281ec19520794026066811684c7098c804426188a20fea118c261046201a410b507b8256052a83cc6910b3d204e3ce881283cb06740f24e6586120f147325077832a011c81ec5cd207941d62f8861ca0e717c431b50038286400a838c7330e7d41be1098366a0db06542e781d0a0d7092c0e7506984ca4022833c3bd0473157c0c1422f847208bc1b350658a02114a26ac24d039d134e26984ff09a91cf602d873c8fdf11e4268472187c61fba17fc7e70e410bf617e835305fd00b60c9802ca0c70f942045061832a033416c81d1022e1d5c82fc7f90e5d417602a840c85ab1a6434d813a85a30b541a582d09fb3016c7ec480b824a157426847f181ea14d4254468d8b061a343f88819101504fe27d84f5076e1baa09dc13f002204ea310c69b201506f60cd80350379187e31085870c3d416e1a883490dd91d8e40087628ecf1e9c3b35059840a096a82bc5c103890bb624f8510830b0d3c1a4855903090bae17682eb06cd079e1da83b903cd26d64db89b3060a26d282ac3b305ed414e0698138a0a31eb440f87b8a09f1bdc4e1504d875e0f420d4c193005608940d4504b8dee288a7dbc1571f6e1442824c19d0bc2079a823c32d07a915e637e8a208aef15e427a8576906b20d43cdc3470f4e1e6a822c82f0f0720543c1417182aa05c2821c32d079941062ac857088f711ec32e503f833e083400f503d85b6074281dc3ad079940e63a888098ff2202281bc29f06cd40d61a78361047940ce0ce85dd0b3d40c631d87188e9b1d3440c871aa05f20843e3c8150f8d19662cf86cb0cb21442816c193035100b615885a3005a06aa815c3070eaa205c3c446818d021b6a814c0d30205409e2138517087540962af83bd0dd93e861da8fa08d571b242ad86ab0dd5408e0a883a5015205ea810c3b10d921a44375418382ae060a221c557203910f621e84e50885407e36385330cea1b7a80ec6c907621bb280dc7110e81405e80b9019988e1bc462250178df21bfc63646dd947a1bfc50f43d78a6e1b72085c6c70db61b7432a85b70b3d0416082800902150f561eb834907a91c2e01d83f88e13000c3858708a02b17dc219441180b21042265c6c90d221bac27f865c88230f9426585df0821404e1dd86eea02316cc1fb500f8b6a07ac2f5500d863a1afa805c3b70dd140260ce85d703da078a803c2a706cd103e1f285d5081d401614f82f88f173ff43c5500381a604f2377c6c90ddd1e363fc878ca0030f8c0cd803d003d113e2dc844f07fd331e105823c8e5720643954cc5998e33142884fff8b8200f41fd4ffd90321d327fdc5d51fd93fe606a836680db056c0364ff787ca102a7f6c3e508191cf61f28fec81ff03fc39e4ff588c23fce38987429fe317c43194fef8d92079c2ee85e10ddd3fb62f1840c9fd706740f3413781a604da7f4c38d02dd03fe41587e881df03fc077801e9fcf03ac07c801e82df14d40b74fe587ca10427f1c3e50bc610427eac1551fa93f860ce85e303cd3f7e1c183d28e4b20343924fdd870a0f4a7e9c32d065e27523fbc1551fa51ede41587b68eff20343fb47178e2e1dfa7edc6c70db93f662f181e49faf1fa43e6c82b0f991ef639987ea8e271c4c3de475f903e1d7a3eac7ed0fa91c4638887d09f9f05547e74fd58a723f4e1c181708f531ea43f38752813314e404c4fd18ef2205439a4fcf8a763f3a374c6c90dd13f3e1c881709f9b17c430d4fcb8e221e0c1724fc9841609b27e3c5910b2e18ca7e2c5850b0e18ca412c71510491ffe38987fe9f870e041e64f8f86423e3a7e0c30106b609c27dfc19f03420d9a7dec20b04853e9e1cb8fa69f771e84399c81f0e653ee60d6838704793ede06d81828eef207c3bb4fb587ce0fa42884fb388e213027d8c3e50bb63ebe02c840c9f5b180c1154fab84160e1c1b34fa9871203cc7c64fa7852a0b927d2c31902953e8e07d814c9f43055c09181828fdf16f41fe463b902e1d5231cc6390b1e18ea3b9c7170ee51c1e38387ef0b053e7e18c812702953e7612d88310edf20043b7476990561da27cdc0d3003d3e660ab81849f2f11e4254481d903e20727cac79f1f2720ac39e4f9190661d163f68744905320ac414431f863e3e3e1bf83cc8e730e1c11f409982aa02641c681708e2b1c5439c416f82aa03d40b74f8d82aa05ba7c5c42d08a5) (ReplayFast.packedGroup 6 0x174403dc1f30bd500b67038e231c721d3479184a31db6010c012805f0e3218ec0e8906b1e161c6c7fe802d1d9203347a48f750b8200f470380250086017c38f878d0e361cac39180bf1d32386c0af806100f601f410c8435218a0ffc18280e4819b108c703409f8e321cb431d871b032a42cc16c80cd0afe073404f8114a18b00f486285a6a1c71c7c3c682b10615039624280e4a18b0aac18541a78562069a860c4a31db6381c7118043039e07342e782d91eca437c731474d9c0e38e43a690bf9f0a10947bf4f878b823e1a3a6ce07217e3b240128e2300861d3486050bf8b6a07d485f474d8b560adc02f874d0355117601c845ca11716cc2f55069a18a3d227c4c55d1f31128e8458f851c4641a478590c51e92439c79184a31d7e3b22251c5b321c60ac41598e391f12128c01d9080a1cf16cc13185dd03de17aa872c3670caf195c15450e39c0e009c021805f0e3e1e341e1830aa1c31f3c25e50b5806e0fe22d1c5a3216943762e0803d07fd431e0338fae842f17e410b506984c617748458f8520d207b402d8f651c0e105c86385eaa117098c2ee8e07083a422c7b24f87807a4202131cf8704c6190c7c250b98b66435a131ce0704c642e47b2472180761c8286bc0370fc5433623885c9887e1ec43ed44c78b92131a131d0db04c6388a861d0c31e91432686485b3007611741fd8ec9086a087c03f50c99c0e008401380251d9238e422ec1f50b6a0b0c0e142639c0e117470d82630042009c0148ec91e9216d43f18f748fc30acc86b445d9c0e008c131ce0704c63c2c0218f8708ba3d947fd805b00be3b6c38c85c90c761f82131cf871c0e098c8648e1b004643340f68edb0b92437471182530eaa073a86fc0591ff5437685d8f6521b717547f150d9878a3a6286bc5ab035543367bf90cd1c0d435621685faa1a70a7c17d50d18046017a3c5c78b060d098e703804700863b6c1318e22a19f1ad425550cda17e108486350cb93a61bc44ea50c9817e3dd2863c5b31e91431670390c388423dfa860c6b51f1142fe7bf8e0708363d9485ec5d50bd542ee70390b988363dfa85bc5e303c542d6015821f205900be01782b1035542ce02582d903a142c624b90af8f8e1f72856c5bf038542ae14f83b305f542a627a84d0a14f0e1c7de50a5823e0372851c5b5038115c627f8570a13f427c0d550a18f1a0c2a84fc78b061542762e081c2a1370d5412150998b82070284bc0f3071214e47c6505384d217747f5424781a6091c82947f584d21fd208ac0cd02294256335859e84670c541e64065846617d403250938426167a848c4a307fd423e2c7861880cb019410b507f875e0f4a836c5d120e5418629686d6a0bb0d340b842e985d204f282dc5db1fc9415e1de903d8abe3e62815cea3096e3aa2812c3831f19408e1d7817e9fdf0a8406e4fc18a0215c2390c4a30e41061e2af81869f5b0ecc7e04fa78e1e1d62755c5af0bd5195636086550d7d20ae2dc83fa903f0ecc17c48198102007a40bc5591f312056297816c902714ac2ba480d89fe12a2400c2650feb17740f147f3943e26fc0c489a8813f027c38447ed808e40aa3f3c19d1fdd1f961bd8fac8fc70f8c75546a185b61a8215ac04705691f86023906a8f7f013c40946818d8e1a020b1c14f02c505ee0a8817a8da71b0c36941a78326069a0d5c193035505960a7816482cf053c0b34161829e05821f8c3db07e11e9e1828fa682fb05440be417982a205e20e6c1950399073e0ca81ce8dcb1b1437247478f4e1d1a39dc7a70e751e5e3f687968f671fb43df479d8fda1eca3c7c79d0f1d1c3e3f3870e8fb31f9c3ec47b190021ec2068c81501a11de640a87788f2b207c3ca470d903e1c323d6c81f0f591e6641587988f0320ac3c04749901a1d22391c8190e451c1640b87048b071fd42c147df8fe6160a279c7e509e51f763ef84f28fb71f8427947998fb613ca3cbc7e309e51e563ee84f2868f1e641a347938f2a0d1a394c797068d1c363c9834681a31ca406840038e1a000a382c70500051c3e3878002a02b055483f50118bb6418a807c52f20813ffe027906c9fc70f9482e41e7833a079a2d3c19b20ad11ee365847a8353169c0d44fe18aae416a7d7c3e720290f5e36383d69d871544811470b87c61c2a227c3e3089d3b061f190109d7f175c80740dd82b2037232ec6cb0cb9085e0cf82168dcf1b2437346eb8d921baa376c6c90dd9078e0ce81e283c306740f0443387ce10ca0b5c15502d505b60aa816c82e705540b941c5833607120e1c19b038506fe0cd81be8383066c0e041df833a077a1fcc3e307f10ffe1f183fe8bf71b342fd46db8d8e1b6a36cc6c70db11b5e36386d685530684154448387d2120a0c0c1570301061e0ab818682ff055c0bf46df8d8e1b7a1fdc3e307f50fde1f183f68463067c118426380a6098a355c3b70d553af636490249d6f016c7f04eaf87c63ffa755c44b07f53a761ad835505f1399623c84cc9c9b046c00f4db58caa1ab2123c0ad003d0906120834d048d203e2798347101e1f8a205c3e5095e102a67ac5db1fd933ce2f8861884c316e4130480f8fda1e623fcc5dd0c651f462ad90128f8b17642f8859e85e3067417885e103c10ff66da83fd084a3af23c4c81f0f8913567dd83c88943016c7f142ed89420bb20e8c19503a108c62fa8230898f)) (q (ReplayFast.packedGroup 6 0x56c46988d5003d47ae0ab88d5112a02a465d84371945235e326834f06c2090c0ac850506ae056c65891e9003e066c2ca859b19f2087c7f68d5f0806235c31986990dd547a61f18d4907ca357c20b8c969197162c1f188cb0446235421b8cf1038207ac3258d44919732940e081eb0c9632b2464c15902b6232c464801ea3cf088465246818a660e2c34051e580f205928f1c1d3063207fa8f0c51700f2059474c91da8f471e0c3d151df8d9a17dc28851dd9f9e00cc8cf4133825e04cc00f42c9859247128edc517228504d61da855d026a060a8ecc5410a8a310a8ebc3b5024605fa8eac55d024a06028e9c46123a31c4c3e943358aba04940c1422d876a04c40bf4229845a0cd41144f339e6637c420b8f4ea39314d433a91c8a27b44f43d751cf850a031a8e6c52f0ae5398e2918e632299452e29d914aa33f14ec8cf51cb8a7647261c886daa38f0cc414291c2a3730db413a91b8a22f0d341a481d5222d47162df81c4a34714ec8d151c383aa07e28e0c3bb237f1a642ad86eaa37b03d480a51bb8ab61a642685177871245da8dcc205045546de2388798a36b074c17e51b3813a05f28d8c0f5094d46be0e991ad9d3a09b28d5c52f1fb1121e2438798a353155c8d3c3bb0dd946962978fa8a34703cc8cf51a181223f3a843c52d210d467e1c88f8ca33b0e447e7844d07ad466e05491998c5a096a8cbc09102d946563d88742a3270ec48c251918a5a3f6a7cec62d1f3a1b920f0c5e103c1443e1c2852d221e1b6a8c7c385009946361c2910ca3170e147ed5189870644327c8c55307521a2c7c851878a5e44828c2c37f06420f428c1c277040a18148c0c079045545fe10280a904b545f689e8820a2f711ac2bb517987620f428bbc0f302d545d62dd81c09db70e943158551084e02a476d517381523b2612d8ec908c93e3e1d68f8e904f0de47c286610e76209c8a651719b4244048b7c0bf0aed45b6102809e9e9314bc7a49086a2d7196c395516986fe0f42822d0450dc93e4608986e51f2205f28b3d15f04b5459619183d0a2c716ec0df51618d361baa8afc7450ee145761c190f4904b45344128166a2b714a47ec51598706037c0b551578ec6453a7eac0911fa90a0e14183d2a2ab14cc1c290c0a2a7145c8a8c60522853e3e1438f8ea29f081413b822aa29b181c29186d2a2970e447ed5149872205ba8a3c2bb228b1de43b05143884e10fa8a0c325029944fe2db9074a27b1f1c24b513b83b6415289cc70f0fbd08ce1d58232a1c70e0414690e2a26f0a341e9513586420f5288dc52d071e155c1db8fdb0dd61bb4306911a902711ac4095131811644c2899c6e50966117a898c083003d44be33a9126a25b16e4840512b8e2e1f2a894c10d05f9449e1c7852d0db544962138438a24703ec25451218aae15ca88fc601087144763c18740a22b0e3488a511b8bb2042a23ec47d01b944660ed9117816609aa88ac52f1c9d070e047816b048608f407881c2a2270a341ea50ff8aa243fa0e1c5bb038544461469100a21f0ec42ab83d10d621baa886c32f07a1442e0d682cca1770e0413f90baa213023c7e751078a5a3f62882c42708c93f067e08456a207014c00f5101865e0f5287fc0a902f904de02c8136a1fb3fcc23250fb87560c5c1e650f98ab23e8241ac6c50d160a5441a50f5875643d287bc3ab070a43d618b83d0a1e70e1485f4f7587723dd2878c5df20c543be05485510d8a18b423287b90f821c4c3ca8747106205f425d86e4a1db154408984031fea05f276dcedb08c943ae1ad823ea1d311e425250e786aa08fa871c3b107a543662ab8f64a19319dc36d50c58f2e20ca861c7c7092510f603c843ca18319d436d4835906a1b9285fc28721770eb41e9506b8a9e100c34584d908e212f2834c52f2049414e3bc82ba9fb315542b9443d87da3e1474c843c9f373a6421d4f8586e6147403c8f7f81c6059a7bac0b5102d3d96294857286570cac14783d49e930ec4297838302e202fc1e94f23851e411a785cfc521113b6e7f9817c9d931dcc3e04e998f621cda731c8230f6210fa727c08f02e138e62dc823d041e1862716c4a9094a388e01d882a9c373a0c0af8e2c9c0f1a1417d4dbd83a609aa6d0c52f0fed367e29781709b2701647fb4d91865e052a026c3ab062a0f42024c0491b22013c0268d9e9b2301246de804b1b41012602280470092393a3c5c7e105661e2a021c04300bd098e019810902aa05a4288402d84c600b424f90bb1ec91fd60288f9a8e9b173c0e7472b81aa0aa2394c05320a51c8e12d876f0e511c7e1de855f0dd517161b98295073e0814386876b04ee096a251c5570dd5127e02a8cf4822b1c4c3ed40e580a61fd2066c4af20c500b670390c3005a3dfa04fc7910eba08aa016c02d1c36027c7c290b91ee9027e2128e06805b381c01690be80fb16447ec402d9efe381c016841b1ec900b62d9802d04c6174401d9081093e01f42808ffb20c60164268407d805a16cc01d908104c617447118e0700c2008c0218d931b220bb42f590630ab618e4124828500be3c2c38d87190e4618ec86490c11e4500b62518edb1c0e388c0218e39004a1d34791805f013e398c01685cf0b8a3d9486f8f84805b41a42518edb1c0e1d347918e39004a388c021805f0e3218ec8358f0b005a3e1403e8ec921b2438a03ec5b304c6) (ReplayFast.packedGroup 6 0x1efe3238d788e9317548394705804e00a40aa815b0b46328c678844d0e091cb638c80611a3610844384727831e06344ca471d8316268238cc719000a008401b88d2805f16b40174719800a3fec10fc061043e09843df821f00c2098438e47058476026a10fc21f00c21c643828d5b1aa2108c2bf8d368e3340d447587051ab6108c6a88d371192232a382c41d083635ba10fc02100aa0314010805b0e0a07ec1ab805506c209ac00280611956168c10f8d05084633f210fc21f1b0a108c6a6421fa06a1c641298b1d0e5a3294211821e8e0b1c9c382472d9a26108c68f472780c215fc3df871d9a8a10846b747199982108c65d47059ad210946b3457f88923aba125c313065204ea0e6c03d015504662d790bc821f176431b40ab846e45d2030c70500c2330c02a857e80c31c140308cdb00b215fa030c1cd1a921c140028d6d00c2325c013802319f232c42e087e280c3043c39381cd1a921c140028d6d00c242e43f180bf0b8207ea030c7050082043c64b8ce900be1c6439681770e4e043404e805d1a1232c406080610156094c6c685db20c612bc08c82d91a6607dc6b984251b01043e0878c9683231754845410f821e07346a48705008235b41a7815509fa055c05f8ce9196205dc02f8a430e3a057c3a48cd10e421b7c56786fd0dfe0642087c09d0e4e34241b0835702ae348c135824b021e2afa393c70500b615fa0e6cc97084235ca021c24b05b2010c81881cc80f716d403d47058e0a360464b84251ae51c167fd857f9abe325c20d8d72839f05640ad819d00b6007a087c17719d102ae0ca87270c76073c0e680ab0afe043c3824c7f8aa605ea639c005016d31c60c58af898df2d4c5318189159923ae68f841d1a2d1efe21184251a7d0d7602d90b6844700846548c7100a631dc0288c73195a1efc64f81f518fe0b646378c7b11d6325c111834f06c2090c1ae835705ee02cc5bb8279079a2e4a64fc7bf004232a46388053195a23ac64b8c6f00aa321c63b805118e631d40fc81a90e9618ec64f8ffe8f7f00840028ca918e2014c656834f06c223ac1218c9718de01546438c7700a231cc8518c7503521d2c31d87bf1ffe31fc64fc2e10d66327a475cc7b11d632b40108ca918e217c42e880b30c6d32b663d864f192532ae2ed9072995302740604ca78d32133210fccad043e33da652ccab043e33c246bc32503f12356335865c804300840644895808e1d54263431f8cd61b6a010c89500420c7c46a86471b090086060834f06c2008411e88d506ae3afc13688d69947008c0148caa84432e7c537818b15a9008601082211946030486d88d2844316bc27e850b0892388c11083f69947235464d8647063d23ae3238c9a91ab00842f888d511d616bc30d85d1069e14141ab84fd0c661b6c35786ea91d7008446a88c9112a324c6a2841719ea356a164c039059123561a78361047a056c0ac900119ea234c6438c830826323a469c8d3082e10846aa48d39a6e106c69f471b8e36017a465c6451ac123262dc844920e92256327831e912317c481948719a2634642d1c5b90b450c7e68d831f1a3e109463d486f8b1e18722e7c1b70479168e22483fa863f056c0ac831f0b46007c1f28d1707c6328c68945a3863e00840ce8cfb033633b41a78361047a166c2d7815902aa0d5c27e835d0c361b6c35a86af0cea19dc68782f91a4e042416d8ccb056223d2287c8ab031224ea18fcd1b063e344c2108c7a863f00841b0834f007a08f401d84fd0a1634642248ec10443187c0d3c675095100860108c7b1a36106c2128d1f1ff6345a010c64d192e19341108021034e193c6c041a79a923fec20b8d5e8043008401e803b194e33e464b8cd1034e0c7c6b94437808a017a18fc043083610946618d5f21b636020d3ccb10e363ff481685a3034e16ac6c08d330d6a363a127cd510836359a126c045201108861a78361048605640ad85cf0442066c80088d5194a007c127824d044632a2126c4fd0a1e11641b0815506ae32c46c6831f04da342412688eb00f221c218fc1eb0c8a3602127c34f06c2090c110815b02b2066c00f858b038a23540aa835702ae2254437824f19d20c7c0c488d0849f0d3c1b0824309fa143c0ad81590442400422c819b003e32940d185cf06ae232c136824e8443173c1a78361048605641ab815b1122088465388d3119209b40ce801f23d210dc654c641196910de21b8ca89193329c0ac815b1192093c6c6824d1a1206748f4801e849f23240ad8157016e05640ad824f033a007c1f191ea99530f8c3208d4c994f329c8f38cb0844322442e7834f06c2090c287815906ae13f40ad845907c6007c0ce826d11ae093c4648ca7044232c2653c21f044633e2127cca7049e092c6864ca78a1e141427e850b196e093466248d782b6055c05b48918b9e0d3c1b082430a1e05641ab84fd02b6055c6918ca91a4a33b4653822508b20f8c00f819d04da33ec4648253016e32e22e7c34f06c2090c287815909fa056c0ab88d71a4632a46528ced044a329c22c83e3003e06742ca889119f63fb40d48d170e96173c027863b039e092405b80a91971329e676822502b2056c46984371a260f8c00f858d07f532960ac815b0336400400f8d1307ca345c651c41718f508866538ca3194a092c11088c891ab05640ad81c10336162c00f48d382b2))) (q (q (ReplayFast.packedGroup 6 0x484e2ea859ea42318ac232520f86960bea906c6750dad35be6b7825aa4171be460c4fa78df22fd262cc6f918b1326e8a787631935013e0278fa70e99324e475835b192548261828c2aa40f0a5460f5205854a324a901c6f91571099e1b3806984ce01a241ac39f0c52152c41a487185f2071c12b4053a3ae048c0298870a4030a941b3425f854e19b423d425d84be3a7212cc25d067609623d1c7a30f4d47fe33c866d1a091e8e3d183c8a3fb19e436051fb86ea1484071816299f30e8467c509d807a427288ec1130a9a0b9488e81789fa33f4415d51f98de230628fbc6790b3d42b6121823f006a42b222ac50108a947d61f483e30949085e1c5821707a119a637c8a3e8ccb0e2c8b2457b8cd215ec33251f386da089a682c62f1a0908ae1b6822aa3e30b3c01c82cca3df34f436c51ed8aa60ea40bc4c7f875231fa8f5c627131947a62018e88a3cf099431045bf833e067413641c1859616fc0e051e58b76186a8f0c68b0dc941be366906e826304c4096801e83cb079402b826a83cb09bc13585dd03c9477e29b8fb2858f14dc36d4217858e472a034c069042d474e29d81552296363c2f88ebca36314dc1eb860b1b1d46662408510a2c30edc8b045bf859616fc16751918cee472a8bcc205216d45d606f919ea2cf148c30086d29a7b0b342dd8d3c9f3b153c7ce44f18456027c3b284f1229b1e7421f513b8ec608aa89cc1c705f144de2dd8fcc83971bfc5f941c98396072489c51238bae3faa88bc5490f6e1f34885c46509da1302881c6ff177143b637f8b16a1d70e9c8cc50bd875e3e62229c53108a542de3158d00a0f341e45f9405380a60bea851c3a5074e2c62163c2c7233d4266105827d047d424e093913a9b1f1b1c38f8ebd0abe17646c7509187fe437401b823c8cff0e1c33f86130db1422e23f86930cde34fa842c4151bc517860c180511f31078e1ad823c80a7178402981e2a0fb120c28850798de22fd282ac6f116e540f614f869b05f140d624191dea06706e43965031a23a0b9a816cefd1df218f477d500981be0b4a691c3bb1a45078634d871e83bf078475b81df00ae134a800c5050dd53ffe81c86668fcf157c1de87e69ffb04340bc4fb3871643227cac36f06da29da75fc67d01f60b42691c6310c5e348a727c69b027e1b6a726c6230c4136f684286c0836719ec0d982d09b1f3ed40854d5f9abe0f223d2c7a5079136362138403044536160d08d249b03043417d4d798d9a083c1b34d73824239326b7c3bd013a40f223ec11b08f935b60ac82a11f551d8e3b187369ad302740c34d678abe3e826b0c0ed01fa007a3f3c7e700a640f26afc79f1ab73e4c7614d558b0a41f26a8c35b069a0d8468f4d4d81d2007a6a4c1831f6e04f26a2c51f0da534fe151865c9a7b0b341678039038134de3018ba69a670a8c33784ca9a4f148c2938aa48fa31a643e84d258542007a691c3871f563efc151859e9a033b0c1d291668d531aa46804d1f9f7e424c1b34d1b87320e5c5e54ce999d20b4a68ccf950791345e01b83fe9a27005c09e4d0f8e3e043c75e4d0d836e0902377c55f077a1bba684c6031ce93416318859e9a031a942cf40ef8a6a03ba67ec6ff182d33ee3118ebc99f3044c2a6817899ef03ec2554cf1853e0ba2674c35b0489336e34a869f0b3d335e21f8cd18f3a1d92665c1ad040133161d090ec99870de48f04cc1875e44da55fc541157d10de23c91b0804b009421b42e9870e442a0a9c0d905d103460a980d0993f09f464f4cbf86f2326a3f1c38b0fc51d36027874c99770a1488b4cb9870a45e265bc37b229932d61c68e4e996314b48904cad875e205a263c38302dd0b062dd84c6843f0b0410f41cf8b7a073a655c03d213132961c291908b4f00f42d347c5876240743e286ea99470ebc19a4c9f877618c40eb8fc8993714948f244d58a4a13548f24c978ab215ca130ceaf04c208f2077cf8d02e2018c0774c9383a64152645c557076e1baa641c67d095131ee047917698ef02448de4c758d360bea58ec38902dd2afe26b8fb291d70ecc6de48cb884e1474279489589ea13fc33e912290e3048c1da82f68fc719dc36c47bf870a0ebc886474984da09bc03191028e5b0e1c87582cc8e331a6435d47058a7205c230bc61707ad16b62a886eb0dce0e5431190fd02f5142e34b9078830f0ef40c344c7806a08ec0e2424f8b6e22420f3c1e70305088e2a4847123a612fa10fc0d50cad073e01d9090818b176c31940b78c661a64878406180a202da020c189186500860108c8b0042031402080210446323c85c8ffb1906104c64340418042088c030844d043e323c63d836102aa0d5c0ad8015000a010404d8219047631d41308c830826107c0218c8719261d2c0e7863b18ee09ac26387491935087e01082230176322a062cc930042193c63d4043806216b4816402180c21c6401088d30b46093a010c7bf0042015406283e50e32073c03085a3008633f42108d008087087c39683e50e32073c3df802100b20154030835706c209ac3a485a30e0a175443880410a0a142c02186b309a2418a021c04308421f8a021ccd7008634b2438ccbb084232fa3dfc21f21b601841f28719039e087c1b0835704d61d2438c806104c21efc03080290e0a34f23dfc06104c20f9438c81cf0e5a21c421087be90e333f43f1c8951a99) (ReplayFast.packedGroup 6 0x2cec530882716492da69728b6907da1bc45a086010cc23d1a96ed2dd25be272c97389cc96d31bc45b452e787da4b8426c89cf0d32432a970cf3f0da23cea229cdf70da237ea021c6af0b5e4b742f485b30b6a1acc2298b5f00864b8496e83d525be2d9c1f68f3b0c0a0a3459452e5a5764612970d2dd13a6440496f8b6707da13645b6869916ea0a347e28b290c4e18147a252df8a524b7a021d2dd16e2010c26d8b6d0d3243a637b8b7480874b745af846d00853c6e3028b2880870ff47b48f6d1e623c6c30282b307da010c832d0390af5114e2f486af0b5e4b742d985b50b0e1acc2e9906521d22d9c29884a50a0e114c97084588f7b1ef42b652e1817e0f52874d2dd16e243a47ea8a650a864b840c583d513a62b3c1438ca3166218dc5b690630c564b8e2018f58a5c314542b687eb0e6647ec59f837f05a24aec1e780df051a058c1bc8b28a0cb16bc2d9856f88d614ac832856ea5bf129427f8572a1d3136c26e8b6d16ce14c487452dd870a1b6296dd07102f14876906921d0e3d4b661dd86e8a5af175483150d58c16435285bc0a9216d4b561ba8162a5a70ea40be52c1a582108c20e8ee4a07b0c4c81e5263871e498a8fbc3a123ed481618c9204a09b0e0c826447d81d611f2693c5191a4d43be2948c9699830e04660436186c200842fe834f04851d2601383fc8b7f16fc3a44247875243ba0e1c38d03850146028824689ab0de426a4bc787462f1a819c5b120654b3e96789aea5a313744e652cf8316265a841c12b21054a862a2854715a121a643492a0a59b136c26e8c5ca53706dc94d4ebf86523afa965c00f000a026a4b0c4db09ba2582964ccbf17250a8607482a0a58f037c0a245e38bc6167a962cbe909ae2fba961cc3b09ae310268bc03707f511462288d16842b08542fd52c19dd2105c7784ce999d20fe2959cf391bb24acc6fa52bf9b8e370420a8dc2a57b137461e52bb86a60d2416652b981e6053295bc19b256d4ac629d86dea0770dfc81d4f5586de059279cd2b11e72105c7aa52b7833e08fa95ad2b11bb24ace20a8de4a56310742118f26a55f145c28a8c2e8543120415052ad9436135c50e4aa38a36145c28a8aa299d300f467452ab865205327b3c19b1ecd4aa667c8932a54f023400f50a5874a2cb2150c2a121494a9628c851b0a2e2a9a951c6ef077a10440c147278e4e06340c78a42a54322740c5887690d306340c788688e4f1c9c562529f984233e46204d4d806635327b3c19d03f131c67a68f67083a37ba527ca4f18e22a5a527c18d031e293a393c18b14b91c76393871d0e4e26da94ec5b907ed345e2dc8d168d4b0edc352922ea53703dc01f40ff81fe05e2161c1470586052a674c387006e00ec674529997aa33e45e352978a32145c61a529587120554692cfbf1a4a0d9a949cbd107da2f4a46bc1ad11ad1c160488704a523146428b851518994a3e2a084bc9a27003c6894e638c0e0dec731528d8a6a32d2945c31d24ef179c93b5289a3f641c467c52878022001408451f78a9a044c0be466d8cda47da8d8c3bd23614836299920c993701e43028c9aa27f472c89f914aa50b16dc30e52839fce0532940c31507a908be117907ea4ff18a42a98151052a0e8c3628277248a0814416873f0ed61b940bc82e104ad49f691d8b52a4f7049c0ed82fca4f316bc2db86b8a4ef07640ff52758c6e4072939c5af1f9910de29a84369d3b0c6c0e98e9d11d549c619886bea4df0bd41b3526d96922cf41828b52a4d71bfc4c05227a44e305a0d9c327036549a61828c16a3a70ef40aa86c907223efc8e95261812a03c40b547a3877a07848df813c85eb0bd493042f3872e1e8a117c71f070641341de855f03060bcc2f090571d7a0554364926106ce01a4117816b237e400a910c3b12441499e6bc810e8603068400d801302720c02932c6ff127d498e30986730db146c60ab86c91f7e46c290ec60b2439498606c865b8cb60aa292fc2fb021a05f292ec295223b0e8488e4f7f86ea3dfa92dc33102953dfe2908f7ea4b3053c0a88a54a4af14cc25240978a7203c404b5205823a481292ac205106947e68fc8c16a4a71c5c2795251875e46228f0c3a323c13f4632f8fd0a49f0e1487d524d852a3f42925c36b0575025e04b816ca4932f041828bcaa48f37146e384191b8519662ef8658a48b08141b9870ca0ff0e0c83f524386ee1b4a920c5bb040148fe2b08510a47b467c8ee8106a273179c35f42af8ebe1c34157822684ab1cfc3a1870d0ede0a4c89c82549a6f34dc62b8605177134de3008d36a4771bfc5b8431f871e0c7a68cc3051a3138f60898e3ca4730e3c1b347a3860a1e8a91bc6431ce548d611e85f10b7618627e8c3751fa247ea6c7c3bd0d92055c7df8d8f1fb5417e34c87ee822f417c08b4d8f8c1a363a919c38121e90a261c0828924630ec482150ada15a1b62917c2a705f141161d1904505cd36d635f8db50d8148b625384a90cf20fea915c5950b3618ca8f0c54b23c148a639991faa44f0c146144617871e185a7ddcfbb23f548960d78200a18314cc8604871867e0a4c43852238c4e18ac5fa4fd181c63f42910c38107a5013e1ee804ea43f0e5c1ce8c2aa43b142c90ac5372429486e2a68c68a43319d435d4283875a0e141415217870a1b6a90ac6110ce61b5a84ac53707ae1b6c30586112129)) (q (ReplayFast.packedGroup 6 0x33631d8d210bb6361c0668caf0476198a066c36306a201bc121857f1ad5012602480cd03a2102420581ff1a0e18246c582f7007a08d416482b5199d08d66c590770eb20bfc023823521a232ba164c2c90d790ad615a87ed1b120aac8e246098e9e18246a3863b0bb218fc6c3460987d618223a7c3071b05182620886088d43106c6b8440b8bce066c3a7440983a2066c64a85b50bce18ec3a681f38d9a1b2c1f2921283a307cc3ab81d103e707cc20e878b03e718ec2f281ff03e632242ed877f193907ce2f281ff060e0fac0f984250fc107ce31e84251aed012602480cd99021d4c0f98d31084a34ba024c75303e601243ad87f31a0e33642e688090c121fb41558409051647140e28d890b0a03343504409800a00e4667840b081120260f98d070516169c15587ec8fe71d4c02487f3060e202431e8d0a90130c1c3ad804720ee1d6417f863d0fda0aac40484231a95202618385a7046a434465947f38ea61fcc3ad43078d9a1b1c18347f38846109420e87e0818b1b3436480c48fc335646a18d7d0bb618ea3adc1f3192a1d6c3bf8c9d0bb61e36644878b883232423bfc6cd0d8e18f464c8307846e4792024c75303e601241838c951942177c3adc63b0eaf321420f8c90860f0c1c2ef8d8b084a35fa183c63b03a20bde6a382d9884235c20e8c4250846350a024c0490c761d32024c75303e601246838c79083a33fa024c75303e601242ec8d8b194210746b2404980921d4c0f9835f06b20bdc0e882d90efd07462e181d10eae1e342c281f30d9a1b1c3c5875b04fa186c1838c95193a18f464c478b9aba190c6b1475b8b8607443ab878d03e61d6a183c41d060e182415585a68eff33643218cdc8eb71d6c3bf8c9d083a361a3bfc6c90d8e18a461686ff06111d6e36486c7179a1bc45e7475383fe179c0cd81ff0e9f16d436686cb0c76167c1f2874d8e9a32446ac84171a851d363a68c85083634ea3a6c413084232223a5c71d0fe51d2634e84cc8cc719046c1463b8d9a1b2c0cd83e30b82167a304cd5d1a8e105c64a41e785de079a2c0c38302d515f62e885dd03f502ae0f980aa8af702a48bc456f8d92348a264c38b0a5a4322229c3bd23090c2e1d886ea84cb15641d7818283530e1c7d58d790c6d02de26490f080bf08d46554043881a1312018c5b30b5e16d42c386b30d5e174c021805f006237647588f3b1e7e18fc32680271e7a3b9c3f080b70e963c9c31d8637049209943a68eca8063174c35985870b5e16cc021805f0bd216d42d086af035200c47b68def07fa1d2436882b3082e1f847a6874b0ea2104431d88091cba198c2be878b21660b5c3ad8ed483533b146fb8f7d004e105c7ab84111cbe1e2c16b82d90eb63b5a018c5d30d66161c2d785b30086017c2da85a10d5e06a42298dfb1b6e0acc018864d035637143a787510efe20242bd866307da16043048225017e365a0d4c5d30d66161c2d785b30086017c2f485b50b421abc20b802903523ae47ad8eff0c9a0acc3f08eef0e9e1d443bf88090af6198c1f685810c12089405f8e10835300a420880b70ade18fc7308f810f160b5c16c875b1db1017e78e8f0f1b9e18fc20b8f1f016e3c5a021c0430bd216cc2d785b50b0e168435986af0ba62d645b0805f0352104c3a98db10616298405b87a89b630fc431f80b71b751d4e6f6863f016e3822185c03109220acc83287e08353174c35786b30b42161c2da85b30bd2010c2d78b5916c2017c6e58db11bc219341598dc11bae06a43a8878d101215ec26c830b0ea61be434c8b410fc62dd23a9cb3b0fc62db20d4c1a9017e365202fc41b08421d4c6dc805f0c7e3c3405b8f129b733cbc31f80b71e951d4e756863f016e3ad202fc027056606ac3c587510ea60b5c3c682ff0616017c6d1c3c51cfd017e3ad8da3008e017a6d1c63f016e3b3a5b0cb61083610847958f111d663d1c20880271caa1e2c16b82d90eb63b325b0cdd11c0a36e46ee8491056600c42bd903903552d6678a8b591ba2377437886ff08262d5c6f4869b08222d0c3ad8da305b236fa5acc42116c23acc7a386ff004e2d6484f4f159e2a106c21086f10dfe1b445ab8f2f0d32418a78ac6f10dfe1b445ab8de10d32104c8788dec9dff3d5c3688f5a9d8f100c6f24dcd9bd218fc6f54db39e2e3c342108dcc96d73af47ba863696d314ac7ec4b658a5644825accb5905661b447594b619e2a2d663688f1096733eec1e44b378a521292530cdd10c7e374a52fcdc10826370a3d4cdcb082637322b7cec50c7e3b1a1f8cdb1082636ca15bc37f25760f3a114c5310949010e2f485b30b5e16d435986af0bca010c114856f0bca174c35786b30b0e16d42d785b30bd2010c11485a1056e1bc437e8b730d322dac26c8b650a6212941ea84ff050e49d215bc43525c21ea41f882b68f533df437e864d0c063bfc1468b2687e3198437886fd14c10ade3688ec51e3a00c43f087a907e108a61148a5f056d29865b98b3d076245a252fc6010de21bf45b9869916d611b487884031ea10ade37e8b5c84534b7496f92e504522cdc5ac8661056e180c5908381221a0ec43788b60856f3df437884d916c21a645ad4229a5ca4b7c88082730a462da41d88443230e1a641e8862306d20e045308b3914be2c8c30080790ca21ff4399875f103a059c11482b722cd29861f692e109b2) (ReplayFast.packedGroup 6 0x185c0e28db706b2366c158802f0ea21c0c8504359803a00348ce8108858b0ad42c5823507c60f9495a8df50cee19d435a8dcf00f6012400e800d12ce24241f689570c2e07146db82b11b3646840844235856a01ec02483e307ca1d342cc859307ce0fa42098235058a0d6433a853708ba14442ad84090c6613748f58dea86b30f9415a859300f6104c20f8de70b161abc2f5804906b212442b58da6894b1bdc37e899303e625e2248c3e507d225cc4c284cd0de2156c4c6435989b621744c2832b24c90b162488198856b01ec02485990b160f9416284af06b2104c26d845d056a102c4ab8619130a18046f44491809211b2205c3e307d2495a1ecc6f712950d661f28ec705890b1e29b846c858b01241f183e50b26162c16292b51bea17ac163897306b21c0c37e893712f20e14147923086b325fc2cc859306b10b1e2c982c507ca37ec6f2807b0b320fa41638dfd099a156c3198df90ca6172c2d483d90c4e20dc312868c858f0124162830708da164c2cc8699058e0d644c642c78e061bdc37e835113260e14163440992ce1bdc4b642c580f601242cc858b07ca0f8c1f48413058a117415a84a50a6618642048de8858b162c1f2807b082637b4024859907c60fa420582b5094a13d429982c50c3237a436889850dee264a205c07b0922066402489670e0624c423683e500f6104c248804912ce215465188a71faa369c0c5887e80f70f8c1f285930b1637546ec84191bb617ac03d840b051e370222ec96112e613644b3440b84e6162c2c983e31bb20f946ea84191bb617ac823807a88132544300897880f70f8c03d8dc11bb206640248409127e1bfc13d898511be185c236440987c637641f8c4db0e060d4649b86f7129607ce2ad82c480f70f8c6d283e31bb20f942c98dd50832376c2c585eb03ee372c02483c50ad624fa024c3e307ca16642c9858b009206640f984130832106c6ed8da50bd60d4423584091b8207dc03d828b017e372c1f8861d1b2a0f146ee822511a11026024835103e6104c20d83e30b2636942cc83c70c8e100c6ef89370c6615541624351809207cc209841b07c610646ed858b0b263c8c2f542ff883e379a11ac3e507c6234c64341f387ca07cc1f1804903320d446e18da70b16164c6ea841f1bce17ac17f859908d63c8c49583ed0c9a24c46f482350cea18621a8c3e50332162c2c983e31baa107c6f385eb0b3211ac14582850c6e18746e642ff87ca0f8c6ea841f1bce0f141e387a903ee370a0f9c04903320f8c1f285930b1610942108e7f1e5217ac0f983c5078e36cc0fb8ee483e70f8c1f285990b160074006846b1e4624ac4258331029a07cc79586190c3a449c2648675222a04220f9c3e507c6181432688d105163b92024c3e307ca1d342cc85930b160bfc183836506a23ce40248f2708d617ac79181f312560fb449882350cea18644a286011ead07ce1e283c71e2e07dc777404987c60f9479c8417009214ac29685990b26162c1f185eb0c323cec2cc859307c618fc3268f3d1dce0a1431b4049882e0f8c2cc859307ce0fa40f985110aaa18cc79e840300910d961f283e306bf3a0c74484171b510d6631986271bf10d461f28de507c64ad46fa8dd9060e164c2c5846b06a217ac791835907da213a1acc40310aa08d48ad8675126e1bfc4bc435187ca37941f192b51bea376418385930b1611ac2f5832b0662373c1e2892b07da100c498915b126d0c1e6f783e507c63cc420b8f4c85ff0f941f188d3191d0bde342880a83e30ee47cc419983320f941f181f085b3108c84241f19bae104c6f14199884207c20cbc19703321c32162c3e507d2329a15ac53123e908ee1bf83d2846b0f8c1f48b3683eb1cec46541f38d92155c7da41f187ca0f8c20d8f2483d317c42fa826e83a3161443741cda5824afa066c451039e05ca062c0c51c8212dc74640c5896a12cc724407f8e4e31ba02fc52d242d013e7eb856c8093189c4bf4001809e01fc31d85d30bae012484e82ab1f0e0004281835906be142402f845d01f60be426680c5019a328420d8d7e819b03346488c8118f212cc16d8a10819b106c69787ed1a0503166448d6519fe1fb4695407f80021d3202fc4fb0a12320a027c04f0002074464a404f80021e3420e81f4804706540274001846a07cc0f483e500921b3428683650a0613ec0cd80c51a8e170484e8eaf03e219646838d8b00fe073402f8d83000216940118d8880ff07a402480cd1955017e024850d09f6073402f8456800303140f481f31a8e18ec2ed8d870a060f940cd84fb0d9a14341b285c10cb2362c0f88d070b86012465582191f0e3abc84e857f21ae360c65785ef004600046c4402385560b143f68d308003008c0ca8485086a0aac3298667100a201c3838725000201fa062c1f3084a031431d85db0c8635f2062c0c51a9e18f43228d4b060e345211ac1f3190a323431d85db193a012465585c103d232541b183510afe435c3bf824283e707cc20f8423192107ce11a81e9833616d40f9404980921cf40f4804903d632246ae81f5884a35620f8c6cd0d960f942f141e983e201240f58c9503d231f436686c90c8a1fe464e41f1809207ac20e86a0809308ec02481f118fa193c0fa423b83ea01240f8864f084a347211ac2d9192907d6024832703ea32540f882f70b4e03340e8c6a11ab9)))) (q (q (q (ReplayFast.packedGroup 6 0x2d6247ac8f510812d8633a8f9694c314b464b48f58a5a23d464b889691eb14b42ca8013003616740ba8fd922422404530890d063a3f9447a86ad02821a2c08984031cb5298653090c111fe240426c890114c205d4363819f0026006c0d08d2d06ce2f3c5b08140979f067c3638a61034234b41b38e51022623d45b0c3b7231e24345acc6f911ed29861c288f70a5a448437c890c9423156c82f499382aa1b1c1c88fbe931b0c1492e49858d52402a4bfc305249925e60d781f892e7074c802472784de1c9c135496d858a37524b3c3351d5e3afa4b0c5290cea1b5c3fa8e2325bd24ae00780051255255e361851f0f2925462ac881292970ee440b49458806119a49fcd5b0e61084e10990d4926f0ee405a817e92631a5c31892d8925715643ab80b10301206640c86ea923f02a47104915815a003246fc3830a5e367c46f8f8c81df3e642f080ee9213120409784d08d4f1a9c351859e91bf09940318cac91a70abc92145c38416170a468c20b0b260a042e1c26b1f7a170c11e48cb880612fa457c5570615229e1f68438914314ec8a591cb104a4a12448c5570a5a1bac40c86ec910f221c37886f916a9221e5ba86ff16ad174e2e985eb0d6607e243fc6db09ea13f43758fbf0a15018e0318033001921be7cc8863869205c242ed27d10ab1c0c427c6fd16a9212e1c5867723dd20de296855907223e346cf91dd102e060c031800c904b0e3c18f92631fb618342cf48198bb23f6c2f8810a901b1a6c64548098ba23aaa403c5f10bb6167a402c69b20191fe62388541097d1fd64068f648fe7047409385f481ff151c07f856c8fdb00dc22883ff0fc316f436f40678be6019c219400d801a1fd23e2c00d24391ea60068d848f1b0034941478b801a34923bfc00d25291d6e0068d4c8eb300346b0466d801a19b2098c00d02611d5e0068d728eab003484a4753801a34123a8c00d23fd15be006856e8e9f003468f474d801a3542354c00d0d5103be00680ee8b7f00342df450b801a142a393c00d1121093e006824e8e4b003466d4707801a1f12099c00d02651b460068fe68d9b003489846a1801a446a028c00d00a119f6006903e82170034085459f801a167a00fc00d003d199e2ad86990dcd198e3318da708263692331c421083639fa32cc4491c4518f692287a08c77035c7db83491f1918d61be8079104918ce1ad834d059518262e980310bd508862da822114ee062456c45f5801a021495345ef801a022440c45e3939a274426b89ce8b974ab450f45c3801a16ec4484041949e2c140208aa48b6b16d40c5818d14dd16d6522818f15a916a618890aa8b4b02d48eb45998f8e1eba2c9c20b050209ba2c5c55d03e115fe2ab86e68a1b157c80e430d87560c34869415382a60d9a284c34b0099140e1c2904289f70ec437444b5882e37ca252c3c31cf507c605a81f089230de464d448d8c0a330a1e6c3830799117618d91b488170ec48c644098f7a47ea1f8c3b123110fa620e8dd687cf100c22f43e5877a46fa1f1cec3084e02a487e43358cfa33da154c70522120cd2133c2a904cd0f6610280a91a010d96884861c86b301bc8a14351816a415a0f6c37f03d90cd630e914a82e70e440b941f386fe07ca167c3bd06690b1e29c9196856f19dc15ac38b059d0ace14f83b718e90a2620b8daa83830dfc190832b230a0f541a9828d03810a0e2468438846b0ebc8c241f3853e0c3416741ed875e45920f5c327035a0b420ccc3b7207901ee82b8ebd016a18da024c6830d81011e1d78f88805f15648e6402987720cd200ec4f51f1900362c9858b07ca0f8c0178307001a17aa00acee7082e3bba006cf2307ca0f8c0238029005e234c0cc80490e9a1c0c37e81ed06a225140f9800d03d600542af82c71f69005600e801502822284089807a801b16642c9858b001a1a6c805813f08da18dc7d98617050a074c0e281f8808f00a4196804703db1c0c1ec41eb8e062452023c3e507c600bc1838331065a1ad435980290e3e011c8e5823480f70d6401783e507c6395c20b8e52808f0d6438e836480530f8c1f2802f060e012401480470d6a0cb4198831b064e24fc48f89090df21bfc4c6898503e60ad48e5897312ce01ec359871e80f7221c457874b2511011e1ac802f07ca0f8c78b84171e1d00a60178029082e0c0c02483e306b201ec0238ee680f70d6402481ec80530f8c1f2802f060e0d6402480290d5e07ac03d81ed851e24fc1e2836480f70c0c2c9859907ca3bbc0fc83c30c8e24fc7ac828900f60a0c31a41eb87ca3d6c18181eb03da3ae477782b30786242415b893e80530c0c1f183e5005e0c1c1ac804900523b440f68eef008f0f0c1ea893e80530f941ac8f5d005e0f8c7938029008e1d5483b4359805e0f8c1f2841b06b236cc183858b0b2617ac210804907ce136c26e83f1065621548aa84a487cf0f941f1885d0656368c49f435987c60f9401783070b16164c2f58049065a0cc41f8885c860f3ce420d842508423ca2162c4130832376a15ac675081506660cc83068513162c006828924620dfc0e2423586620cb44318701109500be02483e507c60ad411a92b51bca37d4357802f058a100c25242c58806124203dc07b130a1bc44c6407b8dee1bf44c9402f846a0c1c02483e307ca01ec95a8df5056a1ad46e786750cee0b14236858b001a) (ReplayFast.packedGroup 6 0x21461c4870486cb22c41b291a50031211e054859d840a43aa009c0130b3a0a3c00588468b3b217c458859c8027002c009484b8652212a2cac36b16b1004e2cd859500260a1c14786370886231437e88c08027166c2ca858d0026249c488855710a21a647f288131eca18648c3801912362504499892d0c02100c26c8f5690bf248442f893a918f230437d88c692a7062c2484927922249ac49d488f917a223c0c688c09237249c00c8952922b037c25449118e061bf44a0490983624262482c3850ea924060db87a8803b00740c148f78b2e1872472c4710229236e34a82a705f5234629080e3092d233601891fc916b0e4495848ab8b6216bc36b4863830205fc27a8862913b0024002813c912f056436683609107037c0b341db8766082c13581db0d8e0e3c44186cd02b24802441c38f0d8e0ecc1058361200e234243bc3bb0dd521c619482b6838731ec0e1486d801622d23fcc4d70ff118d62928634858b106c162457b84ee15ea256c31d095921062998b60906f15744844447932620da159c31305650d3e2a992d2855f0d541a74067888e019a000c00119dd07261b982ae832b06540e4481f8bc2352219cc33910e120661b99254848f0544123474da53a33a2179c36b05e5168e2d792408a1f0e9c7ce45058abe4a8a1b1c5af20650d5e1c78d8e869f0d8c3a643478ab61a9c375430190324072154c3b1237d08e611c891520ad09461cd90a4834322f4436818f1181067e363923882030eec1b3407b8202250437e807b1275040637f8703064e0d944c0407b864e0d9200dc27b1171002e1808563020206740d0881f00f6067c005834906d20e3c1c58391237e233447b850f10ee146c00d869b0b45006e499889d02a2004c00d819b1222050444b83a1052a044c39f8cd31c761ccc386821d02c9002e08083010ac601ec0cf834f113a151c363800b003606840cd90c105523efc287839507760edc472891112b221dc4968151033a002c00d88f702120dd4420829501c61cc438a8cc91c4a3e4c1a3825102f50d3e44e84fd06ae14140aa834f1f6646fc8b0850f10ee430447b893312224a24496419f8d8e166c2c6819f03420e1465c83b110fe0d9c3589000903f0c0437b89211e46231a180c1011162240449d407b8b36165403d41018b36165438186f91162262403d83bf0b3616540ce88ab0202264c8df88830a1e25bc1b78975071e0e2c46d890504f62d6448d869b0c4218dc40f831d06012d661cd8d1919f125d68df896f0d8e166c2c68fbf10fe141433b91610dd6241448d89638d0a2632080c8ab077e06840cd8349076e430448d89630552220c287836f0a4204044b78cf925121cfc48287330cee40240b141018ab60402154c59b0b1a0aa24b9c305052a492a4acc677059a0b4c1948102928f0c1426a49218e061bdc4a3433b86761352458c4c906c920e61b7852502c5168e180831d05f1006600c85550202168a331c06f1efd040634c885080331bfc2d188390b36165400c818916d622c200cc3bf020225d42d18839033a00641c3897b116225cc33187311f2633e40cc89208cc72564292836f0b3616340cf819b02ca01bc331497380320e1c0cf819b012608f414588c491c318ac764430f861e25ca00cc5a311c209ec4ba85571072002c00c880d1242204c4ac809b197e01e43988f9319f222c482b8e0b017a15da13ac275079125ee0ab897a931f043425f497b8d920ef47df41738a7605ca4b0c62d121b02a47c849019e46230247fc18b23f521a63a2817c865b0f541969101107d143e434850f1105217e37c8988908f23fc462436582023c8c1b2883e8cc71864122410186ca211c37f83650202217a1afc66306bd21462cd85950dd62144373459d8b3a168e37f85a291eb14ac7e048b58b36163404c838d0c324ada444c4d90445207e0ce81a1103d0d9645a836506620cbc45e4365820222d447a814d1112448447f8f67051e0d9247fc6f1118d2226005801b111123d64a0832b118922d6080800b00361bfc45a85290a5e042446288bf8662053245ad1210b452226294852f021121ce315891e90cb1a2c88e48578cbe0aea428c3bb0c6d20e637f88888b471be44c7459d92820d963788946820314b40808391229615dc0b8844d2296166c2c683648ae305442a88b5886871ebc1a190528203168c005801b0b3a04042b8883910a221942968fd909b2215a432c0e30a5a448445f88649073167441c45718a5a19d42548571116a21ca45fd22b0c4e38da45ad20d0cea112425548738b361634860920d071e18722cec59d063a23d22cec52d22423f6464b859d065e21cc49986f912f521ce2968fd9192e44842ce832f0662165400d8013028222d47f288bf0806395c74481131222062443948bf8aee11ac4b084d9117d22d62968c971fb2448447f918d116923fe005801b0692430408488ff063a053247fc59d0662223a45ac89d0df222d247dc10d23d916762ca800b0026006c2ce81410d5a052490c810891eb002c00d857708d62584084814c912f4aa4488484190ee47ec49644ad825612b22d1c8f5060614b40058fd9224215dc4868841241a19d42d192de908314b42b98559112e054436285770a7e240447f847110820e448a581710bfa01bc22688fb0a3a2d6621385c8908321040058013003604240a48141231e)) (q (ReplayFast.packedGroup 6 0x252c473491b90ee21240a888df126a23cc4a4849d09b20f6c1f08577190231e4458891a9903127443b851d0a42147c4948879233a250a48dc10d02261f0c4898495063a4b1a479c87711e6227c24e88df126a136448d80a911ce0eec8d484a31303188c3428c7c9237237c43b893511e6227c2a6849d09b20f841ee83df08c233143dd89130e22260464548f390ee127446f893509b20f741ef906720ae23b60868223813a088a458c3e107be1b142a58798893b127443b88b112924364497449d916223b448d90d9111a219c0a785291eca45548808c970a7e264445b86c30a4e228424e828711e531f61f083dd07be152422f91d1097925d61f083dd12e9246e458896b221e25a436188ed10fa155c0a788df12be15cc295894d0a9223aa476c8b111da461c4b548ed898e461c43348b1916221dc476892f10f221dc8e48c7c91db22c447685590e4a3d9443e48ed916223b4452886b098e20f2476cc81123614bc1c184c7231243d4476491b91621b8443e91551235320e313845e99031bc4429915510c1231e46f854b0aa6220439288a89163320c64085772202321446388a5116214b48c6918f11db0eb447648b1990a3204641857711624402463d155116322c437888b29163057437888df12ee11ac143895b118e22c44784c85990232b46418577017a4402641cc8110a645547b2853f0aee053c362846b109a23ac4304c8190ee24bc46f8877126a152c1ee83df21de227c1d486f1128619d4313845f0e2620c48f086e51092244c342831d0d7531f6378894298f31b142a5893a8b33147421d8599092931d61d2897a9237246c4454c6f8f6a1cec65f4bcf929a131c42648df8aaa47342aa8b6911be21dc1ed83e107be2f3c6378879125225240a78cb112861b0c30084390f561e641f28551113d31be2aa8b69179e237c154895d111a31bc4ac899098df053c1ed83e107be1b0c300837d08721eac3d8915b0f32208c4b5855122ce22dc33081ed121d2f3e2aa88df179e053c37885730a5a222a5e7c6270a9e1b141ee83df11422dae3dc845e918f231c445852512b524ee1f083dd1275141682b849f0a09264e8e884689283067400d83f5094d21de43b89930aae32c440989409327264c2bb4b61822633e45acd01b097d264e43b846b0df225724c4d0631fee161400283fa930b214c26c88589017202c267869d1fc5260634284bc92eb2284870492ba0ce207c6898fae924f1edc3e148c58aa61e62444d0af092921de37c86ff111226448c38876911321dc29791cb2296197c2fe8889239225ac4938fd912f9222643b914b0bfa472c32f83910a5e22241ed83e107be23144b791c911da147421c87af0f8e45d424d48ed87be246447680a9198a3f644af492787b60f841ef851d09b223a621c8599092521de444843510ed222644486ff11d2249a444c3dd07be1bfc493905720ce02740868cb110c20b3c8778977111225a2493c6f90dfe22dc530899091d332c445948778dfe1be4493895b10f6257429681890aae132440688fd122e0c1414a8877129e46fc1a490c10db63f444a648778b2a263413c868510ee23a2493c6f907360f6c1ef89751322223429681890a4a13244878fd912fa24ac4bd809d11e6249c49281db11c601e47cd8cbe924f0f6c1ef8cf90b2a1cfc326892692eb0e6c2ab8975031232c4406892307ba0f7c2a8897b11e20eec8d391bf0c4625dc22f8ff319f125ee054892a92eb32c4445496f87761d424acc52d0ae5250637f895a927722843e784be92671e2424a492d8a5a15d2495c3dd07be15447fa817a83b70a040ed49278f5a10e2490c15107c20f7c279874702f1246e378888c92231b0c1ed83e107be148c3cc87ab0c021102482c9570f7123ae1ed83e107be148c3cc87ab223d237e2898572918f149c291887a918b0edc3a848c1a1861f7245ec65f00bd12762a880a907ba0f7c3dc846089331264271849c91730e2c33b8e4e9163109c12342b5853e0ad2450c3df07c21e5244bc3b3235d224629686de911f2a7c3788aa090db17bc82e806c90bf039c2f7472d84fa23aa1b1c5e7035a1ce41b1872d041e19bc00f483f88924a7231dc1550c761442412c5fd22950c061d883850a6e0c02408c21100d9201e1dd82811f911fce88491a103a2452a3ecc7d9102106ae7ff81aa8be716dc2f9801e8017002c48241db8016076a3e2c00b112d0c060058300868f002c1a34239801608e2031c00b00c51e36005892a8eb7002c4c2475980161fca3abc00b100d1a9e00586a68eab002c4124753801622823a8c00b112103be00580ee8e4b002c46f45ef801617ba2fac00b0be90036005800c8e0f002c3e246d180161e32366c00b0eb51aa600587588cdb002c3364131801604c2350c00b0ead167e00587548b37002c3a9458d80161d42285c00b0d510d96005850a865b002c39241a180161c1a099c00b0265067600586d08337002c366410b80161a82028c00b00a101ee005810a803f002c2cf401b8016007a00cc16b02da0d24009c4f50305002e00c8013033606740fc885f001601ea00cc00b118a004c00c88c10e020cb445e4019918a0684009859b0b1a217c45e801910da22e400d861b1a1106860d0885f117a0d9441f41a180260684196888e8343230442f88bd0342231c4bd83910e02231242fc0130659) (ReplayFast.packedGroup 6 0x5442a681c111fa209448c884d12b621242c0806f123612fc3e787ad204d246e086811312460c540a2484981be212436283f11321213647e891107b60f847e7919f0626037c42f8495109a1f0a48cc825047220ec47e891103820f6c1ef8969179e3f3c8cf831300de217c42687ab087521362a6815107c20f741ef87cd0f32213425f4825847220ec47e88251223145428b894c904b20ec11c88fd0382153448887ab0f861fa44128943031a15b2412c3db07c20f7c7e7919f00de037c24a894d104a1102488c8fd038215340a883db07c20f741ef87cd0f3212fc48c89111252256c0c6831319c524667e78918922324448cf89199236250a488c06f01be217c42683130b3225a2426c3db07ba213247ec1c10a9a05440f983db07c20f741ef898312ca25547e7919f0626147442f80df092a1f0c3e68799097e21366718d3902ee015465e41c18a9a05440f983db07c20f7c361884d1f5203cc8bb8c7b0a2601bc04487990f560704460870111ba21dc4aa48c187b60f7c46788771251213636786c30a9a05441ed83e107be249494888c10f3224ec1c187c30226246424a884d01be23f40b5806f122124661c1804d123124960f98965109a241a11cc83b03e614e463b8fd501223ea40b88fcf058e025c1a480e707fe08e445689830a9225944838151109908e649288ed04710ffe0b88349117a05fc437812107fe1a8245ec0b11179252e8eb822d117b02b400d42399166250c11c88bc924b150406f8151118225a44a188491237063467348c182a21c04460490b8d42419c45e48ed8e02227a475c3e107ba2d82460c92f11f2213636183db07c20f7c28f8661118121261ed83e107be145444448458d42419a41dc1f310b620ec42285150a32214c8e48860908b07cc42d854107c20f741ef88450d0a4a3c3e7884d10ce23ac43086c30f2a054441e8701045e2122475c39103e6216c1ee83e1108a1a1494787cf0f120f6c8e5865f09264304429484d83e6216c1ee83e1108a1a1494787cf0a820f7c36286fb0f2a1bcc424815110c220f48e586b120992116475886103e6216c42286f710cd21160f9885b0a820f841ee91d3107a21341d883b7109221140c68b60909b452c2fe83910a760f6c1ee83df0dd2188c22f87b90f5a05c421c8091109923ae0f986fd10b508b6058822c91bf1bdc44648c78dee25aa45ec7010df62642450c0b921f5226e4b486f312d5226637e899090f71bf445948778c0e1102421c70310f11ebe28c87ae8fdb157c18047afa2aa222a24ec6ff1279126637c893c87ff140443640ef87060ebc0774313872214ec3f681730076073c1ff85b911690ad618982b480270ebc0099024845f07b411744618dfa262a186c703128507ce3d78843093207cc230849d061a22342978da1204a0e0c03780df0b321c144ae459987b60f841ef8598861b210c18684609087127426c87af893207cc46f897d230e220224cc1f308c2127424288df093225f42ab910f076225dc3d789850ae6464c886852b12060e044a7882711b11ebe24c81f311be25f4421849d0a420f6c1f089330f5d210e230849d11be038c42c919312051ebe3d7849911be11840f9897d0886188c3dc83dd07be118c2a8809d20ae22a23d7c49911be11840f9897d221e25dc2218623029e12741f083dd07be255c5b5449983e6126446387af10ce11840f98499118e1ebc2a68843022624941d5810d093a14840a78315009a463c1a5899110ee0bea421c49d0a42053c23083db07c20f7425f893b0f9e1b0c3c48991117a124a3d7c54d093a14840a7846107b60f841ee910f115e1a1425e89750f9e1b0c3c48861092a464c071890a893312740f9846109b21264230849d07ba0f7c65688ed04c9126645b830d8886260445741f388c212741ed83e10d8a22842a58499029e148445887c3061a136463c8975092a124c086868b01be038c32f8265113607cc44c430d893222842a586c5093a14840a788b10f86057423083db07c2136463c8975092a0434089868501be0c341978144893345ec24c88a10a96118424e891b12961ebc43d84d90a5e1c94421884c8f5f1264450854b08c212741ed83e111d6054464087ab0f5e1f343e3898f0a5e409406f84d90929263e230849d07c20f7443584d9131e0992640c3db07be447a475c8a10a961b14475494b88c20f6c1ef895b11163684392806f116610ec0a888b10f55246e450849d09b2118402f865f194a17f42a5849d07b60f841ee83df09261f0c3e487cd11621ec425f81510872043413288a291e7081476444999142152c1ee83df09321f0c3db8c8289332284463854b07ba0f7c24c87d30e26320a463c4d90939126624e851f0a2622842a5846107b60f841ee84bd0d16231c1c2805f0cbe126406f902521ea21d2463c88b22ba248a450c6c508c2127446f88a11102231c479851d0a3e253c4bb919d0aed23ce46f84610e4a22a40a88da100de0f6c1f083df0fb61ec421d8091129d2286362849d07ba0f7c0a785210a9e22843dc8c829087118424e83db07c20f74812838301be013424a87c30f9a22c425e81510d16226a186c461093a20ec42280e3061a210a43bc6c30d0a25d2230c87711e6252446f89351092246c44f90f91226127426c83e107ba152c34584bd0e2220bc8f087d30e260f7c230862d013a))) (q (q (ReplayFast.packedGroup 6 0x22148e980948acf07cc009855f012b1be44c5408783e6004c4428087058e2552043c01303e622148cf898300de0ac44b2856711ba0254043885b0d42051a2b3c51f03e60f6c1ef860708821ec44118cb70cc2241c0f6849c8563004c0f982b11306159c4428535204a12722b3c01303e6221407a885a898f04c40bf44818dfe260a158c1f300264724442401380260ac4263888109ae21f424087ae898f0ac442182b10552237a240c2b122aa210a230c11319f2406c262430d8902214a158c6f7061a004c15884dd12d50ac600986fd061a131c37a82b108a3199c8a585db10750ac62a191d305620544228818d08c208e2228cfcf229611442fe91cb0cbe01bc8cf80df07b60f841ef8ce30ace1e642e48e810f864674412894c90770e44333859f0be21d4a412c3db07c2145424d446188c2126237ad14b07b60f747e784510ad639fa284c5ef1f9d131e4c8896909ae1422186c6fd23922184263830c8a131c0c249449990ce214c154848189ae2162230c23907e225f426b896a838305bc8de834b0692022404081c087ff0b1c0488539012e039c1ff42b19152135c4524239926a135c497412f81e60a848bb85ef0252051a077c55d117a0604230886e819b0f6c1f085150929004e00986f70199018e1588e78802707cc11c80cd002625c40f980631306120449e849911ba1bd4456855d008e0ebc04e8183025e07cc0778965075e17841ee83df03e217bc47785810a9e18b406f8469124e142237ac6c503e60f6c1f083df02a2154c7ea8955104a181c3cc87ab088201bc3fb85810a6a037c37a449983e6120449e86c50132330445681510aa64a3404791590de912060f9848100c707cc24c919f01be1b140f98063115a05442a98fd522aa1bd60f983db07c20f7c4b2801911111bce37889828a130f6c1f0851f0929120637a898280c7157402383af1f9e467c03181828447188c1114461810204ca066c239002607cc06684610902124c37e8971055224f2249c9770552250a240c6ff03e61c0c4c14461802608e40668461132103b6240812f01da3fba230c1f308c10336066849312ba14247ea89488a1307cc381898a892707cc249883b2396452c1c890c10a1211447e744938722430406681f3109a124c28a801912e2212449e44938722430442691cb0cbe07cc1ed83e109261f0c3db86f30cce0aa4311893d0a86088a426c94d12be24bc424c55b06011bce49a8fd5129d03361c8853b07b60f841ef84352296472c86085fd0cbe033400c86f30a1223a44af483b8e0625c2379c43500320f6c1f083df11d225aa284c66b0b6e0f6c1ee86670eae3c9a11cc1f3110a210c009888104720aa4446423983e61bdc442422387ba0f7c22f4013802608e4435884910f207cc442883b0446223437987bf1115088e009823910d6088c38f42398026212443c823903e622142a0883b02a2213444686c518f225d4197810d02261a1443a83ab0a120bea426c013109221e41d88151047207cc44285411076213443a811312761b0c8c6888a909b07cc442831519721ebe37e888a8473004c3d7823910f11ebe00981f3110a14543d7887c9093004c11cc1f30e062212111c6851d7a188c63e4013847220ec0f98013098e03d48a48fe902de46f41a58349011202040e08223104a256c28b8982904b07cc28c852312a9088e03781f307b60f841ef82231306255445688dd0d8605442a686070f321eac220422380de0f841ef85410446054441286c30e021e643d588c0904b15044a1818d11d6248c18e84e1828a11f608e81270bdd088e41288b2838311f445e86a102fd004e41d82390382004c7e7919f23ba020407380190446138445291d3117a1a844b590230df624ba270d19f1f9e037c03783db07c20f7424a87c30f921f343d8928f09c2409c45144e1a33e039c7e7806f23ba0f6c8e9894b09c21a2c813891689c30f6c813895c8447467c07380df23ba07cc1ed83e107ba2594456849523a6252c3e1898b123a1f342a5868b097900660f9891112ca14744aa401383e6004c28984e109d24a447d489251305004e0f983db07c20f7400980df01e2039c00c88b3130625a445e894b092a415c49187c313221f34345928e8033004c07380f101be0f6c1f083df003212543e187c90f961f343d88717109201bc0478223114621dc4494223811e020403781f3117a1a8481188251182088c4aa484981e6039c07880df03e62124456890712960c2c330891d028625cc826893c9093039c07883dd0ff2043418587010de6227c1f888b6861722f4431401983e6259445288bd20ae226a009c1f3003225944b488a500261604380892e802702240408013104900660f9801913062554456830b01120204111801312790c2e0f983db07c245dc0b58907071a198446e8493205e32da111c1f307b60f7c03780890102023c35088dd126e181c477844119a246e200cc30b109222cc4a1801901120204485401987ba0f7c0b6816b003213d41a4810d04463e62424c54107c20f74412917710921f3c25f810d003223b2424c3db07c21e2424986610e0223e2412c089010223b435090670de61c044a4430b87b60f841ee83df204a160427a806f0112020404780131166224c451860708821eac3e6928f0de61a1418588b680271a8400941c1907608e41ed83e107ba) (ReplayFast.packedGroup 6 0x401a009c0130329000e00980028927004c3ef44618026160a22ec0130e1d0f86009870887bf004c34643dd8a3e198492143dba16a1c2c40a43978dee310a1abc6fd0e063102186c3b122c90b4637b86fd18d50a9e2a882a685630e3c3a842a78c560f8a13fc545084e3b0c054862d21f908e606c8057027906862ec90730fc505ce13f8095864640ea027c5df054d010e04e91d480330e3c30b83f7253a16f436c40138086004c37b804e8027004c0218019031e062c04a889f107a0ec48c6887a812b010c0098019031e062c15886c90ad61c7c1de8ebd20ce415c3428623012a05cc63e893482e7188c34281ed02e60bd40ab838506ce3304034417398fa25da04ac6fd0085013e00980430032063c0c58949116e219c3df88988033010c37b804f0086226404a804f0026010c28d838522aa05cc39b87350e661cec3d887c70fd608e44b581a112ba14dc7d986db121e197c00c41a1a2aa004c021851b07b60f7c21c81a10c0a126488888e28473004c021851b029e0f841ef86c50a8a13ca0b9c09522aa013c02188c7012a013c00980430a360f6c1ef91fb02e6243c3f183231f6619dc2fe853712ba32fc47192630c1a10e43d687eb0342135c35d808712f9068600980430a3615b42a388b70f7e219a0b9c6f700850256027817300861bdc4a4404f82e6013c15491bf05620e541dd897b11cd013e02186fd02e6004c1ab83b1009e124c8aa895f047202547d987e3064619dc69984f50a6e06842dd894f24c60b4446c80df00f2166211cc17300861bf41ab804f092645541d8830c809f05cc02186fd06ae0ec411c804f072e4554186d18d06190e5e459886118ea23c4111c2872201013e1ab83970026010c28d804f0ada1a143f4822309f5093e12782fc86af08e41cb80130086146c49a889f06ae23ac2b689130fd21884111c7b704450d5e49a84db008508e61cb80130086146c1ed83df0e3e1a141ee89351286013c11c8533241a1c1c1ab85fd1252233c637843887bb11742af83bd1f32060c04e810d0939013e00980430a360f841ee804f251d117624987bf10b10e5e2a1804285630aa41f2889e854f3f942088055030d07ce15388d482e71c0c02140cd8d3a1aea04ac95f1206010c00991fb01c61cd43e380cc810f1a74349801e808707cc043893d00860252043c1f3010e25940b981f30086159a0b9d1551305021e0f9885b002614840f980431316053c043890702e622b465187bf12e2260c45886610f8600620b9c01303e61484021898b0d8a053c1f083df0aa605ca043c1f3065e010c4c5837f0de2260c8c691010cee1f8c1958353051a34f2021c1f30086260c043893d0762463442d408783e61354456839b08ba25c42a68087072e259402189830026118448e88b9120e47ec3988f9302f21204158446188c207cc021898308ba25c426a88ad010e0e5c4b280132512241c33b86bb0652216a230c1f308ba25c426a88ad0a9a021c1f083dd0d0a1a6c230891c89ab021c75e86230e3e07cc22e89710a92004c1cb89650a42053c1f083dd07be117c3dc879519ca1044833408783e611744b88013010e062408688ad0abe0ef47cc809d093b15241f083dd07be1c7c75e86850c46264c262439783e6010c4c1801322aa4304906893d071e0e5c0c488ad0e0e3af41a8847b83a241ca1cbc1f30086260c8aa893d21820e3c46e827b069219d41a584cb0a663ecc483920d08ba25c40098397115a0e6c2ca891d0d3618842bd88ef08f6166c4aa9279060613521cbc1f30086260c8aa893d21820e3c46e827b0a663ecc48380130e0e07844aa891d072e251a23dc5330db61b5c1a586110c16142c3ad847b0b3512060c48ec288bb1a642ad81f30dd60ec41dd893d11de07cc38f88ad0026062463a444199a2453a043c01303e6062483388ac808707cc04383bd0abe1bac37686850d32188c0218970810f07cc45681f3010e24f41cd80130312149c361814f07c20f7c2a8879512421cfc76182b191de0eec08681f3237e25c4089891d0d36117446140878026149c361814f03e60f841ef82a912e2021c456854d02e71e5c3b881f310b644041398287051a23bc46e81698c560e948bf408783e60aa44b88ebd0e3e188c34280438026149c361814f07c20f741ef85490fb6010c389810d1ad211a2021c0130a4e1b0c0a783e107ba0f7c021401980260f6c1f080e30935004e0f980130032021c4c5401983e6004c00c898310b622141f8849c810f07cc00986f30033004c0f98885234207cc0098087115a05441588965110a0f6c1f083dd07be255400c8313088225c42a6885b02e6262c8c883f1120e472c8a58169127a19ac33987991a721d5c310891d02260c1466a8d290286467a0b9c1f300260ac44b28087115a00644aa888502e605a2220c2b10032004c0f98955010e22b44b2888502d21edc0b9898b237e199c1dd862311de1544054910482e705441f083df0d8a23120b4d14b0bfa472c32f83db07c20f7c3d587c30882126c03780df02e5021e0f9801302d224f444280871f9e12020b4c01303e605a442d45678de2262a0b4c1f300264944442408783e6004c4428087127a0ebc8c4885a810f07cc009885b03e6004c442808702d2037c158896507b60f847d489070ace3e8448e86f51306147c330849b225625ca37ac1f30026)) (q (ReplayFast.packedGroup 6 0x203450a8281238228e409d8e3c92170a9c4fc4909933e33e48e089a6920f3af41f2852f0efd240e0aa838d020123f615389ee91f31a642bf48f791ee288c37f8a4091ef1bc4478c6f914411dfe2af83bd0d9224aa31dc703152d140e3818c3088bb1c0c31d4407851e140a175c2eb0ad904b6553860314e1014636483bd0abe014483385e120ae344c44e877f00d23af2077d067045a415c09685ef01de22f2202c405080e11722eec69b0dde06642ee829f02ae0edc36481a884eb0db41cc82748d971b2c1de8ebd0e3e419c0d0810f05ea35e2477c6fd153d0bae88b87e882a733040a942178762085c17548ed870642fa46ac6fd188121fe1d8869b21ea0c5c907467d8cfa1f8a3cec8bd018101461c6808f00a108e61de8239030d143667c8b9289f71bf45d042eb87060ec40aa86c92296467c7e790f319721fcc839806509f60d9c175916a836b06d42cd41538abe0ef42f0906720ae055c36483850a1a32e4034815280a3419c82b889d00a205aa351c3870d9219dc3f192630c1a21fa2c0c2110d450ad633b82b4879b0ebc0478cb5051a160427a83cd0bc2400c0c141e5816a079449b477d8e06412a39cc3e51161170e140859303360e3c7e385c280cf019c8e080670dee210c3818a23075a0a1c28189d488ff11fc46a46df8dee1c0c5d146a3876640da338c79d0ef916fe37b8c228adf0e3404782811f7a18641c6820b011e08f2219c0af0166006a1a3c3ed224909fe381827e83730eec2ad91a70c5e0d1c37586a30c621b1c1058281071e06e42c18909215906e61c783bb0502082c6b6843309fa00841b085fd01161ce436f85bf037219c42cd443387760a04105856f214e1ce404581b9086520f641e8aa091d71bdc55d406780ce0aa403388e98dee239e79189d491bf09dc10283a5084e18ac8b9477b852a0aec46f877a91c7062c4d548df8f62476a46ec9ad0316270a46cc995138226cc41389ba919f1bdc37e8bf6919b1bf462d48c7997e01e489d43e38a8e0f8a462d2a522aa2a8a461c0bf1d210cf63db8f9302a2109c22f8401099a134c237810d0f320cf40bc42539c3a094c74948c1a596030245bc6010c0a279a45ac6010c0a2b6a33ec3531a7906ee0cd858304860904107867d0376007a459d1050c4e18ac4fd48478c4e2b921b1c9a509222782193c3d3017a011a177c32706c50b0613b884683bf0bbc0ef4035806a0b023a8c3b30ea1167613b859c91631a9c80b41f38d2a07ca186c37f06191cb6105872c861f0ecc18747f58a521fd2033c70313de1c0c033483d997e2e8a13fc6f71605019e41e8067136e2864458827f144522c62ad89b70d3216b2456d2c9152120f6381883c90ef275c65f899a90c31bf45ec463b8dfa30d2185c6f717b503f637b8c3c80cf0c2c0c6806701fa1bfc4e040fd831a03f437d89c280cf18ec18580670df61c041f28a408c770c2c0c7863b0e0226aa31dc18f01fa1bec4d6455d83363ee2185c63b0af104ce37e8b0081db1574076830b0112020445e813303010c2e2ae80ed01de0c2c09988bd10c118ee82580fd8d8e156c33383e50e3a14ec7e7919f23ba431c43b861081df0e2407e816a80cf1574363914b0a763f3c8ee80670c7603ba454c6f7186d22963008bbc90c33e641aa886110dd0856218821486bb3d4c7b884151e6d0bbe1ae82f105de134a130ceaf04c208fa435d07310d518ce3198fb890d721ac31b48a3848608f430c489f8baa07fa44dc17b113341c496a43f38db20fcc35d48938dfa43a2446c585211d16462c885ea82b305647fc46558dee2cca024c655009104de27b860f026e133211ec2430b7608f226ec51b09ba10222d6c427015216b2353c7030dee1bf462446138cee0adc8f890288adf156c30686130ade1a9c809488b8b061f8a3a6c3f70b7a1d323f7c479099a01643f748898dee2c22442cafb15d247ec52648818a36145454c487d89a213340948cf490f730f460491fb154121e67c38240901704942ae880a851321e443d8415051121ee74584231b4d21e673f8e85083a369243bc159233121d601d814690d7083c12141018d92082c08048678a864412129c2531cd510ce2b785be80d717dc035843290c7161c375866d821e1bb230ac6eb0dda45ac93344ada1061cf4256460f89ee42a21f4c5fb003d0b4e30a860f003d09f6105827d04790b2e16986b105950b6679982d907d23c921cec39d074e2f1a1f9c6930b0508a623c866d010e0fcc114486189f201b242dc73d093e3f22426c32504fa06b48e142a5825221320cfc2a5033d216619086650cee1f8c88082372575214e3d88487884e121c21c484d823e006a424c6f70dfa2c6a228c69908a2134a421c6f70dfa290241ec6f707ca288a412c6f715411f7e37b89ac8f5f087c39588b50b1223da3adc067247d041e0088005020d0b068e282c111691d460e98319245d1c3e90692190c160cb2384c38f2181111e1dc8446847308e413546f5a4c60d92379c36525b11b2e9318ebd0c5a1c7a18fd2630eaa0c7c2cd869725b11a3637c8ab48c5b1a442cd46118722464486081068b3318ac82c45838c26183400f43978e060e5a2b3c31b0cee33c22a2c62b2209142e4668364803b046c073801c89e71aec30486c089ab0fb421d449d8cbe126a249c38d24c1117622e849289331bdc5b741958d96) (ReplayFast.packedGroup 6 0x28741b9852500f207d42e4843f143611bc3da86750e76220c254463d8df20d0e1a18a21138229040c4918713550d0e1a18cb113850d0e1a18cb114450d0e1a18cb113d10d0e0c4860506da0f141a18cb113590d0e2968fcf233e472c658806f01be197c2648fd92392282c51d8a3508e214742b883432285184630884479432111c51546118c2218f41b586f913b91d8613c827713b918f637c89b68c2318444f481591385184665889e702b227021f3c549084e0f9a0fac14f1f0a11c40fa40d591fa03521b5c55311bd05662a888de81ab287c33480d5020e1b74884838f0e96055c2af83bd20ce17843d1871f01b235e437a40d5943e19a40ac810706a21d2c06a86dc82b3287c3348a1f13ee0e644f2827b145205644df820520ae0274213862b07ca3b242a48a3682b3287c08381750e9619a44f28a1f1452181436e86c913ee0db48c883911f9e47748cf914b2396281c037861101be019432f914f02b21d841db877912e6284a1b1c9ed0d1627d219dc99f0d16269a189c9e91482282c4d6882714690bce1d981d306360cb49174289852a219213ac5491d9106863ea8770827724fc8fd410b87320c1414a863d04e9041e09d81071452042c1c281a1217e27da0d0c1a1075e06e620389d083430a9c4df413d8a4a1814472410b820e287c09d810b0df228fc1a8871f1d7a078483389f70d0a0684509810d04f20bcc503410b820e287c514813b137e042c4f2910913521c2451882a713ee1be451f83bb03720c7c3518a3709ea281c8b092891425042e08389bf145204ec30282a70df227dc51f80d5124226a206ac3bb02aa0e448cf91dd0fe61d4c30880d520dd041e09d810b020e42ec02f910f051a0f5431c86b5027a191c91b413d9cee193c74b4107994a017c2db861d0be2443c264915521e6041c082813d13e228b44d18a01144a18a40718e28827b3c8c4e2813d04ee124410290b70675041e8aa84c9194a074429690690626041c7ec8fe51e463aac144433b94c22652085c13b02160cec1b189dd143227bc24889a1005e241a1b1c33b06c6277c4f884c914021be4516880d141e0c1413a879f0f423e4c399836b134647ec51290c1241a11ec7f0436b901a283c017914b1372074441d8cf9144d0d8e19d84c90efe275c4ec827907320dac43b8999118e20344ed830507921e84399883923f6037c1b190c10cea48342558fe11192421a463c6f913d121de01788c68eff0cec48d890f101a09ec296813d0922081485b899507ca1dfc75e413d8c0a266c09e8876921f246c19d890f0922248e37c89ac92370cec0178cb1121e0a9c48d48c7854e26c219dc33b1432277430288c712133dd44db81510a5a0e448e4896f14363f3c7ec8a230a3a01bc50e84270a9e1b1486648c79242268219dc33b088f1be46588a2c8677111c2648f750df20cec13d89b113b227a440691c10776276c4f1896309450cee37c8f7509920cec4d889d913d220348e089db0b2a278a19dcf75099218141b689091236265440688c7136a0cea484c36d0df214b41cd890907920c0c49191a9077618bc25183650ce622ac36049238c0a1be44d689218a4a2392484c79f0f423e4c3998cbf135a20344844447a29607448e586730cd60abc1c8896f2392111c264852d0d8e467c7ec923d02b20ecc37c891b13d2282c51d8a1704f61652485c5251ea904f639b852500f204f2085c9210276132489386751216197c5128a1913e2280413c89231346247401789b9099228041b583990216283c492c3051abd248e4bf8a0f101a2472490c13b071e25bc4858a19123b1be45164245a1ba091248dc9b7122f1be44e1419f84160ecc0cf490b8276242c48d838f218214b47ed86db0b6e0fdc48b83ed0c72243c3158e86923704ec485820b0a5a1d541c790c11fb61b6c2db82812122245c1f68e6f0c8e193c74385d11d092466959830712d9245e50d86f91469244e4d08a1b01c627fa488c1cd25660c1c32782c51bcd243e4f786f913f5242e658813a920f0a9c4db48c38a92151209dc8c3027623f679189d0918704ec4618f231395230e09d89070c3e23f430086f11216243c4f489fb092209dc4d68e7511863682487d187121e0a3c4e389c50922265a487c8af07aa39d432786b31d29242e1d6828707aa39d43278e950d66128c7e9490791fa438c48386f11459241e8718cc1217623f437889fb054e270a47ec8fd1e46432a47eca2b1e9226ac29290e313ce22dc472ccbf00f21cdc09ec7b1228504ee47b86dd027a1bfc4068a190a461b0c2ab813b136e0ef41f289071eea28744d089ef102e3d940a7809d1436109c2a483c391ca151209dc6ff143218041e1861f11fa05d44068a0d238204ec50e43c38dfe286447e911513420df40a8880d141a180429186c323822874213855119f21cfc3d6881d0f2a44948b3846f08e20fac32f8b37143504f636e88f71456288440683c31382241c4d5813d13ce12447ba89f8827b203438f86970d0a3af41f283bd02ae28542ab86c91eea27e40c185e104f2043409e82f301b206a450443c391ee1b7451583c30c3e22dc4068175142a0a9c4fc91c1147204ee09d81131c890f0e51088f70dba203450a85570d92242c13982790c9a0f0c01089f913a60eec8e091a9193e1bac51c8685131a447450482930351242e515890b02ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c61b7852520ae027416780790c0a450c3d587b50f6e1d9c8a78bed0a9233ec8824451956229dc542854904f618ac47943c388a205743388ad904420f0a338c36f0a4a01e4302813d228606243da8ae10ece453a228c4270ce229dc56c8b810aa245240a8839b0c5609e40548bad0a8a3b2428e87c10e260d143a387db02fa11c40868451176519c61b686050ce2056452a853b1f9e467c7d4855d239601bc06f8aeb15e6197c8dc8305052a451a338ca850a763f3c8cf8fa9229215748e5806f01be2f045f38bcb2492197c28e8295057619c48a146d582aa14ec8cf8fa90722039c1b587f323961d4c32bc65720dd1976086814a87c30f8438d463386620a422bac5fd0cbe46e48a2897281d303a407b801a8abb1fcc8a582e3a0e61882070c6210d360c742c686ba804733e43a087830e861c4c089855107360c1414a859501c20b8c323802308bd123e1c792630e12318c18991fb12fe31a4398865f1f261b6c36c817909ee13d4306810d010e134218fc31f09ea469c375862f0de9122e19e8731107247ec06f88711781122638482a717da2f2c5f38cf925121cfc5e087330d460ca441c835301be0ada21ec84d0ab910e618c8c9286fb470421c83bb06d604f45d98b9519f21cfc3a187330e2620e406f843d0b2a2e347d98d33164e13d41be44478b36469a21ec64707cd10e609e83c3854e2e021bed1a70366166a1b5d1610d36188418e84ff09ea18c431781f3003e19cc93c86d686c7482460c435da11619dc19480cd11150c961458324868747ec06f884118c50c960d683250c650cee13c8b2e862733e4944873f18321ccc33b883901be07ac5b942b189ee18342c186d50dea19720fac36f0b2a0c1459c8b0a83532e7c03c8a9c81b313646c6409b932a044c4cf402f81b2035404d802f220e07d2083c3ed1e6d036604d802f01aa03640838cc103523dd4656861f116e0aa44f489fb0c7218ac13b8f73017a3c220d4c3af0aaa0e1429683270ae9036606c911521c626b451689c3084e15448838a4103521ee485d855113f602a445941a986fa18043618525029e1eb440e87950872459c245915b1469036606c8107855228b206cc555020e03641d682871eca0aa411d88ed0625036615480d8820f43cc88780d9938627a40ac89fa813700bc06a809b01b233041469115070248cc85d81070de228e44e089f912c22852083c3d3072a3c8c4ac86270a7e273c4d7810713e225845074107884e0f9c38988310dca0cec1b18525048d036604d802f01aa041c392855914c207b47b280d90de206a2083cf231396041c0facf230de2274a083cf230dc20e148798ca522aa43d426486390bfa0744755929d20c6189c1ae810703ea278c4d889d7121a276a0fac6c505620dac4ca89bd137607d44d942b1933627ac21e89f2820f368405f891081b31bc4515409b805e026c87188e6813700bc06a810701b21c942ac8cad04ca3dd453080ad1e4607b44e58f65020a364c30f8313088622bc8b085d9021e22742c3809b0bd6265c45b83431c26385c20e8d9881b300bc06a810701b2289c51689df0806443c2ab88af230e0c3430f8a2b1eca43c44d18a01020a180c51280e31c61036679189d5221e110c2ab88af230e0c3430f86231eca43c408280d902a206a43618523116e0ac41a18489088e0f0c4f14489945e450c82883e6888f148c3618827140a0f0e2388570868701e40af89e3080638c2158c9a7134a15241f38471084e24120d4c9ab13ce28cc50488b7087904de238895681b323644d8402f81aa041c017813701b2286448e83bd05621bfc51540d981b20354083802f026e15640d48a2312b21bc451041a9a22a2684292814f1eea27bc2ac9057077a0f9404e82b11eca28745108a1b0a92109c36183c281b300bc06a8107026e036409b855912b223da06cc0d51eea055c364905720ce0ef440683e501620ac475e871f0f461a5c06c81a906861bfc4fc43438e3e1a14833810d20ae02741a184470f4e1e1437f8713118628e2223c6ff14110d0e37f8a1484eb15248db413784ea1b3c47b8275222a0d0c4d0837d136e054450c86010a461b0c2ab880d1eca286c213855107da44943d587b50f621e6439d882308e2459c50e848f0cc2122434c8fd902ce27fc09b874d1c350d0e37f8275a22a09d450c89b7144226840a8852d071e14946588a230d8a0ea42a986db09923f64384865f13fe287450d84270c4e11c43ee87db0f2e1f1c38988332266234213ad11504ea32c488a89230312245a13ac9c1031226aa017c0d506863dd40178447143227744f7876104ea1bc451142759eea27bc1029057077a0274213862b09461a6c34c8a0d143a0e7c13a444781aa0d0c37f802f888e15643bf89dd144214b46588a230d8a00bc26489a11fb23d944ff8a1d143607d62a581f48eff3dd453089e713f209ec1cc82050efe1be4520477f9eea27e41f29057147218f604e8549084e2382308c60508790d0e1a186110dfe2862308c0d50686148c36786c3116e18444ee89b706f6054431e89a100f2109c2a891430b92398c3da865f0e76059c06f848f0fea286a31ec6cf0a5e448447b46118dfe0d0e06a8447020e03541a1861111e1135628e842709a9184606a852d020e0d0c36286110c7a27744db89ef0c0a05442a98427099224247ec89ff1342) (ReplayFast.packedGroup 6 0x27e5cf86050c52027c57f8283153a06a41bc914f0eba20a43b4859d013a475c8ea8c1f23c230fa141cb9f04ee08141d386050d8a3f3c141806f066e13a41a084f0813f2e7c13b82050c520e9c30286c502a2154c1418a9d035214941bc914f013e1d743b2829310521c5419886e502ce1a1406f9219056e30e47c28c0485072e7c13b8205074e1b147e791a300de30141b98283240e027a13ec6c508e243148f041eb863a07aa09bc331050a052c0a68129023e066c13e8137035e04221e1c28b25163e8427a875486fb030404580830d42052a01acfcf233e468c01a91c710bd0d66092814a86271be40114283866207ae23e814a83d320b441987330e8a23ec96392d4819b0e3c06640738cee21341e181eb002e03a2011c02300e62d4a0cad1430f6a1cec1be4137818202bc36840738046109c0ca8c450c02148c0178073188e0a2c1418c1f06260d442458aff153a49642a88331036204dc09f8c0503d207541ac806f0106450c36887b518721cec7bf435986620a2c0608241015e06bc45f800d029507a6145833103620eec105880704d625e424f846d07f63d4425a8f34826f0d4457f83bb188a186431781e90fa2027405980af187e1b448fb8c39026e1cfa189c283183e0cc41ac42839ace0ba418c8aff17ae154414183a5062615120d8c5e9036208021bec16701be05320cac02f004601cc623838f032a307c21386cb24c62bfc1d08551063e2f5c315828308ca1f043a391f702fa30fc08686670d3201f4375435997ae18ac1cf8427078e2bfc2a880a908ca0c4e3e087470cba05f2141c09d0152415c57f41a786b211420cfcff323ed06560ca837c80e7311c5cf8605033e3114291837b00e60c4c1418a9d0352069a141cc1f06a22bfc6228283180a123e19492b88507154421383a102a2148c3618605052a0a0c2b88e6308de197c33087f118710a0e1bd85230d86181403791bd187219848b3881b1042208c3cc87910ef21ec410e828305790c4e0da8b5285df46f407a84e0833f311c0cf836b07762e7c3028441153a06a42928379034f450c3da873b02ce037c45f8b52833f311c039cb9f17ae081413b8073183e0e7c0cf8aff059e415c31e8c3e833f2e7c0ac8bd680e72e7c5eb8d6702b22bfa011c02f033e069c01180730c0231b209fc32905160c4a039c60100e60a041a88b17027e122c55b864d031211b4738413f85d22dc2039c6010bfa2fcc13c864900e62dc4614828b027e0cc458b848f156e06247398e6d05de49a2247c28b02aa32d41c68c7b011e13d4121816b06aa1852039cd6700e62c5a011c0231161122649b85a5077202d408d812103ca066c22842e98502074c902872d063219c209fc331078d008e011923a80e71a6c09f8cb505d1008e14584890492082c1a886ff238206d458b8c2918ce122c2138ab7031233e439f8733121620e4037807700e6008c7dc8c1689170e3463d856f1206023c2cb872b02d5122614586ff06622fcc0e583c704f22c5c2d186190be218ac15383c51dc50f1e145905720ce359c3f380b1015a046c245431385de332a174c6d5156d069e0cf81a71161072e17483c70949069e017819f034e187c69b885d050a0cc40e582e99cea0f1477041cb84f6440a0dac31d0d3649ec1428e9d03a648140fc8751112e02bc0da801a834f067c0e582e9005e067c37f82791a362ee410281a7162e0b3c82b863d18cd0ba6017819f1ace072c87686ff034d076e8bb847d0565069e0ac8bb8833f069c884802f05d22ae424486f5071e0e6c0c48551033e30ac24790c11832318c33b832906260334634419f8502076c05987c5033e2dca37acb190b8724dc1dc80b5023604842e1419f8502076c0cf831903a619c605980af091725e400d448997ea09e431c862b16e60a2c1f9c46d1ded033606683f2887b0ca47d142e985d20c7e1dd831e87870a04105843c832b0eec140820b071e076c05987c5033e06540dd81dd0c62201a174d109005e1c241be86cb05d22a145f38ae10aa214940c484890ab6199c8df86990c460d4c24542e9805e09e41e18af305d22bac182867115991bae269860f0eae3f6a338c28b0ce10ba6351867706520d4c1748acc8d970e3c0ab86ca878709e468d870907861b560c482a6878705445558a930a3a109c31585510152151476487c10e260d143a387db02fa47dc237810d23762ac21bec38f0d36188409f8fdb20da2012115c0a90a89069e01783c30daa05740d38bbb06a22b64110837c834f0dbc292814f084e09ec3028079027a10fc0c487ab0f6a1cec3b381670456037c1a286eb163200a40f88c6909fe13d413a81a718c51bae13d8605084e10fc3da876704560d143d5835123822c442a482750b922c2c2378533034d1b561e186eb14ee2eec1dd86d48dd70f0c3758ab90a763f3c8cf8fa910be00d48e38b728dd709ec1a883bb23820dac2208a5515622a4c32b8a8d0b2a0c1403f82850ce30cc42368ede8caf3ecc33b83290fc613d46de91a688a30a14060444182aa14ec8cf8fa907221fcc8e5875301ce195a1e1c42707862fd45dd836d0c0a114455c852500f2110421f44518c0a3f3c8a4806f18c6453c28e8cd68787109c1e1855f059e474c82b8fa1013a346c228814f0a4a19c45c08bb30c5609e42a485451d921c4c1a287db08e22eb4906847b1d79)) (q (ReplayFast.packedGroup 6 0x33e07184710a424584280831d0c421a6c39987891efe01bc26c8495092e0fac32f845900eb41b435c4045806a0a0c7ca81c9008a070c1df8023016a033c1dc85370cd207c40bf84ff0242046c2fa84511f66487c13d83bf00ea49b490587a10df21ccc55c8c2b029e47ec14a8c6302c219d448a40cfa3ae19a2022c1c9006a0efc01185370506070c02286691f66480c0a7827b077e1be46158c1902160c14067410b97ea042c61540cf99be18cc6704075a43e09ec1e486f906c5011613d8f950cd2048c8eb8fa70c7202749018399040a1be40a789870c5633ac73b8e470e4602e40678e0d1b5a01c403a804507c107261df802306260efc01185371f6600d414181c903ea0b3c52a82bf1a36053c01a827b05063e545758af3052a0c141e487a10e6605848fd80df10822c2a15fc6ab039107d61f289be83930efc01185371f6600d41df80230a6e09ec1418f9503920afc17b8d1b242a0d040fa81570abe1c7c75e90670d220d9408d903483eb2c4457581f515e50d0690a90c10cea48341a583490996182c1b2801f0dd2174435b42f7857e0a0c7ca803503920efc011853704f60edc6b38ae115d60e64102869b0c420c741278623161647ec398876905af095c0e382f906963f6c83686be857f0a0c7ca803503920efc011827b13ee281c4df839903c2284c18283c90f421ccc8fd87071461072613d89a9150a295454683991ace415c3158a93013a4164182876f0f4900d614181c9057e00d215bd1cf089a114201ac3bf004614dc7d985510df20b5c15b81c907360efc01182831f2a2ae451f8c1905ee30ac01a809d02f61cfc39991fb06810bde1cd815104f60a5418283c90f421ccc1a18160806b3064141803515710b5e0e483bf004614dc17b8fb305ad0bde2a9921a85af0b5c15b81c907360efc011827b241619a41be809d02f61cfc39991fb0df20d0417b437d8df2482c13d82f7006b00d41a0c24f18c500d61cd91fb0e622dcc7c98ffd00690bde6348c190b2a30aa16bc1c90506480a15bc1c905060adc15fc18924050ade0e4857b1f4d093e18e92150e1d087629b860b1f161b5c1f5849c83930efc0118283049e07248e08189073609ec54280a9150a1a64333921500fa46fc3118551069241643758771021a21a20e4c24f2382093c1cd83bf004614dc13d82831f2a0afc1be8fb3056e46fc16b8349079243043d0922905ed05863bb873302c6058415c82bb09ce089410e81c8857f1aac127c3bf00460a0c127818915620afc549834106262a121a0c39b04f60cde054862b23ee457c82c42bf86260a0c0c48ab10a9a0efc0ba874b073609ec54283b70a6e1a6c310831d0c4602a482c87710e8a0cdc0be424f877e008c29b82831f2a093c7d983bf00460afc18982d6857f09ec1cd83bf00460f243cf8313057d093e45c83bf00460c4c1cd83bf00460a0c1a08303049e043434d9161056e486429f82f702f21cfc39991fb06fb15ec542424f86060edc29b869b049d0d061db839b077e008c29b827b05063e541e4879f1f261a6c8b0827d0a7e0c740bc8337821a093e907824e864b15ec597431387764854184859f06960c4c2cd8213003d0c4e33584ca8613163c31886f285af15ec92442bf9f260b5c67c82be85ef15ec5f342d78af62fb2127c3b70d36393c46d8621049e3f6a15fc57b17950ade2bd8bc085070e441df8705004509f62bd89f684b70efc21a802283e71be45dd41c38df22c620ddc80b23a906ce1ad82a30e4d06c607481448347109c3628525029e11c43ca87b908c9014e1da80528047008c61981650dfe315a09bc281041604dc0e14165804630cc0178165160a068c62c41a9851625e20d1c6cb174e316413d835120ae419c6b38be1013a043468d8c25040a18ac12d876d0f061c7c75e86850d2e1e9c83987e3181505960118c3318b205d40118c33005e068c8848041154a0dbc18f870917c2312c29084810e7e1ccc8fd816502c6302c03780df064a2d720d1c175004600bc5d381a307760dac0d48441008106a61b58c25077630cc13d836d088247040d48aa48347008c5d38175186600bc5f081a3184a06c40208fcf233e468c8a591cb00de037c2ba8c0a8347008c5f081750aba01040d141b18046068c5f041a998a2165467c8c0b0e7e3ecc699873309ea144c8d381630b36037c0d98b5c834715ec5d34035850a10e2011c0230dc200d4458416d8502082c2444137871a124c047816b08a2039c219409f81e205b201ac313006a2d4a039c083054a052a01ac31300461b84017803522120e3c54e809f05d2170c60f8aff00e6301409b8c3f0e1230e43138195a3c23e44416809d0e66198c228409f862600bc011803522122a74292814f05161b145eb83a70c52027c57f84270a9e0f0c60f833106fa027405880ad0a8a1b443dc871318721e54418827d08de1b9417b8c3e813f0c4c0118bd70c520e9c017803505160e3c884855306621c2404f8c1f12c230fc066814b029a19dc3358129023e04240dd85e72449027e3848c3905160cc40d89109153a14941c7893905ae159c83d928b180a30fc3aa837501c611c427b81f30b06007c36c85ed041e197c11f8243034601bc0b387310e6a20a43bc87c70dca0afc24d86870d120c241f7878f08c100d65cf809f17ae00d454e83790a4a06a430283310329) (ReplayFast.packedGroup 6 0x4a741224165823a3e9201ac0350c2e00d4017911102c904d614682328263475415088bc81bb1a8427b84f5030606041a980b1117a1b3406e40cf81522cba046c4031db9010e1d3919a806b00d40468223011a00d402181d7011a00d4197808d006a440401a8cb9008602341c280cf0f7e43d48c68395164e2cbc91186c504e608145668b3d0262054405483730e4504c659e82951691033e01a8cb900862dca053c323070a199433b867c811b23f401a404787420cda021cf23006b07240e18023006a30140218131008600d40e18023008e029c623808d0c4e2bfc8d0807f0662033c0a5814d01f204d4057800c826b0cc40a680eb08a20adc2fa8cbb203d033e1988285180a307c14a855323422a7461c8195187e052c0a6810d023e04a408485f50072114410081f90bd2179c0e38729208a084c342801f0cd61aea046d1a1011a01fa053c0430626008a021c035180a2e7c0e1802323422a741bc814f17ae09dc1028135019e311c36283a70c52029c60f8295106a010a053c3a70d8a475c09183b5013a029a09ac035173e2f5c1028277180a008c8d08a9d06f2053c57f83a5026a311c36286290372307c14a80a90e4506e601a8bd7026a311c3148aff0d8a0e945cf820504ee070c01191a1153a0de40a78047058202a43b8850f0e461d143428293069e0c7408682fd05f60d242cf81d900fd04d601a8bd715fe0e945cf820504ee301401191a1153a0de40a78135183e0a542a883370c5602a461f90590e461dc427787450f6611a40be8401021a1a6426941358d5600d45eb8aff074a2e7c13b81c3187e153431580a920b21dc43a2817d021a0c740a5411186f2460a06ac27722d9011e01a8135008e2e7c3df89e5008f04d402381ed008e477c01a80472322044454e4047826a011c3df8135008e00d40118c0501aa04c605a83510b1607c449b85a5188e30fc29f810d0242046c60f868b0bea0a541d186270dca1144417926d1f95035601a802323422a740a78373026a2f5c13b8205019e311c3628627074e18e473b82910662035460f82951032010e3918043187d03568eb8123258e04c2023c13502ae1b1c0e18385075e03543f6853722aa43d42038fdd23160f4487986db0c721ac40dc8047106e08c487241b9947e189c2f18e9282630e9c36283b5013a02b428787230d0a0a4c17d81311c5239f401c82ad1cd105861da84c6826b00d40b08b9f026a0cac5934161826a00d40dc91a302c22bfc52a8f8f15c212448ef8b0482c306e409a81611f1e07220b0c135037200d40b081c903af19941a9884a8393477c0114161865605820dcc03503722bfc7918acc837304d40dc8223006a2d4c01a802323422a741898c47180a0cc4142808d183e07241a4834d03d2169c90a81d7038a30e401c8675095507a61a68349052a0a141988313188e0ea48d08a9d040207e42f381c703ae30e490c920d0d0a182c1148c3f022640c467c41d7852a154c1d491fb0a421cc40f48f9302f231fc04e826f0c461b9434282dd1fa21aea0e4c023050a0cc42cf81b183ae06c2046c285066214dc0e991e3251607e42f485a7038a02340e482130be217dc22c41c985e6007a0dcc03502c23c8c192413593ca04d44df4095850e025209ac13523be00ba09ac1c3026a0eb40dc413583e604d45038a1324fe27da09ac135039107ce87b81c2839315ec5fa41c3806a287a0d8c5e703fd05862bd8bd6826b279406a89bf062609f2088c13d1865034638f8ebd0d22043c1a09034814f0c74391850f0526381a01ac03503e600d4053825b06262e9a053c03503e600d44f280a7006a096c5d380cf859e419c08d855f02ae14dc0e440a7806a029c5ca8b8104f20a0c12d8ba71f2a0efc56c822123be2e341cc8924814f00d412d8ba7050607cc4f288b9077e359c1108ad91702029c1a08bac814f2e3409d8a76814710b440f4035877e008c067803503ea02d449b86690242046c2fa84510df22dca022c5a722c6116201ac0cf008a00d41df80230a6e0a0c7ca8135243e070c33486390df23ecc55c8bf51856306414a8b730df20f140a7862b02c21d741028987242a14dc13d83311ba634d43c98723013a029c05191d518d203442fe86491fb61b5c790834d0cd6179c86a801e81a308148dc91f30056057c1f08477022203420b0c2050f2234d41988b72826b033c02283bf00460a0c0b081f523ae08b409180ad026a0c440d841358c72475c04e8123026a0ed413d86f9078a0f0490a824f063a2ae45fa8c691832318c0a785990c56148407184710ed634d47718789248a02f4149821d065a0bea0fac0cf006a070a0b0c669019f0efc0118313019e07841f290670abe055c1df80230a6e058408d81c98682485438f8ebd0d2240d41b24161877a157c29b86c7103e10b490a83650e3d033e01a8283137e033c02283bf004614dc34c8667237e0d247ed906d24e201fa067c3bf004614dc7d98035019e0a0c52a9259137e01141df80231f2a2bac03f8ae10c560d045858af3162208141cc833101c6152490a8295060a14dc13d840302c21cc43ba87fb1efe25cc15c865f044a1b5c328860b0bca0d9435c41618f6e1e44085c4ef08bd033e1df80230a6e3ecc1db803516222b841028399050629544df83bf004614dc13d8aeb0d36188418e83410c462c2c067876b05ad))) (q (q (ReplayFast.packedGroup 6 0xd7438c91cb174622a44a98aa085eb0ca4099827f0cee1c6215bc6fd0e06158c16091df0d32199c0998851153e062c51083290d7e1744839857b174204fc42e412f825e08be0c588ee842b09e413b8ad4826304c41178703177e0cbc37e86f7178632e45e24131845e037409882f5056e085217ac21510b2029a10ac2150d86146417a818d031629fc58e917718f6425c0978bd300de2de45e88bd508e2181c2b842f5842a1c0456f4131845e04c417a83010dee0bec42c8bf685f70bec180c6cf119d0bee17d80a79e46029a17dc6f717ed0bd6186813084fb2a1c8aa8a8082631bf411783010261076e33b8fb30d461f8c93184f506a6183415883650d721744373413182621a0417d4131845e037409882f505f61c0c1c586770db614dc1948b7914fe2f4437b8cbf17b61cc445c87191f264a62098c22f01ba468c5718bd902620e6c0978bef258a09f40ed8bcd022603fa180c2fb070e0ca433b86d924c6183438186f717b60d9435d42fb8e062f6217ac70315bd085610a818d03162f648d18a7e842b2b7c571818f05e9007e10a801e85eb468c523422f93d608bc19186fd0dee27e465c89fa856f0c34467422f8e0627ba098c5190a2a2fa206ec70301ba0bd417d813108a60c02098c30b0262158c11782b686031efc46742fb977e1efc17d42f581ba1c0c17a89ea85f71bf45e142f583da27ba117d1df10c10376381856301ba0bd418082cf20ae02b41b182fb00d7419c08d855f077a178482b86c902ae08bc810832f0f7e4074368806b0a7a41f217dd057013a359c1678c0317f22ffc2a0839f0c5644143e0877306ee0bec5c4437784ee16621b1c2f50602419c08d82cf01ba03441b18f230dfa2cfa068c55f02ae03421b1c0dd06871c0c17b4325957e4744433430185ea0374192830100ce054c19d430185ea0c942af830101ba0cee37e8a08864b037438189fe85f71b2c17bc6fd180d0bd606e82f505ee1bdc37e87bf18350bde06e82f285eb0374381826c85e71bdc505426d8dee302206ec0dd05e609b2027c04f20b61bba179d057015a0ef42af85e1057f03a4955426d81ba1c0c136838720ce415c05683bd0abe17840ab83e50bba22743d48d791a1d09b6186826d0af108d676484ef0e45037638182bf046a037216bc6fd16d9037606e86f71542146c0a781311886476431c862b058210f461b8c3d08e2135c16b87ab0f861fa40af856c85af109c6bd827482bf0fb426a815f09290b06353853705590afe0f6877c81a314dc068410f8726043a15cccd123b50ade21e80dd02ae1b242af905720ce046c0778ebd0a7a01f4035907c855b3ecc353427d8df61c045fb40ef87160ef433b86a301dd09b61c5867701df1b6475e91b108f50146077805081bb3ea48bb808901020372098c13101ee097e09281468467135c3de423189ae15b210ec69504bd00ce01980c083a7048481141bd83a60c6c34d86a5112e166c2f481fe83730784458410f82ae1b241de8ebd0e3e415c1189066819f0e9487f40a3855e09b2034c531128101160de8044804701a401a828f16e201a4011828f20a9008e034828f167a008c0678245006a01a414682871d7a096c0dc871f021e10b422b8513051e415c04e8fd504e6028c5b88b271d7a188c531814f03c208741cf8b48819f01a4147828700463f541468273006a033c8fc922324b2298c83c8b712146149c3788bbb163202a410e40cf80d20a1c1468273019e2e345e08aeb074a02a42a8823305521dc46088745066e05f45fe810d10fd033e034828f006a2dc41398069051a008c7ea828f0146298c2939259050e18ac5668b27019e0e9410e425ba0e616147e6421d8c06081482c825b0ed5028e034828f050e2cba034c21d00d20a2c5a9406984fa008c01a815711621ce475e871f0d920ef42af906703c21a5c17a9057016a01a41b383930a7218dc1ff80a284fb00d413e828b10b9084e1bb86610a3e084c23884d922f909f610e8023180a09f401a8283850a217213ecb9f006a22c457f827305222f5c13e870506960d248df8c3f0a9a0e9411980a9066e1dc460f87450d360c6c92f427d95fe0e941028035188a180c0a88a9d0a4e096c3b5823284b70ddc361881d11a508ce0548598845318ac054825902fa071c8944221863a0bec1a58704843b00d467e8035116209cc10e828b050a08848338ebd0e3e078408686230d0a346c37f8bb917e630a410287a70f0a1dbc6b74221843a0a1414580351162008c13986ff17722c5c5f9839b044230a418d83b722c21a6c310853f0c460f6405481890b322adc3b887050e8a0d2c92f4221873600d42bd8189156e1c141a491bf066e319a10ec03510b9084e3308d44804700d40118213051e41545b84213804607de01a88b083af002400281408047075c147802283af075c1098245037200d4011828d1a6e187c5938b5d1c2a01e48268a6283af08741108213048a08cc11481f703ad091605e905683af00d469b81d68467419c1de81570d920f2c82b871f1d7a08c6034926e8453084c2af81f10521088601a861f043b0a34011421380460a34143828f164e2d745668159165d07d66f88c710832378a0f9c03b07f507a634c86be83b301f46aa868283af37cc7b784251ed1001e0038c7283930a2c30f41c3811634320dcc0b920ad065619d8b528303) (ReplayFast.packedGroup 6 0x114442e409f91da158c141809e8437109c13a87ab068d027e0b788ed026e027c0998563091e0bdc10d8321081703d445f885c843711c426b861f252e11742a086fd043606f4427421b884e05445d08c2106e618141d082951aea3bec2b8821b101d01ae03591bc82df23b4353914b23960e4429d86c7013e23b40aa84af0ac61df40b7866b0fe6467c2f980e708150b06160826c813f23b404f83510ef911f604d84790316267223dc99d031e27fa23cc09b01ba26ca024c0490b221a0a1cec39d17b60e7c61140b181522f6a030c6a100c100f682b90670a0a02c4056811b0d42066c162803d048111de34c887d0ccd11a61528d9083b7067c22c407d8652076a034c6c90ab611e4508811f025201f403444658a3a229a0c0d0b5030111861d991ac88b315244a24327a59e2742158c2b10ea9005e1d78326801f003c00b43eb85ea1b720dec28503790e061cd83ea818b022c0624135870204d222bc69308fd026e155809a819b0aac06641ab8b5606aa00bc01710d9114e0b680dc889f44b401d814c889b151c0c592db11fd0be634d862110fe0be4093880088830cbc0a69287029610e60698140886f476c8ca80ce825704ac7d2442f81ea10dc80a803701020a940a3442da27e199a184c53b07221b6c339866b0d9205541b583bb06121d3c3d7919e8817120c91f43f58c06316a177c31d05dd0fbe315884687d70ea41d28bda87a304c48fd8bd28797052c1e4c0d30211056e2bd8bd880fb056c03e43c7949a2b5457c849115bd0f0e7c2876302210c061808b9b23f62e22180ccbf060230bc0718bfe878309dc0b443b9949a3dfc1bf43b5876a2ba40c58a8a856f0adc0c5818d15350ed60c6818f1491055e4568c1c80fb14c4288842f00d101ae07a85350fe2129c33c8d16808b03e41fa84aa807f419c82b80ad0d420ef42af85e1033a046c1a8825f03821b440358069066214c42fa83f50a0e011401f406ba0ce046c1de8d6720ae1b240ab806b074e0e4c03e8ebc874f3af468785f12419097e8ea80b1015a067412f40d58a36053c61b80790c0a044406a876509de45321d1cbd100f2454a091c31d0245099e61b807922a1074e0f88937010a13fc090811b00d100761d78383003a477428488bd03a5027e0f88937016a13d42808121023617bc436809f0035048e091814a80fb01f413342358a86308c5d182950c5609dc10282348733046c068438b95e2063c525437d86fa2c0a1bfca51031e2bea1bec18f14b10d8e15785fa856f0adc57e436184ee0cda1adcc4102263082187c8a517550ad65cd84d717390a7e194838b0d8e0a7c15a43078a1a2e7217fcc3109ae30ba16cd1e703310a7e14f909301d2056c2c042cb907a30da11cc3bb0d45025636483bb1ada0e1c1408093012a0d840804095870e082c1408093010a0314121823d012a006a108c69b061d06ce3818a1913ba12344d04085842202bc217808500d9025605981b280a3019c04a80b507721df402881871d7a078438f8d330b3608e444e804f00620bd41228fb30fc6113c16c423980ce0ee417a877d07161f8c0f081871d7a1c7c699859b047216ec44e902905950b169598919060e0b1417f430186f2146c0b1423986b60a7c11c4237a05a08dc32086451eed08de7bd864b1ef10316140820b070e173a027c059009d026e06e809b018a08dc0c5830d06021f7a053c3232226029a180c0c5061a46444214237861a413a062c2f523221c7204dc0cd0262037406283631086413c180809a81571bdc50b409ba2aa1f8c8c8867706460dfc33283d506a60eac95d91f10c2608dc05590dd0136390c6ce84231c7d0d8e18680c484971bf44e0412f8b12161435640c585ea04bc0668541095e03748c8877d0c2e19fc34087e31f6619dc0ed88b91546183427b84f504960d9469f86e70eae03142b687e91f261c0c4db8cf9141904be09782f486431bf461d42f58e0615e2168c703026504be098919123be1c0c4d08a190922277204dc1130136283c24889da819b0334097813101ba0bd4168818b06420a3489a89a722120bea190c2f503160c8405383628643278c4d38fd502b2289a168c13101ba04bc066832105a20a3489a42fb8dfa28e2168c2fb051a488416842fb85ea0a9c17d4321826204bc066832106fa0d8c8d186f707320c345db43998dee12448c98ab486fb278c37b84910dfa28ec4d3821714710c8609780cd06420d8c8ef86f7081631521b1d18507620b42190c12f019a0bec37e86f7061a31aa17dd1df144d0bd637b830d1629033609780dd05f603341b140f381be18d2066c43500ce0c8407982f503160aa4066814485eb033417a4363825e0bec21a8067064204c488980cd01e646141d881450dfa1bdc2488bbc819b10d4066806685f704bc17d83630732062c190918507aa0ec41d1837d051a029a1d1d09723be05121ccc36305f604bc0988321230a0f541d8828d0732029c1be4399a3be1bdc8c283b106420f5414686fd0af62ef21bec6f71199051637e88ea81e703cc8bb808101120a940a24363825e019c1548301a3be210a17dc12f01ba0bea066c3210cee033405342fb855222248ef82f58552212215bc18f14a504be09880dd0e0604bc46a8afd2322477c54d850303160a9a097c703056e019c17a82fb08ba04bc15342fb80ce0ca437b87030cee)) (q (ReplayFast.packedGroup 6 0xfc31192cd166229945948b4b16ce053c0854047828a062c424404180821c0c37b8a23003a019402080d10e06268406a80470c42188c4f780ef0c2e241c50c40ef93ba1d841ec89b6808f12bc2b189ef008e1c242e5815b136d011e50689dd0ec2011c4db40d5803a019402080d1095e1b2c38f86971d7a1c0c04d856303660e9c83985370b96041448986d70d5e38d43248e3281a30104032801d0ac61d2c381877d13de1b2c0f0871f1d7a415c83383a713ba1d8450686850c4602740868a1b073e0682020c703008101d6153857b1152185c36f404180ea1bdc5ed80410c7218ac26d8e9280fb2a8428d854101fa08cc43d40758082019400e80751ace0c7434d9219110201f418e869b243222042a084db01dd01d60208065003a01d428d84af01a2035429983410e1219d490690c1078e07441a4836920e61bb427f84a901be058c39887371f261ec4183857b0745035628d84af00fa056c26b80d517a60a9c30b82fe82b7146c2a080ef842e15b206ac4af09ae0ad42bd8bd280fb150457d84d70ada1fac399888523be01f41e340d18a361504257871f1d7a415c83386cb01de0e9c3428623013a043408d80d106021cc417187b7220a0bfa03ac01d14fe0104032815b149a0a9c2bd863b0c2e29ba020c7030ad6019400e80410dee035411291610c4201d427a87550ba2201203ac07504af29fc0c58ade844b0df40c58aa080eb16d413b831d0a820edc8b0869b0c4222e427a92190c460ed41b9825703160dfc23880e300ea197c46887c30f921f2c3b487ff0e761c5c19c83b9057a089432885e5100901d603a86d684af09dc1028a4d02a20e9405481691d921dac3b884ef248a1d1411ac293042b3604067416f82b2293206ac1230083019400e85410ac603540ba818b14fe2a44089816f0c2e01040bfc22b1fe6033a0b7c18b152229fc1d2817506c216d206ac5690ad6019400e856301aa09fc526838b15be05bc03e86170e120ed4020837f01c618ac0bf41b983ae0f220bfc47107ce0fb449987b882df293410a85b5029e18ac0888a4f0682477c1bf83b50217100c14a8471040a0e7c2a0816f0ff24a3c17082570ed61dc492287b30215044603c81110c0a0ae206ac56b00ca007425786f701aa29fc5ed871f1d7a415c83386cb0d0a188c04e810d02362de488b80d10f560e8a06ac06501aa185c3658709115203f438485630c7218ac30b801908da041a06ac6f701ba15a42b58065003a12bc0ad839d0b7e1b7c550829506f209dc0a780d50a6e18e4315823502fe30f4860834900aa4b8a0bfc09d029e08141bc82950a8211c4071817f08b635ec407417f88e2081414a854102de1fe4947810d05c20b740bf825706921dac36d877710ad05be3e787d3248a1c4c085415b9d7a419c0869057013a188c38f868502dd019617a87030dfa158c458815b0c42188c0dc82d100ca2f6476180a903531d0c0c7c71308b1056e26d815b05a20c24089801d045e146c1d0806501fd056e03285631162415c833810d09b602742b188b11d7a188c38f8685003a08bc28d82e280cb019400e822f0ac622c42a0856b0316063c1688d6708a6157c38f8ebd20ae419c3f383bd0bc21a14311809d015a043408d801b04c61bf46108bd9052a0e7c172830303522172032c01d0ac622c403282d1031a1bf4381815a86131c0c184422f8e0623ba0c6c18d045d0a26944828914690c9694489cc80ab3fdc6c9805502fd0bae23888d085c7150417541a1957e068482c42638f0a1e1c38987d52215085e3f487eb1f261ccc761821680cb019406e41578fd21fac7c9873319f2055a10bc3d114fd067e7fb815580aa0302032c2ab021d00760cf8065042e23a40cf914b239616dc0328fd5221218742cb853b204a1fdc10b86c702aa12bc2b19149003a039c241875a843f1bdc5a040978dee2b42032c21f0efa067c8d0819f2392025c88487f300c9087e0cf9109012e46848a491a30fe6019436f91cb229619ac2f9919f01ce3f3c36384af0906098c06f806f0bfa197c2b185610e0603741b980fd255e135c23884970dee1f248ab8bda80cb467c06f914b1f9e019403785fd2396197c1c886c702aa474c171821f06ce0e5438192af064a0d1c5e88b9906c230721a3c3470152476c21b87ab02261da41bb8b92864b4abc57c832515f50d1e5e98325a3b6135c238913c82b7056c5d0419f833e210c0cf82f507623f7c14782c78dfa274a0cfc19f0d4e08861958892833f1c0c0cf870506923f541ff82d10132025c27d86fd17b20e94054827706ee0cdc3b88c210e8a1a6c067810d0441067e1f8848f0ac6102c381845d05ee0c8419282d102a211c426b8517012e150421382c7196a023c1c684f502d6458406f834717b23084054819f04550d1e361866121610c96833871f1d7a415c08686850c46027419243098dfa3082163c6fd17b205645d04283a3a2119a0b7c54102de1f4c389894482df136c2a084030985025e0b780972342452c8e585b707220eec3648155232224c418f866b0e9e44fc96c862122d6467a13ac1372342468c18440978e0623b404b82f4826704cc37e8541095e100c13a84e509c612fc3e987d70e261d1c22f8e4d253d09d62a080ff0ada0e843f48c210f6e1f3431084bf0c46027e276845e812f23b42b1809f0122025c16380e70866) (ReplayFast.packedGroup 6 0x2ae0208543008e01fc38480fd00a22094454806904fe23fc39887b704560c2a03fc04100a22094454804d0dbe01fc014827f0316123203fc0410dbe0144454882500d201fc13f409b8dee4af203fc18b197e1cdc3d887311f260e042a1817b01520e8a034c04d00820196092925b0dee2d5a028c04111520134023853b2396452c65a91dd1f9e467c32f85fd0dbe01bc04080df06e60a940f5814b0b7e0c0c3bd404185560134023856323820f948df8349218201440338041234222044d0891325aa1cc47c989b71d8627ba028c04d237e0d2434c80470cce470403e811f025201442fa86170b3e0f5c2ed85d10d7e0cc414880c908920b12028c04d008e01f408691bf069243041ca83e5238201440328069013601fc617844d15f1026e56f844d17a501fe8df834921821a642ad83e50b5a150c26e8afa80d3150c31d806914fd01f68df835308ae0d2434c86670dd6183c33986da80cb011c0268051237e0d2486092af06a6115c1aa86990ab60f943558667238215ac2b28257149e019493186eb021a047c094819b00d2053c1ba818b15e22bec213829501c601f4158906d0eae1afc35b87490606050c32f846f05763334929407d84860a2c562406982fe2932032c3e500a2293c8e082570b6a05bc0c5807e80a314ec65a842c809b1c0c00e8397008e013430b8b9d143a0c4c5ea82770c56468403283d900a22bf2032c313056e01461cc9066809b00741cb80470a0628740268a9b00a22f5418f8351173a0adc09e4051953601440888b9c80a31b2c57e82b7054d01368e982750a7632d457e8bd502b22e72023c01d0ac622c41ab91c1008e03341a140478e060bd40238563116200741ab91c110c246fc1a4873905a201a41908705045e063409d40478ac622c400e83572382218439c82ab05a2199c311845d008e06341f14047803a0d5c17a85631162199c8e0842f10aa0cc40ec871880831c143a5403f87c60cf453f873107a10076020803f009a0a1c1d6823b003a43cc068401d808e00fc0268051050e44041d68041003a01948aa884280cb1bdc4d68843070a493c1e7830301560a244e14047807e01340288041003a43cc0234051875a0a1c79190bf07aa0d3418b81e4809b010401f801d0a821a9c38186f71542146c02682c118121df41568681053e13d407e85bf09ae01442b687e90fd63e4c3998cf9059605b4581405183e20892026c0410efa01043538065241a19d43848533003a1c0c37b8aa10a3600fc028827f044a01f4127804d0b7d01f600e80410e061bdc11286df154204f4454406580821df400e80410e061bdc07e82ab00fa00740208aa1007e089449b816d016a048408d86df00ca17d42288b5680cb146c45482671d323e12028c1f103a613fc716404180a200fc1dd82870476440402090f306750146020803f003a014403282f506260c7c340847b036501960288703008200fc00e835100a60bdc1da8a8b06260c7c5ff813d171101463818041007e00742b1806505ea0c4c18f81b313fe01443a54065803a1c0c4408041007e1504257835100ca0c4c18f836b0136035406e81570ada0ad409e82fe81bb2be409e8ad481ab22042a08a4d1532055c118409b863e0c4c32b83b480cb1c0c44086fd0a8212bc16882f7258606342b687e91f264a7c34d85a9021a04ca029c3bb066a3afc69988950b82111a020c03f013643cc01f8053008206f41634041807e0d4400e804100a61bf4032824b142a146c026c3a10226013204dc053007e00742b182f506260c7c0d983510e95014e01f8223007e0d44020851b003a1504381805306260dac18f807f0316055c26d856c80ff0dd428d856315f22b54302813d00f2450c3da873b02ce037c45f807e80a71bf4381803f06a2010428d8541095e0b440c5805301c230ec961840880a71c0c01f804106a20b440c586fd0a3612bc184835b0742013626d80fe808300fc00e87030dfa01044d090f31355010601f82230e0600fc1a8801d045e0dac25780411532430452e8cbb117e496c075814080830d44526836b1522044c1d0831f14de0c4c54b86050a2e150452e804108061fe2020ca4d0f9e1f5c3d687472366069a01fc053007e026c1798041009a0e1487a801d008200fc029804d0dee26b48aa80ab146a035446e9289138503561d7840713a9034637e86f71835014e029804121ee014c020803f03c2007491986fd00ca092c4f3857b13f1029e1d0836080a700fc04d805313fa014c020803f013600740539155133a146c23e8131073e026c23c8a030226135c07f40a780a600fc04d833a80a701041d8804d080e00fc02989c9008200fc00e9155132e4b3c19289ae809b010401f804c80cb238c4e04053808200fc2578153009b3c8c163403f8082007419586fd0dee00fc0328135009a0c541a5838500a6233c58d8bbd008e15ea032c03f00820074257806501ba08848aa80a708810196020803f0656007425782ab00ca224c8aa844080cb0cac3df8892807f0104195803f250201341a5831507620be201fc0410762461437e801d22024634146803f026203745768a8f171e062c2bd403f80820ec48c6832b0dfa00fc59883b122020a348c686fd065600740328b290af62b3a032c6fd14ca062c567403f8082440414682730762463419591850dfa007425785631d7a)))) (q (q (q (ReplayFast.packedGroup 6 0x1ed43db873b08be3dfc2008c07099e0a84094819b009a187c070811188363772066c00b188a15544098c35020a30ec2b984f703762c040858bd9021e15441f680ff153e149408887b90f5a449406080af019904466549104821f002c62286230c4e46a462440cd801631142aa85fd009a0334120885b1d5e133c26682c5054a06bc304410b8aa208ac3dc87c10f5a1d1c26a80cf00de043426784d10bbe3f8c06041058016456c62240ff801646ac62240fd855e09ba077c5af19e503ae0a784270f5a1e243ca815f19cd0386026861f1e7503763788c4081a3034406ac3bb0945034631691a8819b0d2484d40b58a9211c426c88ca813711c404bc427022a441203fc03f00fa01fc0058bd7187e2bfc0548097183e47dc3a187130c56116204bc00b17ae18ac18e869b01520e942a684590f821d1c3b9817d0452043492d819480ff002c01f8035203101f6005803500fa0d44458407d801600fc0118063077a419c82b855f0bc2046c45e807d03363af468785f1048206bc5a9407d801600d40874063801607da01fc00b007a00d401f80630dfe305c6338ab7162e062403e80651852497494485950d0a318413c8bf316e24b64198801c80fb002c01a807d0c5602a40d4848080fb2fcc0da8b7080c7002c01f803d006a0d446b3906720ae043404e86ff182e319c5f98c290c561c7c34287a7031e1e1201fc00b03ee00f601486c92242203465884fd0a5614a42bb803f00c600f403e86ff18a62c1c6068c2703124a2203ec6ff1899018e01f80290aee4484294852b09fa32c440686c9007a02ac04b806300fa1bfc5898aed07da100c26c80e31e4e1c2c717407d8dfe2c32031c063016a1bfc5b640638dfe2d9a01fc029224214ac658803f0dfe2a9a01fc0291962448429585290aee13f440686c9007e018c01ecf75077a419c38f8ebd048a343c08d86970cb641cc2fc836707260214304803c80c71bfc52b403f815600fc04381750dfe2a5408983ed0806136472b8f2703ae0fe201fc6ff155900a600c80290a5a29842bb857308d613fc04d80ab007e1be4031818915de2c243088b0e80c704f462a8063189d00fe37c8ab514b22aa4557840302a2181428e84d91aae086a014c01900fa1be401486ff18362c6c7ba895117ee316c1e190ef18c900a600c807d0df245ec37f818904f6086462d861f0c0a124473a8887050a2fda00cc07f029e00a401f852d14c215dc2b9846b09fe14fc04d86f9176e305458a8c5518be0e3c00c81890a4a0fb48fd8fdb19c63a0c39887370bfa214a01fc6f90dfe31aa014c07f007e14b453085770ae611ac27f809b01561be40148add176202d60c48062805314b42bb846b0ae613fc04d80ab14c2498c3aa8019019a0a040148097016a2b42014c58f063a00a434f81dd0ba21182066c46b0c7202d41f78b09161e100c1f68f2c816b06241af40ab9b263fdc9438146807f1be401f86ff177900fe03f86f9007e021437f8b74810b3dd43c68123117e0a2c92d8331010a046c08489792246489201fc03f01560a0437f8b1b031202d461683050b2a19343238887066206c473d8ff11cf902d61748b7481571bfc58d8bf703120a9c8bd8c5a813719d4716920c812f22fc0dc925a810b1e3445f828b24b6034c07c819b0f3901fe042807e810f1bfc559408594c201f203fc68d00fe1be452c407f82a201f4296857708d61be453d8aa9071e1c247ed8019155e17f428e84d907da350410d407d8dfe1be455d40758c02086a034c60515f1019e22590b480cb002c913406389b247a2028c4d9187501365d086051869011e93d8ff6808b20c48f040418c0618045cc403f8dfe306a014c31d065a1afa00ec62f0b1a142c35d401792620d8c379400b80523c8c014804107aa00a4005803f003a005a020c029001600fc191821e802f0a1c066821e8017011401483850082002c0338fd522aa00fc8798017008e0f4c1ea8395075e077c32a804d012e4a84028851b00ca027444d4047802e00a402290f30082002c03382ab0c2e48540df91551faa041401f8655008e4b44031406581c62732031ce6700c6389a023c1df00a202f402340518c724b441294047a5a23a3a00bc029008a43cc2b580290082002c0338fd5008a0e1401f8563064e195400b86390c563daa005c029008a45541c28041065e0144023800b07ae1a7435f85d5089e0d7a023c051005201040228047065e46341ca87bf007e231404b92a1009a36440a6810d01be22640bc40518052010402280470f7e00fc04b818b009b1bdc5334047a3ba3f3c0408468808b00fc44940418052007401f8f23093100fe014801d05520ec4020803f008200a4154801d05f5010601483b105520074195918d05ad00fe20389ce80531c0c01f8047005209b48c88825009a0b043be835d0dbe22a4028848c807f00a40268047003a470406691bf06924304600851507ca2ba42a386670c46470409886990ab627fc03e811f025214241da803f0af62ffc30b8b88805301043be8041008e00a48d088250a3601342a1805100d209fc032804501fa026c8fd4045810a485433a920d21822104022860b033a0a940438cbb09a6046435b406580ea0c2a028c04d0316019413f40298082011c03f870901fa014441288a90a2e01342a180ab005209fc0c588ff01371ccc3f5809b0ad9) (ReplayFast.packedGroup 6 0x1e347ba855921de01d41de905720ce141453080ad023601840cd85770dda1c7c68782450bb2161c0ca8055010a17ac4884075801643bc88a8a61192e011c44784f70a261b0c378814f037630dc6218075187903663c685590a5e217c07888bd10dd02e63c690f91eea0cc445f835912a23fdc1628eaf03fa073c82486bc809f002c53088868017002c5b4804e80ab4a7443c404f8016328c017400b81b23dd42ac800b088622bc68789510bb2161c0f68f231eca07642f5802f065e1b02005cf750c7232b404e8265021a036400583af008a01540f690ef12a2330407681110c52042c05c8161009e2e920b0c59d0eda1bc438880b51899042e064859d0eda1bc438880b5155902e6314854b0c3e027405c810b0c02068c5d740b98c0a02e2088c61f010218ac085c4031ec502e613b80791e1202e470c40ed81da1bc455a8c55182a317c4138bb681db31745598c53176a0f0c6094045808a254401740d9875e32b42ac8fdd017a24b2027c0b523a21162022c045037613dc64b4045809e3dd402280d90f1a25445f2851d17e213642018ff714c22fdc6a98d5700e901164a880451eea03b45ef8ca30df22f42076c6271eea43e45e480d923c220bc388906a808b43e47ba80450de229845e640459eea189c2a786f901da32b46518a61013a44143788713008a2fba076c5590de215cc296804681b343bc530804f1eea2fac3788be8809f0b3c02780d916ca3dd42018bde81b3013c833810d20ae02741678f750ab225447b28ebd17be2f743118549050602d2027ca611eea013c06c90d917d103660278f750ab23d942bb824522021bfc5e9404f886a29848339057021a0274167804f1eea12141f680d90c023af468785870be20fdc79581111e75036606c8bee81c300d408540c9819226641958a5a819329bc0768a4501c2298406440ed82c229e40768a6f01c21be46588a7a82c303b437f8a6e81db26640a880e102c229c40b58557115e443c8c9868514f229ac36185230c0203b42948a73055245841ee8a7514da206c411854d022611c43e687b1090e13020b5ca7b133203843788a790a5a463c8c68fd914da0eb453a896114d105868bd80e081db448407040c98dfe29e2063c30d00450226301860116f50206187860507e9003645a8ad70c062c1a005c00b0e4a03b4011907e80170e0c0058081011205c427a90bd017a43ea005c00d079a3f5439280c920ae002c05f907e801700d406382870c72002c0bd861f1ee5032600680b920fd00361d7838302d605c427a90bd030602b400680f1113902263928383045a02040b5817109ea42f405686a900460322040c383011202044508160835f00fc19941a9806a21720c7c38706ce1e2c480808b031d04ce37f8132804b0094397824c834f0144090818902bd06864468eaa832b0e1c0e181b71c724a6a0c7c34b03c5063683184a1113d002e00592228317002c0ca40238016008a01ac00b006900be005802e82ff002c92c417b801634da0bbc00b13c905d60058b8082df002c4fb416d80162fca0b3c00b18ad057e0058ab682b7002c26f41578016307a0a9c00b185105260058b0a828b002c61c413b8016318209ac00b187d04ce0058c668263002c57f41298016287a091c00b127104860058c44823f002c61941198016301208ac00b147d043e0058a3c8217002c5dc410580162e7a07fc00b13a103ae0058b7081c3002c53b40cd80162a72035c00b16e5019e0058bd680a3002c58b404d841648d47de4047801601345808067188215242018c45008e014451085292242312431383a900d6043425b835b0dca0bbc18e882d10622a7c0a487330e26037c07d845f08b2301c272817725a901ae005804d160231140338c41008e0144294912118920ea43138151019a13fc8bd800b188a01442948a21224231243628549186a01ac21383e7153e1ee4389852510621e5425886e4808f011c51040cd8016019c6208c45102630d41f387bb0e2202d47b28c3a808f002c0268b0100ce31042a48403188a011c6248557102630d407080eb07ce1eec38880cd098503ae0058c450c4618ac8d48bd881c3002c62280471892155c34280e10c4618ac8098bd881c3002c62280471892019c62080e108e2436461d40e18016019c6208c45008e31242ab8813186a0f9c3dd8711009a2c042a48403097e0336406835a808f002c0268b0100ce31042018c450c4e0ea404f86850d16308418e80cd01c20f9c22c8c35015211ac5ec80471e99038618e86270dc215243dd8711097e04347d282fd0d7e3c2c2508f58819b019c62084030c4e013458083a9013e1a2c610831d0d0a1b842a484ed09c612ec22f82470f822f643a3927b069e3fdc04e8f590d7e3c2c1428e9c813f1524372882f10621c44389809f097901360058c450ab2204c61a80cd187614740338c4108e201442138f7517b2152431583e70f721eb40758465153e445402640cd801643bc6224067801631142aa8813020a2884033870b029a0cc45aa4067801631142aa857309ee28840dd8b010aee019c05e80bf102630d40828c3b07da03fc54f84771892189c06682811742013430f80791c1d03365ec86390152387a033ca21001631142aa8813186a15dc213857309ee041461d83ed01fe2a7c0dd8b010aa2042c5ec810f019a01bc03384d50f56)) (q (ReplayFast.packedGroup 6 0xe8410583bb1f9209bc96c81c7013a1a14818817c80a701ac01186ff00a2019c09b812880a301ac01186ff00ea00d445880030492014404781310352014c0ab80a90c56016c33381db0269016e1c6886b0bb244e2029c38d0c4249dc435405180d6008c37f81290492000c01186ff006a01ac458862b00a601440c588d7027e06b466585d7015a3afc83682d3028a11b494e8107023d014e01a807f0cce1a642ad871903d207643f785d11fda3992028c06b0c56092400181a911ae04fc0d68ccb0bae02b483682d307e5008e01a806b116201d4011808d00a2016c63d8063034e0194075405180a6038403a803500a201ac08a8091034d014e035803511620384046802300ea02440af81a7027a059c0298153042218840cc82b305b20394090405380d600d403a81a71162011c8e0813300460234029813b00a2044c67c87410e2202d2048c08d091e008a046c03500d60faa032c003006a05b403a8051012e42dc04982031f71008e01a806b07d601ac01a88b100ea01940d380232382199c38c842f03b1008e063802300d600d40238065078a344403a81a70266026404d8091033e023204dc03502e9026603a803500a215340a881371fd232d404c816d0276144c0b380a90c56026a032c0c7006a008c03a805100d622c40238e6d00ca06a435581bd022a025c01f809901c1031e03580351162011c031827b2382038409b803e80d701ac791910101fd01ae06381731e4601aa0b9c0350de23c8c07541158af605b202fd101065e329402f918f051e000c0e886730bd636d204ac3f7253a0252087c52d20c23f6c335834d07d104062808572818b19d490687f525be19642bb40958ce64182037cf7500e9010e05480430a1e1dc434287450429016e06286c9077635b4219820b000609ac11c8095070e043c0bc805700b607542c9802f04c20b0c1628809047d013606286c9077635b4219820b000609ac11c8095070e043c0bc8057030e04540ea8593009a01bc317856f038e188c0b980eb02021bfc098410182fe349c08086ff023d040636185510c02109c01091430b921bfc08087ab2382055c14987b70f0204d41d0845f022612e417341798f8a063a0bbc37106f60412051c3bb0b36028a0bac17b0c3e072a0b8c55102f105be1439101009505ae1fd83f90b7a1fd2096c60502590586296803482431d640604117822e3c6c5af41178c061804590411587664462088c003052104261fb929d0fc1030e027802e8173000c7e140ad870e0a8c33782cc803307d4638842508363d3a001c0030031025e01a811100a1000e001804ba2f600ba00cc28d051606a2001c28b051a06a4027828b051a000c00c8ac4807b2b3c3788ad080330a04145804f0032030c001804b007a1be437f8b1a810f155426684f71fb101de7fd90df002200140a581470652042201ec557007a44846aa80b9024213dc84482c508ee02b2025d115051a01da009c5bd1121000e1408019222a0a2c14682730006004c02586ff00ee021c0c482a71661021e1cd8151150e2ab42a88427045602a428e8ec90f721be41a28795157611bc238855708ee021a03bc52d09923f6401f404b8c56188c140828b0096189c599404b8502006402780c3051600f62ab857f11f202e430490f102420b12009c0030502006402780c3222a0a2c1468013071e14b436d8fd90cee00f2009c6ff16bd000e139828d05020a2c00c9115009e030c0a88251169a2d3c52e88bb165a18ac2a8842704563b6c1f6852101521ee43e08ec90f5a1dcc1a28209040e10ec2328259012e01dc2ff804b08ea11cc23880030026045a061c46b012623d408a80c3000e44b2090c18107ee0d2443140fb8c4e18ac5ed4019824203ec011852905160a348908019225e011c3788b5680330864146812101f603d401185292242456c00c4125870205f2090c161024200240028125029a051c027831d22b605020b0c529024904860908125a556008a090c57309fe12a425385bd22f60fea08dcb570d162d0a08ac52b08aa204a088c167054e05b2087c20d010601b421888a2821711c42a88427081a02d205cc55706aa082c107866d094502b683190f10bb615fa03ed1a510a200ba030c061020a09e40ba4075806a013c1f5807d0abe0ef4376871f0bb20f94831804f06a233041868f230046182403a80ec80fb013c01a807c813f1a2c04f407d821e1bc408a407582de09dc0bb4063824209e40b6406184ee09ec033404f808a013c2828063077a0182031c35100c6053445f832903161c7c01186b301d9018e82b80ad108a0b3c07b80f100f9013e022804f075e01868c280232201013e0318045801601d43c68045009e018440b818506aa15dc05f8d9f007a0ca40a680e900da13e464b40618f1a02b405e900f057e00f2027d1d5037602f427b9040808b002c03a895100c2011413c878d009e3fec7608015802a297c6e24015802a108420d8ee480c3070412f89670079013e03080b9009d01865b2806081db491c0768eef084a3bc2076c41b083a3be203ac07516ca01d4030d057015a419c7ba806121f21f9c28283bd0ab23d94376871f1a1e15dc2c3824507ee0b1484485d3007222fa03ac075024a496c027407592a201d43c6800b008a3dd431586391fee2984023861f008202167b18f7b0836380a03ac951222a) (ReplayFast.packedGroup 6 0x3d8a021caf70de22bd2015c01722f600f4029805f000609cc01580790de201fc1d5831721ea0d2c0448ba9040a010a044c00300be014c01e802b00f201cc3148017050e18e405e86f100fe0c5c30f83bf01520564710801d116d01fe5cb8159184d00ae00b84430c460a3c406830d006600f4029805f000609cc08b802b166901e602980030c3e017c143808100f218e47b980bd123d01e6315805e807b002c029801700be0a3c143800300f215540198577102602f430f8639007a01fc040887280ff18a430f8117123d01e602f800b00a6005c147800304e601e48bd8acf157a2b1c10284270de201fc5689187148501e602f80a9002e014c147800300f22584053809916464364595407980be0a3c001801716da2c94378815916de2d945ad405380060a3c02f8017221e29848838035194a17f406290f700f209cc02980890126054431585510152026404d921109de1714592409b81520e7c3e0877306ee2c9204cc55109b211c4089840316b247da049c39f0c562b4456584d90806027a044cac101122e444b08b8a8113029c59d40538c56014c5738bfb170e02a420180930781014e561802b963e02a42a883a502a208141b983c11d921dac3b884ef085210ac3af81970e1a1ecc8a7822705320a5c029802b168e0694202407980060a3c00b910f14c2017c0488b4502a2022403c8961181d022662f80a7176101e6591881916c5017e044828f002e0a1c02f910f1661017e03c828f050e017c5994079802e0e0c8b78d9e80bf02640058089002e0a1c02f827d150e291c88390f707522a0c03c8a7c8133002c0448017050e000c5c18ad3018a441c87b83a916fa2dfc5bb80798806189c26c809e80bf0224143801700f2017c2bb846b17c5017e883857708d6017a03cc017086a181403c916f002e000c04c861f220e017e02f802e81330a1c31386391c31022600b828700061b3c04c8555006646ac2bb8813017e187c04486390136189c04c8033050e0a3c599409b9c321bc45c28a8900f22f9204cc287013227d4001828701322dfc00b828f0aee0cbc05f846b09e636840a68bdf0cbe03cc54140998d9e005c1478287000602642bb832f08d613cc0a6814b0c3e02240e78d9308063d5c6f484211e55026600b8287005e2d9437889fa812f025c37c80dc812f31ac37f8c4280ff181c291808f19a201fa049c7710f66014a048cac90126024404b8afb02921bfc6588b0c812f3c8c56440939e462bea048c6f9161d023e1bc918080ff01e4303843e80eb14a491640738aee005a038c4f9020101ae219881080cf3b9c20c8ee480ab42d402a403f877e00fa005c00b00e900d6264803480cb022c03940638b1e16140d080210c3901862d981f280b7005476080ec80a7119c2758462808b457c0674033802e23e434c8fd9010e3ec430740238c022d32010c38f218200cc01a802108d644541c780450ab2014401184c9079600ba028c14d005d00ce01a8033224d00e606b80db004d00ce1c790c100a1008e0018039004600ca028c161006a00841c7846b02124454022855509921ad416280ab005d01164ac8034804f051c01740238006022c6638006804315dc01a40139056004c1fd401d829604340a680d3003a032406c80f522e2461c2978ad517462e6c0a886c522f62e6428e8fd902162e7200ed17b008a053c0a5810d003a32c488380c500be2b545cc8ba317362e7429286c502150076022815d029e052c086814d01a600742ab880d22423d9427b851308ee05049439193008e2b545cc8b9b173a1b0c085401d808a052c086801d02de00843788adb17523b6c5c1402195ba2e1476d8baa803b011c3788ba2802f01ac0d48017006a01ac19883ea802f00d403588b100461bfc00e81050c06014402d91c1050a04d400b80270042193c02981ff0942100c77940538b463f32013c05b006a01ac45880170c5e188c03a80230dfe04c40298157238204d408983bb00a200740828603024617a4939859b06ca4044699802d0806076c78c8e59014a028416d81d71da607140ea8de91d76050401380cb07c1008680884031ebe44dc100401780461bfc03580351162016c8e0813500a20a1449883bb00a6055c03a813125b21a4400b864f0c8e418c20181db1ec202742f480fc802f00d403588b100b64b64348868500ea008c37f813100a6055c8e0813502260074082860300a20a14010855112620eec1d0817702461b2400b85a3055e186c39380a30bda02740e391f70e7e1d043af881d0f061c44173833f05260a5414d829d044e1f941b3811900560e24066852700e21b4c0d585ab08e210142624017a5b21a448d385011e12005c32185e91e01016e035807500461bfc098805302ae0e8400e8105006a22c4030806700b6199c19b813480b7188c03580230dfe00740828067040a018403a813100a6055c1d0860302ee054436180351162096c0548169066e1c8c3b881350e8a1a6406782df0059014e028806b004600740bb86ff020a01d409881510d8600d445883b70c4206f434d862300c2019c1d2820501521c8c12a823480a301ac0d4401d80d600740d4404d8bd600c42d886ba803b00d403588b100461bfc028806700ea04c48e08551026a013408c8003037a055c14a811300a6033402d818d080600740a280e309b2084c3268eee80b7))) (q (q (ReplayFast.packedGroup 6 0xb402a806900be13fc75780190bfa090400f80bb21ae00dc04185bd1f8a01d400d85930286017417886b6805b187c03f402580320b1403e91bd01ea435c2de80248037067403a4013802618fc00d402b8c9a00aa00bc02d002d003e0078016801b003400b40818102005a03ac075002d021606a801680fb0f6c00b4079a0c2005a038cc97002d01b6877801680d7456c00b40699eca005a033c555002d0186294801680bf155c00b40578ab2005a029c46b002d01362b98016808314bc00b403d807a3b9c2118dc4807b109420f8dc080770744010888c806b176c019cfed00060552016c5d10bd63c2c018800c805700ac029808908323caa015cf3b1eee10547ab401f8692439a00ecf7b1ec6104c7a2401b9dd63bcc2098efa80273bd477684131df9003e2aa91cd118100362bf80d51aa9002e86c80168007005c8bd800b005e00b4001800d001e006c03980bd022212b401f801d002600a439e801e80530b1441580628027002c0888017008232c400984a101020b12009c3b3003e0b141fd80990025007e87890111b263eb200ec0051fee0b1401d831d00a1006e00b8577002e002c05e860902220ecc406831d1e16097413881dd0099003e00b800b0a5e07ac6cf881500ae0d2c078831d0222424c219801b00e2003a006c02f005a0c44001814b00a2049c08e80f701d201cc0058017017e0444038806a800700b4001801700fa00bc7d2810d228204ac1428d93006a0032001c017005a2034017802d00060c6400b800b1f3e05940958051005217bc0788d9f00360d342bb80bd00e201b2001c31900a204ac7d2801d00061c2c6c982c480073e94086831900a204ac14280790016000c07c8d93058a20ac031802b00d100767d2810d0632014409581651f3e0a1400e819d0c72005c06285e70bd208740e4801e803b103c02882850bce17a400e81c90082027200ec40f002e014403085e500f2002c00182730a5a142403885730c7203ec00e810f0a7e17f432887fb0ffa200c7c988290e661d7c3c48049007a00cc0488af91f0a2ba2019c03d02a20e0409280b10d8a1b9434286bb0cbe00cc19f808f186230bc5ff84d905d5012679e8f2d0836377a019c03d06f21e6c1029292805b0124017802d00e602fc05e8331002e20546cf834d0692000c7e7861f237a1c2c297800b0222461c0198fd925ae019a019c0170a5e0b1439e82711fb24042016c017005a441c0168049002e00bc198915b0066182403b80868067005c8ad83310066000c30f808500be0282042c0030c3e0fe41fb80050b0a3fb403fc11700c701fc0318419083a37da031cde9084a3d5a016c049005e018c00b802d1312000c30f833100f2002c19481af00820214049809d039e0232049c14703ae05aa046d0d90d6e1fd409781f2810b1ad403087f51d8100b600180170c3e002c1988111065206bc02080a10c124b5c06a802d0136025c6f484b31bed018e00b80630103031404a4063802e00bc0248331010214b416286b5115617ac03186d681030ca406280aa80ff37fc7bb841b1ebd0126049802f009201e40a5805100b210e2024c02f0092005c0288093029604341428003011a187c00680f5230e019e02f809c801b000c30f800b001a18e4033809d087a00fc07d808480cf000c02fc0410df20202006c0030c3e037c00b807922424364289809d00820034033805f00fe0e6c0b187311f2605c2049c02f01260122050c0a11bee377420f8dfe8143028479d84251e81028621184211eed0276385809e805702745e8802b173102763028edb16f101a60348ad48127005c02880df0296043403c80030066441c04e8041001a0204049806700be01fc8f6873f0e66058c2898fd8813b005c2aa91cd0006005c883861f050a052c8ad80510e16027404fc09b1bd237dc2098ddc813b01dc75b8411059207f204dc09b1e76106c795409b8842105c7ab40498092005c88380330016221a049d1ab002d012600b916f0091015e07388148093005c01780790296075c005811100a2034c219814100ae0234279809300fa03d46cf918700920d2404cc34d1f8a09c2049c01709e602340058111012619ec06888868127000c00b8051039e052c03c80d302820164046861f00164a1c01f90d9058a0104304802d02362d42046c01700f200d42bb80bf018a052c0288fcf037102260298f4080ff00340c4806680f301cc00b846b0185019e09680c88083002c0018041008d017e1b7836d0191014e20f84131ebd012e025808c808b019c20a841f1ddd010e1988200807b2a641f68a96804b1fd400b40019b5e3a8c01e8ea31b5e106c750800108423a7c39e81f9032100066d78ea3084a3a943598daf1d46109475280011c5601147258ea92056010c0f7802505c23a6a021cdaf1d46109475284211d3e010c0c88ea0800336bc7518001007b1094752400180863a847518daf008a392c0008ced084200f41fe8e9f0b661c8401d84451d4e42348408e9b090a0bb405b8ea92056194c2e682e102b61f643474043808636ba022c0451d4a36bc751841b21be3a82022cdaf084a3a8a021c41b1d4500f621284211d4a018474f402b808a0f02005c02b007a002c029805f051e005c143800300e611ac30f800d008618e44068ac28087002c221862b1c06010c18b802f095a052c7bd8d930836) (ReplayFast.packedGroup 5 0x7ec757800f0b760082003c02d0022000c06080531aaa00840078eaf07f615f40028029000d003e00181cd003200d2005c011000603040008053001618e405780b3033a00ba000c00f005a0004010805307ee010a007c053001e00ec012800107ee000c00a8053001e00ec012800107ee00f2007c00f0006014c00083f700261934323801c801f003c008800321b60302007c003001e00c4015802d003700cc00d8f00805700c4029800107ee000c01581cc806b19346ff8f41082e3d7a019c01b0c8e3e0a018c05300020fdc001803b006200940e6403180a600ec01280010042003c02983f70c8e3d840188f42801f014c00083f7000600642fe800f0043014c679802120e900660018019005a00e200cc003001b006c001864f0c863c22000c003001a3f1400c801b0002003e32786431e1220fc77684231b910006001800d1f8a006400d800f0b0a00047c1883f1e8600947b0803188263de2000c5850b42191c7838f010b8e1b8c2dd85b700023c140c986530c4a0f7c257840320c63bc200dc63f0c9a1924781401980060064880804a803316bc2d880790bd20034443400f806200347e280530006003c00d883f0589003e2c28024801b161c2c2805f003200343768349001e058403d400f80320034008800300be1bb41aa8349047a003c01880530c3e006a007c58500a6000c7f190f1001e3fb200dc01b00b5006601680191aaa021401882c48033355403780531d821c2c1fc800519ea003400c82d5004d00b600880348053015c0fd820103ce3faa012c0110065008e1fb81f307f6009c028806b06362272008c0030046004402f806700524b5c00a802d0c9a191c04f8ff1004900b6008802300ce00a496b8003002a174401e40298022019c0118053000600b41629063007619340504011809a0044030804100a600a403b802e805300a4011804380060054326809e80530584029801101de008c001802921be00fe00a803d8c8e0092014c01100a605840d0925b00950046030804102c2008c02982c5005200ec30f90631fda022c0088059004e040c943832900c900a601180a1000619340164025804a012420980288073193c022402380a642e401180378032012a011c023216900660298018805b00f47748ef90842371a014c4171bf100967ac8049084237aa011c06b1311006600182c51d5e010c00c401f83ae05041fc803900e9006e03182370c9619047b0841b1c01006600c80810589006601282c51d5e0064028870b1c463e8c03181170006090400f8065017200fc0118046803300b400c8003058a0154036806b005200240028875063a050200cc003058a)) (q (ReplayFast.packedGroup 2 0x1c002803f00020044001806b033d00160038003000a16cc2dc800d0035001602983fb000a07cc000806b00a2009c004804f063a007a004c05303e600041fd8005001201ac013806100e204e2003c02d000e005c01b40078002014c00580070bd222fc0288023219d001e016801100060304029800704d2) (ReplayFast.packedGroup 0 0x730006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29213 : (runProg 6 (evenMask 217) (s29213,get4 s29213 0) p29213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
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
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h36 h39 h56 h64 h68 h72 h80 h103 h108 h120 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u100 := (R u36 Z1818 36)
  have u40 := (R u56 (R u39 (R u36 Z2036 36) 39) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29213 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3830,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1041 u68 68),(R Z4982 u12 12),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1765,Z5601,Z1765,Z1765⟩,⟨(R u56 Z2748 56),(R Z6870 u68 68),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u72 Z275 72),Z4167,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u72 Z1230 72),Z5108,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u109 Z2122 109),(R Z5988 u68 68),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2991,(R (R Z7445 u40 40) u80 80),Z2991,Z2991⟩⟩,⟨⟨Z506,Z4446,Z506,Z506⟩,⟨Z1412,Z5266,Z1412,Z1412⟩,⟨(R u109 Z2319 109),(R Z6422 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3280 64),Z7673,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R Z772 u80 80),Z4702,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1528 93),Z5426,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2499 49),Z6654,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3572,(R Z7827 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3876,Z35,Z35⟩,⟨Z1108,(R Z5010 u12 12),Z1108,Z1108⟩,⟨(R u36 Z1833 36),Z5661,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2786 u120 120),Z7163,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u39 Z315 39),Z4212,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u93 Z1286 93),Z5147,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2180,(R Z6024 u68 68),Z2180,Z2180⟩,⟨(R u124 Z3035 124),Z7503,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z543,Z4506,Z543,Z543⟩,⟨Z1451,(R Z5318 u20 20),Z1451,Z1451⟩,⟨(R u45 Z2336 45),Z6472,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3357,Z7719,Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4910 u12 12),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1565 29),Z5462,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2522,(R Z6770 u68 68),Z2522,Z2522⟩,Z3615⟩⟩,⟨⟨⟨Z88,(R Z4070 u12 12),Z88,Z88⟩,⟨Z1144,(R Z5056 u12 12),Z1144,Z1144⟩,⟨Z1949,Z5741,Z1949,Z1949⟩,⟨(R u56 Z2844 56),(R Z7298 u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R (R u72 (R Z400 u68 68) 72) u80 80),(R Z4294 u20 20),(R (R u72 (R Z400 u68 68) 72) u80 80),(R (R u72 (R Z400 u68 68) 72) u80 80)⟩,⟨Z1343,(R Z5195 u20 20),Z1343,Z1343⟩,⟨Z2212,Z6146,Z2212,Z2212⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),(R Z7543 u40 40),(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩,⟨⟨Z564,Z4546,Z564,Z564⟩,⟨(R u29 Z1478 29),(R Z5351 u20 20),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2383 45),(R Z6543 u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3463,Z7754,Z3463,Z3463⟩⟩,⟨⟨Z932,(R Z4935 u12 12),Z932,Z932⟩,⟨(R u64 Z1616 64),Z5516,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u113 Z2558 113),(R Z6819 u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4115 u12 12),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1177,(R Z5082 u20 20),Z1177,Z1177⟩,⟨(R (R u39 Z1999 39) u40 40),Z5845,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨Z2965,(R Z7379 u108 108),Z2965,Z2965⟩⟩,⟨⟨Z465,Z4362,Z465,Z465⟩,⟨Z1380,Z5230,Z1380,Z1380⟩,⟨(R u45 Z2297 45),(R Z6307 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3211,Z7638,Z3211,Z3211⟩⟩,⟨⟨Z692,Z4652,Z692,Z692⟩,⟨(R u93 Z1496 93),(R Z5389 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2433 u103 103),Z6586,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3530,Z7783,Z3530,Z3530⟩⟩,⟨⟨Z984,(R Z4959 u12 12),Z984,Z984⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5554,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2616 113),(R Z6845 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3847,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1057 29),(R Z4989 u12 12),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5607,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2759,(R Z6878 u68 68),Z2759,Z2759⟩⟩,⟨⟨(R u72 Z284 72),Z4182,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1238,Z5114,Z1238,Z1238⟩,⟨Z2139,(R Z5996 u68 68),Z2139,Z2139⟩,⟨Z3016,(R (R Z7454 u80 80) u108 108),Z3016,Z3016⟩⟩,⟨⟨Z510,Z4452,Z510,Z510⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z5284,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2323 109),Z6430,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3319,Z7678,Z3319,Z3319⟩⟩,⟨⟨Z780,Z4706,Z780,Z780⟩,⟨(R u93 Z1532 93),Z5432,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2508 113),Z6664,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3581,Z7846,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1118,(R Z5024 u12 12),Z1118,Z1118⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5700,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u56 Z2796 56),(R Z7198 u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u39 Z320 39),Z4231,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1304,Z5164,Z1304,Z1304⟩,⟨(R Z2185 u108 108),Z6054,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3043,Z7510,Z3043,Z3043⟩⟩,⟨⟨Z547,Z4519,Z547,Z547⟩,⟨(R u124 Z1455 124),(R Z5325 u20 20),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2356 109),Z6495,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3405,Z7735,Z3405,Z3405⟩⟩,⟨⟨(R Z906 u20 20),(R Z4916 u12 12),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1569 29),Z5479,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2530 49),(R (R (R Z6786 u68 68) u80 80) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4079 u12 12),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,Z5060,Z1148,Z1148⟩,⟨Z1962,Z5752,Z1962,Z1962⟩,⟨(R u64 (R u56 Z2851 56) 64),(R Z7305 u80 80),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R (R u72 (R Z405 u68 68) 72) u80 80),Z4314,(R (R u72 (R Z405 u68 68) 72) u80 80),(R (R u72 (R Z405 u68 68) 72) u80 80)⟩,⟨Z1353,(R Z5201 u20 20),Z1353,Z1353⟩,⟨Z2232,(R Z6175 u80 80),Z2232,Z2232⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7559,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4551,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1484 93),(R Z5358 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6550,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3471,Z7761,Z3471,Z3471⟩⟩,⟨⟨Z953,(R (R Z4940 u12 12) u20 20),Z953,Z953⟩,⟨Z1627,Z5523,Z1627,Z1627⟩,⟨(R u49 Z2588 49),(R Z6825 u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4122,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1193,Z5088,Z1193,Z1193⟩,⟨(R u39 Z2003 39),Z5856,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R Z2972 u60 60),(R Z7407 u80 80),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z488,Z4387,Z488,Z488⟩,⟨Z1389,Z5236,Z1389,Z1389⟩,⟨(R u45 Z2301 45),(R Z6330 u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3259 u128 128),Z7646,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z715,Z4667,Z715,Z715⟩,⟨Z1500,(R Z5402 u20 20),Z1500,Z1500⟩,⟨(R u64 Z2451 64),(R Z6606 u40 40),(R u64 Z2451 64),(R u64 Z2451 64)⟩,⟨Z3536,(R (R Z7798 u40 40) u108 108),Z3536,Z3536⟩⟩,⟨⟨Z1016,(R Z4965 u12 12),Z1016,Z1016⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5570,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u124 Z2669 124),(R Z6851 u68 68),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3856,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),(R Z4996 u12 12),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1817 u103 103),Z5638,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2777,(R Z7002 u108 108),Z2777,Z2777⟩⟩,⟨⟨(R u72 Z288 72),Z4194,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R Z1249 u120 120),Z5127,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2150,(R (R Z6004 u68 68) u108 108),Z2150,Z2150⟩,⟨(R u124 Z3026 124),(R (R Z7463 u40 40) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z528,Z4470,Z528,Z528⟩,⟨Z1442,Z5298,Z1442,Z1442⟩,⟨(R u109 Z2328 109),Z6451,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3333,Z7692,Z3333,Z3333⟩⟩,⟨⟨(R (R Z802 u8 8) u12 12),Z4731,(R (R Z802 u8 8) u12 12),(R (R Z802 u8 8) u12 12)⟩,⟨(R u93 Z1536 93),Z5442,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2512 113),Z6682,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3884,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1125,(R Z5037 u12 12),Z1125,Z1125⟩,⟨(R u109 Z1917 109),Z5719,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2831,Z7260,Z2831,Z2831⟩⟩,⟨⟨(R u72 Z331 72),Z4246,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1321,Z5178,Z1321,Z1321⟩,⟨Z2192,Z6082,Z2192,Z2192⟩,⟨(R u124 Z3082 124),(R Z7524 u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z555,Z4528,Z555,Z555⟩,⟨(R u124 Z1459 124),(R Z5338 u20 20),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2360 109),Z6512,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3451,(R (R Z7741 u40 40) u108 108),Z3451,Z3451⟩⟩,⟨⟨Z922,(R Z4922 u12 12),Z922,Z922⟩,⟨(R u93 Z1583 93),Z5493,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2550 113),(R Z6796 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4094 u12 12),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1160,Z5066,Z1160,Z1160⟩,⟨Z1969,Z5802,Z1969,Z1969⟩,⟨(R u56 (R Z2863 u40 40) 56),(R Z7346 u108 108),(R u56 (R Z2863 u40 40) 56),(R u56 (R Z2863 u40 40) 56)⟩⟩,⟨⟨Z429,Z4328,Z429,Z429⟩,⟨Z1357,(R Z5207 u20 20),Z1357,Z1357⟩,⟨(R Z2238 u108 108),Z6214,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u64 Z3169 64),(R Z7598 u108 108),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4600,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1488 93),(R Z5367 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6570 u40 40),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3493,(R Z7771 u40 40),Z3493,Z3493⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4947 u12 12) u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5533,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2602 113),(R Z6834 u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3719⟩⟩,⟨⟨⟨Z255,Z4136,Z255,Z255⟩,⟨Z1200,Z5093,Z1200,Z1200⟩,⟨(R u45 Z2084 45),(R Z5958 u68 68),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2979,(R (R Z7426 u40 40) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z496,Z4415,Z496,Z496⟩,⟨Z1395,Z5247,Z1395,Z1395⟩,⟨(R u45 Z2310 45),Z6362,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u64 (R u56 Z3266 56) 64),Z7654,(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩,⟨⟨(R Z721 u80 80),Z4675,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1504 29),(R Z5410 u20 20),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6632 u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3542,(R Z7804 u40 40),Z3542,Z3542⟩⟩,⟨⟨Z1026,(R Z4970 u12 12),Z1026,Z1026⟩,⟨Z1737,Z5576,Z1737,Z1737⟩,⟨(R u113 Z2708 113),(R (R Z6857 u40 40) u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1095,(R Z5003 u12 12),Z1095,Z1095⟩,⟨(R u36 Z1826 36),Z5646,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R Z2781 u120 120),Z7027,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z293,Z4203,Z293,Z293⟩,⟨(R u29 Z1261 29),Z5141,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2160,(R Z6012 u68 68),Z2160,Z2160⟩,⟨(R u124 Z3031 124),(R Z7481 u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z537 u12 12),Z4487,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1447,Z5306,Z1447,Z1447⟩,⟨(R u45 Z2332 45),(R Z6462 u40 40),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3351,Z7700,Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4906 u12 12),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1555 29),Z5455,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2516 113),(R Z6726 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4050 u12 12),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1135,(R Z5045 u12 12),Z1135,Z1135⟩,⟨(R Z1945 u40 40),Z5733,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2837 u103 103) u120 120),Z7285,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z382 72),(R Z4254 u20 20),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1328,Z5186,Z1328,Z1328⟩,⟨Z2203,Z6122,Z2203,Z2203⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z7532 u108 108),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z560,Z4533,Z560,Z560⟩,⟨(R u29 Z1473 29),(R Z5345 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2364 109),Z6535,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3456,(R Z7748 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z927,(R Z4928 u12 12),Z927,Z927⟩,⟨(R u93 Z1593 93),Z5501,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2554 113),(R Z6801 u68 68),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4099 u12 12),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1171,Z5072,Z1171,Z1171⟩,⟨Z1975,Z5810,Z1975,Z1975⟩,⟨(R u113 Z2933 113),Z7365,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4347,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1368,Z5217,Z1368,Z1368⟩,⟨(R u36 Z2244 36),Z6272,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R Z3206 u128 128),(R Z7614 u108 108),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4614,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1492 93),(R Z5383 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2412 109),(R Z6576 u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3505,(R Z7778 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z971,(R Z4953 u12 12),Z971,Z971⟩,⟨Z1659,Z5540,Z1659,Z1659⟩,⟨(R u113 Z2612 113),(R (R Z6841 u68 68) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3730⟩⟩,⟨⟨⟨Z267,Z4147,Z267,Z267⟩,⟨(R u56 Z1210 56),Z5100,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u109 Z2110 109),(R Z5980 u68 68),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2986 124),(R (R Z7437 u80 80) u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z500,Z4427,Z500,Z500⟩,⟨Z1408,Z5259,Z1408,Z1408⟩,⟨(R u109 Z2315 109),Z6382,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R u56 Z3273 56) 64),(R Z7667 u108 108),(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩,⟨⟨Z747,Z4688,Z747,Z747⟩,⟨(R u29 Z1508 29),Z5420,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R Z6638 u108 108),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,⟨Z3566,(R Z7819 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R Z1036 u68 68),(R Z4977 u12 12),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R Z1760 u100 100),Z5587,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2720 113),(R (R Z6865 u68 68) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3832,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1042,(R Z4984 u12 12),Z1042,Z1042⟩,⟨(R u39 (R u36 Z1770 36) 39),Z5602,(R u39 (R u36 Z1770 36) 39),(R u39 (R u36 Z1770 36) 39)⟩,⟨(R u56 Z2749 56),(R Z6874 u68 68),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u72 Z276 72),Z4170,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1232,Z5109,Z1232,Z1232⟩,⟨Z2133,(R Z5990 u68 68),Z2133,Z2133⟩,⟨Z2997,(R (R Z7446 u80 80) u108 108),Z2997,Z2997⟩⟩,⟨⟨Z507,Z4447,Z507,Z507⟩,⟨Z1413,Z5267,Z1413,Z1413⟩,⟨(R u109 Z2320 109),(R Z6424 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 (R u56 Z3284 56) 64),Z7674,(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩,⟨⟨(R Z773 u80 80),Z4703,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1529 93),Z5429,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2505 49),Z6656,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3575,Z7833,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1111,(R Z5011 u12 12),Z1111,Z1111⟩,⟨(R u36 Z1834 36),Z5662,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2787,Z7165,Z2787,Z2787⟩⟩,⟨⟨(R u39 Z316 39),Z4219,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u93 Z1287 93),Z5158,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2182,Z6030,Z2182,Z2182⟩,⟨Z3037,(R Z7505 u108 108),Z3037,Z3037⟩⟩,⟨⟨Z544,Z4507,Z544,Z544⟩,⟨(R u124 Z1452 124),(R Z5320 u20 20),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2337 45),Z6474,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3373,Z7725,Z3373,Z3373⟩⟩,⟨⟨Z883,(R Z4912 u12 12),Z883,Z883⟩,⟨(R u29 Z1566 29),Z5463,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2526 49),(R Z6774 u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4071 u12 12),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1145,(R Z5057 u20 20),Z1145,Z1145⟩,⟨(R Z1950 u40 40),Z5742,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z7301 u80 80),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),(R Z4295 u20 20),(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨Z1347,(R Z5196 u20 20),Z1347,Z1347⟩,⟨Z2214,Z6150,Z2214,Z2214⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7544 u40 40),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z594,Z4547,Z594,Z594⟩,⟨(R u29 Z1479 29),(R Z5352 u20 20),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6544 u108 108),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3464,Z7755,Z3464,Z3464⟩⟩,⟨⟨Z933,(R Z4936 u12 12),Z933,Z933⟩,⟨(R u64 Z1624 64),Z5519,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2575,(R Z6820 u68 68),Z2575,Z2575⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4116 u12 12),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1180,(R Z5083 u20 20),Z1180,Z1180⟩,⟨(R (R u39 Z2000 39) u40 40),Z5846,(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨(R Z2968 u60 60),Z7390,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z478,Z4367,Z478,Z478⟩,⟨Z1381,Z5233,Z1381,Z1381⟩,⟨(R u45 Z2298 45),(R Z6311 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 Z3216 64),Z7639,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z694,Z4654,Z694,Z694⟩,⟨(R u93 Z1497 93),(R Z5397 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2435,Z6588,Z2435,Z2435⟩,⟨Z3531,Z7787,Z3531,Z3531⟩⟩,⟨⟨Z985,(R Z4960 u12 12),Z985,Z985⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5557,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2617 113),(R (R Z6848 u40 40) u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3852,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1070 93),(R Z4990 u12 12),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5620,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2768,(R Z6934 u80 80),Z2768,Z2768⟩⟩,⟨⟨(R u72 Z285 72),Z4183,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u72 Z1239 72),Z5116,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2144,(R (R Z5998 u40 40) u68 68),Z2144,Z2144⟩,⟨Z3018,(R Z7455 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z511,Z4463,Z511,Z511⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z5293,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2324 109),Z6432,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3320,Z7680,Z3320,Z3320⟩⟩,⟨⟨Z781,Z4707,Z781,Z781⟩,⟨(R u93 Z1533 93),Z5437,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2509 113),Z6668,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1119,(R Z5027 u12 12),Z1119,Z1119⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5701,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z7203,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R Z321 u8 8),Z4234,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1307,Z5173,Z1307,Z1307⟩,⟨(R Z2186 u108 108),Z6062,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3044,(R Z7514 u40 40),Z3044,Z3044⟩⟩,⟨⟨Z548,Z4520,Z548,Z548⟩,⟨Z1456,(R Z5326 u20 20),Z1456,Z1456⟩,⟨(R u109 Z2357 109),Z6500,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3413,Z7736,Z3413,Z3413⟩⟩,⟨⟨(R Z907 u20 20),(R Z4919 u12 12),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1580 93),Z5480,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2531 49),(R (R Z6787 u68 68) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4080 u12 12),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1154,Z5061,Z1154,Z1154⟩,⟨Z1963,Z5797,Z1963,Z1963⟩,⟨(R u56 Z2853 56),Z7308,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z406,Z4316,Z406,Z406⟩,⟨Z1354,(R Z5202 u20 20),Z1354,Z1354⟩,⟨Z2235,Z6186,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7590 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z4552,(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1485 93),(R Z5361 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2394 45),Z6552,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3488,Z7763,Z3488,Z3488⟩⟩,⟨⟨Z954,(R (R Z4943 u12 12) u20 20),Z954,Z954⟩,⟨Z1643,Z5527,Z1643,Z1643⟩,⟨(R u49 Z2589 49),(R Z6829 u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4123,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1195,Z5089,Z1195,Z1195⟩,⟨(R u72 Z2071 72),Z5862,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u124 Z2973 124),(R (R Z7416 u80 80) u108 108),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z489,Z4388,Z489,Z489⟩,⟨Z1390,Z5242,Z1390,Z1390⟩,⟨(R u45 Z2303 45),(R Z6335 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3260 u128 128),Z7647,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z718 u80 80),Z4671,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1501 29),(R Z5403 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u64 Z2454 64),(R Z6608 u40 40),(R u64 Z2454 64),(R u64 Z2454 64)⟩,⟨Z3538,(R (R Z7799 u40 40) u108 108),Z3538,Z3538⟩⟩,⟨⟨Z1019,(R Z4966 u12 12),Z1019,Z1019⟩,⟨Z1712,Z5571,Z1712,Z1712⟩,⟨(R (R Z2677 u100 100) u120 120),(R Z6852 u68 68),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3857,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1083 93),(R Z4997 u12 12),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u36 Z1820 36),Z5641,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2778,Z7004,Z2778,Z2778⟩⟩,⟨⟨(R u72 Z289 72),Z4195,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1254,Z5133,Z1254,Z1254⟩,⟨Z2157,(R Z6006 u68 68),Z2157,Z2157⟩,⟨(R u124 Z3028 124),(R (R Z7470 u80 80) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z531,Z4471,Z531,Z531⟩,⟨(R u124 Z1443 124),Z5301,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2329,Z6454,Z2329,Z2329⟩,⟨Z3335,Z7693,Z3335,Z3335⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4732,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1552,Z5443,Z1552,Z1552⟩,⟨(R u113 Z2513 113),Z6684,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1131,(R Z5040 u12 12),Z1131,Z1131⟩,⟨(R Z1920 u103 103),Z5720,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7272 u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z332 72),Z4247,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1322,Z5181,Z1322,Z1322⟩,⟨Z2197,Z6084,Z2197,Z2197⟩,⟨(R u124 Z3087 124),Z7526,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z556,Z4530,Z556,Z556⟩,⟨Z1460,(R Z5339 u20 20),Z1460,Z1460⟩,⟨(R u109 Z2361 109),Z6514,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3452,(R Z7742 u40 40),Z3452,Z3452⟩⟩,⟨⟨Z924,(R Z4924 u12 12),Z924,Z924⟩,⟨(R u93 Z1590 93),Z5494,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2551 113),(R Z6797 u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4095 u12 12),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,Z5067,Z1167,Z1167⟩,⟨Z1971,Z5805,Z1971,Z1971⟩,⟨(R u49 Z2895 49),(R Z7355 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4334,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1358,Z5208,Z1358,Z1358⟩,⟨(R Z2239 u108 108),(R Z6235 u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3183,Z7600,Z3183,Z3183⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4602,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1489 93),(R Z5368 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2398 45),(R Z6573 u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3495,(R Z7772 u40 40),Z3495,Z3495⟩⟩,⟨⟨Z967,(R (R Z4950 u12 12) u20 20),Z967,Z967⟩,⟨(R (R Z1656 u80 80) u128 128),Z5535,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2603 113),(R Z6835 u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3721⟩⟩,⟨⟨⟨Z256,Z4142,Z256,Z256⟩,⟨Z1201,Z5095,Z1201,Z1201⟩,⟨(R u45 Z2089 45),(R Z5966 u68 68),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u124 Z2983 124),(R Z7428 u80 80),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z497,Z4419,Z497,Z497⟩,⟨Z1396,Z5253,Z1396,Z1396⟩,⟨(R u45 Z2312 45),(R Z6370 u40 40),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3267 64),Z7655,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z722,Z4676,Z722,Z722⟩,⟨(R u29 Z1505 29),(R Z5411 u20 20),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R Z6634 u108 108),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3543,(R Z7808 u40 40),Z3543,Z3543⟩⟩,⟨⟨Z1028,(R Z4972 u12 12),Z1028,Z1028⟩,⟨Z1755,Z5579,Z1755,Z1755⟩,⟨(R u113 Z2713 113),(R (R Z6858 u40 40) u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1098,(R Z5005 u12 12),Z1098,Z1098⟩,⟨(R u36 Z1827 36),Z5652,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2782 u120 120),Z7029,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z298,Z4207,Z298,Z298⟩,⟨(R u29 Z1266 29),Z5142,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2161,(R Z6014 u68 68),Z2161,Z2161⟩,⟨(R u124 Z3032 124),Z7489,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z539,Z4494,Z539,Z539⟩,⟨(R u124 Z1448 124),Z5312,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2333 45),(R Z6466 u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3352,(R (R Z7705 u40 40) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4907 u12 12),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1556 29),Z5457,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2517 113),(R (R Z6757 u68 68) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4051 u12 12),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1140,(R Z5046 u12 12),Z1140,Z1140⟩,⟨(R Z1946 u40 40),Z5736,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7293 u80 80),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4269 u20 20),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1330,Z5192,Z1330,Z1330⟩,⟨Z2205,Z6130,Z2205,Z2205⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z7534,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨Z561,Z4534,Z561,Z561⟩,⟨(R u29 Z1474 29),(R Z5346 u20 20),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2365 109),Z6536,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3458,(R Z7749 u108 108),Z3458,Z3458⟩⟩,⟨⟨Z928,(R Z4930 u12 12),Z928,Z928⟩,⟨(R u93 Z1594 93),Z5502,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2555 113),(R Z6802 u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4103 u12 12),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1172,(R Z5073 u20 20),Z1172,Z1172⟩,⟨(R u39 Z1990 39),Z5816,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2934 113),Z7368,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4350,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,Z5220,Z1369,Z1369⟩,⟨(R u36 Z2247 36),Z6274,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R Z3207 u128 128),Z7625,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4615,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1493 93),(R Z5384 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2420 109),Z6578,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3506,(R Z7779 u108 108),Z3506,Z3506⟩⟩,⟨⟨Z979,(R Z4954 u12 12),Z979,Z979⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5541,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2613 113),(R Z6842 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3733⟩⟩,⟨⟨⟨(R Z268 u8 8),Z4155,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u56 Z1216 56),Z5101,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u109 Z2115 109),(R Z5982 u68 68),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2987 124),(R Z7439 u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z501,Z4434,Z501,Z501⟩,⟨Z1409,Z5261,Z1409,Z1409⟩,⟨(R u109 Z2316 109),Z6402,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3274 64),(R Z7668 u108 108),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z748,Z4690,Z748,Z748⟩,⟨(R u29 Z1509 29),Z5422,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2492 49),(R Z6639 u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3568,(R Z7823 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R Z1038 u68 68),(R Z4978 u12 12),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R Z1761 u100 100),Z5592,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2731,(R (R Z6866 u68 68) u108 108),Z2731,Z2731⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3842,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1044 29),(R Z4985 u12 12),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z1782 39),Z5603,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u56 Z2750 56),(R Z6875 u68 68),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u72 Z277 72),Z4171,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u72 Z1233 72),Z5110,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2136,(R Z5992 u68 68),Z2136,Z2136⟩,⟨Z2999,(R Z7447 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z508,Z4450,Z508,Z508⟩,⟨Z1414,Z5280,Z1414,Z1414⟩,⟨(R u109 Z2321 109),Z6426,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3317,Z7675,Z3317,Z3317⟩⟩,⟨⟨(R Z774 u80 80),Z4704,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1530 93),Z5430,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2506 113),Z6658,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3577,Z7835,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,(R Z5022 u12 12),Z1114,Z1114⟩,⟨(R u36 Z1838 36),Z5675,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z7189 u80 80),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R u39 Z318 39),Z4227,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u93 Z1292 93),Z5160,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2183 u108 108),Z6046,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3038,Z7506,Z3038,Z3038⟩⟩,⟨⟨Z545,Z4511,Z545,Z545⟩,⟨Z1453,(R Z5321 u20 20),Z1453,Z1453⟩,⟨(R u45 Z2338 45),Z6478,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3375,(R Z7733 u40 40),Z3375,Z3375⟩⟩,⟨⟨Z901,(R Z4914 u12 12),Z901,Z901⟩,⟨(R u29 Z1567 29),Z5474,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2527 49),(R (R Z6783 u68 68) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4075 u12 12),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1146,Z5058,Z1146,Z1146⟩,⟨Z1951,Z5745,Z1951,Z1951⟩,⟨(R u56 Z2847 56),(R Z7302 u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u72 (R Z402 u68 68) 72),(R Z4306 u20 20),(R u72 (R Z402 u68 68) 72),(R u72 (R Z402 u68 68) 72)⟩,⟨Z1348,(R Z5197 u20 20),Z1348,Z1348⟩,⟨Z2215,Z6154,Z2215,Z2215⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7547 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4548,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u29 Z1481 29),(R Z5356 u20 20),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2385 45),Z6546,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3465,Z7759,Z3465,Z3465⟩⟩,⟨⟨Z934,(R (R Z4937 u12 12) u20 20),Z934,Z934⟩,⟨(R u64 Z1625 64),Z5520,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u49 Z2579 49),(R (R Z6822 u68 68) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4118 u12 12),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1181,(R Z5086 u20 20),Z1181,Z1181⟩,⟨(R (R u39 Z2001 39) u40 40),Z5852,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨(R Z2969 u60 60),(R (R Z7403 u40 40) u80 80),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R Z485 u12 12),Z4378,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1383,Z5234,Z1383,Z1383⟩,⟨(R u45 Z2299 45),(R Z6315 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3237,Z7643,Z3237,Z3237⟩⟩,⟨⟨Z695,Z4655,Z695,Z695⟩,⟨(R u93 Z1498 93),(R Z5398 u20 20),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u64 Z2445 64),Z6596,(R u64 Z2445 64),(R u64 Z2445 64)⟩,⟨Z3533,Z7789,Z3533,Z3533⟩⟩,⟨⟨Z986,(R Z4961 u12 12),Z986,Z986⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5558,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2628,(R (R Z6849 u68 68) u108 108),Z2628,Z2628⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1076 93),(R Z4991 u12 12),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5623,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2769,(R Z6942 u80 80),Z2769,Z2769⟩⟩,⟨⟨(R u72 Z286 72),Z4187,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u72 Z1241 72),Z5122,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2145,(R (R Z6000 u40 40) u68 68),Z2145,Z2145⟩,⟨(R Z3020 u60 60),(R Z7459 u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z512,Z4466,Z512,Z512⟩,⟨Z1440,Z5296,Z1440,Z1440⟩,⟨(R u109 Z2325 109),Z6434,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3323,Z7688,Z3323,Z3323⟩⟩,⟨⟨Z787,Z4708,Z787,Z787⟩,⟨(R u93 Z1534 93),Z5438,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2510 113),Z6674,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3882,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1121,(R Z5028 u12 12),Z1121,Z1121⟩,⟨(R u109 Z1905 109),Z5707,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u39 Z2807 39),(R Z7250 u108 108),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u72 Z328 72),Z4235,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1309,Z5176,Z1309,Z1309⟩,⟨(R Z2188 u108 108),Z6078,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3051,Z7522,Z3051,Z3051⟩⟩,⟨⟨Z550,Z4526,Z550,Z550⟩,⟨(R u124 Z1457 124),(R Z5329 u20 20),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2358 109),(R Z6506 u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3422,Z7737,Z3422,Z3422⟩⟩,⟨⟨Z920,(R Z4920 u12 12),Z920,Z920⟩,⟨(R u93 Z1581 93),Z5489,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2532 49),(R (R Z6789 u68 68) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4087 u12 12),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1155,Z5062,Z1155,Z1155⟩,⟨Z1966,Z5800,Z1966,Z1966⟩,⟨(R u64 (R u56 Z2855 56) 64),(R Z7312 u40 40),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨(R u1 Z408 1),Z4326,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1355,(R Z5203 u20 20),Z1355,Z1355⟩,⟨(R Z2236 u108 108),(R Z6207 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7592,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z4595,(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1486 93),(R Z5364 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),Z6554,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3489,(R (R Z7769 u40 40) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4945 u12 12) u20 20),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1653 u80 80),Z5530,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2590 49),(R Z6830 u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3716⟩⟩,⟨⟨⟨Z244,(R Z4126 u20 20),Z244,Z244⟩,⟨Z1196,Z5090,Z1196,Z1196⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z5868,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R u124 Z2975 124),(R Z7423 u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z491,Z4395,Z491,Z491⟩,⟨Z1393,Z5245,Z1393,Z1393⟩,⟨(R u45 Z2306 45),Z6354,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3261 u128 128),Z7648,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z719 u80 80),Z4672,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1502 29),(R Z5406 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2457 u40 40),(R Z6610 u40 40),(R Z2457 u40 40),(R Z2457 u40 40)⟩,⟨Z3539,(R (R Z7800 u40 40) u108 108),Z3539,Z3539⟩⟩,⟨⟨Z1022,(R Z4967 u12 12),Z1022,Z1022⟩,⟨(R u36 Z1723 36),Z5572,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2681,(R Z6853 u68 68),Z2681,Z2681⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1088 93),(R Z5000 u12 12),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u36 Z1821 36),Z5642,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2779,(R Z7011 u40 40),Z2779,Z2779⟩⟩,⟨⟨Z290,Z4196,Z290,Z290⟩,⟨(R u29 Z1255 29),Z5136,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2158,(R Z6008 u68 68),Z2158,Z2158⟩,⟨(R u124 Z3029 124),(R Z7474 u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z533 u12 12),Z4472,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1445,Z5302,Z1445,Z1445⟩,⟨(R u45 Z2330 45),Z6456,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3337,Z7694,Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4904 u12 12),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1553,Z5449,Z1553,Z1553⟩,⟨(R u113 Z2514 113),(R Z6721 u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1133,(R Z5041 u12 12),Z1133,Z1133⟩,⟨Z1924,Z5723,Z1924,Z1924⟩,⟨(R Z2835 u120 120),(R Z7273 u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u72 Z334 72),Z4250,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1323,Z5182,Z1323,Z1323⟩,⟨Z2198,Z6086,Z2198,Z2198⟩,⟨(R u124 Z3093 124),Z7527,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z557,Z4531,Z557,Z557⟩,⟨(R u29 Z1470 29),(R Z5340 u20 20),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2362 109),Z6519,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3454,(R Z7743 u40 40),Z3454,Z3454⟩⟩,⟨⟨Z925,(R Z4925 u12 12),Z925,Z925⟩,⟨(R u93 Z1591 93),Z5497,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2552 113),(R (R Z6798 u40 40) u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4096 u12 12),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1169,Z5068,Z1169,Z1169⟩,⟨Z1972,Z5806,Z1972,Z1972⟩,⟨(R u113 Z2921 113),Z7357,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4336,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1359,Z5211,Z1359,Z1359⟩,⟨(R Z2240 u108 108),Z6255,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3201,(R (R Z7605 u40 40) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4603,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1490 93),(R Z5371 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),(R Z6574 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3498,(R Z7776 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z968,(R (R Z4951 u12 12) u20 20),Z968,Z968⟩,⟨(R (R Z1657 u80 80) u128 128),Z5536,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2604 113),(R Z6839 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3722⟩⟩,⟨⟨⟨Z264,Z4143,Z264,Z264⟩,⟨Z1203,Z5096,Z1203,Z1203⟩,⟨(R u45 Z2090 45),(R Z5974 u68 68),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z2984 124),(R Z7429 u80 80),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z498,Z4422,Z498,Z498⟩,⟨Z1402,Z5256,Z1402,Z1402⟩,⟨(R u109 Z2313 109),(R Z6372 u40 40),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3268 64),Z7656,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z724,Z4686,Z724,Z724⟩,⟨(R u29 Z1506 29),(R Z5417 u20 20),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6635 u108 108),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3563,(R Z7810 u40 40),Z3563,Z3563⟩⟩,⟨⟨Z1030,(R Z4973 u12 12),Z1030,Z1030⟩,⟨Z1756,Z5580,Z1756,Z1756⟩,⟨(R u113 Z2714 113),(R (R Z6863 u68 68) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1101,(R Z5006 u12 12),Z1101,Z1101⟩,⟨(R u36 Z1828 36),Z5654,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2783 u120 120),(R (R Z7075 u80 80) u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z300,Z4210,Z300,Z300⟩,⟨(R u29 Z1267 29),Z5143,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2162,(R Z6016 u68 68),Z2162,Z2162⟩,⟨(R u124 Z3033 124),(R Z7493 u40 40),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z541,Z4495,Z541,Z541⟩,⟨(R u124 Z1449 124),(R Z5313 u20 20),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2334 45),(R Z6468 u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3353,(R Z7713 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4908 u12 12),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1557 29),Z5458,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2519 113),(R (R Z6764 u68 68) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4055 u12 12),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1142,(R Z5049 u12 12),Z1142,Z1142⟩,⟨(R Z1947 u40 40),Z5737,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u56 Z2841 56),(R Z7295 u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u72 Z389 72),(R Z4270 u20 20),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1332,(R Z5193 u20 20),Z1332,Z1332⟩,⟨Z2210,Z6131,Z2210,Z2210⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7539 u40 40) u108 108),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z562,Z4535,Z562,Z562⟩,⟨(R u29 Z1476 29),(R Z5347 u20 20),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2381,(R Z6538 u40 40),Z2381,Z2381⟩,⟨Z3460,(R Z7750 u108 108),Z3460,Z3460⟩⟩,⟨⟨Z930,(R Z4931 u12 12),Z930,Z930⟩,⟨(R u93 Z1595 93),Z5508,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2556 113),(R Z6809 u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3684⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4104 u12 12),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1173,(R Z5077 u20 20),Z1173,Z1173⟩,⟨(R u39 Z1996 39),Z5841,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2942,(R (R Z7370 u40 40) u108 108),Z2942,Z2942⟩⟩,⟨⟨Z455,Z4351,Z455,Z455⟩,⟨Z1370,Z5221,Z1370,Z1370⟩,⟨(R u36 Z2253 36),Z6280,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R Z3208 u128 128),Z7634,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z671,Z4619,Z671,Z671⟩,⟨(R u93 Z1494 93),(R Z5385 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2421 109),Z6580,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3527,(R Z7780 u108 108),Z3527,Z3527⟩⟩,⟨⟨Z980,(R Z4955 u12 12),Z980,Z980⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5552,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2614 113),(R Z6843 u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3735⟩⟩,⟨⟨⟨(R Z269 u8 8),Z4163,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1228,Z5103,Z1228,Z1228⟩,⟨(R u109 Z2116 109),(R Z5984 u68 68),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2988 124),(R Z7440 u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z502,Z4435,Z502,Z502⟩,⟨Z1410,Z5262,Z1410,Z1410⟩,⟨(R u109 Z2317 109),Z6410,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 (R u56 Z3278 56) 64),(R Z7669 u108 108),(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩,⟨⟨Z750,Z4691,Z750,Z750⟩,⟨(R u29 Z1510 29),Z5424,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2496 49),(R Z6640 u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3569,(R Z7824 u108 108),Z3569,Z3569⟩⟩,⟨⟨(R Z1039 u68 68),(R Z4979 u12 12),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R Z1762 u100 100),Z5593,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2734,(R (R Z6867 u68 68) u108 108),Z2734,Z2734⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3845,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1056 29),(R Z4986 u12 12),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u39 Z1783 39),Z5606,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨Z2754,(R Z6876 u68 68),Z2754,Z2754⟩⟩,⟨⟨Z281,Z4172,Z281,Z281⟩,⟨(R u72 Z1235 72),Z5113,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2138,(R Z5994 u68 68),Z2138,Z2138⟩,⟨Z3011,(R Z7449 u80 80),Z3011,Z3011⟩⟩,⟨⟨Z509,Z4451,Z509,Z509⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z5283,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2322 109),Z6428,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3318,Z7676,Z3318,Z3318⟩⟩,⟨⟨Z776,Z4705,Z776,Z776⟩,⟨(R u93 Z1531 93),Z5431,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),Z6660,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3578,Z7844,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1117,(R Z5023 u12 12),Z1117,Z1117⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5678,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R Z7195 u80 80) u108 108),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u39 Z319 39),Z4228,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R u93 Z1293 93),Z5163,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2184 u108 108),Z6050,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3042,Z7509,Z3042,Z3042⟩⟩,⟨⟨Z546,Z4518,Z546,Z546⟩,⟨(R u124 Z1454 124),(R Z5322 u20 20),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2339 45),Z6486,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3382,(R Z7734 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R Z904 u20 20),(R Z4915 u12 12),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1568 29),Z5476,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2529 49),(R (R Z6784 u68 68) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4078 u12 12),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1147,Z5059,Z1147,Z1147⟩,⟨Z1960,Z5746,Z1960,Z1960⟩,⟨(R u64 (R u56 Z2849 56) 64),(R Z7303 u80 80),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R (R u72 (R Z404 u68 68) 72) u80 80),(R Z4310 u20 20),(R (R u72 (R Z404 u68 68) 72) u80 80),(R (R u72 (R Z404 u68 68) 72) u80 80)⟩,⟨Z1349,(R Z5199 u20 20),Z1349,Z1349⟩,⟨Z2229,Z6156,Z2229,Z2229⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7548 u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z4550,(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1483 29),(R Z5357 u20 20),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2386 45),Z6548,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3467,Z7760,Z3467,Z3467⟩⟩,⟨⟨Z936,(R (R Z4938 u12 12) u20 20),Z936,Z936⟩,⟨(R u64 Z1626 64),Z5521,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u49 Z2586 49),(R Z6823 u68 68),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4119 u12 12),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1190,(R Z5087 u20 20),Z1190,Z1190⟩,⟨(R (R u39 Z2002 39) u40 40),Z5855,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨(R Z2970 u60 60),(R (R Z7404 u80 80) u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z486,Z4379,Z486,Z486⟩,⟨Z1386,Z5235,Z1386,Z1386⟩,⟨(R u45 Z2300 45),(R (R Z6323 u80 80) u108 108),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3258 u128 128),(R Z7645 u108 108),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z696,Z4656,Z696,Z696⟩,⟨(R u93 Z1499 93),(R Z5401 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u64 Z2447 64),(R (R Z6602 u40 40) u108 108),(R u64 Z2447 64),(R u64 Z2447 64)⟩,⟨Z3534,(R (R Z7797 u40 40) u108 108),Z3534,Z3534⟩⟩,⟨⟨Z988,(R Z4964 u12 12),Z988,Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5567,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u124 Z2663 124),(R Z6850 u68 68),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3855,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),(R Z4993 u12 12),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1815 u100 100),Z5632,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2770,Z6996,Z2770,Z2770⟩⟩,⟨⟨(R u72 Z287 72),(R Z4190 u20 20),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u72 Z1244 72),Z5125,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2146,(R (R Z6002 u68 68) u108 108),Z2146,Z2146⟩,⟨(R Z3023 u60 60),(R (R (R Z7461 u40 40) u80 80) u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z524,Z4467,Z524,Z524⟩,⟨Z1441,Z5297,Z1441,Z1441⟩,⟨(R u109 Z2326 109),Z6450,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3325,(R Z7690 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z793,Z4730,Z793,Z793⟩,⟨(R u93 Z1535 93),Z5441,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2511 113),Z6678,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3587⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1124,(R Z5036 u12 12),Z1124,Z1124⟩,⟨(R u109 Z1906 109),Z5718,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2828,(R Z7258 u108 108),Z2828,Z2828⟩⟩,⟨⟨(R u72 Z329 72),Z4236,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1316,Z5177,Z1316,Z1316⟩,⟨Z2189,Z6080,Z2189,Z2189⟩,⟨(R u124 Z3080 124),(R Z7523 u40 40),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z551,Z4527,Z551,Z551⟩,⟨(R u124 Z1458 124),(R Z5335 u20 20),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2359 109),(R Z6508 u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3427,Z7738,Z3427,Z3427⟩⟩,⟨⟨Z921,(R (R Z4921 u12 12) u20 20),Z921,Z921⟩,⟨(R u93 Z1582 93),Z5492,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2549 113),(R Z6794 u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4088 u12 12),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1158,Z5064,Z1158,Z1158⟩,⟨Z1967,Z5801,Z1967,Z1967⟩,⟨(R u64 (R u56 Z2858 56) 64),Z7323,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R u1 Z420 1),Z4327,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1356,(R Z5206 u20 20),Z1356,Z1356⟩,⟨(R Z2237 u108 108),Z6212,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3158,Z7593,Z3158,Z3158⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4599,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1487 93),(R Z5366 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6556,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3491,(R Z7770 u40 40),Z3491,Z3491⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4946 u12 12) u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1654 u128 128),Z5531,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2591 49),(R (R Z6832 u68 68) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3718⟩⟩,⟨⟨⟨Z247,Z4132,Z247,Z247⟩,⟨Z1198,Z5091,Z1198,Z1198⟩,⟨Z2083,(R Z5954 u68 68),Z2083,Z2083⟩,⟨(R u124 Z2976 124),(R Z7424 u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z492,Z4403,Z492,Z492⟩,⟨Z1394,Z5246,Z1394,Z1394⟩,⟨(R u45 Z2309 45),Z6356,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3263,(R Z7653 u108 108),Z3263,Z3263⟩⟩,⟨⟨(R Z720 u80 80),Z4674,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1503 29),(R Z5407 u20 20),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z6630 u108 108),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3540,(R Z7803 u40 40),Z3540,Z3540⟩⟩,⟨⟨Z1024,(R Z4968 u12 12),Z1024,Z1024⟩,⟨Z1729,Z5575,Z1729,Z1729⟩,⟨(R u49 Z2682 49),(R (R (R Z6856 u40 40) u68 68) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1091,(R Z5001 u12 12),Z1091,Z1091⟩,⟨(R u36 Z1822 36),Z5645,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2780,Z7022,Z2780,Z2780⟩⟩,⟨⟨Z291,Z4202,Z291,Z291⟩,⟨(R u29 Z1260 29),Z5139,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2159,(R Z6010 u68 68),Z2159,Z2159⟩,⟨(R u124 Z3030 124),(R Z7475 u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z536 u12 12),Z4479,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u124 Z1446 124),Z5305,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2331 45),Z6458,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3339,(R Z7698 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4905 u12 12) u20 20),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1554 29),Z5452,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),(R (R Z6724 u68 68) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3970,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1134,(R Z5042 u12 12),Z1134,Z1134⟩,⟨Z1943,Z5724,Z1943,Z1943⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7274 u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z352 u103 103),Z4251,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1327,Z5185,Z1327,Z1327⟩,⟨Z2199,Z6118,Z2199,Z2199⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),(R Z7531 u40 40),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨Z559,Z4532,Z559,Z559⟩,⟨(R u29 Z1471 29),(R Z5343 u20 20),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2363 109),Z6534,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3455,(R Z7744 u40 40),Z3455,Z3455⟩⟩,⟨⟨Z926,(R Z4926 u12 12),Z926,Z926⟩,⟨(R u93 Z1592 93),Z5498,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2553 113),(R (R Z6799 u68 68) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4098 u12 12),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1170,Z5071,Z1170,Z1170⟩,⟨Z1974,Z5809,Z1974,Z1974⟩,⟨(R u113 Z2928 113),(R Z7363 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4346,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1360,Z5213,Z1360,Z1360⟩,⟨Z2243,(R Z6266 u108 108),Z2243,Z2243⟩,⟨(R Z3205 u128 128),(R Z7613 u108 108),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4604,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1491 93),(R Z5372 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2411 109),(R Z6575 u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3503,(R Z7777 u108 108),Z3503,Z3503⟩⟩,⟨⟨Z969,(R Z4952 u12 12),Z969,Z969⟩,⟨(R (R Z1658 u80 80) u128 128),Z5537,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2605 113),(R (R Z6840 u40 40) u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3724⟩⟩,⟨⟨⟨Z265,Z4146,Z265,Z265⟩,⟨(R u56 Z1205 56),Z5097,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u45 Z2096 45),(R Z5978 u68 68),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u124 Z2985 124),(R Z7430 u80 80),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z499,Z4426,Z499,Z499⟩,⟨Z1407,Z5257,Z1407,Z1407⟩,⟨(R u109 Z2314 109),Z6378,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u56 Z3272 56) 64),(R Z7663 u40 40),(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨Z729,Z4687,Z729,Z729⟩,⟨(R u29 Z1507 29),Z5419,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),(R Z6636 u108 108),(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,⟨Z3564,(R Z7818 u108 108),Z3564,Z3564⟩⟩,⟨⟨Z1033,(R Z4974 u12 12),Z1033,Z1033⟩,⟨(R Z1759 u100 100),Z5586,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2719 113),(R (R Z6864 u68 68) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1107,(R Z5007 u12 12),Z1107,Z1107⟩,⟨(R u36 Z1832 36),Z5658,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2784 u120 120),Z7133,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z314,Z4211,Z314,Z314⟩,⟨(R u93 Z1281 93),Z5146,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2171,(R Z6022 u68 68),Z2171,Z2171⟩,⟨(R u124 Z3034 124),Z7502,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z542,Z4496,Z542,Z542⟩,⟨Z1450,(R Z5315 u20 20),Z1450,Z1450⟩,⟨(R u45 Z2335 45),Z6470,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3355,(R Z7714 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4909 u12 12),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1564 29),Z5459,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2521 113),(R Z6766 u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3614⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4058 u12 12) u20 20),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1143,(R Z5050 u12 12),Z1143,Z1143⟩,⟨(R Z1948 u40 40),Z5738,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z7297 u80 80),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R u72 Z395 72),(R Z4286 u20 20),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1333,(R Z5194 u20 20),Z1333,Z1333⟩,⟨Z2211,(R Z6142 u108 108),Z2211,Z2211⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),(R Z7540 u40 40),(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩,⟨⟨Z563,Z4536,Z563,Z563⟩,⟨(R u29 Z1477 29),(R Z5350 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2382,(R Z6542 u108 108),Z2382,Z2382⟩,⟨Z3462,(R Z7751 u108 108),Z3462,Z3462⟩⟩,⟨⟨Z931,(R Z4932 u12 12),Z931,Z931⟩,⟨Z1606,Z5510,Z1606,Z1606⟩,⟨(R u113 Z2557 113),(R Z6813 u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3686⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R Z4114 u12 12),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1175,(R Z5081 u20 20),Z1175,Z1175⟩,⟨(R (R u39 Z1998 39) u40 40),Z5842,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨Z2946,(R Z7378 u108 108),Z2946,Z2946⟩⟩,⟨⟨Z459,Z4352,Z459,Z459⟩,⟨Z1376,Z5224,Z1376,Z1376⟩,⟨(R (R Z2265 u12 12) u60 60),(R Z6303 u80 80),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨Z3209,(R Z7635 u40 40),Z3209,Z3209⟩⟩,⟨⟨Z682,Z4651,Z682,Z682⟩,⟨(R u93 Z1495 93),(R Z5388 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2424 109),Z6582,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3528,Z7782,Z3528,Z3528⟩⟩,⟨⟨Z983,(R Z4957 u12 12),Z983,Z983⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5553,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2615 113),(R Z6844 u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3737⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4164,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1229,Z5104,Z1229,Z1229⟩,⟨(R u109 Z2121 109),(R Z5986 u68 68),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2990,(R Z7444 u80 80),Z2990,Z2990⟩⟩,⟨⟨Z503,Z4442,Z503,Z503⟩,⟨Z1411,Z5263,Z1411,Z1411⟩,⟨(R u109 Z2318 109),Z6416,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 (R u56 Z3279 56) 64),(R Z7670 u108 108),(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩,⟨⟨(R Z771 u80 80),Z4692,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1527 93),Z5425,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2497 49),(R Z6648 u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3570,(R Z7825 u108 108),Z3570,Z3570⟩⟩,⟨⟨(R Z1040 u68 68),(R Z4980 u12 12),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1763,Z5599,Z1763,Z1763⟩,⟨(R u56 Z2746 56),(R Z6869 u68 68),(R u56 Z2746 56),(R u56 Z2746 56)⟩,Z3829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29213 ok29213)
