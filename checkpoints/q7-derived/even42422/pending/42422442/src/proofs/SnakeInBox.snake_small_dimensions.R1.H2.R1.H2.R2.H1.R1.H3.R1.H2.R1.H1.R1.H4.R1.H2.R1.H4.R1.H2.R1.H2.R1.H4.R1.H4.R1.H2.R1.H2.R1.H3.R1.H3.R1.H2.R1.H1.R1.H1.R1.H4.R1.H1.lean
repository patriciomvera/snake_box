import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s33468 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260743) (lf 6493992581253686394892) (lf 57349)) (node (lf 97318390292621) (lf 1008922877850550356) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455614661) (lf 16912449614) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449976939) (lf 882790749048438804) (lf 7449976939) (lf 7449976939))) (node (node (lf 13356032135) (lf 89620666875920) (lf 6789077440436839301140) (lf 13356032135)) (node (lf 1466419) (lf 963864884028997648) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 963865986225324078) (lf 16309215443) (lf 16309215443)) (node (lf 112434676557187077582389300) (lf 1044926383417786406) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14161207443) (lf 900809546275553310) (lf 8707745990788493377558) (lf 14161207443)) (node (lf 105565532897460) (lf 810733702350274588) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827027) (lf 9298276015816687157320) (lf 1827027) (lf 1827027)) (node (lf 136905775554745) (lf 1107994370387132486) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10671546511) (lf 1135002774548742190) (lf 8781541988576371720240) (lf 10671546511)) (node (lf 11806208975238779568176) (lf 86869874950174) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990819) (lf 1130534357481406472) (lf 1990819) (lf 1990819)) (node (lf 3162383) (lf 8559964864919107715080) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597575) (lf 3473755) (lf 8707908114877520871436) (lf 1597575)) (node (lf 8707709976289488437388) (lf 1135024762163740739) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1925323) (lf 15033417824) (lf 1925323) (lf 1925323)) (node (lf 16980484269) (lf 1107970730417373204) (lf 16980484269) (lf 16980484269))) (node (node (lf 1155085) (lf 109964249595920) (lf 8781397857995132813332) (lf 1155085)) (node (lf 101716973740197) (lf 954868679756480528) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269653364932) (lf 7379562420672666271798) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664461525) (lf 936845489918836784) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1237015) (lf 11544059948) (lf 7674593222366639472676) (lf 1237015)) (node (lf 1564843) (lf 9298113862040845713436) (lf 1564843) (lf 1564843)) (node (lf 1843421) (lf 9150548947436481200212) (lf 1843421) (lf 1843421)) (node (lf 8389566573) (lf 1130538761970434152) (lf 8389566573) (lf 8389566573))) (node (node (lf 303139) (lf 954863187500105782) (lf 8781541999571487998020) (lf 303139)) (node (lf 1613893) (lf 116559775957036) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 1130504670935449612) (lf 15638241445) (lf 15638241445)) (node (lf 3408159) (lf 7674638242969750470664) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630814725) (lf 3195245) (lf 6125057700878335901710) (lf 4630814725)) (node (lf 131403519221927) (lf 136347898544195) (lf 131403519221927) (lf 131403519221927)) (node (lf 1062963874826322060) (lf 9150449846254446313516) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 62129856946225) (lf 1130531059885998102) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 43433863667727) (lf 8456265744) (lf 8560226080294565445652) (lf 43433863667727)) (node (lf 31339772698647) (lf 8456355856) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068487) (lf 7822320312737077985344) (lf 135804653068487) (lf 135804653068487)) (node (lf 113039213253971786519461942) (lf 936849887965347896) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 7896026205551422750854) (lf 15033720928) (lf 8560118002699601379364) (lf 7896026205551422750854)) (node (lf 8389107765) (lf 10604232734) (lf 8389107765) (lf 8389107765)) (node (lf 6375989279) (lf 138546921832560) (lf 6375989279) (lf 6375989279)) (node (lf 8523817025) (lf 6051162634893771505672) (lf 8523817025) (lf 8523817025))) (node (node (lf 1026919682161262724) (lf 963875879145463872) (lf 9076861048134287851600) (lf 1026919682161262724)) (node (lf 98531217785703672605851654) (lf 109963242962996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798631) (lf 698140415144149006) (lf 7986798631) (lf 7986798631)) (node (lf 3326247) (lf 9076680864566774104072) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764803079) (lf 3277175) (lf 9076590795872761413646) (lf 4764803079)) (node (lf 62126769446959) (lf 11677319184) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843434569) (lf 7896026214343152943150) (lf 62127843434569) (lf 62127843434569)) (node (lf 111225344864161882050265136) (lf 1044925283906158628) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 44533509398543) (lf 89620667564060) (lf 6789149499130388987926) (lf 44533509398543)) (node (lf 9076653869361651925158) (lf 95667980976156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 696393) (lf 1116998268758130752) (lf 696393) (lf 696393)) (node (lf 66528440393833) (lf 1130533261996294212) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1269907) (lf 900814494413422636) (lf 9076734923155465437220) (lf 1269907)) (node (lf 4362592287) (lf 9150404802561591132190) (lf 4362592287) (lf 4362592287)) (node (lf 942183) (lf 1130494775062216712) (lf 942183) (lf 942183)) (node (lf 3195139) (lf 9076437670186895654920) (lf 3195139) (lf 3195139))) (node (node (lf 3154485291) (lf 1117002666804314179) (lf 3154485291) (lf 3154485291)) (node (lf 5436416071) (lf 136352327729216) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642313) (lf 1071941932995690510) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473723) (lf 9076870015751124008968) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 90119) (lf 3457359) (lf 7674584201973245181964) (lf 90119)) (node (lf 130304007577765) (lf 1117009266760155220) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455614601) (lf 14227996756) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943787) (lf 936833944576983060) (lf 16040943787) (lf 16040943787))) (node (node (lf 4899086345) (lf 1335312) (lf 8559964871516177481748) (lf 4899086345)) (node (lf 16308953267) (lf 954858784151683088) (lf 16308953267) (lf 16308953267)) (node (lf 64327135158293) (lf 7896071253637961613364) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028083) (lf 1071947981182058534) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5704491029) (lf 954852741804097566) (lf 8560226081394077073430) (lf 5704491029)) (node (lf 136352328261812) (lf 9150404801462079504412) (lf 136352328261812) (lf 136352328261812)) (node (lf 1728715) (lf 116555749425230) (lf 1728715) (lf 1728715)) (node (lf 136905708437688) (lf 1062963871671484496) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14966579343) (lf 98966985883700) (lf 8781695110963702595632) (lf 14966579343)) (node (lf 12953559225) (lf 963857190132301854) (lf 12953559225) (lf 12953559225)) (node (lf 7852597349) (lf 1130538755527983112) (lf 7852597349) (lf 7852597349)) (node (lf 3457297) (lf 6493992579054663139336) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335443) (lf 3514795) (lf 5534689832924518449166) (lf 1335443)) (node (lf 61026184060967) (lf 1135030262339436640) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027415693) (lf 138555109113976) (lf 14027415693) (lf 14027415693)) (node (lf 69826572574767) (lf 1130494776001740822) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 24740957921293) (lf 116553870237712) (lf 9076590799171296296980) (lf 24740957921293)) (node (lf 103916265447573) (lf 109956397858832) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002017000365523092) (lf 900819988549009462) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298276040563618513108) (lf 1062946279485440048) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5838725143) (lf 13087653934) (lf 6789194542823244169252) (lf 5838725143)) (node (lf 1466523) (lf 1116978477548830748) (lf 1466523) (lf 1466523)) (node (lf 16980353237) (lf 9298276022413756923988) (lf 16980353237) (lf 16980353237)) (node (lf 1139548161054572732) (lf 1130537662727225452) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1400995) (lf 100066497790006) (lf 8707908145663846449220) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 136350985551916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 936833944040112140) (lf 16443547845) (lf 16443547845)) (node (lf 3522847) (lf 9002803816279254106120) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 7305649321597894688782) (lf 13221568645)) (node (lf 131404458746023) (lf 810733698323546128) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523139655) (lf 9298059827641410191404) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211025) (lf 1130537656955863062) (lf 7584211025) (lf 7584211025))) (node (node (lf 81605370723245044590043142) (lf 10940022812) (lf 9076843000750429503508) (lf 81605370723245044590043142)) (node (lf 93696104730989123407855654) (lf 1135023662652096528) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 999917328870719638) (lf 963875879145553984) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775538359) (lf 1062950677531951160) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 188425) (lf 1597552) (lf 8560172045895129923620) (lf 188425)) (node (lf 12953559221) (lf 7895990176750040891422) (lf 12953559221) (lf 12953559221)) (node (lf 14967038111) (lf 129752774959212) (lf 14967038111) (lf 14967038111)) (node (lf 8389599345) (lf 7674476113383164837896) (lf 8389599345) (lf 8389599345))) (node (node (lf 10847144912193109418018) (lf 1116998271643877440) (lf 9076861061328427384936) (lf 10847144912193109418018)) (node (lf 118210990497927) (lf 12080627764) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257863) (lf 747682759824424974) (lf 15638257863) (lf 15638257863)) (node (lf 3457327) (lf 8781541966586139164680) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617434119) (lf 3187075) (lf 7305793436785970806798) (lf 2617434119)) (node (lf 62125695672337) (lf 13422362640) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843434513) (lf 7896107279136445759534) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662547) (lf 1071946881670430756) (lf 16443662547) (lf 16443662547))) (node (node (lf 44533509398537) (lf 1134996726765027356) (lf 7305703369191469744150) (lf 44533509398537)) (node (lf 9076653868811560468630) (lf 10469621788) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691900407449786155080) (lf 1135017065582280776) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 8121147497) (lf 1130537660042870852) (lf 8121147497) (lf 8121147497))) (node (node (lf 10478164998020038606868) (lf 94568939651116) (lf 9076870031144286797860) (lf 10478164998020038606868)) (node (lf 8523341879) (lf 864777997390446622) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 1130504670667014152) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 7231790284410349322248) (lf 3350935) (lf 3350935))) (node (node (lf 15772016811) (lf 116553870327875) (lf 15772016811) (lf 15772016811)) (node (lf 4899528713) (lf 116561655005256) (lf 4899528713) (lf 4899528713)) (node (lf 13282196222757368004680) (lf 1130538755930636302) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3408193) (lf 7305550241306580729868) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 7305703363693911605260) (lf 1106053)) (node (lf 103915460010125) (lf 1135023667417153620) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595131529) (lf 123159664394326) (lf 128106595131529) (lf 128106595131529)) (node (lf 110016824881924623630630956) (lf 1062934734143586324) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 109960357789828) (lf 107214061027344) (lf 7231862348601457147924) (lf 109960357789828)) (node (lf 31339638464533) (lf 95665967710224) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 9298059832039456702516) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576181) (lf 1107976778201088038) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117110136348821) (lf 89620801781790) (lf 8781695096670051434518) (lf 117110136348821)) (node (lf 417835) (lf 9150449837458353291292) (lf 417835) (lf 417835)) (node (lf 1663131) (lf 117655261069390) (lf 1663131) (lf 1663131)) (node (lf 2056315) (lf 1107999867945271376) (lf 2056315) (lf 2056315))) (node (node (lf 15101075615) (lf 98966986162228) (lf 8781532985775163473976) (lf 15101075615)) (node (lf 565315) (lf 86869875228702) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 698140415009931276) (lf 7315693637) (lf 7315693637)) (node (lf 3424537) (lf 8707601867903835865096) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409359877) (lf 3178857) (lf 7674512145478718750734) (lf 1409359877)) (node (lf 34637770711055) (lf 138549404860528) (lf 34637770711055) (lf 34637770711055)) (node (lf 15906513093) (lf 783720900679024684) (lf 15906513093) (lf 15906513093)) (node (lf 16040935654) (lf 1130504671606538262) (lf 16040935654) (lf 16040935654))) (node (node (lf 10537246853) (lf 10939662352) (lf 9002839851673342902292) (lf 10537246853)) (node (lf 103915996881045) (lf 109958679560208) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839052823) (lf 9150539923744552026166) (lf 5839052823) (lf 5839052823)) (node (lf 9298262528114529304756) (lf 1098975076504469552) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 47832447049751) (lf 12886237248) (lf 8560081973902582349860) (lf 47832447049751)) (node (lf 2056347) (lf 95668115193886) (lf 2056347) (lf 2056347)) (node (lf 16980353181) (lf 1008923972731666518) (lf 16980353181) (lf 16980353181)) (node (lf 8523800639) (lf 1130538762238869612) (lf 8523800639) (lf 8523800639))) (node (node (lf 10773348927599370608674) (lf 100064014393398) (lf 8560226107782356140102) (lf 10773348927599370608674)) (node (lf 13490495621) (lf 105564793733166) (lf 13490495621) (lf 13490495621)) (node (lf 7449944167) (lf 1130533258238197772) (lf 7449944167) (lf 7449944167)) (node (lf 3260709) (lf 8707691939896383438856) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074183301) (lf 3178869) (lf 8781388847497343172622) (lf 11074183301)) (node (lf 8781442908838841073806) (lf 10603446288) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028197523471) (lf 9150539918246993887276) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129722695761) (lf 1130500274499485732) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 95668115988618) (lf 864780749122306076) (lf 6125057705276382412822) (lf 95668115988618)) (node (lf 105015777091751) (lf 136347898544144) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 9150539929242110165056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1117028513516142806) (lf 1130537659237564472) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 466965) (lf 16913031292) (lf 8707755005684329529380) (lf 466965)) (node (lf 12685058221) (lf 6715425577628246376478) (lf 12685058221) (lf 12685058221)) (node (lf 15101321425) (lf 698136016694919176) (lf 15101321425) (lf 15101321425)) (node (lf 8389533761) (lf 5534662808028219293704) (lf 8389533761) (lf 8389533761))) (node (node (lf 100617059360903) (lf 105564056043584) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035937878814244998) (lf 12214730806) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911015) (lf 828747553117241358) (lf 16040911015) (lf 16040911015)) (node (lf 3375413) (lf 9076734907762302648328) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10134560903) (lf 3539325) (lf 9076689875064563744782) (lf 10134560903)) (node (lf 11216124835161333678096) (lf 15033171984) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12396716465226540187664) (lf 954858784151945262) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16309182643) (lf 1130500274633703462) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035389090457605750792) (lf 10940039198) (lf 8781442895090918227990) (lf 10035389090457605750792)) (node (lf 4362543159) (lf 10469900316) (lf 4362543159) (lf 4362543159)) (node (lf 778315) (lf 954873080621727816) (lf 778315) (lf 778315)) (node (lf 991349) (lf 1130517868967493702) (lf 991349) (lf 991349))) (node (node (lf 12684861581) (lf 810743601377476654) (lf 9076861025044543668262) (lf 12684861581)) (node (lf 12953575607) (lf 7896107270340352737310) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 1130512367248523272) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 8707529810309797806088) (lf 3178761) (lf 3178761))) (node (node (lf 24741897609229) (lf 7516831811) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120437257) (lf 136352864600136) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899593) (lf 1130493676355878932) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195205) (lf 6051198665889813790732) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3211609) (lf 8560181039900245147660) (lf 1597573)) (node (lf 8707709976289488486564) (lf 117655261069379) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8560226109437932765320) (lf 14362329174) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16980484331) (lf 1071938083429924884) (lf 16980484331) (lf 16980484331))) (node (node (lf 1006739467) (lf 105564055535632) (lf 8707601874500905631764) (lf 1006739467)) (node (lf 93089501971846011145191444) (lf 900819985864507408) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470319253) (lf 1135006070466002996) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104933028021) (lf 882802294390292528) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 954862087519248530) (lf 1134996726899245086) (lf 6494001601647080685604) (lf 954862087519248530)) (node (lf 1548459) (lf 85769423798300) (lf 1548459) (lf 1548459)) (node (lf 8389369941) (lf 136347495825486) (lf 8389369941) (lf 8389369941)) (node (lf 2072827) (lf 1071984265065775208) (lf 2072827) (lf 2072827))) (node (node (lf 123158188507292) (lf 98966986276916) (lf 9076897063737167347768) (lf 123158188507292)) (node (lf 1614019) (lf 95669054717996) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 1130494775330652172) (lf 6778560549) (lf 6778560549)) (node (lf 3473693) (lf 8707610875103090622472) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483134469) (lf 3309929) (lf 7305586271203111387150) (lf 2483134469)) (node (lf 97318524510375) (lf 13087260784) (lf 97318524510375) (lf 97318524510375)) (node (lf 15906611397) (lf 7896026213243641315372) (lf 15906611397) (lf 15906611397)) (node (lf 16040902830) (lf 1130512368188047382) (lf 16040902830) (lf 16040902830))) (node (node (lf 1171471) (lf 136347495456784) (lf 8560181044298291658772) (lf 1171471)) (node (lf 9002857885867424759956) (lf 117653516173328) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038389123694614) (lf 9150593966940080570422) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 69827109511223) (lf 882806692436803640) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 963857191810515078) (lf 1335374) (lf 9076590807967389319204) (lf 963857191810515078)) (node (lf 4362575917) (lf 117658348077086) (lf 4362575917) (lf 4362575917)) (node (lf 6510338079) (lf 1117010363788755030) (lf 6510338079) (lf 6510338079)) (node (lf 8523849825) (lf 1130538762775740532) (lf 8523849825) (lf 8523849825))) (node (node (lf 125906229502117) (lf 105558351306816) (lf 9076861042636729712710) (lf 125906229502117)) (node (lf 1630279) (lf 123156980039726) (lf 1630279) (lf 1630279)) (node (lf 7986864231) (lf 1130537656284774412) (lf 7986864231) (lf 7986864231)) (node (lf 3211559) (lf 8560172030501967134728) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3162487) (lf 6789194530728616263694) (lf 1105927)) (node (lf 1450033) (lf 1116979577059786768) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465358) (lf 9150593961442522431532) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584161873) (lf 891802896575283236) (lf 7584161873) (lf 7584161873))) (node (node (lf 26939175854093) (lf 954852741669879836) (lf 7305649325995941199894) (lf 26939175854093)) (node (lf 135802102669463) (lf 7895918118056491204636) (lf 135802102669463) (lf 135802102669463)) (node (lf 712777) (lf 963875880890449984) (lf 712777) (lf 712777)) (node (lf 1117028512710705334) (lf 936856485035114564) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 237595) (lf 783720904101576748) (lf 8560226089090658467876) (lf 237595)) (node (lf 16980091053) (lf 7379517371482252951582) (lf 16980091053) (lf 16980091053)) (node (lf 876645) (lf 698140414741495816) (lf 876645) (lf 876645)) (node (lf 14167666970339759226976) (lf 7305550239107557474312) (lf 14167666970339759226976) (lf 14167666970339759226976))) (node (node (lf 1035923583015338118) (lf 954873077803057219) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453701) (lf 116561118134336) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 1130512367651176462) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408183) (lf 8781713103371979554824) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208351879) (lf 3506559) (lf 8781713106670514438158) (lf 11208351879)) (node (lf 105564995961004) (lf 1032208) (lf 105564995961004) (lf 105564995961004)) (node (lf 15034097864) (lf 95665967972398) (lf 15034097864) (lf 15034097864)) (node (lf 68727597867061) (lf 891803996086911014) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10134659219) (lf 810734798842003486) (lf 7674674279463350894614) (lf 10134659219)) (node (lf 106115288719541) (lf 7895990175650529263644) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810643) (lf 1008916276150272072) (lf 1810643) (lf 1810643)) (node (lf 991337) (lf 1130533262130511942) (lf 991337) (lf 991337))) (node (node (lf 10551960965571011592206) (lf 900815593925050414) (lf 9076680886557006659632) (lf 10551960965571011592206)) (node (lf 12819292319) (lf 900806795349000222) (lf 12819292319) (lf 12819292319)) (node (lf 1892515) (lf 1130531058946473992) (lf 1892515) (lf 1892515)) (node (lf 3326217) (lf 6493929528659879837704) (lf 3326217) (lf 3326217))) (node (node (lf 33538124849165) (lf 8456355907) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047094345) (lf 14362001486) (lf 7047094345) (lf 7047094345)) (node (lf 1117020816129425608) (lf 1130500273425743892) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3342661) (lf 6493929530858903093260) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90117) (lf 3293511) (lf 6789140486433576091660) (lf 90117)) (node (lf 130303739125925) (lf 116559172206676) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147973) (lf 1032270) (lf 128106595147973) (lf 128106595147973)) (node (lf 109412288176133265261412394) (lf 1130511268542185492) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 7305658333200028598407) (lf 85766403489808) (lf 7231799298206673846292) (lf 7305658333200028598407)) (node (lf 3691421747) (lf 94566456066064) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 9150593962542034059310) (lf 14430134419) (lf 14430134419)) (node (lf 112434676557187077582258228) (lf 1130531060959739942) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1220629) (lf 900806791725080606) (lf 8781532967083465801750) (lf 1220629)) (node (lf 1116998273120780468) (lf 9297969746852769595420) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1827019) (lf 1117002667207360584) (lf 1827019) (lf 1827019)) (node (lf 136905775456441) (lf 1130538759688732742) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12819095703) (lf 95668451393582) (lf 9002902917461288992816) (lf 12819095703)) (node (lf 106115691389105) (lf 7896161313535881281566) (lf 106115691389105) (lf 106115691389105)) (node (lf 8929278100447367282850) (lf 1098963530357309448) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211535) (lf 8707538817509052563464) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204363) (lf 3490139) (lf 8781695091172493295628) (lf 1204363)) (node (lf 1433647) (lf 117656200593475) (lf 1433647) (lf 1433647)) (node (lf 1663115) (lf 16643981424) (lf 1663115) (lf 1663115)) (node (lf 1135037413930598572) (lf 1130538756333289492) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 24740152582155) (lf 10939383824) (lf 6789194534027151147028) (lf 24740152582155)) (node (lf 101716973740181) (lf 1116998268757737488) (lf 101716973740181) (lf 101716973740181)) (node (lf 990909030104334484) (lf 900819986267308086) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104664461493) (lf 1130517867491098672) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 2080563219) (lf 13087637548) (lf 8560036937906308562980) (lf 2080563219)) (node (lf 1564827) (lf 963856089681149980) (lf 1564827) (lf 1564827)) (node (lf 16980386013) (lf 1117009263874408532) (lf 16980386013) (lf 16980386013)) (node (lf 114852565098911132447113276) (lf 1071986464089030764) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 319523) (lf 954863182198366262) (lf 9076689904751377694788) (lf 319523)) (node (lf 11953940565910847266882) (lf 117659287601196) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16443613413) (lf 882790748511567884) (lf 16443613413) (lf 16443613413)) (node (lf 3440927) (lf 8560081958509419560968) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9463472261) (lf 3244397) (lf 6493992582353198022670) (lf 9463472261)) (node (lf 131404458762415) (lf 138549404876924) (lf 131404458762415) (lf 131404458762415)) (node (lf 1062970472298791052) (lf 7822320301741961707564) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 7584211049) (lf 1062934734277804054) (lf 7584211049) (lf 7584211049))) (node (node (lf 81604190059559036492267526) (lf 13087260688) (lf 8781587009179482718228) (lf 81604190059559036492267526)) (node (lf 65424767508519) (lf 963886874261880848) (lf 65424767508519) (lf 65424767508519)) (node (lf 122609976533143) (lf 7896107289032050409536) (lf 122609976533143) (lf 122609976533143)) (node (lf 113038991888536552793096246) (lf 1130517868027969592) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1543675913) (lf 15033172035) (lf 8707691955289546227748) (lf 1543675913)) (node (lf 4094009373) (lf 7379472335485979164702) (lf 4094009373) (lf 4094009373)) (node (lf 8523603999) (lf 1135043453995942008) (lf 8523603999) (lf 8523603999)) (node (lf 8523751521) (lf 6493884492663606050824) (lf 8523751521) (lf 8523751521))) (node (node (lf 8412526040113556504708) (lf 105564055928896) (lf 9076870055333542608976) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 116560312827956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 1130485979371716622) (lf 6912794663) (lf 6912794663)) (node (lf 3375405) (lf 7674737322161552801800) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1543626759) (lf 3309943) (lf 7674674275065304383502) (lf 1543626759)) (node (lf 62125695688721) (lf 12080021520) (lf 62125695688721) (lf 62125695688721)) (node (lf 44535523123217) (lf 864786791201767470) (lf 44535523123217) (lf 44535523123217)) (node (lf 1990771) (lf 1130531060825522212) (lf 1990771) (lf 1990771))) (node (node (lf 26939175837705) (lf 85769423708188) (lf 9076545764274534137878) (lf 26939175837705)) (node (lf 9076653869361651925142) (lf 98966515908636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 991317) (lf 9298276011418640646208) (lf 991317) (lf 991317)) (node (lf 8121147509) (lf 1071964473856475204) (lf 8121147509) (lf 8121147509))) (node (node (lf 1269899) (lf 900814488306475052) (lf 8781695104366632828964) (lf 1269899)) (node (lf 8523358271) (lf 9297978755151535980574) (lf 8523358271) (lf 8523358271)) (node (lf 843843) (lf 792718755695558664) (lf 843843) (lf 843843)) (node (lf 3219847) (lf 5534689829625983565832) (lf 3219847) (lf 3219847))) (node (node (lf 11745468587) (lf 1135017065582231619) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874311) (lf 138551351017536) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751488355205487820872) (lf 1130534357884059662) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3506491) (lf 5534662810227242549260) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548871) (lf 3539279) (lf 8560027917512914272268) (lf 548871)) (node (lf 103915728511117) (lf 1117009263874179139) (lf 103915728511117) (lf 103915728511117)) (node (lf 128106595147913) (lf 136353669906516) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224444023324234301610) (lf 1130517865612050452) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9740205138888510980100) (lf 1597456) (lf 6125057704176870785044) (lf 9740205138888510980100)) (node (lf 8929043885775664726162) (lf 963865983540641808) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7852433477) (lf 7822320306140008218676) (lf 7852433477) (lf 7852433477)) (node (lf 136905641320661) (lf 1130534359494672422) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5704687637) (lf 954849988058832926) (lf 8781587010278994346006) (lf 5704687637)) (node (lf 499755) (lf 819740902544556060) (lf 499755) (lf 499755)) (node (lf 2056403) (lf 1117009263874179150) (lf 2056403) (lf 2056403)) (node (lf 1121531563521933496) (lf 1071971070926241872) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8191210140077751713934) (lf 954862087988478004) (lf 8781713125362212110384) (lf 8191210140077751713934)) (node (lf 12953559217) (lf 9150593953745941037086) (lf 12953559217) (lf 12953559217)) (node (lf 7047258181) (lf 698136016963354636) (lf 7047258181) (lf 7047258181)) (node (lf 3490065) (lf 7231862342004387381256) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7158066364012550996100) (lf 3162467) (lf 6051198666989325418510) (lf 7158066364012550996100)) (node (lf 61026184060943) (lf 123156242088032) (lf 61026184060943) (lf 61026184060943)) (node (lf 15906463941) (lf 16644030584) (lf 15906463941) (lf 15906463941)) (node (lf 62129856700463) (lf 792718756635082774) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 80999653353768227677749252) (lf 117658683621392) (lf 7305739396888977145876) (lf 80999653353768227677749252)) (node (lf 101716973625493) (lf 954873077803057168) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269653250196) (lf 9298059833138968330294) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9298276040563618513076) (lf 1130533260654116912) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5838921751) (lf 12080930868) (lf 7231916400593078714404) (lf 5838921751)) (node (lf 2056371) (lf 85770363600924) (lf 2056371) (lf 2056371)) (node (lf 14832803997) (lf 1117009264277127252) (lf 14832803997) (lf 14832803997)) (node (lf 1139548160517701820) (lf 1108015258624950299) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1466531) (lf 1116992774085738550) (lf 8781695121958818873412) (lf 1466531)) (node (lf 11953940565910645915652) (lf 11543756844) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443547813) (lf 1044920335097200652) (lf 16443547813) (lf 16443547813)) (node (lf 3178789) (lf 9076590792574226530312) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000375941) (lf 3309935) (lf 7674584203072756809742) (lf 10000375941)) (node (lf 131403384938639) (lf 900805692213133328) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028331806791) (lf 900814491930394668) (lf 61028331806791) (lf 61028331806791)) (node (lf 7584210993) (lf 1107970730551590934) (lf 7584210993) (lf 7584210993))) (node (node (lf 783713206178758790) (lf 783715955829489692) (lf 9076861015148939018260) (lf 783713206178758790)) (node (lf 93696104730989123407855638) (lf 116556688949264) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951382) (lf 7896161332227578953792) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775440087) (lf 1130533261190987832) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 466967) (lf 16644333688) (lf 8781532974780047196196) (lf 466967)) (node (lf 12953559213) (lf 783713204097630238) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 138004682096667) (lf 1843297) (lf 1843297)) (node (lf 8389599329) (lf 8559919828922833928200) (lf 8389599329) (lf 8389599329))) (node (node (lf 10847144907794593103878) (lf 1116998268757762112) (lf 9076897090125446414440) (lf 10847144907794593103878)) (node (lf 127008023044231) (lf 109963377180726) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257831) (lf 1130494775464869902) (lf 15638257831) (lf 15638257831)) (node (lf 3506479) (lf 9076689871766028861448) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764917767) (lf 3219847) (lf 8560172033800502018062) (lf 4764917767)) (node (lf 62126769446929) (lf 638992) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843385361) (lf 900815590502498350) (lf 62127843385361) (lf 62127843385361)) (node (lf 16443662515) (lf 1098968479434702884) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035244958226898321416) (lf 1134992876326379548) (lf 7674638250666331865110) (lf 10035244958226898321416)) (node (lf 1515577) (lf 116558702215196) (lf 1515577) (lf 1515577)) (node (lf 778333) (lf 109959619133512) (lf 778333) (lf 778333)) (node (lf 66528440295481) (lf 1107993270875504708) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10478164998020038606860) (lf 1116987276527599660) (lf 7231916401692590342182) (lf 10478164998020038606860)) (node (lf 4228243487) (lf 9298023791147809767454) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 882790748243132424) (lf 1925349) (lf 1925349)) (node (lf 3449251) (lf 7305577260705321746440) (lf 3449251) (lf 3449251))) (node (node (lf 8633859947400709554314) (lf 117658683621454) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 117661166649416) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196226605860044872) (lf 698140415546802196) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3473729) (lf 7674485122781442850828) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3293521) (lf 7674638245168773726220) (lf 1138821)) (node (lf 130304812884133) (lf 116559172321364) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035209) (lf 14362214486) (lf 128107132035209) (lf 128107132035209)) (node (lf 13429734148749317144620) (lf 1130533258775068692) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13422895238) (lf 98966985670672) (lf 7305649324896429572116) (lf 13422895238)) (node (lf 64325255864357) (lf 900818886352863248) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726246480931749908) (lf 900818889976905780) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 134706483601589) (lf 1130538757541249062) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117110136283269) (lf 86868935335966) (lf 9076843001849941131286) (lf 117110136283269)) (node (lf 94905178124558540946620442) (lf 7822320292945868685340) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9224371956932425629850) (lf 1117010363385823310) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1024123) (lf 1130538760359821392) (lf 1024123) (lf 1024123))) (node (node (lf 15101075613) (lf 1116991674574110772) (lf 9003056044246666379320) (lf 15101075613)) (node (lf 581699) (lf 9298275992726942973982) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 738675560435449868) (lf 7315693605) (lf 7315693605)) (node (lf 3375389) (lf 8781388844198808289288) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483101701) (lf 3211625) (lf 8781316789903305113614) (lf 2483101701)) (node (lf 61026049777679) (lf 138546787516483) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027366541) (lf 7379508371979579588652) (lf 14027366541) (lf 14027366541)) (node (lf 131407344877742) (lf 882790749182656534) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11610988677) (lf 7516741648) (lf 8560172037099036901396) (lf 11610988677)) (node (lf 134702322458773) (lf 1135017065582231568) (lf 134702322458773) (lf 134702322458773)) (node (lf 7986667543) (lf 963870383332311094) (lf 7986667543) (lf 7986667543)) (node (lf 9298276040562678857908) (lf 1130537658700693552) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 84023517546408279781031942) (lf 13087801408) (lf 8707655926492527198244) (lf 84023517546408279781031942)) (node (lf 9224227824150015983770) (lf 109961766567966) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826911) (lf 1117010363386036310) (lf 1826911) (lf 1826911)) (node (lf 115457101795695841518534718) (lf 1130537662861443182) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10773348923200854310916) (lf 900825489529700416) (lf 8707800060372300988486) (lf 10773348923200854310916)) (node (lf 15369674949) (lf 109962840309806) (lf 15369674949) (lf 15369674949)) (node (lf 7986815079) (lf 1071941932861472780) (lf 7986815079) (lf 7986815079)) (node (lf 3309861) (lf 8781478916191355863048) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221666949) (lf 3195253) (lf 9002749776382260445198) (lf 13221666949)) (node (lf 8781505959783715651726) (lf 819741997224149008) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644900102929465414) (lf 963864885774172204) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722695729) (lf 828752501791981604) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 95668115988614) (lf 864776894858919964) (lf 6493992586751244533782) (lf 95668115988614)) (node (lf 105015777091735) (lf 138546921832464) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510272597) (lf 9298113881832055013440) (lf 6510272597) (lf 6510272597)) (node (lf 1117028513516142774) (lf 1130538758749208632) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 466953) (lf 1335422) (lf 8781541981979301953572) (lf 466953)) (node (lf 12685058205) (lf 7379508364282998194206) (lf 12685058205) (lf 12685058205)) (node (lf 15101305041) (lf 1130481580922486792) (lf 15101305041) (lf 15101305041)) (node (lf 8121098337) (lf 6493893499862860808200) (lf 8121098337) (lf 8121098337))) (node (node (lf 127005875364007) (lf 105561572532288) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 136351656640566) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 1130504671069667342) (lf 16577781959) (lf 16577781959)) (node (lf 3391797) (lf 8707908112678497615880) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208302727) (lf 3359103) (lf 9076734911060837531662) (lf 11208302727)) (node (lf 11216124835161333661712) (lf 917520) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 101553901350691461298454544) (lf 963865983540903982) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9224480056519836713138) (lf 1130504672680280102) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035389090457605734408) (lf 774708756708950046) (lf 9002803823975835500566) (lf 10035389090457605734408)) (node (lf 4362543157) (lf 10470015004) (lf 4362543157) (lf 4362543157)) (node (lf 680011) (lf 963880278936961096) (lf 680011) (lf 680011)) (node (lf 8121131113) (lf 1044943975603830854) (lf 8121131113) (lf 8121131113))) (node (node (lf 8117414155484147122316) (lf 819750800632234030) (lf 7305793455477668479024) (lf 8117414155484147122316)) (node (lf 12953575599) (lf 8265042151815214858270) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 936833943771676680) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 8781316786604770230280) (lf 3211529) (lf 3211529))) (node (node (lf 26941055082509) (lf 136347495546947) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047028805) (lf 138551887888456) (lf 7047028805) (lf 7047028805)) (node (lf 1117020816129425608) (lf 747682760227078164) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3227973) (lf 6493920523659648335884) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138823) (lf 3277145) (lf 8707754992490189996044) (lf 1138823)) (node (lf 8707655931444491223180) (lf 1117010366271782998) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044945627757707400) (lf 15033303136) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726061) (lf 1130534358286712852) (lf 15906726061) (lf 15906726061))) (node (node (lf 9597722763) (lf 105557613084688) (lf 8781388850795878055956) (lf 9597722763)) (node (lf 93091568025198314593337380) (lf 100063074762768) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007206597) (lf 7896161325630509187124) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641205973) (lf 1130511270421233712) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 954862087049461892) (lf 1134993975838007326) (lf 6789149506826970382372) (lf 954862087049461892)) (node (lf 1548443) (lf 1116978477548552220) (lf 1548443) (lf 1548443)) (node (lf 6241820701) (lf 138546787516494) (lf 6241820701) (lf 6241820701)) (node (lf 2056435) (lf 1130534363923857512) (lf 2056435) (lf 2056435))) (node (node (lf 123158188507292) (lf 864791194952532022) (lf 7674737355146901635140) (lf 123158188507292)) (node (lf 1630403) (lf 100067101294636) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 792718755963994124) (lf 15906709733) (lf 15906709733)) (node (lf 3490077) (lf 6789194527430081380360) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630618117) (lf 3342697) (lf 7674521152677973508110) (lf 4630618117)) (node (lf 131403519221931) (lf 1135043456478969976) (lf 131403519221931) (lf 131403519221931)) (node (lf 15906414733) (lf 7822284272944942678060) (lf 15906414733) (lf 15906414733)) (node (lf 62129856946281) (lf 936833944711200790) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 25840603766799) (lf 138549404860432) (lf 8707754996888236507156) (lf 25840603766799)) (node (lf 9002857884217955877012) (lf 7516831760) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164807) (lf 1008906380545622070) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440148023) (lf 1130511270958104632) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 963870386419851410) (lf 14228414548) (lf 7231952429390097743908) (lf 963870386419851410)) (node (lf 4362575901) (lf 123155906297886) (lf 4362575901) (lf 4362575901)) (node (lf 8523604055) (lf 1135024762298269782) (lf 8523604055) (lf 8523604055)) (node (lf 8523849793) (lf 5239505895649074839560) (lf 8523849793) (lf 8523849793))) (node (node (lf 810742502000967812) (lf 954868685058244672) (lf 9076870049835984470086) (lf 810742502000967812)) (node (lf 47834058006599) (lf 11677859886) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927751) (lf 1107970729880502284) (lf 7449927751) (lf 7449927751)) (node (lf 3227943) (lf 8707745983091911983112) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1006706695) (lf 3211639) (lf 7231916388498450808846) (lf 1006706695)) (node (lf 26941189365777) (lf 1134993975837704208) (lf 26941189365777) (lf 26941189365777)) (node (lf 100949364644900102929432590) (lf 9298167914032467279916) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584161841) (lf 1130512369127571492) (lf 7584161841) (lf 7584161841))) (node (node (lf 44531361898509) (lf 954848888547205148) (lf 7674584207470803320854) (lf 44531361898509)) (node (lf 135801968418967) (lf 711654510547943452) (lf 135801968418967) (lf 135801968418967)) (node (lf 991319) (lf 9150548936441364922432) (lf 991319) (lf 991319)) (node (lf 1112522164304265398) (lf 1044942876092203076) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 253979) (lf 810742501865848876) (lf 8707800041680603316260) (lf 253979)) (node (lf 16980091037) (lf 819741998834958366) (lf 16980091037) (lf 16980091037)) (node (lf 942181) (lf 1130485978969063432) (lf 942181) (lf 942181)) (node (lf 14167666970339759095872) (lf 7674485120582419595272) (lf 14167666970339759095872) (lf 14167666970339759095872))) (node (node (lf 1035927981061849222) (lf 963880277192015939) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4899528773) (lf 117660629778496) (lf 4899528773) (lf 4899528773)) (node (lf 1908841) (lf 936833944174329870) (lf 1908841) (lf 1908841)) (node (lf 3424567) (lf 9003074032256896827400) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355835527) (lf 3211649) (lf 9076861011850404134926) (lf 13355835527)) (node (lf 11879694508) (lf 900814488306286608) (lf 11879694508) (lf 11879694508)) (node (lf 5839167571) (lf 7896161322331974303790) (lf 5839167571) (lf 5839167571)) (node (lf 66528305913909) (lf 1130512369261789222) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12013707411) (lf 819741998096760862) (lf 9076626829067826954262) (lf 12013707411)) (node (lf 136901614297269) (lf 7084360458003596869660) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810635) (lf 1117002666804641864) (lf 1810635) (lf 1810635)) (node (lf 991289) (lf 1071965573368102982) (lf 991289) (lf 991289))) (node (node (lf 10551960982613777399830) (lf 900815587818102830) (lf 7674737344151785357360) (lf 10551960982613777399830)) (node (lf 12819226783) (lf 963857187447881758) (lf 12819226783) (lf 12819226783)) (node (lf 1990891) (lf 1062934733338279944) (lf 1990891) (lf 1990891)) (node (lf 3178765) (lf 6789077433839769534472) (lf 3178765) (lf 3178765))) (node (node (lf 59926403915789) (lf 963886874261880899) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436416009) (lf 15033172046) (lf 5436416009) (lf 5436416009)) (node (lf 136355080093896) (lf 828747553519894548) (lf 136355080093896) (lf 136355080093896)) (node (lf 3162439) (lf 7674521151578461880332) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 7231862344203410636812) (lf 286725)) (node (lf 103915728511141) (lf 116555749425219) (lf 103915728511141) (lf 103915728511141)) (node (lf 110514274869385) (lf 117661971955796) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 891797948303196180) (lf 16040960235) (lf 16040960235))) (node (node (lf 1122313) (lf 89620801110032) (lf 7305586274501646270484) (lf 1122313)) (node (lf 12282405043) (lf 900815587817930768) (lf 12282405043) (lf 12282405043)) (node (lf 8929188018558074372242) (lf 7379562419573154644020) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434528969722038816768052) (lf 1062940781927301158) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 46731190509587) (lf 89620801503262) (lf 9076680872263355498518) (lf 46731190509587)) (node (lf 136351858475188) (lf 7379517370382741323804) (lf 136351858475188) (lf 136351858475188)) (node (lf 2056415) (lf 1135017065716875336) (lf 2056415) (lf 2056415)) (node (lf 136905641238713) (lf 1044949473161969744) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14966579351) (lf 819754099167117364) (lf 9076689893756261417008) (lf 14966579351)) (node (lf 12953575609) (lf 963857189192777758) (lf 12953575609) (lf 12953575609)) (node (lf 1876069) (lf 1130537656016338952) (lf 1876069) (lf 1876069)) (node (lf 3244303) (lf 8781325793804024987656) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335435) (lf 3539291) (lf 8781713105571002810380) (lf 1335435)) (node (lf 26941189349415) (lf 117660831432790) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027415749) (lf 16912449648) (lf 14027415749) (lf 14027415749)) (node (lf 1957999) (lf 738675561106538518) (lf 1957999) (lf 1957999))) (node (node (lf 24740957888523) (lf 13086867472) (lf 7674638249566820237332) (lf 24740957888523)) (node (lf 99517816152213) (lf 1135012667535654928) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653364884) (lf 7896107283534492270646) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664330421) (lf 1044931880975925296) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5838659603) (lf 11677319203) (lf 8707610890496253411364) (lf 5838659603)) (node (lf 2056383) (lf 9150548916650155622428) (lf 2056383) (lf 2056383)) (node (lf 15101304989) (lf 1135023662652325972) (lf 15101304989) (lf 15101304989)) (node (lf 1139548161054703836) (lf 1130534364192292972) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1351843) (lf 963870386754863158) (lf 8560226106682844512324) (lf 1351843)) (node (lf 11953868501719538221060) (lf 123156845821996) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906676933) (lf 891797947766325260) (lf 15906676933) (lf 15906676933)) (node (lf 3473695) (lf 8707655911099364409352) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10000343173) (lf 3309933) (lf 6789140487533087719438) (lf 10000343173)) (node (lf 131403519221903) (lf 138546921832515) (lf 131403519221903) (lf 131403519221903)) (node (lf 1062970471896088716) (lf 7896107278036934131756) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 62129856913489) (lf 1071941933532561430) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 81605370651179753903570950) (lf 734173611149213724) (lf 9076734914359372414996) (lf 81605370651179753903570950)) (node (lf 65424633159703) (lf 116555749425168) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 900825487046672448) (lf 135804116066455) (lf 135804116066455)) (node (lf 113039213253971785714155574) (lf 1044936279022436408) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 188437) (lf 15033983072) (lf 7305793448880598712356) (lf 188437)) (node (lf 8389107757) (lf 7379481342685233922078) (lf 8389107757) (lf 8389107757)) (node (lf 15101321431) (lf 137997836312584) (lf 15101321431) (lf 15101321431)) (node (lf 8523751489) (lf 7231754255613330292744) (lf 8523751489) (lf 8523751489))) (node (node (lf 1368103) (lf 105560633008192) (lf 8781713156148537688168) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 123157382692916) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040927463) (lf 738675560569667598) (lf 16040927463) (lf 16040927463)) (node (lf 3457325) (lf 8560181037701221892104) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617368583) (lf 3342711) (lf 8560117990604973473806) (lf 2617368583)) (node (lf 35737416605713) (lf 12214255632) (lf 35737416605713) (lf 35737416605713)) (node (lf 62128917192783) (lf 864786793483468846) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986913395) (lf 1062939682415673380) (lf 7986913395) (lf 7986913395))) (node (node (lf 44531361882121) (lf 1116982328255512604) (lf 6789194535126662774806) (lf 44531361882121)) (node (lf 9076626847213796245654) (lf 100066027552796) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 991329) (lf 1116998269160849472) (lf 991329) (lf 991329)) (node (lf 8121147497) (lf 1130534361507938372) (lf 8121147497) (lf 8121147497))) (node (node (lf 1286173) (lf 954857689941966892) (lf 9003074047650059616292) (lf 1286173)) (node (lf 4228309039) (lf 819742002056183838) (lf 4228309039) (lf 4228309039)) (node (lf 843811) (lf 1130500272620437512) (lf 843811) (lf 843811)) (node (lf 3293443) (lf 6493920521460625080328) (lf 3293443) (lf 3293443))) (node (node (lf 15772000427) (lf 109959619084355) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453641) (lf 12885934144) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282196226605860044900) (lf 1130537656418992142) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3350935) (lf 6051171644292049518604) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548875) (lf 3178833) (lf 8781388846397831544844) (lf 548875)) (node (lf 130304812916909) (lf 1117009268907638868) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107132035269) (lf 138552693194836) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 1044920335634071572) (lf 1941613) (lf 1941613))) (node (node (lf 9195012228) (lf 94568939094032) (lf 6493992585651732906004) (lf 9195012228)) (node (lf 1482805) (lf 95665028186128) (lf 1482805) (lf 1482805)) (node (lf 5704818709) (lf 8265042163909842763828) (lf 5704818709) (lf 5704818709)) (node (lf 136905641320629) (lf 1098969578946330662) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 46732801187861) (lf 963857187447791646) (lf 9076734915458884042774) (lf 46732801187861)) (node (lf 516147) (lf 7822284264148849655836) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 1135023662652096590) (lf 1728667) (lf 1728667)) (node (lf 136905708339384) (lf 1130534362313244752) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 12953313437) (lf 963869287243235380) (lf 9076861030542101807152) (lf 12953313437)) (node (lf 12953526449) (lf 1116979577060458526) (lf 12953526449) (lf 12953526449)) (node (lf 7047258149) (lf 698139315498287116) (lf 7047258149) (lf 7047258149)) (node (lf 3162391) (lf 7674584199774221926408) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1089541) (lf 3195235) (lf 6493920524759159963662) (lf 1089541)) (node (lf 25841409253391) (lf 136350381572208) (lf 25841409253391) (lf 25841409253391)) (node (lf 13624713357) (lf 16912466044) (lf 13624713357) (lf 13624713357)) (node (lf 69826438094895) (lf 1130500273559961622) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9887580933094851559428) (lf 117653516083216) (lf 7674674278363839266836) (lf 9887580933094851559428)) (node (lf 134702591025317) (lf 963880277192015888) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 900819989488533558) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618382004) (lf 1071953478740197424) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 30238650327059) (lf 12214255651) (lf 7305703376888051138596) (lf 30238650327059)) (node (lf 1400987) (lf 1116978477951549468) (lf 1400987) (lf 1400987)) (node (lf 2072797) (lf 1135023662786642004) (lf 2072797) (lf 2072797)) (node (lf 9335178535360133824700) (lf 1108015261108060268) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1351717) (lf 1135007172595253302) (lf 9076843027138708570180) (lf 1351717)) (node (lf 14295834821) (lf 98967723868206) (lf 14295834821) (lf 14295834821)) (node (lf 15369543845) (lf 1130531059214909452) (lf 15369543845) (lf 15369543845)) (node (lf 3195173) (lf 7231952413996934955016) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3457393) (lf 8560027918612425900046) (lf 11074117765)) (node (lf 7010555477762724118670) (lf 954848888546885648) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523106831) (lf 954857684640317484) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856716849) (lf 747687708499165220) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 86871016292486) (lf 819744752848519196) (lf 9003083046053221351444) (lf 86871016292486)) (node (lf 101717107957927) (lf 117655261069328) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108003719927611542) (lf 8265096213702441074752) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905775440055) (lf 1071957876786708536) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 3825377289) (lf 16644595832) (lf 7674737337554715590692) (lf 3825377289)) (node (lf 12953559197) (lf 9297942726354516951070) (lf 12953559197) (lf 12953559197)) (node (lf 6510321745) (lf 698134917183275016) (lf 6510321745) (lf 6510321745)) (node (lf 8389599297) (lf 9076428662987640897544) (lf 8389599297) (lf 8389599297))) (node (node (lf 10847144912192639614982) (lf 1135012670153392192) (lf 9076870070726705397868) (lf 10847144912192639614982)) (node (lf 1035945575462789314) (lf 12214452278) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577847527) (lf 792718756098211854) (lf 16577847527) (lf 16577847527)) (node (lf 3178801) (lf 8560226073697495678984) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4765048839) (lf 3416479) (lf 7674737325460087685134) (lf 4765048839)) (node (lf 11216124835161333678124) (lf 14227767312) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12396716473473078771784) (lf 9298059828740921819182) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16577880275) (lf 1107975678689460260) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035389073414974177288) (lf 89620667678748) (lf 8560081966206000955414) (lf 10035389073414974177288)) (node (lf 3825655861) (lf 117658213859356) (lf 3825655861) (lf 3825655861)) (node (lf 761931) (lf 954873079682203720) (lf 761931) (lf 761931)) (node (lf 8121147449) (lf 1130538759554515012) (lf 8121147449) (lf 8121147449))) (node (node (lf 10537312397) (lf 1135001675037114412) (lf 8560181054193896308774) (lf 10537312397)) (node (lf 8523341871) (lf 864777998329970718) (lf 8523341871) (lf 8523341871)) (node (lf 1990885) (lf 1130511267736879112) (lf 1990885) (lf 1990885)) (node (lf 3482023) (lf 7674512142180183867400) (lf 3482023) (lf 3482023))) (node (node (lf 1417261) (lf 117653516173379) (lf 1417261) (lf 1417261)) (node (lf 5436416069) (lf 123158724870216) (lf 5436416069) (lf 5436416069)) (node (lf 13282196226605860028488) (lf 1130485979774369812) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3547567) (lf 9076437672385918910476) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 7305793435686459179020) (lf 1204357)) (node (lf 130303739076749) (lf 116556688949315) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249747652) (lf 136353804124246) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13429788193594314407980) (lf 1071938082556829716) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 13422895236) (lf 100066497314832) (lf 7674584206371291693076) (lf 13422895236)) (node (lf 33538661720085) (lf 954862082686615568) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704470319301) (lf 954862082686828596) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104933028069) (lf 828759098861748272) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 810733704834072708) (lf 1116982328389730334) (lf 9076861016248450646038) (lf 810733704834072708)) (node (lf 1564861) (lf 954848888547295260) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 117656200593486) (lf 1810525) (lf 1810525)) (node (lf 1040507) (lf 1062977065811017832) (lf 1040507) (lf 1040507))) (node (node (lf 12886196380) (lf 1116991671687995444) (lf 9076843020541638803512) (lf 12886196380)) (node (lf 614467) (lf 1116979577463177246) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 1130493675819008012) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 9076536749378697986056) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3228009) (lf 6051207674188580175886) (lf 4630585349)) (node (lf 91276186993368266130636814) (lf 10939777136) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14832771213) (lf 7822230229749414133804) (lf 14832771213) (lf 14832771213)) (node (lf 131407344877742) (lf 1130511268676403222) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11611119757) (lf 13087146000) (lf 8781532965983954173972) (lf 11611119757)) (node (lf 6936804533563976614036) (lf 109959619084304) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65427317907527) (lf 9150548930943806783542) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023543) (lf 1107982275759226928) (lf 2023543) (lf 2023543))) (node (node (lf 118209782210711) (lf 13423108168) (lf 8781442902787499622436) (lf 118209782210711)) (node (lf 1548349) (lf 10603839518) (lf 1548349) (lf 1548349)) (node (lf 6510338127) (lf 1135024762163953750) (lf 6510338127) (lf 6510338127)) (node (lf 8523849849) (lf 1108016360619688046) (lf 8523849849) (lf 8523849849))) (node (node (lf 10773348927598900822020) (lf 900825483422752832) (lf 9076734941847163109446) (lf 10773348927598900822020)) (node (lf 14295801989) (lf 11677581358) (lf 14295801989) (lf 14295801989)) (node (lf 7047274567) (lf 1130534357749841932) (lf 7047274567) (lf 7047274567)) (node (lf 3326245) (lf 7305793433487435923464) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221798021) (lf 3228021) (lf 9076536752677232869390) (lf 13221798021)) (node (lf 8781505959783715618958) (lf 900806791724777488) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100948774286038799349235726) (lf 9150548925446248644652) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584194609) (lf 882795697320525860) (lf 7584194609) (lf 7584194609))) (node (node (lf 783713206178758790) (lf 900809546141335580) (lf 6789140491931134230550) (lf 783713206178758790)) (node (lf 101717107859607) (lf 86871887822876) (lf 101717107859607) (lf 101717107859607)) (node (lf 712789) (lf 954868682575216704) (lf 712789) (lf 712789)) (node (lf 1117028513516011702) (lf 891820488761327684) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1261038683465875464) (lf 1032259) (lf 9002902910864219226148) (lf 1261038683465875464)) (node (lf 16980091061) (lf 7896017198347805163550) (lf 16980091061) (lf 16980091061)) (node (lf 123709958095056) (lf 698139315229851656) (lf 123709958095056) (lf 123709958095056)) (node (lf 8121098305) (lf 6789041405042750504968) (lf 8121098305) (lf 8121098305))) (node (node (lf 819750800901554310) (lf 107215269642304) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1035945575395639430) (lf 12214845494) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 882790748645785614) (lf 16577781927) (lf 16577781927)) (node (lf 3424565) (lf 8781695088973470040072) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355786375) (lf 3383707) (lf 8707908115977032499214) (lf 13355786375)) (node (lf 106114751783085) (lf 16643981328) (lf 106114751783085) (lf 106114751783085)) (node (lf 12396716473473078722576) (lf 95665028448302) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2007157) (lf 882796796832153638) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 783715955963707422) (lf 9076590800270807924758) (lf 1204243)) (node (lf 8120639541) (lf 7379481341585722294300) (lf 8120639541) (lf 8120639541)) (node (lf 104576584825608356753915930) (lf 9298122893429356281928) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528306077753) (lf 1130531063107223622) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1302559) (lf 864786796906020910) (lf 8560172052492199690288) (lf 1302559)) (node (lf 12953575583) (lf 900806794409476126) (lf 12953575583) (lf 12953575583)) (node (lf 1990887) (lf 1130517864806744072) (lf 1990887) (lf 1990887)) (node (lf 3227913) (lf 9002677715489687502856) (lf 3227913) (lf 3227913))) (node (node (lf 59926672416805) (lf 138546787237955) (lf 59926672416805) (lf 59926672416805)) (node (lf 4899512329) (lf 13422805064) (lf 4899512329) (lf 4899512329)) (node (lf 136355080093924) (lf 1130494775867523092) (lf 136355080093924) (lf 136355080093924)) (node (lf 3260741) (lf 6789068428839538032652) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 9076689873965052117004) (lf 1204359)) (node (lf 8707709976289488486540) (lf 1117010363385823299) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1044949476249747592) (lf 136354475212896) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16980484325) (lf 1098963531162615828) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476770955) (lf 109962102112272) (lf 9002749779680795328532) (lf 11476770955)) (node (lf 93091568025198314593337364) (lf 1116992771199516688) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330671253) (lf 9298113875234985246772) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641205941) (lf 891809493645049904) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7822230220957683957892) (lf 89620801896478) (lf 7231871364596804927524) (lf 7822230220957683957892)) (node (lf 2056381) (lf 7896161312436369653788) (lf 2056381) (lf 2056381)) (node (lf 8389369885) (lf 8456634446) (lf 8389369885) (lf 8389369885)) (node (lf 2056427) (lf 1130537662458789992) (lf 2056427) (lf 2056427))) (node (node (lf 15033958558) (lf 900819991971561526) (lf 8560181070686570725444) (lf 15033958558)) (node (lf 1663171) (lf 105564659515436) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 1130500272888872972) (lf 16443580645) (lf 16443580645)) (node (lf 3522845) (lf 7231916385199915925512) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483200005) (lf 3457387) (lf 8781325797102559870990) (lf 2483200005)) (node (lf 105015240155303) (lf 1135043453861691459) (lf 105015240155303) (lf 105015240155303)) (node (lf 1062970472298791108) (lf 7896071249239915102252) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 7584211053) (lf 1130517865746268182) (lf 7584211053) (lf 7584211053))) (node (node (lf 43432789811215) (lf 138546787147792) (lf 8781541973183208931348) (lf 43432789811215)) (node (lf 1499191) (lf 136347495546896) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 1116992771199991862) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975031351) (lf 891813891691561016) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 963870385950048390) (lf 14228676692) (lf 7305739405685070168100) (lf 963870385950048390)) (node (lf 4094074925) (lf 10604118046) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 1135043453861691504) (lf 6376054815) (lf 6376054815)) (node (lf 8523817073) (lf 5460866824533992112136) (lf 8523817073) (lf 8523817073))) (node (node (lf 1026919682631049378) (lf 954868679756505152) (lf 8707908152260916215888) (lf 1026919682631049378)) (node (lf 98531217821735768226848834) (lf 136351119769646) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449927719) (lf 1130538755796418572) (lf 7449927719) (lf 7449927719)) (node (lf 3260711) (lf 8781532959386884407304) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1543577607) (lf 3228023) (lf 7305703364793423233038) (lf 1543577607)) (node (lf 62125695688749) (lf 86869874556944) (lf 62125695688749) (lf 62125695688749)) (node (lf 100949364644899552838074382) (lf 1116987273641852972) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129454063665) (lf 936838892849070116) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 26939175854089) (lf 963859940924637212) (lf 8560027923010472411158) (lf 26939175854089)) (node (lf 135801968320663) (lf 9150296715071022415900) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510256201) (lf 9298122889031309770816) (lf 6510256201) (lf 6510256201)) (node (lf 2039929) (lf 1130531062973005892) (lf 2039929) (lf 2039929))) (node (node (lf 1286299) (lf 819749701120606252) (lf 8781587017975575740452) (lf 1286299)) (node (lf 1564735) (lf 7896026205547059920926) (lf 1564735) (lf 1564735)) (node (lf 827459) (lf 738675560167014408) (lf 827459) (lf 827459)) (node (lf 3162371) (lf 8707502788712033533960) (lf 3162371) (lf 3162371))) (node (node (lf 8486322024707295297670) (lf 109962102440008) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 123158187999296) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454227529) (lf 1044920335231418382) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359035) (lf 9076861008551869251592) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208417415) (lf 3244417) (lf 6051207677487115059220) (lf 11208417415)) (node (lf 12886352046) (lf 94563234840592) (lf 12886352046) (lf 12886352046)) (node (lf 14430150867) (lf 954858786031042606) (lf 14430150867) (lf 14430150867)) (node (lf 68727329169461) (lf 936839992360697894) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161191059) (lf 864780749256523806) (lf 7305793441184017317910) (lf 14161191059)) (node (lf 136902151184567) (lf 7379508363183486566428) (lf 136902151184567) (lf 136902151184567)) (node (lf 2056413) (lf 1135017065582559304) (lf 2056413) (lf 2056413)) (node (lf 8121032761) (lf 1130534361642156102) (lf 8121032761) (lf 8121032761))) (node (node (lf 10551960982613777399822) (lf 1008901984982138926) (lf 8560181059691454447664) (lf 10551960982613777399822)) (node (lf 1581121) (lf 86868935426078) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 1130533257969762312) (lf 1925315) (lf 1925315)) (node (lf 3195149) (lf 7231799291609604079624) (lf 3195149) (lf 3195149))) (node (node (lf 90673421238059478307651596) (lf 963886881576763476) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729796874249) (lf 917582) (lf 57729796874249) (lf 57729796874249)) (node (lf 136355080077512) (lf 828743703551475732) (lf 136355080077512) (lf 136355080077512)) (node (lf 3211591) (lf 9076473701182937939980) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 548869) (lf 3408207) (lf 7305649320498383061004) (lf 548869)) (node (lf 97318390243469) (lf 116561319690324) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035271) (lf 123159530176596) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943819) (lf 1130512368053829652) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140924423) (lf 86865915133968) (lf 7674521155976508391444) (lf 1140924423)) (node (lf 12282388627) (lf 95662746484752) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 7822284277342989189172) (lf 1744981) (lf 1744981)) (node (lf 112434676557187076642734132) (lf 1130533259983028262) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 3557007381) (lf 86866653634590) (lf 7674737329858134196246) (lf 3557007381)) (node (lf 136352328261814) (lf 7896026204447548293148) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826971) (lf 963886874261880910) (lf 1826971) (lf 1826971)) (node (lf 136905708437736) (lf 1130531063778312272) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12819095695) (lf 864790095440904244) (lf 8707908134668730171440) (lf 12819095695)) (node (lf 12953575601) (lf 9150548917749667250206) (lf 12953575601) (lf 12953575601)) (node (lf 7315726437) (lf 1107970729612066824) (lf 7315726437) (lf 7315726437)) (node (lf 3408145) (lf 9076473698983914684424) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1597579) (lf 3318163) (lf 9076861010750892507148) (lf 1597579)) (node (lf 26941189316623) (lf 1117015863829921888) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906513099) (lf 1032304) (lf 15906513099) (lf 15906513099)) (node (lf 69826572574799) (lf 747682760361295894) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 15944059559941) (lf 116559171977232) (lf 8707655917696434176020) (lf 15944059559941)) (node (lf 103916265447589) (lf 105561572507664) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098995421161226388) (lf 8265042165009354391606) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 134705544077493) (lf 1130531061630828592) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3691241495) (lf 11678277678) (lf 8781397866791225835556) (lf 3691241495)) (node (lf 1466539) (lf 963856090620674076) (lf 1466539) (lf 1466539)) (node (lf 1810645) (lf 116556689178708) (lf 1810645) (lf 1810645)) (node (lf 1139548161054703804) (lf 1099008061853302892) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1368227) (lf 1008906383028650038) (lf 9076734940747651481668) (lf 1368227)) (node (lf 11953940559313576148996) (lf 11543642156) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676901) (lf 1130512367516958732) (lf 15906676901) (lf 15906676901)) (node (lf 3490079) (lf 8781442887394336833544) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074084997) (lf 3244399) (lf 7231862345302922264590) (lf 11074084997)) (node (lf 131403384971431) (lf 10469212176) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062970472298741900) (lf 900814490990870572) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 62129856913457) (lf 1098963531296833558) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 81605370723237347941498886) (lf 711654507528044572) (lf 8707908119275567382548) (lf 81605370723237347941498886)) (node (lf 93694038668630720082395158) (lf 1117009263874179088) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553951430) (lf 954868679756595264) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775538391) (lf 1130531062167699512) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 3825393673) (lf 1335408) (lf 7674728330355460833316) (lf 3825393673)) (node (lf 8389107741) (lf 783713201815928862) (lf 8389107741) (lf 8389107741)) (node (lf 15101321375) (lf 96767426125872) (lf 15101321375) (lf 15101321375)) (node (lf 8523620417) (lf 7305541231908302716936) (lf 8523620417) (lf 8523620417))) (node (node (lf 10846928735012479320070) (lf 107215269527616) (lf 9003074085033454960744) (lf 10846928735012479320070)) (node (lf 127008023060679) (lf 12080513076) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577798375) (lf 1130493675953225742) (lf 16577798375) (lf 16577798375)) (node (lf 3506477) (lf 8707754990291166740488) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4764852231) (lf 3449251) (lf 8781478919489890746382) (lf 4764852231)) (node (lf 62126769446957) (lf 12885426192) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750412305) (lf 900815588220796974) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577896691) (lf 1130533259848810532) (lf 16577896691) (lf 16577896691))) (node (node (lf 44533509398541) (lf 1116978477548462108) (lf 7231916392896497319958) (lf 44533509398541)) (node (lf 9076653869361651826838) (lf 109961632350236) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 991305) (lf 109958679609416) (lf 991305) (lf 991305)) (node (lf 991351) (lf 1098986071620747332) (lf 991351) (lf 991351))) (node (node (lf 10478020865789331144716) (lf 1008900885470511148) (lf 9076861023945032040484) (lf 10478020865789331144716)) (node (lf 4228309023) (lf 7896071241543333707806) (lf 4228309023) (lf 4228309023)) (node (lf 106994141370981130044981282) (lf 828747552714588168) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 6789068426640514777096) (lf 3326211) (lf 3326211))) (node (node (lf 11745452171) (lf 116559171977294) (lf 11745452171) (lf 11745452171)) (node (lf 7047028807) (lf 13422411848) (lf 7047028807) (lf 7047028807)) (node (lf 13282160193960349040712) (lf 1107970730014720014) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3375425) (lf 6493893502061884063756) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 9002749775282748817420) (lf 77978150488493595035746308)) (node (lf 130304007577741) (lf 1135023665269669972) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912455598217) (lf 14228111444) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727060930605) (lf 1130531059751780372) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 109960357789828) (lf 95668450738192) (lf 6789140490831622602772) (lf 109960357789828)) (node (lf 29140480991253) (lf 1135002771930857488) (lf 29140480991253) (lf 29140480991253)) (node (lf 7852433429) (lf 900818889037381684) (lf 7852433429) (lf 7852433429)) (node (lf 139104664576213) (lf 1130537658029604902) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117110136283283) (lf 1008895937332641822) (lf 8707908120375079010326) (lf 117110136283283)) (node (lf 516139) (lf 7896071240443822080028) (lf 516139) (lf 516139)) (node (lf 2056395) (lf 1008923970718318670) (lf 2056395) (lf 2056395)) (node (lf 136905574121656) (lf 1130537660848177232) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 15100797085) (lf 1008905283517022260) (lf 8707746009480191049784) (lf 15100797085)) (node (lf 869299194305118384) (lf 1134993975838375966) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852630117) (lf 1130484879725854732) (lf 7852630117) (lf 7852630117)) (node (lf 3277079) (lf 8560027915313891016712) (lf 3277079) (lf 3277079)))) (node (node (node (lf 872488965) (lf 3228003) (lf 6789068429939049660430) (lf 872488965)) (node (lf 61026049810471) (lf 136347495825475) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832771269) (lf 7822203208151649861676) (lf 14832771269) (lf 14832771269)) (node (lf 110620845065368920025317422) (lf 828747553654112278) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9887652990688889487364) (lf 123156241842192) (lf 8781478922788425629716) (lf 9887652990688889487364)) (node (lf 134702591025301) (lf 1008916274136809488) (lf 134702591025301) (lf 134702591025301)) (node (lf 7986667591) (lf 963870381587415094) (lf 7986667591) (lf 7986667591)) (node (lf 9150688575524852891828) (lf 1130534360165761072) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 47830836371475) (lf 12215148598) (lf 7674638258362913259556) (lf 47830836371475)) (node (lf 2056363) (lf 94568603549726) (lf 2056363) (lf 2056363)) (node (lf 1810589) (lf 1008923971792142422) (lf 1810589) (lf 1810589)) (node (lf 8523800687) (lf 1108015258960576620) (lf 8523800687) (lf 8523800687))) (node (node (lf 10773132750418740527108) (lf 100066497904694) (lf 9076861041537218084932) (lf 10773132750418740527108)) (node (lf 15369576645) (lf 100067235512366) (lf 15369576645) (lf 15369576645)) (node (lf 1892455) (lf 1062934733606715404) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 7674674271766769500168) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 8707601871202370748430) (lf 13221601413)) (node (lf 8781505959783715651750) (lf 1116978477548142608) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 61028331806735) (lf 954857686519414828) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584194665) (lf 792723704772952100) (lf 7584194665) (lf 7584194665))) (node (node (lf 95667109314694) (lf 819740898585133084) (lf 9076870022348193775636) (lf 95667109314694)) (node (lf 135802102669491) (lf 136347495825424) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568553853078) (lf 954868681635692608) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775308983) (lf 1130534360702631992) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 172041) (lf 16912769148) (lf 8560181053094384680996) (lf 172041)) (node (lf 16980123837) (lf 783713205037154334) (lf 16980123837) (lf 16980123837)) (node (lf 794705) (lf 1130480481410842632) (lf 794705) (lf 794705)) (node (lf 8389533793) (lf 5460875831733246869512) (lf 8389533793) (lf 8389533793))) (node (node (lf 88859811120685952352403462) (lf 1135012667535679552) (lf 9076897092324469669996) (lf 88859811120685952352403462)) (node (lf 963880284776317062) (lf 123157516910646) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911047) (lf 1130500273023090702) (lf 16040911047) (lf 16040911047)) (node (lf 3244337) (lf 8707800026287440527368) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9597689991) (lf 3506557) (lf 8560181040999756775438) (lf 9597689991)) (node (lf 11216124826914795126800) (lf 14362001424) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12396644407632502259728) (lf 900815591442022446) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577880243) (lf 792724804284579878) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035389090457605750796) (lf 85770363232284) (lf 8707655918795945803798) (lf 10035389090457605750796)) (node (lf 66524279136309) (lf 123155772080156) (lf 66524279136309) (lf 66524279136309)) (node (lf 1007709) (lf 9298113886230101524552) (lf 1007709) (lf 1007709)) (node (lf 8121131113) (lf 936857584546742342) (lf 8121131113) (lf 8121131113))) (node (node (lf 12684861589) (lf 94568939765804) (lf 8707908129171172032550) (lf 12684861589)) (node (lf 8523341855) (lf 7822320294045380313118) (lf 8523341855) (lf 8523341855)) (node (lf 1876163) (lf 891797947497889800) (lf 1876163) (lf 1876163)) (node (lf 3514795) (lf 8559955857719852957704) (lf 3514795) (lf 3514795))) (node (node (lf 26941055131685) (lf 10939662414) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874309) (lf 13422690376) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835915977) (lf 738675560972320788) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178821) (lf 5534689831825006821388) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 7674737324360576057356) (lf 1335429)) (node (lf 6936768500368374268044) (lf 116561319805012) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 936859236700815496) (lf 138552827412566) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13429788193594314358828) (lf 1071941933398343700) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1138699) (lf 100060054863888) (lf 8560027921910960783380) (lf 1138699)) (node (lf 64324987297813) (lf 1116991671687872528) (lf 64324987297813) (lf 64324987297813)) (node (lf 117112149942421) (lf 963869282075787316) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104933028053) (lf 1130504673351368752) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 954848892909928580) (lf 1116979577060089886) (lf 9076870023447705403414) (lf 954848892909928580)) (node (lf 1548467) (lf 963856087936253980) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 1117015860944044110) (lf 6510321693) (lf 6510321693)) (node (lf 1007723) (lf 1130533264412213352) (lf 1007723) (lf 1007723))) (node (node (lf 15033680028) (lf 1135006073083625524) (lf 9076861034940148318264) (lf 15033680028)) (node (lf 680003) (lf 1134993975972691998) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 747682759690207244) (lf 7852564517) (lf 7852564517)) (node (lf 3440925) (lf 6494001586253917896712) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409392645) (lf 3260777) (lf 6493929531958414721038) (lf 1409392645)) (node (lf 91277957943850287122169870) (lf 8456634435) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15906513037) (lf 7379517379178834346028) (lf 15906513037) (lf 15906513037)) (node (lf 16040935598) (lf 891797948437413910) (lf 16040935598) (lf 16040935598))) (node (node (lf 774704907278172292) (lf 136350381572112) (lf 7674737328758622568468) (lf 774704907278172292)) (node (lf 9002857885867424759972) (lf 116553870327824) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426780905495) (lf 963870384271835190) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827109511255) (lf 1130538758212337712) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 819742003734659206) (lf 13423370312) (lf 9002803831672416895012) (lf 819742003734659206)) (node (lf 4362575925) (lf 116558836432926) (lf 4362575925) (lf 4362575925)) (node (lf 8523620447) (lf 117656200806486) (lf 8523620447) (lf 8523620447)) (node (lf 8523849841) (lf 1130538762373087342) (lf 8523849841) (lf 8523849841))) (node (node (lf 99517413499013) (lf 105564055650368) (lf 8707908146763358076998) (lf 99517413499013)) (node (lf 8412670170696942895236) (lf 116559910174766) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 1098963530625744908) (lf 7047274535) (lf 7047274535)) (node (lf 3162407) (lf 7674728314962298044424) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7231862348606289805445) (lf 3277173) (lf 6494001589552452780046) (lf 7231862348606289805445)) (node (lf 8781505959233624260750) (lf 963857187447488528) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364581849158054887438) (lf 963864886713696300) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 62129722499121) (lf 1130511269615927332) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9346855575561) (lf 900805692213452828) (lf 7231862349700968775702) (lf 9346855575561)) (node (lf 135802102669479) (lf 6715326497336932417564) (lf 135802102669479) (lf 135802102669479)) (node (lf 794711) (lf 8265105220901695832128) (lf 794711) (lf 794711)) (node (lf 9150697582724241866934) (lf 1130512371275055172) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1269787) (lf 1597566) (lf 9076689887159191650340) (lf 1269787)) (node (lf 12684992669) (lf 9150395795362336374814) (lf 12684992669) (lf 12684992669)) (node (lf 843877) (lf 1130484879457419272) (lf 843877) (lf 843877)) (node (lf 7584096321) (lf 7231763262812585050120) (lf 7584096321) (lf 7584096321))) (node (node (lf 1035927981531652258) (lf 109962102161480) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1646665) (lf 109964048269376) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 891797947900542990) (lf 15503777959) (lf 15503777959)) (node (lf 3359031) (lf 9076842994153359736840) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10134610055) (lf 3441023) (lf 8781695092272004923406) (lf 10134610055)) (node (lf 105564995961004) (lf 16912449552) (lf 105564995961004) (lf 105564995961004)) (node (lf 15101206729) (lf 1135002771931119662) (lf 15101206729) (lf 15101206729)) (node (lf 68727597867093) (lf 1130511269750145062) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1543675923) (lf 810737553727979550) (lf 7231952421693516349462) (lf 1543675923)) (node (lf 8120705081) (lf 7822203199355556839452) (lf 8120705081) (lf 8120705081)) (node (lf 1827037) (lf 9150593976835685220424) (lf 1827037) (lf 1827037)) (node (lf 8121131065) (lf 1062958374113345606) (lf 8121131065) (lf 8121131065))) (node (node (lf 10551816850382935736334) (lf 900815587817930787) (lf 8781532981377116962864) (lf 10551816850382935736334)) (node (lf 12819292335) (lf 9298059819944828796958) (lf 12819292335) (lf 12819292335)) (node (lf 1892547) (lf 1044920334828765192) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 9076464691784659927048) (lf 3293449) (lf 3293449))) (node (node (lf 59926672416781) (lf 10939777102) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259970569) (lf 14227767374) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542600) (lf 792718756500865044) (lf 128108541542600) (lf 128108541542600)) (node (lf 3293509) (lf 6051207673089068548108) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 9076734909961325903884) (lf 1335431)) (node (lf 8707709974640019669132) (lf 1135024764781297750) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044949476249731208) (lf 138553498501216) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906676909) (lf 1130537656821645332) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476787339) (lf 109955995164688) (lf 6789149498030877360148) (lf 11476787339)) (node (lf 93091568025196665124454420) (lf 100064014286864) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704470204565) (lf 963869283820683316) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641074869) (lf 1130512369932877872) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 954862087519248516) (lf 86869874860062) (lf 7305658340891777351716) (lf 954862087519248516)) (node (lf 1564851) (lf 954848890426392604) (lf 1564851) (lf 1564851)) (node (lf 15101305045) (lf 963886876006727764) (lf 15101305045) (lf 15101305045)) (node (lf 2072701) (lf 1108013062084804712) (lf 2072701) (lf 2072701))) (node (node (lf 15033958556) (lf 100060793167926) (lf 8707755023276515573828) (lf 15033958556)) (node (lf 1728707) (lf 109962706092076) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 828747552983023628) (lf 15638241477) (lf 15638241477)) (node (lf 3359007) (lf 7305703361494888349704) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630683653) (lf 3178861) (lf 9076473702282449567758) (lf 4630683653)) (node (lf 97318524477583) (lf 136350381621368) (lf 97318524477583) (lf 97318524477583)) (node (lf 990906280788394124) (lf 864785693971841068) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 62129856946257) (lf 1044920335768289302) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 43433863553039) (lf 10939777040) (lf 9076689878363098628116) (lf 43433863553039)) (node (lf 31339772796967) (lf 138546787237904) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164759) (lf 100064014762038) (lf 135804116164759) (lf 135804116164759)) (node (lf 113039213253971786519593046) (lf 1130512370469748792) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 963870386419851398) (lf 14362894422) (lf 7674674287159932289060) (lf 963870386419851398)) (node (lf 4094074909) (lf 136350046027806) (lf 4094074909) (lf 4094074909)) (node (lf 8523604047) (lf 136347898544240) (lf 8523604047) (lf 8523604047)) (node (lf 8523817057) (lf 5534653800828964536328) (lf 8523817057) (lf 8523817057))) (node (node (lf 1026915284114751620) (lf 963875884313002048) (lf 9076843033735778336848) (lf 1026915284114751620)) (node (lf 98530627489893313900199942) (lf 11677974574) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986798663) (lf 698139315632504846) (lf 7986798663) (lf 7986798663)) (node (lf 3309863) (lf 9002893888271801679880) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617319431) (lf 3252619) (lf 7674638246268285353998) (lf 2617319431)) (node (lf 35737416622097) (lf 11543085072) (lf 35737416622097) (lf 35737416622097)) (node (lf 1712209) (lf 1116987274044571692) (lf 1712209) (lf 1712209)) (node (lf 7583965233) (lf 1130517866685792292) (lf 7583965233) (lf 7583965233))) (node (node (lf 44531361898505) (lf 963856087936163868) (lf 8707601875600417259542) (lf 44531361898505)) (node (lf 7010591510958326464662) (lf 94568469331996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794709) (lf 963875881829974080) (lf 794709) (lf 794709)) (node (lf 8121147509) (lf 1062957274601717828) (lf 8121147509) (lf 8121147509))) (node (node (lf 1302683) (lf 864785690951942188) (lf 9002947946860493013028) (lf 1302683)) (node (lf 4362592311) (lf 819742001116659742) (lf 4362592311) (lf 4362592311)) (node (lf 827427) (lf 747682759421771784) (lf 827427) (lf 827427)) (node (lf 3187075) (lf 9002650693891923230728) (lf 3187075) (lf 3187075))) (node (node (lf 1400875) (lf 109958679560259) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 12885819456) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500738633) (lf 1062934733740933134) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391803) (lf 9003083039456151584776) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355901063) (lf 109962102112323) (lf 6493929535256949604372) (lf 13355901063)) (node (lf 12886352044) (lf 954857684640038928) (lf 12886352044) (lf 12886352044)) (node (lf 16309199059) (lf 963865985285799982) (lf 16309199059) (lf 16309199059)) (node (lf 112434676557187077582389332) (lf 1130517866820010022) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12013723795) (lf 864777994370547742) (lf 8560172038198548529174) (lf 12013723795)) (node (lf 136902151184565) (lf 7896017197248293535772) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810587) (lf 109959619412040) (lf 1810587) (lf 1810587)) (node (lf 136905775554793) (lf 1130537660177088582) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 86441664369572064459407374) (lf 1116988376039227438) (lf 8707755012281399296048) (lf 86441664369572064459407374)) (node (lf 4362543153) (lf 1134993975838097438) (lf 4362543153) (lf 4362543153)) (node (lf 1925283) (lf 1071941932593037320) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 7674521149379438624776) (lf 3244301) (lf 3244301))) (node (node (lf 97318390292645) (lf 1008922875703066708) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047028745) (lf 16643981390) (lf 7047028745) (lf 7047028745)) (node (lf 1925227) (lf 1130504671472320532) (lf 1925227) (lf 1925227)) (node (lf 3227975) (lf 6125057699778824273932) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p33468 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe4c0d185c3039a0f0c15e84ad0dad4d369a0934922424d349a75351844603529a7d14d0b86068c03091612676200c3fd882710d21efc3b881cd01160af4162814f005a00d498890db212a451c0b680f924524a1c09e8185092e131a9a6c70314e94d2e401932703954d262e59347a6824d1624d93438292436a9a0c153227d4cfe0b6933d80964a1a99dc3930b7e12bc1e15339848249d299bc6650d854cd637c85e8a667200c41388390df2178a998c14f2129082e105820106654cbe09583c2a65b205c3fe532b855e046a994c38d060d4c9e41387be800f200c00385e2a64b140c21e5323844609f2990c5870bd1001e4138838800b01f4890807f229a170c03b904b000600040028007044e4c0c0e581750f821f9440283c3095a12bc09d931f85b2458298ec22903954a8e1c8859509160ea2567c18102752af655e8acf0c4e2b42267c39b080a4a8a266c4cd0a02133a98dc081245d4c6623e84caa62f199c2d48582a62b12341d4482b873220aa97cc2c525f14c4e1c68194a62300cc0179008a61f16fc25b83c285cf209c3bb42e585ca0c7c173530d8b3a1c142fc530b80c60264007528d83424a3297cc1a325f14c263df81a303964c1e11180d2a60b068c16181cd255a17aa981c1a3044e072c06193018f764bfe42f8784a5fb00540088136a5f7004409c52f98b6e01a40e652f78cce1c0436b43cd87360f323c7c8490f1d4bd603d83d09013020440452f38ace1afc416886b10b54bc6206813f8b3e17ca09dc13f003a04ea977c1a5009a06ea359c0f902291ab6359856d0d591f1642787c4a5db16d42f452eb8b5a070a974c4970a254b9e3028632a5cb026c05b42cf859e0cca971c37705bd4b8607c8138a5bf15ac31952dd8fca20ea0d9c1a1007207ec0d952db81f2046a96cc09b01951b6633386ae8dab1b542ba86d883bb069c2ea81dc90ef0b2c43b87db90ce1f6a96bc6d30da20b74264447f88fe19ca96ac7fd10a721ac42952d381360332968c2a302294aa603092a8a59f0b0c0e652cd803e160a965c5c325930e4c1e051998de61bf48cc52c7872601b41e152c58f62215e4248856a5870c6c1968216a583014c08b52bf834e17442c1516d80be01848b652bd8c6e1dc2950c3e525414aee18d8512a573174403981d8a56f089c54347ad81161eb495ac86b0ee54ace41a87cf90be1f3a958c5e7255f072c956c6371061204e4138812a54b21a43e652a1a5424a9404552aba5362032954c39307824a9e04587fb254b21a43b85269803a49a2951c049076d19b62c1871b0cda144a950c39303461edc3fd81cd0d760f0a94fc5c50be94a761c883a6877b0e4c1de529b90d21fea94cc4ff0a2210fa94bc2c317954a560d081b2a52701c40475291849a18d2334c71b0cd14a3e1c8858b07de0e9a334c6690a254a36148858d007a06d2945c58b07e617a2944c6a50e514a1e07c8116a50b149c1d6843ea507056c1b3812702f51a860ad836b018205f2347c6a10d1e160a395c52d0e554a0638c87290e56199c2d185828233046400a811ea4ff069402385ab055a070204ac0950022024a3b1c00f0ec61d8293ec07f24f91e464338790a4fb0e6c26285d307a949ee2d085f6a4f3191c2d885eaa4ef16340d9449b834e0b540ed4495892a126c2895275834e172c0ec527381522eaa938c5b10c8617aa937c6c30ab617a2936c59d0be949ae0c0813924d3008c0665267833a14940ca526585120cca931c69f0e15498614282e0a4bf014c08d525d80a6496e24f811aa4b321a4418525781f204f292ac399034a0154015525388fa144a928c4030f6937866f18de10a25493e20092428fef209c3fb524d830204dc01180ca90332064925c86b0f5949260c080d0a48f0a341815235880e1ed62e492428ed3060491a423d8ed21ed211cc23d04720cca922c84910350f3e1cd83cea4870e6c1e852418b9e48fe2eb824ea45f0e6c917523da40e373291dc373071d48e622a92378eda1e9291ac0cd2467008c09b52318c0a18c2917c5d707a148b62ea81daa45703fc09b522981f204da913c527094548962e9922387360f52910c39b0bae0f5290fc52108ee10fa90ec7f30eff217c3bf484390be210a90dc6670d514866290843e90fb217c43e52178a4648561aa92138e321caa40bc86b0fe120262eb81da8edb1db4404476b8ed6205a908c7f7104e1eca907c34b23e948363f8886b1031482e3ea88670f2d48263f8886b1065481e0af8163019948162e68630a407109c28945fd89c633b22fdc5fb0ad217f2900c5750af618c28ffc5690ad618c28fec36f16b121363b6884ca3f70ba48fcc32704ad47de0d481ab066547d60f1821c94f729ec5588265188d47ce38c83590c421cb28f8c013019947be03b80cca3db1db43c480ee8f2b1fa43c5c86d0f291dbe3b7878a8fa721b43e951eb873a0e7c28948a19142227401551e98852144a8f3c2a123c1479603f83d0a3c70a148f0c1e306a20cca8efc1590a3a05a253dc26704d629ea554caa9018229528eec283059520ae2d483b68c731eac31bc8690f6d034e31b85730c710346068801b01a51d7e3af882b0acd1f2642787c8a3b703e401551d988fa12923cfc8750f3d475e43c87a790521e9a439c87510e51e6e3b7879aa3ab0564054816b01de474e3ca886d0f0d4746305832d0a25) (ReplayFast.packedGroup 6 0x1b74381870522c2457c9bc84af0cca200c41388630d861afc15e82c50e5e436c8ae8005225e053c84a838d06020a8c154827d048608ec1995329a2b2021c8a693b32242170c7c693b100b24edc002912f2652053c4019095104e0e344318309060e4d0415782bd22c2457c25786650dc61b0a002c0772096016406e93550f6e21a43b8800501154ca68a6933b22c2171c994535583464d529dbd3431f194ed633386d0a7673e3403e9342a7634ebc89f80710296436a9d7d13f02a63e329d6c16d075a045a9d5c5bb08a24b223c2c7211a01024e160935c810f45640438f8d274a021c7c69159229a0e4c9cb8093011a104400a802d008a451c84a848d27564d6c3c2912100da170c1e187fd10d61fc41d253ab810e3e349d4c08d008a42549d3c14521b54e961cd85c908160f429d1c1a710114e2636193890f8112ae36782e4894f129c27c84aaa743156c361531f808a023a416c06d10594c2e36784cc8ecf1d9c3ff4785895a12bc98f813c8ecf217c3c280c28ec3170c03681a307260264113930b0ece1d943b087e5104e21ac40287bf0f060f0c0e7813101854e6e1cc83b6a72f44fc0a89344a71f031c97f87fea70b171c2fa536d8a12140c2635357864e09329a2d095256b011404652a5808602323c6d2a50f6d18ce021808e827f104409f442d90d21e32043d159085a18cc9a2839b0b92054c89f80870e0a457c2ca92b48abf157c2ab9353858207329a2c6330ab6155c8a68061268a1b740a9913f0e061c148b0915f267612bc2c7880322b6209c43186bf0e5e45742e2936ca693200c9c286c2a68b4d5c8a6534185b20c1a967c38d040205b40ca8309060e0de449ac2a905460cca416d33b264e4b3a319c0870dba24d49a08153227e1c0c382916122be1994319914d029e052484a90db071a20b480480d720960604935819d24ce130c2aa482d809605b49438195033e061628f81850aa918ce1c9933b095e16fc3fe880310d6209c41687bf10c61afc397915d0b8a4ce489081a30396159c11185ff0c654d0602f805b272e4482967c1a3259d24d6043912f01ba038c825900901364d043819161269245341cd93452242068c02f85c126fa088c0e587b910d61fc49b39147029e05240278403212a436c49a91daa693021c9a0870322c244bc071900901ba412c030934926a64482309c6010c254e063738d38a68f0abc08c53298bea17ec2cf8416810f021c9ab914d265245849a391212736402498880e301ae44bc825814921b64e3c3dc886b0fe2054c0a7913f212a0e349c18309228e0abc9c0538f8b82068c0e5938f03994e6e72f8e5d2736412c06e912f2686054c0a7913f212a0e34025816d01f20804183830925a20b4c9cfc2a906654e760b68194a68f4d5c9a3914ca7374d349a15399830203329cbd04b272b08fc93a53938aee15e40155357a6924d5c890538f857a088c926537387260b14987935d264f4c9c4015357a65245849ab912f00c24cec0a98803227e209c1c687bf060e0af49ae5353834616fc9a95357834616fc03080dd01c6412c8049353a6a6200c41387bf26ba072c15e82c50446493486d535387264c3c86d934d83024b4a994d34d02a64ca489f534f8976144a9a6d12f01ba412c9a6914d2682052486d84c505b22b3a9a6d35722424d3c897805f02a644fc1c6934d060d4d3e02f80dd01c6412c8048153227e4d342e1839300be068c9be822303961f043f28805078612c43b490daa69b170c1c982bd05b24d7486d87c109621f9440283c28d8b088c067442da2b24d342af855b0aae1b1436e938f22b64dcc8b093492242017c0a9913f0e0a4d3c8af839b0b9210b42ca87790eee451c3f28827080621943df83d3039612b411186bf0e5e4d4a9c8c42b0a254dce9b986c4a71f1b142c7915f0e0a4d029bcc06126751b163629379271e4ddc3625353a5ce4572362d15b0b22451c1cc93530b921b129a9d14d26a64e3e2e585c7269e44829a9c06122b6163c8af93690ef21f94402933b22c2199c9a953698116054c0a4814f005a4c4489f90db212a05b415786b2a6a715742ab87790eee1f9441388050f7e0f0c9a984ad09624da4890538d880617da9c5c72f0d7d4e263f28864a70f21ac4168566a70b209c431485990d22162994c14921b60b6499453838b92100c09f5381a546457a425c8030c5e209c425537f893e0abc357537d8136033a100c04b02da027410080b6a6f705b408b53458b924d129bcc5c926ef166c2fa52cf8b824b3a9bac2d703b54dce3819340a6e312b49b7c2bd02794db6397923122b94dae33386d2a6d31b5c16e90daa69b45649a693472242017c216877310d61fc43da8403228e4d9e1c88035074d10b62e4839b1cbe39740458149029e00b401a931121b642548a384030b3e0edc1e9847d093a10b42618512a68f17249a353658f161e829b1c1e906654ad68a386c588060f42360d2b50fe1158636285610d814d8601a92a2a6bf068c2e082c503994d369a69158a6bb068c2e181cca6b7172c24d5357a6ae436c9ad82d7028e44fa9adc5cb26b3069c0ed53578b96069c16e81daa69b4d3437d913f26ae44842e59344a6af45349a793430df644fc36e82d926ae4ca489753578df644fc16c85c3034601841c9814f09b642541e1922910060604413904b0f7e4d5611381caa6a7)) (q (ReplayFast.packedGroup 6 0x1bcc89f916122be13142e990db85b24bda72ec487265507362db81a31cba0732110c073034e08fc0ec421b84360c641105095876e425403993a8a12b436c8908145212a01a411d83b7008a4f4e03a808ca79718ec2f14e5f87e6397a9dbc5d324854ebe03a808ea74f01d49215391807e397a9bfc16d022a4dd601180b6a6e301d49a1c5cf24854cc603a922ea65f16cc72e92f884774f2c11d5321a65a4b2211dc3b7000a176c11d90db00e2025498ac08d0092105295cc183026d496602291e2859b16d4166925925d908ee002914d07ce08ec0a2814b0f6e4dcc84a913f0b12162c8b0915f24ba451a8f0c3090ff709f48f0827e8f6f068c2da839325da20c443487b70ff64cbc0e651e380e2023235fc27d04fe09261bb91e2848f02541db423b800a45341db912100e6091c1eb83dd0475091e89086bf2629076e03981a725721744123824903b54c561db909522bb01148adc0730119218e146811a8d7f0edc8908073034e00148a685b5262a4ac48b0915b1006209c41c8863095e457435f515b876e4ac48b08073000a45342da839307864c3c25690db05aa456a98ac151227d4c260c080caa56301cc1e047c18fca1f02166c1a307261edc3fd81cd26e20f0a0edc1db059a0cca1d3c03b074d4abe0d1927904524aba937c049011949ae037808ea45b068c1148647256147c695685e6a25f01c4897515d85aa4e9a35fc1db0ba24574321872f0bc6156c35f515b876e44be09e9009802a02327c6c03f2516482472f4e5da55a17a241bc1a705ba48b240dc07124d520568f8808c8fe3069c16b85d503ad1dde0d381db03b20b3411c411f855205bc08f43c1834e4dd21dbcf8d000a0ffc0c243a990da20520c2cf8d22b6448402f800522b644842db83b7275e0f042568185225e3e349e593d5212a4f4c86d84bd098a130c03f916124de0af491483a9228e397441b88391092209c40d8777071a06048259009267e05b4243819f0a9613a21d4c0050722162c01a928b106620e443588270fe21ddc0c083a92096121c984525d8e024dfa8adc3b7275e4d0c7c64e5f8722162c98a43b7a75e0f042568f8d000a176c8a6841d072616d403083c30ffa200c43588270fe220e49e0814f22be425472f92ed251616148a3839900a60eda72fc14f212a001436e86e922c24dfc8a3858b006a138c1d44e5d800a397c72e932122b620ee21c9390833705d40cd43c19f1a00149d793cb276e0f048b085b3266203e49ec807f1012495c89082bd0346017c0e687c10fca20ec92e53d9800a0f048b085db229a10749ebc4af17d54cc69988f8c87834edc9e593af030a44bc7c68e5f1cba0b649ea909501f2495c09d801b0022016403f807d00ee060c8a6912120960f04804816d25a2082c05b53d5829e3e323cac79507014f4e0a48f8ca79f0e4c9e744858cd2144c0808484a62303f428952e9893a4ba21e0c1a3000a16d41c987790eee1f94413880510761efc1e093210bd6072c8ad8223262121962d98864a7a30e441d453c98c86179a9b4c1a303994d4e0d185b726a5491e1be9246a697068c9d5823326954c46315915d0b9a4b9a984d33f20134024988930381ae022a0c2cf8d000a0ffc0c284ad26d245349d793c9268644842db814921b601fc26291610dd24c240a7909524de0af491481750302412c06e93030006022a937c5b7034607343e087e510cb20ec432926ea61300142db87790eee1f94413883b24f24c248ae53cd8df217aa9a1c80926854f2e37c8004a6d300141ff83930b6a01841e188030ff6209c43481530292053c41c8771227e436c84a80f92782457c157936901c6402402583d582da04520c2c0051f1a0ffc0c293af2792052486d807f101244842db83d50f821f9441d814f212a03e492b82d922c21ba492ed28b0bd2451c2c4915f055e4972404c1a710110f5600285b707364f2c9e683d4830b00147c685db229a10749d7800507fe2fac25791610962436c16c813b09ae13545f6818517d14f3e25883c2a79b175c2e7912122ba4c760d1931ca7970014040807b22424f1c82553c980be4f240d39120a793017c02e912121b6202616a8808a78f16dc9aa53c580f6488a9e1c58b0b62191c2f353c18b121bbc976537f8cce16a49bf53758baa4dd29d8c08124414b763908d3ca3cb1de496e85e6a2b34b743bc43d18b0e194c2f34005a2b24ec42e4839b000a0f5c8f283d11f194d3e260934ea7770e6c9dd51e5a2b24ec42e4839b000a0f5c0a491e521b54efe03d92d2a77b0e6c03f84c507a50f4603a83d0876f127c1db53bb87ae0f429dcc37d03294ec69d88f8d000a4ece1eb8094a76345341f48004908321ac420534982ea04e23c0c8690f01211e42f8846a68307dc2c886128f1b1e341375329830204e23eec013273108ee8a38049011d021e43a87dd06250016043800500ea3e3403f9342827f0e3413f4005810e01648ac914d07264ec4002807100e6436c89085c3047604fc25883c31006209c3df81a3071a0c1c15e9323039d08ee2e186dd0e061c148b0915f09624cec33282c5269104fe039912100de412c897822700b201c486d85c303460e4c25883c30ffa200c43588270fe21efc0e782bd058a0c148b085c7027e451c0a29095055e457c2458595074500168ac80872762453472f8e5d1f1a4ecc89085c32652) (ReplayFast.packedGroup 6 0x73a409c81308e9502e8048095082a0124a059141011a01c4a15540b812a402420a804907ae00140468071283e113489e940b21b1507e04a9009082a0124046807128060f5c002941f227a43549a284b1253620c455c80db200610ec8a194378b0e19442f1541f87ae50dc418941ea86f019431b929b26a64d1486c543589622ae2804c09507ae001403a84052012410489193eba24e4a947ff80db0a9e44749f58ffea0130254202807507ae0014804904d208e16dc2c592a51fca505440b88330bc6191482894338b9e488aa17c833102e50549528fe4a85b0abc2505429a01600ec04c80db0722452ca148487091a1dec84b80ad008a0594943514b8722036c04c9429285d402604a840507ae001403a92a500ca068c804914b285a43748058099007650c495a9096a8630e4407b848d001e50be3f783a4a85b01d42db928b22be20cc40b9415256a3fc28a5d2b52122435a804c075254a01940d190090722452c8b1900b01b6026401d94290fde20341d284df08dd50a63c0800f018a4d2607a9348a29716dc2c5928b22be073441982bd102e495ca14500980ea4a94804914b027150ae0a590dca85350547f854278df644a298bc065262d50964189396a55b4eac32e92aca7cf4eac32e863727cd508e0b68118a817018c9a986371062502aa10c1512055507e1eb940b8dfa502a893c44f2446173c893541d82ea03128b1c44f2446173c8b1514b827a05d415e9149223a401403285b726d2036c04c87bb25fe031422792230b9e452a123c0c7048e0e92a0dc14b028a423aa0cd2ab08e142460a29090a82f162437a85e8a82b00ec94753378dba1c0c82a82c5266d504e2ca93d0a823048c061540f8a9e11baa06d40d16e2049c652540d825604a45ac53fba1b211349fd540b8cb217b2a04c1452119501e2599138a80b163c3908686a80716dc2e1914ea5a3089c96845f98b8e1c0c2fc5401900604a41e253ff80924eba9fec03f25454d76033935d21a14fee868806521b24d769ae90d2a7f312349e353f780e602429fac5010aa94fce2e386ff27694fc62ab929ca65b4cb41e153ef80e64a829f6c4b10966455a9f5c03b251e11bc9f4c8110fe54f9e41885ed8bda155c2f553e589623fda2aec1a305824d4c0e687b90aba1d8a8a9c44f089a454a9f1c49f10554f8603a83cea3ab1bac8ea53df9cb2396c28951fb86ee47ea3b2d3690eca1efa9eec067089a3ffc88e8099018a1e0c97f88170ffe4f6e94e855725914c0615e9049200e44b488f80e1013201941139300a7b3038406d9000a7ab019c9a287ff25fe03140648099044e4002956d2ad272d4f1e9cb858b007e20cc40b93d0a77b16d496453ab80ca4f1a9d4c5b70395204e4098838a72f162c2f353958b6a197496492ab08e54e4632e864d22c54c9e99392eaa603030c98081c6a6ff1c3c333870ca6f305448495373891a0e929aec5c3044e4abe957914ca6b7162437a85eca69700dc3b15341906e415298bd3450b86089c957530fa4021b42982c5c524614b5e226844b20a14b46063930103954abe40287c103954a8612092898ba2076293bc2bd02750f4e2eb83d2a49b17241e951eb8b824a82242d1eb09091d8606c8760a45b175496b51d58b6e4c128e8c34323a921d6025937e90db16dc91643a787220e9a435c5b7255d21a62dd934a90cf01dc926476980ee1da2430c71d23a1217e037808c909f0f9c9e0484980b64f1a41ec641268120be02f93548abf01a42af482987324c5a413c06d26e520961c9930e812701b404940fb81f64b42411c1a124ed1fb638c928882d305640b4417782b605da0bec15b02f91c8e3898722836306840d841af834206ba0dac1a1036905ae0ac816a82cf05640b343a387220e8a1d2c39107490eae1c883aa82ff056c0bf417b82b605ea0bcc15b02f1073e0d181ce838f068c0e343c387260f0a0e5c1a3039507260d181c88e671c5439943bf87260efa1e2c39307891f961f993908f531fb43d4479d8fda1e723f1c8290fc51de63f287788ecb209c3b24803904e200a301c84f0c051e2642787888fab219c3ea47e190da1f823aec86d0eb9207643a881c8faf21d43eb482190922182408c85f10211df6435877c801f21a40074603907a180a2b3c82f0acd13d641284f4903f208427a481d903a13d23f1c82309e91f8640f84f486271f8c18947df8fc20c4a3aec7df0625003e3ae800e8ecb1d9400753458b8601b422692c8a657173c1e652f780ce4eaa97ac07125494bae036935ca5970fa49bc51f387364bd28b0c1a525d511fe38d847e8367164c0d9514d80da4b2a395c7190e551a862a086a0893701f424d51478b9649ea339c71b0ce507ae0d481ea83b3069c0ec41d7834e075a0b9c15d02e5070e0d281c2838306940e041bd834a06f20dfc1a5037d07560d381d48c171c7430547298e321ca2393c7190e4d1c9638c872487a70e6c1e9428b83560a2a0ddc1a50375062e0af818a8e5b1c64396483780fa20da89fc5d32779425603e935a9f1b01e49ca43b78a5a47ca11dc06700da4102002c005229a08ec1db909500e2019c7c6512188fa131a002d13f076e4254038800510124e5a825c28d0d653e3682587dd0119091e3c087ee800b00141db8247080a451c1eb91210b6e42540388f8d2689457e1f98f8ca27f425400286fd0dd2))) (q (q (ReplayFast.packedGroup 6 0x11d4407880d102e1d8c3c08637253a030c2ab812d039d1afe23a880f101a1d8c3c094108c13401c01d8099072244b40708609212612341d287ef0f02003c9a480c28c134b8407c8175260204f2106c3d7229e1be4106447387ae102c03a8405254a4f6403a80650c121afc2db93e70cba11cc9d592d10c6e0264418939720091afe113806522c6452480580990076031c3c18817253a155c968460980ea44c489590010b6e1be48989415102e20cc2c585e30c8a50cc89a424382ea49dc0e7420f8b8a4dda106d12d27ce453a003c095000e0834820820f209208ec04a820f2092170c6e38dc50dba0f5c00286fb208a090c20890470c1240d425883c30ffa205c0a2902b008a4b3c0468fe5003a2a6a121c6f92099083e2058075209a1ba49129054841b02541eb80051cc6102c2088243223e447422680671a1e434425883bf0ffa1ffc40b877d25fe20441068fff00864a9400d801d028a422c0b68117016e121c10783a30b224492121ce63000e025420886dd07ae001412185c3268a1ff440288170f82396c06d8e57201e37c4022808d0036007400293450ffa205c36e86bf02da02dc08b820f090e149c1d1843d0b22144428790df259e052c8a146bf9b2a364c7fb814b0d7e400a6f8c6dd0b864d143fe8817100a1f0406d900f209e052c0a2908f1be237bc35fc38d060e1afc184500f80ca01c497a91e3002a00b409e92a3057a403c0e7859d04664a7c8064e579cae395480292f521ae052c89d92cf2121396e1218005089a02541eb84e508dd090e04a840b0dba001472c8e5b0df644f41c6830706120a1484b905322a609f412191e0a12f396c72c80db200e4bd496790d9028a424a829c4db1571398e0039053012a001422683b90dba105402491e30df2398c73090dd0962052c8a08ab901b6051480592cf212d414e002809507ae414c891911f00ea10149f55053800e01940d1809507ae001437c914f00ea10148b192a5011a45248059429005a011404c90dd2862425a239c07508e540269f4847088e7113c8b192230dd2174c2e79168800f02541eb8005000e102c20884731b8a371c8209049208e08ec2e18609206a12c41e187fd1002205c410814520560114046801d0296411454d8fe5259e397699b870520a52a6e01d92a3074a397482946098b8601c497a91e3002a00b4022813d20560af424683a50fde18dc94d81cf229a088c96b85c50c6a4b9c13e827b0c120e2c10f446fa29a4aac2374473812a001c208840b07ae0014239911f223a11340338d0f21a212c41df87fd0ffe1df497f8811041a3ffc0a581452236422c1c6816d033e2a6c0ca4d0f80e24bd48f18fff002a00b406d813902ea4f72239c0071a1e11ca106c0db0419343e002809507ae343c9a28801248a1ffc40887fd102e1134804909901b64274022808d00360074991816d022a045c05b8487041e0e8c2c8859521be4594258869f1a254c8e7fb93e50296400c2a784e9090e122c08d82af201d4276002809507ae4d143fe881710024914687844d2012413c25881452836153c274848b213a1c146895099800a113404a907d87ae503a827d07d007e4dca804c7ff10224bfc3fe877d102e019497a91e3005a011482780db2011413e1069009a6e63fc2687c09507ae00149a28801248a1ffc97f80650822343c06d900500864a9497a801d21ae12c42a784e92122121c9bd4d0f812a1044002844d1a1e50d486b4d0f80e24bd48f19005002a0264a0e813888e70254003840b08e6010c97a90d9254a00740a5913d071a0514849816d022e067c0ca85270a8e155254dc547102714842aa4473812a001c2058411228a0e4403281a307ae001480380db013200ec23990d90ff60e3413f827d03da088c057877b0f02504400747fba1b2052c89e44738076026406d806500e2478c00a80450272424c0ba848d074a1fbc3f987810efe030c057822303da09ea167c127039d083604c803b018a02b4237817502ca152c0cb4007a01202541eb8005082a01240039041209a4124a01823b23c640d425883c3100a4a6c3e0883126a650dc822904f011a007410682cf08d2178c2c483ad028a414c81582af24bd0b3e82484b1078620049228005028a40ac689854f09d2343c243811724be063c17d8b7b024e32ba106d353208a0e3482484b11b8e37140028ab925ae19641064007812a402420a804907ae00140039123223e113403385b525924a6c4189437224a478c86882cf01b610ec7ff42cfa86a447a003c0952012105402480052806502c003914f089a023400e807121ba12c455c80db201605149d69096800f012404a8005011a00740388007089a454c86c82cf01b60514a0f42cf9cb639641c683d70a9e19641069151102650da106cacd04fa09fc09593ed03c6090c10682cf15350a8e2918724800f0e341eb800508e6036c9918007028a507c9a284b110024a6c922883109d2121ca1b9099022e497c0ae816d05460abc6ca900f0b12178c322827d0ff6090c806541fa00e4eb48494007a1b2507c9a285870ca2001a991c54f0009426684c843b1fe111ce1c6806507ae001499193450ffe201497f88110f82153c239865104fa088c06380c9039e0264093941f9fee10ec86f5323871a43640a2909326464eb4803532381322ae4032812b0252031497f87bb2646) (ReplayFast.packedGroup 6 0x16b40df4307807a45c403986c5060e102404a4307807a45c49f791cd033a432c110907b2382113c06d9331080a102c8d791c90fca1914804403da7660674865822120f600f48e4830700e240148d7803f091a0254209840b238246e43fd93448a97081c0df4307860e44521c1c07527490c1e0ce8277828a432a01ec5b72766088483d8065033a432c01e9167008e09dc8cb86fd22be46bc2d681bf040e409c04c803723c6445407b855c84ef088483d819d21964ecc01e9167008e16dc2ed80651e623cb493f91cf0de616248af81cd235e0af42d681bf038208140ff82a106660e0c3838306807b16dc032803d0b1a152c9468823232e07b499a88310c6e072c111838d04ed152e2db924b10664cd20e7c1b522cd0676022819d23c644520cec045033a46e403a808f080a10243c7419d808a456c8b885c31fca02541eb819b100a1f044009245011a00741c6812107721334258822120f6018c0ce93690a9602541eb8045057a0c1c18086dd055e13a48e78487024e122c08b91af02da063c20790271ffe295a0cecfe5071a073c0ce4fff81b647027f2c14b232d073e022915b22e2170c110907b00c63cc479692b5012a00741eb819b100a1f040a59197071a09f40cf827f04460dec0f1835702da073c12b821f06660af490082ab0515111e0378446844301bc7ff90cb044247247c69171200a46bc01f848d10be004c02391670b32025403783d708164f447f291b8a00b01242088090844301bc110926f235d08867ff90cb0442400e37c915e9fff01bc95a42218b5e16dc11091709fcb091c3f74dc78c864732431d18d048a4df23c7c08d00860c22362d2a5204d182602093d1036a121c43144fb8b6e4ab2223c047011911063ec82ca8613110427d8446804718dc12392eb00464dba154c5c300da08a422592ae848f170c03686370d8a072a106c24b251103264198817251d001e0038073041a0324910904883b7121c146811881930324106800700e602541eb8005011a00b40248043008a411c7f2902b01ce410c950905125ae16ec24683a50fde4a6c1de819b095e4d0481a419b80d64f3a08fc6890b0503261068007012a0f5c06490490c1240d403584b11ffe4ac482a882510021e3c92282471b8e371403985d103b64d6415e8145205601141548389023e05bc1848487022a1b7427480f50a96066c0994fff841a182481a814b20891826106800700e6182484a8fff20891b0e33292a30d8620843fa4fffa56a5082123c00525ae2ae2106c00700e602541eb80050c12102c20892a5048e036c9ec92b5011a401c802820d1fe200b497b848d0ff71ff440b83a4848f091c0028473889a29aa123c0070c1201cc95285cb012a104420583d7000a451480382470ff64ce4896847324624542123c411081645141eb82469fef197c238424780e64a94803803b0b9607641118ff721b2018c123848d22ba424a7fbc073212a44f495a9378848f0264123480f86e20e3a406c03b08e2203c406881725364f6a731c06725ee08ac9c74e5d8cba191489a4e5b850a0ad272bc4151be301248ad4d0f902e4a7254dd2090bd91fee91091528f0712cc3614609800e01cc04a80c9262908ee94d9424841b01cc95092a52019032600380732441024e90485e2800f03240039043000a18240738fe525ea40d48208095041a41242e1823b07ae12c41e18801100a20843e08783209a024c8228e5d182a4da415e812709ca0c1c59c819118211e0e04a83d7019241040028007041a41242e1823b208618240738fe525ea40d425883c3253620c432f93cc8c13032400280072086197c53943a38b9a4c3a106d04307ae102c03a8405209a411c2db865d285e4e5a064c005000e032488c80e1041a113404a83a3286a4342237c69f09410e8e07083d700e24bd423784110746448a237cfff00ce113488e803b27ba05d4970908b091a452c1d2856526410e8e0708067089a16d432e8243a8324b22064c20d00ce02541eb8005268a20143e085c30746089c0e7844d01c21ffc97f80c9024e0834033809507ae00149a288050f82170c1d18227089a03843ff92ff0486001c9ae43a3812a11bc20883d7041a00149a287fd102e001c304912b21a61e0c9ec81450296010c952908d225200740b68115022e0abc24391370b2a0e8a3c1c20d000e001404a83d70c12434c25886bf889a2ae2237c09507ae08340029345100a1f043ff92ff0b86019c22683b9000e11bc07082270192073c121812727f511be04a83d7041a00149a2929b106220143e085c300ce0ee400391310c124fec9a9912908de4f6489883b907ae001420a86bf286e10ec899446f812a083423780048d7f1ba43799139226e4974a04446f87ae11342a7846e8c134d143fe81a300ce11341c9807125ea4f649ea900102ea02649708139211a03d49a5424384860322106c007012a0f5c002820d2232447c070840b00ea10148939123254a447432e8fff08e24fa4a0a44738b22026401d81f7015e487494e420d800a02540038473041a10448a2912d044e038403281a307ae182400e801100e21fec86c865f028a153c84986bf200e05b408a8117055e121c23a9155101e165440b83a28d7f0e4404c803b0d7d1826239820d082245141c8912d044e038403281a307ae4a9480380990076182486c865f0a9e)) (q (ReplayFast.packedGroup 6 0x9248b341eb8b7a4c720ebc20b231a473401b8fdd20f6016c11580dd2282465c8b1863725361e0486f91710b96478406380970132409c0f591b901024e8c0ec82d104a6078c0eb816d009602da0ebd07b2282465c01b8fdd239a082c8c691630c6e437c8b8909503ad47862278451238246e40409234a2c745048cb9163006e3f74105918d01ba016c3b8877b0f56022c8f09027013243648f09027006e3f7490e922b87ea46ba90ed16300a645548b381f3015d47868b180371fba4344865804b22aa459c8f091af07f644728f0d0d1219616640da9295051a07b443a5163806e3f7401680330062459c86591558b42450e15581c0a23b10cc8e041eb83d64bda86fc5bd105d422e149908aa1af01fc3da4f8d8b92435a184c5bd005e035c86f420b806e3f7410590270612470407283fb1f1a29a2845c59703690c2601b8fdd0612447484543099f1a00dc7ee8bef061246bc217814f02a6432c8cb805327c60e343928bd70ea22fca184c30922ce00dc7ee820b204e00bc2cc91430ff208f494a815303da453e09f9196a2873e342fd80371fba082c813802f22d13e36184916722863e348e0514387ae00dc7ee820b204e00bc8a191cd01ca022c3b9881720a245548d750518b324a727c6c3d70612459c01b8fdd0416409c8a191cd081a101c8d791b90b3216ec8b180d720f63e348b891650fde0e9a184c0371fba082c813802f228647342d0914f20a246bc18485af0b92172c8dc917110d241ec8b287ef029e4a8c0a990cb239e465c02882af038145a601b91691fb90c262d085f70b420c248e085f520a246bc8a780371fba082c813802f2286473420391b90b76458c06b907b1f1a45c48b287ef22d34a8c0a991cf0e0a465a8b2c6372536072c0cd8223249244528b1d1cd0b7600dc7ee820b204e00bc8a1808b25521dc4228863720f63e348b88a730c56072a184d0510416117c1845051a29e16841059027239a00dc7ee9051228a47040728a6922ab100c8dc91538b76454a8a2c40d0bed41462d080550382453c8a281ff040a082c8139143239a00dc7ee85af0b92172c8dc917110d241ec8a991c1081a41449cd5153805e0394891c44b255141462fd869f20a23cc4796912300ee06048a982b90666044491483710329454e142922aa29f1684845514b8842182a8a4c28505c545162d081bf00a243628a1c0371fba017c02d91711f1a41ea88ec3f52239082e01b8fdd1e623cb48a09197029e432c1c6804b02da09f413f819501f60dec1055141806e054c7ee513d80ee4c2289dc1812229449e0c0807725a5449611192aea24707148cb911505ca0b045e5511f806e0fec7ee511d8b3e46ba88dc5bd00be037c86fc23321bb022c95e81caa1b3434486541d783ae445286bc40723e5434601b814f1fb9427601b8fdd212e42660a49114a12f00dc7ee90952127054c8cb509182864452845c3d7006e3f741f491b920a717242fb5051806e3f74155904f829e432a3bbc0371fba051c0a191970556432a153c2a70eee15a40e081bf054207fc11c833305a20752153c205054e06ea826c5d703b1412688a8a57806e05247ee41eb806e3f741f283df14ad075e0a190ca80c7018c10381bf25de15a42b582a10eee08e400d81d703d60b441994063854e018a823c3d9262d411602381bea0834ccc9645035807207cc94a502b8b560702807c26f201b4acc2f6500b89ee132a804c5a1037d3ffe9258df19066179a3b3c44d27290846020859915720a4401ec7f9047a06d201bc037231a00f48dc876722ce08440168049008a010c8d790cb204e0f6c24681f3060d2ae624693d08ecf011c10846c5808e478a01ec03d00e200dc8c68211005a01240238045008646bc8b390cb204e12340f986c503e61d9c3da91c88ecf0fcc18346c587ae0c1a108d1e30079018e10881ba807b018c8dc8075007a1b12031c76707721334031809494af47043fdc433235d018e88a84b120f6018c01b918d07ae295c8e485b5078620143e087fb26aa45c23fdc3d7222a12c483d806314ae47242da83c30ffa205c03987fb2382103c8d787e5256a432a3fdd115096241ec01b87fb2319295e88a84b120f600dc8c6841323821fee22680e115711d9e01e902704ef010c42f422189620f841e1403da22a09dc83d822100791d86023808e807b01bc01e43078b324a5490893d084430284183822123710c1e88a827720f601bc18383b909621334537430787ae00dc8c680e7238210243fd8413256a46e48d791c9219601ac258803b0b6a4cb472f4277a22a00dc8c6809901b202541eb830702ea09dc95a8063006e463403a8073237245c425885c3044e1d9c1e1427784ee4452124c5cb0b424d640ec81c1049206fa183c09507ae00dc8c680d9222a0c1c8dc84cd0962052c52b9197028a048c8658df10ec245748b84df1808a00e401d9167235e0aac3c7c5ad03810c1e0508221880a1024184419d955a04a452a403d811e011413b4037a76600f48b893ef239a01cc110907b060e46e403392f708a21ff43ff881725fe1e3c8138099006e470406d80c7044649d48e494151be246ba01bc03d22e201cc3fd91af033a432c3c79027006e088483d93ef239a0c1c8dc92f70ffa205c2468e5f27a247242c285cb1fcb104c2fb47fb8092103c048478f807a45c403992a48abb) (q (ReplayFast.packedGroup 6 0x125c81380f522e241ec01b8fdd0866470488f93452372100c3da807f21314876173883901ea45c401b8fdd0b6e0ffc99a4497a1b2014c07a917120f600dc7ee8497239216dc90e93e3239e16241ff86f3054e45642f4521d81ea45c401b8fdd092e47242db907b07ae0a9c3b8863700b64da4173883924b648748cb525b81ea45c42db90d900a60b0437e91150bd203e42c6858922ce473c159925aa43b03d48b880371fba41ec24b91c90b6e0a9c173883923ca4cd224bd07b006e3f7406b802f01ea45c424b91b90b860fa490e840d23821134954521d8b3e018c24ec5c50bed125e2cf90d900c6171402984032736125c24e85030f6a0f3403f84ca893b43642cf805308064e6c24e80630b8a02847988f2d08864ba41e6854508f147a601883f5157106be14881aea3cb16142c6858922ce473c02a820a824b16b4092509d8a9e11d207ac0f5213a47228f0c05122a918262cc860881eb41ec07a918d0cb600dc7ee80dd14e5473632d9396a277196c2f651238986488a88ec58d2069413e0f98a5e9fff022c3b98a57902e4142216c5b507d600cc099c58d02650ac63b882a5a536066a0ebd2df00c503d6031824101a5018e2168a57222a03d40319027006e3f7441c82e7054e41ec03b81d700be413c8b841d7806e3f74031902701ea20e417382a720f620c48e681d723920a948b385eb056246322f5c58d0b62191c7ff9034885b473407a81d723920a948b3858d0b624f22153c02f00b64c0a152ca57222a00dc7ee91cd054a45c402f80f500c6409c184907b085a1dc431b81d723924ea41119248854b10b452b911503ae47248e680371fba3cc4796807d0bd6191c8c682a5235e015415390928bd710b4173883901ea47340eb91c90b624e5c2f385eb235e16142c486fd00aa473c1059196885b295c88a80371fba10b402c805f00b645c483d904f830200dc7ee814f02a6432c8cb82d5245110b607a80371fba018c813802f03ae47248e6808b01ae038c83d918d056220c437c92708563295c88a91cd03ae47242d886370ed2492415e823f26d245c2152c773102e03d401b8fdd00c6409c01781d72392162c55c92a32196473c121c051056640aa105c2ad0381049602a939a81470e4c0d0805d005e20cc418883924964a6c17388230786022c09280a30ec504ce8f2808a81eb075c8e4803707fe3f72031c1d7239200dc7ee83ff03ae472407a91670b1a47342d8813300c60b9c41c93c8826700dc7ee805900ba016c88a934d20f5018e89180371fba022c0eb91c901ea459c2c6912300c646e48e685b1006e3f7410591c10c8a037c2f3907b106620c403d924b0c6e208c0da81ed051a21d48658143029a04cc88a919725b22024121420b83ae472407a91670b1a448c01b8fdd14ae445421991af209e00f6025816d267e1acc243828d007a4f420c4c38d033d03d601b8fdd01ea413a099c0371fba050c89d40f5806e3f74026806323720e6c0d282a520f601ec04d802b01f2445402e91230312022c3b8842d0c6e03d40eb91c925a6033c1058175044612b49d4813322e20af49d1420b80f6033c91182230bae082a0c4c04d0736069403d809b005603f47988f2d223a47049698189086a47a2152c04d22460ac4152918c856300dc7ee805b239a075c8e485b10c8e08ac06e808b0eea0b9c3e7883904de4e5c2f381ed235e16248b082b3239d0a967988f2d040e05b4100887505620a943bb8333222a0e1c0c18194a29f08cc9d45123806e3f740168033006a00c48b391af219610cc8e0911d239a075c8e491c10c8a29ca88ec0371fba037c074907b231a05b410392e4a12f05b407c8dc785560452031d1cd03ae47242d88063009e012c8d790cb27f2075c6e391c88487088c105d3a922e1018e01b8fdd00c247340eb91c90b62082c83d886925ee11448b887fd1006492c41c8243255203748c6806322ce163441181b50bd207b417a914e80c747340eb91c90b623cc47968207037e018c2c285ab232e17a437a91ce8487473483d8451006e3f7412191c12083037c5354243806e3f7401a87fa841700dc7ee8061239a075c8e485b1041600cc01a803122ce46bc865816d25ca10cc10391c1231a191422580e90485082e10591af223a00dc7ee8061239a075c8e485b108961f7495485850b1a03a48b3854b23191f762d8864508964102124c81710664f22105c1d72392162c8e685b1006e3f7494e80610fde205c94d88330786136c94541d7806e3f74105918d03ae092407190270136052488a82d180ee4e62124c0371fba0b448dc83e9239a0b448dc85bb006e3f74030820b231a1f748d7824922e208a415481cb23821efc1738433011600bc81342498fba46bc8e682d1237216ec01b8fdd03ae082c7988f2d00f209248b390970066448c8e0424980aa092284bc40d0866409c8c69167043607cc5cf509180a64f8a3eed1cd05a246e401b8fdd00c2075c105918d006a022c3b98771102e18dc0f591710fba41448b347dd80f200dc7ee8f311e5a092402890cb212201e47988f2d0fba0922168c0371fba0b4402e805f222a425c8b842d1a1b2075c7c691c100f600dc7ee911f05a200d492891ae85a3082c8c691cd03ae01ec01b8fdd01161dcc3b888170c6e07ac8b882d100a2014c8b39163a0a246ba168cf311e5a1ed420191af20a2) (ReplayFast.packedGroup 6 0x15ec35841c38b56070a128c255064209428b4c5232425459e33e829ca2cb0d3c909516389f2132a0eac07903a90f4e89f83d305c145562d381be8f970b5403e922882ff1ccc8eb817e846f1f2c11b51418b4e06f23e5c7a70f95447e1ad921285370c440f7829aa22b1a6439450d983a24b8a868c3b9098d426634b9098a197140c22145a58b4a4e6a84cc3590a461ca284bc07904a5424e23e84c8a0f701e40155049a46e116281ac5d30799409e35c86bd1a653f7608381689e6311f42504a57864208623f1ca5719f61384691429f8fc621e20f8c1f1053d3cbe2e993a69e5716ac0de4a5789ce17f2431c5a103791fee5fe80c117751f7e03f83ce8f6f1e243d242798b3240d2106c59f2719080603b91da83f303f401541838b86072a07dd03501c61eb2056c12b25d5027e01980e30f5a4472031c5b700be4ea43ef9368806f02b405c80630c4a00dc7ee8f2b1e5e03d48b8805f01f6459c019820d013e01ec0c1808b0ee61dc4925863704f21edc9be9027040247242db858d10464ea49b481b503f207c43efc28306ca08dc3e487de8403018c056809f041a00dc7ee80f522e2017c07d91670066060c0458773102e080420191628f6f083401b8fdd00c602b407a917100be03ec8b380330306022c3b9924b013e08043db9027206a44742cc91c9080646ba3dbc279015a027c03d937c8eef16dc2c6865d0bcd09e610680371fba018c05680f522e2017c07d91670066060c04587710c6e1dcc40b809f0402088c9d481cb2392155c201929d235d060e03180ad013e080410680371fba03ec8b3803301ea45c402f818323823e3420091c9235e09e411193a90c13295c3dc427981a6018a0c1c0ad00f6018c01b8fdd01ca03a44319026813f46e413c809f2392060c03180ad01ea45c42e1820d0c1220c499a409f80c6027c10680371fba03ec8b380330b8a10348d786090fde4a8c8b4926d239d182603180ad01ea45c42e1820d006e3f7402f91648abf00cc02f849684f346e403180ad01ea45c42e1820d006e3f7407d91670066017c8e082790306018c05680f522e2170c10680371fba03ec8b3803300be03a48c69165048a1eac13d81ed2529060e04f8063015a00dc7ee80fb22ce16642c691af239210348e0855f01d24634122818304f9157e07d916700c602b407a91710b86083401b8fdd0066017c13cc08b22ca1dc204fc09f04f2472224bc08b060b343c3b9427980c6091e2e291ff0bed027e10680ad01f6459c2c6809f00ee445412391c117de09e4976873d17e909e607d91670b1a018c05680f522e2170c10680371fba00cc41980a3102e409c94e87fa848f083432c8bee813f03ec8b3858d041a00dc7ee8033015a018c5f78305013e1eac94a81ed04d24634122827a813f00dc7ee8063015a03d48b8805f0c6e091c9d4809f04f10c161068a6884f3088c07d8063015a03d48b88263048e463404d827b04fa0d2c10f420d815a018c01b8fdd07ae08041f491b8840301ec9a140fb80c600dc7ee80fb04020f5c9a191b907d647242e2927a840343448658243239e00dc7ee8063015a03d48b88201239216242db80510de617a4419881726c246bc2d681c10556424a100c051006e3f748aa909283af1244a0940fb806e3f7403180ad01ea45c402f801100f601dc8dc911501f647241f581430eee432c0e082430b0a473c0e7c6ef0f6d03ee0568077222a00442d08777038103d603c820c815b02b484b80371fba41ec02d8497235e00d407d808b05ce20e43b8863701ea45c40eb935526d2463415e82012392162c2f486dd039e0e3418141cf815a425c01b8fdd20f6016c24b91af006a03ec04587732496436414682ab039d080607a9171006e3f7483d805b212e125c8d7803501f6022c3b8863703ae4da415e80ad0ee6492c40b90d923c208048b383050b320a340da41d7815a425c01b8fdd20f6016c24b91af006a03ec04587732496205c86c80f522e2155c2db91c923c2459c0da828d03ae0c14100c0371fba00d438292a3239d075e2ab80371fba125c8d78035212e41ec02d80fb01161dcc92580ad21b203d48b885b7239247848b3929503da16bc3b88637057a071c1118227231a09e40eb82fd0be9076e2db86fd251502b68cb81db212e00dc7ee907b00b6125c8d7803501f6022c3b9877d21b205940b69027013202b20edd097006e3f7483d805b092e46bc01a80fb01161dcc925881721b2080402891670b324f440ed81b48403425c01b8fdd20f6016c24b91af006a03ec04587732496205c86c8201028e445407c92870c12121c8b393d1056616548e74201a12e00dc7ee907b00b6125c8d7803501f6022c3b886370ee6205c86c80f522e204643598487222a157c9e840fba0f600dc7ee80dd231a03ec0c1c38d212503ee83d80371fba035c81390d901ba4634100816d00963cc479681952282465c07d90490d66060c9cf5097806e3f7424b922a8f8702640e380c3025a1d8a118c58d006616dc02d87730ee2492c31b8823036a21249d4936905060cf41168231010e1f0c0fe4497892e409c83d80371fba10cc8e080df223e426424b902721b2014c01b8fdd20f6016c045814902a600cc88a9197212e459a84cc0f522e200dc7ee907b00b61dc41738637107242648e485b707fe48749b491e524b6465a84cc7712536))))) (q (q (q (ReplayFast.packedGroup 6 0xabc72349019c0a20246f5487f82c20574028811690cb07346a68d6710ca16cc2db8d870782357a432c03b0b1605840ae85e922be20cc6aa881724964f449518279090e360c6ae82af00a204720e6c58b02c205740e685e922be20cc40b924b02a635346aa803b04f24f449518d5d090e360c02882b3023907360e68765906644ea0e6c5b70b6a05840b1881724961f940a98d4d1ade357c6aa8279034e3574028839b0055072630292be814b029418d815d0646057c1c78194814b2a24752830702c2057c0528139026e0af416a82d91cde3ad40e4934123d21ba40e6933500be20cc6b18817266107262868507098e0e6c75a86e90b6e12b40b0816302be4d2c01581a51c9e16340e6886500ca1f046e69351039102960b081631c564ce43b28399014a00ac0d38e6e8ecb4cdc0e7c16102ba13fc2868117285a0452052ce2b00d22a2475285b7060e4ce49a58d9b065a058418d81630732495401582171c9e00e42c6932f1d6a02940a481451ac637dc202925d1d3a073c75840a580d2068c0ae815f10fe23544b08901014a048c0938764a6970fcc1fc93499d3210c4750534187fe0fcc6b180491d314cbe374932ea67338ac9998045266f05146fb5333a66638aa99ac5b30dd217a2999c1491ac54cc602480451d321f946fb51e98b16163474c80551c9d2a26288816109fe058c54491e900560e6421f816302c22a248f4802b1fca0c1c2cd85f70bea104c6b1932302a63a52991c39b1d3a0e6474c850709fe143438287031d62128475a84c7091612bc4fe53218d2e1ca28f4cd9b034a0c6c196821702ba248446480a911113f960b08163272530be1fa87730ee2205c94d936125963ac437f8eb495134c8c183859b0a2213fc54485c5185e358c7f2843e985f2a242e283070b36005c00c86050b064c8c74c8d9b07ea4a6491a8e9d185e053c8f48df6985f01841fa87730ee2205c94d936126763ac43338eb495134c8c74c8d9b1512358c6178ea1263a03941fa802d02be014472790510ff21de404581530292017c74a8e2b0f9639ba617d3231d322a246b183f5005a366c61780511c9e166418291e982c2141c286815f054e37340a981491f1a3a54715932924520b642634c2fa6422a269918e99060e166c6cd832d063613fc2868047008a085c6fb84a3091a47a42098a8915ef172c2fb4a899d5a0cb40ae83231cde093c9158dcd046630bc57b80a9151147a69919298a3cb057c09c4307a3ca0c1c8f48e99264701246b1805326394c866b1931d829e37da959c14d1d290c1e8f2851109fe0c1c9598444a62b481c6ef530980a21842981c6111af54ace0248d7b00a618460a78e10860f479428884ff25660c1c8f2861103ee00b48f492cf03661ebc3bf92df240e354296fc09901b202ba8f4c51109fe0e8422246118a2213fc9598d4c860f18448f2802d25be47a46d285cf262a36ac3298587263a476c6c993092606492c921883307ae10042f68da309c60c1a98ec051029e363298ad2df23d236948f2802d02c2058c91a8da90cae03a498492551b4616441f8929d261f1fcc408909ca6134b7c6d480e90cae4794016815d02be476c6c9859326061ebc3e793b904e547a696f91e5240e362c1f4802d01ba01840458773102e492c8f48d930b264c0a8f4c16102c649540288da31b1a16448f45303a3b64a546c95301a40e3772422cdd7108a39e297ac3e907f63bba61fc37f187d4b7e0fb831b065a087432a8ba6a5b3058c0af8845849603523fbc8450fee4a72967d2cf00aa01246ae52cf9ad6011c72a4611865a0c8c30892afa40e094a956c2d525f949b60b0815f029a050c7298e2515070b5409b4611a4da184418d832d043a479495791db02c6057c9678b988c234ab496c831b065a08748f2926d255e19048ed816302be06cc3d787cf25ae18440658d508c234ab418d832d043a479493692af0c02476c320859303661ebc42187cf0c22038c13980e323b60c6c196821d0e762a0a956c31b065a08748f2926d255e476c18d832d043a058c0af92ad17314b6627f85112566479296bc22b01b209ba967c22b01963712957d1db0a2213fc9578d7f2567012422252af9b66038c52f52ad845603546c551dba55a476c6d752ad83e607dc7325271a4e208ac1138e88a4e3144428384ff0a1a37241148de0a457058c0af80d4a3cb0c6c196821d0a22058427f816323ca3aa46cd926d1c9e07ec9158444a4db14440b084ff02c64954222523782c2058c93651e5a3ca49c491b5289889a475a938c1f702c605840fa8d9324aa496a937d2bd011549b60df81a50ade00aa91bd23724b713fc2888444a46f0c6c196821d02c2058c915c399124200aa90ed2070499479618d832d043a05840b18daf23ca00ac0d28e6503e624828f2c31b065a08748f28e851b5e058c0af839907363b7c77b803b0b8601b49158e6503e6166494a921d0f5548ae2b781bea43b18dc9aa81cb26a2377a8f2c51102c213fc0b181a700560e6422251db83ea364a8ebd2071b15473e09481788fdb14a41aa87eca3930ab40de46078e3a181c28951c182261a7c25341c38566070a8dcc399073a10f2351c6910d46160a8d7c41f082e172491140b18b5242449cd80b102e5465e2848503099546361a180a902d545c62958697223f0d6c39443218a62447a12ac5a30c46) (ReplayFast.packedGroup 6 0x31ea926c1bd036e141c2869251265e20241e084cb235e493299cc3f507f63b62997c1b706360c8c1c784ff0a0e15540ae815f03314af60a98eb8a55f054c6fd523f8f9e0dfc13950dfa4aa10fa827c4ff087d31ee2cd83290a1a181410785830e0a1c0c3394c3181164af40f54bb780a638225d6ce09029a3b020dec1b70a2213fc0de843e95c31a2439447b9829e37ca13cc2790f67484482841bda4a206dc0e680a5065a058418d81631b5635dc7828e8101c606f476d92550937085c8278e60837b017c071802f07e2022c3b98771102e18dc94e8557105e072c9978ddc836f073405281bd036e36ac78c8d77005e038c24d8ae10f663a0402f81eb0f721efc92582e701160f5c91f8ddd175a3f9402980511db609e473047b3873605840b181a70bae00ac02980511db6398413c87b305ce4c045d6d3bb054d2b860e681b71aee2a260a78e0c893707340db81bd065a0c8c77992af09351b0e9568e3e893707340db8d77037a3c640528dab02c6057c1f4890101aa37720dbc1bd014a0c1c196831b0b36126c10b81b71a9a2a249a58d6f1afe16ec0b1816124aa35ac01d832d06360c8c2fb85f507ae24046a8922b049e4d6415e86c31b0e20dc38186cf1ab20e3c6b384b10c960dfc66c46c38bea1b742fb83d7095e1b0c6c18c650486359c0a88d54951335fc0b1816124aa0cb419185cb0b92171c7f28d5f049e01441148d551b0e35bc6b5850709fe143426384a3091a12bc63d41b7a67202949038a89065a06f4191825302c6058418d849b042e49548b685110a0e13fc28681b70b5e172c2e4927126a630c45df8bbb176a189c6f041b7a67202949038a89065a06f4191825302c6058418d849b042e49548b681a5060e166c0ae84ff0a1a4d2c0ec9271269a00ac0db805109464d4c02f8ae1175a022c5db8771021a18dc70b90df1b7d4d4e6cb8e891cf224046e4534da4e224a29a5c4070bed4ce60b1816106360cb424d821724aa0c1c2cd83d720a624fa93ac24f245545b601780351b45126e0de83070862126c90380a515120cb4191825314c249d49384c658e0a17d261fc64b18d530c602d882f0f7e0b9c91a893f0115126e0de8d7f1a9a029419683230936357c12785bd2456354404c80d900ca4b4422892351add126e05281bd060e166c6a6849b0c4615cc1968323240e218e12981d8893735ac6bf859b065a0c8c27f850d0936218c6af824f045230c48e491e11b0635542548491176d30c62cd88631abe08a46b3831b06460e3c325837f18c9218e18d83290b9617d4431923726b21a6402882fb0571126e6bf8c311aba45b40f9849b1ace0c6c191838f0c9630fa24dc5070a1a0f0424d8d871ab2132c2598ba2986335740f98d7f065a0c8c6af824f0452192c618516d9aba16bc2e585c91abe35bc114806d04f218e631c81ca837b0c1c3028bd9037924fe1f483f51da91a8e019802f1b2506f6183893f086207340528dab1aee3b6c01780e3037a398413c85990f660b9c35180fb054e017c6ee92d91d011a8e1eb83df26863bca0decd770b4e4ce40de85af0b9e17448b68e8101161dc490386a2837b18142d381bd0c451a8e31b882f1bb906f60d2831b09fe48dc0de80190d461ca249fc307039a0294196831b042e24fc9a58dab0c0a169c99c80e3005e48149a65351926e160a9a6c6051e3e4a9c99b8ef2a54f018495392caa6974c141834bd98b8a18c249fc0a5039a0c1c18d832d042e169c0b1816124aa069419184ff0a1a35ac6bb85c5246a24fc0158051036e355425185f5091a4d2c381838f1ace0dfc5ec534b9ade0574283850d1b0e131c2578c9b020e2c7249fd23502c6058492a893ea68304e4171493f9ade17142d385070a1a17d49a08d87098e12bc49f53419ad613fc28686ff0942360c49ec48b12794ce60b1816124aa0f5c9a19339093a35da99cc3d726720f7c24e8ef2a6730f5c24e8eda839b0c1c0e69339268210c41eb9343268f0ffc6b783dd1ad54d060e683ff07f235ca99cc1cd07fe4ce40e683d7014a35346bf8d5d0c8e07cc88e87af0f9e4b5c6a8923f07ce35ba99cc1cd02c2058c92a83ff07e635aa91fc32d0646058c0af80d5247e47ca99bc5cf0c614cc62188da2a65f088c915513ba40e3712731ced5085a3952729c0e901c636a26e8cd931b4a10b6030842c951303740718d8a950701b4436490181320364432c4511cc51d962e886308bd70ec401541cd814a05840b181cd0eca35346b592551aba44742f5924b1afe20cc37c816302c249546ae858d0bda4bb432e8d6f10ca35ca3b2c0a50df21d946d1913b01c600bc41c82e70116054c0a4806100be3ae47198ed5101239d23b2c0a5060e05840ae816324aa1d946c9858d00662404419924b036a0a340a4814f1b22363402986b29203058c0b092551b2616342f6927925da19746d98da51b52219620093428ecb219488e924b0ec92196071816302c2495443282e7107217b432e843100092196017816102be022c0a9814900be394c7128a831c99073605286f903991f2e03083c2839b073417388392275073643281cd0f96205c3b247cb806a162c0b187e527a24a8c24387cb1b3e0a9c0a48dd1273238ba3e5c90101c6022c3e5805f02ba3a349a38df28f971f2c480c15d1b1a4d1c6db47cb82ba057c071808b0292018448087cb0232)) (q (ReplayFast.packedGroup 6 0x89c5d68d591a9a004418d8b490d7e2e645d08216975b35646af83230652359c16f82c1175d2e868f081451aa92d266b180a5078a35bc0408d5f044e0c8c05c832d049a353418d821d1af607dc5cc4af98c8e35fc540c5cf25cd1dee0fb865304dd1afe0f68af8878b0ee405380a50a0e14341e28d5f00fa356426484b10ef61afc6b9477b814a0f146af807d1ab2141c28683b909921dec5404ae18b3617da540c4b11a9a358c053832d063608746bd81f715011dee052807d1a9a358c02c801115c21dec57cc1f322aa35723bdcd5909621dea570c0a500fa35642588d4d1ac601640f6877b886235ac01d83db25be1dec3bf929b0fe64fc41e147b388a231ca1e2c0b9014a0714191832d049a358c2e18d4d0132029c02c92d108a2034c6bf40a7814e0f143d980d901ba35323d9c3c5014a1ecc6a68d8b00ee2a260a48d9094fb05840ae80310d46371c6c647b3878a029c052805901c6354403d807900ee35bc6af8d590b8612c453e88050f821eca53ecd5f0b860cb4191815f07860f5c1f383db01a235dc6b5824f0b3e12723d9c15f0396126e11180d0878b029c052807100ea01bc24d83c51b4a03646eb449b9b2203646e043c582ba057c0ca8323063612c41c780a50a0e05740af819700e6004427f855509360f140a28df2878b0294008815d02be06540cb84ff0a0e155424d80a700de01c4286807509920c8c1968073049a0f140a28dbe8937073c2078094878b05840ae815f01b2089c5a48145024e363463082f90229029e0528059065a057428383230a1a057c6cd849b1b9a035c6b1807100e601d47158e6f049a3a7426481a30b8612c40538b49017e2dea053c393013202f405d83c515f21ff409180a70ec5126e0378077266506de0a48e2a814b0c1c0e68431014906be09380a91b2103560d783f301a906be76a83e71db503561ed8ef2814b0c6c19680d50936011c10b81af014a29f4022802d036e3634700911d07e61eca0dbc50d09fe0114251858d008e00b40ae8a89036e1f9424687f915d608f408381b4951305745d0810915bd29f60228047010a057427f850d259e364c6f784a3091a2e8457580a914d9126e04680d4835f126c53e8dab014a0cb418d81a5002e085c73081f3035d126e53e8dab014a481c6ee80d914fa36ac06a80a5065a058418d8163111600ac023849a94fb073406a80a5060e0cb418d83230b36104c2fb85c50b963f9412780472456085c9388bbb177e2ed45cc86271b6607cc73449699daa112c77141b7836e368a491c5110a0e13fc2868da503e64f7a412cddd044e3a022f5ce4d044e371213cc16102c60e64024802a839b141c0ae84ff02be15540cb41bd865a0c8c93a41b783e639520d7c16102c62484491802a81ab0294196832302c6057c0db81bd0bd635cc7778e5314fa3c2c0d7824f1cfa03541148ddb08a22a1a0d7c1b70bd635cc0de8969014a394c6d481cd04f20cb418d8825042e00140f98eef034e0584283850d02c6248c01581af212a0f042688e3b1e2212dc5d141af800a3bbc0308ec125ea07cc04580fb0ee616649258ed9035e2eda412c0a5036e07340de82790bd635cc7778e5312d2172c53e8f0b0b7601840b0816324aa3b649ac83df01161dc494d87cb095a20945448837033638ea544c16106460ca40af9340904b42541e08e3b104a3c4253ec3070c0a02940e681b7037a09e42e28635065a0c8c90e8307014a07340db81bd04f217ac6b98e53065a0c6c5448217111629f2544c6050b36188c570929894fb1714928816302c2069c0158d7300a22eb24b4c16102c61a8c92a916c8bd706dc288816109fe058c2f5896921be35724b4c5eb06360cb40d682171a9a02940f980e7037a35bc4b48d7f089629f24b4c31b065a06b410b8d4d014a07cc18381cd036e06f413c859b02c2058c2e29299073217dc1d88969005517ae0db81bd25ea02940db8e53039a06f413c85eb1b4a01840b081631512364c92a916d1b46022c3b98817253a155c94492a895130184183859b014a0cb418d81ad0066085c04587730ee21dd440b929b102241446d192371b6618143118ae11b2e4d148eb45eb836e2a24827831b065a06b410b85ea92d3197c4b445eb82c2058c4908923173e17ac94c504f814a06dc0e681bd04f20c1c288832d0636141c27f850d209e085c9ef8061005e394c2cd9153011639a43b88605253644ea827c16302c2495428881b7209d48de326844b08e12a265448771253602940f981ed036e0c1c0e681bd04f2166c91b9153265e39a4302913b8c464a645708e4d268a44ea570c3990b8a058418d84ff02c6069c95f802b07622b842f9532f8a22058427f816321bd49369038de0a46f07cc288816109fe058c86f8e58951302940f981ed036e07340de82791512018402f805d1cf2396471b9237212a014475e814d1c092a26052802f036e394c04543f19cd23b348f08e1684f314440b084ff02c636ac13c81f321be398213ccdab1aee3c147798e5300c20f94017808b0ee61df496f9300837b07340de924d1aee09e40b181610736069c0158053151109e605281cd036e49347828d771b56058c0b0839b037a069c015802d1db609e473080511c1a0fc40b181610736069c015802d1b563c1413c8e6100a23834404814d1d890fc60a18e3e84f30fc413c5251834e) (ReplayFast.packedGroup 6 0x377c08281ef1d5201cc6bd80dd006a01640458771253601f40cd8e42849307bc0828039049235ec01a82cf1d523a146bd82791ded0b3e0f78ea91d0a09246bd810500720cb4191807b1bbe093411380dd150909e602c85c30292390c03b8ddf01ba49bc41742499d0a07bc754810500720cb428383230a1a01bc03a80711bbe093477b8e430992089c2588c6883df057c082803900b2141c28681ef1af60906037807300ea01c46ef8e851dee390c26485c30962066c5568b71100a02ec3e082ce83df07bc10fc1531d9107be0af815d2625041608283f51af5041601c807507b63bda01cc21f24b604146bd8039011d041698a816302c20e6401c802b034e3a1410f8daf03de3c5419683230172035c45083eb1dee4d0c79182570466223a01cc21f1b5e058c0b092551cca07bc78a815d0092014c6bd8e11076a481c6ef83ff00b6035c04c803903420a9c44f8a4b15561dcc0828762843f07bc78a81c71e1210cc76f821f1dee4d0c7918241005a010c0258d7b1c220fdc72f85b1038e3c242198edf0b160922120c1ef1e2a071c784821f1dee4d0c79185b1073610cc76f858b02c205740b18fe5016e4b4401591f303da3a140d28ddf1cca019411980410c71087e0f78f15038e3c242198edf0b1605740b1821f048209e405b81ed040e3994451c0410c6741443fc823d252909e6021804b260509060e38f0907ba10cc76f421f83de3c540e38f0908663b7c1ee81c71e1210cc76f8ea903de3c5410f86331af5087e2c58035253a00d403087f90ef2022c06e931483df071c78481ef246a3bdc9038ddf08a2091c79141ef838e3c240f78d7b246a3bdc10f82410149087e0e38f0903de35ec91a8ef7240e087c120c4331dbe0f7c5f3421f8a220cb40b0831b064613fc0b1844524aa167c8a2821f0b8a172c12b827a83df144427f8633200a11120e3c1ef012a071a0f7d1251bbe07bc77b844d0a0e071c967850d048209e40388e4308eb13242588bf884830f5c8928ddf03de3bdc2268067038e4b3c2088f150b6a4b2440287c102be069c45189051d0a02ec0e541efa59e4a246d7804f038e101403a8fe52485071e6bd83fb259e0e649448daf009e071c9688e851af644946ef805b01be410473280331a92055c045911b04623c8c78a85cf0419071e0e391251bbe35ec06f90411cca00cc77b844d07ca07bc76492a90b76170c2df8f231d0a3cb412087f083df35ec77b83e5224a377c22681c701be41047328033255216ec2e18f23246e3a120e3cd7b07f64a246d792cf009e057419690411cca3aa48928ddf00b6037c01983991a92055c191808b0ee61dc43ba924b0c6e1f3c4088ff71dee197c23a92d11d0a09349d59355044e3c542ab81c704e209bc20181b505060ce41af81ef15ea021c28b879302d54b460b08163034e02040154ff7a08239940198ea9224a377c06f805b01161dd4408844d1fed4b3e22f84ff0a2210f295bc59900821eb63d69294a24b117c28884ff224a4b3c21e46398c724a52892d20700f23a1495b8ea902be449412280d0a24b3bdc2e1806d240e01bc6bd83e502be3c8c225912501a14b3e9448daf009e0e6495b8ea902c2058c0af807b019600ac7f282451e46083478a8645128d4ade82092891b5e117c196831b04b20864288815d09fe058c05b804f0879410622f851102c213fc0b192d1251236bc026815d02c6410472192cf269541069998ef720823a149448daf065a0c8c9978ddf089a4d04754824d01c24ada9a0c04d02ba058c9a0534b9d524d0610380b6a65f01bc99752cfa6663bdc96790411d0a01dc98b8ddea66701fc7218075265f05246bd52cfa59e4cbc03a83e11ded4cbe9448daf009a06940b0816324aa00ac1cd8edf07b23bda820d32f00f201cc0408ddf1af63bdc2269040a65f058c22f84ff0a220584968d25508794b3e1fd8d7aa543017c045528988be144427f80a1088549d60a48e42a46f4a8403e81471c85158e84a85cb0a0e14340408562a457202404085d70ac70f042659222825b068c3c086370396071c0618563025a003a099c3fd0b6e04ca8ebc54302f944ee2c385e6a23b3a8478581eb1cf9437e0a48e44a09f3a842258e9ca09b04c435e8e4a9e233a941f58e9c9ca735346e8c44f089a3bea6e3c0812099368e3f483809a9b144428384ff0a1a376c6f0844b1bad1d9e1f1876698c305740af8194976f141c27f8554975b057c5288511065a141c19184ff0a1a094c5358a61018237346ed8de124e2112c0408dd6974305740af8196959b37446d546bf87ca454a1e2c0a50022358c1e28d5100f21afc18d832d159a08746bd8d4d03ee01ec6b78d5f00ee35640af8b2f201235740d987ab0c6e049c9754acd9ac62b345d0864b1afd2e8635f80a5078a35440538ba100ee356403c8d5f06460ca46b382df058229925d0c01f0042171463d4acd814a0f146a880771ab201ec6b780a70a0e143426484b115991e36114878d03d51dee2cd849c8d7f02941e28d51014e353435f822315f11afe6a88d631aee01e46af805900f635bc2e181cb0f761f3c3bd8d7b00221afc5a4c65b04dd2be60af80d0878b35346b180a7014a0044196832301720f146b780811abe09341138b491aee4eac3dd87cf0ef635ec35f8af904dd2d266b180a5078a35bc040807f064602e4196824d1abe))) (q (q (ReplayFast.packedGroup 6 0xbc04587710c6e4a6c0f78e2709364ea204fcef31b563a0471f802f0b86209c0458f1f0ee209040e340839b5636446cb8dbb07d6209a007c309014a01640538039001e020c7798e9d1bae369404c812f054e1dc431b8781275639e404f80c7044608ac77d85d125cd027e6eb8e9d1b4a00e409782a70ee218dc9d58e790eea1f3c2d380a50022029c3d9809e825f0ff40978eee813f36946eb80391df63744777809f025f0fdc2188ed4813f191c11580390b4e0a9c3ba87cf025e09ba041c00f0612029402c8011014e027c1f585b5010601f40e8802f01164aa43b8877525361f3c401819b1b81200e052807d0072169c00880a708a207bc7158e450f6718142e88635044606fc0f68b4883df16d40cd41d18b6a0fac6c58d91056236443d981471b3d020e2da83eb014a016401c832d06460934041802f1b36362c6cb884910d21efc6d988030c0a0f0c0e384af1b75020e04280a5010616d41f58059014e057c04587710c6e4a6c1e184ad03a207bc6e441d187d616d40528059014e022c3b8929b078612b431b8323065a0934042808302be074473781efa4ee4baa0e8c3eb2756034c9a941cd8b164a7204fcddd1b560294053800f007200441f480590b4e027c097c1ed037d027e04c802f01161dcc3be80ae801f0c240528059014e0cb4191815f25861a8c417808b0ee61dc4925929b10fe0e4c0e68223049a074403e800f1d4a39846d58ddd1c7e068407d81f301321d8c2ab8b2f025e0f0a007c393014e029402c86a301161dc43c0929b0b6a0f0c04f8dc51b26389404c80c3025e04c4496800e813f029c052805901161dc494d85b507860e4c3c087730342027c6e68d9b1c5602643b1812f0185027e2c6842d0072027c32e81ef266236a243fcef31d3a248c4118e58905f0fa41ff8ef28ff7371497b8e68860b3c4474e8dcd1d4a3ab42d8825d88a24aa20e6c309039a1a8c0528059014e00e4218825d1e223a9474c808b0b160c1212ec309039a00e421880a714c24b0c0528059014e057c12e8acd174e2cf40f987fb1b89097612e865b1de6398476d83df256d1fc62de81eb039608cc6e647c19d023a249e18e74825b376c71d8da91cfa1ecc0178099044e04b23d9c08b054e29f2184c0a500f6029c3e08ea506121ecc5d643099b36029403d8dcd010239bc02c80390fe20c243d98eac8fe30fdc2188e988f830294191807b065a020412680a70f6649c453047b38646029403d832d0102093454080388bff39f41138dda8ac74d4c7374307809a0c1a268c32d06461fc484b83c0896f141c3e08ead212a38ac0d085cb034e166c194850d1d6a158c3d985b90e5e3a742688eb10ce60e4c25b86650b2e1b7c2ff47c18b96069c107932318f517fe9798a250bfe160a3d9c5cb0b36319231cc4af0e5e4e02308c055014515fe6958d0b0c4e348a2b7c64519cd157e2e58ae0860f169c10a81be8567141c196832304ae14342648dc11c4e38dc7228e4b095e08cc3d9427982c2058c2be857f0055087e28381210a1a1344191832d049a3a846e68e9d1cde3ab475a8dd1046612dc63941c78b9a18d2051c20922a900e601c81c71e1209e46bd84091dee104c78a85b501463b7c10f8e650b320f5c0b0815f05661fbc40b929b1066066c99a92ed1c863cb437e80711d920b6409b42b3807209e46bd80a31dbe087c732859900820f5c0b0815d27a22ae42438e11008a045a13cd275007209e40518ef71dbe087c732859900820f5c159855f254e3a1441b8f2c85670acc6ef82cf80ee481a159c0d71b5e028c76f821f1cca1664020803907ae00f4308427981463b7c10f8e650b32010401c83d702ba057c0a78e110292054c7218ec9032a01fc01e838d060d09261eb808a843f087c02393091af5087e01c81c71e12092478a84131af609e48f0821e84f300e41248f15038e3c2420993028493028c27f850d04f2128443f81c71e1200e41248d7b04f23c9c37980a31dbe122c28684ff0942102477b85b50b1606941eb816106360ca40b1815f1c2200fc55c87ef2536066c7218071005615bc50681c105720bec09b4279849235ec93f8ec904f20544708427982c205741598114849306940b0816304923bdc1cd802b00fe49d2105c5ab0415092601c80850bb6028c1dc841a8483088c13c41ef80c2041601a84968147071c7848249038e3c2401c840f1af618440518e6500aa071c7848039081e35ec0b0815d02a604541558ec8814704147088053038e3c2401c840f1af600bc0828e11081a3c542c684011dee16d41eb815d03de3c9c42788330146492c721904b036907be0828e1102c2057424f8116820b071c7848039081e053c6bd4039820a00e40f78e4300e201fc12041ef829207ba124c4331b5d090677b83e91af5041601c824900f2377c1208d7b020a3b7c0e38f09086636bc06b8a68849309046bd80390492377c03b927484933a141208d7b02be041476f803900b2071c78482491c8601fc77b85c3086636bc01780d7054e4aa452a8771018209e631b81ca84930924742412d825a1dc2124c2411af6041476f803900b2071c784815f086636bc01780d7054e02643b88aa9025909060af803900b2141c286824083df02546bd4105807209240398d7b006a07bc75480791bbe0374082805901161dcc40b93f1007209240408ef700f2) (ReplayFast.packedGroup 6 0x29402587b8801f17242038ae0800300041ff8001001e00e421d83f51db50006000812f1d02017c0078ea50072018c1838e6083af0694026802a825f00040078ea502be04bc1cd92d10102012c70681dd029a075c762805d0d85077606e930083af00040078ea507ee3b6c097839b25a2013473081058b320412097c03902ba058c779812f1cc2085402680b6825f0184031c3f71db6166401a8039092e03a421b8f048003003c01c8063000200d40e140c9829e3802000c00f00c609040318001001e00e409780c900b201ec21b8ea103ba39f2064c12f0002075c06441dd9bb60374937884883af00e41968323243a2a02064c12f0b160e84031800f01923a840e8c4370071032690392710192016c0e880dd011507463b882e70c6e20e49d487c081933724064805f10d904ce0a78132838f03746ed41339bee03746df412f801e00041cd92d10096018c01c814f086e3822064c5110a0e13fc286924c80c7000400780c9025e0044027804b009a018c09981d10cba075c96c81ef0b16071c9e193970bda39a470b85b30dba053479a8ecd05ae077411187e50fe61fe43e7823d04e2491c0da41c78022057c4198839102e492c17393d1011601740e38deb255a4aba0e3c1c724d907be0af8e551c02163477185b10bce20cc925928d02863ae49568e3283af1974008804f02660134025839b0072075c72a8e011baa163402d808b0ee60b9c9258839036a179c14b85b30b623b9c77581ef1dc5075e32e80110266013402581d702be1fe440b87791066022c9cb805b00ba16cc6e08de705ba4bf20ebc58b0cba4f440eb883309c617b20ebc58b27a2492c0eb883905ce022c02d8dc5038e36fa0ebd24b0b164f442438039272e17b42d986dd03ae37bc71081b5051a19ec70e85a30db1075e9cb85b32786492c2c593d1073600e40eb81c71cd239b473581ef8c0a199c2d192be83a3003c064812f0022013c099804d0096393c74c91e91bee055c6e6805b01161dcc40b924b27a2071e08581b482af057c969413382be03a406f92d31b99018e097801100c603a406f923c80c7003c097804b0192018c045805f0f71018e007812f009a012c02780170192000405082e71072071c099805f00c504ce17388390ee6205c1cd80391cde39d43e08df30cba18142e781d7272e3a342d985a31d22199c2c140638b1a1dcc92581b510460cf417388390ee218dc0ab877702664ea46a3864503c208c403141c79caa393c726858b0cba16dc2f3412f819200041cd800f007205840b192d1087607440e382a701161dcc3b888170c6e07bc9478e551cea0694424802b00f604ba153c16102c6016402f802b034a39320e3c00f01920744000839b25a20a9c0e341d1807205740b180e9016e074490881ee838f071c04542a7807210ec3b982e7102e20e40f7928f0eee39d20e3c16102c60164444802a8193003c01c8035006610ec1838e548003003c01c815d02c6000406481c7005a00d412080e90cba10ec1824241838600e20e3c085007205740b182a7048210dc05b830903da08543fc81c703090c260e681c284830a9c07483090ee6022c02c824086131974074881707ee4a3c18443f7887600e2184c03902ba058c182ce630563085405b42a780720044027804b009a0a9c40b81cd1daa070c72a80e90cba10b2153c24102c2057c3b987fd0116037415385b5078612b490381391b7e050c6e042a7a40e375a120c16302be018402f805b1089032601c8e9d00c20324063808b0ee6205c0f7c43708763a849478e9883a300e40f682151046393a064c0610072031c01c815d02c6032421b80b708763a840f682151d324a3c72787f9038f08f441140c9809e3a648f485b5007210dc94e8ea10fde032494d939708d24b22000c00f010a00e400081c71d5a10dc21d904f1d4210642b741c7807203a40e384371e15071e01c81c3013f00d49e180838b16343c4194001801e05840ae815f0106027c00081c71df607449e1858b106620e440b82e727a2022c243805900ba38dc09b82d51d7a053499e8e0483a3074401c41c7807201842da92a901161dcc1738817107207bc0e681c683df00e422593c3038710dc21d8ed88003069c01c816102c600040168003006a00c40e3864703a22194097807900560e647318e01042a070c77384370b121f7476c41d188763b520e3c43b1dc504be21d8dd4813f020c0078039013e031c182409f80f2481a041c32d0646093c041805f013e3a74756886915f23732063c03508763a6204fc083065a0c8c127800f007210dc04f8efb0a22141c27f850d02be3c2c98b80d11bc1027e2db805f007208a432381eb10da1eec2ac858b108e18bc21b843b12d23b62041c00f007239bc73c8e890c8e10b41838e4c801f029405380590612003c03c8077013e20bc06380831b2e39e4713802f0b6a0ac40454083814a003c03c809f061220bc0638077025e45b401780311b3636946c880831b66363454181470b12367c92e8db6825f029403b8059014e022c3b88637275204bc11481b6825f029403b90de818f029402c80a71d4a36ac7408f19005e30c204fc309105e003c01c8605014a01dc03c830900b2029c04f80c71b4a39e471b802f01161dc431b93a925f2088c0e38f00818f029c05280590612003c03c80770072181404f8a8902be)) (q (ReplayFast.packedGroup 6 0x58c0ae80b70c3607b407b843700b201d4039806f01aa06dc02d8062838700e40de816302ba02dc30f85f6837b004402180a4830b3b5476c8e75262e3752031ce4f1d320104031412d80da21a2091c5ff1d4104161bf89c68187029c530405b818600e40ae8163016e085402d40c38a22141c27f850d1d123b8c7858efb208e378202dd271065a0c8c127805b019203ec06187ab0c6e07ac88e80e11b9103ee76c80e11ba9032600280e11b89030e0208599252902b674e806d1d5a057c03780711b9a1fc4715845104661efca008b46807b05840b18927125200aa000c039007a000449f843125e9016e0af80d1150e394c6a684511ddd003e21b80a68003003c0008039065a0c8c1cd92d100b60294053807b049a06145d68001007a016c052807f007210c42cd85c907ae17cc283850d015a1c0c26583cc815b0fd495e409980f6481a02dc03d007210ec0e89338807b00f4007803900020cb40b0832302c6016c064809907364b442038f8d049a2a04938897918d600ac02c807f086e0c8c196824d24e225dc4bd80a701161dcc3b886370f02192c288850709fe14346d98e891bc21f0c72240998072000402d80c9015a00f40e880a5014e016404587710c6e026403c8e7903d64c1477d4099815a00e4000805b08623b540e88da5007a032405380a500b2022c3b987710f0218dc1c8832d0646375c98280991df6094c3f8822b1cf2030c03e89251c6e048c3b1405b815a00f401c815f01f604b477780e9060e39641fb8ed5020a016402d92d31bad06de1968323252104b607d81b702ae0e6c00792d1025a017c02d8dc8825b0c8c1cd800f25a20cb4126803d02c605840db802b034a09e407d8001007210ec2e48635025906de07d8001007210ec1cd800f25a200f4196832300b201ec1268185060e04b20c2c5c925cd04b60db8185025a3b6488e803524dd061673481051dc504b6326812d03d61eec3df881105ce11c4045844f006a3752096ce4d020a39d207dc00f007a02b405280a701f601640108eef25a201fc03d8e3b025a051c76040fb814a0084053803d001e00e4000832d0646061407d85c925a201ec1268a8525ce49c207dc0a500b2029c056803d000200e46d29305005e022c3b887750c6e204407d4185a532029402c80a7015a00f400084031b4a00bc04587751022197c84e40fb80b23bec32681eb08e239e403c8e52815b0004056802f006203ec3518d8d23c2054c6cf40fb807202b4019803501f610ec72a40fb8072003c07bc15d02c60ac2064c431086e45b2056c039015a10dc07b80ad00c20ee401e803901920c1c07d81b701161dc494d87fb030a353472992f71e150616030808b0ee6205c01c92a90b7610ec8288ee281f7057c03c92d281930cb4191815f049e034409983b9036e4aa46a68e53019239f207bc0ad007a00e4000859b0c0a171407b8623086e10ec0f6821501f600e421d84370b8a181403086350446061412581b7256e3b642398dd4836f03a40e34185807210ec21b8061030a03a473e81c30c12060a0c2c06101164adc3b88e750c6e060a07dc061010a061472a80e901161dcc3b888170c6e4a742ab92a9089a18d46e282230496060c72640f7807202b4007815d02c6188405b40c780424b32056c03900024c1403080a701161dc431b8773014a0e4c01e80010a22141c27f850d015a031c03e81b70aae15942dd8db31bc2391407d80990ec603dc0a383f0836f0184045877125364aa41e181b7096239120dbc45109623702056c061014e022c3b8929b0c6e029403c807702660f0c05681eb0962389a056c061014e022c3b8929b014a01e409983c300ee18dc74480ad1c8904ce2dd85c31d11031e1dc856324e2060a01ec001007206dc01e877b1d59018e01c815d02c602dc0f682151c9e1664319403d8072031c0998ea1001e00f474e806300c205740b185bb209e454c9648d9b0ffa10ec05b88171d3208548288e4e818f00bc0638d9a836f04cc7508039007a3a740318001010a105c1fb8d9b22a64c147564133807200f474e80630002166c2188e99086e00d474e8061014e022c9538c2f270a3ad2031c3df07ca4d2201ec03d00fe06da01ec39b001e00e40b08163014a00ac063843b1d320fd40db8e99034a393c2cc80a500c63a54108803d1bed018e0e7931c801f0044052804f00c63a641fa8011014a012c0318df7009a393c0008039001e04cc959400f80c606f474e8011014a00b40008039001e39bc75081ef1d5a446c0ab8dcc83df172491841bd8022029402580631bee01347278039000201840a68e9502664c147378ead037a21a46e64133878212da031c01100020cb419180630b9604cc431801102ae0292099c00100c6172c918803880c704cc031803900024c1400880a5009e39d473c83df005a3a240de85bb1b92037412e413380c60044052804f000200e40e2805f127e4c140de927102661dc431b81eb0396170c77d413380220294025802d0266022a064c05f038a037404587710c6e4a6c0f5911d268a3bea031c011014a000401c8063001e017c026804b009e00b499c80c9029e37bc70480e91ffd018e0a7806283bb042c0848a48825f143400885c9003200e4283812e80c7000400880a500c600e402585c90032141c28681531bf604be84a925109a2132c91040638022) (q (ReplayFast.packedGroup 6 0x21261a4923a908f2e941348c1a908b0d5488a46358a4e494a319c6330c6a035c06f9012905f120c28942e386f20b8a412c2b50b560ae23c8c07f02790c4e18984b6846f02ec11b84b686271e9c18941558f461e440aa482390f21cca408c52d0e5120361788380900701dc09b46a58d4a1a6460e84e3180d1fee293843c8fe311ac07947dd8a9204d40c547c983fa1f1e306872a830b1e843d2875d0f92061234ec79d0d391f0e38686a88f83142c27e84a28f7f2ee412d8ba48f73474c07947818a361e023d9c367039d1eae42188348f0304240b4477794ae0e3a3bac37304ea0e3a2bec5770afa18c23b7c73d18391d9e95a8045003a045a3b1c5cb0be91c5e1a391de8db317fc59d46c3824e40da351d0f30e4243ba34ec8710e4518d67a98fe701ca417a319cf531e86036c7d040f188d603c2317cf5f0e423d72310cc1f0c2f306c39b8c208c2b01c409e460987ae17a2171c6cf026a0b8a301c127059517fe2a192828be7040c2f942378c5208da2f9c0a102cd17ae3ca81668ab3185c2ac86148b771a64118455d88d211c405e855c8b1b11a4077456f89f21424222456589ee432a2b1c35103721a7415b44b78a8612da295c0b50a5515768f687a485931dbc3e3422f862208bc164455786d605f20ecc07d03b1153e35482b88a971074218841a8a5f0adc15c8051037d14ae297817289a3093c268825289f7013480444d180f24d62067c0c70b06009c06744b7817605f224dc13102ed079619991f703ca160a150c3510541125e02491e288eb107c20a8075244511ce0f183510002479c10b4471817a15040be42a184320a84199442d83ca452a20cc1e50c150fde026854a87e304c429e817a87cb14748c643df8b060f740e982e087bb1b24366858287b30f6440642118a5a0842099c3dd026503de1ff80f68793104c9fb43c581c21d9a1bfc5b722750c261f492a685370cf414d41118a56044206ac5b101a901662c48058860b14f48e742bf867e3f72110c06b04410ace03b93288563017c8a7403f807e2ae2153c7170c0506de1a381b6830701b40c142798b564722106c5c9041909c61fa936084bb173c89142418b42070211ec6e9233108ee02a855c846b0d3c8b442318a62447a10fc05522c1084638c8431084a4aec90941ef8a3204241a3816883af0ce41328380816314bc05841118222074634f84a4839f05f43db80f0839314f4094817a838f09a48e841c386d247f20dec24f04a6026c83d41b78a3a05aa0cec6210e55061615f823482af168c0e441338b6a00d42c5813325da138c26d932d27a104ce01a88331062205c94d93d1025f13543e541238a8248e40bc40fb80be4ea207bc58b26c21bcc04940d58b0e4f2a064c07124ad030e094812b16c102b60b0816303ad018e302933680b316cc37085e8809f0eb420f403d8c864e5a007d1f10395000601c832d0646000400783c51ac601646a880631ae602b40278d6f0b9210ec6b583ed0186357c1268227019200f463340c9889e4b9c6bf403d8002003c0278d6f00720c8c02c832d018609346b18d511abe089c064815f007a01fc1e48d59168e04a4639403d86460cb4126803c8193358c6a88d5f044e0c8c196824d078a10ec6b584ff0a1a012c6aa84a3091a31c2061c001001e018c6b980ad078a00e40278d6f087635ac1f6839b25a20c1c0258d5d1aaa08440978d66809f003c00080631ae601646a88d63078a0584283850d02c60ee422683e1262e357c0d380c31ad60e64027802b00fa11d46ac40c39ae60f841dc83a1082e2f9a056c00f0002018c6b980591aa2358c1e280391aee19741fc80ad1ade113403385b508764b2411d8d6a815b000400780631ae635dc1fc8d6300b235441e28039073602b49688d5f09f610ec6b540ad9ae635dc1fc8d63078a00440278d6b083e13ec9178d5e80c7000400781d10789016e2cd905280b3000400783c5007210dc000800f00b201ec6b780771ab212c4283850d099213fc6b985550a9e304202cc001001e055c1e2400f837a00e40b0815d02c601641eb800f014a10dc05b80f7087607b403180ad034e00ac903805b111502b600780a502be4b4c00780a5037a00e407b805907ae10ec031816302ba02dc0f68437065a0584191824d00b602b42f5888f112200aa056c05907ae00e40de800f014a10dc07b843b02c6057405b81ed00c6016c0b08185038e0e6c2058edb1db200ac32e88b080b703ec0e380c8801f01641eb81bd0072141c286807500e601bc03884c900b6029c00780f708760614003405b86460cb4126815f14c22944537812901aa38aa02cc039065a141c191850d00b20294053807500e601bc038824d0992016c05681231d4a3a7471580c309622ab2091c059014a029c1918073065a01bc12680ad00b601d4283850d00e2132401c815f104a030c0ce80d59c4e089c6e040c381aa10c41fc8122815b01d4283850d00e2132454284d91515016e02c80a500724c1402d832300e60cb4037824d00ea3a7473781330159016e052806f064601cc196824d24e2030a02cc1bd00720574283850d02c610dc05b80f7087607b40db8fe500b201d4039806f00e21324003818501aa17142e3805b043e0aca0c2c16302ba02dc0f6803901ee018c0e38184836f00e40de843b038606dc04741c78b32228a0dbc1bd0072) (ReplayFast.packedGroup 6 0x4baa41ec6cf026d1fde019808a8f63081c11d44fb840e13ea2b5c5c3258d137601d87f71079071e2f880950363331426e81c70b3e166c2d0856b0b0a1c0c37f85c70dba37146e48dcd036236a46e887b10c62307a6e8c63d0c623e4a6d4c63d0c623f7a3d8c04109160a4c6d4908a8363171c37f87030b0a15ac2d0859f038e1374662859b1b8a1b746e48dcd1f5a3e2c7df865505263e740d887b110ae13842ad41b1836207b413f4dcd87ea054c31e8631232137266e483f502a6463a6e4cfb11fb63e447dd848b052601042ad92c50369371639b8dc18ea22f92662c1c70be22f5c66284dd0b3617c437f8bf30e4a148c3ab8bec998b13740e385f10ea21cdc66244dd8dfe17c42cd81c709ba36966128bdf0e76309a26ec7c90e4a148c5f78c0909ba306a60fcfb10c7a3eca59cc527094118be36793a2838f167c2cd85a10be21c0c37f8c1f1b8a14846d2845f0c5e370439b81c717e91dde00e8976838f370439b84e109b2303c2508191032611f459c8ba314de2fe457680bd0a3a071a317c62f0eed36de6db8bee8c5f18bc39b8dc197de13846e0477786961dda317cc0314f22fd413a8bbf017e02540c880d1011218ba6e2cc1f1b8a1d3c0ce8a709b8b306c60f8739184d370660484d90a3e128423e8c129b6f02245394c1f8dfe166c393859f0be22fcc60f872709c213646068c171b5f147c7984c1f8e4e309460f8dab8e8630b26d4d2c50ab5369629093250aa91c9e1a787269b3f14940b94d9b8a3e47626cbc71726ca05ea6c9c2bf26ca07226c8c5c90799362e06090488267018409943c580ce0f1224dc3670935097603f825c91430cb4000860d06360872166c06d0599008e03b8022837b22840de497980da47aa1e9c07f07a507e634f8979238211bc0fc84a69af70d741994d7380fa4b822abc0bb0aad359e31980dd01b203847a44d5f81d2039c79d401b8036004405b4d5d8bae160a6acc837098d354602f91d481fb03f408b4d4d8a621cb2341c68325c92f762ce85a1056d2f3e2cf939a978b1ae45834bb9822e22421a8c5a7208907961a881e485770c7c18a82ba974b01d43b04b3b8b521aa2193c32706320aea412c2f114c9153e412854e944b3e6c0a790a28d171a2c51247c98a521f22164c2c90506180c3ec46ab8b561aaa577c6fb0df24192423c4b120b92056321863d20e90c0e16c830281ff0b6c07f476f8cfa04347ba466f80de2052009c01300220332295cf2b22821c92145c6f9226103fe07f866f051506760ce8c2086af0d5c2954177824e05da29dc045046f478c869419d95de306c0ce8bdc83e30da429d419d83e20d2c0ce8236896f0db425b43118a924c620f8caef03e108e611c82e083e31dbc3528bc50622306c0f88bdc8db34ad4022801d023507c60f886d917491f161b48543024e055236cc34d046e08c45d68675067a2f3c603828305da042c14e87d10f3e063436c42378e6e307a0f8c1f1174905560aa817a83e31cdc0f882368f7f1b3c09c41f1867a0d3417e818d06e61c544a28941183e2cec1188321175a056c1b785430cea1a543448c0702161efc3e2861902420f7c0bd82810f421d743e981f08f7f0dbc42387be846f211c0c68ba517722cec0f082368f8b0d3c17e87c5023e074c1724d49869e185e1b886169a8f0a0c4374d0f869e2eb219bc337053919b62e9866c997717fc35c87a30fb60b2263dc36706de32ea301c1e1067a1d72164c28305da180a0fec2c903f931c6176829c98d31b3c3844c658cd21ac2437c33f10de29f2165c2ed05952aa619f8a7d24162aa2338c67109060a2a618c28905c130be176829897f710cc251486d84c608da29dc53b10d908be117873286b30d640ce43118622067a30bc2fd071d0c4630b8c1f06220d2c0ce4bad8a524c82437c10d10dd2bd624c811886230c445d24aef8e8a306a556c46908a51f763cf8af486d714b41b543118622067a3e2c6cd023d0c465778311032d1efe2ae8bfa8c4314a439443118c421efc4238c210d4a2f140548343155a0d3c29687290e56183405483430f321e5c3c487c50faa07f4188876f0cea0dcc34b8c1b17f6301c234810709aa03bc14e8c1101720bb43ee8bce96930d3c394436b8c3a1a54392411f8a5a1cac39486190c3a047a11bc36b046d2d1e2e4858295f318ac22c47c98d2e1c923dfc7bf033d0de61bc87dc8f7f2e945778621069e1a941a180a9178a2ee43df81e1020e059c3cc87c50f912bd63f381d682ef0d9c3eb879f058e05dc0e280b904992b3605e8304809b078c8fa8219009a090223fc2890d1611fa55cc5a104352ab60838166955304348b34a8b8b3a1ac2544c51d057d2a0634d870e94fb0cfc28d810d02d129a6022811487e30d9c1f84a578ad21aaa3c7c0550f1d21be905829c8f3721bc3cd82be9493005400e808c944b1a6c2c1469d8a3a0d1c34e81b692f701348154979873e0e64250468780a24a1a341c04d00960ad22adc6870ab61a0a4bbc011022d1a96310835510221a9431049698a860dbc0bd476f8ede306a496c36f23ad0ed61da8113244d249697e808e9247193c6be49059b0a1c846be43c7878e10723d9c541017a11a43d948a3875a489a450c1a9034e093a448c2b5104a06fa43fc06f25a5188e2d3862290db1af439948698e3a4d8a432c527075a1282431c5730c45)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x69401f85c7245a160c49e8e331d1d00fe306850b09fa168431c84a1019e069475b8f39091619fc2e28c090c8200fa33fc71d0e36160c3788a0c8c731c6c38c82430f821aa201fc00b1dca3c9479b80350b224b2c3fe8817254600fc2f2cf330486386a27dce1304863ca2082c1050456168424e800b065e0c948a3824f09a32fd45f78629176504162d0849d0772002c282850b198a3cdc26393d6819f179427d8209060e1c746a7867f17b235942d0800b0e3a0cbc38d8325034a36044808d530c72160c2fa80cf0032134412082fb1ad2359418e86170c96041231cc3b90a0a142c2f785c71b12131c31c467f9aca1684005832f064a1c6424e91471b023584127822918de31ac39b8c6c89f7179427d8d7c8bcb104c04a44fb8b420ee428284fd0a1635b42c884fb1b0a17942fa85c70942131c6c4848b0dc612bc69045e59b0a35b42d0871d0e3613f438c850b034a17946c485c70b061284482848b142117966c28d6d001619942f28d5723c219fa41fc5ef0b0519fe35a87088bcb1b746c293fd09221fd442b89050cfd13ee2d0871b0e32090c6ab87c10d521c140a88d688457143c27e820909f61112005c3d72766002c11581251c4110f628784fd087e0c1c21e422ba766002c71085e50456478412183d71c12171c3d8c7090bf5179611583d70bf64ecc00585df0f1e38822efc4fd0a160742115c22b2766002c6bc83e91de908ae00593b307fe0f9c6b8400d845631d2005c3d7001a2e9400540af84522eea006cd5d175e0ffc76e85dd0c22110c78b800d0b1e02bc78e45dd975e06942d686231d06390c11d44438a1e13f430887b1088500361ff8baf1aba3b7470485cf1e3614141cd81a509fa1c7428783310b5a19b479086231d0616bc11d81ed07ae04943c7843108663c5c6d68601015e3c74371800c815f090c71d400d805e068c243828d0cca1a14044885110aa1d7c3bf800d015d159e36e86eb0dc23aec7298ee884170b0c5e9400b9aba2ebc1eb8d791ada1e3c092800b0b1217742ef8d850d3e308a005cbaf1af2002c1fc8d748017082c6ae8d6d1c12173c6c085050736069427e871d0a1e0cc42d6866d1b12188c6b085af04762ebc6bc832f063a10c42198e29043a20fc4208e270c6e20cc00593690bca1ae44aa420b834a35746b685ad0c4635840d18e090b9e3604282839b09fa1c7428783310cda36242d78055175e35e41fc8d75086238a46be88430c02159c3328d850486082c6b481511aad38a670485cf1b0208ec0f68baf1af20cbc18e8431086608746be8e270c2535761f98d5c8dd336046b0832f064a093c3748d649abb2ebc1fa8d7907ae2e925d7c1a50b422d1a374c229175d191699f8e068c471c7438d839b1ab9085638e87190c4608546a7803b03990ff632e86451d5d087e2ea86d0812f03a41fe8e090b9e3a2c2828399034a16b427e871d0a1e0cc43368e9300aa1ba493c88330efa05240a78e291bea03e403f82ab022a495410f816502da025c0f68d99005e02aa729c71b0e32394a731c65d0ca635d42188d7c9cc31bcc9454dd59c1216b41cc871d0a1e0cc428284fd034a38442c48dd51d663bfc1fe865d0cda17b43748f389cbf1bcc7744e119cbe0ff42f3865d1c21397e38e850f0662141427e8ea31de23c3c33685cf1e263c3437086470bc937562c385891e5210c47874dcf8b6e3a6c01a858b0d563acc6e786f30bd1373e01a80828d57162c38d8719055a16ac35886ab090e1b749e892091ba91f2e3e58e9f27823acc2d6871b0e320ab4358849f029e37e23e5ce0910624a6c3e58eaf0b9e173474f92cb1d6d1f2e1588dcf10624a6c2d683990b6e017c9b482bd01f6088c38e850f0662141427e81a510ce38b497c812b1d6e1f2c3368e9e9cb3179c8ac92a09cab1dc4173929b107215ac2f684ad0dba1b52729c2ad0d55390e0f68e0900be3a9c2e78f1b1c8636b410a84331e2e3c1c725c64101d21e32721ce090b9e3c6c0f6805f1d4e0cbc18e80a101c608743c684310c9a3c1a71dc14f1c1d38ce38d86d10da612b415e8e329c6f49a41594cfb8e323404681873719f538ce993856a968f1c7438d839b168d374e38e850f0662141427e8eed1dae0fae1cd866c859b00bc0188d8e839701dc166414d829a381a011c3eb00be20c431b929b03960f0c11184ad01a63b3c09680231ba5082638e8719041138ae38e93369c4f1c7438c863b1afa082610486229c4338846b683e91dad38861ed83f51ae1387637486fd1da51f3613787cd0f9e18dc41a81830bca16247474e179cfe01b47784e118c8a3a7c2e78eae9c131c7438d81a5073216b42c14e018bda49e432e8f2508623c321e8c71d07a23aec9e193371d9d0f461cd871d0a1e1c6c198850509fa06941e8866d0b0616bc2e78e011dca3bb437592789c03162c9e185e90dd63cda6f7cf2527863b821e8c5a70b560f442db8e871d1e194c9ad43d187a2505c7944de78b6a16dc73d4de19bc237646e58a831bc5378694d863727563a2c97b8e7a9bbf162c2c48ee89bbb11dc0924ddb80da003a032c065044e003a3b0c0730ec1375e0a48ff88b2b122c2ca86849bab16dc2f44dd185564bba007c5b7001d33162fd8cc50b8e17da6e6c3550a4644526e4c0350b224f424bdc2ad12f53716326878c8983130481a4da98842110a60fc2bd0c6e) (ReplayFast.packedGroup 6 0x4df46cc40738016088c07d80731ced05962c38e8f02ca088c07d418b8e361c642d5824310a905967748de5074e01ec9be8db8829b1c643908c2d0c5a300206ac00b1aca03d46e78e70807f00242c3800b0bc61b747298009001600fc3778f3906fe1b7c747403f8dba394c2ed803e8107027c00480271dae35c401a85b10c76002c0419396813f00242c380270016085476b8e9f013e3afc37e80d51066205c42983a70fca369c703820704864bbc77f828d0916501204fc009004e002c93f802d1dfe205c379883301a90246023862500160cbc28283250ec249ac0488e7b1bb2095c038823318ce2a140c580bd168900f621e803d042a10f401e85b1001218ec2c3800b013e35b42f388310c6e053473b80f502a63aea0a6c22901f503d6282850b2455027e04f800b278620cc40b843d0b62002431d84fd0a1637249e38d5704861284604409f80164f0c4198817013e1f942458d5704863612055c2230452371c6b0409f8016027a039c035039900f600486250b0e009c0058ed709ba369c9e188331062205c01e8d711b92121c0398487001625ec77f93fd1c0e0aaca11407380163afc0a38e3900e63bfc9fe864480e7090c0a6403d804e3b5c0048587001600f403987e50486381a039ced71dfe4ff495a8e06807b01bc0398de0805b009c76b800b09fa142c93f8eff27fa381c25081f88013009c01e8ed71df20c1c6d3803b03d63bd41048e9f005a3bf432380091ae20d440f6804700164f0c41a87cf25ae017642f8dd8805b00246b8835103da0c1c6d3803b03d63bd41048e9f001607343f988170efe20cc96f8dd901ea379c8e64009860e369c01d81eb1dea082474f800b0e3a038c00493c31dfa1d9473d81cd0d824a82004c58b060e369c01d800b106620e440b877d05ce00b49e8808b03da121c004805d015638e40b281090d0e381a0f5c2091d3e0c1c6d385a700161c7438d81a5079235c407181eb1cf6172c2c1857d114a22d446186271df907ae071871d00be4a843b8863703d62f6477e43c99d3e002c1978325008e104c1e4849d1cf63bf41278229187d00f6005871d0e3606941cd8baf007a3b7478b83070b4e08246d686230b063a9c01d8e830b5e173c78d822907a213ee10a8d7887a3038c02f90dc807b1c7499b803d04123b8479285b1042a35f401a8ee100160f4479482430c72384c36e915e87a34a8c9048e60842b10245d2403d807a0852016c00b22aa00b40e64215804e002c1978325034a3b847728e9b0b4e188c6e98e77049e159c114886b1766017c2048d6c807b0e6c005871d0a1e0cc428284fd034a085401e8def27860c1c2d38db50c4619b401d8e8b07a23cdc35580591e6500f60058eaf0b6200f210acbaf0736002c38e850f0662141427e81a5042a3abc75583070b4e3674311866d007639c475b86e50e5e30ac38386ab0e19085641988170016085479283071b6a00ec3f292a30bc9085641988170b16002c2d8864717de102427d9367042913ee6be87e501ee13ea3e0c72114211b1638e832f064a18c406985d104990f66033844d01b60f62013c027087917a691f8834854b1cec39a900d04e504be4a4883f184504161548f24804f002c3e085b5004e090c31c86dd020a04cc945915f1062355c94d80470b6a2402082c0270486380c08281451c69041601382431c061b140a78d6c804f1f042da80270772002c6ef82a51cbe17a4418929b033638d408286c5025e35b2082c50b09fa1284005810517d10a9628584fd09421f042da80270772002c09982a510822fa420d804703f2222c42786f31062457c94d89018336478c6f6488b8b6a400c70f4841891612346c281f91c3d0a963e081330b6a002c420848b1da2361437e86c525163924152883090831f0428584fd0942009c1dc800b17d2106c36283b90a0a142c2648c05096238c437e870f18151f0601383b90016141427e850b1dba1f042508f1d09162fa420d86c5099239042588c048f83009c76e83b900161c6c38c85ab04861f0470786b1091a0ab45f48841083518e62d5863890ab0ab43e086b0908321043628e409083052c76347f9895e3a4a3c2cc2b18521cdc61147638e323b2c37787848dbf1c6c2ea82d70da519fe37785e283f3011c1558a4902350416362841a819f0b8494b40c79afa08246b2405180a2450a01fc6e50dbe3c72013c105045600fc06780270a0a0ee428586b5098e12bc96587fd102e07e40638271029e3aec8f08e02818f033c01f85050772041428586b5098e08ac01385a10c7212bc0fc92cb0ffa205c0058ee91da2031c8f0848d1c3d07e63768c14818f00d41d240278a0a0ee428586b5098e168438e871b09fa06942f78583018e009c00c824103f219fc74d84af13fa12342458df904863aca33fc76305fe0c7419287f8807f08ac08280cf0b421c7438d831d064a13f40d2803f0bde160c0638027003209040fc867f1d363bb438187f9871e1d8a33fc31d064a19fc37f8703071e1d8c49e8eb28ec7222c4a4826b126519fe33f935905f6054c769467f9d6e0cbc192888b129215f4131824f125100fe11580cf0b42002c31c867f006a00fc9c28eb7006e3ce418382711b7a1d8c3fc80e31d261de4950467f87721c6c282850b1dda171c9168e331ced00fe28584fd0b4218e4250822b0772002c38e871b0a0a)) (q (ReplayFast.packedGroup 6 0xff404f805901aa3a5c767802d1ce5035606a8e711d261bac70088350f9e209413940d580be475475b878d1e6d02be00680090c2235f4041c1531d95011e22f80090886011a032c3fd17dd011e057871d00120e6438d85ad008e4afc70485d50b96020c06a8f1b1e42193403240d582ca002411d81ed00161c641fe8c27054a3092041cea71d5e020c75b40af8e3a00241cc871b0b5a011c95f8e090baa172c6bc8d811b12020e1fe8064808f0024704804701063594731864d1af217146c04083808e00340048e0900160594041865d0c9a02bc78d8f251d16171c18380d51e6e00bc18440af801238242d7800b0b8a3c5c74183071b5a00bc082408382ca0184023800d001238240058eab1ce20c1c6ce802f015e3a9c1fe8083011502be2e286491d5d011e00680091c12011c07a80af1d563a9c18385c51b3a1afc75740af80160024704804701ea00342d780af0b8a173478b8e83060e01646d68105a60e0f42057c0af02ca00340048e090b5a002c38e871b034a0aa47928f1b060e171c06a8f37005e25e40978bee81eb0cbc1928d651ac235e42e2824f1b02112c1148c74808f002c02380f51aca35841548d8081eb176c1dc80091c121764006800b00c202bc07a8165011600bc06a8307020a3aaa0b2c00d01d2039475583071b3903d63b88c1f1ca903566ce82a91b6902be0068e871d160c1c35f8d98808f176c00680091c12173402380af1d0e39c4749830701d2016418440af8012018470485cd077200340058091015e3aac75b830723aa367474b80e524de1f2a057c00b01d2020c95040918bb600242d6800b0062016418380371c2647540288eca81071dc431b93070305016600485ad001600bc1668051013d011e0048e090b9a18941c9800d0b5e1e3c146823b03da16b400587111afa35146b28d611b120c1c0d1806d1a9e47540738d69055a01446c28d570cca1b8402c85890f9a20cc418822510a64e1c94d86810d0a15ac8a68519091212d422482a7103d00360048e090b5a069404180d501ea011c6bc8651012200346b840919aca0cbc19286230b9e35846c0824f015d0036004823b0c1a0cbc18e80d5043a002c1cc85ad1c12020c07a80471af219442c3800d013616bc1dc80911ac205946ed85cd04463624413913d1ab5024607a8083008e35e432880091c1216b41cc871d0e364afc2ea8d811b120196225872f1a3900366b28d790e3a0cbc38d83251aa601946b085d7257e35c46c0825303160032023c04701aa111c362405d9b96370c1628de8808f03d4023805d088e062c5fe405d804e3bf407a804717fa01560048091080a0154227805c81232e9404840f5801203540418e090b5e002c2ed8baf0b8a172c07a8165082202520c5c44d0896378a0b2cd711aca36046b08601089608a4425914c829b1a7c387409f9b5a36646de8d511b41020e042845f001208ec0f68e09010603542ee80f5029a107404f414d8a0a142c2e285c70b96131c0a6816503163a7c75b81cd889612bc688418b80be392a0b2c5050a16131c73d844b0ff234420a6c5050a16131c77e8f3701ef12bc60940f58cae18fc75385c51d5d035622f84430011033e2e281531d9d020e22f850509fa1554041409f80162fba041c65118362ff42338a7280e7014425240478ca218fc78d403d8b6e03a432e8e58805b08a41e84027808e4f4a004c027087a00b4004803d09f63bd201ec5a1175e35c4209849d01223bf2004c02d087a0024013800b0e3a1c6c27e87190a16069401e8ed71dea0e442c885a100e647840c58e0709523bfc9fe84910fde020c3e08582810716bc2e285c70b963bf47818e7b0c0219940d1875e80e7009c192832b1d7e01cc04185c70b9617bc7818e7b05c21bb41054083804e1684004871d0e3606942c1822b1d3e252432086311df901ce2d0800b0e3a1c6c0d293511d7e0c9419585c70b963c0c0678e7a807b00b45d7843d001200f40c58f1d1dba13f438c850b0942122c3908c0c807b2ebc0a98ec6805b009c01e802d1dae38ac772402d807a10f403980090c9e009c00584fd0a1600b40418ebf0dfa17b441988170fca381c1218eff0942122c604402d805a020e10a8e2b1b0100b60c580090b0e009c0058d711dfe00b440b88330de6178c2d98de725623c0a039c43d00e6020c04285db0016106c5f740838c9e0022039c03d087a0024039818b1c563ccc32780831d1616dc07b4083a7460b5c79b85b301ed003e02f800e80e700f421e80091c560e6c327800b0e3a1c6c0d280730b56090c2c18e1b0b5e4fe2039cecf1e6609c437e8a9a807f1bcc37e8ed0807b10f401e809f007e01cc6b281531d2d01ce21e803d007e027c2d880090c7601cc041881701aa054c75d8ed10fca090c6ff40d5887a002401e803f0c7616c404f80730106205c06a82711d75035633a85db0e321bd4390870f1851020e2d8863b0b0e002c6f840738012161c0058d691be235b400485870c1a002c40b8853074e353c10383f725de16ac1468d850dfa122c482855a807f020c04f85b1001218ec2c3800b007e20cc41888170c6e03540c580f500e635b46c283a727fa353c0a68d5680e7062c40b80090b0e002c03982b11cee3a3c1d393fd1b3237d40a6c2071ba101ce004881700e6062c2c3800b02ca07340a680fa839b39dc6e583a700f6) (ReplayFast.packedGroup 6 0x2c27e850b055a014478784a51c16123c2218ea3007e3c1c2c480471e1a191c38c8c0b05fe349c02ccd250e76333a023c5cf0ba217347788e1700b23c4a01fc00d004600243c782ad1e1e16b40288e0b091e13f428584a5024a00f470485c50bde15fc786403d801a008c0048e090f1e00fc76182ad1e1e1bcc371803c807f1bb437e803d9e26171c783402380121e3c2d6871b0e32008c12182ad007e1b743548065007a011a032c009004600fc3c782ad081a011a01fc009007e100403280090f1e008c15682431c121c6c18e85050e320cac28580730a9e022c0418091012e304c39b8c16812f134c35240919832134c610408b8d96131a041cc0f18121cdc60640738e321a7c60e8c2b0e7230a201fc065004600243c7800b0e32049434f803e80cb00243c78023055a090c0058ddd0d3e11dc01e8cfb008f1bec37c8ec6807f33dc68187391a0100b6377802c8047002411d80230b5a014427e850b094a37741ab843308620cbc18e8189043900b632792dc804700240118125081e1034032800900460494206803f0e1e1c643c24023801238242d7878f051a002c243802d081e103420080471ad23b1c7688ebf0de6162403080591da61754739884f10624a6c011819b1c61011e004802d08021034207831d0f1e0cac15c810f1c12002c03985cd0baa011c01f81531b0a35c46c08d610b12052c0968d5b0396354a039c009005a1034207878f0e32498c0238e1d0f0900b6004800b0862025403980650106002411d8431065e0c74219821d012a09640a9802c810702540328ed10e1e1d8a039c009063a08ec218832f0866087404a8e090b5e002c5d785c50b8e172c0398d691d7e3b2c7678ed31ce60e4c30092cb03461ff4768858f0cca4e1a039c32b064a171c2e582e100e6033c5e584d105e209d45eb40738a0a142c2638d611b1235c416184af19490196763804782a635e2016c0091c1216bc11d81ed0016031c6c289230e42161c33f87ab0ab1009e6138739184900360048083005a011c01385db0f1e01cc006814d0da900360058009008e020c70485d30b9a009c0068091011618441d680648123002470486cd17fe300c38c87351801022e77c844b1e4901ce0048e09010617542e685d3005a009c006800b00e6022c30886fd1d95022e37e8e971ce63afc1548ece80e7002470480830d9601cc0234083804e00b470e804700121e3c2ed926300e7002c1d68bf0805b011c01680090b5a13f4285927f00e5015620293e0808f009c016845f001238242d683990e3a1c6c282850b099e110c02392bf0baa0ff42638bfd1826020c225805481073bf42578f36808f117c00484430b5a00b426780270bb638241978325008e0ff412785d90d6a1c646138bfd1776020c31686cb2436308c3798f3281071c4438c8c09184e30945fe8bbb1826146429f862d06da11ec77e8d4b0e66112414f40478a0a00242d6802d099e142c70485cd098e117c22180270bb6002c023808b0106090c028803f0e16024432e8c22808f00242d6802d099e38242e6845f0886009c2ed878f051a002c38d8719012e011a045c505001216b401684cf0a16131c22f8443004e176c38d8719091e022c04bd27f0f85024674f8e971ce220b475b40839c0e37e40418e2281173bfc7598f390107197407b40478106011c75940838b121bcc0238e9f1ce23adc03680598cca4cec96a8684808f19746044027805a00340048e090b5a0e6428284fd0a16009c02384111e2e3bd418386111b5a3a9c073805924fe014478e84a51c1e123c041808b0b9a3c8426384af1585022e7418ea7065e0c941278f1b0c9a08a463e40839dea1c7438d85050a164afc2ea8f1b1e42131c22584af1a0d01660168009008e10440068f170c223a9c0138ef51c1216b41cc800b0e3a1c6c282850b1d8e016474192bf0baa3c6c79084c70c9a073202cc82d05523c842e68f1a808f0254016403d8bbe17ea016c00d001216b4023805900a2020c01e802d175e17743088f16805b002470485af00163be477a8e07060e18442e285cb0062369c74f8efd005a39ea01ec083001216b402c80510f1e0ab4023800d08be38242d7823b03da0e64005871d0e3606940458ef91dfe381c18386110b1200c46d381651d3e197401e8e111cf620d495f87cf1dfa09bc96b81430446376471c82d503a9022e22f80090886069400485ad0c46020c02c808b012e39c2045c0091c12173c1fe878f010606942d6862302ca14141cc84fd0e3a143c198866d00b20ab4023800d08be16bc005805f0122022c17388391ba9020e004878f00b20ab4023800d047607b4704800b1afa35c46c283070c222ebc2e78d4f1aca35e41fe8d8101ce1bcc055900e80b3011c0048e090b5a0e6438e850f0662141419284fd0656069405780591ae235a4311866d0b9e35841708d8905861ba202cc0af008e002411d81ed1c1216b41cc800b0e3a1c6c0b280590b96175c95f85d51dea3a7c75f8efd07fa3c0c37585e924f101660578165008e002411d81ed1c1201642ee8ef51d3e39ec2e2805f1b8a3bf202cc0af008e00340048e090b5e002c041830700b2369c74f8ebf1cf600bc32e83d100be47541148f030b9a3bf202cc5db02ca00340048e090b5e08ec0f685ad0732002c38e850f0662141419284fd0656069433685cf05c2))) (q (q (ReplayFast.packedGroup 6 0xe7408a8291030e066c468822523ee1c6447688e90e6e2382112c283034e007c01481a506ba0dd41b98137118a232c476815b024e17fc38a908121c243543d08295070e1d7411290e48337061c0ccc8ed0e8a23820c3c1a9052206ac0148017073a045416081071bfe0ccc19f81590506007c0cc822f03360d740d3909f1bfa0dec0c38983205e08b4113875d1b4508be117837513a108be00f8029033704dc8408127123906660838029002e0e7408a82c103520a440d58dff06660d740d3909f034a423c6fe833f02b20a0c2bc8581033208bc0cd8aa90e2e1ce43c987970f3e021c3ea85ff053a19d419b8909121e366c36d8708866f069c1b6909e845f0b040148017073a04540838dfd034a423c0d3909f03520a440d58dff066606641ae833f02b20a0c5d683370cea1ca428a8523057e1e4c3cf88730fae021c2ff822f06db0dd41bd818712ea08b4817422f86ba069c84f801f005204dc47e890f21020dcc29b82c5045e23d219bc33f020e0a0c14e886f0fa226ec3cf83750bfe24220cdc01f005227341ba8137033624620ccc35d067e041c14181a9034a1cec3a3874503321e4c3e887e7057e059c19b83810a2a028433a825903e61ca410b896c83331cec1be835d067e041c0ac82830f3e021c2ff836d0f2e1e2c3ea87e9066e0e0433a8225074e1ca4291819906f625f21d3c91906f626021b6ca7d14622eb450142f185da0bc44c342c185da0e744954291802e007c014815f02ba0e7408a836d026e0e9c14888f7024e38bc0a88dea852300a400f815f06da04dc1488e2f028a37ea148c1a7034a0f241488e25058239321e4cdf3058237aa1d3c029003e057c1b68137002e05741ce8115119a26140838dfb029637aa1cfc1271c5d0db6191815f034e007c01481ab06d90e7600b80290356069415b82b50d3e045a1cdc1a7003e00a40d5837725c60b848fb86cf23c90e660ae871906b647da1bfc96b12b619e44b6436d85be1efc1704351924202a446442cb85060b2a198c6331ace357c7ad80e31fd5024e0678093065f03247da432b84a60a9c2e2841485df04c417786bb06ce4772189c28521b10c1e28f83ad243e142425142d78e2614643f042cd8c2a005494942c38a72155a15cc5230a8a15543e4869708623cc2109cd8b0d41080e101821306650ac615887370e8a2f8a158cdc118590ab60ce88ae81370f8c23692ab2779006604d804b00310aa603d83ce854f18142e7825282d719a424a86b081d703ac8e9816a840315148904019803208020f2c01903c90a9600c868a823f006408f41bd803206f20abc01902ad0a7e00c83de852700641ee427380321a3a137c0192501094e00c858280570064015424f81f20f52121c053179d0876004821d1ca236740fd8eaa8477017c3fb4233852e363a10ec00904660874733423383ea07cc6d8421d83ee36520d8c1b1043a31fc3138c80843b18b43158d368363345463986291a2100fe2fd85c7036217da01ec03f007902be0578c0709ae3012057c4df09aa3042056c019015a029204fc01525f5006600c8945013e02ba023c58b008d07361b8821c81ab0be4930409f803225140e68019128a035468784df013d068e08381a284570d0c3c0421d85f2452210ac36f0391082e0ad871506de0c4a06ac01901a9081e197820683130d240c442098176096c81b4207801208620fcc34903a907ae29384a883ab0bfc1c741cd929a1d4c4a441cba15a42ac226902e83473fd47f98ff1052607d4391419b824e42020c5c35b02e5062617c880e81070d24041414d8a5a2112055c5290945020e14282f90571019614282f900430dc416f4019803211dc0324019815605342bb839b004200641cc808315c1059613a920e829b0e641cd80650836008400c808c80cb019449b412f8a8a131a096c6b10e1d04162a284c881ef45fc89681fb202103d629180918a8a1552032c06507ae0242057c0af138e1d1c51c40af8eae02ba032c3d700c903564a889450e72255a067c3e907fe0fd48ce40c987b60f9c7dc40af8e86275204fca0714021d0c50b406580ca11e41cc839b1c42019405783db07d235ac04f40c787e63f12057c06507320e6c71080af1ade027a057c06507320e6c710893f013f0e741cf809e815714848dc409f8aa6025e2a8851280cb01941cd839901263ed41f08fb681270fb41ed8fc280cb0fd4032409180420064047408b817a24b2041c08d082d01ce081871680cb0e6c1cc83fb07d2466a028c73b12a5011ea0a83ef012500fe085810715d500f65e1810915c5008e03080330f590036024882a8017148c5a440098a16141438d871d001600241cc85ad1c120034011803d007e3b0c023848708863a8c0288f0700ca175c95f85d51de23c3478984c70c8e03da032c065099e054c6ba40659cfe3bc470b882d10d63c4c2e68f0c80a3008c0068009007e3b0c704800b175e171c2e58ef11e2620b473f40478046003401f8ec30012382428283250656142c0238f07175e171c2e584c705c2052c0a88e3d02a6382c0648d74808f008c006803f1d86011c12181511c15011e011800d007e3b0c0048e090b5e002c7879417001a008c00580091c121e3c146803d1e1e16240238f0d1066214c34286651e26174c2ea8ef11cfe2a0c2218ea2807f00f4006802300121e3c1468e090b5a) (ReplayFast.packedGroup 6 0x5cc02e8373003e00941ba80cb06e2005c01481a512ba26b44c2889503c2096c687833d0176082c821811b051e40b20b9c02900ba0dc400f8375026e0dcc01280cb06ba15e42c086d302e625744d58985112a096c05d82f5070a41620b9c1a7034602ec0ea825b02e6256a0ead05720c20b1481b41a38e2a056c45b8893111a1ae4164418786e20dcc4b989710e2a056c1ba801f005204dc09381870f4225a20c3c37106e625cc1768283067a0d743e9875d05360e148724173997625aa0a0c05d06e60dc41ba835d02e605044b68a43132e24644d6898103c21c5419e815b05061d743d084b7117505060a0805d06e60dc41ae8713030e056c0d1899912de26bc4c1834103c20a0c3ae87a1058622fa0d1c7390281061e0a0805d06ea1ce448e41418282008402e837306e20dd41ae89671456243c4d3897d131e0a0c0ad87150c061e842ff41738cea017418a8810828319d40a0800b02e625bc4b5873f12cd05ce0a0805d06e20dcc1ba835d02e6264c51f8915135625fc38a815b0506180c3d084b7116d05ce33a800b062a05cc39485290e7e266433d8a1282e719d44c7867b0c4227fa0a0c67500ba0dcc1b8837506ba0dfc14881870282290c51d8997123226b44c087150506056c30187d90e7e0bbc0b981a3143d05060c3837106e60dd40a086790669050610e815b045a1c4c14885810af21b4c33a835d034e007c0148993147e25fc14186030f4207540b981a30282286c09886bd0936438c11390f48347149c192832308fa3cc42a2883a830f16041b885790da6061c119860f006e068c39b8a3e8467290c39e8a3a845b26ac33c8984843b245433c88f6834719e44cc86b91309017602e82e30346075451387351455068e0d182e300ba1c645218a3b0e7e28a20eac74b0e7228fa02ec22d03aa068c1718017004a01740c980b7043a18341788233117e1cd445b42338466264c19ac735133108ce0d2833501521a741198d94866b239439a88ec85e31c644cb88bb11d202a40838d8e845b068c38c822d05c7068c0ea80210e32253c4a982cb8e7225020eac1a30e32253c4a9829d03460c740ea429d8e6a252a116c96d12d61cd44b741a3835206ac0d1834f06661f1c00041a3845a0e24490834d06920cd400b80251192253c28e80b7111246341a8879d10e2232428e892b002e00a40d28115034508b60d481ab045a0cca148c2911476265c33d8a0e85230a444c5867713250a4633c867d141108b600b801f004a057405b80a4830f26445168679146105ce513898f0cf228a2049c375069e47da02ec0170052064c08a4051817a1632010c92b004201440c9809300ba0bac17e88c9129e24ec0b9892e80bb15c42c080930d6200a400b81151192253c49d8107002e007c046867d0ede054c85840218052005c0288193022a0644049829111e200a400f8191045a04e40c9818705c6008402e4187917622ac440851d1b260dbc45f4021871a0e2c01081870539017600f819105c600a411681390a3e064c1658617066e017428382f10aa90cde1ae8385030e23344d689a50a3a364a02ec01f004a0334014822d02720172165c017003e023c1c4802105960a764d284d91339017600b801f011e15e40d385810c2e47dc36d829d024e0172178c50d17f6029a171c01f032208b42bc80172446023423b82e280bb017471680dd1ab50b8e1d684168043069c0d580208597049c17682c1a102053c7bd429d935a26bc39b89a8852300a400f822d0272005c012889311ee263409480cd131202f4814814f011a3d42116c51f0a8a11f41488555045a128a148c545003e00a4849883d040108b62bc801f249d072e451816d25090146028893083371af416541998cea0a72028c09300a105ce1418aa8821b147c2aa405180a2253a049c10d07320d748b8832104620d6c4958523002e007c014811b031e064c0b980a10876066404988fd1132270c085819b04c625d41bb81371336049c17890810e0a196c844419b913202842ae89b68127024c48887451239024e0508523003e009421b85550a8a033404989ef0e8a27da049c01f0af2488c179810b06ba005c0e5870508ea023c0498359113a277453d855c8333242445389bb140609ac2ae89e6821b24ac00b8029022a06640ba819b045a04340838719035206ac11788a7052236340ca834f06660dc41c2818713410a46054835912c9043619f810d02ea148c38c878109c213543c9879f032a0d3c16085450aaa11dc0ba801f004a03344eb85410d424a0c148888f112a0bf41cd4291835206ac14842c182ea06a400f81ab004a22ac06689eb052302f42388dbf1af508b60cc81750a4608b446c84e109aa235446e8545052908b66878194833308b4462819103322342116c291110a064444c822d11610a460148017022a24ac14888f1125600a400b81150336064417882eb03560bcc4cd89bb05c613544df4291845e148c148819b020e3fd4054835911e60b042a3829588ee1552148c22f0a46005c00f83590522151c2aa819108ee023c14a82c1020e0cdc79e808914f626ca19bc107027e3fca160c0a912c213844b242958f921a5c21884a6852323cc4888107015209a49898ff2845f005c0128359016d08b63a288be844b1f74238419b8a461f2434b84a7094a10c49fa4187873a24ac1608029002e)) (q (ReplayFast.packedGroup 6 0x48c4ef89f102fa244c0af85470aaa0d4409189df064a136450c43258a4211f4192871924061f221a8c4e114090d1603f9242866f13544ed432b89c213644fd43258e7628ca18ec91b02fa27d2183c4d909ce2872182c5d323e50b5e4f4817d817a05f20b4c33b05e61e5415f412388ee14840b481230aaa151c48f8745122507560ea855482d30b5c0c881690246221a16bc89b02d311dc091831d02d20b5c0c8891a85af0c140c88123123e0b5c485851f0aaa0d1c28e81590e260e5c1ca853306550b5e091851d02b21c4c1cb839503de1e4c40e853f120d05a618e8123139e274c47f89b905ae14fc28e8397072a1c4c0ac881d0f260d1c28e81b702d202840818109060d0c8e29f8393072a189c556431d88ee0c7409188ff0a8e0c7e2918554863b048c0c8891f0322048c483891308d2064409189130a460e4c1ca853f0c4e114c403878b0e7a245c4228d0f11f2064c4858a7d118d0c1609181910326231a16bc18f11a5048e23b82d7060a23042918393072a15544fc8545017a288c094831d024505f61c983950a8248e40be431d88d228da182c477063a0c1416b85230aaa151426a89ed0a860dbc1c98395017a11c43d2876d08aa11a426a8a18863b0c1416b85230aaa140c280854306de0e4c1ca831f017a11c43d2876d08aa11a418e8a04863f27a418ec3590fda228c43a9284860b0b5c29185550a8a22b4182889b0e8a22ca182c54306de1c5416b871f032622cc44181290e7a0cdc45c851b06390b5e23b832506460b5c18f851f0aaa140428183050a3a072c477430586460b5c192831f0a3e155451189f90a661c4c0ad8397072a13d43d48305017a230218fc71302b60e5c1ca831f068a27ec46f851903de1e4c40e854113d90d1626a8a14863f1c4c29281930aaa14cc50a8a2313a614640948361066d0b5e191832502b60e5c1ca8543063e04a41a289fb05ae1e8449688ad017a27b21a2c323063e04a42a1832502b6147c2aa85010a060d143898397072a14741a3832b903a1e4c101431f8a860dbc1928713066e147418f832b11c50d3603a92a4863f150c192871306de0cdc28a85550a02140c0e5831e868b072c46f431f864a1c4c2a1836f066e146428e88db03260c7a191c5450aaa149428a84f901220c941a2832302b60d34505873514290d363898397072a20743c981ef09c6239a1a2c545064a1c4c0ad8397072a0c8c40e84f50f261ea494183450d9e132c0908969142a07bc4774345919e07bc4d1433782b60e5c1ca84f50f5205ea192c325144215144098393072a117c4fa88bd0a8202f422a880b0f5224b45224325864a291219ac0bd02450c96094853d072e0e4c1ca836f03921e943d1876d0ed612e439789f5064a1172183c30713790cae39b88ee852b148414a4325817a22f2191c5410a8627e218fca150e7626f218ec8bd1a1e22a2178c54921250bbe17780bf01762df2177cc75017a2d2a171c4252622497a165c395072e1f82164c61904650b0e38285c705b24daa15ac2ff1a1e0462156c6a51919095e0f18256854f0c7c8fc42a58c4e2f9a14fc29f020e042c589429f95fa0424645429d85623692105c6650dc61e0a00bc0170415006600b80188537005c1534293802e0caa148c017168d0a3e00b82a48513005c1f5411f802e047a049c017012509ce00b829284df005c4144253802e09ca127c01704dd08ce00b82528057005c015406980d24d7a117c145029e3de2116c545244508a61aa86ae802f005c4a789530e6e251a00bc0171111089e23e93190c5e132210ed3a31ab1082e1a7811e841301bc80242078b8a4bc2101c5030a024a142f988a283c3071c54041d58a8e06520d5c4770ff504f61ad8d4c802b0054008813c83531d245ef41a78012080a064c3e90191024628f8090834b0d2c3ba40d586e203520d1c04b049d065e18e82068317186c216418788124dc20bfc0091ca1024e1bb829e805330243a18c0e80431d4c010402598461d0c61540218e7e309a00fc2890ce5005e1ac8017004a024c05b83990052007c010819c80530e1c0144093803e0ab4010801f0126062c1c38399032d00860bf89d10e86270a00fc187003e064c498401f830e008400f89c913861cf44e8401f845e00842bc8571003e00940c881a30bea252c4788939019a02f457741a3871a062a0c3c18700433734010418b835206941a782170051024e0af87190125061e0c387410e8a28b20c3ca350eaa28fa0c2d1630aa905fe3ab8747146905ce054816682830d4c6cf40cba11a3fcc0fd90a680bb14c40c54029805201741b98927030e2482014c05d06ea0dc40a08029062a06ac0d282ff056e0ad4065869902e60dcc1ae892111e2254c493894f03c2056c2a18715068a049c941888921ca02ec0c240cb803e48a2014c17300ba0dcc1b88375003e00a40bf896f019624720bfc58100ba0dc42bc86d302e60dcc1ba835d034e007c0148137034623c42a1892712961ae409390e3044e08a40bf41a391e2252c35c812721e9061e12d888882e701741b8892e8283254c0a0829d12a60084165814180ba0dd4478814100ba0dcc4b78371135e0dd400f8029019704dc0938983003e00940658209117d05060a0805d06e605cc0c3895882e700a402e8371003e0dd409b8373004a032c0b98921111202ec12d86c282e7) (q (ReplayFast.packedGroup 6 0x33641c081f914de337c1ca835b19b208c48b8818f0e560d6433a8ccb16ce18341bf854306de332423480bd0aba11c431381cf01421e843d2805d07521db4426810308b6116433084ed09e604cc24943958e7a336a1c9c18f07010e461ad85bb175a046a1c0c38119ae34bc3a28d3087030e043ab87471a6d0e0666c874319bd0dfe1c0837e871334dc8138cb286f70dec62b4387974609a4609438184ca09a466c437f987a09ac629437b98aa1ae461c4205964a2f1459341ff83fe08141994307860e2e221bac107067e05ca0fcc1f9182d0d4638d9264866f34442388b8483f30cac0fc40a5814a4e1a19ac0a525e50cae3a8873b1a6d07e61a881f917b50b5e9ba813883f30b5c5768335066e14845378347032207e423b855506560dd469b8d1101161e843c581ef0406347a0fcca6f03220dcc28e832b06ea34dc6888cf306de150c04580bd0112118c0e787a104b21e2c0fc82bf193d0dd639b8c18866b2bb416b8335066d03c604480f0866b29bc0c880d101a606c4195833506ea0bf4833837b0f421e2c0a8871686f724b464086a11a290dd609d903d024e32dc39b8cb286db041c0848c9a86bb04246cb435381121fc21a8c2d703262f6a19bc3371a6e1cd469943378e6e1d2469c4335817602f4639432b97121cdc5c24325882a0c8e2e98474830f09d40c342d798320b5c608431d824e32d2183cb870d722d7216bc739182d0b2e0e68d7301a9061e17f884882b30ec48d74123867e080a052c2cb030e048c052851705ae29040ac879d057e26543f6832485af139405242cb830e02941958187014a1d2c39c8a40830f061c4aa42258d3e020a0c3c187014a1ce43a18a3282b3048c052851702b20e5c1ca87150a6e13d20c3c2251a1e02940c38a150e862812112c225014a0c1c4e94225814a1d5c3a38a3683931b2c3638232830f137c052413d85e60d841124123814a048c477812309ca239c26f88db0e8e1ce44698d0f11d5048e091813d0392137c165854d030e242c1b782d6830f137c502818d0e8a061a165c4df0a6e1c543a38187031a242c0ad82cb0f42022c4f443078e8e0c1a0e4c12309be22a20c3c4df137904f6091832281630d6c09e80b1039201720bed2fd0999048e18e8187024645c45224123830e0c748b8817d12360634091417d86de05d40be432b89ca28f20c3c32b066a27cc51786270e8a11940c389cb101606343d48917011622e219ac73f06571394520432589be1394505432389be285218ec7390e9e28da09ec0532122169409e43078e8627120bec17d117902960528942839310ec09e418787260e5429a845282fb27d4233831c82471d1c4e740a582fa121c052812306560cda0bec17d014a048c51184d913c905f60528325024605f44da84d9138105f60be80a50246064c1a9417d830e05f40528123060e072419589d8860f0294091830713c1072668781230322072428e89e3123622f41b783508393056405281230392243426c890283931c540528397072a150c1b787e10f420c8c0e488ac86470dbc23881c913d9061e05283251382048c26c89b482fb136c052812313b61b7418340a5814a0c944e98325014a27140528325113626e4191880710161cdc39e878b0f52273c4e5808b06b223fc4af818f11a60ae411589bc814b06442a285210aaa117c1ae80a502fa132409083350a420e441c98719046a08442138ed50a2505f6091819108be0d740c98391072611f42418187066a0d6411a84370862405487e84bf234605f4270889f11ae02a44b1417d942a27a4454890b0e6205f20c3c149028a02541c883931ed64b047da40a5824606442a285210aaa117c1ae819307220dec052847d090612f40c3836d029205141ba8f6912ee4d0a1b6c1930322048c1c88f7d066a0db40a9800b210643dc1578af486eb0e441bf8375246a004408b8149028a3da21bfc3910c8605247de437587220dfa0c3c391030e01d498f923506ea0e040a290b28703190c0a290b486eb440c32190fe814b048c1ba809501490dd609181910a8a14842aa845f06ba058400e92430ba6132c09083350e32480c11a40a586f606442a285210aaa117c1ae80a50842109c11a837486ff05247dc437587220cd409081490296132c7dd8fad0ba618f432a838d0c6245da052c123263606442a285210aaa117c1ae8375024201fc89f813706e20cd438c82350a2610dc19480a5071a0b821bac123263606442a285210aaa117c1ae81930996174c921801106fe0dd41a78619049d0dfe008819106ba14840c98545046a0dd61ba833486f7048c98d81910a8a14842aa845f06ba109421893ff06f612ec93e85d324860074008823508be064419a823508be064c0c8854506eb05240a2837f022a01941ba8127123e1cdc48d437f9aae3554289437b8a8a14842aa8431046a117c0c9819106ba0cd40908149028a052c1aa84cb09064b047b88f670caa0e347b2433587260e541bd8737123e230419a89f886f70e4c1ca88bd13ea0cd448d435d946e244c459835d13e10dd64d8899f112e0d7447d436d86da0224441810911510db646b810913b10d761b7817c864b0c941ae81230e8227921aec4e706490d562a2931886a7237c26c88d686a30c7423189f4864b0c943a28954864b28bc459812313be0c9423189f0864b22cc51b83630a42) (ReplayFast.packedGroup 6 0x13fc18d872d009a050c723802d1c7d013630684ff06361cb46bb802d1b05003e45080b300021834196831b043205840ae850d044601343c781c1022a07ac2c2803d000237cc6fb8e0d1aaa194c9a3800e81970264000860d02c2057406692070022006c0dd8115014e291c52f8a63020e476c06540cd82c6057c17c82ff019a057c0b0880301320004306815d0036029c5d0823514ea29dc39a8146813309d409f9207047e09d40788373048a02640d7831b02ba0ca403b84cf0626145c36a869f0a5d06be930815f02c2200c0d7831b02ba0ca434141af82be051c25381af047602a45288a65209a29ba11dc15d02be2b54572904d15d906be0af8b2f173641345d1414782ba057c5a08bab14f22bcc0d78bd481330b3c283850d01321322078c275047e0ca40b1815f06e603c409f91ef05bd03c613a8ba1027e09140af81611006096411d8095028e057c0b0880306ca02e415280f1168229e45ea8c0301121eca078c627166a29ac5e680f10f6e17fa152c2a517e90d960af8bc717a22cf4176839e828f39146bf81471d9908ee23b8bb6836b0a0c0838c2e80671c0c9c1402387d200cc11d85970612008c3b98771249618dc0da818306ca4baa1aec41100924e6a156c53d02520d72010c0210559026e010809a8b1b008463d43c580420f122c1c0210eb11606010875a89d30084274457f8042329a2bec021197115ee0108ccc8af300845b9457780422e2a2b8c02118b515b60108c588ad70084538456780422fb22adc021190515660108d168a9f008467c447f80422aba0b9c34302e506a60d4847e8a9b13249db84ca8a731e9c2a188228a2b2dac39b8b6889f7337439b8cd889bf1c6c38e823289370f3481a85c90e1908f624d823d23261bb48e5449b8cea1b8c11e86f723290996132849b19c1007e364801e88ff11fc26f87510e7634fa26fcce10e6e339223fcd3d1a861d1467141a988fe1d340d4447f984a1d545f1426584d6099462e43f780421a921e4c7510e762e421a8c47f09f50676010819c84cf189c55b402794b6009c5a6420587ee145205fc0bf158a099462740bf84d6099c53f402983c609d41a5816511420d42013c0bf01762dfa010c021004e1d5c1e4402780422f7c3a38c268043009c0108d0f09be00a2067c0cf040913ee27d8ad08a2b145454745378bde1c3229ac26304d22e62298c0bd02f303bc3db81788a5b41cc257906c827301c409c452990fa217223cc2ed1a8d10be23c842d820e042c58640cf819e2cb435d8b0a825b04b421686b08427150410942e3885e0b8a293d0eb096245ea25bd10d096246d2197c4750c5a189c54640cf8d7a12da064c2691755031e19780cf0192031a28cc265174d0ed623e83b48a2f15b42b486da83ff00240ff88908a2b030405d8abe8a1f15d452b44fda4fa1c3227dc6bb153d12de35b8b0888ff1adc35e8a9c88831b2423f436585060d94301844087a313ec1e884b689f70fb41fc83fb1f7113d67e683e71f8513ce03f813889bb13740a884e582a63dca26ed0af029e3eca26bc0f9258108be117907f02923d9200ac0150d6507c6008811482630dbc09886bd10ee07c2269c659000913463739138899f00740088bb883d307a490244bfa6ae0ba2253cdb30e5e36ea1f8c4a707e112e6009926a896f46941fa8fcc865f033c19744b5883e172420b44a98d9a1c32253c7a710f207c224dc2691881124e17c8e5a87bb04ac0948a5286db0db457f810b16390d061a38340832f0f740cb444f889e17ea1eac33f07a906ae1d681aa83370da40cd449184ea21220b5c5a902d50a4e3028292833704ac0cd4489820e365a23dc6b521a111e60848c8688eb2aec543862915810d4e9d782a180860d4a0cbca9114ba03045604025832e0d2c150838e80430084012446d817e2cd2055c47d0155119e2cd8ab8811f11f4232845d011d1196024804509451176038807521251156219821a87ef02ec1fb43dd88aa02ec1ee4455970202fc5a744538892132a227c6cb038e17da013c0270e9e36aa224d0d7098d0d061a08b00888f28940a981511ec9110e27b850308890cce2868332887b15b4216c5750bed100682984cc87fb15bc26343f7817a31da096d37f02590fae831815120610f8e0a790a501ba40c21efc66915150d461a883968667142c338833287bb02f463c43d58506041c63843d187fe0fcc7db43c98e862f921d8c5d30b8e10721bfc6a706fd0ea623e84c700fe4c6212fc26b04be2eea147c6cb051d0e9e5258aab14fa2a4a1cec161105d07760ee8a4d020e2a521cdd01f1fa2035c839439989f2402a1cbc61f0c3608ca1cac707055e1c321c9c5ef0be208ca1c0c48109950a3e23e828f03920dfe1d98b3886a7011402e4337890219ca17bc25118c5075e2bd85730da102be0998193015e30542728c10815f07e409981931a1e02ba0eac01d0022046a099c1d514de07e41c0813306a62e146888361066e1e7c3f3837f1a660bdc0eb835918a50dfe6e68359193e04f4629435383aa04cc1c081f914de34dc1b1835906fe314c1c98339164602a41a987411a650d4e6e68c9f05e70bcc08385ea867b02a42ae41d582661d1460c413399b2337c1ca813319b207e4537835906fe2c3c53781f907020d6461e80a91b9a322419e8523020e059c3cc878906a6330c23b81d48267))))) (q (q (q (ReplayFast.packedGroup 6 0x2a455941558196046c5738a89057e33a427686dd01de07b41a581550386185c6828cfd04ea189c5598c6d08d2084a0aac11b15ce0cfc065810702ce0afc2758a7d151203bc1768367024e4a0c0aa87a10f4600bc3e987db1a0a0f540da819b0b2e4a5440c84e880e701cc065811b15ce05a40cc8cf104560d6462541998ace148c4228bf109c6159c291884517e21cf4676416980e603bc065811b15ce05a40cc81ef0e6e33b20ccc0ef00e6046c57380cb02d207bc6784169956633bc68280cb02362b9c3c0830b045631242718bf1030e31b44368cfc80e701cc3f68bf280e705a4065811b15ce01cc0cc416982362b9c065816902061c5c3f680ef03860d9c2b38d050a8617fc3d287a70eda21e40d7854508fa024422f8ab319d233f405e862708b611ec39941af82362b9c065816902061c5c3f681c301de341467a83f119d2189c67e41698ace1fb40d78bf517e21cd45f940ef8ace032c08d8ae701de2ddc5448b530e2e040c0f78b6f035e2fc40b48b78835f147c34f82ff044a476404a81ae82d303bc39a8b7681df032c08d8ae701de2d4c3f68b6f04560d645a140ef8196046c573833f020e059c1ac81691685032e5fa856701de148c065884517e21cf42b38523108a2fc43f685fc8197032c5e040ef97e603bc0ccc36317e103be2b387930f3e0ddc077416981522952077c0ef03f206641a482ff02d2070c0e2c6cf050a1c3406a8bdd15ed06662b380cb03222d4a0b4c56703220c343c940ef8f261e7c0fc80ef02d2070a077c2fd0d9e1c34384859d01de2bdc06a40ef8d9e159c06587930f3e324c4b4812106aa0712065c7930f3e032c0cc80ef03f208545fa40ef8ace064407781998332032c3c9879f0ace064468783c716e213545b743c797ea08545f543a989b633d2186c79f0619032e2b380cb03861e5c3ea87930f3e046c573819107aa19d4005830d82d203be5ba8b790e6e2dda065c5670a8a12b4146819103320bf436787090e1a167429085550752117c284850d08fa12046328235002e35241ac877b0c32172c12c827b01260a9c05c87990f121e4c3cf856702362b9c06580ef01522e7a0cccbf10ace06440cc8b750e7a2de20ccc19919d61cf467341998f261e7c0cc808b073d066608d8ae7067e1e5c3ea87930f3e159c67f8ab50e92041c17a84711a0a0c340cc43a985fa1b3c229870c86ef06445fa821516650d8e39a8bf4838b151417e86cf0996465c1cc850d075105a62ff81c5250504f68398e372219046e08d810182022f5a08dc1930acd04065fa873b17e6046c3a2810106fa0d645588c4716ea1d045f88377027a339a08dc101031e0d640b483c702020df408d416995ce04043a2836319da29ec28d874117e237340b48c8e878f1d045f843c58de21be437391ca87531c241ef870c873f1cf453940cb956a295453780cb12d10dde6e68376823737345fa837717ae45c45fa8ae721320d8c1cf8ba714e629ec08d439f8e8a2fd21bbcbc70e8a321214fc193053d0d9634f814683330664005432989f24fd20c2c54503090c6e26a8a6c86273dbc0a4908885ab3fa42588fe2859b027c94942c7a0fe421c8449085078a40a20cfc3210e4e0a8c0cf40cb8242049c06581c284df1c0c26541df87524d0a0e1cca9058e2c141378c37153202a40ef8ca10afe32b40c881c316b209a42ae8ca284df09bc1ac8caa858f077c65081930afd09be65487371959077e65687451951008616a807d00424d620e2c54119d5008613781df212a0b5403e81c5078e175c2ea81630042152426382c709f2155423f42c789f215242aa819c8203153c3a283128043048417581370202131c29985450af215fc2c692830f461f6c1638283004109be04a8809212a395a0efd3b1212a077c137841d0ace4254137841d03be0b5409d82cd0a8e0c7c0fc42cd8276151c18f810d032213546788cef0e763302137c2d5225d077e84a82d507ae0b340b1408d811a025403a841482ef20ac13784210929056e1a4849280e701cc112407b80f650ca08dc0a90235021e1b3815b010e077c0bb4313833a29ca187cd3f204e32f2179c64b22210b7e5fc812902562d6a167c2c9172e1d245ca42c98e6e1cf45c9424d9cba44c20f4c24d03d20942160c377097d0aae9879414854b0a940a781451e7d0a967f781491e7908fe38c81a8847729cc11f87510e8a2b4a10cca73043208ec551426d885e10b457d40f1978e041c07842458c9e190c7ec423f954a1cdc553423b8e8a2b4210cca730eaa1cf455341fd9ee6190c7b740ff840203fc84941eb90ce0cc20e0c61d059106f63a28c2a83771d145cb41b98bea12d42fd41af827650340264183a1f205247d7416382c60fec1fc83e11f89058e27a83ff07d246c20b0c7451659057e5dd8bfd0c5a309a0a3c709007e1c3a09fc3c9171d032e29191650a8a0bf436784ab063e032c985411b86760bca078cbc702162c7a066c47d0906046a065c70d080e157a059c5e117d502b60ce856a813303cc8e9816680f30c3c0fe40778ad2218a026c2c102a605447b1402d825204ac5af400f81320c6c1b9838f01320004306832d02c20c6c1b9822306fa032c0f688a1043202cc13b897b015a06f403b807900f6003c0c381b9055600b46f98df71c0a060c3dd87cf04da194c94f8e0c805b25ec94f80010c1a) (ReplayFast.packedGroup 6 0x6689590010076019c04a801900871ff440b84e30725006600c8045000a02541ae8377089a112c0369043226a44641259248800f010c11b8045028a42340b692a504f609dc0f8800707ee151422e4067a256006404a806720020d34896806f03b620049228381090e1234846827b82da1d9a0edc019008a001404a822106ba434c226807ba24e410a037c06720020d3489680430b86456c88c4067a256006404a803b00ce410c0378047091a4ad48464047808e0e02033c045000a028400c809527b201ec033912d08160f9a033c067089a0f6c1a8407b808a001404a83d904f644b42059130808f48341c9401987c2011400c9129008e434c0109119095a001c0ed8323225a16f403d913487c3011c8698095003244a402284ad000e101489683e9159d0c8e26d8045095a001c002809522560c8c80081db225a102c03d83ef22610c8e02284ad07c1011e04a84b1225a102c2029407008a12b41914019808a12b40038005012a076c896840b080a01ec898912b226a093437e81510b62011c84690010032434c192940683b7011425683ed000d011604a8409225a0fd48948151211a0114258853a808b0254209913107ea44a4207912b008a076c88c815122ba4232022c095082644c41fa912902a242340228409225a16d4418929b06ee019c1fcc85f20850fd604a8409225a104c1fc828b012a102489683fb211a01148ad911900da104c89885b506ee2004922840f07ea44aa1fdc095082644c4204912d081e44ac24687e50fea491414583f907010fd61c0848709160fd21fcc4ad09620fe41f4c4af09620fa489c43f9a25e434a1fad137055e1b621f9c5450c690fbe126804687db12c440d90d287d30b6486943e78cb244c21f0c277000d0f7e03482c527110f6e955907c87af05b43bb43d185a624d21e3c6bb061d0f0e5b2873716c50cae888864922110c361868a7283a32f1c08181d084ab0cac27d874504a90cae69d832b19bd02360468168877f0bc40fc43bd88ee4a12141c095019504c61418130816730540598c128777405c2588ffa87533fe42589010874f45d4155917c874b0b748b9439f97be299c1318bb087270f5c1d2438b87ae4a721c0c3d709d10dde1eb83c286c70f5c964435d87ae0ef21a8c3d7077d0cbe1eb85ec80530fd4014431987e600a2186c46300510c2e2308028860b139c01442f588d600a2179c3fb00510bc626c802885db0fa401442dd87ce00a216bc3e100510aae1ed8028853f0ffc014429987f200a2140c5410a6109369c8824c84f70fbc15542678b3e0d720acc01102b1079626f81e484ab0cac69a41f1803a07c2122c09f0d6509060998d0f03f108164239036804f0814013422d87da00a20c1c45b09e2115a0b1c163030508ae98c847d089108a625e822e8427138401441d9a42608a439241bf826645940fc41b98d8e0e020c5c4b1095e43d20adc4770ad5048687484b3230902ee0dc8a728107020c05d863d102a3f4c06b902081773f5483b80d72045020e12286430c9e41e406b90248047008c92c808308ee032a041c0f924fa01fc38682fd032204da011c29503221514011407d80fa11b4598407d817602f45da402382760bf40c9809f08ee0a5471b832900461c2403e869f0d66228a011c2950a0e140c8f1847703260dc409085f124fa0b6c16e86ff04e6105c1d69287010609040ad80d3031609ec30b83190c1610ec1988a7303ba06e4272802282b707a41c5886880fb17bc00b813b05fa17c4384807d034a034c0ec407d813e4a1c09d8371037e056c35882551862159403e82d683b30bf41b885ef034a062c0ec8c31072507ce5fb8627181d07be535862714f107b61338aca8113022401441ad897a130c41d404d809a06b2040c5d7010208b20e1c0e11ea101360a5804c83730cbc23a862b152106d65de8a7504c6308a011d0cd217a3864850909b1ee6385401141af821233420d6c04d028a05247b341a7837205a20b1c15302c506660cc8145029e3dfa0cdcf73028a3e120ccd08702923db20b4c3d1083e00a20b0c75502c1059e69181091651058e0a58f7e82ab00240928135884a18d2039c32100e5046e08d865b05e5046e878864321d904061dd802881ff041c0848c3481ef0d4453740ef81ee03bc80381f5203503be0f981f722a1032e20e81630051031e03f94328157031c01440a7826a0de417883050621021e2a2847d01220844055402980520402039d215023100a62b38191019601cc0148087014e343c08d83a6814f2fc4043839f1569021e2b3802900e6032c08d8ae7010e0a7c0b98359188629f461940878052343c5f880730196046c5738359010e2fd405381070e7a323a053c11b15ce05cc26d8c44810f159c1ac85230196046c573854508fa024410884a3020605cc5cf402980e603bc065856702362b9c0aa8bf102d20cfc54482bf14fa041c17a84ef19de059c050819902e631241a5819b18da0dcc13a81e302ca029c10b81ad034e0a0414c87d1010e070c1d480290a8a490407f419b8332032c08d8ae702d22a2415f8a7d19de13ac276815517e203bc2b380bb0aae136c3d28cf50eda024422f8cfd15f233a20ccc0cb02362b9c0b48a89156505a60398c9102aa2fc439a8c9282ab01cc0aa8c91191e1cdc64941558196046c573833f1512041c0b381551892)) (q (ReplayFast.packedGroup 6 0x62411280c502260b2c38782b70d9a0784051900903b609cc0d2851101a61062111c79b0e45088626a8b36840f2b2c39b8ac883ef069406941eb8e8a29ca0f2c1f71e81076e2b181e483870dbc156418b84e60ba2090c18b024106ee0c780ac81ff109402992e9179d030606080ff05ba467a0d7d18f00523ec2020c041075506b617881be834f17041ef418d831a3edc176919a831b00a40c641a383f63d0a0d0d34f206906361558fc2807f00fc115417fa4fa4ec4170413f879206ec09f41758a2a2db20b6d31b206a4cac3ef91fa82b746841768fbc82a7054c16e829f1f8d054e7e982ed236d04d609a8fbb06323f4a09ac029053e46a208ec11d1f8e0aac7dd411d80520bb48cf40ff818246a2010c021071103ee19d833915bd03e6590810701df32740848b0281c703fc56f40dd835e2c4206ac065227e0352062c2fb0d3e31a2060c319055646da052c42525d1027617682ab1f39026e1d383190749024630c82a280f7125459d406b80d60384037c4b7096612bc883406b80d612cc257903880db0ec438193c501950186030830080d741c4258903e80cf0bc40994061829a0a7202fc1c31efd012e83684b1207501267eb83191f81011e02380dd008e0bb40718fe8808f011c06c8f5905563d5a023cf4505563d1a022c7411845010e0219069063241ba021c2ab05ba41aa01dc2ed053e41ba01ac25f073d00ce29a8bbb04b62e9a010c30f078e1adc65f4019803209a41358b9c803314645ef40079f960aac7e04005800a36440028019000e0c1400190d7004208bc01a85c9248600445e78f9d0b32010498d8f9721ae3de400e80330bf23eac0218fa90e0a0abc08e83210d5900ce01a85c9248600445e78f9d0b32010498d8f9721ae3de46b28d630b3a3ea4245803b008600cc7d5404389160b142e0820b10b6205c1d5403b9f4a119c7a181fb18a2110c2b7826e806b17249218011179e435c01d4033885210d49a74021800a4c6c86b80191f1a001c182847d006a00a4019831107320d54021843321ce416c8b5917909420b14382802080870d5410d8dd7008615b438287c90ae205243514043800607ec0a490ee8067001400c803521ae00cc01dc0290292439a01ac5c921ae358c6b28031098204d423e930d167100c61aa80ac8033005400c402f812202b2010c5590aee15f406082c10ab500666c88004802b02b42a28812800f016c002c005000e0bb41558f9d0862001c17682ab1f3a167c182800303423e942c985fb0e061c147d58fa9095e16fc332849d1f4e18043978334800f00147cf802922e6167c2fc802922e60c142189185005245cc219859f0006068410d917f01de164c003870523061994390849d230216e4300872f0c7a029443d8582800f461410391810e5e317a002c0051f420bb48bd400585ae0bcc7cf400380060c1400184d1002a001c7c481532252053c8468003000a44c420d86f3007500160038f8902a644a40a490d3000a0b0c89b4015800e3e240a490d3029e423407c81532252005489c84c505b21e4200ac6e7000500163788003800e3e24001814921a5000e0038f89029e054c8469129000600bc0104003800e3e24002912d000644ac00c9131095a12bc89c85c70e06436c89b82710fea215c1f4813b0dae198c2ca828d002a0634181402f800a44b400c9131212a44642e180071f120184001912b00520ddc3fe8801102e49141388381226e121c15781d48043393c0bf80071f12008480080f9006204dc0178181009100c6002912d003244c484a91190b86001c7c48061000644ac01a8029057a0fa416c837722721ff4400881710424e841c5402f800e3e24001912b005200140ad8416804303e402581a30056027449a83d1257100160038f89000644ac01480192262101c03f91af000e3e240a99129000644ac01480192262101c01a84ad008e122c89b859d0e0a069a001c0192262001c7c480310006001c7c480192262103400280e501be01ec8004003803244c4201912d081a001c7c48061000a053c0a9908d225203e401091190b8600bc40280030ef2121c0218248805f001c7c4806106c60ddc22684ad0566410a001c0071f12054c894802f22720b640a7908d01f201843ff8801100a4bfc922877907020924256800302760acc0ba9043089a0312017c0071f12053c8468309259612bc01788012002491499f8487070100c617690d722590066022803100ce20c441c86370032017a033c0450062001c7c4829f075a176c0bf8e4f0c120cbc2c48587226e44cc2a58431035a10ac21c8005090a097412640318b6e16cc88c8837227100660038f89053e0eb4018802f0032423202fc2e7008a001c7c4829f00be44641d680071f12053c0a9908d225203e492f802108ee0fda02fc0071f120a7c1d6805f029e03ec9b48249211a088c15e80f909ae497c0b683f708ee07aa022c0071f120a7c8958045006a162c94592090715012606b9042808b176c0038f89053e106c2d9927d2271010e0178019a67e4002003c019012a001c202912d082244c40248045000a434c0358043013611341fc4043812a001c2089131008a134a01dd25d226d006624b8007812a019c003840b0515001e033912d000e16fc2e1913922324ac4a134007812a011489680672256001400390010076006486980430441) (ReplayFast.packedGroup 6 0x3e6146810b01f1035626a8d2481073dbc16e8f6a80633df418c8f80805305a413d802901560bec04782b708fa0a8c15680d50842108c2138429006207c41e581e104a606a2018c0ab2486174c01882b70a1e08d49a182d10432020c1828c2281ab144c38c823f03c2143c0f89242811f0adc349847d054611bc087837f076a0ab413d808f0bf602ac98d811d0052144c38e84df047e064414483cb01aa48a40184029824a0a7c0148eda824b35dc18c8d6a823b10842118233079600aa01fc2ad007d00261a5827503c6085c00481650c1a0dcc239849081ff04a411b40a584fe095c13e406989e604ec14383d2809302bc593404181a60e8c160403980720bb402440398092010401c82f32365012602080391f8e0b5c7e740398082054c020811d0bf600e42cf80a50b8e137c13780ff009201041768068814b0124020820905da2f3c0298069829e42ea024c0411f8e04740a9859f0092029436e87050e063f6c01b80690cca16fc2578125179e3e4402985971ee2123c14b868510a2127442c938b1fb1029602085fb02a501a61518037040212bc0df40499f6201040a9811d1afa00e40a88f7104de03fa020c049074204d46c885c921ae01241d0806904e201042fd81a70889010602485c9014a364403482710052435c7c1931b007210a42fd934f006e49ec7cc82c50b820e847c8859902863f6c105848b10b6205c02041438e0a052c0d74069845a01a2052c0291af901a60148fce809301240a280a5038e08ac98d916f04b600e417991bd084a068401b80690fbe06fc259910e80d3170401c82ad0a2612f488782c500d21ef441081430416431c84891c68457071c0248145007236443da8011179e0b84212802e838f01248d490d72202052405241a7855a06e42109197038e08ca0a2cf171dc2167c14840a580923eec7e9825b0b3e35f401c8d910f6a0ab4008939b05c21094139404980720a7c7dd8d7d05323f3c0248fdb21223dc412d8425034200dc05282ad0a2612f40a28f8280930a647e78d7d0072012401b81a184b610940d0404985323f3c6be803904b6109498d8f99014a12b41568513097a01247c140a5837e1f7c2598f8280931b840d34007800e0bc404a822b0486012405281f9026610c411a4243800e0c14044829f029e00a453a90c9235a424438340a5855a001c04a822b042602946c48fd70092361c2188425006e18d43278c08814b001c04a822b0426022414f814f005229b478f8f21219202948d6422b845646fc14f8fd084570a641798fd6800f001c6c882ad0456001c2e4809504b61ed486b8011232e2f3c1928f87028a3ddc57083d70889001e04a825b04260bc41218d891f96361c00382d70b3e3f4424e8431084a3f840df82e10311090e178808905da053c0148a6f217e468c1008242864b00a40a490d722090a9e1538b0681fb11f407e42f7a4620bda0d3c665034d0c7e1928311063d0ca6194809d21ae08ba194c2ab21ae192c0cd81490052440a192c3250622461a192c3110c964712191c64b1faa00a48d5431f8cb6190c8c543118c7a195432791888567071c2fd424b85660bb412542b39f3e0b747d142ab8c96056e15982ab02b50a9e095812715b105d60ba917500523e8a130c26114c1063615682a3011d044e089818c81270a9c049430f86b209fa159c15b00523f22104c20103670bc41204101863e171c0808095000d04061878311063e17142e38101056610c401b8433036618f47a6820917fa11447f64101886200dc08082b3812a3f82080c63d02023e541048bfd08a24152080c2b304022ff40808c12861f0c7c2e3830e863f0c442e285c700520bb48dd91a30866407418f81b322ad0c7e2e3831105da00a48d182b308620a8c10081ac836710c401b8593036607ec3d788430c7a184a188c3110b8e46d417682ab1fa2469c13390050bf60804120807100dd0c462e382d705e60c3e04a8fca85df0bbc539430d8bf6113c060840086170ab4139430994e61d1453c430386160c3217dc47d244d03062ce81c70e1102b632a80c08147028c05642e9a42e02b2082c1050159024604880ac85cf0ef405642e187e602b2040c0810159008e01180ac85b348640564087810e02b214ac29501590b3e19480ac830b0614056410d821a02b215cc2b9015903d607a80ac85870c7c05641ab835602b20a0c1410159080610080ac856f36bc056400b801602b2159cddd015908d611a80ac855b151405642a38a3e02b2145c547015906460c880ac84f711dc05642738aaa02b2138c553015909be2a880ac84bf148c056425b8a4202b20bac29f06323e72097c12f015905769ce804c827f04fc0ba40ab883602aa04bc0ad0a4a05742138096844f1a7c432409d844e02748b94227813a00a47cf421d88fa0874113424d9f0e0384073903f10fe3ff2125c29f22f90926192870c846f04ac1e1802c833b0b3c5c88b8d0e6a2e3a0c9c19303390896042819901d208ba0f9c3e301be03a40a7902c83c3064c056405f80be3de20edd0eb0cb243b20c7caa103e6022417a82690af6063c58683430152076c04c8cd304da05340f041f395420bd41348b370a860dbc0e780bd198d073e04481ce83c31cf466841db8f7206da0c4c1f31811044e17982d7045a3ed2062c1c12425028e22082fd06e206441a4869f050a))) (q (q (ReplayFast.packedGroup 6 0xe3401583dd05be00b4094812b08d2042c5a8810715ad0096007814d0601003e167802503f2003c0158003021a0a2c0ca8111060100c616782950432140c0e5800280570b3c00082ff071a078452481db14d200ac9528277114601d407882c6805729cc5248a69005603c41518465244e217c025402ba10e41fc0738fee804b0054000400f83f203fc1458191000b0434001c4d500b1000600280010506025401282ff00020014055878f086610c40a9838d001e000a012c067000200140558431004a00c40154025800200140cf87010049000e17f8001000a02ac3c7838d04961954001403180020014055842503ea00ec38082f103460b8438e828e8057084c02c400f88621152000c001000a02540078031005600cc030402b84fa05d401a802a80670aa40b64031801e000400282eb05fe0bf40c8813b012a4cac1e7801d002204bc04483bf0062343c0f0802d022e00f40fe400f8002003a015ca7304c20e7a007c00f079e00440d985a4801f000412d81ac80030ab40a1809103c20bf417f8095000a00040c8838d001e010c5fe8bc7184a2f446138af1167a0da4093853f0911003e1c682ff086210cc3c7800f0072086c001cdb700062e9a000c09103c20bf417f8095000a06440058235069e0ad41c683850d2a1a2414d843100b61834000825f0e32025415680c506b210dc21383cb04f2015c1ce8513005604dc19981e7006629cc5328a51024e046a048c095055a001404e825b04e6024414e86970e320d640a6827f015a0064630817505c608a41084059835e01643a2809a815b0c2453340918e0e1b2c047c29d0382067a002c705012a001401f8130800b096c05680950e0a023c14e83b7029a14ac18780190009023e04a8703027e091c0568089000e0bfc17e8191028205446c88f8d21ae1ed498d808f01220754128815f03350546044815b0e5e309c6018bd516820aac3d9414184b608342188bcf02fa06b209fc7050e0604c416782ad08920612056c705015a04c617881a2825f064409840ad8e0a02b40058a7301220e3400740ad8e0a29cc11d819f025e024204dc73719a50246048838d061e0ac2048c7050e06026c158814d10220dac1188091062e0c5419b82330b9606840c5830081371c1415b81e105fe025412381190651010e156814102a21c1c365804303c20bfc04a811902ea02ac01e865b227e0c4a021c15509723cbc958809b008608ec09f80ad017a09ac13182f682ab05d4055823b0cb6195432580890072018c7ea415182a248048ff86b105fe0ac20a8c25b04e60c7c1888437084e168c0008c65055e0bfc1054141856e1c14380818d02ea054432d8322801f0ab414a809505fa0bfc12d838504e606442188141076611f401f821d063e034c0a881c903d2003c3034151855a077c012414182821c0c5e7820d02f9050618f920123fe034c358939b0e0e004400983c103d104be12f82ad086209ca077cd1909b63442071cf5502a23d3a041c1bd0e7a1d545f2407ba69e4892039c2f50606346201dc201077d0096065827101560804097843109020094386803b033e16a40ec403b804a1c340558201025e120459d823d0e1a1f8c1098204804b02ac0658201086200e409784810a1610cc9b681f504de0554266803b00e6020c26b802505fe0a72012cb3b00f60f1415d81a9071a00940cb408383c205041ca81a880e700ec09784830a164db40fa80cb04de02ac100827102d6497c38383c500e607840d440738156032c2188039045a01cc115808280e702ac06584310072059c32a824b071a03ba01dc0ab0196080421881f504de05542668271046a01cc05882e906b206540c080ab019610c401c8433045a038c176803b03ba42e2071c0ab019610c401c84331f1e3d2c04181fb01c508b6327829f01e2020a0fac22d05ba07d2116cd7705da3bca0fac29f1add079604a80aa834704cc00581f88007000c0fa81a2800707940014217816a085a090c27f00320482115c2ed2171005613d801484471cdc6864207840e29ca03dc32d00f60c9a072c27b0129037e1cd80e51fda037c7a64219834e065210bc25b04660e5c6d4420b82820652089c41702250826117819901ce0a920edc1db0cbe196c88441c586920bfc0e24105819a04120dec1bd17c107be62f80a9165904c65398a6f14a2299453c8a6303de04c20cbcc291846183c5d44027832e009c39b82ee840b34ac39b8d2883c74a948d741b98eee06e20d3c28b052904560a6811881fb064409d408f8b9217ec12d90d7079a48d40d382ad03c2027400e8011071a078c0268233022a1ddc07e88610862023a0f1c59d05661ec20e3c437086600e431e815a837348a409a41af9a5a349c3a88cd4813b15d41a281b8805317ec014405b82ea016c04e41a1832a0c040c0837882cb499c18540c381860c745c34139949204e20a7c51d0445052e819815120cd05161b785390429050e12d827281c30d7c40640db83c2299a06cc4d51595012e19880db080a012c1dd80e105a9012e06c80e70095036e19884050a4e0ea406d820480d70cc4202806b024100ee176829f0076035c80c4135855a1532072c39b01b603947b04125867e326208ec4d51a11043e367818481df03c4077875104d900b60168cb3024e2e1207cc255025204fa077c0f901dd042e860865b2149) (ReplayFast.packedGroup 6 0xc0f08037004a00ac00f8037042a1e843c58039006a070c5448c948073135458a403785160882015c011004a000c0f0801f0a66022c09480bd06de1e843d2878b0eda00ac35a814509aa189c58f8bc7007a1224692402b80561cbc01b40118006078401c846900222bc201dc00303c20ab4281850111460b9c1d6822703e2078a008c01f0072000c0f0802505e211a401d808b0f421e2c2808043044e004419f8bc68087007c01c800303c2009417884690076022c3d0878b06de02f4094828b0a6600f406a81c31512365c0db83e5178e040c0508ba705fe002406880d318fa18b40a5403d86b205345d380f102e500ee145822105162b6c00185030a02343c0d5822710ca2e3c3068bc7068219d40a74039804a000c0f0801f051600c401c803d1a1e00ea01ec00303c20a2c01c822080771cdc5bf403995d2007c00182150f421e2c17a85010e6e00d46878011044e049201ac01f042a1e843c584d51a1a0d640a68c4d06ea3252018c01f05162df458c8129042a1e843c5811d003e0a2c5be836f000614cc27b85011a1e346c54481d11b2d0096012801f00621cf45ff4031855a03ba012c02509b6308a015c2ad051604f2012c2f10006078400f82ad051611a43138025011602f40a287a50d6a1db40c183b900de38dc2964025855a000c14584f700560e8c01284db09aa0b2456e8b3700160d3c12787ed27e6174c5ab8415020e127c861402b855a000c145802b001e470c00e920123fe0b2439e84d516ae08d40058add166e041c149849f218900ae156828b0d6e1af45b08add003a2d5c08384b30056027c35990c3095e097485b402b855a442c037908703e250ca012c2ad03ad007e00f82ad1a6e000c00f8d1d004a0bc426d81e109aa0a2c5c88d3f1a4e2cac5668d0f0f4235043c5834700210096539801f94f2300c2818469003e009401a812900560a0405082f109aa0b9c607402b800600ac00f8acd0f4a1db43d0878b04c6009405e84690062000c299864b08b213b415f8bbf030e2f22012c0c9003e11a4156828b004a04ec01c803b025209bc875403b803e0ab462b803b009100e600f8003055a064c01c8b2718ae00ee65b836700310096012801f017a11a400182ad03c200ec60c803988d2007c05e812900722bca01dc2ad00060a2c6a4826f03f2417c0948e3721d500960128c2a807314cc12c927302f100de2578182806b0ab41ac81f88063136c615402b83c22bca012c2ad09b6306200fc28b168100760018371055a0a2c28381cd05960a141a482f9013e396c0ff838e803309a419e401184f6080a002c1a916520d648c68c5c8007000c0028083008a2f7a002c0030106309a001c2ad051613dc28080030022001403f92e1094a1a5c14e4005803200741378004803b006400182ad003a4f8402a84090491007600c8011000613f4387804d093e09bc0b440198022000c156828b0a0613dc28085c9070636442019223080e128403f870502ba4a12008c003055a009401580110b920e0c3828403244601fc00f40118006009414581950a0e141428184f7003201ec93e8701003a004403a804d07220a7200cc26f003200cc016c2ad051604e200cc70d055a04cc145819504de000c040802d027638dc03f80c725c20b4c0528357063609440f9801900fa3d4a016c26f006500ae156800109350096145819504620ab4018401f851609bc28184f702ba10fa001c26f005a000c15693f301960a2c0ca80250539000e1568133003e00b4015828b032a00cc382803502260134029882b02de17bc08f8002806b007c1568133006600ac14581950a06099c04a82d90bde05c405a811f024208ea019c0050e1900b6145819504620a72015c28b005a065200fc28b032a0ab41458139005a00ac156828b0276027c019827b01960ebc2f7801f0e0a00d41ab82170d1a4b6a01ac2ad051638dc13f80ad00320cc49ce8446803f140400f808e806700b4015826f082d00ae156828b013e0b34015826f022500ae5e7882b005500b68b8829c80570004387400f801e030c0168033024e00ac65b403380562e22016c00f018604ac0948b6500571cf4016400f82761b54007910d027600ac36a838d21f61bec6118b3f17a630ac60a864907e100ae36a813b0056443487a803301d20932019c6d5027600ac87a910d14e6197432686572226445c982803680571b54007c27b000d00160008005001e0bfc17e838d002a07840c880cb02d200ac11781990cbe29cc016822504124efc02f402b823207c424f92250e0d003e002800f005604cc0198035000206540b4819900a64e7401c80f91efe3fec06b84d520760164036849f0e0d00e611883910e0249a406f84b31efe40ec06b8ffa806b065453980db04761d148b880d8806700140078001032a00ac065804f00620c84031803514e6192432c803302923f5201ac005001e00040158159032a013c0188169064210ec02e839124d208c43808359026609fc03540338cb20caa018c003026500ae0b2800f834e0002002c00f021e003c17e813300560a2c16180048057003c17e813300020654018802594920a841908391011a10ec02e400f810a0bac00780f5029a0b0c1458025071a078468782b5005629bc1b68033006a34dc3e28b84806b076c085846905bd00ce5378cb3195e11a4085402b83c2)) (q (ReplayFast.packedGroup 6 0x9fc2234003800a003c000800906d60d6400381330572000c0a6871903760c841ad80b10c3210dc04b811f039200ec02e80cd0e1a004c2e4803304fe016a004c005000e0a72002c00503f2002c0f0800d1a3234fc29f8d3d165206440ce802106de24b43d0878b002a009454481b7006e31745e380a1006a00240da400d98561cdc614400b835200160058133001a06ec00b803d002202e41ac800d0376005c07d80050e8a00b400a8039006200a400d851b014e34aa008c011002f005401b8359005a00340dd8b11188200c41a18023005e040c04380dc80230d6400681bb01f60de4002802d0022005c00dc015006200dc00f802f0f12040c08487eb010e03846584011801a06ec01e4005802a00dc1ac802d001a338462e80310672001400f802303762ca2002cce1002a1e1c3c4878b0fd6038465e80a70376348c002851b165100360418d1919c22e342a0802106c20d6400a802d006e00d2005c25f0322003422f830b06b2002c699400d83c206440068d191a662ca45c68d3f0042009c3d28359002a1e2462e803100460072006c19106b2002c00a835903c2064411a860d001a004458d8b2d15ba2b7c1b785430042006c01a40118022084c628401180460d0c00d803f002200ac59b403f9a1600ae0188109005d004600d83430046004403c802a8017344c0058d39170e31541b78010807b0584594403b829a0a841a9805d2526041200ccc3b19aa063c667401180320042002c005002100e60f78010806f01cc008400380060b0a01ac1cf002100ce023801080630224008402f81320042016c265002100ae0288010805303ac008402781160042012c3e50021008e0548010804302f4008401f81e6004200ec0ed0021006e1348010802f004405481ef0e8a3102008ca7903d6299c0038a7514e61cf453c400d8006001c0c6847d005e0844014400b815e2c92003c003000e0a540004007801e001c0058d0f03c202541b28147009a07c424c8135077d001e00780030016001c07e818d03224bf40f0814706ca00fc34d86b30e1a072417d913f0d961c740fa81768017000c14a800703c2002c00680110eee0644914830d077d0046006800b0182001c008819125fa4e6c0018007002e03f40c880c104b609cc3b490d7003600740d2801f0bed0076069802702b60074071401f80061b2c03b83fc8037435c00392fd002e078400f801b246602da00fc1a503ee056c0e3815e802f01c40c8892480230254026400d8006002c16182350862005c2e285c9012a056c109818880171c3438780070322002c09d903503ca4244006804c8017078400381910e1a1c3c04a800b009a06e484884bb0155002e97e84c5105602aa003c0070d9e1c340608709095a0af40f086dd06fa003c0e280950bee17142e482010202046409684dd0e3e1cbc2b085290b01001e001800704b60a5413980e5009a0efc0f08d0f0229001e001829506e2064404f800700d20b34005801f09ba004417881b080230644166809f06e201a471b800b003e00442fb843d0ae6074c049401f8006051c123870d095207d405584df02ed007604480ba8023000c005809f06e21c3c38684a909be003c03481f502ee02aa007c0030529002e1b880c10e1e1c342d482db02fe02aa003c09f03c20914051928680070ab400184f7003e002c53781bf015e003c008801d000e090417e836d023209bc011802124624c142544023855a002c609400784de0074156800b015e068c0fc85030046001c1ac8119093e21d416c402384de008c00782ad09ee002c0df81a300060a2c9008157041e018c06581390cde0b941c68040800f008c156800b14de07e42808359070e009401588a3000d00ae011801d0006003c1b882ad09ee002c0df81a30b4607e41a780af0a0e14141b686af219e42a433581b1071a08e2012c26f003a0044156800b015e29bc00f8501004a00ac451836d00421b9c699402b855a002c5378089016602542fd8fd4804b1cbc00f4023855a002c0d193b50ba6007427b81bf0b46199c35793f30a0209bc0658465011a0eb404a401d801e0ab400581a303f2000c0a6801d0d2209bc9da93f3043e174c032802d0195004600582ad17f1003e156800b034619d405781f9003e0a2c299800f1a222dec16f8b17195e0dbc0bd873d0f42344c3e9814d07aa325a007c011001d008623486272185003e156800b015e07e4007814d048204641b6828b027629bc1538b2308d209bc8434011855a002c0fc800f029a09040d18675051600445c18b5508f22d72008c00b055a02bc0fc800f029a09041b68a6f003e0dbc23887a10f1605cc15681f906b22e8a007c2ad001602bc53781f9003e000c145800f0042033c183836f00320d641bd400b80220a2c5288025000609bc015800b004600c2012c00303c209bc0088a73003e0ab414580250e7a293c52c821509aa05143d08ac70d6a03dc3c582f1003a048c54b403189aa000c687834f002229cc00f81ed028a0bc435a8537023d00ae137801109aa0bc401d8206804b0044539801f0e7a2af2008c26f0021008e00182ad05160bf43808705027600ca008c011004a00ec1784011804a000c0f0802b002200c426a814d0446007a008c003004a00ac17f801105160bc401b8129017a008c0b1866f2075008e1568003051638dc01183ea8057) (q (ReplayFast.packedGroup 1 0x3c0048359000204cc15c8213003100060048359000a003c00381330572000410980be800300140038133001e00241ac8001029a0ae40018119012a) (ReplayFast.packedGroup 0 0x1001e0c12000c001001e0bc2000c005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33468 : (runProg 6 (evenMask 217) (s33468,get4 s33468 0) p33468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 54] [12] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 54] [60] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h44 h64 h72 h76 h80 h84 h102 h103 h108 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33468 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3647,Z6947,(R u1 Z3 1)⟩,⟨Z1124,Z4656,Z1124,Z1124⟩,⟨Z1845,(R (R (R Z5395 u20 20) u84 84) u103 103),Z1845,Z1845⟩,⟨(R u49 Z2682 49),Z6194,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z130 65),(R Z3978 u72 72),Z7177,(R u65 Z130 65)⟩,⟨Z1254,(R Z4807 u72 72),Z1254,Z1254⟩,⟨(R u109 Z2121 109),(R Z5576 u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2968,Z6426,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z447 65),Z4214,Z7357,(R u65 Z447 65)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5123 u120 120),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2318 109),Z5786,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3082,Z6594,Z3082,Z3082⟩⟩,⟨⟨(R u80 Z755 80),Z4414,Z7656,(R u80 Z755 80)⟩,⟨(R Z1627 u16 16),(R (R Z5291 u103 103) u127 127),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2519 113),Z6016,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3382,Z6773,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3738,Z7022,(R u65 Z27 65)⟩,⟨Z1147,Z4687,Z1147,Z1147⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R (R Z5411 u20 20) u84 84) u127 127),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u102 Z2780 102),Z6226,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z247,(R Z4012 u72 72),Z7223,Z247⟩,⟨Z1335,(R Z4852 u72 72),Z1335,Z1335⟩,⟨(R Z2183 u108 108),Z5653,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2989,Z6462,Z2989,Z2989⟩⟩,⟨⟨Z512,(R (R Z4254 u20 20) u84 84),Z7493,Z512⟩,⟨(R u93 Z1490 93),Z5176,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z5840,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R u64 Z3169 64),Z6668,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4486,Z7737,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,(R (R Z5320 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u113 Z2552 113),Z6060,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3462,Z6821,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3811,Z7082,(R u1 Z45 1)⟩,⟨Z1181,(R Z4727 u127 127),Z1181,Z1181⟩,⟨(R u102 Z1973 102),Z5461,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2844,Z6272,Z2844,Z2844⟩⟩,⟨⟨Z320,(R (R Z4047 u72 72) u127 127),Z7266,Z320⟩,⟨Z1368,(R (R (R Z4882 u72 72) u103 103) u127 127),Z1368,Z1368⟩,⟨Z2232,Z5710,Z2232,Z2232⟩,⟨Z3022,Z6502,Z3022,Z3022⟩⟩,⟨⟨Z564,(R (R Z4294 u20 20) u84 84),Z7516,Z564⟩,⟨(R u29 Z1507 29),(R (R (R Z5207 u20 20) u84 84) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2397 45),(R (R Z5871 u120 120) u127 127),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 Z3271 64),Z6717,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R Z933 u84 84),Z4531,Z7810,(R Z933 u84 84)⟩,⟨Z1788,(R (R Z5342 u20 20) u84 84),Z1788,Z1788⟩,⟨(R u49 Z2590 49),Z6106,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3506,Z6846,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3855,Z7116,(R u1 Z92 1)⟩,⟨Z1210,(R (R (R Z4785 u20 20) u72 72) u84 84),Z1210,Z1210⟩,⟨Z2036,Z5526,Z2036,Z2036⟩,⟨Z2863,Z6378,Z2863,Z2863⟩⟩,⟨⟨Z363,(R Z4174 u120 120),Z7321,Z363⟩,⟨Z1408,(R (R Z5074 u20 20) u84 84),Z1408,Z1408⟩,⟨(R u44 (R u12 Z2257 12) 44),(R Z5747 u120 120),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3054,Z6552,Z3054,Z3054⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4330,Z7544,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1556 29),Z5255,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2496 49),Z5980,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3319,Z6746,Z3319,Z3319⟩⟩,⟨⟨(R u29 Z1044 29),Z4579,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1823 44),(R (R Z5370 u20 20) u84 84),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2645,Z6154,Z2645,Z2645⟩,⟨Z3594,Z6879,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3684,Z6951,(R u1 Z8 1)⟩,⟨Z1134,Z4662,Z1134,Z1134⟩,⟨Z1851,(R (R (R Z5399 u20 20) u84 84) u120 120),Z1851,Z1851⟩,⟨(R u113 Z2720 113),Z6202,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z159 12),(R (R (R Z3986 u20 20) u72 72) u84 84),Z7182,(R u12 Z159 12)⟩,⟨(R u93 Z1293 93),(R Z4819 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2146,Z5602,Z2146,Z2146⟩,⟨Z2973,Z6434,Z2973,Z2973⟩⟩,⟨⟨(R u12 Z472 12),Z4226,Z7371,(R u12 Z472 12)⟩,⟨(R (R Z1465 u76 76) u84 84),Z5135,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2322 109),(R (R Z5819 u103 103) u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6610,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u80 Z759 80),(R Z4438 u103 103),Z7674,(R u80 Z759 80)⟩,⟨(R u80 Z1644 80),(R Z5302 u127 127),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2524 49),Z6024,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3395,Z6794,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,Z7037,(R u65 Z31 65)⟩,⟨Z1155,Z4702,Z1155,Z1155⟩,⟨(R u102 Z1954 102),(R (R Z5415 u20 20) u84 84),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2796,Z6244,Z2796,Z2796⟩⟩,⟨⟨Z261,(R Z4023 u72 72),Z7236,Z261⟩,⟨Z1345,(R (R Z4860 u72 72) u103 103),Z1345,Z1345⟩,⟨Z2187,(R Z5668 u120 120),Z2187,Z2187⟩,⟨Z2993,Z6474,Z2993,Z2993⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4260 u20 20) u84 84),Z7501,(R u12 Z519 12)⟩,⟨(R u93 Z1494 93),(R Z5187 u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2361 109),Z5850,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3207 u128 128),Z6680,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4498 u120 120),Z7754,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,(R (R Z5324 u20 20) u84 84),Z1736,Z1736⟩,⟨(R u113 Z2556 113),Z6070,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3467,Z6826,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,Z7086,(R u65 Z65 65)⟩,⟨Z1192,(R Z4755 u72 72),Z1192,Z1192⟩,⟨Z1978,Z5471,Z1978,Z1978⟩,⟨(R u64 Z2848 64),Z6284,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z325,(R (R Z4126 u20 20) u84 84),Z7281,Z325⟩,⟨Z1382,(R Z4887 u72 72),Z1382,Z1382⟩,⟨(R Z2237 u108 108),(R Z5726 u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3029,Z6514,Z3029,Z3029⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R (R (R Z4300 u20 20) u84 84) u120 120),Z7525,(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1527 93),Z5229,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2421 109),Z5935,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3275 64),Z6723,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R Z958 u20 20),Z4542,Z7835,(R Z958 u20 20)⟩,⟨Z1800,(R (R (R Z5351 u20 20) u84 84) u127 127),Z1800,Z1800⟩,⟨(R u113 Z2604 113),Z6118,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3540,Z6852,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3866,Z7128,(R u1 Z102 1)⟩,⟨Z1217,(R (R (R Z4789 u20 20) u72 72) u84 84),Z1217,Z1217⟩,⟨Z2040,Z5545,Z2040,Z2040⟩,⟨(R u113 Z2927 113),Z6386,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z372,Z4182,Z7334,Z372⟩,⟨Z1412,(R (R (R Z5080 u20 20) u84 84) u103 103),Z1412,Z1412⟩,⟨(R u44 Z2263 44),(R Z5766 u103 103),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R u44 Z3060 44),Z6560,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4354 u120 120),Z7562,(R Z694 u16 16)⟩,⟨(R u29 Z1566 29),(R Z5264 u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2506 113),Z5988,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3328,Z6754,Z3328,Z3328⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4623 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1827 44),(R (R Z5375 u20 20) u84 84),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2652 u20 20),Z6164,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3615,Z6892,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,Z6973,(R u65 Z19 65)⟩,⟨Z1138,Z4668,Z1138,Z1138⟩,⟨Z1860,(R (R Z5403 u20 20) u84 84),Z1860,Z1860⟩,⟨Z2756,Z6214,Z2756,Z2756⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z3996 u72 72),Z7205,(R (R Z190 u72 72) u84 84)⟩,⟨Z1321,(R (R Z4825 u72 72) u127 127),Z1321,Z1321⟩,⟨Z2156,Z5615,Z2156,Z2156⟩,⟨Z2979,Z6442,Z2979,Z2979⟩⟩,⟨⟨Z504,(R Z4238 u120 120),Z7384,Z504⟩,⟨(R u29 Z1477 29),Z5145,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2326 109),(R (R Z5824 u103 103) u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3105,Z6622,Z3105,Z3105⟩⟩,⟨⟨(R u80 Z813 80),(R Z4454 u120 120),Z7693,(R u80 Z813 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5309 u120 120) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),Z6038,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3434,Z6801,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3793,Z7045,(R u1 Z37 1)⟩,⟨Z1165,(R Z4714 u120 120),Z1165,Z1165⟩,⟨(R u102 Z1962 102),(R Z5427 u120 120),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6252,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4034 u72 72) u120 120),Z7245,(R u102 Z291 102)⟩,⟨Z1350,(R (R Z4864 u72 72) u120 120),Z1350,Z1350⟩,⟨(R u44 Z2198 44),Z5690,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2997,Z6482,Z2997,Z2997⟩⟩,⟨⟨Z531,(R (R Z4270 u20 20) u84 84),Z7506,Z531⟩,⟨(R u93 Z1498 93),(R (R Z5194 u20 20) u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2365 109),(R Z5856 u127 127),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 Z3218 64),Z6684,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R Z905 u20 20),(R Z4511 u127 127),Z7770,(R Z905 u20 20)⟩,⟨(R u102 Z1751 102),(R (R Z5329 u20 20) u84 84),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2576 49),Z6084,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3493,Z6834,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3842,Z7091,(R u65 Z69 65)⟩,⟨Z1197,(R (R (R Z4768 u20 20) u72 72) u84 84),Z1197,Z1197⟩,⟨Z1996,Z5491,Z1996,Z1996⟩,⟨Z2852,Z6356,Z2852,Z2852⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4146,Z7307,(R (R Z350 u72 72) u103 103)⟩,⟨Z1391,(R (R Z4902 u72 72) u127 127),Z1391,Z1391⟩,⟨Z2241,Z5735,Z2241,Z2241⟩,⟨(R Z3046 u127 127),Z6524,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R (R Z4308 u20 20) u84 84),Z7534,(R u44 (R u12 Z581 12) 44)⟩,⟨(R u93 Z1531 93),Z5235,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2470 80),Z5958,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u64 Z3279 64),Z6732,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z979,(R Z4550 u127 127),Z979,Z979⟩,⟨(R Z1814 u103 103),(R (R (R Z5359 u20 20) u84 84) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2614 113),Z6126,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3563,Z6861,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,Z7143,(R u65 Z116 65)⟩,⟨(R Z1226 u20 20),(R (R (R Z4794 u20 20) u72 72) u84 84),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R Z2053 u38 38),(R Z5559 u103 103),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u113 Z2939 113),Z6404,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4190 u20 20) u84 84),Z7339,(R Z378 u16 16)⟩,⟨(R u12 Z1419 12),(R (R (R Z5084 u20 20) u84 84) u120 120),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2303 45),(R Z5773 u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 (R u44 Z3064 44) 64),Z6572,(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩,⟨⟨(R u80 Z711 80),Z4370,Z7625,(R u80 Z711 80)⟩,⟨(R u93 Z1580 93),Z5271,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2510 113),Z5996,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3351,Z6759,Z3351,Z3351⟩⟩,⟨⟨Z1101,(R (R Z4635 u103 103) u120 120),Z1101,Z1101⟩,⟨Z1831,(R (R Z5379 u20 20) u84 84),Z1831,Z1831⟩,⟨Z2668,Z6180,Z2668,Z2668⟩,⟨Z3633,Z6903,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3726,Z7003,(R u65 Z23 65)⟩,⟨Z1143,(R Z4679 u120 120),Z1143,Z1143⟩,⟨Z1867,(R (R (R Z5407 u20 20) u84 84) u127 127),Z1867,Z1867⟩,⟨(R u102 Z2768 102),Z6219,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4006 u72 72),Z7210,(R u1 Z195 1)⟩,⟨Z1328,(R Z4839 u72 72),Z1328,Z1328⟩,⟨Z2172,(R Z5630 u103 103),Z2172,Z2172⟩,⟨Z2985,Z6454,Z2985,Z2985⟩⟩,⟨⟨(R Z508 u76 76),Z4246,Z7489,(R Z508 u76 76)⟩,⟨(R u93 Z1486 93),(R (R Z5168 u103 103) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2335 45),(R (R Z5832 u103 103) u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6658,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4466 u127 127),Z7730,(R u80 (R Z826 u76 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5313 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),Z6052,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3455,Z6813,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,Z7059,(R u1 Z41 1)⟩,⟨Z1175,(R (R Z4720 u120 120) u127 127),Z1175,Z1175⟩,⟨(R u102 Z1967 102),Z5448,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6260,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z300,(R Z4039 u72 72),Z7259,Z300⟩,⟨Z1356,(R (R Z4877 u72 72) u103 103),Z1356,Z1356⟩,⟨Z2215,Z5699,Z2215,Z2215⟩,⟨Z3006,Z6494,Z3006,Z3006⟩⟩,⟨⟨(R Z560 u76 76),(R (R (R Z4282 u20 20) u84 84) u103 103),Z7510,(R Z560 u76 76)⟩,⟨(R u29 Z1502 29),(R (R Z5202 u20 20) u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2386 45),(R Z5861 u127 127),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3267 64),Z6704,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z927,(R Z4523 u103 103),Z7789,Z927⟩,⟨Z1765,(R (R Z5335 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u49 Z2586 49),Z6092,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3500,Z6842,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3850,Z7107,Z88⟩,⟨Z1201,(R Z4781 u72 72),Z1201,Z1201⟩,⟨Z2001,Z5500,Z2001,Z2001⟩,⟨(R u64 Z2857 64),Z6366,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z356,Z4162,Z7311,Z356⟩,⟨Z1396,Z5067,Z1396,Z1396⟩,⟨(R u44 (R u12 Z2251 12) 44),(R Z5739 u120 120),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨(R Z3050 u127 127),Z6538,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4314,Z7540,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1535 93),Z5248,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2491 49),Z5966,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u64 Z3285 64),Z6739,(R u64 Z3285 64),(R u64 Z3285 64)⟩⟩,⟨⟨(R Z985 u84 84),Z4563,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1819,(R (R Z5366 u20 20) u84 84),Z1819,Z1819⟩,⟨Z2626,Z6136,Z2626,Z2626⟩,⟨Z3574,Z6874,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,Z7163,(R u65 Z126 65)⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R (R (R Z4798 u20 20) u72 72) u84 84) u127 127),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z5565 u103 103) u127 127),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2959,Z6414,Z2959,Z2959⟩⟩,⟨⟨(R u65 Z434 65),Z4203,Z7345,(R u65 Z434 65)⟩,⟨Z1440,Z5109,Z1440,Z1440⟩,⟨(R u109 Z2314 109),(R Z5782 u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u44 Z3069 44) 64),Z6584,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4382,Z7650,(R Z746 u16 16)⟩,⟨(R u93 Z1591 93),(R Z5276 u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2514 113),Z6008,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3359,Z6767,Z3359,Z3359⟩⟩,⟨⟨Z1112,(R (R Z4647 u103 103) u127 127),Z1112,Z1112⟩,⟨(R u44 Z1835 44),(R (R (R Z5391 u20 20) u84 84) u103 103),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2678 u84 84),Z6188,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3641,Z6920,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,Z6948,(R u1 Z4 1)⟩,⟨Z1128,(R Z4658 u120 120),Z1128,Z1128⟩,⟨Z1847,(R (R (R (R Z5396 u20 20) u84 84) u103 103) u127 127),Z1847,Z1847⟩,⟨Z2705,Z6196,Z2705,Z2705⟩⟩,⟨⟨Z139,(R Z3979 u72 72),Z7178,Z139⟩,⟨(R u29 Z1255 29),(R (R Z4812 u72 72) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),Z5578,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2969,Z6428,Z2969,Z2969⟩⟩,⟨⟨Z459,Z4215,Z7358,Z459⟩,⟨(R Z1462 u76 76),Z5125,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2319 109),(R Z5787 u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3087,Z6596,Z3087,Z3087⟩⟩,⟨⟨(R u80 Z756 80),(R Z4418 u127 127),Z7657,(R u80 Z756 80)⟩,⟨Z1637,Z5292,Z1637,Z1637⟩,⟨(R u113 Z2521 113),Z6018,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3384,Z6774,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,Z7023,(R u65 Z28 65)⟩,⟨Z1148,(R Z4691 u127 127),Z1148,Z1148⟩,⟨(R u109 (R u102 Z1906 102) 109),(R (R (R Z5412 u20 20) u84 84) u120 120),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R Z2782 u120 120),Z6228,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z250,(R (R Z4018 u72 72) u103 103),Z7227,Z250⟩,⟨Z1336,(R Z4856 u72 72),Z1336,Z1336⟩,⟨(R Z2184 u108 108),(R Z5664 u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2990,Z6464,Z2990,Z2990⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4256 u20 20) u84 84),Z7495,(R u12 Z513 12)⟩,⟨(R u93 Z1491 93),(R Z5179 u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2358 109),(R Z5847 u120 120),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3183,Z6674,Z3183,Z3183⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4487,Z7739,(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1733 u38 38),(R (R Z5321 u20 20) u84 84),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2553 113),Z6062,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3463,Z6823,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3813,Z7083,(R u65 Z62 65)⟩,⟨Z1183,(R Z4730 u127 127),Z1183,Z1183⟩,⟨(R u102 Z1974 102),Z5466,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u64 Z2845 64),Z6274,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z321,(R (R Z4048 u72 72) u127 127),Z7268,Z321⟩,⟨Z1369,(R Z4883 u72 72),Z1369,Z1369⟩,⟨Z2233,Z5711,Z2233,Z2233⟩,⟨Z3023,Z6504,Z3023,Z3023⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4295 u20 20) u84 84),Z7517,(R u12 Z567 12)⟩,⟨(R u29 Z1508 29),Z5212,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2398 45),(R Z5872 u127 127),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 Z3272 64),Z6719,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z934,(R Z4538 u120 120),Z7813,Z934⟩,⟨Z1789,(R (R Z5345 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u49 Z2591 49),Z6108,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3527,Z6848,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3856,Z7120,(R u1 Z99 1)⟩,⟨Z1211,(R (R (R Z4786 u20 20) u72 72) u84 84),Z1211,Z1211⟩,⟨Z2037,(R Z5534 u103 103),Z2037,Z2037⟩,⟨Z2893,Z6380,Z2893,Z2893⟩⟩,⟨⟨Z365,(R Z4175 u120 120),Z7330,Z365⟩,⟨Z1409,(R (R Z5075 u20 20) u84 84),Z1409,Z1409⟩,⟨(R u44 (R u12 Z2258 12) 44),Z5750,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨(R u44 Z3055 44),Z6554,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4331,Z7553,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1557 29),Z5256,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2497 49),Z5982,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3320,Z6748,Z3320,Z3320⟩⟩,⟨⟨(R u93 Z1070 93),Z4583,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1824,(R (R Z5371 u20 20) u84 84),Z1824,Z1824⟩,⟨Z2649,Z6156,Z2649,Z2649⟩,⟨Z3595,Z6885,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3688,Z6953,(R u1 Z11 1)⟩,⟨Z1135,Z4663,Z1135,Z1135⟩,⟨Z1854,(R (R Z5400 u20 20) u84 84),Z1854,Z1854⟩,⟨Z2731,Z6204,Z2731,Z2731⟩⟩,⟨⟨(R Z164 u20 20),(R (R (R Z3988 u20 20) u72 72) u84 84),Z7202,(R Z164 u20 20)⟩,⟨Z1304,(R Z4820 u72 72),Z1304,Z1304⟩,⟨(R u44 Z2150 44),Z5610,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2975,Z6436,Z2975,Z2975⟩⟩,⟨⟨(R u12 Z475 12),Z4227,Z7373,(R u12 Z475 12)⟩,⟨(R u29 Z1470 29),(R Z5137 u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2323 109),(R Z5820 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3102 u108 108),Z6614,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z776,Z4442,Z7678,Z776⟩,⟨(R u80 Z1646 80),Z5304,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2525 49),Z6030,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3397,Z6796,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3765,Z7039,(R u65 Z34 65)⟩,⟨Z1158,(R Z4706 u127 127),Z1158,Z1158⟩,⟨(R u102 Z1956 102),(R (R (R Z5416 u20 20) u84 84) u127 127),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2797,Z6246,Z2797,Z2797⟩⟩,⟨⟨Z268,(R Z4026 u72 72),Z7239,Z268⟩,⟨Z1347,(R Z4861 u72 72),Z1347,Z1347⟩,⟨(R Z2188 u108 108),Z5670,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2994,Z6476,Z2994,Z2994⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4262 u20 20) u84 84),Z7502,(R u12 Z522 12)⟩,⟨(R u93 Z1495 93),(R (R Z5189 u120 120) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2362 109),(R Z5851 u127 127),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3208 u128 128),Z6681,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4502,Z7755,(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1737 u38 38),(R (R (R Z5326 u20 20) u84 84) u127 127),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2557 113),Z6078,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3488,Z6827,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3824,Z7087,(R u65 Z66 65)⟩,⟨Z1193,(R Z4758 u72 72),Z1193,Z1193⟩,⟨Z1983,(R Z5472 u127 127),Z1983,Z1983⟩,⟨(R u64 Z2849 64),Z6286,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z347 u72 72),Z4134,Z7285,(R Z347 u72 72)⟩,⟨Z1383,(R (R Z4888 u72 72) u127 127),Z1383,Z1383⟩,⟨(R Z2238 u108 108),Z5732,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3033,Z6516,Z3033,Z3033⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),(R (R Z4302 u20 20) u84 84),Z7527,(R u44 (R u12 Z575 12) 44)⟩,⟨(R u93 Z1528 93),(R Z5231 u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2435,Z5938,Z2435,Z2435⟩,⟨(R u64 Z3276 64),Z6725,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R Z959 u20 20),Z4543,Z7840,(R Z959 u20 20)⟩,⟨Z1811,(R (R Z5353 u20 20) u84 84),Z1811,Z1811⟩,⟨(R u113 Z2605 113),Z6120,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3542,Z6854,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3868,Z7131,(R u1 Z103 1)⟩,⟨Z1221,(R (R (R (R Z4791 u20 20) u72 72) u84 84) u103 103),Z1221,Z1221⟩,⟨Z2049,(R Z5547 u120 120),Z2049,Z2049⟩,⟨(R u113 Z2928 113),Z6390,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4183,Z7335,(R Z374 u16 16)⟩,⟨Z1413,(R (R Z5081 u20 20) u84 84),Z1413,Z1413⟩,⟨(R u45 Z2297 45),(R (R Z5767 u103 103) u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3061,Z6562,Z3061,Z3061⟩⟩,⟨⟨(R Z695 u16 16),Z4358,Z7568,(R Z695 u16 16)⟩,⟨(R u29 Z1567 29),Z5266,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2507 113),Z5990,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3333,Z6755,Z3333,Z3333⟩⟩,⟨⟨Z1091,(R Z4626 u103 103),Z1091,Z1091⟩,⟨Z1828,(R (R Z5376 u20 20) u84 84),Z1828,Z1828⟩,⟨(R Z2653 u20 20),Z6170,(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3617,Z6893,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3694,Z6974,(R u65 Z20 65)⟩,⟨Z1139,(R Z4670 u127 127),Z1139,Z1139⟩,⟨Z1863,(R (R (R Z5404 u20 20) u84 84) u120 120),Z1863,Z1863⟩,⟨(R Z2757 u38 38),Z6216,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z3998 u72 72),Z7206,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1322,(R Z4828 u72 72),Z1322,Z1322⟩,⟨Z2161,(R Z5616 u127 127),Z2161,Z2161⟩,⟨Z2982,Z6444,Z2982,Z2982⟩⟩,⟨⟨Z505,(R Z4239 u120 120),Z7386,Z505⟩,⟨(R u29 Z1483 29),Z5150,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2328 109),(R Z5825 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6624,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 Z819 80),Z4458,Z7720,(R u80 Z819 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5310,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),Z6046,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3451,Z6802,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3794,Z7049,(R u1 Z38 1)⟩,⟨Z1167,(R Z4715 u120 120),Z1167,Z1167⟩,⟨(R u102 Z1963 102),Z5433,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R Z2835 u120 120) u127 127),Z6254,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4035 u72 72) u120 120),Z7251,(R u102 Z292 102)⟩,⟨Z1353,(R Z4866 u72 72),Z1353,Z1353⟩,⟨(R u44 Z2199 44),(R Z5694 u120 120),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2998,Z6484,Z2998,Z2998⟩⟩,⟨⟨Z538,(R (R Z4272 u20 20) u84 84),Z7507,Z538⟩,⟨(R u93 Z1499 93),(R (R Z5198 u20 20) u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2382,(R Z5857 u120 120),Z2382,Z2382⟩,⟨Z3237,Z6692,Z3237,Z3237⟩⟩,⟨⟨(R Z906 u20 20),Z4514,Z7771,(R Z906 u20 20)⟩,⟨(R u102 Z1755 102),(R (R Z5330 u20 20) u84 84),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2577 49),Z6086,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3495,Z6835,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3843,Z7092,(R u65 Z70 65)⟩,⟨Z1198,(R Z4772 u72 72),Z1198,Z1198⟩,⟨Z1998,(R Z5495 u120 120),Z1998,Z1998⟩,⟨Z2853,Z6358,Z2853,Z2853⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4147,Z7308,(R (R Z351 u72 72) u103 103)⟩,⟨Z1392,(R (R Z4903 u72 72) u127 127),Z1392,Z1392⟩,⟨(R u44 Z2243 44),Z5736,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3047 u127 127),Z6528,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R (R (R Z4310 u20 20) u84 84) u127 127),Z7535,(R u44 (R u12 Z585 12) 44)⟩,⟨(R u93 Z1532 93),Z5237,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2476 80),Z5960,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u64 Z3281 64),Z6736,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z980,(R Z4551 u127 127),Z980,Z980⟩,⟨Z1815,(R (R Z5360 u20 20) u84 84),Z1815,Z1815⟩,⟨(R u113 Z2615 113),Z6128,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3564,Z6869,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,Z7150,(R u65 Z117 65)⟩,⟨(R Z1227 u20 20),(R (R (R (R Z4795 u20 20) u72 72) u84 84) u120 120),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2055,(R Z5560 u103 103),Z2055,Z2055⟩,⟨Z2942,Z6408,Z2942,Z2942⟩⟩,⟨⟨(R Z379 u16 16),Z4194,Z7340,(R Z379 u16 16)⟩,⟨(R u12 Z1425 12),(R (R (R Z5087 u20 20) u84 84) u127 127),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2306 45),(R Z5775 u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u44 Z3066 44),Z6578,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z722,Z4374,Z7643,Z722⟩,⟨(R u93 Z1581 93),Z5272,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),Z5998,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3352,Z6760,Z3352,Z3352⟩⟩,⟨⟨Z1107,(R Z4639 u103 103),Z1107,Z1107⟩,⟨(R u44 Z1832 44),(R (R Z5380 u20 20) u84 84),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2675 u120 120),Z6182,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3635,Z6905,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3729,Z7004,(R u65 Z24 65)⟩,⟨Z1144,Z4682,Z1144,Z1144⟩,⟨(R Z1868 u108 108),(R (R (R Z5408 u20 20) u84 84) u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u102 Z2770 102),Z6220,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4007 u72 72),Z7211,(R u65 Z221 65)⟩,⟨Z1329,(R (R Z4845 u72 72) u120 120),Z1329,Z1329⟩,⟨Z2179,Z5632,Z2179,Z2179⟩,⟨Z2986,Z6456,Z2986,Z2986⟩⟩,⟨⟨(R Z509 u76 76),Z4247,Z7490,(R Z509 u76 76)⟩,⟨(R u93 Z1487 93),(R Z5169 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2336 45),(R (R Z5833 u103 103) u120 120),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6660,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4470,Z7733,(R u80 (R Z827 u72 72) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5315 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),Z6054,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3456,Z6818,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3800,Z7060,(R u1 Z42 1)⟩,⟨Z1178,Z4722,Z1178,Z1178⟩,⟨(R u102 Z1969 102),Z5457,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2841,Z6262,Z2841,Z2841⟩⟩,⟨⟨Z308,(R Z4042 u72 72),Z7260,Z308⟩,⟨Z1358,(R (R (R Z4879 u72 72) u103 103) u120 120),Z1358,Z1358⟩,⟨Z2229,(R Z5701 u127 127),Z2229,Z2229⟩,⟨Z3009,Z6496,Z3009,Z3009⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4286 u20 20) u84 84),Z7512,(R Z561 u76 76)⟩,⟨(R u29 Z1503 29),(R (R Z5203 u20 20) u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2394 45),(R Z5862 u127 127),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 Z3268 64),Z6713,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R Z930 u84 84),Z4526,Z7792,(R Z930 u84 84)⟩,⟨Z1770,(R (R (R Z5336 u20 20) u84 84) u120 120),Z1770,Z1770⟩,⟨(R u49 Z2587 49),Z6094,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3501,Z6843,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3852,Z7108,(R u1 Z89 1)⟩,⟨Z1204,(R Z4782 u72 72),Z1204,Z1204⟩,⟨Z2002,Z5501,Z2002,Z2002⟩,⟨(R u64 Z2858 64),Z6368,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z357,Z4163,Z7312,Z357⟩,⟨Z1402,(R Z5069 u120 120),Z1402,Z1402⟩,⟨(R u44 (R u12 Z2252 12) 44),Z5740,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R Z3051 u127 127),Z6546,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4318,Z7541,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1536 93),(R Z5250 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2492 49),Z5968,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u64 Z3287 64),Z6740,(R u64 Z3287 64),(R u64 Z3287 64)⟩⟩,⟨⟨(R Z986 u84 84),Z4567,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u44 Z1820 44),(R (R Z5367 u20 20) u84 84),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2628,Z6138,Z2628,Z2628⟩,⟨Z3575,Z6875,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3888,Z7165,(R u65 Z127 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z4803 u72 72),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R u45 Z2084 45),Z5566,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2962,Z6416,Z2962,Z2962⟩⟩,⟨⟨(R u65 Z440 65),Z4207,Z7351,(R u65 Z440 65)⟩,⟨Z1443,Z5116,Z1443,Z1443⟩,⟨(R u109 Z2315 109),(R Z5783 u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R u44 Z3071 44) 64),Z6586,(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4383,Z7652,(R Z747 u16 16)⟩,⟨(R u93 Z1593 93),(R Z5286 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2515 113),Z6010,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3372,Z6768,Z3372,Z3372⟩⟩,⟨⟨Z1114,Z4651,Z1114,Z1114⟩,⟨(R u44 Z1836 44),(R (R (R Z5392 u20 20) u84 84) u103 103),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R Z2679 u84 84) u120 120),Z6190,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,⟨Z3642,Z6924,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,Z6949,(R u1 Z6 1)⟩,⟨Z1132,(R Z4659 u120 120),Z1132,Z1132⟩,⟨Z1848,(R (R Z5397 u20 20) u84 84),Z1848,Z1848⟩,⟨(R u113 Z2708 113),Z6198,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z141,(R Z3982 u72 72),Z7179,Z141⟩,⟨(R u93 Z1281 93),(R Z4816 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2133,Z5598,Z2133,Z2133⟩,⟨Z2970,Z6430,Z2970,Z2970⟩⟩,⟨⟨Z466,(R Z4222 u103 103),Z7360,Z466⟩,⟨(R (R Z1463 u76 76) u84 84),Z5128,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 Z2320 109),(R Z5788 u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3093,Z6606,Z3093,Z3093⟩⟩,⟨⟨(R u80 Z757 80),Z4422,Z7658,(R u80 Z757 80)⟩,⟨(R u80 Z1638 80),(R Z5299 u120 120),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2522,Z6020,Z2522,Z2522⟩,⟨Z3385,Z6775,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,Z7027,(R u65 Z29 65)⟩,⟨Z1149,(R Z4692 u127 127),Z1149,Z1149⟩,⟨(R u102 Z1951 102),(R (R (R Z5413 u20 20) u84 84) u120 120),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2787,Z6238,Z2787,Z2787⟩⟩,⟨⟨Z255,(R (R Z4020 u72 72) u103 103),Z7230,Z255⟩,⟨Z1341,(R Z4857 u72 72),Z1341,Z1341⟩,⟨(R Z2185 u108 108),Z5666,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2991,Z6470,Z2991,Z2991⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z4257 u20 20) u84 84),Z7496,(R u12 Z516 12)⟩,⟨(R u93 Z1492 93),Z5180,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2359 109),(R Z5848 u120 120),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3205 u128 128),Z6676,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4490,Z7742,(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1734 u38 38),(R (R Z5322 u20 20) u84 84),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2554 113),Z6066,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3464,Z6824,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3816,Z7084,(R u65 Z63 65)⟩,⟨Z1184,(R Z4731 u127 127),Z1184,Z1184⟩,⟨(R u102 Z1975 102),Z5467,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2846,Z6278,Z2846,Z2846⟩⟩,⟨⟨Z322,Z4122,Z7270,Z322⟩,⟨Z1380,(R (R Z4885 u72 72) u120 120),Z1380,Z1380⟩,⟨Z2235,(R Z5716 u127 127),Z2235,Z2235⟩,⟨Z3024,Z6510,Z3024,Z3024⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R (R Z4296 u20 20) u84 84),Z7522,(R u44 (R u12 Z569 12) 44)⟩,⟨(R u29 Z1509 29),Z5225,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2409 109),Z5874,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3273 64),Z6721,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨Z936,(R Z4539 u120 120),Z7833,Z936⟩,⟨Z1791,(R (R Z5347 u20 20) u84 84),Z1791,Z1791⟩,⟨(R u113 Z2602 113),Z6114,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3531,Z6850,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3857,Z7122,(R u1 Z100 1)⟩,⟨Z1215,(R (R (R Z4787 u20 20) u72 72) u84 84),Z1215,Z1215⟩,⟨Z2038,(R Z5538 u120 120),Z2038,Z2038⟩,⟨(R u49 Z2895 49),Z6382,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z366,Z4178,Z7332,Z366⟩,⟨Z1410,(R (R Z5076 u20 20) u84 84),Z1410,Z1410⟩,⟨(R u44 (R u12 Z2261 12) 44),(R Z5751 u127 127),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R u64 Z3057 64),Z6556,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z671,Z4342,Z7558,Z671⟩,⟨(R u29 Z1564 29),(R Z5257 u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2498 49),Z5984,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3325,Z6752,Z3325,Z3325⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4587 u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1825,(R (R (R Z5372 u20 20) u84 84) u127 127),Z1825,Z1825⟩,⟨(R Z2650 u20 20),Z6160,(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3613,Z6887,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3689,Z6955,(R u1 Z14 1)⟩,⟨Z1136,Z4664,Z1136,Z1136⟩,⟨Z1856,(R (R Z5401 u20 20) u84 84),Z1856,Z1856⟩,⟨Z2734,Z6210,Z2734,Z2734⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z3990 u72 72),Z7203,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1307,(R (R Z4822 u72 72) u120 120),Z1307,Z1307⟩,⟨(R u44 Z2151 44),Z5612,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2976,Z6438,Z2976,Z2976⟩⟩,⟨⟨Z478,Z4231,Z7375,Z478⟩,⟨(R u29 Z1473 29),Z5141,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2324 109),(R Z5821 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6616,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u80 Z806 80),Z4446,Z7680,(R u80 Z806 80)⟩,⟨(R u80 Z1649 80),(R Z5307 u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2526 49),Z6034,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3422,Z6798,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z35,Z3767,Z7041,Z35⟩,⟨Z1160,(R Z4710 u120 120),Z1160,Z1160⟩,⟨(R u102 Z1957 102),(R (R (R Z5417 u20 20) u84 84) u127 127),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2807,Z6248,Z2807,Z2807⟩⟩,⟨⟨(R Z269 u38 38),(R Z4027 u72 72),Z7240,(R Z269 u38 38)⟩,⟨Z1348,(R Z4862 u72 72),Z1348,Z1348⟩,⟨Z2189,(R Z5671 u127 127),Z2189,Z2189⟩,⟨Z2995,Z6478,Z2995,Z2995⟩⟩,⟨⟨Z524,(R (R Z4265 u20 20) u84 84),Z7503,Z524⟩,⟨(R u93 Z1496 93),(R Z5191 u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z5852 u127 127),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3209,Z6682,Z3209,Z3209⟩⟩,⟨⟨Z883,Z4506,Z7757,Z883⟩,⟨(R u102 Z1749 102),(R (R Z5327 u20 20) u84 84),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2558 113),Z6080,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3489,Z6829,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,Z7089,(R u65 Z67 65)⟩,⟨Z1195,(R Z4761 u72 72),Z1195,Z1195⟩,⟨Z1984,(R Z5481 u103 103),Z1984,Z1984⟩,⟨Z2850,Z6350,Z2850,Z2850⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4142,Z7287,(R (R Z348 u72 72) u103 103)⟩,⟨Z1388,(R (R Z4890 u72 72) u120 120),Z1388,Z1388⟩,⟨(R Z2239 u108 108),Z5733,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3034,Z6518,Z3034,Z3034⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4304 u20 20) u84 84),Z7531,(R u12 Z579 12)⟩,⟨(R u93 Z1529 93),Z5233,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u44 Z2446 44),Z5954,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R u64 Z3277 64),Z6729,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R Z960 u20 20),Z4546,Z7844,(R Z960 u20 20)⟩,⟨(R Z1812 u103 103),(R (R (R Z5355 u20 20) u84 84) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2612 113),Z6122,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3545,Z6857,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,Z7137,(R u1 Z104 1)⟩,⟨(R Z1223 u20 20),(R (R (R Z4792 u20 20) u72 72) u84 84),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R Z2051 u38 38),Z5549,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u113 Z2933 113),Z6394,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4186 u127 127),Z7337,(R Z375 u16 16)⟩,⟨(R u12 Z1416 12),(R (R Z5082 u20 20) u84 84),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2299 45),(R Z5770 u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u44 Z3062 44),Z6564,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u80 Z708 80),Z4362,Z7599,(R u80 Z708 80)⟩,⟨(R u29 Z1568 29),(R Z5267 u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2508 113),Z5992,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3335,Z6756,Z3335,Z3335⟩⟩,⟨⟨Z1095,(R Z4627 u103 103),Z1095,Z1095⟩,⟨(R u44 Z1829 44),(R (R Z5377 u20 20) u84 84),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2654 u20 20),Z6172,(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3620,Z6899,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,Z6992,(R u65 Z21 65)⟩,⟨Z1140,(R Z4671 u127 127),Z1140,Z1140⟩,⟨(R Z1865 u108 108),(R (R Z5405 u20 20) u84 84),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2758 u38 38),Z6217,(R Z2758 u38 38),(R Z2758 u38 38)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4002 u72 72),Z7207,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1324,(R Z4831 u72 72),Z1324,Z1324⟩,⟨Z2170,(R Z5625 u103 103),Z2170,Z2170⟩,⟨Z2983,Z6450,Z2983,Z2983⟩⟩,⟨⟨(R Z506 u76 76),Z4242,Z7390,(R Z506 u76 76)⟩,⟨(R u93 Z1484 93),(R Z5165 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,(R (R Z5827 u103 103) u127 127),Z2329,Z2329⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6654,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4459,Z7721,(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5311 u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),Z6048,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3452,Z6804,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3795,Z7054,(R u1 Z39 1)⟩,⟨Z1169,(R (R Z4718 u120 120) u127 127),Z1169,Z1169⟩,⟨(R u102 Z1965 102),Z5436,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6256,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4036 u72 72) u120 120),Z7253,(R u102 Z293 102)⟩,⟨Z1354,(R (R Z4867 u72 72) u127 127),Z1354,Z1354⟩,⟨Z2206,Z5695,Z2206,Z2206⟩,⟨Z2999,Z6486,Z2999,Z2999⟩⟩,⟨⟨Z557,(R (R Z4274 u20 20) u84 84),Z7508,Z557⟩,⟨Z1500,(R (R (R Z5200 u20 20) u84 84) u103 103),Z1500,Z1500⟩,⟨(R u45 Z2384 45),(R Z5858 u120 120),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 Z3265 64),Z6694,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R Z907 u20 20),Z4515,Z7774,(R Z907 u20 20)⟩,⟨(R u102 Z1756 102),(R (R (R Z5332 u20 20) u84 84) u103 103),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2578 49),Z6088,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3496,Z6839,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3845,Z7093,(R u65 Z71 65)⟩,⟨Z1199,(R Z4774 u72 72),Z1199,Z1199⟩,⟨Z1999,Z5496,Z1999,Z1999⟩,⟨(R u64 Z2855 64),Z6362,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z352 u103 103),Z4150,Z7309,(R Z352 u103 103)⟩,⟨Z1394,(R (R Z5057 u20 20) u84 84),Z1394,Z1394⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z5737 u127 127),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R Z3048 u127 127),Z6534,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R (R Z4311 u20 20) u84 84) u127 127),Z7536,(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1533 93),Z5241,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5962,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R u64 Z3282 64),Z6737,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨(R Z983 u84 84),(R Z4552 u127 127),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1817 u103 103),(R (R (R Z5362 u20 20) u84 84) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2616 113),Z6130,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3566,Z6870,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,Z7158,(R u65 Z118 65)⟩,⟨Z1229,(R (R (R Z4796 u20 20) u72 72) u84 84),Z1229,Z1229⟩,⟨(R Z2056 u38 38),(R (R Z5562 u103 103) u120 120),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2946,Z6410,Z2946,Z2946⟩⟩,⟨⟨Z406,Z4198,Z7341,Z406⟩,⟨(R u12 Z1429 12),Z5105,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2312 45),Z5777,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3067,Z6580,Z3067,Z3067⟩⟩,⟨⟨Z724,Z4378,Z7646,Z724⟩,⟨(R u93 Z1582 93),(R Z5273 u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2512 113),Z6000,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3353,Z6761,Z3353,Z3353⟩⟩,⟨⟨Z1108,(R Z4643 u103 103),Z1108,Z1108⟩,⟨(R u44 Z1833 44),(R (R (R Z5381 u20 20) u84 84) u127 127),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2676 u84 84) u120 120),Z6184,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,⟨Z3637,Z6906,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,Z7007,(R u65 Z25 65)⟩,⟨Z1145,Z4683,Z1145,Z1145⟩,⟨(R Z1869 u108 108),(R (R Z5409 u20 20) u84 84),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u102 Z2777 102),Z6222,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4010 u72 72),Z7212,(R u65 Z226 65)⟩,⟨Z1330,(R Z4846 u72 72),Z1330,Z1330⟩,⟨Z2180,Z5636,Z2180,Z2180⟩,⟨Z2987,Z6458,Z2987,Z2987⟩⟩,⟨⟨Z510,(R Z4250 u127 127),Z7491,Z510⟩,⟨(R u93 Z1488 93),Z5172,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2339 45),(R (R (R Z5834 u103 103) u120 120) u127 127),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6664,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4474,Z7735,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5316 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),Z6056,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3458,Z6819,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3806,Z7064,(R u1 Z43 1)⟩,⟨Z1179,Z4723,Z1179,Z1179⟩,⟨(R u102 Z1971 102),Z5458,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u64 Z2842 64),Z6264,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z309,(R Z4043 u72 72),Z7261,Z309⟩,⟨Z1360,(R (R Z4880 u72 72) u103 103),Z1360,Z1360⟩,⟨Z2230,(R Z5702 u120 120),Z2230,Z2230⟩,⟨Z3018,Z6498,Z3018,Z3018⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4288 u20 20) u84 84),Z7513,(R Z562 u76 76)⟩,⟨(R u29 Z1505 29),(R (R (R Z5204 u20 20) u84 84) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2395 45),(R Z5869 u120 120),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3269 64),Z6714,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R Z931 u84 84),Z4527,Z7803,(R Z931 u84 84)⟩,⟨Z1786,(R (R Z5337 u20 20) u84 84),Z1786,Z1786⟩,⟨(R u49 Z2588 49),Z6096,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3503,Z6844,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3853,Z7109,(R u1 Z90 1)⟩,⟨Z1205,(R (R Z4783 u72 72) u127 127),Z1205,Z1205⟩,⟨Z2003,(R Z5503 u120 120),Z2003,Z2003⟩,⟨Z2859,Z6370,Z2859,Z2859⟩⟩,⟨⟨Z359,Z4166,Z7314,Z359⟩,⟨Z1406,Z5070,Z1406,Z1406⟩,⟨(R u44 Z2253 44),Z5741,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3052,Z6548,Z3052,Z3052⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4322,Z7542,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1553,Z5252,Z1553,Z1553⟩,⟨(R u49 Z2493 49),Z5974,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3317,Z6743,Z3317,Z3317⟩⟩,⟨⟨Z988,(R Z4574 u120 120),Z988,Z988⟩,⟨Z1821,(R (R Z5368 u20 20) u84 84),Z1821,Z1821⟩,⟨Z2640,Z6146,Z2640,Z2640⟩,⟨Z3589,Z6876,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3889,Z7174,(R u65 Z128 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R Z4805 u72 72) u103 103),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R u109 Z2110 109),(R Z5568 u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2965,Z6418,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z441 65),Z4210,Z7353,(R u65 Z441 65)⟩,⟨Z1446,Z5117,Z1446,Z1446⟩,⟨(R u109 Z2316 109),(R Z5784 u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u44 Z3072 44),Z6588,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R Z748 u16 16),Z4402,Z7654,(R Z748 u16 16)⟩,⟨Z1606,(R (R Z5288 u103 103) u120 120),Z1606,Z1606⟩,⟨(R u113 Z2516 113),Z6012,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3373,Z6769,Z3373,Z3373⟩⟩,⟨⟨Z1119,Z4652,Z1119,Z1119⟩,⟨Z1837,(R (R (R (R Z5393 u20 20) u84 84) u103 103) u120 120),Z1837,Z1837⟩,⟨(R (R Z2680 u84 84) u120 120),Z6191,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,⟨Z3644,Z6930,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3682,Z6950,(R u1 Z7 1)⟩,⟨Z1133,(R Z4660 u120 120),Z1133,Z1133⟩,⟨Z1850,(R (R Z5398 u20 20) u84 84),Z1850,Z1850⟩,⟨(R u113 Z2719 113),Z6200,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z146 12),(R Z3983 u72 72),Z7180,(R u12 Z146 12)⟩,⟨(R u93 Z1292 93),(R (R Z4818 u72 72) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,Z5601,Z2136,Z2136⟩,⟨Z2972,Z6432,Z2972,Z2972⟩⟩,⟨⟨(R u12 Z471 12),(R Z4223 u103 103),Z7362,(R u12 Z471 12)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5132,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2321 109),(R Z5817 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6608,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u80 Z758 80),Z4426,Z7673,(R u80 Z758 80)⟩,⟨(R u80 Z1640 80),Z5300,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2523 49),Z6022,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3393,Z6777,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,Z7029,(R u65 Z30 65)⟩,⟨Z1154,Z4698,Z1154,Z1154⟩,⟨(R u102 Z1953 102),(R (R (R (R Z5414 u20 20) u84 84) u120 120) u127 127),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2795,Z6242,Z2795,Z2795⟩⟩,⟨⟨Z258,(R Z4022 u72 72),Z7233,Z258⟩,⟨Z1344,(R (R Z4858 u72 72) u127 127),Z1344,Z1344⟩,⟨(R Z2186 u108 108),Z5667,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2992,Z6472,Z2992,Z2992⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4258 u20 20) u84 84),Z7497,(R u12 Z518 12)⟩,⟨(R u93 Z1493 93),(R Z5182 u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z5849 u120 120) u127 127),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R Z3206 u128 128),Z6678,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4494,Z7746,(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1735 u38 38),(R (R (R Z5323 u20 20) u84 84) u120 120),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2555 113),Z6068,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3465,Z6825,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3821,Z7085,(R u65 Z64 65)⟩,⟨Z1187,(R (R (R Z4752 u20 20) u72 72) u84 84),Z1187,Z1187⟩,⟨(R u102 Z1976 102),(R Z5469 u120 120),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2847,Z6282,Z2847,Z2847⟩⟩,⟨⟨Z323,Z4123,Z7278,Z323⟩,⟨Z1381,(R Z4886 u72 72),Z1381,Z1381⟩,⟨(R Z2236 u108 108),(R Z5725 u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3028,Z6512,Z3028,Z3028⟩⟩,⟨⟨(R u12 Z573 12),(R (R (R Z4298 u20 20) u84 84) u120 120),Z7523,(R u12 Z573 12)⟩,⟨(R u29 Z1510 29),(R Z5227 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2412 109),Z5907,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 Z3274 64),Z6722,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4540 u120 120),Z7834,(R Z957 u20 20)⟩,⟨Z1799,(R (R (R Z5348 u20 20) u84 84) u120 120),Z1799,Z1799⟩,⟨(R u113 Z2603 113),Z6116,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3533,Z6851,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3861,Z7124,(R u1 Z101 1)⟩,⟨Z1216,(R (R (R Z4788 u20 20) u72 72) u84 84),Z1216,Z1216⟩,⟨Z2039,(R Z5543 u103 103),Z2039,Z2039⟩,⟨(R u113 Z2921 113),Z6384,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z369,Z4179,Z7333,Z369⟩,⟨Z1411,(R (R Z5078 u20 20) u84 84),Z1411,Z1411⟩,⟨(R u44 (R u12 Z2262 12) 44),(R (R Z5764 u103 103) u120 120),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨(R u64 (R u44 Z3058 44) 64),Z6558,(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4350,Z7559,(R Z692 u16 16)⟩,⟨(R u29 Z1565 29),Z5262,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2505 49),Z5986,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3327,Z6753,Z3327,Z3327⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4622 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1826 44),(R (R (R Z5374 u20 20) u84 84) u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2651 u20 20),Z6162,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3614,Z6889,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,Z6956,(R u1 Z18 1)⟩,⟨Z1137,Z4666,Z1137,Z1137⟩,⟨Z1857,(R (R (R Z5402 u20 20) u84 84) u127 127),Z1857,Z1857⟩,⟨Z2749,Z6212,Z2749,Z2749⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z3994 u72 72),Z7204,(R (R Z189 u72 72) u76 76)⟩,⟨Z1315,(R Z4824 u72 72),Z1315,Z1315⟩,⟨(R u44 Z2152 44),(R Z5613 u120 120),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2978,Z6440,Z2978,Z2978⟩⟩,⟨⟨Z495,Z4234,Z7383,Z495⟩,⟨(R u29 Z1474 29),Z5142,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2325 109),(R Z5823 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6620,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R u80 Z807 80),Z4450,Z7692,(R u80 Z807 80)⟩,⟨(R Z1654 u128 128),(R Z5308 u120 120),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2527 49),Z6036,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3427,Z6800,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3769,Z7042,(R u1 Z36 1)⟩,⟨Z1161,(R Z4711 u120 120),Z1161,Z1161⟩,⟨(R u102 Z1961 102),Z5424,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2810,Z6250,Z2810,Z2810⟩⟩,⟨⟨(R Z270 u38 38),(R Z4030 u72 72),Z7244,(R Z270 u38 38)⟩,⟨Z1349,(R Z4863 u72 72),Z1349,Z1349⟩,⟨(R u44 Z2197 44),(R Z5681 u103 103),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2996,Z6480,Z2996,Z2996⟩⟩,⟨⟨Z525,(R (R Z4266 u20 20) u84 84),Z7504,Z525⟩,⟨(R u93 Z1497 93),(R (R Z5193 u20 20) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R Z5853 u120 120),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨(R u64 Z3216 64),Z6683,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R Z904 u20 20),(R Z4510 u127 127),Z7761,(R Z904 u20 20)⟩,⟨(R u102 Z1750 102),(R (R Z5328 u20 20) u84 84),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2575,Z6082,Z2575,Z2575⟩,⟨Z3491,Z6831,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,Z7090,(R u65 Z68 65)⟩,⟨Z1196,(R Z4765 u72 72),Z1196,Z1196⟩,⟨Z1987,(R Z5490 u120 120),Z1987,Z1987⟩,⟨(R u64 Z2851 64),Z6354,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4143,Z7288,(R (R Z349 u72 72) u103 103)⟩,⟨Z1390,(R (R Z4898 u72 72) u120 120),Z1390,Z1390⟩,⟨(R Z2240 u108 108),(R Z5734 u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3035,Z6520,Z3035,Z3035⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R (R Z4306 u20 20) u84 84),Z7533,(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 Z1530 93),(R Z5234 u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z5956,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨(R u64 Z3278 64),Z6731,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z962,Z4547,Z7846,Z962⟩,⟨(R Z1813 u103 103),(R (R Z5358 u20 20) u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2613 113),Z6124,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3547,Z6858,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3878,Z7139,(R u65 Z115 65)⟩,⟨(R Z1224 u20 20),(R (R (R Z4793 u20 20) u72 72) u84 84),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R Z2052 u38 38),(R Z5550 u127 127),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u113 Z2934 113),Z6402,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4187 u127 127),Z7338,(R Z377 u16 16)⟩,⟨Z1417,(R (R Z5083 u20 20) u84 84),Z1417,Z1417⟩,⟨(R u45 Z2300 45),Z5772,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 Z3063 64),Z6570,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u80 Z709 80),(R Z4366 u127 127),Z7618,(R u80 Z709 80)⟩,⟨(R u29 Z1569 29),Z5270,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2509 113),Z5994,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3337,Z6758,Z3337,Z3337⟩⟩,⟨⟨Z1096,(R (R Z4634 u103 103) u120 120),Z1096,Z1096⟩,⟨Z1830,(R (R (R Z5378 u20 20) u84 84) u120 120),Z1830,Z1830⟩,⟨Z2662,Z6178,Z2662,Z2662⟩,⟨Z3632,Z6901,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,Z7001,(R u65 Z22 65)⟩,⟨Z1142,(R Z4672 u127 127),Z1142,Z1142⟩,⟨(R Z1866 u108 108),(R (R Z5406 u20 20) u84 84),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2760 u38 38),Z6218,(R Z2760 u38 38),(R Z2760 u38 38)⟩⟩,⟨⟨Z194,(R Z4003 u72 72),Z7209,Z194⟩,⟨Z1327,(R Z4835 u72 72),Z1327,Z1327⟩,⟨Z2171,(R Z5626 u103 103),Z2171,Z2171⟩,⟨Z2984,Z6452,Z2984,Z2984⟩⟩,⟨⟨(R Z507 u76 76),Z4243,Z7393,(R Z507 u76 76)⟩,⟨(R u93 Z1485 93),(R Z5166 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),(R Z5829 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6656,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4462,Z7725,(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5312 u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),Z6050,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3454,Z6806,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3797,Z7056,(R u1 Z40 1)⟩,⟨Z1172,(R (R Z4719 u120 120) u127 127),Z1172,Z1172⟩,⟨(R u102 Z1966 102),Z5444,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6258,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4038 u72 72),Z7257,(R Z294 u72 72)⟩,⟨Z1355,(R (R Z4876 u72 72) u103 103),Z1355,Z1355⟩,⟨Z2209,(R Z5697 u127 127),Z2209,Z2209⟩,⟨Z3005,Z6488,Z3005,Z3005⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4276 u20 20) u84 84),Z7509,(R Z559 u76 76)⟩,⟨(R u29 Z1501 29),(R (R Z5201 u20 20) u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2385 45),(R (R Z5859 u120 120) u127 127),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 Z3266 64),Z6696,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z926,(R Z4522 u103 103),Z7782,Z926⟩,⟨Z1762,(R (R Z5333 u20 20) u84 84),Z1762,Z1762⟩,⟨(R u49 Z2579 49),Z6090,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3498,Z6840,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z87,Z3847,Z7095,Z87⟩,⟨Z1200,(R Z4778 u72 72),Z1200,Z1200⟩,⟨Z2000,(R Z5498 u127 127),Z2000,Z2000⟩,⟨Z2856,Z6364,Z2856,Z2856⟩⟩,⟨⟨Z354,Z4151,Z7310,Z354⟩,⟨Z1395,Z5061,Z1395,Z1395⟩,⟨(R u44 (R u12 Z2249 12) 44),Z5738,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3049,Z6536,Z3049,Z3049⟩⟩,⟨⟨Z618,(R (R (R Z4312 u20 20) u84 84) u127 127),Z7537,Z618⟩,⟨(R u93 Z1534 93),Z5244,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2490 49),Z5964,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 Z3284 64),Z6738,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R Z984 u84 84),(R Z4558 u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1818,(R (R Z5363 u20 20) u84 84),Z1818,Z1818⟩,⟨(R u113 Z2617 113),Z6134,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3572,Z6872,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3883,Z7159,(R u65 Z125 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R (R Z4797 u20 20) u72 72) u84 84),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u102 Z2067 102),(R Z5564 u103 103),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2958,Z6412,Z2958,Z2958⟩⟩,⟨⟨(R u1 Z408 1),Z4202,Z7343,(R u1 Z408 1)⟩,⟨(R u12 Z1432 12),Z5108,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2313 109),Z5780,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u44 Z3068 44),Z6582,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R Z745 u16 16),Z4381,Z7648,(R Z745 u16 16)⟩,⟨(R u93 Z1590 93),Z5275,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2513 113),Z6006,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3357,Z6762,Z3357,Z3357⟩⟩,⟨⟨Z1111,(R (R Z4646 u103 103) u127 127),Z1111,Z1111⟩,⟨Z1834,(R (R (R Z5390 u20 20) u84 84) u103 103),Z1834,Z1834⟩,⟨(R (R Z2677 u84 84) u120 120),Z6186,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3639,Z6918,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,Z7014,(R u65 Z26 65)⟩,⟨Z1146,Z4686,Z1146,Z1146⟩,⟨(R Z1870 u108 108),(R (R Z5410 u20 20) u84 84),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u102 Z2779 102),Z6224,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4011 u72 72),Z7216,(R u65 Z232 65)⟩,⟨Z1332,(R (R Z4848 u72 72) u127 127),Z1332,Z1332⟩,⟨Z2182,(R Z5639 u120 120),Z2182,Z2182⟩,⟨Z2988,Z6460,Z2988,Z2988⟩⟩,⟨⟨(R Z511 u76 76),(R Z4251 u127 127),Z7492,(R Z511 u76 76)⟩,⟨(R u93 Z1489 93),(R Z5174 u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2356 109),(R Z5839 u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3158,Z6666,Z3158,Z3158⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4483 u103 103),Z7736,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5317 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),Z6058,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3460,Z6820,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3810,Z7066,(R u1 Z44 1)⟩,⟨Z1180,(R Z4726 u127 127),Z1180,Z1180⟩,⟨(R u102 Z1972 102),(R Z5460 u120 120),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2843,Z6270,Z2843,Z2843⟩⟩,⟨⟨Z310,(R (R Z4046 u72 72) u127 127),Z7263,Z310⟩,⟨Z1362,(R (R Z4881 u72 72) u103 103),Z1362,Z1362⟩,⟨Z2231,(R (R Z5704 u120 120) u127 127),Z2231,Z2231⟩,⟨Z3020,Z6500,Z3020,Z3020⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4292 u20 20) u84 84),Z7514,(R Z563 u76 76)⟩,⟨(R u29 Z1506 29),(R (R Z5205 u20 20) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2396 45),(R (R Z5870 u120 120) u127 127),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u64 Z3270 64),Z6715,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R Z932 u84 84),Z4530,Z7806,(R Z932 u84 84)⟩,⟨Z1787,(R (R (R Z5339 u20 20) u84 84) u127 127),Z1787,Z1787⟩,⟨(R u49 Z2589 49),Z6102,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3505,Z6845,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,Z7110,(R u1 Z91 1)⟩,⟨Z1209,(R (R (R Z4784 u20 20) u72 72) u84 84),Z1209,Z1209⟩,⟨Z2030,(R Z5507 u127 127),Z2030,Z2030⟩,⟨(R u64 Z2860 64),Z6372,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z360,Z4167,Z7315,Z360⟩,⟨Z1407,(R (R Z5073 u20 20) u84 84),Z1407,Z1407⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z5742 u127 127),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R u64 Z3053 64),Z6550,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4327,Z7543,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1554 29),(R Z5254 u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2494 49),Z5978,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3318,Z6745,Z3318,Z3318⟩⟩,⟨⟨Z1042,(R Z4575 u120 120),Z1042,Z1042⟩,⟨Z1822,(R (R (R Z5369 u20 20) u84 84) u120 120),Z1822,Z1822⟩,⟨Z2642,Z6150,Z2642,Z2642⟩,⟨Z3591,Z6878,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3935,Z7176,(R u65 Z129 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R Z4806 u72 72),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R u109 Z2115 109),(R Z5573 u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2967,Z6420,Z2967,Z2967⟩⟩,⟨⟨(R u65 Z446 65),Z4211,Z7356,(R u65 Z446 65)⟩,⟨Z1452,Z5121,Z1452,Z1452⟩,⟨(R u109 Z2317 109),(R (R Z5785 u120 120) u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3080,Z6592,Z3080,Z3080⟩⟩,⟨⟨Z750,Z4410,Z7655,Z750⟩,⟨(R u64 Z1624 64),(R Z5290 u103 103),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2517 113),Z6014,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3375,Z6771,Z3375,Z3375⟩⟩,⟨⟨Z1122,Z4654,Z1122,Z1122⟩,⟨(R u44 Z1838 44),(R (R (R Z5394 u20 20) u84 84) u103 103),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2681,Z6192,Z2681,Z2681⟩,⟨Z3645,Z6946,Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33468 ok33468)
