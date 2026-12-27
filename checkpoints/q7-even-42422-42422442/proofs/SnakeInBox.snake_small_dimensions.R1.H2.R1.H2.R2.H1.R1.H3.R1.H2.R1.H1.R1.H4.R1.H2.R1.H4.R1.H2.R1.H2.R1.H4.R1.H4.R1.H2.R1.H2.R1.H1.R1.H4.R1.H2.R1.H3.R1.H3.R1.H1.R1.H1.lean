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
private def s39039 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1024097) (lf 1108015261108060268) (lf 57349)) (node (lf 8412526040113556504708) (lf 98967321215011) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592287) (lf 109962438361118) (lf 4362592287) (lf 4362592287)) (node (lf 17114603743) (lf 138005219033096) (lf 17114603743) (lf 17114603743))) (node (node (lf 2885804043) (lf 3440941) (lf 1107975676205760544) (lf 2885804043)) (node (lf 130304007577741) (lf 954868679756505152) (lf 130304007577741) (lf 130304007577741)) (node (lf 1035945575462789314) (lf 139651399876734) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547845) (lf 1130538756333289492) (lf 16443547845) (lf 16443547845))) (node (node (lf 1220629) (lf 3473749) (lf 9076897092324469669996) (lf 1220629)) (node (lf 33538930286629) (lf 819740904289386524) (lf 33538930286629) (lf 33538930286629)) (node (lf 12322920488879407054862) (lf 1008916279371497518) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 8523735087) (lf 1062939682415673380) (lf 8523735087) (lf 8523735087))) (node (node (lf 221203) (lf 11275624600) (lf 221203) (lf 221203)) (node (lf 12416639157) (lf 1135019266484961356) (lf 12416639157) (lf 12416639157)) (node (lf 1108003719927611542) (lf 1008918480139583564) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13798732086116386390102) (lf 1130538758749208632) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 1597579) (lf 3547567) (lf 891803990382395400) (lf 1597579)) (node (lf 8486322021408760414342) (lf 864785690951942188) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 17114325167) (lf 7084369466302363254814) (lf 17114325167) (lf 17114325167)) (node (lf 106389051217826615441096736) (lf 1044920335097200652) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 9887797121270128132100) (lf 3506485) (lf 1107999865461932064) (lf 9887797121270128132100)) (node (lf 34637770711055) (lf 112163608428611) (lf 34637770711055) (lf 34637770711055)) (node (lf 5167996939) (lf 900815594528817196) (lf 5167996939) (lf 5167996939)) (node (lf 15638257863) (lf 137998776336406) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516071190661) (lf 3490139) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025301) (lf 94569275523116) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430150867) (lf 7822284277342989189172) (lf 14430150867) (lf 14430150867)) (node (lf 909393) (lf 1130531060959739942) (lf 909393) (lf 909393))) (node (node (lf 990878240020267148) (lf 123156242301024) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516147) (lf 7084261378811794538524) (lf 516147) (lf 516147)) (node (lf 1810643) (lf 9372081008709192351820) (lf 1810643) (lf 1810643)) (node (lf 140204310323383) (lf 1130538759554515012) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 11074117765) (lf 3490067) (lf 1062926485121859596) (lf 11074117765)) (node (lf 1044936280432255140) (lf 1008901980485607470) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 106115624272048) (lf 8265105202209998159902) (lf 106115624272048) (lf 106115624272048)) (node (lf 1925349) (lf 891797947900542990) (lf 1925349) (lf 1925349))) (node (node (lf 7527046286980775231620) (lf 3506491) (lf 8707800041680603316260) (lf 7527046286980775231620)) (node (lf 8781505959783715651726) (lf 1135019267223158860) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344237589254090412032012) (lf 954873083708735532) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638012073) (lf 101163324604448) (lf 15638012073) (lf 15638012073))) (node (node (lf 10256632915856606773254) (lf 3457393) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 30239992635415) (lf 1008900884732313644) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762089264516544363790356) (lf 8265006136212335362102) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577896691) (lf 936845489918836784) (lf 16577896691) (lf 16577896691))) (node (node (lf 8191210140077751713934) (lf 109961632309276) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1466539) (lf 7084333436405832597532) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 137998238859272) (lf 6510321741) (lf 6510321741)) (node (lf 1007723) (lf 138002668650576) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4765048839) (lf 3490079) (lf 738672804677025814) (lf 4765048839)) (node (lf 59926672416805) (lf 864791188510081078) (lf 59926672416805) (lf 59926672416805)) (node (lf 117111747322053) (lf 1135006073419169844) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 882790749048438804) (lf 7852597349) (lf 7852597349))) (node (node (lf 14027202701) (lf 3293511) (lf 8707908134668730171440) (lf 14027202701)) (node (lf 12953460905) (lf 1144031964036055126) (lf 12953460905) (lf 12953460905)) (node (lf 8707800064226900869260) (lf 8264952088618760306734) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792233005) (lf 138004682096672) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118209782210711) (lf 3473789) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968418967) (lf 918834389742878774) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106488855) (lf 1135017070146060352) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549861) (lf 882806690289319992) (lf 16980549861) (lf 16980549861))) (node (node (lf 55528894341157) (lf 864777994370547742) (lf 55528894341157) (lf 55528894341157)) (node (lf 8389107757) (lf 963880281889751068) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 108862053597192) (lf 16980353229) (lf 16980353229)) (node (lf 8523800687) (lf 134150821412952) (lf 8523800687) (lf 8523800687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1729451534465105984) (lf 1130537662861443182) (lf 77978150488493595035746308)) (node (lf 10847144912193109418018) (lf 13423370408) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8523341879) (lf 1134999475678314526) (lf 8523341879) (lf 8523341879)) (node (lf 17114587295) (lf 738675560435449868) (lf 17114587295) (lf 17114587295))) (node (node (lf 13624254603) (lf 3359023) (lf 1044931877552914464) (lf 13624254603)) (node (lf 8707709976289488486564) (lf 963877535526600768) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1035945575395639430) (lf 1135019267558703180) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449944167) (lf 747682760361295894) (lf 7449944167) (lf 7449944167))) (node (node (lf 46732801187861) (lf 3424599) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987297813) (lf 1008892088639291420) (lf 64324987297813) (lf 64324987297813)) (node (lf 663629) (lf 9298077843139431333934) (lf 663629) (lf 663629)) (node (lf 1144045712696983726) (lf 792724802137096230) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1269907) (lf 105564056256576) (lf 1269907) (lf 1269907)) (node (lf 12416639145) (lf 1144030863786229844) (lf 12416639145) (lf 12416639145)) (node (lf 1549291054346977364) (lf 1008923977697722454) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 17114783987) (lf 936856485035114564) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1089541) (lf 3260681) (lf 1108015258624950280) (lf 1089541)) (node (lf 128104447402149) (lf 918841537910636588) (lf 128104447402149) (lf 128104447402149)) (node (lf 35738222010401) (lf 7527136360068471586846) (lf 35738222010401) (lf 35738222010401)) (node (lf 123709958095056) (lf 1071941932861472780) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 95118293049483) (lf 3424567) (lf 1108013059601661984) (lf 95118293049483)) (node (lf 91277957943850287122169870) (lf 117661166649411) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15772246155) (lf 8264952087519248678956) (lf 15772246155) (lf 15772246155)) (node (lf 16040911015) (lf 1071941933532561430) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108525670533) (lf 3408225) (lf 117108525670533) (lf 117108525670533)) (node (lf 6936804533563976614036) (lf 13423149208) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134419) (lf 9371810779537410097204) (lf 14430134419) (lf 14430134419)) (node (lf 7315726417) (lf 1130534359494672422) (lf 7315726417) (lf 7315726417))) (node (node (lf 1302559) (lf 138551552573564) (lf 1302559) (lf 1302559)) (node (lf 1007667) (lf 7895918118056491204636) (lf 1007667) (lf 1007667)) (node (lf 1827027) (lf 9298167937122211463254) (lf 1827027) (lf 1827027)) (node (lf 16577896633) (lf 138001997561926) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 13221798021) (lf 3277079) (lf 1107963581577822222) (lf 13221798021)) (node (lf 11745468587) (lf 819754099167117364) (lf 11745468587) (lf 11745468587)) (node (lf 614467) (lf 9372080983420424912926) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 1130531059349127182) (lf 1925351) (lf 1925351))) (node (node (lf 3154239495) (lf 3408193) (lf 1062939679261392932) (lf 3154239495)) (node (lf 3288719405) (lf 963886874261880899) (lf 3288719405) (lf 3288719405)) (node (lf 130305886871749) (lf 1144024268058640428) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 138001863180320) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615582834835) (lf 3162487) (lf 100615582834835) (lf 100615582834835)) (node (lf 93694038668630720082395158) (lf 864786796167823406) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510330671253) (lf 1008916279908368438) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880243) (lf 1044931880975925296) (lf 16577880243) (lf 16577880243))) (node (node (lf 53330676293661) (lf 963856087936163868) (lf 53330676293661) (lf 53330676293661)) (node (lf 2056363) (lf 8264952078723155656732) (lf 2056363) (lf 2056363)) (node (lf 8389369941) (lf 137998775795720) (lf 8389369941) (lf 8389369941)) (node (lf 2056427) (lf 1071971070926241872) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11208417415) (lf 3195173) (lf 891795194289324054) (lf 11208417415)) (node (lf 90673421238059478307651620) (lf 918834384642531382) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 117111747289221) (lf 1008906383364194358) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 936833944576983060) (lf 7315693637) (lf 7315693637))) (node (node (lf 13960085646) (lf 3440973) (lf 9076861034940148318264) (lf 13960085646)) (node (lf 3691405331) (lf 1135030259721961539) (lf 3691405331) (lf 3691405331)) (node (lf 5436432455) (lf 900819992709611566) (lf 5436432455) (lf 5436432455)) (node (lf 139104127590573) (lf 135248185573408) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7896026202252887867526) (lf 3383707) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 109964048924736) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003799) (lf 8265060184905422045248) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443547829) (lf 936849887965347896) (lf 16443547829) (lf 16443547829))) (node (node (lf 99517413531813) (lf 918821190502998046) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953559197) (lf 7822338307344378200092) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 10402594824) (lf 1826911) (lf 1826911)) (node (lf 140203773386943) (lf 1130533264412213352) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1130538762775740532) (lf 1335429)) (node (lf 96218610196615) (lf 117660831776854) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953575607) (lf 8264916051025648255006) (lf 12953575607) (lf 12953575607)) (node (lf 6510338081) (lf 828747552983023628) (lf 6510338081) (lf 6510338081))) (node (node (lf 1155085) (lf 3506479) (lf 1062950674377408544) (lf 1155085)) (node (lf 8707709976289488437388) (lf 1008913531800387648) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035269) (lf 1008923975550238806) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986864231) (lf 882790749182656534) (lf 7986864231) (lf 7986864231))) (node (node (lf 86321931657363) (lf 3178841) (lf 86321931657363) (lf 86321931657363)) (node (lf 93091568025198314593222676) (lf 810734804546256926) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027432137) (lf 9298122879135705120814) (lf 14027432137) (lf 14027432137)) (node (lf 1144045712696983726) (lf 1130511269750145062) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 51129505521677) (lf 13423018051) (lf 51129505521677) (lf 51129505521677)) (node (lf 101716973658265) (lf 1135030261601239136) (lf 101716973658265) (lf 101716973658265)) (node (lf 778333) (lf 1144037464077221984) (lf 778333) (lf 778333)) (node (lf 17114783959) (lf 1130531062973005892) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 4630585349) (lf 3490059) (lf 1107962482066194444) (lf 4630585349)) (node (lf 101716705222821) (lf 1135001675037114412) (lf 101716705222821) (lf 101716705222821)) (node (lf 4362543137) (lf 9298023791147809767454) (lf 4362543137) (lf 4362543137)) (node (lf 942181) (lf 698140415144149006) (lf 942181) (lf 942181))) (node (node (lf 13758472325) (lf 3211577) (lf 7674593222366639472676) (lf 13758472325)) (node (lf 131403519221903) (lf 138551887888451) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928551710789) (lf 900825490133614636) (lf 59928551710789) (lf 59928551710789)) (node (lf 9076870068535266164902) (lf 1107970730551590934) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7822230220957885309074) (lf 3309923) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857884217955877012) (lf 123156577845344) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135158341) (lf 1144024268595511348) (lf 64327135158341) (lf 64327135158341)) (node (lf 7315529777) (lf 828759098861748272) (lf 7315529777) (lf 7315529777))) (node (node (lf 86441664369572614550798350) (lf 711654507528044572) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1548467) (lf 109962438344732) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 90170356359204) (lf 1728715) (lf 1728715)) (node (lf 135256306679992) (lf 1130533262130511942) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 1543577607) (lf 3440925) (lf 747678904554356756) (lf 1543577607)) (node (lf 15772016811) (lf 109963242922036) (lf 15772016811) (lf 15772016811)) (node (lf 1663171) (lf 1135001675372658732) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 1130485979774369812) (lf 1990891) (lf 1990891))) (node (node (lf 11745222795) (lf 3178821) (lf 7231952435987167510576) (lf 11745222795)) (node (lf 97318524526761) (lf 1135023662652096579) (lf 97318524526761) (lf 97318524526761)) (node (lf 130306155323589) (lf 8265096202707324796972) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 114359611818016) (lf 16040943787) (lf 16040943787))) (node (node (lf 118208171548823) (lf 3342711) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669491) (lf 1144009973065302062) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269653364884) (lf 9298077847537477845046) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329169461) (lf 1130533260654116912) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1297089473536073756) (lf 1134996726765027356) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 4362575925) (lf 900825489059872796) (lf 4362575925) (lf 4362575925)) (node (lf 8389369885) (lf 137999849668616) (lf 8389369885) (lf 8389369885)) (node (lf 139104664527069) (lf 127553751547992) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 145136138895364) (lf 3162407) (lf 1071939182068498454) (lf 145136138895364)) (node (lf 130304007577771) (lf 1135007172595253302) (lf 130304007577771) (lf 130304007577771)) (node (lf 8412670170696942895236) (lf 1008911880922333248) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 137998642118676) (lf 6778560549) (lf 6778560549))) (node (node (lf 3422740499) (lf 3359055) (lf 9076861042636729712710) (lf 3422740499)) (node (lf 16308936883) (lf 1144037459110920259) (lf 16308936883) (lf 16308936883)) (node (lf 7449747471) (lf 900825490267832366) (lf 7449747471) (lf 7449747471)) (node (lf 1067481769849749676) (lf 828752501791981604) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 101165338640532) (lf 3506559) (lf 101165338640532) (lf 101165338640532)) (node (lf 9076653868811560468630) (lf 1008911879848591424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151126) (lf 9298113881832055013440) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664330421) (lf 138001058037816) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 125905424130181) (lf 1008893184392585246) (lf 125905424130181) (lf 125905424130181)) (node (lf 16980091061) (lf 8265105201110486532124) (lf 16980091061) (lf 16980091061)) (node (lf 6510338079) (lf 138004279394312) (lf 6510338079) (lf 6510338079)) (node (lf 1148555359906676926) (lf 1130537662458789992) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 891795194289242120) (lf 1335431)) (node (lf 127005875364007) (lf 138549740724348) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292335) (lf 9297942726354516951070) (lf 12819292335) (lf 12819292335)) (node (lf 6510288977) (lf 1130512367516958732) (lf 6510288977) (lf 6510288977))) (node (node (lf 42333143932933) (lf 3375413) (lf 936856480001851424) (lf 42333143932933)) (node (lf 26941189316623) (lf 1144019866924613667) (lf 26941189316623) (lf 26941189316623)) (node (lf 127556839325892) (lf 1144037461929738336) (lf 127556839325892) (lf 127556839325892)) (node (lf 7986798631) (lf 1130512368188047382) (lf 7986798631) (lf 7986798631))) (node (node (lf 117108525670547) (lf 3359067) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702322573461) (lf 963857191877132318) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728595) (lf 7084369478396991160372) (lf 1728595) (lf 1728595)) (node (lf 7449976881) (lf 1130517866820010022) (lf 7449976881) (lf 7449976881))) (node (node (lf 85837127663780156267462668) (lf 116558433779779) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953526441) (lf 6346391615862070296604) (lf 12953526441) (lf 12953526441)) (node (lf 1007691) (lf 8265105227498765598796) (lf 1007691) (lf 1007691)) (node (lf 16577650871) (lf 1130534361507938372) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2483200005) (lf 3293453) (lf 792710506137124876) (lf 2483200005)) (node (lf 828759099802173604) (lf 109962840096803) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 869299194305118384) (lf 1144024267119116318) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 843843) (lf 792718756098211854) (lf 843843) (lf 843843))) (node (node (lf 95118293049477) (lf 3359035) (lf 7674728330355460833316) (lf 95118293049477)) (node (lf 131403384938639) (lf 954875276826345539) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 8265006130714777223212) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257833) (lf 137999849668640) (lf 15638257833) (lf 15638257833))) (node (node (lf 1237015) (lf 3260777) (lf 1237015) (lf 1237015)) (node (lf 34638441930791) (lf 864785696656195628) (lf 34638441930791) (lf 34638441930791)) (node (lf 48933972254741) (lf 9371954894725486215220) (lf 48933972254741) (lf 48933972254741)) (node (lf 663601) (lf 882802292242808880) (lf 663601) (lf 663601))) (node (node (lf 855771350710796430) (lf 819740898585133084) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564851) (lf 1134999475544096796) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 130852286586990) (lf 1663131) (lf 1663131)) (node (lf 16376463544) (lf 1130537660177088582) (lf 16376463544) (lf 16376463544)))) (node (node (node (lf 2617368583) (lf 3359007) (lf 8707655917696434176020) (lf 2617368583)) (node (lf 26941055131661) (lf 1008905283517022260) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734412128261) (lf 1135002774884286510) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990819) (lf 1130494775867523092) (lf 1990819) (lf 1990819))) (node (node (lf 783713206178758790) (lf 3342661) (lf 8781478938181588418608) (lf 783713206178758790)) (node (lf 12953460911) (lf 1008923975214694486) (lf 12953460911) (lf 12953460911)) (node (lf 121509793800333) (lf 9371954890327439704108) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693613) (lf 138004279394336) (lf 7315693613) (lf 7315693613))) (node (node (lf 100615985488019) (lf 3375485) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107859607) (lf 1008905282778824756) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 918844288031883328) (lf 1761367) (lf 1761367)) (node (lf 16443662549) (lf 1098975076504469552) (lf 16443662549) (lf 16443662549))) (node (node (lf 1368227) (lf 774708756708950046) (lf 1368227) (lf 1368227)) (node (lf 4094074925) (lf 8265006121918684200988) (lf 4094074925) (lf 4094074925)) (node (lf 15101304989) (lf 101165472088072) (lf 15101304989) (lf 15101304989)) (node (lf 1139548161054572732) (lf 138004547862616) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 17716813830) (lf 3309863) (lf 891795195497594902) (lf 17716813830)) (node (lf 103915728511141) (lf 109964250579008) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839052807) (lf 116561655693396) (lf 5839052807) (lf 5839052807)) (node (lf 15638241445) (lf 1130533258775068692) (lf 15638241445) (lf 15638241445))) (node (node (lf 14161191059) (lf 3539279) (lf 1108015258624950360) (lf 14161191059)) (node (lf 1482805) (lf 1144052856904466556) (lf 1482805) (lf 1482805)) (node (lf 6375923727) (lf 8265006131814288850990) (lf 6375923727) (lf 6375923727)) (node (lf 1957999) (lf 936838892849070116) (lf 1957999) (lf 1957999))) (node (node (lf 12349284500) (lf 107212853936156) (lf 12349284500) (lf 12349284500)) (node (lf 171527639580724) (lf 138551888117884) (lf 171527639580724) (lf 171527639580724)) (node (lf 135804116066455) (lf 9371909865326282195008) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975260727) (lf 1071957876786708536) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 6641602578041397330052) (lf 1135014319085289502) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9298023808193998979228) (lf 9372080982320913285148) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1040479) (lf 138004682096648) (lf 1040479) (lf 1040479)) (node (lf 8523849793) (lf 1130534364192292972) (lf 8523849793) (lf 8523849793)))))) (node (node (node (node (node (lf 155653) (lf 1024065) (lf 1108015258960576620) (lf 155653)) (node (lf 1368103) (lf 100066833752118) (lf 1368103) (lf 1368103)) (node (lf 8523358271) (lf 918826693564137502) (lf 8523358271) (lf 8523358271)) (node (lf 15101321375) (lf 698139315498287116) (lf 15101321375) (lf 15101321375))) (node (node (lf 80396297311661228071944203) (lf 3457325) (lf 1107976775717404704) (lf 80396297311661228071944203)) (node (lf 130304812884133) (lf 954870336271843392) (lf 130304812884133) (lf 130304812884133)) (node (lf 963880284776317062) (lf 954875282463555660) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547813) (lf 85222217744406) (lf 16443547813) (lf 16443547813))) (node (node (lf 29139004465171) (lf 3539285) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339638464533) (lf 864776900563173404) (lf 31339638464533) (lf 31339638464533)) (node (lf 12322920488879004368910) (lf 1135017068938100782) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 140203773485231) (lf 1071946881670430756) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 221195) (lf 107214464548916) (lf 221195) (lf 221195)) (node (lf 106115288719513) (lf 1144026465739718732) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108007568553853078) (lf 1135019269706186828) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13798732086116386258998) (lf 891820488761327684) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 1335443) (lf 3178761) (lf 1062946276330831880) (lf 1335443)) (node (lf 8486322024707295297670) (lf 109962706837548) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114325151) (lf 900819991635869726) (lf 17114325151) (lf 17114325151)) (node (lf 123709958095056) (lf 1130531059214909452) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 10537246859) (lf 3522869) (lf 130849266401312) (lf 10537246859)) (node (lf 61026049777679) (lf 116561655005251) (lf 61026049777679) (lf 61026049777679)) (node (lf 614411) (lf 8264925065921484406828) (lf 614411) (lf 614411)) (node (lf 15638257831) (lf 1044920335768289302) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108257235077) (lf 3539291) (lf 117108257235077) (lf 117108257235077)) (node (lf 103915996881045) (lf 95668787150894) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309199059) (lf 7896071253637961613364) (lf 16309199059) (lf 16309199059)) (node (lf 909361) (lf 1062940781927301158) (lf 909361) (lf 909361))) (node (node (lf 990895282651873428) (lf 123155503644739) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1007679) (lf 900806797361922076) (lf 1007679) (lf 1007679)) (node (lf 1810635) (lf 9298167936022699835476) (lf 1810635) (lf 1810635)) (node (lf 140204310192311) (lf 936857584546742342) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13221601413) (lf 3522835) (lf 8707908114877520871436) (lf 13221601413)) (node (lf 1400875) (lf 1135002771931029550) (lf 1400875) (lf 1400875)) (node (lf 106115490054320) (lf 9371909846634584522782) (lf 106115490054320) (lf 106115490054320)) (node (lf 1990885) (lf 936833944174329870) (lf 1990885) (lf 1990885))) (node (node (lf 1171471) (lf 3522875) (lf 8781587017975575740452) (lf 1171471)) (node (lf 8781505959233624260750) (lf 1135019264605519939) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947084) (lf 963880282963492908) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1049465172316979368) (lf 107756703186971) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10256777031044682629126) (lf 3482023) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 65424633258007) (lf 1135001674298916908) (lf 65424633258007) (lf 65424633258007)) (node (lf 102762974726248130400632852) (lf 9298023804341949300790) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662547) (lf 1130517867491098672) (lf 16443662547) (lf 16443662547))) (node (node (lf 35736342749213) (lf 109964250284060) (lf 35736342749213) (lf 35736342749213)) (node (lf 1466523) (lf 900815593455075356) (lf 1466523) (lf 1466523)) (node (lf 8389402717) (lf 85222083428360) (lf 8389402717) (lf 8389402717)) (node (lf 2072827) (lf 1130531063778312272) (lf 2072827) (lf 2072827)))) (node (node (node (lf 10134610055) (lf 3522847) (lf 747680004065984534) (lf 10134610055)) (node (lf 59926672416781) (lf 878307492667850806) (lf 59926672416781) (lf 59926672416781)) (node (lf 112713432342661) (lf 1144013272673927220) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 1130511268542185492) (lf 7047258181) (lf 7047258181))) (node (node (lf 11812323468) (lf 3342663) (lf 8781713125362212110384) (lf 11812323468)) (node (lf 864788446912544936) (lf 1144031961552699459) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8707854109071898132620) (lf 9297969756748374245422) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127639757) (lf 134150821412896) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 6715326495144419672198) (lf 3506557) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642742935) (lf 1008906382290452534) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426915254295) (lf 1144024269400817728) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980549845) (lf 1130511270958104632) (lf 16980549845) (lf 16980549845))) (node (node (lf 10773132750418740527108) (lf 878307491057238046) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8389107741) (lf 1008916278163537948) (lf 8389107741) (lf 8389107741)) (node (lf 14832738461) (lf 138001997414408) (lf 14832738461) (lf 14832738461)) (node (lf 115457101795695841518534718) (lf 138005084799064) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1106053) (lf 3162371) (lf 1108016360619688046) (lf 1106053)) (node (lf 10847144907794593103878) (lf 112161460944931) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4228243487) (lf 1144006674933071902) (lf 4228243487) (lf 4228243487)) (node (lf 1144037465621446814) (lf 1130494775330652172) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 11476787339) (lf 3408175) (lf 1062946276330831904) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 1008911876090232867) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912455614661) (lf 1144026466813460556) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986815079) (lf 1130494776001740822) (lf 7986815079) (lf 7986815079))) (node (node (lf 10182836931262867980292) (lf 3473751) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93089501971846011145191444) (lf 1134992878205894684) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 794705) (lf 8265096203806836424750) (lf 794705) (lf 794705)) (node (lf 131407344877742) (lf 1130500274633703462) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1269899) (lf 105563317362752) (lf 1269899) (lf 1269899)) (node (lf 12416639129) (lf 1008923974476496982) (lf 12416639129) (lf 12416639129)) (node (lf 189121973370964) (lf 1135024767264325718) (lf 189121973370964) (lf 189121973370964)) (node (lf 16577880279) (lf 1130517868833275972) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 872488965) (lf 3293449) (lf 8707502790911056789516) (lf 872488965)) (node (lf 101716705222823) (lf 963864884029186092) (lf 101716705222823) (lf 101716705222823)) (node (lf 35738221944865) (lf 7822284265248361283614) (lf 35738221944865) (lf 35738221944865)) (node (lf 15101313232) (lf 1130534357749841932) (lf 15101313232) (lf 15101313232))) (node (node (lf 112710479093899) (lf 3473719) (lf 1108015258624950304) (lf 112710479093899)) (node (lf 97318524510351) (lf 117661167542358) (lf 97318524510351) (lf 97318524510351)) (node (lf 1053954476615417994) (lf 7084369473998944649260) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577781959) (lf 1130534358420930582) (lf 16577781959) (lf 16577781959))) (node (node (lf 117110136283269) (lf 3514795) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424759972) (lf 112161461567564) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8929188018558074372242) (lf 918844287226576948) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7315726385) (lf 1130537658029604902) (lf 7315726385) (lf 7315726385))) (node (node (lf 18144022421519) (lf 139648178307139) (lf 18144022421519) (lf 18144022421519)) (node (lf 1007659) (lf 8264852999531353325596) (lf 1007659) (lf 1007659)) (node (lf 1827019) (lf 9371954913417183887446) (lf 1827019) (lf 1827019)) (node (lf 16577798329) (lf 1044943975603830854) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 882795696851353733) (lf 3326231) (lf 7674584203072756809742) (lf 882795696851353733)) (node (lf 11611234443) (lf 864790095440904244) (lf 11611234443) (lf 11611234443)) (node (lf 680003) (lf 864785697729937452) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 1062934733740933134) (lf 1990887) (lf 1990887))) (node (node (lf 3154370575) (lf 3440961) (lf 9076861023945032040484) (lf 3154370575)) (node (lf 4362477615) (lf 963886881576763476) (lf 4362477615) (lf 4362477615)) (node (lf 112713566560397) (lf 7822338316140471222316) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726091) (lf 108856349032475) (lf 15906726091) (lf 15906726091))) (node (node (lf 118207768879251) (lf 3211639) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730989123407855638) (lf 963865987970154542) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 1135017069474971702) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056519836713138) (lf 1130531061630828592) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1297071879269629980) (lf 1008895937198424092) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 2056347) (lf 7084369465202851627036) (lf 2056347) (lf 2056347)) (node (lf 6241820701) (lf 10402136072) (lf 6241820701) (lf 6241820701)) (node (lf 2072701) (lf 1130534362313244752) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13355901063) (lf 3260709) (lf 82469277925398) (lf 13355901063)) (node (lf 90673421238059478307651596) (lf 954863182198366262) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8412670172896167502018) (lf 109964049055808) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693605) (lf 1130517865612050452) (lf 7315693605) (lf 7315693605))) (node (node (lf 13960085644) (lf 3457357) (lf 891820484265033796) (lf 13960085644)) (node (lf 7717969971) (lf 1135030264486920288) (lf 7717969971) (lf 7717969971)) (node (lf 6376005703) (lf 8264961095818015064110) (lf 6376005703) (lf 6376005703)) (node (lf 139104127393965) (lf 138005219033120) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7896026205551489900678) (lf 3408255) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651925142) (lf 918839887301017664) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 9298077853035035983936) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443416757) (lf 936849885817864248) (lf 16443416757) (lf 16443416757))) (node (node (lf 95119098552453) (lf 954849988058832926) (lf 95119098552453) (lf 95119098552453)) (node (lf 16980123837) (lf 8265060165114212745244) (lf 16980123837) (lf 16980123837)) (node (lf 6510338135) (lf 8255111176) (lf 6510338135) (lf 6510338135)) (node (lf 1148555360443678942) (lf 1071984265065775208) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1062926485121237000) (lf 1597573)) (node (lf 127005338443943) (lf 123156577935456) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953575599) (lf 7084333437505344225310) (lf 12953575599) (lf 12953575599)) (node (lf 6510321753) (lf 882790748511567884) (lf 6510321753) (lf 6510321753))) (node (node (lf 24740957888523) (lf 3522863) (lf 1071957873766367264) (lf 24740957888523)) (node (lf 1433647) (lf 1135012670153392192) (lf 1433647) (lf 1433647)) (node (lf 1044949476249747652) (lf 1135024765116842070) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449927751) (lf 882787998591647766) (lf 7449927751) (lf 7449927751))) (node (node (lf 99516071190675) (lf 3211609) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973740197) (lf 819742003801014302) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101206733) (lf 9298167915131978907694) (lf 15101206733) (lf 15101206733)) (node (lf 7449976937) (lf 891803996086911014) (lf 7449976937) (lf 7449976937))) (node (node (lf 85835946946058649289785356) (lf 13423370392) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12416622761) (lf 1144037460855996512) (lf 12416622761) (lf 12416622761)) (node (lf 1007709) (lf 1144052857240010876) (lf 1007709) (lf 1007709)) (node (lf 17114783927) (lf 1062957274601717828) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1409392645) (lf 3522827) (lf 7674584201973245181964) (lf 1409392645)) (node (lf 128104984289445) (lf 1144008871808360492) (lf 128104984289445) (lf 128104984289445)) (node (lf 4362477601) (lf 9371810767442782191646) (lf 4362477601) (lf 4362477601)) (node (lf 827459) (lf 137998239006734) (lf 827459) (lf 827459))) (node (node (lf 11611119757) (lf 3277113) (lf 7674638258362913259556) (lf 11611119757)) (node (lf 131403384971431) (lf 138551888470140) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551710733) (lf 7527136367765052981292) (lf 59928551710733) (lf 59928551710733)) (node (lf 1908841) (lf 1130538756467507222) (lf 1908841) (lf 1908841))) (node (node (lf 7822230218758660702340) (lf 3342691) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424645268) (lf 138549740634236) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 46734814781461) (lf 8265060178308352278580) (lf 46734814781461) (lf 46734814781461)) (node (lf 860241) (lf 828759096714264624) (lf 860241) (lf 860241))) (node (node (lf 86441664369572064459407374) (lf 878288799225069596) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548459) (lf 918826693429919772) (lf 1548459) (lf 1548459)) (node (lf 2056403) (lf 107762542403652) (lf 2056403) (lf 2056403)) (node (lf 16510779576) (lf 1071965573368102982) (lf 16510779576) (lf 16510779576)))) (node (node (node (lf 2617319431) (lf 3473693) (lf 1071938082556870676) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 109964250480692) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728707) (lf 109962841096238) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 81372115107860) (lf 1925315) (lf 1925315))) (node (node (lf 10671480967) (lf 3195205) (lf 7674674293757002055728) (lf 10671480967)) (node (lf 106114751783085) (lf 1135023667417153620) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724033677) (lf 8265105209906579554348) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023324234301610) (lf 10402594848) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 100615582834823) (lf 3449251) (lf 100615582834823) (lf 100615582834823)) (node (lf 105015777091751) (lf 819754098428919860) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098995421161226388) (lf 9298167919530025418806) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13724936101522781798484) (lf 1071953478740197424) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 303139) (lf 1134992876326379548) (lf 303139) (lf 303139)) (node (lf 4362575917) (lf 7527136358968959959068) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 96767425511432) (lf 15101305045) (lf 15101305045)) (node (lf 139104664395965) (lf 138004279394392) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 145136138895364) (lf 3211559) (lf 1107967979624333334) (lf 145136138895364)) (node (lf 95119232770189) (lf 1135007169977540662) (lf 95119232770189) (lf 95119232770189)) (node (lf 8412670172895966150788) (lf 1135012670488936512) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 1044920335634071572) (lf 15906709733) (lf 15906709733))) (node (node (lf 82814444134824463330082835) (lf 3408207) (lf 8781695128555888640080) (lf 82814444134824463330082835)) (node (lf 12282388627) (lf 1144037463741677664) (lf 12282388627) (lf 12282388627)) (node (lf 7449698375) (lf 7527136368864564609070) (lf 7449698375) (lf 7449698375)) (node (lf 1135037413930401964) (lf 882795697320525860) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10268885140) (lf 3539327) (lf 10268885140) (lf 10268885140)) (node (lf 1515577) (lf 1135012669415194688) (lf 1515577) (lf 1515577)) (node (lf 103367511432038389123694614) (lf 9371900858127027437632) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9298262528114529304756) (lf 1130531062167699512) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 99517413499013) (lf 1008913529518686238) (lf 99517413499013) (lf 99517413499013)) (node (lf 12684992669) (lf 9371909845535072895004) (lf 12684992669) (lf 12684992669)) (node (lf 778327) (lf 129752774836232) (lf 778327) (lf 778327)) (node (lf 9408965512754617893054) (lf 1108013062084804712) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 130849265942536) (lf 1597575)) (node (lf 6715398561535624495238) (lf 138551552704636) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12819292319) (lf 7084360459103108497438) (lf 12819292319) (lf 12819292319)) (node (lf 53332287299617) (lf 936833944040112140) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 42334217805837) (lf 3391797) (lf 1107993268392067104) (lf 42334217805837)) (node (lf 61026184060967) (lf 1144019869408149568) (lf 61026184060967) (lf 61026184060967)) (node (lf 127557309112518) (lf 1144052855092527228) (lf 127557309112518) (lf 127557309112518)) (node (lf 6912794663) (lf 936833944711200790) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321931657349) (lf 3391835) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916265447589) (lf 1008893188150919198) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839167571) (lf 8264961099116549947444) (lf 5839167571) (lf 5839167571)) (node (lf 909417) (lf 91269867700262) (lf 909417) (lf 909417))) (node (node (lf 103914386137229) (lf 116561320018004) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953526425) (lf 6420178592157042720796) (lf 12953526425) (lf 12953526425)) (node (lf 614427) (lf 9371909871923351961676) (lf 614427) (lf 614427)) (node (lf 140204310421719) (lf 1098986071620747332) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 4630683653) (lf 3162383) (lf 882782498684698636) (lf 4630683653)) (node (lf 1044931881915957412) (lf 109962841055278) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 869299194305118384) (lf 8265060166213724373022) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 843811) (lf 828747553117241358) (lf 843811) (lf 843811))) (node (node (lf 112710479093893) (lf 3391803) (lf 7674737337554715590692) (lf 112710479093893)) (node (lf 131404458745999) (lf 954875284275494988) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928820162573) (lf 9298023798844391161900) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108608430249) (lf 96767425511456) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 30238650327059) (lf 3309929) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339772698647) (lf 109962706747436) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327403610133) (lf 9372080995515052818484) (lf 64327403610133) (lf 64327403610133)) (node (lf 13577299093589848621104) (lf 1130511270421233712) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 999886538786652302) (lf 864780749122306076) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564843) (lf 1144006674798854172) (lf 1564843) (lf 1564843)) (node (lf 9224371956932425629850) (lf 85221546491912) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1024123) (lf 1107994370387132486) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4764852231) (lf 3408159) (lf 1044916484390453268) (lf 4764852231)) (node (lf 24741897609229) (lf 1008905279020490804) (lf 24741897609229) (lf 24741897609229)) (node (lf 11953868503918561476612) (lf 109963243749428) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 8929278100447367282850) (lf 792718756500865044) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11879440525) (lf 3162439) (lf 8707755012281399296048) (lf 11879440525)) (node (lf 106114751766697) (lf 1008923970718318659) (lf 106114751766697) (lf 106114751766697)) (node (lf 130305886822541) (lf 9372080991117006307372) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501005) (lf 129752774836256) (lf 8389501005) (lf 8389501005))) (node (node (lf 118208171532435) (lf 3391869) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669479) (lf 1135006072345428020) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106587207) (lf 954873085050912832) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443662517) (lf 1130537658700693552) (lf 16443662517) (lf 16443662517))) (node (node (lf 1400995) (lf 774706001822973982) (lf 1400995) (lf 1400995)) (node (lf 4094074909) (lf 9298023790048298139676) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 138001057775624) (lf 14832804045) (lf 14832804045)) (node (lf 1139548160517701820) (lf 130852286480472) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 17716813828) (lf 3326247) (lf 9076861016248450646038) (lf 17716813828)) (node (lf 97318390243469) (lf 918839882200670272) (lf 97318390243469) (lf 97318390243469)) (node (lf 12027736550504384708614) (lf 117661167321174) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443613413) (lf 1071941933398343700) (lf 16443613413) (lf 16443613413))) (node (node (lf 12013723795) (lf 3375445) (lf 8781713156148537688168) (lf 12013723795)) (node (lf 31339638579237) (lf 711654513232298012) (lf 31339638579237) (lf 31339638579237)) (node (lf 7449665551) (lf 9298023799943902789678) (lf 7449665551) (lf 7449665551)) (node (lf 1040495) (lf 1130517866685792292) (lf 1040495) (lf 1040495))) (node (node (lf 1269787) (lf 86871619690526) (lf 1269787) (lf 1269787)) (node (lf 171528109367350) (lf 139651399745662) (lf 171528109367350) (lf 171528109367350)) (node (lf 1108007568553951430) (lf 9298167925027583557696) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 65428660084791) (lf 1071957874639224888) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 8412526040113757855906) (lf 1144003926154002462) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1564735) (lf 783718704742776862) (lf 1564735) (lf 1564735)) (node (lf 778271) (lf 134150821412872) (lf 778271) (lf 778271)) (node (lf 1040481) (lf 1099008061853302892) (lf 1040481) (lf 1040481)))))) (node (node (node (node (node (lf 155655) (lf 8389402689) (lf 1130538762238869612) (lf 155655)) (node (lf 56628540203047) (lf 105564391891008) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228309039) (lf 963862689837924382) (lf 4228309039) (lf 4228309039)) (node (lf 17114587351) (lf 1130484879725854732) (lf 17114587351) (lf 17114587351))) (node (node (lf 9597722763) (lf 3506477) (lf 828759092217905184) (lf 9597722763)) (node (lf 130303739076749) (lf 963875884313002048) (lf 130303739076749) (lf 130303739076749)) (node (lf 1035937878814244998) (lf 963882481718313036) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15369543845) (lf 82471626735638) (lf 15369543845) (lf 15369543845))) (node (node (lf 46731190509587) (lf 3359063) (lf 46731190509587) (lf 46731190509587)) (node (lf 64325255864357) (lf 109961633005596) (lf 64325255864357) (lf 64325255864357)) (node (lf 1712209) (lf 1144024268192858158) (lf 1712209) (lf 1712209)) (node (lf 140203773452463) (lf 1098968479434702884) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1286299) (lf 100065759223862) (lf 1286299) (lf 1286299)) (node (lf 12953526455) (lf 1008922874964869204) (lf 12953526455) (lf 12953526455)) (node (lf 9076798001593970114710) (lf 1144026468960944204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13798700558169410289718) (lf 891820486613844036) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1597587) (lf 3211529) (lf 1071957873766367240) (lf 1597587)) (node (lf 97318121824421) (lf 109964250415148) (lf 97318121824421) (lf 97318121824421)) (node (lf 1581121) (lf 8264961087021922041886) (lf 1581121) (lf 1581121)) (node (lf 123709958095056) (lf 1062934733606715404) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 11610988683) (lf 3359031) (lf 135247849783328) (lf 11610988683)) (node (lf 91276186993368266130636814) (lf 116561655914580) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15772262603) (lf 7084360466799689891884) (lf 15772262603) (lf 15772262603)) (node (lf 16577847527) (lf 1130531059885998102) (lf 16577847527) (lf 16577847527))) (node (node (lf 117110136316053) (lf 3318163) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702859460773) (lf 100066833662006) (lf 134702859460773) (lf 134702859460773)) (node (lf 14295916691) (lf 8265006135112823734324) (lf 14295916691) (lf 14295916691)) (node (lf 7449747505) (lf 1130533259983028262) (lf 7449747505) (lf 7449747505))) (node (node (lf 990895282651873420) (lf 138549405089916) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 417835) (lf 7526983236581629083676) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 9371954912317672259668) (lf 2056413) (lf 2056413)) (node (lf 9372058511608756486326) (lf 1130517868967493702) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 11074183301) (lf 3195157) (lf 8781713105571002810380) (lf 11074183301)) (node (lf 3154485291) (lf 1144009971319988270) (lf 3154485291) (lf 3154485291)) (node (lf 565315) (lf 9298167906335885885470) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 85221681332238) (lf 1876163) (lf 1876163))) (node (node (lf 25840603750411) (lf 3350935) (lf 9002947946860493013028) (lf 25840603750411)) (node (lf 1450033) (lf 1144026463994478659) (lf 1450033) (lf 1450033)) (node (lf 100344827939107644646129676) (lf 1008916279237279788) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1925227) (lf 107762541953056) (lf 1925227) (lf 1925227))) (node (node (lf 10256777044238822162438) (lf 3195253) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638307581975) (lf 1144008873553674284) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726246480931749908) (lf 9371810780636921724982) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662515) (lf 96767425839152) (lf 16443662515) (lf 16443662515))) (node (node (lf 53328528793629) (lf 918820090991370268) (lf 53328528793629) (lf 53328528793629)) (node (lf 2056371) (lf 8264925057125391384604) (lf 2056371) (lf 2056371)) (node (lf 6510321693) (lf 137998641561608) (lf 6510321693) (lf 6510321693)) (node (lf 2089211) (lf 1062963871671484496) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11208351879) (lf 3244321) (lf 792716001010778134) (lf 11208351879)) (node (lf 33538124849165) (lf 109963377139766) (lf 33538124849165) (lf 33538124849165)) (node (lf 117111478853765) (lf 109963377967158) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 891797948303196180) (lf 7047258149) (lf 7047258149))) (node (node (lf 13959807116) (lf 3375437) (lf 9076861030542101807152) (lf 13959807116)) (node (lf 1466419) (lf 1144031966183538774) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 9371756733043346669614) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639725) (lf 135247849324571) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7895918115861830975622) (lf 3539325) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968320663) (lf 1135007171857055798) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426781003847) (lf 7822338327135587500096) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980549813) (lf 891813891691561016) (lf 16980549813) (lf 16980549813))) (node (node (lf 10773348923200854310916) (lf 109961766527006) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953559221) (lf 1135017067730141212) (lf 12953559221) (lf 12953559221)) (node (lf 16980353181) (lf 114359611817992) (lf 16980353181) (lf 16980353181)) (node (lf 140204310388959) (lf 135250333057112) (lf 140204310388959) (lf 140204310388959))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1130538762373087342) (lf 1138821)) (node (lf 10847144912192639614982) (lf 112163273637964) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8523341871) (lf 7084324430306089467934) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 792718755963994124) (lf 1843297) (lf 1843297))) (node (node (lf 13624270987) (lf 3440943) (lf 1071953475719790624) (lf 13624270987)) (node (lf 8707709976289488486540) (lf 1008911880586788928) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595147973) (lf 1135023665605214292) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274567) (lf 792718756635082774) (lf 7047274567) (lf 7047274567))) (node (node (lf 10182981059645083369476) (lf 3490135) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93091568025198314593337364) (lf 1144000077460652060) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223437) (lf 9298113871936450363438) (lf 6510223437) (lf 6510223437)) (node (lf 139654017663150) (lf 1130504672680280102) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1286173) (lf 107215269855296) (lf 1286173) (lf 1286173)) (node (lf 106115288703129) (lf 1135024764043100246) (lf 106115288703129) (lf 106115288703129)) (node (lf 189122443157590) (lf 1144031966519083094) (lf 189122443157590) (lf 189122443157590)) (node (lf 16577880247) (lf 107762542116932) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1409359877) (lf 3326217) (lf 792710503452639244) (lf 1409359877)) (node (lf 128104984289447) (lf 1008900885470511148) (lf 128104984289447) (lf 128104984289447)) (node (lf 35737953509409) (lf 7896071241543333707806) (lf 35737953509409) (lf 35737953509409)) (node (lf 15101296848) (lf 1130537656284774412) (lf 15101296848) (lf 15101296848))) (node (node (lf 10537246853) (lf 3506487) (lf 1108016358136594464) (lf 10537246853)) (node (lf 97318524477583) (lf 123158725419104) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679437) (lf 900819992575393836) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 1098963531296833558) (lf 16577781927) (lf 16577781927))) (node (node (lf 6641530511650192507012) (lf 3162467) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424759956) (lf 116559508078676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1744981) (lf 1008916279774150708) (lf 1744981) (lf 1744981)) (node (lf 893009) (lf 1107976778201088038) (lf 893009) (lf 893009))) (node (node (lf 34636831121423) (lf 139651064201342) (lf 34636831121423) (lf 34636831121423)) (node (lf 94905178124558540946620442) (lf 9371657643955939688476) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056415) (lf 9372081014206750490710) (lf 2056415) (lf 2056415)) (node (lf 16443580601) (lf 1130531063107223622) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1105927) (lf 3375389) (lf 8781713106670514438158) (lf 1105927)) (node (lf 15772000427) (lf 864790088998453300) (lf 15772000427) (lf 15772000427)) (node (lf 1614019) (lf 109962706878508) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 1071941932995690510) (lf 1892547) (lf 1892547))) (node (node (lf 9961448981879698046982) (lf 3473729) (lf 8707655927592038826022) (lf 9961448981879698046982)) (node (lf 4362477613) (lf 1008922875703066708) (lf 4362477613) (lf 4362477613)) (node (lf 130305886871693) (lf 8265060173910305767468) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726059) (lf 108862053597216) (lf 15906726059) (lf 15906726059))) (node (node (lf 87421443301511) (lf 3252619) (lf 87421443301511) (lf 87421443301511)) (node (lf 93696104730988573316399126) (lf 1008901984243941422) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1098999269653364932) (lf 1144024268729729078) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007157) (lf 1062946279485440048) (lf 2007157) (lf 2007157))) (node (node (lf 1297089471455674396) (lf 1008892084880957468) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 9224227824150015983770) (lf 900819991501651996) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369933) (lf 90170355646472) (lf 8389369933) (lf 8389369933)) (node (lf 8389566573) (lf 1130537660848177232) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 13356032135) (lf 3309861) (lf 1044917583901622294) (lf 13356032135)) (node (lf 97318390292645) (lf 1008906383028650038) (lf 97318390292645) (lf 97318390292645)) (node (lf 7822338331541218279556) (lf 918839888374759488) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564549) (lf 85222083985428) (lf 7852564549) (lf 7852564549))) (node (node (lf 1204243) (lf 3490125) (lf 9076861041537218084932) (lf 1204243)) (node (lf 12282405043) (lf 1144037459110920227) (lf 12282405043) (lf 12282405043)) (node (lf 7449747527) (lf 9297978763947629002798) (lf 7449747527) (lf 7449747527)) (node (lf 1135037413930598604) (lf 747687708499165220) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7896026205551422750854) (lf 3441023) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 954868684320047168) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151174) (lf 9371864829330008408128) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664461525) (lf 1130517868027969592) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 125905692598437) (lf 963857187447791646) (lf 125905692598437) (lf 125905692598437)) (node (lf 12685058221) (lf 9298077833243826683932) (lf 12685058221) (lf 12685058221)) (node (lf 794719) (lf 16845045768) (lf 794719) (lf 794719)) (node (lf 1148555360443678910) (lf 1130534363923857512) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1138823) (lf 3293443) (lf 82465519747080) (lf 1138823)) (node (lf 127005875314855) (lf 123156577386563) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953575583) (lf 7895990176750040891422) (lf 12953575583) (lf 12953575583)) (node (lf 53332555735073) (lf 1130511268005314572) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 42333143932939) (lf 3244337) (lf 1107986671322202144) (lf 42333143932939)) (node (lf 26941189349415) (lf 1135012667535679552) (lf 26941189349415) (lf 26941189349415)) (node (lf 114362699792580) (lf 1144031964371599446) (lf 114362699792580) (lf 114362699792580)) (node (lf 7449927719) (lf 1130511268676403222) (lf 7449927719) (lf 7449927719))) (node (node (lf 117108257235091) (lf 3277145) (lf 117108257235091) (lf 117108257235091)) (node (lf 99517816152213) (lf 864778000074801182) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101206729) (lf 9371954891426951331886) (lf 15101206729) (lf 15101206729)) (node (lf 909421) (lf 1130512369261789222) (lf 909421) (lf 909421))) (node (node (lf 85837127663781805736280084) (lf 112160387203139) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12416622745) (lf 1144052854018785404) (lf 12416622745) (lf 12416622745)) (node (lf 761883) (lf 8265096220299510841420) (lf 761883) (lf 761883)) (node (lf 16577781975) (lf 1130533261996294212) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2483134469) (lf 3195149) (lf 738667310608580620) (lf 2483134469)) (node (lf 128105521160357) (lf 864786796906020910) (lf 128105521160357) (lf 128105521160357)) (node (lf 96716463925156082222497824) (lf 1008916278297755678) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 827427) (lf 738675560569667598) (lf 827427) (lf 827427))) (node (node (lf 13758603405) (lf 3309881) (lf 792723700276658212) (lf 13758603405)) (node (lf 131403384971407) (lf 139651399532611) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132727140421) (lf 7822284272944942678060) (lf 51132727140421) (lf 51132727140421)) (node (lf 197919140266084) (lf 90170355646496) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 7822230220957683957892) (lf 3178857) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1499191) (lf 139649252262014) (lf 1499191) (lf 1499191)) (node (lf 64327135158293) (lf 8265105214304626065460) (lf 64327135158293) (lf 64327135158293)) (node (lf 860209) (lf 1130504673351368752) (lf 860209) (lf 860209))) (node (node (lf 105014031999119) (lf 92369916755996) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548443) (lf 954855490448949276) (lf 1548443) (lf 1548443)) (node (lf 1728667) (lf 114359612170320) (lf 1728667) (lf 1728667)) (node (lf 135256306679992) (lf 1130534361642156102) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 4764803079) (lf 3490077) (lf 1107966880112705556) (lf 4764803079)) (node (lf 1417261) (lf 918833285130903604) (lf 1417261) (lf 1417261)) (node (lf 1613893) (lf 963865989043896366) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 738675560972320788) (lf 1925283) (lf 1925283))) (node (node (lf 11745222791) (lf 3260741) (lf 828759094365454384) (lf 11745222791)) (node (lf 11879702701) (lf 1144030862041055299) (lf 11879702701) (lf 11879702701)) (node (lf 130306155323533) (lf 9371909854331165917228) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 8255111200) (lf 1941613) (lf 1941613))) (node (node (lf 118207768879239) (lf 3187075) (lf 118207768879239) (lf 118207768879239)) (node (lf 105015777091735) (lf 864790094702706740) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002017000365523092) (lf 9371954895824997842998) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13724904574675183108148) (lf 1071953476592713776) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 319523) (lf 1144000075715338268) (lf 319523) (lf 319523)) (node (lf 4362575901) (lf 7822284264148849655836) (lf 4362575901) (lf 4362575901)) (node (lf 15101305037) (lf 96765278027784) (lf 15101305037) (lf 15101305037)) (node (lf 1139548161054703836) (lf 129752774836312) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 145136138895364) (lf 3227943) (lf 7674584207470803320854) (lf 145136138895364)) (node (lf 130303739125925) (lf 109964049014848) (lf 130303739125925) (lf 130303739125925)) (node (lf 1630279) (lf 1144019869743693888) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 1130531059751780372) (lf 16443580645) (lf 16443580645))) (node (node (lf 10134659219) (lf 3457359) (lf 8781713142954398154832) (lf 10134659219)) (node (lf 16308953267) (lf 1144052854756982908) (lf 16308953267) (lf 16308953267)) (node (lf 5033746447) (lf 7822284274044454305838) (lf 5033746447) (lf 5033746447)) (node (lf 9298226494919463764140) (lf 891802896575283236) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 101165338640532) (lf 3342721) (lf 101165338640532) (lf 101165338640532)) (node (lf 35737953558581) (lf 1144019868669952064) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211661586583) (lf 8265105220901695832128) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 1062950677531951160) (lf 2023543) (lf 2023543))) (node (node (lf 125906229502117) (lf 1134996726899245086) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091053) (lf 9298167905236374257692) (lf 16980091053) (lf 16980091053)) (node (lf 8523604055) (lf 138004547862536) (lf 8523604055) (lf 8523604055)) (node (lf 1040509) (lf 1130538761970434152) (lf 1040509) (lf 1040509))))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 135247849324552) (lf 1204363)) (node (lf 8486322024707362447522) (lf 139649252352126) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 17114325175) (lf 900818892124225566) (lf 17114325175) (lf 17114325175)) (node (lf 6510288929) (lf 1130517865075179532) (lf 6510288929) (lf 6510288929))) (node (node (lf 9887652997285959254020) (lf 3424565) (lf 108857557303328) (lf 9887652997285959254020)) (node (lf 61026184060943) (lf 1144019866924638272) (lf 61026184060943) (lf 61026184060943)) (node (lf 127557309112516) (lf 6715398563727063498796) (lf 127557309112516) (lf 127557309112516)) (node (lf 16040927463) (lf 85222218203158) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516339658901) (lf 3440987) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973625493) (lf 1134993977717522462) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704933395) (lf 900825490670485556) (lf 5704933395) (lf 5704933395)) (node (lf 7449944145) (lf 137999850078246) (lf 7449944145) (lf 7449944145))) (node (node (lf 121506572181645) (lf 117657945423939) (lf 121506572181645) (lf 121506572181645)) (node (lf 12416524441) (lf 6641539521041959993372) (lf 12416524441) (lf 12416524441)) (node (lf 104576584825608356753915930) (lf 9298167931624653324364) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310421687) (lf 1130537660042870852) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4630814725) (lf 3391763) (lf 8707754992490189996044) (lf 4630814725)) (node (lf 1044936279962468516) (lf 109962840268846) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 106115624304824) (lf 9371864810638310735902) (lf 106115624304824) (lf 106115624304824)) (node (lf 106994141370981130044981282) (lf 882790748645785614) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112711552835717) (lf 3440955) (lf 936838888352776228) (lf 112711552835717)) (node (lf 7010555477762724118670) (lf 963882476215304259) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928551661581) (lf 9371810775139363586092) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638241481) (lf 96765278027808) (lf 15638241481) (lf 15638241481))) (node (node (lf 47832446984211) (lf 3342697) (lf 47832446984211) (lf 47832446984211)) (node (lf 65424767508519) (lf 918828892184739884) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135043605) (lf 900825490804703286) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 891809493645049904) (lf 1990771) (lf 1990771))) (node (node (lf 999903581552459926) (lf 864776894858919964) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564827) (lf 7084324429206577840156) (lf 1564827) (lf 1564827)) (node (lf 1810525) (lf 137998104625160) (lf 1810525) (lf 1810525)) (node (lf 1040507) (lf 1130538759688732742) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2617434119) (lf 3440927) (lf 1062930883168370708) (lf 2617434119)) (node (lf 33538393350181) (lf 1144013269854871604) (lf 33538393350181) (lf 33538393350181)) (node (lf 11953940561512599404548) (lf 918833291304992820) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876069) (lf 1130500273425743892) (lf 1876069) (lf 1876069))) (node (node (lf 14026924173) (lf 3211591) (lf 8781587024572645507120) (lf 14026924173)) (node (lf 11879686313) (lf 1135024764781297750) (lf 11879686313) (lf 11879686313)) (node (lf 8707854109071898132676) (lf 7084360467899201519662) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389500973) (lf 130852286480416) (lf 8389500973) (lf 8389500973))) (node (node (lf 100615985488007) (lf 3416479) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802102669463) (lf 1144013271600185396) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232775721031) (lf 963880284305670208) (lf 52232775721031) (lf 52232775721031)) (node (lf 139104664576213) (lf 1107982275759226928) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1466531) (lf 864777994168983582) (lf 1466531) (lf 1466531)) (node (lf 8389107765) (lf 9371810766343270563868) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 107762541953032) (lf 16980353237) (lf 16980353237)) (node (lf 9335178535360133824700) (lf 130850138996824) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1138699) (lf 3375405) (lf 936838887815544864) (lf 1138699)) (node (lf 130304007577765) (lf 918841539252813888) (lf 130304007577765) (lf 130304007577765)) (node (lf 127008023060679) (lf 123158725460064) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676933) (lf 1130534358286712852) (lf 15906676933) (lf 15906676933))) (node (node (lf 14161207443) (lf 3391829) (lf 9076861061328427384936) (lf 14161207443)) (node (lf 29140480991253) (lf 92369446961180) (lf 29140480991253) (lf 29140480991253)) (node (lf 12322920488879407054918) (lf 9371810776238875213870) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 8523735087) (lf 90170356072484) (lf 8523735087) (lf 8523735087))) (node (node (lf 237595) (lf 107212988153886) (lf 237595) (lf 237595)) (node (lf 171528109367348) (lf 963882480644571212) (lf 171528109367348) (lf 171528109367348)) (node (lf 999917328870719638) (lf 9371954901322555981888) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 69826975162455) (lf 1130534360702631992) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 8412490009117514285188) (lf 1144001175226966046) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592311) (lf 819747501761806366) (lf 4362592311) (lf 4362592311)) (node (lf 8523603999) (lf 138005084798984) (lf 8523603999) (lf 8523603999)) (node (lf 1040449) (lf 1130537662727225452) (lf 1040449) (lf 1040449)))))) (node (node (node (node (node (lf 155659) (lf 794689) (lf 1099009161364930670) (lf 155659)) (node (lf 10846928735012479320070) (lf 105564391104576) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4228309023) (lf 1008898686111711262) (lf 4228309023) (lf 4228309023)) (node (lf 14967038111) (lf 85221546655756) (lf 14967038111) (lf 14967038111))) (node (node (lf 11476770955) (lf 3522861) (lf 936845484885409824) (lf 11476770955)) (node (lf 6936768500368374268044) (lf 963875879145463872) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8486466154191170060422) (lf 1008918477992099916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 738675561106538518) (lf 1892455) (lf 1892455))) (node (node (lf 46732801122323) (lf 3408215) (lf 46732801122323) (lf 46732801122323)) (node (lf 64325255864341) (lf 963856092365504540) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223437) (lf 8265060175009817395246) (lf 6510223437) (lf 6510223437)) (node (lf 139654017663206) (lf 792724804284579878) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1302683) (lf 107214598766646) (lf 1302683) (lf 1302683)) (node (lf 101717107875993) (lf 1135023664531472468) (lf 101717107875993) (lf 101717107875993)) (node (lf 53332287348821) (lf 1144030867007455316) (lf 53332287348821) (lf 53332287348821)) (node (lf 13798732086115580952630) (lf 1130512371275055172) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 7158066364012550996100) (lf 3227913) (lf 130849266401288) (lf 7158066364012550996100)) (node (lf 101716168335525) (lf 918828892922937388) (lf 101716168335525) (lf 101716168335525)) (node (lf 4362592289) (lf 900825489194090526) (lf 4362592289) (lf 4362592289)) (node (lf 15101313244) (lf 1130533258238197772) (lf 15101313244) (lf 15101313244))) (node (node (lf 13758472331) (lf 3408183) (lf 1062977062656868384) (lf 13758472331)) (node (lf 91277957943850287122169894) (lf 117661167280214) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13758980235) (lf 900818893063749676) (lf 13758980235) (lf 13758980235)) (node (lf 16040911047) (lf 1062934734277804054) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516339626117) (lf 3375457) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322458773) (lf 105564391800896) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309215443) (lf 9298023803242437673012) (lf 16309215443) (lf 16309215443)) (node (lf 893033) (lf 1071947981182058534) (lf 893033) (lf 893033))) (node (node (lf 8117414155484147122316) (lf 138548666662979) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 417819) (lf 7822131141761518780444) (lf 417819) (lf 417819)) (node (lf 1810587) (lf 9372081013107238862932) (lf 1810587) (lf 1810587)) (node (lf 16577896681) (lf 108862053744710) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 13221666949) (lf 3162391) (lf 9076861010750892507148) (lf 13221666949)) (node (lf 7181033515) (lf 1144021519413788718) (lf 7181033515) (lf 7181033515)) (node (lf 581699) (lf 9371954882630858309662) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 1044920335231418382) (lf 1876131) (lf 1876131))) (node (node (lf 3154239499) (lf 3375425) (lf 9076734923155465437220) (lf 3154239499)) (node (lf 35737416622125) (lf 1144026468625399884) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724082885) (lf 1135017068803883052) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976939) (lf 107760394469408) (lf 7449976939) (lf 7449976939))) (node (node (lf 87421443301523) (lf 3277173) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424633159703) (lf 810743600639279150) (lf 65424633159703) (lf 65424633159703)) (node (lf 117112149942421) (lf 918844287360794678) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880275) (lf 138000521166896) (lf 16577880275) (lf 16577880275))) (node (node (lf 53330676293663) (lf 954848888547205148) (lf 53330676293663) (lf 53330676293663)) (node (lf 1400987) (lf 7084360458003596869660) (lf 1400987) (lf 1400987)) (node (lf 6241820749) (lf 85222217662472) (lf 6241820749) (lf 6241820749)) (node (lf 2056435) (lf 1130533262801600592) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13355835527) (lf 3178789) (lf 882787994900365334) (lf 13355835527)) (node (lf 59926403915789) (lf 109964250497078) (lf 59926403915789) (lf 59926403915789)) (node (lf 125908377247941) (lf 918834390816620598) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852630117) (lf 1130512368053829652) (lf 7852630117) (lf 7852630117))) (node (node (lf 114361021612172) (lf 3391821) (lf 8781695115361749106744) (lf 114361021612172)) (node (lf 3691421747) (lf 1135030262339436640) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898083468) (lf 7084369475098456277038) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590605) (lf 135250333057056) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7896026205551489900690) (lf 3359103) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 7010591510958326464662) (lf 1144014371111813174) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 47834326425623) (lf 7896125303430559924288) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443547861) (lf 1130512370469748792) (lf 16443547861) (lf 16443547861))) (node (node (lf 10773348927598900822020) (lf 109964250300446) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953559213) (lf 1144024266984898588) (lf 12953559213) (lf 12953559213)) (node (lf 9298167940976408625308) (lf 138002668584968) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 140204310388927) (lf 1062977065811017832) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 1108019659154571380) (lf 1204357)) (node (lf 100617059377319) (lf 116561320149076) (lf 100617059377319) (lf 100617059377319)) (node (lf 8523341855) (lf 900814494077648926) (lf 8523341855) (lf 8523341855)) (node (lf 53332689952801) (lf 1130500272888872972) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7453250302387237781643) (lf 3457327) (lf 1107982273275625504) (lf 7453250302387237781643)) (node (lf 8707709974640019669132) (lf 1008911876090257472) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035271) (lf 1144030864859971668) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274535) (lf 1130504671606538262) (lf 7047274535) (lf 7047274535))) (node (node (lf 10182981059645553156100) (lf 3539287) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 93091568025196665124454420) (lf 92369581178910) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709085556937) (lf 8265105211006091182126) (lf 123709085556937) (lf 123709085556937)) (node (lf 139654017630382) (lf 882796796832153638) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 18143888187405) (lf 13423108248) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526453) (lf 1144031963297857622) (lf 12953526453) (lf 12953526453)) (node (lf 189122443157588) (lf 1135030264822464608) (lf 189122443157588) (lf 189122443157588)) (node (lf 17114783975) (lf 1044942876092203076) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 2483101701) (lf 3457291) (lf 1071933684510359564) (lf 2483101701)) (node (lf 128105521160359) (lf 1008900880973979692) (lf 128105521160359) (lf 128105521160359)) (node (lf 4362543153) (lf 8265006123018195828766) (lf 4362543153) (lf 4362543153)) (node (lf 843877) (lf 698139315632504846) (lf 843877) (lf 843877))) (node (node (lf 11610988677) (lf 3178809) (lf 1108019656671526944) (lf 11610988677)) (node (lf 131403519221927) (lf 123158725681248) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535388921925) (lf 8264961094718503436332) (lf 44535388921925) (lf 44535388921925)) (node (lf 15503777959) (lf 1130537656955863062) (lf 15503777959) (lf 15503777959))) (node (node (lf 7822122132367603810436) (lf 3195235) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002839869819446395028) (lf 117659019706454) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972369477) (lf 1135017069340753972) (lf 48933972369477) (lf 48933972369477)) (node (lf 892977) (lf 1130538757541249062) (lf 892977) (lf 892977))) (node (node (lf 86441664369572614550798358) (lf 734173611149213724) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564861) (lf 864783497901375516) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 9372081019704308629600) (lf 1826971) (lf 1826971)) (node (lf 16510779624) (lf 1062958374113345606) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 1006706695) (lf 3391773) (lf 9076861011850404134926) (lf 1006706695)) (node (lf 11745452171) (lf 878307492533633076) (lf 11745452171) (lf 11745452171)) (node (lf 1630403) (lf 1008900885806055468) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 1130534357884059662) (lf 1892515) (lf 1892515))) (node (node (lf 10671480971) (lf 3547567) (lf 9076861025044543668262) (lf 10671480971)) (node (lf 1369129474381430828) (lf 1008922871206674499) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 121510062301381) (lf 9371864818334892130348) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943819) (lf 108859906113568) (lf 16040943819) (lf 16040943819))) (node (node (lf 100615985504407) (lf 3277175) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107957911) (lf 1135002773810544686) (lf 101717107957911) (lf 101717107957911)) (node (lf 990909030104334484) (lf 8265060179407863906358) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 64329148440629) (lf 1062946277337956400) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1297089473536073758) (lf 1008913529384468508) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 1548349) (lf 8264961085922410414108) (lf 1548349) (lf 1548349)) (node (lf 6241755165) (lf 91269867290632) (lf 6241755165) (lf 6241755165)) (node (lf 114852565098911132447113276) (lf 1130538760359821392) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 891803995751956615) (lf 3326245) (lf 1062931982679539734) (lf 891803995751956615)) (node (lf 97318390292621) (lf 1008906378532118582) (lf 97318390292621) (lf 97318390292621)) (node (lf 8412634141899923931268) (lf 954868685393788992) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 81372115566612) (lf 7852564517) (lf 7852564517))) (node (node (lf 1543675923) (lf 3539277) (lf 8781713137456840015942) (lf 1543675923)) (node (lf 12148170899) (lf 1144037461594194016) (lf 12148170899) (lf 12148170899)) (node (lf 5436399631) (lf 9371765740242601426990) (lf 5436399631) (lf 5436399631)) (node (lf 1135037413930598572) (lf 792723704772952100) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 101715094462613) (lf 3473791) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651826838) (lf 963875883574804544) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103366625961301253300994070) (lf 8265096213702441074752) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664461493) (lf 101165472350264) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 125906229469349) (lf 1008895937332641822) (lf 125906229469349) (lf 125906229469349)) (node (lf 12685058205) (lf 8265096193911231774748) (lf 12685058205) (lf 12685058205)) (node (lf 8523620447) (lf 127553751547912) (lf 8523620447) (lf 8523620447)) (node (lf 1148555360443547838) (lf 1099005862830047336) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1204359) (lf 3326211) (lf 747680004065902600) (lf 1204359)) (node (lf 100617059360903) (lf 123158389915744) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114341567) (lf 8264925058224903012382) (lf 17114341567) (lf 17114341567)) (node (lf 6510321697) (lf 891797947766325260) (lf 6510321697) (lf 6510321697))) (node (node (lf 24740957888517) (lf 3309873) (lf 891820483057057824) (lf 24740957888517)) (node (lf 34637904994343) (lf 1135014321366990912) (lf 34637904994343) (lf 34637904994343)) (node (lf 1044949476249747652) (lf 1135030262674980960) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7986798663) (lf 891797948437413910) (lf 7986798663) (lf 7986798663))) (node (node (lf 99516339626131) (lf 3342681) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322573477) (lf 109961767223326) (lf 134702322573477) (lf 134702322573477)) (node (lf 123159329734856) (lf 9372080992216517935150) (lf 123159329734856) (lf 123159329734856)) (node (lf 7449976913) (lf 936839992360697894) (lf 7449976913) (lf 7449976913))) (node (node (lf 85837127663781805736280076) (lf 116559172534356) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 106115288604825) (lf 756691609286066204) (lf 106115288604825) (lf 106115288604825)) (node (lf 680011) (lf 9298113888429124780108) (lf 680011) (lf 680011)) (node (lf 16577781943) (lf 1071964473856475204) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630618117) (lf 3244301) (lf 8707601870102859120652) (lf 4630618117)) (node (lf 128105521225897) (lf 864786790463569966) (lf 128105521225897) (lf 128105521225897)) (node (lf 106115557171377) (lf 1135017067864358942) (lf 106115557171377) (lf 106115557171377)) (node (lf 942183) (lf 747682759824424974) (lf 942183) (lf 942183))) (node (node (lf 13758734477) (lf 3326265) (lf 7674674287159932289060) (lf 13758734477)) (node (lf 131404458746023) (lf 139651400097918) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928820162629) (lf 7896071249239915102252) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257865) (lf 91269867290656) (lf 15638257865) (lf 15638257865))) (node (node (lf 7822230220957885309060) (lf 3211625) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339772796967) (lf 819749700382408748) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327403610181) (lf 9298167918430513791028) (lf 64327403610181) (lf 64327403610181)) (node (lf 7047094321) (lf 882802294390292528) (lf 7047094321) (lf 7047094321))) (node (node (lf 122606218043535) (lf 819744752848519196) (lf 122606218043535) (lf 122606218043535)) (node (lf 2056381) (lf 1008898685977493532) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 129752774959212) (lf 2056395) (lf 2056395)) (node (lf 16510681272) (lf 1098987171132375110) (lf 16510681272) (lf 16510681272)))) (node (node (node (lf 1543626759) (lf 3522845) (lf 7674584206371291693076) (lf 1543626759)) (node (lf 26941055131685) (lf 963869282075697204) (lf 26941055131685) (lf 26941055131685)) (node (lf 55531042086981) (lf 1008901985317683246) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990851) (lf 747682760227078164) (lf 1990851) (lf 1990851))) (node (node (lf 11745353871) (lf 3293509) (lf 8707691961886615994416) (lf 11745353871)) (node (lf 11879702697) (lf 1144030866671910996) (lf 11879702697) (lf 11879702697)) (node (lf 130306960629957) (lf 9298167914032467279916) (lf 130306960629957) (lf 130306960629957)) (node (lf 8389501035) (lf 127553751547936) (lf 8389501035) (lf 8389501035))) (node (node (lf 118209782161559) (lf 3219847) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802505339063) (lf 954862087250280500) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098999269653250196) (lf 9372080996614564446262) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980549875) (lf 1130534360165761072) (lf 16980549875) (lf 16980549875))) (node (node (lf 1351843) (lf 92369916772382) (lf 1351843) (lf 1351843)) (node (lf 8389140541) (lf 7896071240443822080028) (lf 8389140541) (lf 8389140541)) (node (lf 16980386013) (lf 138000520839176) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054703804) (lf 129750627352664) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 145136138895364) (lf 3260711) (lf 7305658333195195957270) (lf 145136138895364)) (node (lf 130303739125901) (lf 109964048228416) (lf 130303739125901) (lf 130303739125901)) (node (lf 6912925767) (lf 112163609182284) (lf 6912925767) (lf 6912925767)) (node (lf 15638241477) (lf 1062934734143586324) (lf 15638241477) (lf 15638241477))) (node (node (lf 12013707411) (lf 3490127) (lf 9076861048134287851600) (lf 12013707411)) (node (lf 8929043885775664726162) (lf 1144052852273938499) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449862215) (lf 7896071250339426730030) (lf 7449862215) (lf 7449862215)) (node (lf 1135037413527748780) (lf 1130512369127571492) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12349284502) (lf 85772108062748) (lf 12349284502) (lf 12349284502)) (node (lf 1405158271937331252) (lf 123158725328992) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 122609976533143) (lf 9298122889031309770816) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826975260759) (lf 1130533261190987832) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 125905692565637) (lf 1134993975838007326) (lf 125905692565637) (lf 125905692565637)) (node (lf 16980091037) (lf 9371954881531346681884) (lf 16980091037) (lf 16980091037)) (node (lf 6376054815) (lf 130852286480392) (lf 6376054815) (lf 6376054815)) (node (lf 8523849825) (lf 1071986464089030764) (lf 8523849825) (lf 8523849825))))) (node (node (node (node (lf 1335435) (lf 3514795) (lf 936838887815544840) (lf 1335435)) (node (lf 8486285992611741450374) (lf 864785697394393132) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12819226783) (lf 8264952079822667284510) (lf 12819226783) (lf 12819226783)) (node (lf 6510223393) (lf 85221547114508) (lf 6510223393) (lf 6510223393))) (node (node (lf 9887797112474035109892) (lf 3473717) (lf 1107994367903711264) (lf 9887797112474035109892)) (node (lf 25841409253391) (lf 1144021520621748288) (lf 25841409253391) (lf 25841409253391)) (node (lf 630859) (lf 7084333445201925619756) (lf 630859) (lf 630859)) (node (lf 16577798375) (lf 82471627194390) (lf 16577798375) (lf 16577798375))) (node (node (lf 117108525703317) (lf 3473755) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702591025317) (lf 1144001176972279838) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839151123) (lf 7527136372163099492404) (lf 5839151123) (lf 5839151123)) (node (lf 7449944113) (lf 1044926383417786406) (lf 7449944113) (lf 7449944113))) (node (node (lf 846763051944411276) (lf 117660831645782) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 499739) (lf 6715326497336932417564) (lf 499739) (lf 499739)) (node (lf 1827037) (lf 9371954907919625748556) (lf 1827037) (lf 1827037)) (node (lf 140204310323415) (lf 1107993270875504708) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 10000375941) (lf 3424531) (lf 8707800028486463782924) (lf 10000375941)) (node (lf 1044936280432255142) (lf 109964250431534) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 106115624304816) (lf 8265096195010743402526) (lf 106115624304816) (lf 106115624304816)) (node (lf 1892581) (lf 882783600545136654) (lf 1892581) (lf 1892581))) (node (node (lf 112711552966797) (lf 3473723) (lf 8560226089090658467876) (lf 112711552966797)) (node (lf 8781505959783715651750) (lf 1008918473160097859) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114947140) (lf 918844286689706028) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638241449) (lf 138000520839200) (lf 15638241449) (lf 15638241449))) (node (node (lf 47832447049751) (lf 3285391) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424767508503) (lf 963864888458526764) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974726248130400632900) (lf 7527136373262611120182) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986913395) (lf 1130512369932877872) (lf 7986913395) (lf 7986913395))) (node (node (lf 999903581552459918) (lf 878307490923020316) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 2056383) (lf 8264916049926136627228) (lf 2056383) (lf 2056383)) (node (lf 6510321749) (lf 85221680726024) (lf 6510321749) (lf 6510321749)) (node (lf 1007731) (lf 114359611883600) (lf 1007731) (lf 1007731)))) (node (node (node (lf 4764917767) (lf 3473695) (lf 9076861015148939018260) (lf 4764917767)) (node (lf 26941055082509) (lf 864791194952532022) (lf 26941055082509) (lf 26941055082509)) (node (lf 11953940565910645915652) (lf 1008905283852566580) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315726437) (lf 1130504671472320532) (lf 7315726437) (lf 7315726437))) (node (node (lf 14027202703) (lf 3260743) (lf 1062946276331159600) (lf 14027202703)) (node (lf 12953460909) (lf 1135024762163740739) (lf 12953460909) (lf 12953460909)) (node (lf 8117504253868195217548) (lf 900818893197967406) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315497005) (lf 130850138996768) (lf 7315497005) (lf 7315497005))) (node (node (lf 118208171532423) (lf 3441021) (lf 118208171532423) (lf 118208171532423)) (node (lf 100617327796375) (lf 864791194214334518) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254343) (lf 1008916280579457088) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664576181) (lf 882806692436803640) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1351717) (lf 864780749256523806) (lf 1351717) (lf 1351717)) (node (lf 4094009373) (lf 954873082634993692) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 138001863180296) (lf 14832803997) (lf 14832803997)) (node (lf 2089087) (lf 138004682096728) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1006739467) (lf 3391789) (lf 1071946878649925664) (lf 1006739467)) (node (lf 103915728511117) (lf 954868685058244672) (lf 103915728511117) (lf 103915728511117)) (node (lf 118210990497927) (lf 138551888248956) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676901) (lf 1098963531162615828) (lf 15906676901) (lf 15906676901))) (node (node (lf 7748434236364146507923) (lf 3424597) (lf 9076870070726705397868) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 810733705034629148) (lf 64324987412517) (lf 64324987412517)) (node (lf 12322848423588385046542) (lf 918844286823923758) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 909359) (lf 1044925283906158628) (lf 909359) (lf 909359))) (node (node (lf 253979) (lf 11275534371) (lf 253979) (lf 253979)) (node (lf 101717107974297) (lf 1008918476918358092) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108007568553951382) (lf 9372081002112122585152) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69826975031351) (lf 1130537659237564472) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8412526037914533249156) (lf 94569275613228) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592303) (lf 864783498035593246) (lf 4362592303) (lf 4362592303)) (node (lf 15101321431) (lf 135250333057032) (lf 15101321431) (lf 15101321431)) (node (lf 8523620417) (lf 1108015258624950299) (lf 8523620417) (lf 8523620417)))))))
set_option maxRecDepth 524288 in
private def p39039 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49b64928878a4d716ac26e52678cbe1ad20dfc1d50d36111c8258ef9037e182403c882d1056231449288e310f211ec10584fb0abe0a4c933526980d242c403590bb0d36407c22380632096057c026841f084601e441688c511c611ec27d855f24cf430c86392658d4a1e943288710a4c747a449a52618536082a92fc4450cda160e29b845e8b0316042d48582a2e301b48b8525d8a4215fa92dc7410d02196a92cc53908bd24b6226892ca4af014492ac145000601da922c3472489494e017802b2065494634b856b08f5493e91a8055249b24ec03b836f924a20aa1b6c36d07720dba02bc0570356050a8eec1d323b949160ea9244a4970a4c386524983aa082c923d1fd00ed4916347805d0419490e2278480a48324fc424433380ce1212197c33307620cba91fc5d30bfe18928aac06d22a948f60a886070afd48ee08f85df0aa1252e31e8781125e255c4a5416b8b4a167c20e87ee82cf05ac00b8166a4731e4c8d3523783ae01040fc46f78ba61892379c6f70c821bca441c9431105221e4678886a46b1a3435a5233848a0aa2918c685040148be2a385ba86af1b24384435186ae0d441e6522d88320d9a915c0f502c948a63fd8b1ea44f1f143865225882a10f2911c8c51279488633e913e83cb074c01a826703c9487e3fd8b74a25b061c89685baa43b1ab4111497387321102316c80116e518ae316859f0c55230e4b983ad119e230a90dc96d1153254c45441a5830a069290cc3990871485e291874aa42b2374909c957128948460ed824b004d483e19e820ca41b104c21c520b8032196a904c2af0e15481e223806108f521ae4358947927e251a902c2ed0799480e1da83c7050d48060ec86a90cb547fe10691fd8e1e208a8fdc07510d321a48fcc957104922564a68894a3ef1c3c49a51f580ea47ce46d8955104547c64af88ff92a623fa3a3c65b0f8e1d1c2dd51ef808e11c28f6c44508b947ae43391e992aa236a8f3c5a70b72137a8f2c33d18c9478e0e981e4a3c30af438551df888a198c22e51dd8606199401c81e6a3b7198c35a51d986f221c44aa88ae8ee31dc43ec51d781ea04ba8eac423083e1c328e9c49f0b8213028e8c60908461fc288cc41b2231473e2ed846109bd47363e286050f461fba8e5c17f0816032c0d8476d882e1f143c487ee8ebb1db43ae865a837b061c0de47db8f8a105c30087ef0d4a0fac2eb87db0d9204da8e4c6012389471e3e185dd0ec61f728e2c7c5082e1fc28e1c81b10b946fe8df91c19afa1fd46bd51bf8ffa200c6d751bd9722200c5b844438bc21f6a09bc7c30fb21f6c3a0867b0cb504c6098800f026d110622183af088111b6023846c90232094407c0091022203a8ddc6cf095546de03591b6a3731f143c487ef0b521d2a89bc2d3226d46de22785790d5612228dac4210fe546ce33c82290d8546c60ec8359045e08828d7c58b22fa20a28d6c66503c946ae0ec822b06b208828d4c38b0f6d469e20e87eca34b0764351822d043d468e2968470a3431e1431886b4a33f0bd41e6519d889e123c3508486a337011c2a58132a3331a040248279064a080248ad1851161204e40989150b15465e07a81688fe71f143f948b3927e22ca8cac44d03ae01240135193862e0c941e651918a5a162a8c7c48d22fd463633e84d708e546268c486b49147001400088a2908b255c422518b9c9e39342dd5189a30a24da8c3c685009211ba46bc92511ad228e08688a30b1546164ab8868a30715642c55181891e45fe350917a90df03dc1e64819903221ba047c18b011d45f649f89148907113c241517b889e121242cc1d910b145c6227917090b3088435186af093104a60948858a2f313fc8bbc81d10bd45d63648706a2e71f1411186a90d5a1fca8b8c6af090945be3568220a2db0764111516b81ea058a8b4c3f3034504a64b48926823304a408c8026a2cf045409180268347177c0d15165889e12228b1c44f0d5e12228a8c18522a145860ec86af0445457e1f4843e906f253441b515d87d610fa8adc39907362cd28a7c185229d244e43e88f192d223c2451c9131089208641088a2a2b31f0c3ed515792ae234a8aac6af0441454e493890592d2241247ac84f1251207640e88f490ff257443f490d9256243240dc81b121145060c29140a2a3178c8a7c3e90349453646b892510d9452e1f39132a293162c469891392ae244a05fc5e3017d451e44e895310a145062f29140a28b1b043db47ed8f8a1fb28a1c8d312ae24da8a0c3f7034944fe36486eea27b206c454834aa277092415f51398c9619443834941903a250289bc3e70871441e1c69106a26b076c0ee83cca2670924146511d87fa4472898c8c9109f2574427512f83d20fb4143512d81fa06f244dc95d113544ae22884530b7544a628d8570a24f1b74135512585da448e12483ed079944860be85d10329447e1f7811d22094476173834aa23704940bc5119830e053c0de492d8d0211c2387c95510e11c3638686490e1d224e4108892901b2034496863ca22f054c0bb5115855225bc447c943111d22264b48888a22703d40135111830e06fa887c5210aa1256e4ae895aa21b231c885c96910b144264b88861925621824b3c96912cd441e1f2843890ab0fb414440bf830a02fc1f981a4903f207c42a41a3830a047c0d15105830a068a881c4a509b9) (ReplayFast.packedGroup 6 0x18c85d869b217a407c223804d00f620b441588c5124a238c43c847b250e156419a816724d206fa02bc56108b9000e026806900ca41d482590bb217a158480f8809000641f402b861d10964a4c2c648098ac201cc41688c5122e2022954c67325154a9e80f90b7217601340bb806900c642c482581d50d3642f483e861d086201ec4158827124a253443c88650416032c0e752a58ca21c2a22ec4470d361174951c33b250d01e603c901e8aaf1e641b645538aa616842ab48b580c222d2949c8c5122d11c6226847088bb117423d52918bbe0682936c6410e1547fe2d885ab0af546964aa884692eb18d4317894586760832155c44d00860aaa45ad27508ba1e0e0ea92908f030cf419d8783218d051607781448ccf0ab48d244d9888e0d1c928928708bb49b44704357889e19cc021848d0557136c237427189b2132c2dd4079a17e01e422e4221855609c4045825280f318d4318862f0cce43044a290c7044242c402988b5216e1eb44ba90c5089e1a8403c866d105a20ac85c88c5124a12344a88879090e082c2ac82930f021f7c3f08357218522d6029833d23fd21c64388955090b208c03d4221928a088485b822f090908864a29293217642f403d882d10562314492891712a222d4110529b82ae05da110c6a303b2431c95190b3045a4a6c11052a3889e1a8c0ec86310c5e4a7c19a82210d82121c2ac858d25431fec3c0529f885e0dea94ec4c90b754a4e4a2892ea3df47cc03d494580f620ac49288790c5e197433390c10f4e431433690b9089a251485880530c6a082c34f91ee928b42f43d590b700f620ac49288b50d3e076494990bb128a088411690b30e46430c93dc6c9241f1c1c8d8c7890cb5199e31a86310c5e199c33490c521721e9c3d6844d217a431c85b807b105a20ac462892511c6254443c873d217612348d890b100a6483a8d8c1d90d46121c2ac8785066a49ea39ec05524e91a5e24686c2890b1eb486290bd218e0764351822123620cd483a86972176113c242805111a51a5e34b873ca52f0764110494992aa2522469c03124be225e81980728e7b0154223856108f6236c46f8955127e208c42492548b070074060445da17e11743398897217a4a5c85b87ad218a1cf4858805300f220944168957118a234c48b85828e7b1eac86386a103b246c411790750442158c1a9838b165e473439e8b34a52f42f4339807b104a20b44158957118a2494469891710f24a7485881d500a6160c86287a72522431a2c1c6a1252e123485c84450062160a94bc44f090e4a5c8c1529da17a01ec41688c5122e1a8422781d9253a088436084870ab22026404858ca52f14b494b529d80f620ac49288b525370cd41bd843120f94a4e0ec807b104a255c46986a1089e19cc9498221045a1b0485984870f16196c39186c921854a660ea805325231a64907528b8d921bc203dc079000201ea93fc35b044149e6222803108bd225e22e90bf2176015444b90b103aa1a6c4ba869f00f220ac4928879041647be14991970dfe430a8cbc6c90e152c9e0b79196912f42ec22e90bf03b21a8c44b90b7236208bc3d590750442431c2c0856b24f9225e35181d9217601543398efb217a01e4416882b118a249447188b5112e49d486387a7128a0884111822d0d820a4c859842f059e095439190c30d921bc437785e10fb20fac93f4945866a0dec21790b32516469239ec7df0fc245d4861445da17e430439e844f217a1174858805323de42dc03c882512ae25143d587ad218e431439f87cd0ea614b429b853b21722c9c82b51ef80a642f4350844f00f220944158957124a234c4a28879116a47bc19d833d20ea431c2bc9290a3df0754227820d06f218dc34c90c70f4e43143e683070ea6415c296853721722c9e246867723dd1e0e2bc907488bb42f435081d908ba42dc8d8822f20ea0884028833506b601e4863882d0ac6231448b89510b1a1e0c1c583850ffe2c9a22ec1d92182117493c9154a52f14dc29d90b923de415a8fcc84f10b51e1e12883cc88bb42f40ec86a1089e0cd43c3907506be0d8c22e8485a1721234242445d8062117403d9033a3f2234a22ecefb1df21114018845f08ba14e403d852d097a415c415903301ea249401f88b5004e0de404382f9079a4a560cd81348f0f0cd485e805100f22094416882b12ae231449288d3122e254445a837b2526431c2b1858d0ffe1e0e3c386370f054a4e350844f0f324a463d38487218a123485c928f8062497a946d04b035641f239ec73d217d4a2e93982ad2513430c27d904aa50f075434d820ca50b1a8c8d8528383aa0cec8ffd1ff00f14a0614c820a8e7b1cf43d58974a4ef0a4c06c4975a17624be85e8055218e49d446d8955104601e239ed0bb218249dc858869b03aa42f402a844700f22094416882b12ae2314492892f11c625d443c927508f6083410590c70ab20cd4149873c9013187483e473da0fa1a7c85b90bd2176111c3d3873d218a187421887a50f9a1f7c404527fa17a41f4315861d0862357a39ec6510e7a1c2c31e86c7218549f61c58b2ea4ef1a8c0ec90bd2176015403c882d118a238c48b9275218e49dc83a836524f7088493cc22d0e5e42ca93bd07d217642f42b0861d0b1949d622386970abe11ea939c2af234949c6211926f8c1206f213fc93b0d6909be13f826f0799)) (q (ReplayFast.packedGroup 6 0x1b4a3ecc7c30fb11f5e3e187d68fab1f0c3ea4487889e121a17bc1dd05ed14ae229852a83f3075c0fc41bb830e06ea0e0c187038106e60c381b88fbb1f0c3ee446f889a11ba235c44d08d50a060348280a0af01a4942422183b60882333c0650ccd412e20e91cca03f1f148e84efb80da458277cc44d230d3196269846e97fb0f041dd8368940714842bd4951828e009a1adc7410f490a460678026841b1a3c0ea835b04190a2e14583b30521236e2ce83ad11b6248249ec03b0445245e353917a92231a2c1ad9244855719f415548fd8832449246dc92b118121ee12a809c90971aa4383484785f204ca415c1ab161d1e8e462887a8f03063c08546318c0a46d22bbc6a50aeb1b2432d44898076476c8a1822286cb1e0c1add1f70d690a060ec836522dd08f60ec835b0d5a08720dfc1d9217d0516494807992ba23f2001d01f028a42c40298003028a42c43478489089e06fc80f863120ae01e483a85750aee08f4958800280f3407c03c81452162000c3478bfd21664ac485c88470d6a499c32e86612182431414092530f0201da318d01f217a06fc24481452162000c3478559255620b44628917127a25442c686b50c621e8c83a85792542431a3d1d01f217a06fc03c81452162000c955882d118a156448b9281218a1e06415892510f249143d490c6828b122403c81bf0ab22ff4859901f04560512086c2f90219088e222866324b101e60df855917fa42cc80f8003091201e4026805300a2013c8589075209607643578579055a431c111833522aa050e462882d00f501e6244844f203e000c0df8079028615d42bc8577218e1a2c958823da1724aec02380031df63be435a92670cba198486090c50a9611cc8c6929c828742dc2448003217a06fc80f86b320ea212c863814308fe01b4858823d0f021e646324143837e000c85e90b70912407c83a884b218e050c355844f17fa42cc42388db0d121a3c86190b1055e088c3d1870c91b7000c95891a32171211e95d901e828742dc00186b303b242c411e87810f32280a03cc489217a407c00181bf0ab2415c955882d118a245c49e89510b1a01e42bc90c70d161ad431892a080f306fc2ac90bd203e42dc00190572556208c4aa88471056249443c848917fa42cc83a884b128a01e407790c721620cd40a181d900da4874156928c8913407c00181bf0ab21acc85d849b088e1a3402a847b2562238446d90b9124a255449d88230d6a499c03b865d21820aac92941bf97fa42cc80f800320fa49f40df90c70d1612240b780f5122201ac9348b2721620cd40ea8053041a21ec462893d2335122693e901f217a06fc8639057235642ec035844f00064ad4244428180060a0426d91a10de149a6115927ea357015493a91f3255506fe93e907d217a407c1ae91ab20ae05bc5938167009a01ac034806324d242ec0df90b0a35741f493e8bfd2166407c00192af21761aac03587a92356431485886610d1e253e02986b5129e4aaa957c02d0006493c33092aea4fb41d480f907d24fa42c495f807aa58344c421a52bf80061a3c416882b118a249449e88790d6a491433090c7255f1ea4862527da17a41f45fe90b300061acc115927d2176126c2b08c7aa527111c949507da03e000c35990b71222113c95790b1047a1a3c02992bf218e1aac83e52bfa03e4af602988710f0541f600192b1217241f495dc93b25732494415807aa0fb42f48d1862b20fa187450952b18062493692691da9097158c42552af92224ab60369162a45f152491751a380061ad493386612182431492d91a18d924ab2488d0bd203e000c35990bb0936015495890751222431c8d090b1255e01ea488c05500061a3493a855f11c2236c555892512aa24ec41189110d6a476c03b858b0cba42e401491a2a34342ec5fe91a121654ac685d90bd0ac24ac2425c33f109645563459154a56f14f422fc44508bd4ad635392aca5670754106494583aa1a3c4a242218d9a0882958c0030d1a111c80f805523de11ea957c1d500061a34416882b118a249449e887904160a4c93390c10dfe430c944c6a5232d46868d09288a55b1c6c861528980d207641b2921ca3430ab41579288a2ab24f44a891a0828b07648aa927f066a051483a884b918a20b44259256828b254449e8003066a0d6c863868b234101e602892ab00f205128cdd1db0d6a42e433090c50642466a93fc1d924fd49f60ec915506b6431c2b1927ca55700b403b52938ac211ea930c1d524c124262ce890912a6247293fc35922a94956347845ca447019c8b251d98cc248d285fc6ad24fd2ff639a8002929f488c416493f8d3a1b0a183c307109122e6216837a90930cf48ec87829077255441d47e7803a03623f2c6010c5112064b488b9075901e6424893f1051000e85f8079009a000c036806b216241d480f84810f561eb485e90c7218a0d1c34c85630e7e1e144a78951127e2314414884b24a9120603690b103aa407c0359075009a42dc19d929300d601b4858901f216e0134033904b20ea006c9418699218e0cec34a90c31df20a4c38687910f261f943f381c109021b040658bfc89031a8424052a783aa0a64949c07b23fa081a497c53900760432001d0bf00f2000c85d901f0f5624ba940c53b0b152026368870a88bb07549404003a16e42ec02692a7217a000c858805720ea) (q (ReplayFast.packedGroup 6 0x4c0a930c69524c14cee39090e521fe1214984872521ed1216242904ea6734cd433b8047266611bc86584ad266f097c0505335a05200a4017802d2196417c999c2350cf24c5618e81fe890b40a439090e521fe4c5401890ed090a40a4387932b09f6433c878933180da463a98ad31521fd4cae34a892aa63b0c14995531589e213ec98a931d21ed4ca60389028a62b40a439090e5009e43fc27d90f122fe01b403890cf10461a54387892aa61f01ac8bf47218e4208b48679029262a411c015931f261d4c9e33891eca61f43fc34a902900ea208c3879328a6131a8498552ff8d2a00ac9874721a62a4c9c87b872125fe19dc87f84ed26114cbe21890aaa65719bc0f352ffa1ee411c87684e125fd4c9e87c932721da19dc9959324a64f40a498a904700564c7c44b872120524c54823802b24be440433a932b0d851c8639090cb265e40a498a904700564c7c87f8075104a455c8cc932721d9466633891988e431c84995c6a126551c8633c86c30e424cbe87b848f26574cac878532d8f5a43a2995d0ff0d2640a498a904700564c7c03a882309f61c3c8278667219e4ca637f820aa64f123427690f0a64b12443615323894a1b4a990c02b00e1245648a8378a63f40a4029804f219e199c827531d891e43c298dc7ad0aa54c6659987f516694c560709314a62f1a541055315a1ee1c8639090fea62719bc98653118d2a014c987c2a324914c363d69100a617123c19952b7a56e4402984d0f1260f1a84361530580d24b6a981c48d08dd4c06357821ea5ff12e463b52fd806a097c8f152fb80760c0c0f352f980ba0cec95952f78e6a439297ac54325e723fc48c52f18d0607fa977c59f0afd4bb61f69132a5d7052c07f52e98cf207f2973c61b21552cf628290ed03be4394823828b09c2097c25c8b3c903300f433892e50606236440c81e6a5cb14e422f52e38ed6154a970c52d02654b4638f92d0a5bf19c48f1914d08bd4b7639b90f6a5b71a8c33c88fda52e087c0ff88fd03f94b6634281fea5af1a140fe52d584f607f2409c81311bd4b4e96790f0a31347743329188a5a3245c87f52cf89de43da966c4ef21e14b2e39990f6a5930cec90e52c7823a0fbc2f19104a58b432c33286b4908f00f422f81e70a5a211a961c8251046461438781e723c6082c95983d905fa0914202883f114f229c1a544e780a64aaa270c4e10b46139a940c03b250148ae15c86a922d90a4607a8291245525a615c8968828303bc0a052bf80be4a4a95ac7570cb509de1c18438810f09dc3668086a55f455c8f652a384a2196a950c54b08e54a7632486eca523186c2c64087810e094a946c415087d4a1e3b5854ca50b1a748cb52818a72116a93ec3b303490d3e1a78168928b01744a2525b8642153292cc6a722c9495621192538c124442928c335041948c68be858e92471b24491521d8cc6083290bd157126e476a8e9c6610d6945be01b916ea3a319b422f51cd83562c4a8e5c3e9220946ee20a81b8a3670bbc07f51ad8c5e47b28d5c5ab0c49468e431859c925b152c49641c18c1207028d0c4a7011d3bde77a8ef70b75466e40a8878a33312e48f6518d8ce61b0a265c089099642e28c3c05924a945ce347820aa2df12e48ef51618cfa11ba89bc41906d1449e0518026a24b180c888511d866a1e92863c5d9034143162ea8628a18716a42a84c658a72163a4bac2af12d31aa410f495d96e22c6c0e18b08890f1abc24349578d42121a4aac0c5101d254e029924886cb1a3c1b2484980a6212202bc06100ad25360ec917292870f848934933889a3192498c04f24a90c1e02983069257014c22e492580ba25d2491c44d24b5136603084d89243111c928491f80c24a8a48ec1d323591dc63e187708fb71f6c8e448f78a0e474a0cac17d032906c60bf81b08f9f1eec3e741e383a6078a0f3c1d303cd065e0be8196833305f40cc419382fa064a22dc44508b5233e1ba911c836705fc0d941af82fe06ba103c1d5040d11ee223847a84170754105420983aa08223f1c7bd0fc503ce46780f28107233c0414863919e218a42bc8cf10ad22f649588bc907b24ac41e482f925620ba476c92b11ed231649588ec902f231440b48b7918a22da416c8c510592056492881491c324944704839924a20e2405c943101523ae4a188ea9067254c419489d92a6227245dc95d117520fe4ae883e9063257441848e792ba239a45fc969117d22964b488a490cb2534432483592ae20d2004c955001118f6499863c923724c431e459d9246167248cc91d0b39230648f859c917f24642ce48bd9242167245dc91b0b390eb646083ac908722f41d64841917e0eb241fc8bb075903ce42180f2907b21040794833907e03ca418c83d01e5020e4198082905f20c4041480b905e020a004c80b0011205640a8008902f205c00450c1830a4a4285fc061250d0cce2278332a17b075c91850bb8f8e485a0f2c66b03c942e622891ba88871f0c22150b78bf6472a236c44d08d942ce2099136a163075c8cc507d889a463283ac6a3236503fe0c480fe8e971f1c3a5425383b6094a3f5c7c50fd51fbe3e287ee8fe31f143f8421f83b2087a10ec1d9043912ae22884aa833f06140cf41a1830a06820d3c185034d08060eb820083ff075c0ff41fb83ae07ea0fec1d703f9086e0ec821a88e7113423946d38f92) (ReplayFast.packedGroup 6 0x4b2c04ec685009240a4016804f00e220a44598825108a20d407090ab208e063c03f809d013e0954256930d08e60dd40874955a052417c016904f009e49320a0c823234a1c3c41281d525f20cec0778639040e25540a0530d80924c3485e530f905222cc181837c821f14b4087530d85f20df2962c30303c518ce07390cf2052413c027820b040e1a6c19d90f120f6123c98741e1a0be078487e92cb2052417c01681e121fa4c3487280e7219e139c412904f009e208c387917305261a3c1b7893b106a42ac31980e1208e01fc0c7809d04aa0b8c11892c48c6740a401681e121fa039c86790f909ce2094827804f10461c3c8b9836f127620a48be882710ca1a3c0ea84250c3a1ad42c781d1039e18cc0828954a6db1ad49a3c65d0cca1984865910100924d529a2c685268d4c3607390cf205200b4827804f25ef491c8c341e1a0520784865802d209e013c967930c83c3121434e9029005a413c0278679046a1eb487c91010a7601cc412882922ae45f492f858f21da186499290f681cf40a4827804f25ee43f407390e9266a415c3d6907b2202078482f92cf219641d403990f9104a20a429d915722fa162c92f856126894b3e337830900e245ae43481e683c34bdc87e80e721d220ac0f090ca9057011499941e1a5ee43f407390e9266a40a4827804f23f64bdc87e80e721d21eb4880866f266a478c97b90fd01ce43a411781e1259e439424282c916460adc97b90fd01ce43a482b907b045e078482790ab037220aa073c1e125ee43f4814904f259e439402780e7219600bc9948825104e455c432916b20f64e049bb90ed05f20c0c338905f05664dfc09848478ce2211a8b5c0e72196413c24286a9259e43949bb830320be03d40349029005e013c99488291166078494f833522da45ac0b482b712ff181c88840e7a0524b3c87281e125ee43f482784850d52013c802900120ea08a49be90ed088a00c49948825105220d445980e700d24c1494b8041008a0cd4823905f00fe25fc1bd8379101e0b34081809c81cf4bdc87e822920ea4b3c0f0900520024db4036848f25b60104073537d845240148009353091a01a49b6d0f921e216049b6907a83c34bdc87e904f259e43940f090ed26fa43a49c090cb25a641d29c0c67726ee0c0c182905f2202152c02392d308e14df633b84850d5208bc36192d3891a124496941e1a052413c027803103c24404038882522ae497c87c41e1a5ee43f40f0937ca6ff063485581ab085a072a9bec7ad02ed0d7e11481fe856740a4018852d08bd078697b90fd2052413c96790e5090a1aa40ec804f200a4004034905721d20d7c94b916d04520a4c15b82b3219600bc0388825104e455c8c28895263a440433a937705f20c0c82f80f5215610b416781e104be411c05590ed08be14b494a937b879a4de63a282f6815700fc226854b004e11cc0558134a6ef40a4017804f00e220a4966c8b3234310bc1be4363891a4b321afd02925ee43f482b90e900d2413c027900520020cd41af91a121964b6c0148362a34340a4027802f06c701c441488b306f10d7e1af8363090a1aa4802900123420f341598808a68b43b424690f0a343052419a9029259e439497b90fd209e013c8d090ed006201c441488b3268946861d982f925ee43f482b90e900d207648029001089a19dc9a990cb060a0c0c880905f008e152c94a8027234211ca9a1c82911664d0a94ac03f252923f6342804911f928068ab902900564adc41a81fb03fe0954024809d21da1114331845f02120414500880ea56f19743428683256e43b29bac0450d060c9c0ff5373920e15b2968d2d10e6e122c87b52f7a59e4bda9b8c66525f94dbe342804908e54dae04490b8a6cf1b441295363883a1c32967c485055e1aa4827936321fa49cc116800b00da01a410e90f120f64d9c41488b326d61c2c38686d1083a4b3c874838b21f216049b6c561165d4b3e19a837306d60dec1d882ed084a07fc171828f01c24b3a9b5d26d09094d8e827936326cf40a4027935b208e4d9c8659369805e01d29b3d029044a09ec02081fd0d0a43b49b2c03100ed4d8e24282af0d52401480093632196089410f821d00161c34385841d0c821b440fe81ff04f248129b1c485055e1aa4332935f21e23bec0369361890a4594825870ca6bf0dbc49d9234a6bb1a2435a535b80564d660278074a6af03d418e8132a4ff089c93f535584620c7c0ff5347809211c287fc4ad23d909fe1b7827e9267122c4994485a1fe121438d90fca677152c8ec91008e4319c497244f38cee12444994485a1fe4cec87886932052015439090e509e643b433b8485219e0a6c276820b21ee21e4248836f126601d40159046890b13cc87690ff267643c48148055090a1c84802900100ca4d4c9a384ed21ed4d4e02492daa68f19dc2488933208e439481490cb005e01d441291850516097c97e81e3189a19bc117910121d20c0c82f892d808e24b2499c043126513ce87f933b21e21a4c8148055090a1c848728fff200600c403a84f309ee13b441288231052455c8c2870f23d222cc930847b219e4d1c865867125fa4d4622f91ed0b8e4d3e28d934d89864d2e47588c0a68f4d1c83d9349a57e43e29a3c6a300ca08a494b8335268b415c8749343917242aa9a0d18f21d94cfe8cc90eca5b708a496d533d8cee)))) (q (q (ReplayFast.packedGroup 6 0x42e814831520be00b400390fd0cf2121404e82b3219e1a6c3198053200a4004214807712a6209414988450646007400780ed01f603640ff81fd036a0be41f6810a8647121404e82b3219e1a6c8148053062a417c0168077104647a423d85590e1e42fc19a84290c6605e40b443178a7a474218ac00721fa19e4242869d0c6640a404e82b3219e014c022933303fe10a418a832301ea0c5c41191a500ed0c5e07a8485013a0acc867869b2052014c80290010e1e47a485f820b08f60cd4149855902da06d440483cc800f40a418b800720be01149ba831d220207fc3309182800f0c5c242809d0566433c34d84472052014c0168077104a208c8f4847b000e0c7c88083258cc2493a003c5f3205200b48ab92b7090a027415990cf00a6030c37c8fff200607fc024804121da411c331845f22de280428d800718c90c5e242809d0566433c34d86332052014c80290010852473482f802d00ee254c412882306de0a4c8ab88450e1e47a449d92b7217e11ec19a855923a6440490e866321da01240ff81fd05f20c5c1929243003a464c0da816ca48740a4016809d200a400406c9195036a03b4085d0ab079a042c139818f208d48768148429239a417c016924ea3270034045919303fd4736319809d20524dd407a91010cc2493c8d2c031005643b482380852329460e34290ed209f00c49274633a052027403390f1090a0acc867869b00c641ec319807a98cb455c02981d50062198c407845f23da128c2e3850116272074460496980ee18ce41191e9269110a6242809d0566433c83d90e900ae43e2159c06512d10816416807283c3226418640e786de24ec1b1409da052413c02781e121da00c403a836f1276039c04e91db21f90276814904f009e0784876803100ea027441291570409039e04e9029209e013c0f090ed006201d4412915701ce433c34790fd040b40a401887ad21f2497c880409d81ce027419a8b1306d90316925820a813b02748e680f5027243a4814904f009e0784876803100ea20948ab80e7219e42ac87c925f2202469463282b324862c4c19c8337018a40a4827804f03c243b40188075104e2194412915724be44048d2809d01ea0acc632924301ce433c1b7893b23aa43f4414917d10461c3c34d820521e218cc03590f70c3607342c681a90ab205b2062c0e7219e07848769029209e013c0188075104a455c92f9101234a117c297882710ca208c3878445013a04040ea8fff2006082c14f861d039a074406284292305475634791da96270274814904f009e0784876803100ea20948ab90f924be44048d282b318ca03d458988230e1e039c8679005200242fc90e90f121fa113c03591d5230203928eac03f252a04d489a9126a39b05dc87480e7219e41ec19d8b13209e42ac0dc91cc962743a4814904f009e0784876803100ea208c38780e7219e121496990ab2606475483d833b0356081c58982932619475698192d3090a4754952530d88461c32981c48508324d8a969c17721d240a4827804f03c243b40188075104e21944129157013a03d485590f924be44048d28c6505661874921843103a1490e04e818d248604d2952c09d01ea40a4827804f03c243b40188075104647a407390cf02c6059c035855921e21a6c23d4c65a34a40a4827804f03c243b40188075104a461404e82f918c9490e81481e121da00c4827804f00ea20948ab91ed230a0274022803f2196411c04d91e2a34b40a4827804f03c243b4018807510461c3c04e80e7219e18bc338866308ba432c87e90e504664dd28c1c8431066203a632c1e7064e432a4aac07f040e033409d880e83c3078487c42a18cca00bc347804f104a208c8c2870f123a079c498917325660b9c1ec829f0542192e240887d04d507860f0854780f640a20f0c0e7219e40a4827804f10460dbc387893b03c243f434789310c964acc87293470a8e43a20f0c82922fa0784823809d008e413c242869d0cee13cc87b84ef21e21234238852d2306490a325c36f1276039c86783638d1e1ad20f0c0e7219e40a40f090fd0d1e413c9ad88230e1e013c959836f1276151c1b190e88a93192c952454781ce433c347809d008e0cec83d86b501ea1974332866121964404193854b04024dbc05f813486c7039c8679029209e078487e868f26b6208c387892b21ca0dbc49d936c83c3413c969809d21f240a40f090f101ce433c34d84470cee413c03f802b008e04040ea804f1ffe400c23784ad26b620944118835101e1c3c8f480a1013e082c85f92bf08f60f7c14f82a105d2156c419884283c319dc04e84850d3a011c24684710a8e07842d5917f248601ac2bf41e1813a19dc023848d08e2152498184850d3a413c814807f0056024402790052002138c91786c324861814386829305ae01c48728825104620d438793390c6643a204ec0e7219e40a4827804f20be00b40f090e900e220940a0915720f60274317869b0d1e43c487e806b21f24d04087c02d25c902768279029009e417c0168071105245f404e90ed215643e430e8c64813b039c867902903c243a482f802d209e013c03888230e1e1174872810f21fa4acc04e90cb265e4c3a04ec677090a1a74119809d0d860d8c87b410fa052413c82f81e121d2039c867804f005a01c4411870f256611748728825230a4774865895521da) (ReplayFast.packedGroup 6 0x1c04e9029009a01440298055263e41ec86790f1057208a477d8315091e12348659165230643dc0ab8085167902ae003809d090a40a413290cb01560144029805520f6433c878927f0572089477d90e921ca0cd49a1807a815702ac87890fd013a019c814837720be10ac87292d1057510ae13290cb015643c487e84850d4e0274033902906ee417c016932906de24ec414917d22ca156418a8007044a433c34786b50cc643b487c848b0b1a4b9c87b4377815643c4814842b208e00ac1bb836f26510dde87e87e721da198c05590f1090a1a9c04e806712760dda3f3c0ab21e243f4242809d062a122c965442ba1fa027403380db21ca10ac96890ec88570994865804503ae113c04e8067010a009c07a907b21fa40a401886630856280230ac0f705ed10ae1b7893b21fa1214353809d00ce0dde35a868f219e0ae49b08efa8157099486590fd205211d40558029006200b401590ed20be411c3428377267611c49b784d309350dde95d9028815743f43469329104647a49a480aa86a7019491541cb8946020c41788f90b3a0eb428086150856073a055d0ab013a43f4346826521964ca441191e908f6156483d870f0156433c85f833522e60a4c3c081a900c62094422882710ca0dbc49d837721d22c9c82f8007046243940e5835285770aec8764353a08e0d4c04e41cb831e072a3c0c0630fce05b20e5c2cb03950dde149870f219e42fc19a809d00c643f434682652196001c242837323a608fc88080db0d06411c386837702da06d40db87ee86ef001c00780ed01ea417c16e820121560be43c040ab813a018c13290cb26520dbc49d88291166209c4328825106a001c242922b0572089411390e521d202ac82f8377003a056406c437784ca432c87e868d23a644043418335013a018c23a81d7215610b41bb82f910f6411c020808501b2465401380dd029e125c4c9487b885a063c0e581a901b2003403e887b040102ae13290cb21fa1a341b7893b000e474c8808683044a027403181d7008a0c9c07a935f0402198c876844d0156152c908828d07e604d20c8c665005e209441191850e1e24740f3917307b209140c84265a1fa09948789029234701ec332935ea32700bc8fd937086a7037496e426583be001c04e84850d4e019c8b28265208e021406d8241047648ac15c918306a6036430381bca30748ac15c816101b12806814880980a201da132d0fd090a02740339029005e077c0038265058a4dc4120823b10da48ac1b7835900ea014483d4265a0520994319d2b910d90c6e029807484cb439413290cf013a1214033922b05621a9c9b04265a1fa40a4017891d04b6099433281e7090a027406186f91ffe400c029924703231a3c02991730c664aca003c09d0186121437c90291ffe400c15990cf00a6001c865802f00ea209441191850e1e0c6c87280db208e064487e868f0cca24748b992b303ce099412d863385ce1014191c2a9111e21020c8c485013a064418d90e501b6411c81482b3219e014c00390cb005e01d44129157062a123c246933f21ed0c6e8148485013a0acc8678053000e432c0178075104a46140c883150636411c97e93710ce243f424690ec863740a4242809d0566433c0298007219600bc03a882922fa064403386a722ca156406e90f721564a4487c41d1884618243f74191a1e20644242809d0566433c34d9029000e432c017805301861be47ff900300ea209441191850e1e478c0f390bf04160f641738405048a20fc44582c90551064618d80072196199487e867121da124487b90f9090a19bc880809d0566433c34d9029005e014c03a84eb09d2208c38791e9217e082c23d9293052610142ad9029090a027415990cf00a6001c865802f00ea209c43290f921ee18640c8862b18e242ac218932c8323027483d806301863ffc80184250646411c85581cf03a206cc0c891a28647027404280d9215606a40e7431b864643f418d90f7090a1a7404e82b3219e40a400390cb005e014c361865d0cee43b403a8509255e209218dc4850d3a1b0c32e831a86ab18043f74323a596001c8658665063740a400390cb005e121404e82b3219e014c03a80df01ba20948729047230a4bf218ac067122d0c4e34e810b8cf21b0a003c10b20be4dd48809029090a027415990cf00a6001c8788633122e0c4c87e86610d1e011487c86b5126e455c94790ed0d0a07fc18e87b4862740a424690ed11a643e2085c633000e43c424286a7013a45942ac90290566433c029802d021643b487c80770a7246ba15dd0f9044700b495590330445042e319800721e21214353809d22ca156448b90290566433c029848b21ee43e4955882922fa4b9c2c640078c66121404e82b3219e40a48029001000e43f433c831520be00b408582bb064641ec4048313063e0c6c8808a0103fa460c18b90ed089a48441e681b506aa0e540b15183a05200b4632c053112d2806814802d00a6012421490ec9013042c814831520be00b400390fd0cf2121404e82b3219e014c0ff804921da1eb48808429912e0c5a191d029062a417c0168485013a0acc867869b00a625a215dc10b20520c5482f802d000e43f433c84850d3a027415990cf0d3618cc0eb8053200a400400781ff06260c7c18d82bb12d241ea15dc025003a03f43a5865b0da20f3415d81b501b1)) (q (ReplayFast.packedGroup 6 0x4e5a8bfd21d17a24cfc0bf862b0a0a144c6ac85cf093e17ec8bf8d6107ea175c9b687d90c4e358c2ff87bd081e1bec6ae87630eca356c68e851b26be22fc45d88fb12d623cc2a187e30abe13f28bfc62b0a26356424f85cf0f760f8c9cc87f50f9e358c9c289590c02356c45f85190a3635743c8857f0af605548bf87b6a67f05fc3a6933f1ac21eec2e887cd0c56141428993850f6635646ad87750fea127c2fd8d630f221e4c6ae8d3d0a3604fc45f88bb11ca241c25f85370ae14e6636a86db2732356299fc74d267d4e6628985d5016e4b4a9cbc0a5004d4e563b1933ea72716ac271537f90062f92981c1c326064b0c9bf921ca723138c26f938f8cfa11c29c6c8bd12c54c0e99c9302a70320844815303838e070c98141e1a58607840e181c727024874981d303271745049c4c8031b1d4e060f081c326ff200c99c8be524ff175c313860123e71ff45f341e1a4fe4b0c5b483951a3a4dfc0f0874d267e47cc6b0533f87ea175c3ec51f38ea24e220f0c373072a3474173937f03c20f3c1fa83f31ac22f442e891f302124e220f0c373072a3474173937f02fe4e046b085d70c561f6487286270a261d8c6ae85e90c024cfc6ac8d5b0a36358c5e885cf093e4d7c3de83db117e07829c0c373072a34749bf938127134e146ad5387893e12fa9c2d0770c024e0e3fa8d62a7030f74173935f0b9247ce186889d0c56257c8f987cea6ff357c9b0937d900235829bbc1250aa147ce28991f2a61b0fb490e811d26194db63008626a6c71b6c25f536187ea48742f29004a6bf04040848bd126870fcc98653419152217299dc06505814ce61f9933ea4ff4b0c99d927f26720fcc9a0533ba5864cec99f924326864ce29a5c52501fd4d2610b934781aa0af29a1d33f2683070c1c58bcca67f1764802533ba6762da40e38b76a43b48745e881c717c54cee99d838b1a914cee0e39339871634f299aca79038e2aba997c0b3033e0a34143811b265d4b0e99692c2a6670b7c22052af8bf64aba997c67f03fd4cb616f92caa653105c300843d0f521fba98fc39b08794ade3fd92b6a62707a419550ed87ce0b4c876530f81664502986c0b3033d4c0e0598be2a5cf175c87252dd893e1402969d1ab09c54b460328026a5970e6c22052c385be4ae6220839916514ade3fa8d8ea55f032c0d952a5a2ee1402948c411070a10e293fc3e707e6490e5828b6903862c5a915c603223148760e281c31abd47ce36d8d5891871ef43bf82e71185473620891cca3a310441f591cd870a10f28d7c3eb21e141ee20f907aa34b032c2fd87bd0e02140447988f9103a22ec431896f036615a43f15183a2b21b542615029a05214028b0c3c10511452620b843ea227180483b51018eca1f6287ec8bd12e143e647f853ea1ef1d8c3ec48c391861f8a878c2d921db104c21f50e9913a0c32872c5ff0c4d433e9a584bea1970f642e3809b215704240cc507b81ae449283bc5d30c4d417e1cb82e10881411e20b85d907d20694070843e92e70b844b95029a2ee06ca810c89311f140664758852a02f258447584c2a00b02cc0d250038aa215347ffc04722c1280602281f892d31dd41b54847841e0af2420c67903f520be2ec914e8d2f17640d2448380d6120a2a3c39b02ed128e2088383087910ae21584a300c2017c80b44a38856408402e901888570144029805520ed0dde029869b068b01dc8f9847a84cb19c497e425d8a7200ec8a4845e839f19dc34b40ab8c664bea04ec03f026a06140ce85ba800f121404e8007015610ac18a90f1039e1a6c867822d045e43944178376839f42ac0e790f7090a0274215831521e209940558007018640a47ff9003108e41ec2a390e505760ddc11790cf00ee074c22388251046461438791e923c642fc23d825d04ae0d141a0813d1082203c251880a86ef0274814826521ee42ac0e7907b0a8e439415d9047010a077c0038485047201941bb4547890a0274215831521e202ac0038667046e151c86790e910461c3c48f4847a156073c87b8485013a10ac18a90f104ca02ac00380c30df23ffc8018547104a208c8c2870f23c6079c41783d921ca199c11b80db219e43a482390bf04160bec12d8339064520be242809d08560c54878854710461c3c4178825230a455c4b4905f01ea018c85581cf03be43dc13280ab000e40a48029001058a0aec8238085007e03640db8a0121da211c0b7814f06a608e2500c03f0cee132c50050ab92d2417c0e7842b0ce219bc876892d220125a60e790f7090a0274215831521e20994055800720523ffc80190ab21d208bc867869b12d2432c9618076a19742ac87481cf262602aa4b4c485013a10ac18a90f1000e02ac85590e9045e433c34d90f704ca25a481450ab839e43dc1329029060601dc41488b3265e0df20e7d0cb090a0274215831521e202ac0038229219e1a6c11990e5046a43a487b82652652208c413870f23d2219441790bf123e11ec19a907b0ab21e040d490ab21f210b430e81cea1ef121404e842b062a43c40558007205200a40178031005a00ac99a90cb21da417c82390e903ae08a42268085219e43e402b907b167b018c8894a01a45e11c243dc0f9004d20be132809d090a0a4c15c90cf0fcf1a6c105442b81561b04003437785720d4c38680d9083a49ba15dd1fb25f9099624280ab0d3a) (q (ReplayFast.packedGroup 6 0x19ec3ab86f10d921b3491c8d4905ee0b9c1e6830d0842227c9b08d00a22f0dcc1ba91171a914fe693f81c7243a200c6c793f78bca4fd61fb87d8a7af0e7416b93e8a3570f4c16391aaa68f0ecc1d78211268d49fe93f8d59243a357c05a914126f949fe90e8cb127ae1b7c93f53f38d0608029ebc3e107b2358468e93d18bca4f5a93fccb124fe4f446b053e9842208e29e8ca75266a48748a080a3015a17949ef8111004e0fdc0d18d5b0122127c6af850d0b8212b42f8817f098623944778887273e33c406a93d1117e0eac13582c50a2e03a29e8c51b1aba1fec6b1938d88424e0e3c886050fdd49fe4008d5ea18f047c8604ca18c0a1e442bf496387de3282236c7db162e078423681c31962258c2de85d51ab2175c6b085d31ab6431c31551ab848a09aa863c6e10f76026c1ef817f0a0a17ec24f84c311ca23bc47588bf10ae25840cc85352739258e0e18cb102fe258c2e7809b0bf6127c36f8509098623949b6896711e2358c3de840f0df622fc3f184fd21ca15946ae4963838632fc6ac446da7061f6c58b817f03c249fc2ec93e308da32c468e83d927d235849e893f31ab61d448728d5d0bee146c9c689631ab246ac86349639ac234746ad875107b24e749fa8962a71b1eec2898d59273a127c9c653f59ac2356c3dd817f0bee146c24f88bca7e7047c0bc53d18b9217346ad93d11ab14fa62ec83f72282068c05a8d5b1ab218ac2e38091196205fc28286df0bf6127c26188e526da43946b18d5d0f7a4f7628d88bea3071fd46b050d1841e0db2236c7db24fe18ac3fe8b17270605fc0f085fb086217649b68179023e361c2898d85093e11b49ee90d121ab200c6c950d18b8e14148a0918301c2239479990d127d243529f8c0c303654fbe08f854ea7db171c9a653eb841e4e465fe82bea18f176405a9391218d460e2ec83f7228202448c153e98a5e22fa9c8c11b023e4e4293fcbd124fe4dfc5e853e78c024f9621087f0a7070e549c153e38bb2447a9ebc11d27bd4e0e3ed8b1727ae4e0a9f0c0b522814f7e1fb9104a7bb0b3466453d7a7ae175c9ee936d0ffa34c29eec1c30bae0dcc1c5839d26da43949ee83f723e54f763ec874d27b24f6c09f93dd020244148f953dd85ce0f441868899114a233c3bf8c80a7b71ff46a653d98ffa36329eac3f727aa45029ebc5d706e634741c5936d1a7a358c872840705ce17f46ae813f0efe0d2c454896d0df61f8a9eac4d508854f3638082a8a7071f6c58b81e1279a4e0c2ec936d27a7200c3fe8d92a7a3047c9e7c0b503414e0e9e685d927054f369e693cf270735849b69382a79f070c9bf53cd8baa174c9e7839d27994f3e6588d1d1ac22f446ac89651ab54f360e18bb0a79723ac42f53c9882e4ae29e3c5d722b1445638091150fc54f16356821ca6530fac2eb93290fb14f0e1f584a2a77f0fac98f53bd87d645629d8c3e9263d44262fe840f0efe44229d6c5d926d94ae61f2838d08794ade16482450dbe026c135502b848a032c1544cbf8a2618aa5e1c41708791f6e95c8b1703c21f6c1cd89731786105c21e83e907d631f40e2880117c9328608e819e97872f0c4b98ca10bca4adc6c988011b2132866508cbf038a31f2814c67f03f932fe3fd8be297870e6c22082d9058a25cc6298bc318fa07145d84ca197ce07146c84bc387d24414251811d178635243fd8d4c978706945e18cc50ff633225e1c091081605fc12293b117860f64173864b0f7a32025e1cd2d0ff634c23edd2b9162e07849df862b1786175c1f591590fb219ec25185130de2194432986550c921f6c96582e10d860e6c87287a50f6d2f0e1cd92cb277a0b1417082d90c5614142a3851301be04e4379817902022f0c65f8ca108161bfc2fd849f019640a25e1d3ad20562f0c20582450dfe17ec24f93c18196408615490210a0140ae36f809b278240ac0658d02a7830f7c2e886dd0332214c441939f18a54eb667f840b048a032c37f85fb2759441e209910692cb0f7c865875110ae25949ce53bf905e4ef696580e10c554eee122864aa08f176482387e4a7731d2430a521ba4361f8a884c13f0fc644240d953b7a7560aa29dac38f08794ec636a86dd0dbe456405a8d82a75b4eb415452b9a7624ae29d9c67f03f54ec61708b28a75f1e4c3f753ad83664eae4308890a7530f9425153a78ba643929d2c3e90202067a9b0c883273d454605a9150962f4d846138b17073611041708c00a74717741f590f6a743170436f850d26bd441e16c9106a73f0914164826aa73b1b842e687cea7370fdc8ac539987ee068a9cbc30d270b22744405361a606201c61a535f893e130a986c67b25154c0e4018c370bae4db43fe8c38a2ff23fc2a15149842e48b20f0d14903c245fc61a81c917460fcc80285e5100a30da8bfc1e122fe30e48a486010c4e175c961c803186d45fe3fe914983c2309c9968b1684ef104413b503b87ce0b7c8a444b385be10fa258c38d0881078696181e126062da48bf83f3017e45a46ac8d5b270a357c9b0930d1ac234749af90050166168c0cf811b022211b43a883dd0f7617c42e3817f02ee4e5c6ae85870a36150c47d88ff117e257c3e784b1096640ea9cbc3dd14f229d409c815502ae009c9088d3d011e101c17380c30366216c44d895b061e1f3c0ef86d5051d4e1699c917ea18b144c862533f815e) (ReplayFast.packedGroup 6 0x292633e8a48a8473d145118f4928463c1ca12c68f283e1ad449d836f00f6374aa11d4231e7a1abc7a480291d1a16bc2da8dd3284a3cdca13857f22c9509e03d882522ae497c3d48f58a84b0144a0f80290092011c7778e5b255620941b791851276079c1848f5928361ea47ae542380523a347a4868d257e017c471882d00e6374aa10c6490de1507e33186651e6e0124777541d86de24eca0dc68b0d69505e0f98286a80301240238eef23ba396a524c4d108dd288e706818b0312288c5248027089e3cf46e98055089a3cdc7a2803723cd2b2e7a2844f1e7a113479b85af0b4e16d43d687ab1eb215347ae857b0a6e157c5654a49944600140ec8f0703ae3bbc1da83c7050e19543398189030a0ef42d383c30dde1f643d687a70ec61d9479883691eba04d419e8e5b06062922985c9ef03862a328f3c073104a208c8ab91e9251e1cf47ac87a71eb92ed632486f49447374c511869d000a19cc00880130d92196c7a294171e6e2ed48c08f3d00f60154412882322ae47a494792751eb21d047ae4bb59e8a3cdc70685a70b6a3d048f384b9176a1bc472d804b0a9e07ac29c8c8294473d14a0b8f371c1a374c5118f4109722ed472d814325012ed601480451dde050c8cc4a23a82e3cdc7a28dd31ea600a470681850b5e0ef451180451dde19c403d882522ae461494791ed23c63d6404d87f10f4e3d743f08bbb0d822f9a511c005282e3cdc7a28dd31ea600a43398e0d078e0ef42d385b51cb6012c2a7853900f620948ab810f250218bc2568bb5045207ac78382bf0de2254c511864905463cf49858e38976b0614a008bb4944701840c5818725fe288aa0ccf3d09da3d02a0bc005078e0ed4024828713b219cc2318491091a3d0479e84ed25163d4aa04c6f319971d8c2a849d9830e078475d400593b200147a68e0d19963cdc6e980491dde500e31981e4999700147068f4d13b219a466582671dde01146e98e5b1e8a043c0a1c14311b1332e2d385b908aa13940028e0d1e9a12f44ec83b5078e0a34a0180451cb611542d385b519963d12a01c0051c1a3d344ec80291dde12f433481e511af21b446b91eca803063c75d40058e5e00146f95371830e24be0f08eda800b1cbc1da83c7051a27649b88f9300523894a018f01008a001439a8fe6800b3e4ca018f010cf239dc03d8825104620a48ab88450e1e22cc18b8ffb000a24bc7d78bdf1e4608a435181fb28024a5c17c8f7519830cd41bc4bdf8316061c34d892b281124be73b8f93030a169c2da8fd50a9e4a0429c84b91f8a123c660809b17bd001633c800500a63c8c11481fb1faa0be4497540384ca21b41b794171fce500ca038faea82f0994436836f26b601d438f8e4b00a63fdc51382b91e45500e132886d11ae0dbc9ad91991c964c247e253718052012402394031e0237cc73b807b1c4a20948c291e326e24b143378fe71eea1eb47fd541580fe0282665c54f0a72332aa09c69b249139fe3a881091cfd504644b91eca81f062c0c382b901b1503651380e2a8171a8c10f5403a816500c712540b84be098c7805405a80a0a7414c8f26a80b16e42d785a70b6a38dc14d918a944f062c0c380d89447036471c49d9876a0f1c14685b90312169c0c5818714463d3470694051dde099c51384e5089a009c0ec864f13b23c1c4ff940f03ca3cf4433869b00c21c3c105829301b2032c71c4a279dde099c0c4818b144e12ec25e8f411e6e113401381d90c8e11bc248823b13fd50167068f4d0312062c0eb9195004e3cdc22784bd0cd200dc79e91ed11b2374c4169406945306240c58a28a493062c0c380d905264922514c1fd03ae19140134a278312062c5138a29004d288e39783b5078e0a34a02818903163894a06802703ae3c0412f89ff28163e4c51181d7076a0f1c14685b90b4e504451384e3092208eaa08c1d7047612442848fc4a81f45ec246823aa8170ed41e3828d1e46075c7808e2504be27fc2dc85a708aa09942728867144e1c3c25c8fc528163ebc8c0823aa817062c0c3869b00c2502aa06c3b5078e0a34a028e251e46113c7d780610d3611347c980370316061c6f9807510461c3ca05c45d2813082c93b8e4aa80b06240c581d9004e113422786450e5e38947c98faf006e501478081fd045237cc7f3924d80aa1a349265405889a3e4c3388037089e3ebca028df2a80f015403a540580aa0aeaa01c2611c111dc62ee83f10ee1204e2af881324e923f6357806d11f9500618f81faa7ff026c0cb53fd841e0e1c11f53fb88a6113c2be53f98a0e170404d819720324e2a465c8a911954b8e3e486cf0b7504ae09592e2a7eb450401f8d2c82bf056c0af8026a7bf0c9c9f9539b889a114426e538b8b824d7a0b0c41b0c0e05840de53898836053c0dc53358c0e05440dd524389fe405e40e890a96ef181c0a881bc962f106c0ae81b888db177c23647db8ffa2dea236c76327e9078658b901703c21f6c921846d16ee17643fe936d16f545fe8bf88e8a4ff0b5c074521d8bb2189a80bc7db03c22da2556c5cd202e4e72236c1c716d107863ed8b1703c211b499a921d24fe071c55693f8a22f17949cd4d2d8bca4f7a556d38b012202d405180ad155a34b41f7811d220a17949c44aad998a360436f874d07a62ab40c282f91006363c3e185e507ee4f7c0808111004e445c3fe91591b22))))) (q (q (q (ReplayFast.packedGroup 6 0x824a1a8dbf00ca50e49078df31b76019c6f08dcf00c6371c6e6823903ca219c387943b217d50f6104800b286a36fc0329439076a0f1c907828d1be636ec0338de11b9e018c6e392e91b9a0794433870f123e42fc6ec943b868e1eac6ff520f9ba6483ca1c8209286a36fc364869d01aa1c2aa1ccdd30e6a37baa1bc6a7232d50d606180e2a8671e442bd542f8ac20dda46bc03d0ce2235c1325423885e29e2a09cf0309f638d2a06c71f1c513b46351918c9d9b3b4476684ed1db9502677682991c69500677691871dfd496e2778e3491730f1c1de88b8a3eb13bc71e514d9f06015427684ef1f2e38f4364869d0e160ae4a098f0ea01f08a41594c6f876a169c3618c6f0471116e7818f79105639ea082d157101e041422d485990b20992803c7570e953ede0ec8eac9dc707847624ed38e4a37da756c673078616d4364865b0f5a1eac3a54209841203aa741c0531cdb491c93049c38eae1f6242cd14d2331082692d88590412270c3918fea90b3270c1048859241d384e7938f13145313ec71b485990b2038a45cc2bf144d2166984818b03120ed41e38a29050e465470389c304120ef442c8a27057e1a8c1149297066a384c45c80551f063e9c7db8143251d22e61148073104647a445c8f971f063e343499275257e3e7c1408e90917308a4039882323d220948ab88b9251e3a0c7db48b9905222cc41291571fc239b441588b91edd3a0e9479275200e403c3498281257e3ab2709c2290d464a5c0c485af077a0f0c2da81870f5a1e9c9ba836b0af605e40b24e07805600c47094859a612062c0c483b5078e28a4143919513863b14766803100aa21648fa8edd26123b343498189030e2a9c2ac81651d0615847694859a6123b3402a818b031246547628031078e0ef40c38073104a455c06c82bf20ea08a442c8ed307164a3c0bc93751dc528a64e18005280228a4a1185110ce608241e383bd030e503415f82c10d4641d498486c31c1208bca1781e128123ad4703825f085e32c2a18ccb9177a0714606542f876a0ef421c4e6d862e4a3c7365423800a1bcca008a29138608241e383bd01c6289c15f884100f6508c3918f02a847508c3918e28a84720948c282650e463e5aa04ce111eca3d7c77880550ce20aeaa00c6730b4e16d426884911ffe502423553df89f646046f04a29938637dc391820890830ed41e186a30452210451492970eca01141c0832ca41f1c8c6fb4c6f8f5a1f624e1c0050d92270c9078c6e9c1300bc0158e08a41f19cc377869d076a16bc1de85a70e0e1f643d387ee98df00144e1927724b608247108def1f1e00ac6378eff04ca19c4436836f05764d6c0298e47281e3c7a637c67f18de4a2a73fc04527bd31be0c385111dad2a96387892b1c8d270e002925b078e0ed41438c6f13863884364867f031606248ca802b03ae061c5528e7f09323b5e0f08ed69cff1a9422791650cb61e6c3834aa59fa21b242d783bd1fe6294c7d586a72801294e02a91f50e79270e4e180050d9216bc1de87ef14471a7438349c38d3a001436483b5078e0a1c33f818b031246540eb85a7078616d40c387ab0f4e15343ec920f004e270c1968a230e0e05dc3c8879302d9270e0c4818503fe04d43608aa51566294c73f89c2a41f1a740eb8013241d31be104925b000a1b241da83c7050e19fc0c58189232a075c1de85a70b6a37746f7869d230237846f49423285e009c32d804503d6370c2a785392862373c03094330f5610ec6ec842f18dd50ce6f48de1102637faa18cde91bc24a5c159878d1b7e37fc02d8812a85f46040c58189232a37a46f085af0b6a1b04a178dff0af6157c508542f9bd237742d385b50f4e15346fd8537141d508e0c39422a85b1c7c7cb542b904a01c2a14c4fb1c79509e38f8fdaa84b1c7c7d952778cfa49daa11c1e11b95507638f8df6885b10e4216818f175d50063f78706a4ef1344945525b8e6a0822805d00b0d521a94796500ba0161ab47934aa780aa11ea511c189030a01140974997864e04d22bac6c9240108260028e0d14463d247a282091e62374c015807b104a0dbc8ab9185127615d4226844f1e6e3cf4488c68d23b515d64888f370cc6497c8ea91db28363d6478386870d123d7433d874103b215d47a949118312062c8ca94011dde009c33281d90d6a1a3c783420994463d247a28997030e3aec0f08e0d041224447ae8aa71d1a06240c58dd300a2496c0138a231e920764783868f03ae3bbc70680351ba649240714aa78312061c1ae8dd302da00ac2ac85791e7a1a3402a8344922306240c285af0b6a062c0c38775122205bc72d8ebb031e0e2c0b6857b089e009c0eb81d9047626d2488c7751e9206242d785b503163a342bf8563154e496c01381d703b23bbc78386651221496e226844f09312a9e0c4818b154e2aac01349978412288c7a4941f284a3c1c4cb8f5d1ba64556a0e807a932f0e740df420994463d240c48187132e05940b1833506b20d747838209283e08340298dd2841316d42d7857b089e3d7434785590312062c0c3802703ae3bbc332820d22aa01643d18e3924ee08224cbcf450312062ca118997089a509c01381d91e0d265e0c485a70b6a062c79b925b1cb6153c29c899b132e009a92dc189030a169c2da812f24b604b2a13ca230406508c0c4818b089a4654013823b1301) (ReplayFast.packedGroup 6 0x4dc44978fe701023f147ea848f1f5e37cc02a89971cee12bc7c9853918071e9c4098006932f24bc7f3937101023f147ea848f1f5e37cc2578f931ff64a3c46c882d00aa4d92497cdf3095e3e4c33181d7031206140c58031125e3ebc22780271faa01341118e7700ee20948ab845f251e14b44cb8ffa925f12bc359937108ea126242cc68326a90bf614982fc895f4dc40408fc5078e06241da8185031612442458fe71f5e3f546f9868d095e38942698043018203740708e4b1e9a0a248ca807b10461c3c8f49187257e3c8c0348ea6895f02047e293711be63f5442c84af1e021a14024818b03124654015848b1f5e01542488fe70d1a061c03b882306de1c3c8f4893b154e4afc8ec85591d4e3fec03180691c963c8c8c390bf1e9a0cd49aa817902cd21662578f01009202047e293711be600ac2458faf00aa12447f38189030a01dc1b7893b23b23fec307c54b132d12be0408fc526e237cc01584911fce1994245924f1f5d073e35081ce85fb1c3c10540cd819a208a156c04d0d3650bc75380631c96491c495419185320cec9ac91fd040d04ee33c82330d85020609d8e250102010c22682ad1c9606447808db702f637cc017804f095e041c79182fd1eea01d44128823054246143878fe7263a1e0c25acffb0f4e400217ec081089a04ec7128043095e041c7918df305fa0ab4725804f03223c040178db702f601d498882a11fee3f9c3538237039d12be1568c0285fb0ab40d6c50501d1041e0c4818b03b201b4013408183223c047c98671007a111428285a70b7213741568e4b03a604ec7128db702f606140c58df3009e01d42428825104e09548ab918510ca0304993845f03ce00fc25a84af07b239dc29982fd0212041c407808101d23b6c162864b04d606b443e81cd0c1e22fa242c671007a10a68fd91e2855b04ec712892f032204ec71285050b720f1c1da81850b4e062c16282891db60ab421480c109ba061c0f0848d18a910a60c88f01027638946f98043007e3e4c73b867100f620948ab810f1fa90ab60c88f010276389428283c7076a0b141448df3005e3b6c15681890316061c7d781e10852015403a8f231046076403291e9004e010c01f8f93092e39dc33880ab1eea415c1178ea7056606fc4908484885304ec7128505078e06441da82c5051237cc0c38edb03c23c0401785b9030a169c0c580610d36492403a800b1046030438791e9193a1372156c1850b4e062c009939b0181064609d8e250312062c0eb804103223c8c1569195004e3e4c2278faf00c21a6c2148df300624922214c13b1c4a062c0208189055a075c013844f18050ab642c8faf055a04ec7128429125f036c7a644299be6061c03d892f03223c8c214804d10461c3c8f48c9da8a6315639b8fe68853216402681910a0a061c62a8ea7085237cc76d8c9d03c208d424b4c5590b23ebc03182ac885304ec71280410a0a3e4c42c804d0322061c09c8df31db632740f084970cf210a40ff4859809a0644791813b1c4a010428285b9030a169c0c5806700d637cc7258ea710b23e4c26e8031018209ec7a682990e6e01d47f388230e1e082c1038699067640043d58f7490b301ac75380671c9637cc02681911e4604ec7128505078e0ef40c3900f10b209ec7a682bd05322fec629847f18aa04fc953500f9d4e0644791900f1fce1a3c9418f7504621cdc7a6500f9d4e392c79183c7077a0f0c2468233046a3d3415e8f7506ce0a6419d8ce883230644032806d1807513c7254429806220ac18f8e7708523fea42cc0410b7206142d3818b01824b5c26e41918276389402081d70312062c013844f1f5e0644156c4ef1c95064609d8e25031601042828189232a075c013844f1f5e061c76d81e1092e403c2768ff68277024409d8e4b03220ab479141918322075c6f9813b1c9614142dc85a70122138c0c48185031621647f38c03000a46541198f93097228345d98027008a514476d4c038056014c03a882323d21c3c412820303aa16e42d3809109c606140c3806700c63ebc7538c9d088e1a6c85f847b046a04fc09e8c03172e025440748599be600ac0298075104a455c0c8813b1c9614142dc85a70122138c0c4818b0d6645bc7c991951df2019c24d41919be600ac09d8db702f63c0442c8fe7288e3c8c029871d00ea464c0c854478276392c04882ad80ca0014156944690b304ec725809110b23c8c33380650411216678088591f2637cc029802b0276392c0c3807510461c3c8f4892f28a7061c2468faf1faa1a6c85f929308f6082c19a8ea70ab20a4c3c048599be600ac09d8e4b10b246647a688d90cce20b418d8f22a8a3063c73b520fa0ae1a8c2d785b500da483aa27c4ef1f5d18e69aa81ff063a154209dc0c30122141407240cd83aa20ec387820b040e033431c813b001151362fe81b0944f019c513544b80160362a24c1c51851511e0c5818700ca0362a22c185030e510e6388bb70386301aa20cf411f92498478b543f9f6650f67548f27285e3f6aa1dd4391b754c060369300a87313c4a1ac4ef1f65483e8b281bf0afd36ee2dc85af0b4e16d4721918b09da390264ecf231d4e3ebc7ba869b2505219e10494351b7e01946e780631b8e50e4a1e8867046a376419d8dbb1ba6483c6f98263076a0f1c14683c3077a0d9c06a8c9d059610e46554867a87a)) (q (ReplayFast.packedGroup 6 0x3a7478b805311bd3a761e383bd286e037415e48df8d1e237a721d2f71c85237e00283c7077a50dc92482bc844712d43198309089e0bf446f8f071e82014c74e803f0446396a74ec00509aa06240c2818b004e03040eb8255090a3bba46fcdb1280a237c02780751d0f208c38791731d0d36c606188df8e3e237a111c2231e8912d617e8309089e041c020803f00da18cc0028db11cb63954734871f09aa39ec364940f1c5e013c2428255096936c6184844f020e0bf40208633000a01ec4129157230a3e9c18b893d1b62001477e8fe11c43247433d8255251536c6a138f4491bf16e42d785a70b6a462c06e8fc88c671cdc31982fd008614140c38ebb093a0782319c2fd11be18cc184844f020e38846d880749c43001441291570e6e3d326d8c0531db518ce46f82fd030a062c06082551b6218cc48e4db1800a062c0c280c1050a1cdc77748df85fa001439b8eb090d33bcc730867f12960a14100831d047d0c2617e8005030e38847918309005200c4017802d1d3a21a428288df09b63b8a46fc185031603041428ef309360aaa434c005030a062c7ba8f0101820a147798e550cfa11cc2a588df1e0a50048fb91d886131cdc1848091000a06140c5886900aa01d44129157230a3e9c0608f9304aa0a1448e8db11e013e9e25691df1ee93e4e02a807510461c3c412918522ae00143648091030a169c2da818b01820954142891d1b62500477981d90d52113433e84730dda237c3ae855090d300140c2818b1f46135406e80c11c820954142804f1dea01d4434891c9dc7125c7714309800a1b2405780b1008200fc02180910612209403d4309800a46147c98e611de619940f386f1061219ec7cd4f93a2ae36c4732893d1f4d36c6331844502f601543468075104647a423d8f930f7e1f046d881d310193c8e002818503163cf402a8eb100ea20941b79157230a24ec7918f4d0182507c91a4f4d895a136c8ef8f369e47001412a8285123a3bba758c18503163ac2710c2fd1c423d34a128091000a05ec0c2818b00aa1a3403a88251046455c8c291e908f61c7c6dc8faf1f263e5c79184db123a3eee12a80c09f2717cc33187371f2647b27d7cdb90be602440bd804300823e5c7818663264e1cdc7c9c49f26a13c067ba818503163c0406080dd1ef30a140014f7589aa136c7c44f4d800a00a4018802f0e3e3c8a74ec5b9030a16bc2d385b503163bdc74e8f829e4706140c58f971d3a3c0a780c185031638f474e8e349c43388417e4eb180523ac2710cf3d1ea613ec7108e389d6300c40178f371dde3a7626d8e97850a0302710c0dd283124c6029800b0052492217ec20901c6019417e89311d0e3c1a498c20901c6019417e89311c423a5c015940d1c193a5e104804d00ea208c38791730dfe08240328063287d3886104804d1e92388478f8feb005639b217ec0e3000a1b24104806300ca24c402682fd1d3a385c7898e97005601d4411870f22e6491414982ad1f753a76104804d1262038c0328063000a1b2417e8e9d0e6a383274ec0050d9200ac03a88230e1e47a47808e8922e60a4c1568eb114a63a72780c68d000a1b2449092bf1e0245cc14982ad1fc93c0639a8f0685fb3eac7108f1f1d4600ac34d84d900ea3fcc41182fd05593b6e39b8f069d5b04dc2d783bd0fdd3a9e34d892a9d37496c001492392463fba746c48b1491393634a926104160a8c71c4931877a082403383c700da0af40268005286e24c47a98f071c724bfc70649319262393438f8e46926301ec411870f1d0e24c49958fea9d0f3c7c38f8f269cef122c72540cd9c863a6c70d8f1700f600ac03f82990199392e2688ef897bf0e041ca816695970f1c1de8065058208724a5c04117bd1f861e383bd047a4cec0df4691877a16bc56587f11ea6415c74681d30d46076433983c30b6a3d7490787ad0d221f8479e85851eb21d2c223856b0e7e19bc4a54acb8d4607645658eac9297252c57286c50cb538ee02280809c4b012404048df8cfa113477e81d90b7206242d785a70b6a062c0238107004e3bdc034868d1d0e158495f88df22fa46449c7847309a2126a6f9c4ef1b7d315662a8f789b6f1aa41579196993b1aa48cb4c5589f638ea601c69f24f52f7e33f828503f9265e4e7899693e736eca1c84fb1f91273e4f981c3038e273a4f9c9bf038a2a424cbc185030e278c4d981c913e524be3399306896b0ed42d386f30de219ec3ec44af8312062c3298655004d0ab6352870a810309f481440059be612bc7c99371055a20948ab882323d200147d78fd501021262156c0051f5e01542578f93055a3c0401e807281034a3c39e84b4800b12bc7c982ad1e0200f40028077125e39dc1568f0101023f149b8848f1fce3f542578f930ce200f40c2882506de455c8c2893b251e117c0f3941b1ff614b417c9001026246dc3d48176800b24bc73b844f01023f140268053009e3c8c7258107007e037c002492f855a3c047ea84af1f2619c401e814325c90ab62578f9326e202047e282ad008a37cc73b892f1f5e123c7ea8fe7028624f2497cfd5055a37cc02a802900e60ab49b88475095e12647c980451cee14e46f98055005220948ab831718063fea156c4af1f264dc40408fc5125e3f9c2478df31faa3ebc0188055132e31549ba8233045201dc7a68f2310460ab43878bde98ab) (q (ReplayFast.packedGroup 6 0x3a2449087891e590f0e34e86c9078e0ef48f08209003219cc34e801b0d92196c1e185b50c761d2c3ad875706be480c377463b803219cc34e801b24f5116e02a8075105222cc411870f104a08242238691037e001411186730b720f1c2d783bd0b4e16d44ec82c112561a8c0348a290c5e18ec3498e2923163aa415d807f2826203c114835f01de087417c8cc108b528a602a8075104647a423d8a291d5215847ed4a2989f638c42b08e4493b3015403a882323d21c3c104806500c624c423d89d924c23a242b08f1a93b308240328063287924c6349869b1e4d24ae23a8e13280a1f9a390cedd24c23ada348c9d90e423d0400286911e7a088c3398f45092a113449582091c1a006401584ed14a63d4c6018f5c925700140df86911e7a0154111818503163ac426d80c104aa0a14777807514a620947ae918523c619bc3d38f588e4300140df869104461a6479b8f4500623cf402a91e68d33124452446918d22019c71c83bd089e06fc08383c7057a3c1c02982230d4200143908e0d25fe1a62390c691077a113c0df8107078e019c15e8f0700a6088c35080051d6201dc411870f1c9a1a668cb8f528d23113c0df81071e0e014c1118005031206140c58209004e3ac41ab81d71e6e3bbc184c67106110a862568fba837f002c104803f0542396c0208eef00863cdc11180050d2206fc79888191e891a46150800b0412010c79b80411dde19c401f8e5b00523c1c0298075104a455c0878f44817b1a8400580bd041106fe11781bf0d210a860058209008200fc021802904460f1c1de82a10d321a8c390892b0582087c117893100aa31545148aa5144e504a552d4291f2d28a60058209007e39ec27d8e2e944f47ec43449319f06399477a80ab1ec924ae005820900860a84390818701ba12540f08ecc91bf07240e38afa8e830714581472184461a64351800b0412001405ec6730d9202f234cc7210542002c1048005044619cc34c800b1e263c9c45c8a288e430a840058223000a080c0298721117250143a088230e1e4984105869b1f651d0601480748e43002c10486730d331b2434e80bd817a1b2400880130c670ed42d38ead0e0d0bf6029820300ea208c3879261286a5102150c00b0412088c15080530d42010401f8043005200440058013000a19cc17e86331caa01d42428825104609548ab870f264e498425692a91cf518ce02980410052001403a88251046455c38792610c66043c8f68efd1fb612b42428255255118ce02080050c5e19c41058f03052600440098673076a169c36487091d5a02f637680bd0ddd0bf602980051cc23bcc9558e83259e208c7cb8f9b0e1e1b2432d87411f3e1a6449592491c790a86111800b2302088c005820900820a8402180290c661f8446f807b104a20a48ab88b305fa3d7c3908ef085fb002c1048043007e010417e85b50b4e153c4988ef30a720ed42d783bd0b4e10ec311842f0c3235ba498c3032341237e7c68efd1ede02ae33880aa90d319c497d47e18b6a002c3508013000a16bc11790571f6e1f842bf91628c67002c1048041007e39540218e610ce239a40148223000a01ec4129157230a4c9c8f184ad04aa4aa40058209007e1c9473d42fd9f1239a40018f6910323efa150c00b0412010401f804300523c3c72b8eed0ce201ec412915725ca3c6a0b1c6a10016082402081890b5e16d40c3848f233a463411c839d0f560e240b1857e84470bf41118f4905423e3c01888df1e3e21a47d586330d36014c03a8931154a208a319c22311be3c7c02982fd1e920a847c78031000a18cc03a8eff104a19fc4a582850402455c11f831d063e39cc18b8fee90d3088c46f8f1f00a60bf47a482a11f1e00c40028185031621a400580670c66391c03a8eff104a208c14291570e1e030422e8923895a46b2434c44f04460bf40c4818b10d23bfc0eb8041004d21a617e88df04463c7c7a4805305423e3c0188075104a455c3388633007e21a473948df84460bf47a482a11f1e237c2278107007e01047398eff0ce201ec7e8882522ae043a46fc2a1000a06140c581871f56237c77f82850082030426a84971dad237e02a82a11f1e18cc01f8e730ce201540188075104a455c434d2e51fa118ce1508f8f096b19c4018818503160c2603a8485104a09548ab90ff01810a860028189030a062c226804309b60aac0608255050a3bfc01782a11e3e076408380271f560134032806900ea391c7518825104646148f491e309f624843378feb1fe6402c49142a1805e014c03a88251046461438791e30c5e24ac1058e4705260374513849a84470bf4002818503160c242278633044600a4018802f005a041c7ba8869018236cc7bc42238c660c2417e800504460a8425a88df054200147ba844f020e503c021803f008238f47308ef3009e01d441292cf230a38847cd44b585fa0c24111844f096a041c021942d1e6d12d617e83090c66088c00284b51b663f2438f8f40896b3cdc7878db100a612d403a4db38cfa24ca25acf37280a3a1a150c0051eea02440bd81850316002c026806d00ce030472182851d1a3bcc03a8db31e1e0a8471e42238c660c2417e8005078e06141de818b096a088c005804d00ce0af472184d5286e030412a828500ea121477794091d0d390e7a08e431e2d088e25a863306120bf4002822311bf) (ReplayFast.packedGroup 6 0x5ea026c00302f6001405e83c7077a013416086c9057a000c43384d51bd20f2c2dc81890b5e16d4339834109e64aa43768dcd1bba095401e92df0a5a14dc29c8dfb1b861d9404e404d809a02f4001800502c606fc35191971b7e4f7c6fb41bf8006374c6f7941d02c632740024163809a000c05e8dbf1bd2374c0028dcf053201640b182091bc1058e43384d51ba63a746fb871f1bde123c2278189031619cc3508163095e009c37681d718dd01360018867000a002c6e5818b09aa06140608285003602f46df8dd3078e0ef40c381e1037e01346f0810700d6123c15e8dc7047606ac5fd404d800602f46df8de9078e16bc1de85b5030e11d402682bd00d208446e3857d0ac206ac602404d800a000c6e980bd1b7e06fc0268de9039601a46e7820989f61f9c6fb88790d92238415692751bfd072e23a8de90b5e16d40c38dc70afa15840d58c14837f0a4c14e82991bee32746e740bd8006219c06e8003017a019c6f08de900c6371c2b080651b9e1a6c2d785b50afa01342d38de52526136447188e11bfe1e8c49d891f1bb21ea43118dfb0c3247646488d890d8237ba05ec0031bd2219c00285af0b4e061c06e8de51b96189430d81bf1bba078424a849d089e072c05e8107045208bc01f8dcd1bb220646e141cb8006372c1da83bd087e511205ec44f030e37a430d8189030a062c05e8027139627bc0e181cb134102f66e980bd1da5072e0eb8a8d072e08e20dfc189030a062c0c3844d0086465401381d9059d05ee6f780030e6a374a066c03d0ce2478a001c691037e001411183c7031206141de818b030e000c34c81cb019a113c083848f26120af40f09437280a28ec013804d00d605ec26a80c104aa0a14524417b877a0f1c15e9405147228f403a882510461c3c41d87230b7216bc2d385b51c523c9c8c589551d5103360028223037e000c0e5869902f61a443398f83019a082400d8019009a01d4412882322ae1c3c14b80651e2649847d986c90d3a1c1c385863b05261bb4491820a852f16bc0bd85a70b7216d40028223037e000c34c8f83019a385c34881cb0412013403a8825230a099477b88291166208c387867307863ecc7268f130d4608a41af8acb05f20cd41c083791ec9033600281850316135406e80c11c820a1402784b51de9000e348817b00061ce47d14003819a06fc1118005031206142d785a70316061c227810706ae0c2401381d7054213ac0018f891d8a116c7c64003889e041c0c58189004e075c14b8185006201d44129157249218bc8f684ad01820954242850900050a5e14b8f0e89d7075c0c285af0b4e061c0298f171d6e3c6c22dc6250c360b3e4d08a13139627bc11c81c3072e2a32150c44f037e041c1508053009e38da150c3bd089e06fc08383c7057a1a440c581890612009c0eb84af019a088c00283570d421c2c1674297830a062c776829705421212184c0cd044600141ab844f037e041c34883c7030a0ef40c5804d00d6019c15e8309280a0b3c4a58285046a0304256845b006201d4412882322ae1c3c8f694410c5e082c71b84f11e4d116e7488f0f1f2e3d7c34a928286131a848cb42cf859e1c947c4944105fb00c492342cf830a062c7818f97005e0c2214bceed1e1e00bc44b9326819b06fc348817b04120a5c026801b1f46041c035806701990a5e39c869082f71a440df8223031206140bd802b005a0a5c7048e031056384403d882911660b3c09a82f923410b3e111829702f600ac70f807b105245f400281bf0396386c29686190b1d0a5e0028223037e05ec0e5802f006219cc14b80031de6136c77e84730a5a3ad430d807b246220a214bc005044606fc0bd81cb006211d40c2818b030e0a1406084db052e3b120e5c02f006206140c586991c0e3bcc26a8e9682f701540df8223000a06140c5845b059e05ec34c84d501ba030412a828528261214552417b859e116c23a8691037e088c0e589f3000a0d040ec80910312062c0328027089a0bf402a8075104647a4412915702f63f246da8f8900061a4c993867108f6127c27b9350868308a44a542fd831606240ec8027089a11d40c384ed1dba0a5e24a81e08397024402a844702f624c417e80c31172018c03a88251046209c38791e910ca1c84a20847b09da13ac6dc8f271d5207543f390bf0ace0a5c14a8341027a04fc0e5880e85fb11d46dd943b05fa3c5a167c45b000a088c33986c90d3a0b3c37686ef09aa09541428633000a136c26a869d0d920154385829310820ae424291f51f11210600284db00aa01d424288231e1e1c3c3f3463380aa000c03a88230e1e13bc3858e3505260ae43f38eec859f088c34e80050d92116c02a8475037e19cc1e38185077a062c319892b00ea2094411882722ae1c3c44a870b05261f9c4ec82bd24020b3c0608841095a13544cb93271d35265e22680050ce61b2434e892b08ea28a2167c44d00aa001422d8075104e22543488255050a0b3c21280e9132e292676284851d69265e0c2818703c214544cb4a29a29a3e224ecc293000a06fc34880dd05723adc4ec825508660b3a4ecc1871d6e07840c2818b0182136c24a492b8036482a319c69d0d92195c32c86328c771b241da85a71d59116e1048005044606fc22d83c300c6019400c86730d3a006c364865b00aa01d441191e90e1e1c2c38382930fce)))) (q (q (ReplayFast.packedGroup 6 0x1ff469c4fd58ffa34526cfc7fd1b3d20ee9cf8e3510753f46030919b0fcd3f26360823e8e43163c1e087209f8b0dd46aa4fbf85ce35027ddc2f30e413ede3fe8bf6856b0f34045c2b50115230e20286fd0bea230a758c36904060a9a27bd389029e3ac427b479985e60f320ffc67903fd155e3cc81570aae4c042c048cb9196233a3b3c7670eb236d2465c8cb08693ece3b387b89f5f0f6c2e58109032932762038c9c9f57012496c4fa7827e17dc1a59341035d3e8e44e885c9f3f451c1864f9b8fea34e27cbc7670cb53e4e146828900824bc27c7c5ab09bd3e36229844d0a990c861f8832108793e263fe8b929f070fc49da4f7987a609a26dac7031b6909ae1e9826a9eeb0cb4022832a9edf3c6c3eb4f698bfa103c0d74f65881e51327afcdfd0f9a37d279bc1db03b20afa0fec3291e6e07f27aec67f0ddd3d663bf87e28f0f1f243c3415d82ba05640134f539ea601a415e4f5385820af435492969e9b1784732432186424fda045c08b26cd3d262f28185222e3954364901e9e8b178422186e31ca93d0629485ba9e7b10749d74f3786521a0c1964f3180d605a2796c76527ed3c9e1228eee9e47173436d87ce9e3f21841d64f1b865619fc6fd4f178bf244522cdc26b0c9622142cd8f13918a130a787c20306d13c1e4018d129e0b1a8c8b64f038be623c44828f018a02165c2b84eff9006335a77ec80318893bde25b803c9deb10349e64ef3882a4442778c5db09b93bbe37f8db29023204403b4ea39d46344a758ceb106d53bb6205840d188d3b8e2d985a50a9d3b76304912a86430c846964edb84920b441444ed782a6452272ac7c303a2407c30486a51ca93b4e239936f00860a1a768c64d0ca61c1a3b7c3ed0ede1ba43eb4ecd87c64482762c5270f161d6c6ff4ebb837a018c8884eb7853642b275ac3c1050d3ac63568065043d3ab629585ba9d531dd43d94ea38fea345274ec7f519313a6e176879306d13a5e29592e29d2301a44ba4e8d83ea116a744d34106993a1e08083309bc310846f04e838f26074273dc1390379086e9e28efb043601a42c04e738b5e1fba435c86b0ea9386e30484231c3539a609c81ae9ccb0fc48804e6187aa0f4c5df4e5b8ed604941974de18e0a1c0c6f04e578f2605ac3ec4769a5521ee20f7c76903de0cba72ad12b026d385e70b84349c9b1b043dc48cd919a10d2723c1dd1bd1391609c836a9c87167c9c94e418f9209341e64951829a254271ec4230186494a71cc147269538de0c482ef224538d644188529c63030c0e04e2f80d2087a714c6092231388608b8127004d387e28d858285874a5c1614e1b929a01949294e17918e384e88590b69c2318fc9364e0d87820ecc1e38dd89c13044c0134e078936134424c4e03837a44b40b44dff85e21d2a6fdc32b065a01140fe4df78dba33326f9c2f10eb646e26f7c5cd0ba22faa318c7910c6137a617780269bcb1da43d84de187da448c89a82f10cb532462ed8461192215326d9d0b708164eda3d0c7a11b65377615f8dcd0581376689a92a30799374e20083fd1849373e02092e89b970ffc6e54dcd80ca4a5a6e5c3fd19d5371e88684349b87010c2394dbf803a05a26ddc1d1055a407a3f9c60908461fca6dcc6dd211536d6382865a9b671e7432d47a38bbe1e8a6d8c8031a6d362637c901e9983010496a4c9d827e17dc0d74c918b621372637c1250aa531560f78240982b0bb451c4c058f1a1e5c32d4c0389862fee4628884828307a4120405d80ba05025e1c039259d0646029819095970f7c9fc4aa584524c12259c415096516d62f585b494931984a0d4a3d8a424fba51dc50727152026016880894730fb49894a2980724b124f9c677264920f601a919888bb00ec972434f81f60d3a02cc05908b903ce0c080f29067060441e4831830220ca0c1c1811061020e0c180829017060c405484185a221024ecc3df107513ae1f884ea87870f8c1e1403d807a4c9a4d0c22d1da11f9e03087e6932f0b5c9a3495587d62f0a18bc03b062d24c61f0939c92470fcc80249218bae4db202fc05f1241238620a912486330fa40d142a18cfe0a82104c319041106fe34081be9173012496b489587d64f1a243c06d090d219e02490bc8aef105c8e285770fdd211e20a8b76908310843828213227520ee2e793fe9033173c96093fe8fc3180c31347a3a20a069404281188e43083c91646eb8c0210743f746918166258a31dc0b5218d18ce3c9836a8b730fbc0d145b58b0e44a22c7c419108d160e24f85c70b39159e2cf85a90ed64dda27bc14f08360d9a275c7650fad135e1f58415263d132688881e0896b0f041d881e9051112be15f82c1010a4b4222dc3ed22c20caa1e1c5d1032d0e5e3c887b286bf178c0d243578dd6110a184c5fb0fde1fac1fd86f9254a06c2167c78f2361070621181c0854301041428200853b132426b85ba852f19ec2ba423b80624932111c5f30a36490c2b7419b807e066c2c19294841303dc9bc41cb80a645ca0dfc047254105ee01e867108bd058e3538706820f118424e40bd86760832026c4d10dd900160e18d68800700141e383bd000602f46df804d1bca058c0bd8de10d42041c15e84f1232e37da083c0031bd2058c433800502f637841ab8ddd089e041c1a0803f1b9a370c40c87e11bb105ee001804d1bca02f46f941638006) (q (ReplayFast.packedGroup 6 0x1f1c0eb94130cb61a1c35391db283b1c7c7cc54198e3e3fe2a09c67f0d06504c34794158e563c92a09c72b23a63ff2a07c68d0d1e3c52a06c7371e31502638f8fb4a80f1cdc7e55405a80a1c7c72754058e1e461c79484fb1e29500633186611f39143e9a2850f26dd4ffe13091e2a06b098481a53f987d2067a9f7c233010107ee33c823304fa07ea793c0cb1e4d37863e28de0a2030fc42eb9100a7bf108c95c5213882e1fba891c603082a06f2458c0310cd2117a457c261085121d61f691231c821c2a31bc33b06f222bc31b870f124918de45888af24261c3c31b483780b2505441b8874a79b08cc6e753c784f622e29e2c5610b15373e13d8dce921324242b952078d36481a31bc7550c6e4be29dbc2930fcd188e31186bf0d7a31ac9db86bf0ce61af43d38c7f0faa175c4038c7ca76f188c35f86bd100631aa9d7d01f20f61c2a9cec5d526d944368868434a737174c2a6538b8b62168c2a64c4d8bb61532311c6bf0cee19cc35e87ab0f4e4e2c62686230d7a1afc9cd938a989b31349cdc80118f93136594939318ee31e49cd841727924eb421e8c5b17620f9c4b28c4ca7371fd4640538b8f4e19cc9c586bf0d7a31fa9c9c5d3272549ae3fd8c9a91eb23d431046238a2617549358622a72715342d48626a7170fac3eb4145828a1882766cecd26ef47e40d7500b9fc2402c0e8537188421fb29b3c6b709254c8e37193229ddf032c777535587b606529a8c06528154d2e20781b29d370e0474d5347873a3932997c02f280d483e1fa920ea583101c9604fbb870e3eea912c3e9244938e608a8e389bdf170c6f74f378ba61f82259c3e709650f1e1e380030daa0ed41464105888a0412257cf37095d469620791a4a50f0fcc997429180c60a4240cc3df1031339e2048ce69f1b25f40e289789d1b19d4746487ba68e2c3a095c76b1f1a04ac943887b0aa54d1e0e28afca5e317bc2f88c0a936718344d949af935e4bc272dc3951cb5273e4ec8caa85df044c17749b3939e278c0e489b2a68304040b8533b8d5e196a995cd0d0b0e3442993cd710b0e35da6e1c4db1b854c961dc83af06554c7e08e8178a60f075c98353138bca1f72906c3e524194c361ea8196a60f076c14453058b8216fc6b252ff8cfe1bd2177c52905dd4bee5b6858716dd2fa62e285c10b7e2fa297bc39502f14b8e0eb92e2a5d732745424bed8162009a177c2ef25d52ed631f8bb4972f170c2e285c117d9237e46f81c703922e5a978c9df038a26ea4d7c1c7039226ba46fc8df17fd4b966a18c9d1aed382601f8e08a5c7076411c4ba5974a51245e94ba5838e07245d248df838a2eba3a0c8df0e82237c58a446b8cfa11aa6e1c67d1b851e7620e879d225504a609481aea5bf33dc64e8ce6a5b3170c2e08d6aa16b0fbc0c28de9a26a37a41e6435f816a0d7a81cd03904ce42d26cbc5c30b8216fc6cb52d78bd615b26dfc0151b7d2ab637083e115594b562ef8922a5a30e2c941c6b925054b3e7d791f919394b1600b800b02694b062fb813f03653e5e3ac8f969e8b108c7a24fe18bba3f8241dc09b0dbe20ea95ad3f7261a445a953c67b0de14a8e8b3817884df09bc8c852a18dfa17f40bf82e708121ef41649193048a25ac42d888b0fc606bc1a382a6a52b458c638529382a6085c1b6528d8ce619ec3d85283842a08fa51ec5df1479289e0188a2697fb0e241078bfd0b1d49ee3418772a4db0e743db525b86c20f32929cc6918be0dd4638524990062b9a88ad1151a6d07be1c981eea48f0dd469b4f49884606143e283f7226a3d22921c0b90236067a905c4231d064e0c0b4436186c2482a465c3fd119509be0e883e9244a108c30481bd06ba3aec92a901f030a1f1490583cd011609bc0cf9383164d48c66c788031abd40a620b9028a45b3904156437183ba008c00c816506e1486e17b83cca41f1ba43b087d69e8b061c3e291351e89402e371900aa41703ec3a4c74905ed480e1b58139036547ee1738fa7880e3e9a855c3db215547de1ce8176a157172c85551f582fa05fc5d551e78bba153205dc5e3023602ea7ddc1491f75478612288c29f373e6c69b51b1904216728d6c415276146863a687d49eb310247ac4f9f8e9a3e7a8cec3eb2521466e1738f9ea3330f4418640bb817606828cacce106ea33aa3a3c6ab0e8d464e12283d9107d46461f4928ca3170f743e751738cfe09028b7c60b0b7545b638686b09e1f1ae43db42ff90fe20fc17f8268854b216c42f883f111e0b9478782a49bef37dc6ce86df19ad37de36d8df6a2c7200c64b49c387ea270a6e3c3751b8d419609f9064a2c30fd41e648cb86ea232a8a6c2870d92452633f86ec9f3f0f6c7cf8fae9cab108c3e28187226a39548ac51478f22497272ac6e51ca944c61f391cc85b70f9c16d841724313e4e7c987d6a2570bd41b451298812486c1a6435b8f6e0d6c3dc41078d82041a7acc5f51eb144864278faea22b0dd46a9435787ea0d5a886d1311f5d43fe0f58240a1ef177487b4eb1874a0b9475850bd8df61bfc68a4f9f82123e7a814c3e7087d3f462238fd0a01f0ff42018d54a0173fcc16750058d36254a7f9c5e11fe540062fb8daa9ff71d8c3d94ff787d61f627f9c6e70ec21f527f7c5e108861f6437186e725693fae350865a9fcf0ec41b54fe58ec61ee27f0c7630fa938f671e82a89fb7) (ReplayFast.packedGroup 6 0x1f243e3865b1bae0edc1df86c110ef10eca1147858f921f1c2278fea8003161402f86b3047e21dc5248dd11bbe198c6e08de31bb600048db8e01067a0d8c70086630d1e1f1c3e18937126a455c4a48a670ab21e146f6873f091237f422f8dc50d063a62533c06b14ce45926edcdc11bc61a3c3e387c523aa24d438787832566380419a94389b832444331806106ca380434787c5126a1c3c8f4820b256611ec14983350ab249946fc84fb09da370406f8de6949321dc359823f149208ec34692bb1d1d292643b86b3047e161402f81d71bb63c440298a4925321c3c49a868f1d1f499c2158f9494933e1c3e387c51f4229242bc86ab0cba49443d24ddb8b0a017c3318ddb1d423a3c8ab89370d6a0d8ca0791b71e5d3a3e6ed86631d560dbc49d83631d1d3aae6ed8bb51d1d3a86331868b0d6a24dc49a91570e1e4a64747cf2b251e3c726edc66322aa1a0c33187c90b6e1f1c1e585ad0b4a075c747844f0cb61d1c34386b512760dbc6ed4e998a5a0c9c3b94e8f8cc600c478a8363127639c61b7831a9bb73cbc5dac05326c929263e485b7079616b42d28fa11f0e113c3a348778b0a1acc11f8a4910ee376c5da8e710cbe19842158ffc9ce300ac9274ddb9ce2152c7474bb58d6608fc6ed941f0f86197c3308e2d1ffa09ec26d8bb49bb71614359823f149221dc7388ddb25760d8a6edcddb0056382c13d8e7f1e563a5695d91d89bb7376c927827d0cc239fc7954e719ce23964016842b1bb539c6a0f86870f8a3a6474a802d1ce239ac45a8e810d4a13b473e4e99a83e1a1c74c80e119dd3a663e28e95a49e254c32f86ff05261c342158ff89d1f11d434280490d6611cc9a28e278a22126a6edcf251b93197c9274cef805600b4702487794921acc11f85851ba2507c6f688b51c021a9443b460f8092183a524d41f0d6608fc5248de314cf1a9c43bc8771bf129262c286b3047e507c21589331e2a3ec4029865f0e263ed435283651f7924cea0f8685089a1f242db83cb0b5a16940eb87470d4e24cc8068713000d24cea0f86a712663fe4794865f00a60d92499c68508aa1c4c38e8cef1f8e4a6449988791c4e0dbc35dc02b0635031638780c48b0b161411f8f7308561c9c7bb45859e1a0f241df87c503ae08cc33c8f350b0a1aec34e82bf1efa0a6c523c6fb1a09161679a8f0d0f920f243e383bf0f8a196c1b382bf1efa0a6c37d8a4686cf1f14768405f8b0a08cc02f8ddb1e1a3dcc74780530d1e0d9c7c08a4925623d8a524c2331ee61a3c3e485b7079616b42d281d7089a1a143a38f67149224d48f492bf1ee129262d681d7089a16943e485b707961a143a38f671bb608cc7b9868f23b23dfc524827d24ce3dda524c5ad03ae11342d287c90b6e0f2c34287471ece39fc72f802d285e3dc21b3c05f1bb63c340298e8f0b0a08cc7b9924510f21c3c1b7893506ce29247bf8e7f2556397a1b3c5850466017c7b9827d1eee1dd45338aab0e263df205ec4bd23d9017e2c28233017a0d9c02f8f2100a64a6443c836f1b924d947c84dc984663c8416e886705f2212202fc585017a017c2158dc90e263c926e4c42b06ce014c94c887906de1c4c42482f91b924d947ca4dc98856219c13d93211c4d33be78c8f111e2a39dc792405f817a16141b3868b08564af47928e8b1e52197c35a893523d2017c5558f1488571f243e1842a95571f243e2816286cf08cc6f88dd11b920d9c43b8df90d4e13646f148778f921f0c3898df5085709f47ae4367a48a1c3c49a87c90f8e1f140eb941f1bbe24446f1844f0cb619fc6fa87130e0e37e205ec58504660d9c05e8df11ba23724700868f128a1aac387941f126a476c6ef40bd889e1f242db83cb0b5a16940eb80bd1d163cbc02886ab0e8e507c3418f111e564d9478e842b104902f605e86ab19de3fd205ec053089e1f243e381d7283e196c32e868310ee1a3c02980bd0d6a3a547578ea1085624da43bcf911fe200c403b88251fa610ae8ab928e86cf161411983c5077e0d9c555941f08563a6443b8df11ba24b246ef48779d3221dc7554e998f8e1f147528eb31d323a54a0787a50ab211ec931891090ef0cec43b891f128a3eb243bc7c70f8a21dc43c924106de495c03b855900621e947d04eab9e423c5411d8f1095571a1c5558dd11d163c5403d882323d24afc78e4aab8b0a08cc55586a51fea3804677ceb310e22512555c42b0b0a08cc1e283bf06ce2aac19d8cee95571a1c959870f126a21dc459863f04661f243e193fb15560a4c16886ef0d0e3aac6f892671be93aae31f868712a63aac1bc53fb9f5a1c6c7da4aab84662aac6774eab85f200a41004cef9d4a1c6c7554aab8f8a1f0c02b8aab0dfe3f7a555cced0fea33ba2c2c23f0d72075c1e283bf06ce08fc33c93fb0f921f1c2c2865a94cf3c347478f6709b23e022c2c6c10b5a16cc2278585078a0efc1b387c514ce2aac55b877f1f023cbc19d8eb2a7f71f243e385ad0f8a1a7c3d293fb0cb550d67868f7d286a49824aec74112b9511638d8f56a83b507479d54418e3e3f2aa1fc7950af550f639a8f3aa8771c647f447118e223fb2a1cc6ab0af21e92a1acf6700c23c32a16cf1900c23e92a14c71f1e51509e38e8f3f0d4e3d5aa12c7c90f8e075ca0f865b1f221a0c18b8ff0a83f1f243e381d7089a1a1432d471185261c42a09c44f0f92))) (q (ReplayFast.packedGroup 6 0x1d4c06f80010cf224fc1df810b0d460afc3e289470dfe1e124a3cebf1d720a6c629478583c2035c52347538b5a000433c893f077e132477084fb1c65097612e842b0f921f14511878484bb37d46ef866904ba37f46ef86790f921f1c2d287c30b66075c3a98e010d3e196c2a68ded1ebe14dc56947539bfa377c39f87531b8a20ac75448b98d6e196a3a9cdfd062e14f446a89471ebe1d4a12ecddf00024dd46e28ded0f4e38042af825c90f31f243e186ec821700040854877800216dc2d2842b1b9e13923c2cdf90e46375a26ec0010b6e169426f894b09b916160a18ef8844f07547e8405f818a000402f88b8828700042db85a51c4a4f1c27140c583ae19e43c24001800208a406281431f5a089479f85852811050e0eb8001060e19fc35782250452050c7a58f510f921f1438987071ead050e0008229044e075c183867f0d0621dc35787c90f8a050c395871f0e0e3fe20a1c0311fe23f4c0a1925e90ef21dc0628001044a08a40eb8f871f223cec183867f0e563e5243bc0c50002089411487c90f8e075c226868524020c1c7da8fad0e3e3cfa439c6af00da12748bd47118e6e3cfa183c7c90f8e113c99d40c5818a089e00082291be208946eb87c90f8a1c7c4258df8818b47bc06280010452089ca0f86ad060d089e23a8055018a00041148f91006201d441191e9104a455c11282271e963dcc3e487c7076e0efc0eb8fd309324a3c39e8ff11fea1a0c35688770cb516163e487c51095031600082250f921f1c34680c5089a1a1490092bb009b1f243e192670a96161438f8fcb009a3fe22c2c7c90f863d440268f428a971cdc38e8f56818b08ec0624285864e0a82062ce951f3a1a0c00082251e761f1c3e2872b1f2a1c7c7cc8ed10ae900060008231018a0a147858dd10a963c442c2823b1e291a2e02293568b0b3c7422787c90b6e0f2c2d685a503ae161479787470cfe50522c2c66300621f1c3e1868b2836122449b8e5922ae0c744a4925f0a5a49ec795454b850a00041188f0b018a152c78a941f0d4e50a22a5c285000208c478580c5281a0a1400080c504623c2c6e88f1d08ea507c3438049089a075c2a5802b005a382c72c84d3037e3cac8ec893523d22a9c39e92bf0ab23cbc74586a502de0a44a02454b850a000406282311e16374478e941f14a63cbc3529428850b0a1400082311bae1cd406244d98f921f0c39b872b1bce01346fa4285818a0004118828510e6455c26c8a49018a1364a0080c5050a1c3c49a92350a951366062854b050a1c3c49a887906de000411884d90b0a47647ad4585800208c4062828510f20dbc38789350a96136402993210e564764716858505423ff22a5c2850e1e24d443c836f10e6455c06280010462152c5338711283d152e2a58a67949250041b14a498f8e1f0c18f86830ee614b4a1e89498cc649e22a5c50506c6152c26cc73509b11c463888737284d1c467a18fa50d4e51022a5c65f0cc23ff47e68e771f710a16062800104620a1439a868f00a64ac479d42fda2860d8a142c0c5000208d4118941f05fa0a143539444850b4aeca0f81cb05263cfc8ec8f5b0f520a1226cc6850f8e1f0c18f87730a96139c72e42fd80a6031493082fd09b2501a2c2c6850f921f0c18f81e91ffa38b426d86f489b3161406242fd818a461c029926105fa24ec1b7932109b216160e58293244d136672780dd1c550bf60299261283e1a1422680c5000208d43e485b7079616b42d281d705fa1a943a38fb523b21ea480442fd8e56014c930941f09b21a9c17e44d9a83e1ac473b8ff885fb507c0e58293050b1f148b640c5800208d479080c51d4a0e4c11a8df100a608c47a587c90f8e075c1428f91006201d4412882322ae1c3c9308fed05fa3eb422786a70cb6197434192791fe214dc7e942fda85e3f4a142cf4b283e219c02f8fad09b20a147fa40c580020e241c9839d046a3c846f882311e9603147c8803105fa0c6c2278df100a61f243e381d7104a208c8ab870f24c23fb4353865b284a19740f88e7524f203d497042fd9be23e440188f211f5a0bf434d803100a61f1418d88230e1e47a410592070526156493283079fea1cf47e942fd9e42014c7a58e6d1fd903167a5941f10ce0314142c6a50e463fb2062cf2100be3eb4a0f8ff50d620314711802b14a63f4a062c05f1f5a507c3438049089a014c0eb80c509a63f4c9b7852d1025031602987c51f8613bc7248063010a009c07a8e75005a01d4062882280bf507c7a586a71fda017c71182852875017ea0f86a71fda3d2c1e483b701220a3473b87251f85000602f858500022524524823f1e420bf47fa8a670092370438883071ce937067fa929910f20dbc029827b2642388a533c2fd1f2200c47fa92990f6b39c443c47119cfe1ed2183c30710923fc417c93f285fb299c17e8f91283e1a942bcc7151fd90bf617e80310e223f4c18d882522ae37047f486690af2043c73f8e749b831f243e1827d0dea39fc25692811ce9299e2158fe88e233fc40188c65251e3f4a2bcc03100a609ec71184bd28210bf602987c70f8a18fc3428f91006215e47d6869b05fa4acc19a87a50ab20dda2bccf9100a61f243e387c50af21e9419a82fd2566081c34a871094931ae40eb86790f921f1c32d87c30f8a1b0455987f5156d2526000858503ae37c411986790d72) (q (ReplayFast.packedGroup 6 0x20321dfc10b077e1adc0858679006e1f243e387c503ae196c2158f3f0e321c1c7da442b8cf2042c7c3800110ee330450684bd1c310efe33c80010f921f1c0eb83bf1412196a1dfcf67077e0f1434f86a31f7a1d4c78a4379847600dc0628367155615e21b3c23b0e4e00da17ec0010f8e1f0c4a442818536072a01bc10b04ba3e1c7d88de30002252c70c803705023eb42158f3f0f921f1438f8fb5067a212c2568f1518ca477a140c42b1e7e19fc43c8de305023c54288907485031f243e280530636208c387926104f7288c7da425d80021f243e381d7089e03140b18f911fd2252c33f842b1c460c1c32d8f4b006e3c8434386a71fda0a6c4a98df082c71f243e2816304ba10ac7ca8ff90d1237d40188f9500023f6413d8ffd26ea122473c427ba42e497a12ed41d03ae097413d94190cfe0c1ca09427b8cc64d747ab425d800224dc8ab825d1ea2252c707803723be12b419e425d926e455c000871f1ff2252c71580371fbe24f492f878284771f243e184dd0502042c7d280c51f8608ec0858fa5018a3f0c12e8f8b0cc61f243e286a70e561c247a1827b055e387478c82fd017909760858fa5018a3f0c26e825d0f921f0c97f425d8e4e3f1a11dc7131f9508363e487c30cfe09f437a410b8216083426e87c90f8608ec8a48f948477042c1068f8b04761ca47c8423b8cf2042c1068f8b0f921f1c0eb87171f321a741b3865a841b042c26e80010f921f1c0eb820d04ba19e411d84b70e7a31da11dc25d0cf2083411d81010216137400081d706f23b8c3e387c30ee61e9c17c8fc11f9e14e4451437982021f243e385a50f8616cc2aa8fcd0d5a14f439e86db19190976106823b0202042c26e80010b4a1f0c2d9825d0d0615541bc87291f9a14f421643799f863fc425b853d190509761068669047600ec08584dd088e00043e487c70f861f140eb825d1f8612dc6448a0d1416322c8f686d70cb6234438b86870e1e3fb440692010d4a3c847fa8779217d09761068729041a19a4085800106f2330470e825d01790de6106810b0e563d0a106c10b09ba1f243e1820d050345247e3420d8476040408584dd08ea00043e487c703ae3b8c140868306f214e463c8a0f04190de63e487c30dda3f62140c23b02023b8c085847500020a04359849318f214e429e8fe2850308ec0808ee30216137423a800105021e1429e8c7909260cf41bc4281820200041db85a5012212e40d38c83176614f40848ff118ba2cac1ca828084bb455c49b8910847700042d285b304764dd42a6825c8f0b00047fe894b1c591cf650688b88d5b1f0c3e68c7e84bb097411d810b09ba0cf47e3800126ea3f343e18fc10a6e10b664686db190502f601b80bc867b1f243e1914884bb000411d9375021613743e487c304ba12dc19e86790dda0de633c80010f921f1c0eb8ffd06f2196c34e837d89da3fe21bcca0f0a6e3f621b2c4ed1c550cf625c84b700020cf463c845708b20d94711924d1b790d96000894b1fd2413c6fa433d821611d424942819efe000450687c90f8e0efc1e281d70cf2196c351869f06d23cac808833d18cd0976000810b09ba283463b84750f921f1c0eb84930cf222e211dc10b09ba11d40008e6b0476125463b423b800212dc25c8e7912963812106d3670cb5042e00087c70f861f1412e89470d1a042c34193751dc61dcc18f823b0cc6476c24489351cbe1c3c8f492bf1ca20d9474082811cb20184106820b240e0cd4149855924ca1c6c73e436588ea1f243e385ad0f8a16cc3ba855f06ca15ec5088c951cb2480437d8e7c8477042c34187c70f8600049ba8ee30ee60c7c1db8e631ec60be44a3868d0b4a3b24882823b1f2a499c49c88b308620df211dcec91ec600041db83bf129610ac70a842d1e75042e4a3868d04ba042c23a80010f8e16943e187c50b66075c2a6940104763e7435a8935127247a44598a470a76398c24c8ddf0f0a1cf455382f9063a3e842ac8f630d5a0de431f911c948f16cc2d2854d0002291a11dc25d0b6616942a68947021611d4000823b148e14dc6fe494784ba042c23a80010b4a16cc7c889470a9a3fc429b8a47893231e24a3c10b04ba00043e387c30d064dd47718773063e251a4a4c68326ea0c7c7718772928f3b8c7c88e750a72251a451c55f1146204a4a3ced91ee60edc2d683bf0b4a10f4313861d086235ba495d1530c41237602a92aa8d5b1c3c3e487c70f8a2824640865b0d5a1a947888f990e021f9a3c2cc7f18f21d4462d475386d247921b2c06106c909760858fd30e6a1c9c7a3842b1fb104ae0229314821700043e487c70b4a075c33c825d0216144443c86b70cb624ac010801303fe04ac3c287c50f921c1c7ef81d70f8e1d4c32d478583ae1f1c3e486790cb6008449585a50002004c0ff812b0f8a1c1c3c288dd128e1d4e37d8752928f1f0c7cc8ff90a6e2aec36d8ad291bb237480687a72011237646e87a70e2a3ff246ec715000d1e1623a85ad0f8a16cc3ba855f0af61e1437d8ae48f0b00047cc8fdf1ff2403401886690e7a23748ab925f08ba1e0e80493751cf91d4e00087c30f8a2b1c57c8ad70db63e547ec85390a6e39e49ba8ffc8217000433c893f04ba015423a83b70b4a1d4c06f80dd034a042c351869f0f0a3d5c794900d1c563b849908bb11046063c3878e7d0f0620aca1a47858792) (ReplayFast.packedGroup 6 0x143e01280130a1d19e650b844f089a0d94557463981ae49522d2c3e50b4918ce3789116834f0fdc0d3462588462dda30dc5e3279d16de3b2832d87e20cb22d9c2ed083a18ca0fec3e5071a417c95c844107720b7c0fe45338a6612fa2d6c4152571169620a93b488a30e4c0f4832e878b06142c2845108a62a5c2a587c308524fdc2dd8a830e9a34b4080814589262a442df85e9078a161c28d85430a1605122c2c4930b0a0d9c4008a168b0b124c4008aae8ac7107474d454b8b7a167c2498a910a962a5c2f085dd0bca29f4541850d0ac60f2c1e28f3d0bd6146c53185850c42249c8858905193a278c21181d10eea39ec2b8458589262a44329864d136615e692a901f01ae1c2a2b1c4931522152c54b85dd1506161c1e2454b8926200454844938c56124c32686450a9515863f081e08a97145436189730a951556169914a8a7b43d487784ef2099124e29e844f089a152c28a84928a9729e42a589210ffa2ada2a5ca7910062aca29ec53d0882152c315453d8a7a18aa2a5c515058a037c16c82df11c228fc51289e703c23c9a29ec5150736264a29dc41512fd143e214813489bb180c90e426184c2033226cc41f16ed12f62cf91048913097c820442d8ff626b21e5c807079510a63b18428885710ac57587f515e510ae3fd880115f110a6226845323cd0f2e3fd8a9e878b2a243fd8a9f06f318141bc43bf8eea48f21dbc41f22210df627690ac86f3113c229943286cf113c22683658d82126219ec8eb097d0c7e1f2843e860f215c2c142fd8cd622ba14dc6c90d9a0b0212ec63f284108ee0289368841b0154017842882c7370c0df81a6828712e446b40bd8cd202f2085c10b20d2158c84f410b8ac2157c83940c589de412202fc66b27fd013646f9442806f175c7fb400183ae1f1c3e48001006e11343428fab283e0be402f81631f82042c7b6804d0a5a4dbc0a18f43018a3f0c10692012881083622687c90b6e0f2c2d685a51e3208343a38de710923f3a106cf191f4a22d438f8fcf0d4a3f2a062c16300be00dc0858f6d1f82507c062869f0d463e947e788b51e3101360b1805f1f8200dca0f804d1f86031434f86a3041901360b1805f1f8200dca0f804d1f961a9c35486a5041b3e94a1688131f9d013602f816302163db40008037283e1a1c7d582f90d0a1be41068f43009a4b3449c420d80be058c00080371c4a1c4c7e3410b80be058c7e08001006e3eac17c941f0d0a16942d9831f02563f342a88e6b26de14ec0a18f43041a3f0c33094410d4e1aa43528fa5285a042c7e7420d800200dc7d5831f0d0a04ac2d285b30aa24d1435b941e82c700dc12e848b0476083400080371f56058c18f9375283e16b43e187c50b661daca1f829b05fa0c1c3fa8c92860f161c0bc8b3085fb32542c38c988537323c3fa8c8c84bb058c00080371f561dac9a2423b800200dc7d581630ed6143a106c001006e3eac0b1876b000200dc0b19375268a4dbc248848b09a613446f68fd31f523f646778dc882c7000401b86850b4a16cc0b1812b0aa24d14288936e82c700dc0b1820d2689058e01b8163041b12443dc4163800200dc7d583b7078a0cb40928b2882171cfc93a92150ea9017e11d80370d0a0004085816302560bf412e820d018a017c7128fe8841b00dca0f868700023ec47d68e671c4a1a74351802d1e7e3ed41068f1484bb000401b810b047609747d88e250e2109760b18505006e0a6c0a1825d26dd0bf60008037021608eca0f8df51bc6389406286a70a9637c20b1c163021600dca0f82fd00be3eb479f869d0e4a3ed217ec16302161c4414dc037283e1a9c2a54163821608ec01b86850002075c7128fb11bea3ddc062830712663fa2085c23b0a0a00dca0f800108ea042c2c28e2506fa1a7424d410b8f9200dc22687c70d0a042c900941f0d46152c0b1410b806e507c342810b1bae13643928df10d3a37e2085c23b006e507c000810b0e6e1c9414d8fed1ff21a7c4a58365201a00ac5298fde853700dca0f868700021f1434e8fe91e42252c711802b0535042e02a823b006e507c00087c51ea23c2c4a58e0f0056042c7a5854b00ea208c38793b70e19042e34e810a8537492c4a9423b84760bf401b823b283e031434e8de309da37e211dc037283e1ca411d87310e2e3d2c34e8f568477141400080371f560be4a0f858502864dbc12e87170536126c353823a85371a7434f86a3201a3df44248f2884bb00dc3428049000216942d9863884771ca438b8fec82c713b47f6410b89da3d5a01bc0370a0a042c06288730476042c0628163006e09747c88f21006219a425b827b80a6504212ec36704770974085420d8536254a085c10b006e0de43968fb082c7042c0b180c5041a3cfc01b850509ba1cc419e8fb0841b058c08580c5006e141426e87c90f8a08347d8871704f5058e01b810b02c63eb41bc87291f61058e11d81631be10de601b850509ba0cf211dc44f006e141426e87c90f8e16942d981d704760d9c7c88fed096e1a9c32d86831fe23f4c2a685371fa614142d685a51db2189430d8d9486cf1ca401b42fd8e5237c211dc717006f0d9c11d803702161f243e385a50f8616cc0eb83791f0e3eb422286690cf20efc41582fd1cce15547dc83170a7a2344215865b0f9a2b4a215c6870d3a1a7c3518fb51f7a3c54363873f03aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19640ba89a49337195432787ef13361faa363c6c711d3200c4744a638baa4b4a512c6550c8e02fc1f986ed260d27ee0ec81dd226d19665128659073a0e6c502465982ea2894531817913f64db453392e305c21962533c7f5143927ee008802313f5298e549905f143128960ba80110046200c51285d30bb204d450c8a53873a05e2512d36d11d127ee2e985d9026927463bf8fa6936f1d34186499b88421c2a4c7c80313a123a63fe8af48d8f2a4c32cc7f5153505d62eb817507ee445c31581a509aa445c32a86470d8d15ae0bf85fb14490ea647483a921d105d60ba862b0a2a263a0bac1750716266a0bac5d726da43943f08175073615ac54287fd15c115ae2eb90e50fc24db40ba839b0c9e19643d28023003205b44fd91650c56294c4db8a4f214a15ac83549b7a0f2427409f8a5f038626da529c0190bae439432791650c56042c527c51503c127ee2eb87e121ca4db452793bf13f5293e0088023075e43dc09a8a4f071605e2527c175073a275a4fdc9df0ffa27ea524c1391ed105d632780110032008c32c816d0f4a05d47fd813493370044011862b0a2a144c4cd813502f1291e9758a5e947f26ec7d78a7e944b127c9a64a238ec6443a50dc5d70fc1285e3029146942306143e183f722692456181891523b9283e1ba91fa941b1e0c8d34a0b86ea466a504c50925b927e60f5823893cf1a8491149e3858215d415e499b8ba61d8c3ea88af1ffe4e4a00ac0150016266a4dfc7bb0b9222ea4d9c603218926b6709884c84a3094499149a9883e035c0dc499f8f1e1c149b8499b8c06203406981ba826f04dc3f7498d819e004a34bc3e90bb21a5c4c691048ef3444475d8778932714a40ad857e8f3f1e7c3cd865a931b448c4a388e0930f0bfc8c544538492114a4c1c24907960b54229c2bd2266114c143497f8c02484a4bec5e5222e4fdc46b92a692f318042eb87ef026e1fc2141c5150c5509d613a8283079925464a887f50ffa31ca4a8cc9b100631d21a2c02f0689252e3ec859f0b4e1fbc89a82ce81cf198c02980e726c909ee018827a9293098c0504947810a00fc009493da22224e61d781a4926f4a54499c8071223200463948fd87e21d947b748d787ea270c90791590dca196a09bc6a522b21b2409b46eb8f261baa468c6c90d4e196a45cc793235122d628d85eb0add22be8619076825317c409486209147010c6e184730d021f72044c6cb011212aa009c013167921e6009900a90ef004c723487380264a8a425c0131bd1212600990b4907b004c704483b80263882409c0131f2d0576009815c901b004c4a847cd80263fba3e4c0131b691d9e00987668f47004c6f047a1802637623c2c0131c191e0e00987a08ef3004c3d144af802612ba167c013059d15d60098574852f004c14b476b802630122bbc0130aed057e009815e8ebb004c8b34119802604623aac013267d0a4600982908ea7004c908474780261d7209bc013026d196e009865a804f004c013473f8d1e014c01780770cca09fa39ec6050f221faa392c04525b51c6611288fc88bf47b49f6845e8deb13447ff46d7907a40cc990467980a64da232bd1931191194e07c912d075e4412326c3c107660ca2322c44f28622efc0e18c108b0b004c0538bec8a97004c05691268a1f2cb45988587165d124e97d8b7088a7004c33f8574800b2e9461d800517d5113e22781c5038e2ef2227cb9903923032226c0d7271110e647f88e88797092416a82c0804b181c12940138026124c33c401380260f2c01282df2052009424986790ff60b7c96589ac885b18248e242a3a10642b41519048804b124c33c8025002610b21a7c34f079910ae1d884a2876f0fac90c4025a0be124c33c8013004a4b2c07084930c8a10ac1f5914107364efc1dc81790a1e1d946fd4379882e1fb2012c379092619e43fd802486f31134227849486cf10bc84842f7886210cc869425381ae0eda0b2c3df1075051636f8aca804b124c33c8013156d006e1f484388027004c0a284230c12009400d871880430e248684013828a004c403898c8027105c1b382d9063e1f1420b8145004a006c9c1816505ee0084009812d06f2094c909859f08a625f44cf89871336260c967897888a71134229854e86cf051420b9383004a006c0b282f70f8a0de4329864d0e161fb4129c77506ce25f2010c653004a195c010825286f3194c012865700423e34129c18507d2457c878843d05be0e3c129921a86cf267c4c38c9d027e217440d85b513364e8c40089a885ef105c3c9838506d60ec4329864d0f2648e41c2929124120db20a2c2f7028a0de4329864d004a006c1cd844105b205dc3858724828b051417b81e1089a113c24a85110dae26ca0a2c367028a10a620b93be878b23d47d7414586ce10a40a28807150505161bc8145100e2a220a2c367078a201c4df854b0dea39944f18a4f259e0424531879307163cf43d9874d02890d9e2c28ab306ce286a1e2c731100e0f1236bc6d7100227e40e38a968e63105c9d84725a47205b238cd20b03791bd60c386f48e271be427e471188464e0a1aec41d0c1206f40e8835d08811c2685b849f0196141c95247078ed631ba319c35f261e18ca37ac7c51db91b5e98786530c8a18ca17bc6530c9a15e215ac2f705691b3612280cb1b651b1e98786f08d5b024434fc50926bd) (ReplayFast.packedGroup 6 0x9b418d8825104620d48f492070216037c85084ed097642b405082b100fa03640da884a81db0464840901d1dce26d48419055005a014c33b8ee51dd63ba4a17837720e615642ae855b00ee208c387898d0fce42fc8568293066a1e040da81b701da4284248893f1df208d426784c702f220fa076c05300ee208c38790bf066a1f9c1498781036e06d414a8447058a075402480c30a0a13a40e9823502f205a407680eb10220244265880b107e16f446041d3a5d207fc1f680eb019e09cc4254119a0aa04648418667211e074c85084f3261240c484f901d0073097c01c8055178601c48578825230a28a43d6909483a7415408c90830a0a199c84786a303b200e433b81d3091a4074075909f00aa13b417e8bc3215a001c85786c91b86136c3a386ec83a7199c847901d0a0a00e4075807b05562094003918500bd04660e9909f091a04644ab41d380b2423c0e580df2141072e02c908f203a036c33c84ed20622094856918505624a140f2800682334074017805300ee208c8f48559240e03e68c7909e80b340740e590a901f2426c338802f00a6016484f811920924c248508a2d04f6121485684ad096e095495480068397016484f872b03961c7c0038293286e42b207cc05300b2427c0e990a901f249848c390ad20920c54245873721410a66155800683a700bc0298059213e12340e9904905324d644128823230a1c3c02f820b000e18bc15592fd2061074e02c909f062a128208cc2990ce2046402f80cd000e09540e981cb12a642a20e5c053039603e638780f892a74aa4250ca2d2159074e256827a823321b41b7935880b340740e9869b00c200bc08c90a100b240c415d89530cd628b41498007250a42b208cc02f03a61a6c03084ed215a19e434e882510464614387805f0416001c149919680b300bc02c882326b2046202cc69b0e1e016408c41d380c242a4332901d0e6e0aec0e990a084af146c58941d3a062018480e80f90e1e3a9c08cc0dd209103e6017882300e9020e01781d3209202140488ee51dd2076403280270232251c07680f91b8641cc84d8051088a19c403a848509da209412b909f22ae203c93c803d0942020c4f385c70afe42942f4852f0b3928b633c91fd13191ca63948006944f1b5c5139031128e4152512c06300ce042a511c78d05ea0daa50fc5cb0212150a508c6231f6527ee1fb9312927306ec0dc859f127127be007800b02d1260e0c48755078d1e660808198842f106412482bd042e1f0c1fa89830eaa06243cc498387ea1f0c20c8249078e467c4c149df872a16da4e5c691250d22d60088a2484eb161c45a4001800209d238cc0010e311c96000872493770b2479349b580024d4a4d7c0011549264e00092da931b014c93048e98bba288a465c607132516ce1c085b28d1705bc34544cd8bfa4d2a1dac3bb07690226266808885ff0f6417f483f9d76380a1d0c3a11d61041601d81048f0b0f648f0467382fe4692319c3d1119516be33991728af3103478b42bb806a0aea1e4c6731d190ef61fa8e54876b0f243c243718c0a1e7c3f74137826e471214fc41727050776937898d24a9076e50289b50392284a0bac7c322c104be21083cc804704bc549880100462a32097c803100e0e4c32c8ae680470e4c32c4019859a27fa008c5790c1a05d40ec81dd13960dc40ed8011075e0f3c1fa83f107ee4e0c50f8a4b135e26ec2e280190f2623a200cca8513be05fc00c802303ae297c0b68a47080e0b9c09f885b1d0a4184427883f04b6065a008c1750af218341b881db076a277c2f887c30022008c0ee81d721ee18cc89a89af07f6108420e8a3514be04bc4dd8a7f02fe07640088023149604d41ed8a3f05ce0424426881f1ca6414488583ad053e06c21dac9df0b4e0ef42d78185076a39949c18f3d135e26ec87b8a4b150a297c9678a7e83b71f0c32a864703b607741f58955082e252c1e687a91ce5272e2bc87fb13ea25cc50e457982ea266c5418a8c86e31954327857882eb195432788070ffa266c5778579084a195432781d913de05d45089383139626bc56c83d5152e0fd41f88a2d14b20b3454d8a6d0f2648e438589fb07160dc254dc4011b8e327254bd38315b21f0c32a8647226a252c2d787651e7a1fbc52c8a6d0eea283a0bac9ef084a07740eb83af083a43dc5368acd0c66272c4d783d50b9605d456c8c9d259e216c52c884f0eca3a1c0ca41758c0a05d2319c6550c8e18ca195c37505ce4662097c76506560cc41ca812e94e30dd440c49f5900e1fec54d499ba20219622abc38b0aad263e1ea85cf032923a61b8838b06d1007e00f85ff02ea23a2147c091215505d63c8899a803f200c474898f0caa193c00f81c3275e27d200fc42502ea2b74474898f03b2007c1f68a9113ea2a5c147884d221632742b18a70851f2b042e783d50caa191c0ed81d7032e02441474a97803e0fb40ed81d7016e0a1c16e8a1894631bfc810401f91d228c41668add0c02263c008801f0dd629c48628ac10182276404d884d221632744fa9255205a037c31542c7858e10d2548c1870f8a108c89a41a78bca069a544c70101964422541c973142529f60e28fae94f321840d946f78a2a1bda533c44107324b2c4c049af935e4c2c4e549a58ffa2bba4c4ca67143119660ba89730cb22602147c6ed051d05d632c89891006)) (q (ReplayFast.packedGroup 6 0x155c594403380721a8c8c680070066423c15781188067000484d803126b220948c2826109f6420418990ac805f005c80e86a30002426c77380650cce0acc392908f215a420401790a12612463484f800700aa1a4c13091eb08f500be15990ad09da00e200bc017213e123c852901d214201ec414917d0c32163200bc6a308ea005c9a8940b1c5e08748248b1702ee16045a580cb1631005e80e80551dce005c03282b30e4a42b484086930689005e82480ef203a141485280550002426c0188ee51dd213ec27a84f9215a0abc847807b11a6209441190af22ae46148f49375154e420431782fd02f60994297845e8003407400090a9002e41cc017909f00d6463a017c033000242a40179081105642547738047002e41cc4d7908300a6075407a90a503ae04047728eeb1dd2111c02b904900c6251c009903100fa0234015807b102240141bb8825104615642ad88350e1e42fc19a8339066e05b441981b7245e4dbc256809f01420f7c12283ac80af00bc840800121523b9c0198047002e41cc4d7908309f642b434e8057211e08cc038405790e23a9a00bc033000242a4852802f210220ac84a813902ee005c84f85810216015c8418229165d005e0198001215200bc840882b027205dc84a8677008e12348c79331267a24b42388017210642bc296863705f2219c05f812c805f00cc00090a900de427c998908300b2423c029848d125a42bc0178077104a46140e7931d046e4252038c9f301d901be00090a9214a015407c802f0396420c037907300ee2094411918523d24afc34990ad018a412427790a100e206d4116908e818b199c15c908f250a017c003406f8396420c0ec8033000242a407c84ad005e011c07a905700d24254013932f00de01f441290af106a24b424890a1018a07643338947211e4cdc81841cb8066000485480470396428427986992062001c33582670419072e00081cb215103e60198001215219dc023933d08de427c24890a101f2420c0e5c4ef0396412207cc033000242a48528047267a427c0df90af00de425433b846f09224284239852d045e415c8398581021608ec642882922fa141c2c4406f8cde00bc997830522d50006037908301f2427c00091a3210100060378001210501be03780330d1e078c0ff8825104646148f4822b08c2043424584d309a2429484f9031000e4afc0f290730d164202115c1ff06de24ec01981bf215e19841b141ff83fe19e484041ff8d7640c401981e3063a0a840038685025608c4395908e83c7425439f908100f61a3c019882306de1c3c49d894523a641cc85780f5037e39fc05f860e80eb41cc4a390488003078c84780f9213e015434680331dce3bac342871f215a07fc818802b0e5601d4003836f0aea24ec8e990af037e39fc3a28743053a00043f482b70e1907fe84f868d00de1acc019849b00f6134c1b781bf1276474c85741e381f2427c01991a321021a141128cc11c7640c4003802b1b9103e6037848b214203e402441d3928e40c207cc06f0916428439b908f1b6e1ca2037c033125a1acc3d740498e3a42b2019c06f211e00cc85490551dce407407c909f03a642540f181ff2102012442c8719215e420c330894e83ff00cc854806f211e03e484f81d3212a078c80e90550cca07fc4a7908283ff00cc854806f211e03e484f81d3212a49a4036822b02e625d459490ad09161c7485041e38d1e1a2484190ad00da08ac4ba41d381f2427c01990a9203a01bc847905503a6420439f9189122a420c3448335215a0abc77d41d3806642a480e80f9213e01bc84790551dce1c64841868f09ce0dbc49d9267000e39dc086c733214103e682a90a5203a00cc854802d00de423c23a868d01f242540bc88dd2312208c92790810e1e47a432e86610cbe2a9c85780070ab2042c8588e2504fa089484190bf0fce0cd414986ff02ce42b436492210e1a3d1437840f9806642a482a901d005a01bc84791a32102012442c8325215d03be06290a081b345c4841406f8066017639a90a8807345c484f4033a0aa0364824805d211e00cc84f848d203a00b4998908300b24204024918f268a01ac296907301de06444049095104a08d4422810d03fd00ce02e908f01b2412482a806f214213cc2489031006601c477c901d00724202038c071210613cc818807f092219dc25684d1000e252441c886d09f642b449f822903ca4202038c4f32062124434d80592102392c77c8007095a098c41b406f81b2031202ed01d01b2412482a804f005a01740378237046608b484a9081060601c4850807309de209484f9185091a079c335829901c901c68419049009e13cc8188071104a208c8c2870f03c6079c0f282550c5e001c1059277054501be824867700de124449f81cf215a13ec84f406fa092428427780f880bb415406c904900160174839806b213e01bc07681b58cee124449f811989f642b2037c04f046e08cc95584ef212a420441290a1230a13cc34c8a292062099c003405da0aa00b406c9049009e04e40b9806f046e08b484a908300ba01c2037c11900de12345944119a0921a8c03689f3213e03b627790a081b3415406c806700ca407484f9083005a4294512837681b342947758ee7023242048c7909f136a420c0249055203a00b4076908f046602049e692e903fe001c818825504f2) (q (ReplayFast.packedGroup 6 0x64509880514ce281200cca19007a00e432a864700ca281400f88b513fe00643778db8807b00f40328a0500be260201ec03900a6299c01e40539426019450281db00a62a441fb88051431019601c8a6680c70fbc1af405f933619649f1801e80bb032c02ac2451de900e601c805505c200444c4405580aa266c3634039802200e202cc39511f9015e1e88a9a80731954327803905b20b8438591c9143220045094039807218ac28a93ad003e29d202ac9f5134a2a32029ca130ffe2872027c1c502c900e601c9249151900f650289d7038e284a01dc1010aa100e64038801152500ce0f68eda80630fac3e6401783e621da000c017215204340188001002e126401d4031807a423c000909b203a00c400b90a900721a1c3478689210642b4157806d043e36dc11280072102037c824804f26ca00cc4124039807a423c01c80172152000484d866304fe4074000909b009e4d92024c4bd037900f600b805c807700ec024909f0002426c80e8031002e42a449d836f00a600f4850405380a640c402a80e1211d015649d836f126a1c3c024909f0002426c80e8031002e42a49ac9049062a0ccc85686af0502420a029c00121364074018893b06de012484f935b20920ccc357831b21050126000909b203a00c400b924d215100f69ac9049062a012201dc0012136005c8548663246a1ad484f801721521a3c06c4033a30a24748ab86df23bd00be32886f0802f40740199095002e420c0298001213600c401d802f20a900ee8528033212a005c8418001213620ac84087ad215e4a3c46c882d0cf100e606f90488067005c8418001213600c43da80172106000484d803118ca00cc84080172106014c000909b006200e484f803d20e601ac8529181251e428485780550c5e19a4105800705264a1401d90ad064e263482a908f25024f3425c903080ab000484d91ed08ba12dc25c9055000e0a14818403d8072427c0199081002e420c0298001213600c419d92f9124a081c34a91ed052642b49428007017a12dc81890a1279a4c248478191209100e600b90830002426c018803911c620b418d4039802e420c85f83370fce0a4c48f80332102481c01c8007250a1bfc856403980a6000484d803103aa19a445891ed0072209418d403b8526005c84181fb250a3adc8474039893e17cc83981d70002426c2228ee51dd2146c22b85c71232206c2b8845d20aa00fc022880f00fa031c00990488067005c84180530002426c0188ee51dd219c401988251046455c8c2870f23d200f40bd80cd03ce4c742e3825505f60c0401c90a100764c2484f87e7217e481c12283390a3617cc24f88da807742bc33a82550002426c01e84ad0e1e005c8418059211e00ec9458007017a0384818403f8a3a03cc2c1403ba10642b415193168073000484d803d095a005c8418059211e014c01886d71dee40c400392a901b642b498890488067005c8418001176a426a00bc03320aa000484d801704524204338901d006208b484781d90072427c02a82bb206200fc4129157230a00f402f80cd007612b4003825521424aa41be403f8002426c0189359047601d201dc0012136005c11490810ce208b4847901d0072427c02a82bb206200c402f80cd000e095426a92a901ba018a01cc0012136005c80e8031045a423c1149081007220948ab9185007a017c06684ad000e09549548723215900e601990550002426c00b901d006208b48478229210207649ac823b209241cc98489472142050c81840338002426c00b901d045e425411480ab2101005e019901d0002426c00b905500761a8c01c86672092013c03988251052455c8c2917d00ae425443490810276123c852909f0a724f1427d90731d2242b201cd01d0002426c00b90550076423c01c9049009e225c8478039203a005c82a8001213600fc0038057212a02ac840834101c500fe80e801720aa000484d8669021e429201cc033203a000484d801720aa00ec3518dcd26120cd484f805500e6209441491571166407402b929f212900ce80e80012136005c82a8ee7006642540559081007200fc0328993008203aa01fc0e90073005c82a8001213640748508033212a02ac840803b0cce4f348249031009e01fc25c8073104a455c41a91ed013e18d40824033a03a415c83980510002426c00b9055007600be039882522ae0c5c01c4017a03a00cc8508001213600c400b907300a200bc8409375215e19b4039882522ae47b425b84b9000e0d04818402f802e41cc01990a10002426c3388051006208ec36b88252062455c8c28ef723da478c00384ad04aa4aa485684f10002426c018867123c609548f684ad1dee001c95490ad007e41243338085211e020c0604017802e15643518069005e459484f402f9dce01a4392908120ae42543518e2f0002426c01990a103b211d402a8a27209212540174033802e1a8c000909b203a00c4019848f214a427c085805520ae01a484a9297066a01dc41488b306f610bc847866724e6018e08c90488067429480e80170ab2121c351918d000e0764773810b00d238bc392803321024124a0181d2802f005c80e80012136015c46a917d0f5a429485785370b15015e000909b0f5a429494790ae80731eb4857402fa142030c07489a1055e001c38b90ac802f00bc8248017203a1a8c019821d18f6) (ReplayFast.packedGroup 6 0xc969c482fd0573033c013411993ee2a5408c82b8863b17ac080817f06262b4454a83050637071c76a431382fe2014189431780fe49c415c4315900a278213cc44b088e09e2189ca81149a07ee3dd8445089611242e4875103f50c16222844b089216fc11d430380fe49c2180c1db134625dc18085bf0b86266423689a68603076c4d185eb0896111c22483010eea4b5c483830313560c144d387bb117605fc4bd8805040e262a182c3f703b6268c223844b06021dd496b890700f211149fb874d0a7e43dc4cc430383b6268c223844b06021dd496b89070bd611243de87ff11761fdc4c5817f134e25ec9fb87a924490c0618089a703b6268c18187fb13550c0e0ed89a30bd6112c2238f4912f60c0c20b841d131626140e382788607445c36a83f70bca111422384490fda1be418184fd11e6239c0d284bf016a2652181c1db0a16268a180c1db1002268a17ec0d3162d0b3e3fd89d485771fec56a42b9900a1ffc57b42b781b64a42159cad10fee2b52158c80115ed0abe40089f685471434260429d8dc2131214ac807137908a62e1822884df182409b4229a746274a10bc803151d082e3fe8a8e837f16ac0ea40dd87d2105406e404787ee179445181a7008e06fc239867d13f507761c081dc8033105400c91ca840f169413741ff90022bc20f3c8071529078e222844b08920a520edc1e303b60a0c55a93ad1381078e10382831552076c0f381a90546078c1418ab503c226449e486eb14a24b3c53241e785460a0c4f288e10c560abc4c841db83c607fc0f3817d0b96082c2fa87bd03b6241c151828313ca448c09c822914ca48ac4c8420b83fe17d43de81e303ce172c0be81db10b607cc42682a3050606a40f08991193a3ebc53293a914a1079e65f821703fe079c141829d05622a841518283041605fc15980d913c90ace14189c0841707fc2fa87bd03ce082a158c2a3088a112456189d3105e036404889f7098205fc0f988e4853b07fc2fa87bd03ce0a8c0f1852d0506111422584490bae225436a846b0ac22a8476190ce846b0914810421783c617242e382830c562ac44e093d5154107fe3de82a303c6081c10b89c903fe08d42e385c9157a2b7c9ea862a846b081c15180d913da05fc417809103ce11142258449118223ac26080b51579085e3de81e703c6111c224817d0b9617e40ed88f3056107ce22584490f7a17d445f41e383e608d40f18a9d22262a020f9c1e3042e0a7488989d5135605f42e9907727464b2c3f085e915ee27f43dd85d103b607cc16c8a448557112c22384490be613f480b856c84db112c223826c853b078c56a932915a21eec10b89c70c0205f41038ac90c56141431385d5157217cc105421783c6085c9d68ad4842f0c649d689aa83c7078c11a8217150226f411a846d0539085e14182ab042e0c64551421783c61f7c4e393a3042d0ac637d84fc85571fd44cc93a3134d07fe10385f50bfa272406c89ec83c70aac151862b25960ac41418aa32746078c3fa89f683c706343fa8505040e2b7c28982d9158607fc0f18a4285630a8c47082ab0c560abe06f92ca85570a8c4cc93a320ee17a4315850502fa1ef428989950416269a151c235050629da14ec7f515290a663de85f5045d0a562e384c108721502148c40b0455085e10b89d2850b23bc42b89d8843b2ae418c8994840f17fc90e8235050629dc103829f05062ad2103c5ff040e08740be87f50c4e175c4e9421d8df617e43de84470892076c479821c83ff07fc4e985cf158508be2258447045d0a0680b850284ff017c01384690a9d09e609f8c9d238615ba139d23d0afa1e54199426d83b64dca132d271107e36fc85c426191e223ea12fc5fd117d08ee9798540846b200c3fe8283156a0a0c4908ab08457032c1154233884203b2118c5d70c4d08be0ed89070add08b62eb86288457111c22485fb22f206c20a1c2d5028508a622584470efe15ca10fc17f089611242ce8863035d08760f384fc842f1fd44ea420d8f76111422584490b9a22fc47286db0989082e222844b0892173445f88e526c5081e2de862683ff17442e689c483f743e448c41f38bf6032c223844911e613fc0f3c5050c5507961f887651cad078e24f867283bb0bb419641db8892112c45d41d988324faa0ebc5db0ec64e2c2a68ef10a461b8c01c41d5819a49f404741d3822203320e7c2d10b1d072e35c81e910aa0f2422d824d0eb600e20dbc14f271205c406780d300bd06d60c286530b75064636a9116826f105c1f585e1026d05ee21082d52275057e98793e104ba445a0aec86b03cd00c633d86cb0071004600880308287004410b413b8022260a09bc011026d04b60088370823300440ee410f8022251a00ac011002904360088a0c820b004446840f980221e7a079c01111ad03be008897c81db00444bc40dd80221de206cc0110d2d0336008854a818b00442c240138022004a05ec01110f102ae00888728143004441e409f802220ea042c0111025020e008815c80ff0044406407d80221f3203dc0110f9101de008876680eb00443c1407180220b3a037c0110ed501b6008857680cb00440af405f80221d72029c0110ea900f600882908073004432d40278022009a011c19f03420ebc00cc59f0379004600c803903ae076411c80650022008a00fc51101d500660088a190072)))) (q (q (ReplayFast.packedGroup 6 0x2cc9d2823a83ff076c0ff810f83b6082c69681010f7a076c08789f102fe17f48a893a30477076c222844b08922b3c011823a845f1fd45744229888a112c2e4854083ff1fe4574410f8c0e14ec20a91411a5a043c0de41198df204620fdc0a300c9058e0a9801903b6058c0fd81ff043a200456d829f151d087656f829f152907fe40181db100e2ba20fdc01902a6058c0fd8af6822f14a40ad8117236507ee0ed81fe82c7058c0fd8ac5043a454454e421d83b6201c57841fb83b6087411793f7222e0fdc87b81fb1b86450210ec3f721ee058c0ed826d043a16fc0118adb04522a3a10ec3f721ee09b49fb874d03b61114225853f11f623c410e873d053e1be454785ed023109b655c8ac9150208a63028136843b2a1c8a88abc82c70fdc2f281db088a112c22484ad222e4fdc87b86d50e9a058c011822903f62b6c10e8ac8845f201c56d4229895a008c0ed8445089611245788ad5043b14fc286833d120107ee3ab867b088a111c39e810521d5054e0ed89cd052a00644e48153053e27520a9c1db0ff6273208cc4470892142c27e4019803208744d881fb137a076c4e68301023227543fb84d713a504660ed8019139a054c30f821d136204640e8415380320c040fd89bd043a26c420a8229003208744d8815303b627342f584470f761fdc4ea927103a204e48db8ecb045d087600c81fb137a054c0ed89cd0bd60c040bf821d13aa1ef414c826d073604e409f877513721044215836a843b00640fd89bd082e05fc0a981db139a17ac180821d137204fc11787bb04534efc4e9421d83b627341c18955041b20044e94153803208340a989bc841b00640ed89cd0b7e08a44e341fb8032054e0ed8807139904663ba901f0df20aaa00cc1190602076c00c8319023e4e648b481a3218e0ec41d780ad014606440a981ab1586170457441ab83b6170c2e68abe82a702440ed8445089611240a98ae9157e27c451787bb02fe17dc37088bf11ca13120a9c091089611242f581ab02fe054c3dd8805117e239410641538bd62a540e3827914e60e2c0b881498292054c06641ab83f627da0c8ce39057201fc0dc4019860204640c88019228234b49fa80a30222008c0d5821d13d63d2415c807f15aa46ec3ff8a80843b34b48a081010122111422584470a8223ec480890511d64b5c10e88f713d108766968111228202449fa84451e920c9410e877f11ee29a210ec44511ee2b120d5cd2d022204049fa81db088a112c2238acf13e215047a4832511f62bc453789050bea1dfc2b6402383b60c4c56785c7157d00660ed80190b7a16442ca8d97223e0c74574401983b6111422584470032040408d8111004627dc5748ad105720c942a0925514e623ec57b89050efe4b5a011c0190222046c080844508961124011854111f62404481890511d6208410e8091016606ac4f4829d13b506ae05980a30122076c15c807f237607ec10681ab157d087608e8111023604040ed821d13e2296c19281fd0ea229bc0b7832b244a2a3a10ec1110236111c13a813903fa20143fb89e10e6227f20fec2b91271008e0ed8acf13d60ae492a82b28033076c0118acf15a227ac00c93f9100a2a0200cc0ad014600640fd402383b6008c5748abf13e207f405680a30356006454741fd83b611142258963033e296c1f98751145e14fc8f889308357076c2228449012202b405180b300fe28bc4d486e1148213145fd91aa804706ac0fe89f715862a5401180ad01460c5a011c447089206840cf80230b3e0ebc09c91110186141c11141fd8bd6112c22381fb12c607f4483856f0272008c18a41fd888a112c03c853f0ea2201452641fb815a028c18a807f24e21fdc4028a9c8357111422584470892472c9fc859f012202b405180b3003227dc4ed89e90dc21314472890525ae1fdc3ba921313f9006603f801883230c0408c84450896111c0bf85f703f607f40c8821d03562b0c15193f901220c142b7890711ce23da182c139027e29cc1c181708547040418287bd0e622bda0d5c1fd0626111422591411a5a011c08081d30a8206ac47d421d8322046418081fd062607ec222844915a208748a08d2d008e02440e981ab11ca0a8a0d5c5f702fe112c2238449120a22fc0d5856e8323046418081fd03220c4e2df85c115710646180811903fa07ec2fb831311ca23ec493819115862a540e385070c410646222844b0892450469680910202150455c819109890c4e0fe81fb0bee05fc222844b088e112448288bf0ade0c6c1898a7b1586071c0238ec68637450418d4313862634b418dc31b15290c4e048810103a606ac023850703c62b420d5c445088e06aa0fec1fb0bee05fc0ed84450896111c2248ae9159e2afc8a08d2d008e171c0e981010a8223ec48288bf0ade06ae7638f850356019c71f41fb8bee05fc0ed8445089611243dd81fb223e04744b186910b7a024405688bf11ca07f41068805145e0a7455f420d888a1124510829d14f507ee3e587bb0bee05fc222844b08920c746cb8313117e08bc1f488fb027e0c9c2a081fb020229540cf809104190c9e1f484a314d50c760ed8acf03f6296a08cc30103b6178c31d9151016a447c0d291410c3602ec1d78111037e04644f88ae90be62b3c52d817f03f5046618e8315023106fe0d283af057206e449e814d037e01fa15cc0d30571) (q (ReplayFast.packedGroup 6 0x842e2844b088e24ac96b41fb843a135c4ce41f38bda00820edc29f0e222782033d165236e019c0e041a785ea401a0b1c807004103763ca87b280eb2b2452b802100323ebc084885111fe0372023c7950f1600e2010c1db008e2a3c010826c808f076c0238acf00ea076c010829480eb4e8c574404783b6268c00c85cb03b60084578817d008e296c03a89f1108e135c56d8ae903e61d4447d802280eb00640ed85cb00422bc43de817d089611242fe81a6808f076c1cd802115e20f943fa8ae9277e4b2c3b284eb20be0ee416f8f1a8043076c0238ae900422a3c20b93bf134500860ed825f13e2100410b8adb0bee058c03a8acf008e2ba400c81fb14de079452d8faf109a442c0d7821f004107ee0fd81db008e2ba410b8adb04be27c40b18075159e00649678a5b0eca1ecc1ca89a283f7076c10b8adb04be27c42fb81630896111c3ba879303f629ba12fc16303b6098455f901f0df20744284825e84c3076c0238ae91d0629bc80f81d102c601d456780190bc23fcc732807114b61b248d08a0a84bf076c10b8adb0be6006403a8acf0b9605f42258447089213f447988bb1d9e46dc938416383b6085c56d801902c6070c09c89f10c12108c88880c3045f17cc22584470892074480f87750df20a042b9407583b6011c5748019274643dc7f08a8f07ea01d40e189f1017a407c31c810d84ba465a03ac1db008e2ba49d18a8f21ee0fd451782cd075e1d8c1d891b90bba399452d8fe1042e2b6c00c810d13e2100402b8a6f0f2648e44dd8a4100ea01ec55f928d06e62062086c1db008e2ba49d18a8f21ee0fd451782cd0bba399452d8019017a3a0c55f8a6f07fa29c203ac5dd0fb21f541d886e70dc601d408690bb00f5087e0e190b6842f1e4430281db0fde0ebc20b8421151e290410b81db03a227c40238ae90fb2178455f801903861424148421783b6085c56780190f2218143f78417151e07444f881c3209629bc0238ae90e9a282c3b28a5a842f076c3c886050fde0ebc02390f715d108365fd939e82c700640ed81c324e227c2023c1db02c6108c30487ef0fe21dd43c886f9008e2b6a0b1c1db13e2076c0b18a8f080200640e185d10f7605f422584490bf622ec10f885b216e008652084210272076c9c18adb027e29bc3c980211429058e00c85d10f7605f40ed844b08920a7c56d816313e217dc0d3c8bd1122076c4d192cb058a0b6416f8a41145e067637f840b2055058e0ed829f15b6407c0e886f90eea011e00c85d10f7605f42258447089217cc4608047103a04e47188502808f00642e887bb02fa112c22384491211008e00c8445089604242a2401983b60064011804715e1008e0ed801900462ba44d189cd0e62085a023c1db003208bc011c01903b627349f081db003206744f8817f02c62b3c4e684450896111c2248abf0046011c12f8adb0bee268c1068af11e5a1cc452d93f7222e069c54787570ec222fc7c28105247229bc09f83751d263d840b78d2c841b076c00c8163159e06744f88023157e273410681a684bf058c011801903b62afc0ce89f1159e27340d388f1041a2bc49c1873d08421be452085fb01962822106c17f089611243de825e834f445c36a93f70e9a1114225844911ca23ec2628545012204040d3419d83b600641308a8f139a06748a0820c84c300640ed826113450a563fa8af084c3076c00c91ad139906760ed8019139a067454784152762268a0cec1db0032268c0ed8019139a09840ce810102c62b3c222844b223e296c14a911914de0a6457485c90ea215149c0832a8533076c00c89cd1e9209b214ac1db00321824136c7fd15e109860ed8019139a098430d8abe84c300640ed89cd1a5a2ba40488163159e098451780b90152268c03f817284c317240ed844508921b8426288eb12c224c43a88a5b0b4a085a0b1c01903b6058c5748261139a177c8e5821684c300640ed89cd023e268a114c083037108364018ae882c7076c00c846d1399006600c816304c227242c389c704520832130c163052a058c14f82ce8453058c9d1829483f704fc64e91c30ae5079e0fd899882c71fec0f38801003208a40b18ad50b0e26ac55a8ae304c211fc69681d32281058e00c880103ce08a41308163037f1cf488b86a70531058e2f68f4902c605fc13681c7037e056a136d141222e370c36a93f70e9a02446968101088a112c2248ec70c26186445f934d213223ec9ea826d15710a661fb873d00fa1b24077426d888a112c2df8544837f06fc0ff4261a22e111422391411b86187484b423b819a4502114caf715a2161c11441e7900211b44d3831903cd08a6403821c84171184288938b09bd07fe4d58999053e07ee2c3899c837f056c3988ae30b0e2b520c8c1a3218e0ec41d780ad014606420d5c61b016a178c05d8111037d058e4f6858713d5056e54385871501054e08e82ef12c603340aa8172821f181c15c81bb03f624f206ec445089616fc2a0401980321fec0b1401983b6054c0b1801915b6076c0878ae903fe2a3c1058a2f035627c4303853b082a030c0de815b03b6037456784151d76111c2248253019a29049fc85f90e0204042818261045106ae3de81db088a112c224817f0bfa454455f81ab0dc222fc47284c50122453c9fc85df020208ea105c1db03fe2a3c3de80bf096627c40bf85fd25aa) (ReplayFast.packedGroup 6 0x108416a824901f24bb442a80af03ea0cc2182c30517b912863fd8bf88923141c094408981120a7c044848f8ff612364b98b3489170b24122840b093e1bfc9e0448585ce0c34242889e890f0714585448591d628ea23fcb0d038a2c7a23dc7fb1002345a239c8011b4111c62f8870888d7238c23d4467972e4e8c5f443a391e2442c0bf849f09fa11d42bd85810a3204e445f83a3035d10fe36d86df16850e4e1dc8f1a83ef014c14b828d051609343a981f700710a8650486fb0dfe2d4211ec43f01be14ea054c7530151082e2ed820a83970e4c0e5405d8592017210dc23d0435010602082a0859f1064167405585920152231c3bd237d069e3c681a683c70f940f141cf8492073a22fc5d3115d022628588071692201c044430593b232f20adc7fb186502261828089162a2dac22f815b16e9117e3028b150f220c2222ec45908ae087222dc9cf17950c1640383048897200467d4339900235aa0dac7fb19f9049e3fd8d72811306d40e38089024e200c58e4127838e049c3ff8b1e81130ce40da80890ffe20143888b94867306d40e48339100a2c2a19cc1c9024e1ffc586431780a644ba0dac1b50c59045e4008c3080cb181c08b8317015a028c15c806503750c5e3038117021e07f403282b9062d06d690f81278f86181439e87110e8217948a08d2d27ea4dac19c8132821f0fbc093819e8113181c3e191170bca45049fa8089036a043a224c7fb1ad90d6636d8cda862f44441dd8317127908f6980823d06b21602223c47d0d6e1e543584337a32e0cda222c64d225d0cde19b870a88730a3414386ec885747e49aa431d8fae0c743d94403900249aa1fec63f253906260c4886e87a3011c3db4287851a19fc14340a9804e02a404743c98e9a4662184c49f01960c221dec8070ff620046bf43ad8eca16dc7ba91d681f3181437286e90f4603e48da4381852e13aa1bec5210af601ac92e43778ff630f21b8c6f90da50dbe6158c1b1f5e2e821b1c5c50b7e2f521a2c57f0af6055448b43419ae634a47d78bdc867b356c5e88faf1a3909ce0a8860704e50cee2328498867306247a04337849a0a32097c7c5049204ba199c5ed14110cc63d184ae811b1b3c04684aa865f1fbc3f893b924590cb62d092ee85a30924168828686530cc43d48328864f100c2068ce6864b1adc35e8038863b1e2c14b431b8a420214023846718990c5e2d1808e85e70e4416881e927d102e60aa8316815302a405c417585e605d218cc38d1f061d9427592cb04fa4c9218bc14b004d0c563fd8801189106fe3c881bf0b010c4e3fd880117290c163fd871116e90c063fd8bdc85eb1fec586402f841218544fd8643005d0b4e044916e85434fcc15089fa859f083c1c3912a85773f847fd86e300dd0ace1fa90f68233046415e42b1a41e01c2157c07126e102e605c80268557483c80f829d03a10a8e90780f3138601ec3c79370853b1e2403d413387ee3cb487b813285331bfc91942978dd21b9401c41fb900e07ea14ac3890eca3052148c6ff14110a1650880708093051c088804882570b4c12483e70aaa0a1c33f812b1f56154a140c74d0a8909e623184e0845f0fcc921421d843a08ba136c7fb192909863e3919e8033006440b400980320022117c019123508ae00c863c843b006440a42178032203a0ffc5c90ea2462a0fdc7fb1af1079e40088071aed078e20b93b483b71fec4008dac82c717ec0b140ed87ea03b20b1c6ff019642dc8bb8a0882b717bc283849f216e032c38092a4823303ec034816880eb1a948cb84ea80db0b4c033c38f2419008e35580668043030c99a4019804200643fd806c8033006401080230392071403a89e112f6105c9df82ae80eb008400c8023039207140ed87c50c3e18740e88423203e49c492a87750df201d408c82ab150d046637c87750b4a04641b0818707d60f34259808a82330aac56f407590020082036c0190042008c0e481c5153a27f44d584d70561008e01087fb00da0084158807500da006401085c507d64e8c08c885310a2213c42b88eb11fe24a40b18ad502b62b142f08e650fb229743a6802282b74e8c00c80210b8a1114224850d097e056c36f81ff265a28ca0b1c019004217140be844b08921ef42f7859c823301d49d1806d00420aec03a806d003200842e2844508923ebc08c8a5d09d60e3c73287650daa178456289d91466483c372850d097e239c494815b0b0e1ecc0238ae282b7006401085c50c4217c44fe84d7135504663fd802080eb01b40b180210ff62a72036c16300da0a7c9c181db07f61084117822b146d01b6010880102c600640ad8417023208749d18ac903ce01d473284eb071e1d946f9859f0bc201b433f8abd241e0cbc2868a2b0202026c0f141e782c60084400815b023208749d1841703cd04660b180211002056c20b81fb0232186410b93a303cf4efc0f3421793ee269c1488a4303e70b6496541198042142c0ad81f3003200842e282170c421dd4493811906f1097e14b836c82b707ec0f980190042171454389e1152a08bc0ad82790c4229844939239023323c408c415b8042056c4c58a770ec64d1c50341fb83e6006401085c5088a11240e8877503f62a1c54a822f042e056c2ee8fe1017a0ef436a8a7b14420a1425f422f8a1600820fdc1fb0c12108c88881bd018604e411742178032))) (q (ReplayFast.packedGroup 6 0x3dc09985cd0f961eec21f83a916722c541f0817f09e22c0c04d849f0a1217ec34f934d155a23bc3a688570332040429a845f16d913c63e585d926da13ca1d4c803026703dc245803301ee0ea427880f70bae00cc1d487bd0266141459c8b1516921b7c0bf85fd093e1424880852f21ca2d545818b6f07b2173c04d8307269a130c5b6851911de1d8c42b87990aa114163fe83a987522dcc58e8b9503864eb458543a98752248458f43a9875224845ba43a9875224845a243a983861b7c1e984310752248458643a98bae450469693f712420244080874d22024394236850916ba2e3c5c4851b0b8e15ac1d4869e826704cc245cb6b0a5a2e02099c1330a0a122c3fe8b388a970b2c1648b388a0b1ff458a413382662d140c48b1e826724845b98b43163a070c58585d90fca1414099430782fa432c28d830681ef10bc07b448b8bfa142424541898a1204ce2fd848a81ef2dc47c480f7006646f498783f512ba061c304842324e23aec90581d101f6390415840f796e23e2409980330c72257407b91bc82672dc47c48b71169a0ffc5a082cd16fe04cc58d824524aa030c24f85090dfe1c4481085f3171504ce5b88033035225747c48b4116e22dfc36f91bd0f8a2d341e98f2d07ee45049fa8d2d222e4fdc5ac809102660404043874d273e0624440841d113a0cac5b1453f968a2e545ae8b0d12ca2e2229cc419041e0e24037912a898f131c64e453785ce274224ec5f320410b1e486889082d326b47d7416787fe0dd41738657058d00ce0b3849d16fe00cc1f5816921e22d320b4c169082a14a61a88b3082d3058c58d40758b9e1b7c0b44033893a2dc40b380330ffa2e4c31c81d1203e3a0c9388b4d0eea01d45b18139059618cc5ac4033893a2dc45bf8167163614a45a0930f16120acc5c28163169a1ff45c9842100660a8c2628b8b0b3e2d6479e92cf16c514a624e8b1b16fe059c36f81630ffa2d345c980f70a522c2207bc421030a0fdc69693f502be03bc09980f70f0d127624e897305062ca2297d07b162a05fc2eb83f708da08cc5b6914121ca2dd42e3809116de127c28485f90f7a4d3a296c7fd12422e0a294c5cf02d1149e2e7930c8a470dd470b44ff8ffa2e0a0bac249083205d224ec4ff0506127228ecb0316da04245aa449d8fb62da224ac49d0d42125227fc92102cd13e60b18b1484cb17cc148416784ca059c217c973166109960b3826512e62caa132c167085e1bcc13286db0fea13e427f828316f513fe9d684ff05c22c8c590816515f913fe4bf844121161cd43d590a689f3104c16c844121161cd485387ab06aa456a217c265207610bc3fa8b82885f40ec25990ed04ca1fd45a88163163d09961328973263109965c090471616173c81d8b43087e05a64ec809b10a623ac34f416789e646f40b488030dd62dac2e687bb0c02059c58a84230e22099483d8b6f16062d24892907702fa030c5b6849f0be6095e12b829082cf200c5b586db085e1bcc27c81a90dd62d7c9c6816716dd10be4018b6b09f24ce458183e302fe1bac5af86db0b9a1eec9c68b6f093e14242fd8c9d10b6239c4ad88bb270e3c8c28c851b08aa1d349cd8b6c82d346f42798b8116e61bac2178b1d04ca2c2c0b48b4302ca41ec5a741698dd607443c78775203e1c44211818716ca18043e2907b169e06f475d82cb027205a431980fb10ea2d6a217c4f3237a2e0421786f3087e1bac0d48b6502c62d3c9c68b8d02cf059c09f906e885f2dcc27991bd0dd62d9430087c509fe0b14165872f085e000c5a78b3308424e349f388410fde2e343ba8a0f1f4e2d6c172887489ff2e0427f81a90dd62d9416a938d171a059c83244ff82c62d3a132d01f0e22176413244fb830a0fcc09744f982c62d22279c4f316ea200c5ca44f38fea13c63fe8b7284cb182421187c504c913be4038bd2876f201c6b34339900e0ce21a8c2e1076d05661a88620807b1f142118609007a49c475d92551b7e27bc424808b203d043e93882fd24aa0564066810f0571087623b8479043913b63c987f30ac61aa41768187083a1f1443a44e98a1604a2163c3d307fe0b1a155c2ab0846407c0e8927100ea0ab41b08e4089cf20045ed43519e06249a1a7c4b3069d0c8620b832106a1137e1f490f089b720046bb44d387ca4732268ccb113b22f42267c4170f2647341c28fe687270e4c27544cb8572038a263c86112e23d6201ec3f3016600f208cc42302320702216cc9d19550de64008cba86a30fa420b81850f8a445c6969141235e25540af9197010e0de41e68351277107c60f8807a869f18242118ebb24e249540c387c507d610b44aa808b069d00f6938925513de00f40cf44c587da1f143b284eb241e1b944a544af849e12ba0eec76503b9006e20a80b312460b7c9fc859f00363aec59381bc8983035c7a989a8897b201c90f44bb8e22118a229c2d50796014c1fa913908a50226044938d01121fec189880716ea104c16c83b7166912e62939006896f1fec4038cbc895f106490244ab918a2282198c7fb1a89056e1f980b305aa44cc37683f3049202cc14340098012208a096c0d101aa009a07cc80702b500ce210860527ca1c0c09687ef0f361c143e1824905aa0fd407c829700663e4a07cc3f508420b541248e3701f2169c00183c70daa02bc42a87dd095e07d43af807a81f3) (q (ReplayFast.packedGroup 6 0x1604196810522b1122e16e839d21a61edc3608516879313143b28395077228e460342f78a12127c5d585cf056630fc16591f502120dd4173823d009a0b741ce8f3305ee122c28b889907923932155c3f5030e0aaa135c2cb1b960acc13583658386058a135c17f17de2f3c2e3849f0a121bfc2fd80cb0522408447c881d0756218c46081b32582146409c8ca117e108d61fa8793247205ac8ac9285117106fe065829081f700cc0df80fb031a08d466c8639182219141b2423587aa173c0be8509093e0b3436f809b00ea130c0e188e511de215c443819904d604041d58235188e13641298dab0b52167c2458ccb1b4908d616686df0a12127c26188ef110e09ac1d588e50c724e3462085f309164d3461f85190bba332a07dc1bf01f62efc66c84210a5903ee0df80fb17ee17948a08d2d223e074c02093d7193103ee36f82cd0a1218e4210938d088a03bc5d58bf1179e08c45e4805706ea03ec048823517de1d8c02682d7073a4d1c28b90d2846b127c2e3851b098615ac47783ab110e09aa118ce650eca0e54275859f0ed24f9207dc445084203bc5e7863917564e345f891f51ba60b3402b80fb17de17743b1823501aa034402f8be30aa615442328230846b18e4106804c81f70dd409f85fb059a146c5db82d7073a083479980c301f6160a106c2d701c503be0c285e51a5a447c1fb815f27ee03bc0888524837f142424f81bf1a2a33641e986df046a2fdc2e7809b041a130a11ac6df22824e640488da5273e171c60141bf8a12127c0df86090c4a3d2492a91190186372c11a817d0b9e12346518cd30dfe0b2c2f98291204220741d588c10a3633447f0810d203d12361ea85cf24aa030c312809b0dbe1a7c47288ef11e2221c9cf8d0f0be63624504423597e22efc5e285f3059a1bfc11a41bf837e06342558c110c8a1232255c3d50b9e026c36f80750d3e070c4778c17110e4e7a0dfc509093e12ac5df8c11194617ec9cc817f08021bfc16580cb19a20a4481085c711f220741d58863118206cc28d8139037e334a255c3d30dbe12ac0c48bab0bca4504696911f09e24fdc0488101183e30943a691ab06ea0b9c9cb44ab978a17948a08d2d223e4e6427893f7012204046708d0b19d646543a685c705ce0c34255869e8a5b06142f28d2d223e0fdc088844502be4fdc0778525a6f21e1a282c13902ed085e10b942a89ff0e7417144f38daa1d348d593850655044e0898121004d13c60af91170693465c91c4227a4721e4c1c580770f65040e64e885d1152217c40e813f0bf610041ba82e700ae040c1a48723044e13f2158c3f5241e0acc6d282651f5e282c6d5884d0e9a442c3ec87d7035e16842cf86e50272011c2bf42a38546167c9f287ef0e060ac226ec3a3109a263c7d7810113be338224ec2b302c6343c6758d0b193a4b3c42d8ce1109e13141ca898f077204042db431785e60c5a241c3870e410d969c685cf093a108422280750bf6334c6578c9d10b6217c42788e7103a263c080836500ae32a47328df3189e167c24144bf80f64f921b2c509093e1c8c3978c4f09fa4e1c662847508aa0d9224ec075091b058c6514483a7ca07bc03d44459e7a1e4c91c838b0b52167c3828703034e00e43b0928d0fa910fe7e28d3887033b143b2839501ba0e02183c2dd060d0e467d7810111d23692183c1e907221112150d2a90f5d099664e92cf10b634e44278765131e04042288c9884af168437282970fa20ac43a5423d87aa015c1ba910d187d08c6292802683f332e404d8bd881f7218c0d940c195f604fc58040338066030407d80f703f208c4259823d20f62384379843f053e2d145a8870d0a121bfc16490f501be438a11ec4150bfe0fac2eb823d0c5107e60fc933920762c345c18b1f093e14242fd92e7172a095c47990ed0bf62d4406582a084af0f8c36d87bb0b9e05f4473895b117612fc7918531274e2e220fcc1f904630a7c5c141f98bfe08c40fc841305b241dc14f831f09be14fa0fcc29f03f108c68d7932903f32c7c5a2818916a10306060803381ee00cc141830714361fd45bc40c181f6030481d848c818303ec07b823101b2180c470912320f6286c067828312e61694595907709061bcc29f91c912fe3cf435282ad13de190406081f90d862bf421f825701362cea12bd03d2086404c8d19036846303dc18380328267146c4df40fb81ee00cc099830701f62dac27f842301da200c5c040fb81f603dc0198133060e180c12b8b7504621fd45b94257a6722c0c2e7817d20f62d24301925508461c4406180ed20ee2dbc5b98b6d0be6127c3dd825681f704cc07b8033060e03ec1838603046213ca07dc0f720f6061c3e2925524e2108c375871101a603b480f81d124161e3c07d887504ca200c5a7426583a21dd4938813924aa030c24e84dd119e22ac401881d04ca2e3226ec80316b512764018b64891717cc9ee4307949e18aa099c0f7026641ec183848b16d62ce45a4854b093a1fd45ba449da0f62d2412292550846030c24f85090dfe0d543c9879116be2dbc202849c891703dc0998803060f122c30184f116722dcc2eb892116ea1ef426e91011606439483b8b5516de2db42fa830689e341ec50d8b43169e0b341ff824509e21ff45ca44f1a0f62d3c3889255171a0ea606185f3093e1424518413382660ea44018b6a8753) (ReplayFast.packedGroup 6 0x92418b40a981660ae40fe814d015101561f9822f0166067c10681110259010608d81a0803b0984638826101321f7c0198041261e0fd45ec8055039e0f246a08c2f003a34940818d75056635bc37d80e39eb244244b580c3109e0a3c106405584c200cc04c8041261e2f642e7817d05ba1ef467c840d0dfa0154617849f0bf2074c6a0839d01c6030c06980cf052202ac479881d1ade22ec4b7829b0a321f8c1df8d7480ab098404c8cf90dfa1034019804105ba0fd498785fd073a0acc02a8d41151235d406e817702f21d943ab8155029604d40fb86b921fd01561598d6f05ba0e740f6930f17b2173c1fa8a8b066a0a5494d92d11a4a35d407983db0212146c2d081a7052e00e43eb86c5049a1d34144828d03be02440cc884d10a2259c44e88ff0fc60c442a287770efa0dec22b88b70455010665c805519f201045ec83df0b9e07e436f839d0265015665c86df0dfa0ac4617823517b207e41ef939f10fa259c444805501864e2499a8d411eb235d211accb90592091420686df0f7a450411a8091073e16541d385090b350ac665c82c9048a1bf420686df0f7a05fc2fe823517b207e42e783df273e192c43e888505ca259c40f839d0fc606643ba81011ff616dc6b790cb1a4908d665c82c9048a10343de914127a2024469283d9046a3efc325429b8f7a146c87e8f5882930e2c0a44103873a0b5c0bb817902aa052c02982d1020607ac09a41d385ba4b4488c859f01e5038e07180af014a01fc0bb4041a28234b49e8804127ae074a130c7fd013108d61ce8149829205da07dc96b12e2213c4308a4901f5072e22e854081f74d049aa40dd87ea037200ec76505e60984228801d0225026604c80fb18e104ce34f88ef10ae0b3a081c0e301a202aa07dc099093e040c6bd86db0b9a00cc07d8d7d05ba072c6a082350c720c746178bd923ea17ec1ce81ed02660504692829b04220ac404880a50d3e02ac4778d6f10ae42aa158c39d05ba038c14580d103d6294c009817685370b741ce8fc91abd04ce31c8c2f084235ec3768703053618c406180d501a235d405592c11ade04cc42d4235839635041ce82b0839738a40e78387185e33e42fd81cb081608d414841ed8d7e07b412042cf833204040bc41038066026407d8d7d07ea040c6a0849f0a120aac9078c2f080e17ec1518cf90dfe072c28088f910c64b040d98d7502721cf43c8854909190ac667c86ff080a142424f82cf185e17ec0658501046b23e443185050365072e06180cb24aa30ba0bdc6ad0419050e8bb92c0820705ec11a40fb9afa32e436f81031af617341f080fb03960ac45ec81f902850ac66a08639185e35ec1588d25065f0e5498f42b18bf6142424f840702fe17343dd86df05ce0ac42b58aad0a321d343a8923b1add0ac61f085cd0f761b7c04890c71ade1d44791895912be258445f8481113a23ac12d8533061d072e0f88c70820735f40818445084232e436f80ef17b207e42e783df02871a7c4778857033204045298c70820735f407dccb919f2091416480fb1a8210140818c2f0c4a49541d48d74820732e40c48cf881f732e467c8e29031230ba04cc03301f6050c04c81030db636ba0a0c39505ba0502081c6db02060b5431c8421188a14240e5831d1aa62fd439787150e4e4e340e1908d211236a4843870300ae145c69b8df30649072e0e78c9682071b6c36a8d1305961c9c0818c971aa60b74158839d188a0cbc5fa81c3211242140e59246865f0b740c2892307e61a44059859f051a067c1dd832e820738a40818c448133026423143179352113420f80d7028e053426080530419073e16a820f1f76073c1c383aa85630e7416740998132458a081c79302d6248c158409985ba0c5c14982490c72200c9c681f1188a354c6d4831d093e14245fa81c3193a216c4278527131e024404c8095020644bc69b431d87e61a440ad84fb0166194430a819e862f0b74401839d1a2609ac16782cb188a16bc37686c90dfe058c21890d8859f0b7492a92711c52386c06980cf028e0c720a0c1cb02810ac61b28bf4828703ec0a1846284d70ac42198366828700cc07d81430de637dc49b82d7073a09ac158d08b0862435a135c2cd1dfd07c61c5879325260b5c5fe820f1f7608e416781d901a207c40134265940205e20a1c0fb1e0e099401980fb10060b2c6e58cd7048a050c622862524aa0ea46d44265806603ec7148f071dfa200c0a1417592c605242d941438312335a07dc0fb261e00cc1358bf7062e114c1fa8401038617ec0a18d55056243dc69c8da50eca0e5413280dd1b55050e16a814301aa04ec0ba8c9888a7311c1e4c9a9083e035c0a3814d08a505d616a814302ea0e1c10783ab81aa034418ec9f9004d0c5e68a83ff05960c5c623831d1aaa1c3428486ff19320b741ce90dd21b2145c1ba86c1028234e218ed30f17ee173c0be838b271244640b080c30bd236ac24f85090dfe0a44810881d0756230428d81b71b490c5e68a930f06ca2fda06ec0dd06390bde1ca911a84d709ac151c4210545098616a8249062d05ee21082d504920fd40a180d5027605d413081f704321c140bd426ba61e00cc1598235055609ac5e28d0b182e14242fd85cf03861274302873d27061e4437c83b909b909ae6e58033059609ac61285090792307c1ba82f718821e442458c06891b))))) (q (q (q (ReplayFast.packedGroup 6 0x3de401a818f042e147c09e883082c309142408f7b073a326205ec0970076109400e81fd017a064c9c482fd029e033c0b0837f034d058638693890186053c0b0841b059a1ff421884271fe6096c1c58bf71a2a36ac69c8da502fa0a6437f85cb0212146c4458f7b21b201e48c980df05ca0934037836a8327025c04c81ec817b3e2404bc425003a0a5404b8e830e2249c43048187084a00742f080bd028e059e1408ff303a2407c3c48e9700e102f621186090bc21f0c41f84a51fe601c40e84097813207f458d80970076109400e85e10f221cf49c183af22b24a14936804c812f109400e85e11cca026404b81fd175647d458d803b084a00747308c1f009a305c1408c3f184a0b9c1ba839d02ce02f43c0817682cf144461a40f18b3213f205ec24507fe039404890ab109a214c24088831ed61cb48d54097884a00742f08e65083a026460b824507fe07f45d58b1b084a00742f082cd183e1e4c91c838b05021be461f80971116098204bcf3d2472213c8558091117230d494285111c85014694287b0807702640fe8e61017a01440f68425003a035c078841f0bc23e2412981b90b5205340a380c5041a399480782cd084a025c9298fdb11921ff44278bf71aaa05f47d782e71b4a064c3b1803a81e34e247c44051817a0264212801d0bc207f40f680511f1239947db817d059a10943fe8d551a72059c1ba80f082cf34540b38d5481e33af427f8ec0812f403c16684350ffa10fa028c2cd1cc23e240a793891faa1c340618fb707fe09143fe817d15da1bfc76f908d20e20c8c06d80f1205e406c049809700a2085a05ec425003a0a54212801d0bc2399404c81fd017a08d43128bab047a372c0be8099059a07f47308c1f184a0b9c1ba84351192213c0c98faf020223a461f423da09602f211ac711163502f6212801d0bc2399404c8425003a178416681fd1cc208d405e82731b963fcc140823d030e18240e8901f24e21e2403881471d2d08f66208c1f047a3092140cff321ee1d8c7f083b1075e46e4371807100721fb434e87ae84e702f40fe8e61013208d4212801d0bc20b3420e8e29182e307c1ff82450f2648e41c5825b0df230fc7d7884d11120986153820306d20ec48ac92850f6d02f60fe8e61013208d4212801d059a2d345ac8b1b07fe3a0c5b18375086a23244278faf017a2e1211ac2cd16122f145d58bc907fe38a492a86ff179e030c9198375111e233204cc1fd046a098404c425fa4fe13541064099884a00742f08e650bf61ff4139825f046a1004212801d03fa39845fb8b931a720a046aa8099018606c442d884f1f5e0aa2140c40102fe0b341738375086a232442783910325026669c81fd01322fda139c235084a00742f082811cca09ca140c5fd200109ce139825f046a1004212801d059a3f6c7c482b1018606c442d884f1f5e1ff4154828085631ff47ed82cd0502026604c82a984b6369204cc4011f5e213464c910b1cd20262140cdab1a72015c6aa4273846a07f47db425f846a07f412f826183863eda12fc23513763f5212dc38b1fe60aea126c5e10dc6440c3ea8455050108d6212801d03fa093411a938d038610041668bc501962f143c8873d1fe615249c186f90bf60ebc919848d112204e453c4235849a4e341268401084a00742f082cd03fa398412f82b11cca08d49c18261075e10d487b88c9224209ca0c9c89b109e06540c9830b061a164c133825b05fd097e825824d884a00740fe824d03862fc412f8bcf05520a545e242a988020b3414dc0cb0dfe4b049d5923284bf0a540fe81c317e217dc21281a912ba10041668bc5083a17843c9923907161be406592331122218414d81b2849b109400e85e103fa398412f8e65084a0074126829504c109361668401084a007421a88c7052a093212fc1e5084a007414a8401084a00740fe82a906e6097c09c87931e7a08d47fd85e904e606bc42d884f1f5e0ac64dd8bc484bf0dcc20e85e10f26097a154c41d0802109400e85e1059a07f47308435118e442c3c98f3d03f217a41c581af053704e412fcfe704bd0a5e4dd8c56852b10847f9828f00fa0ec414a807b04a200e214ac75723710a3e3248705055d09864dd9194849b442c1308c9d049909ce4dd8d0a84c326ec687425f883a1e4c72b8a232472097c8ac424d937633aa11ac9bb19c107f61fb842506be00720fcc9bb169907de21284ad003907be3fe8cd883db1ff462341df84e64cd20e9c3c105e2278a0d3c11302e104ce20d84f6803b00746b480ef1006367202ac2d5049201544e540ef803a35a401980ef187604cc6cf41a185ba27e2099c2ab199a367c166863924aa49c47148d07018604e46e58d4f048a1bfc154888d1152074480f87750f1e233c8cb84eb1a6503be00e8d691b3e06a400e8d69006603bc987800517d60f5415182b31a0e36542e5821f10b6213c7d78197032a34cc0488101060e321a077c1a9003a00cc6668133084211140d080ef000906862228d4f084235a416683d301de4e340d08bea8267007466681a91ad200cc68381331a9e069c00291411a5a4f4488b93f7012204042798d328267007468381a909e2001409941a7803a04cc68341a19b32015c64e8d3310b639946f9884f0b3e16f49f2819500f604040f78c86826726ec666409985ae120a00ec0990fbe0074231410385aa) (ReplayFast.packedGroup 6 0x21843c98389240507e6617840b048a00846bd86dd02fe2f642e881f7111606ea0fbc3dd0f76256c4c341bb81960a6209ec38b06d60ec41af40ff804236c40108463058a03fc16e82d7027a49c480f81d11d0604e437c87751b96200c66b8d131aa6091446788ab111e38f209ec0ff05ae0b740108463003a0b144018cd7188a344c200813d1aa60e2420e8f3d0f2648e42f486f90d9a032c0e1829917ea22441af88610762480a09ec401004226ec0e18bf506be0ebc9c1829b1b5103fe0108936803b008400e80ff05c23a7464b40ff803a03be010846281c7003c005816c803b038c170801c81c7038c07781ed0142008400e82df1bee1bcc6278c870a1240fc04d9225176d038e07f80ef03da49c40dd813d046e038a0f6c0df24a9038e0e88021236e038a0ddd2710846061c3e2843724aa074480f81938116496a09ec0ef0c12094c17140ff85be0072077c01d05be0b641708c4f190e301c0c48c5681c7126c91840bd8f221eda058c5491c221dca006c00d2895028606d9254804300841ab802100664cb4077408385be09da02cd33505de0ae2022c07f0b42167c0de81bb0772034c15c80a101fd00960658c568043008402281f3008a00840128059008a00841cd804500424b2c0108955004a01141f5808309ae47349df83fb189e315c85e87bd058a09146038c5f016205fc06583d9064502c662f82e718d1020e0108955004a326202ec38f07d63e0c3b28392808b10bc010403b880e0a6a012c973004307dc0f6801d007634940108025004200ec0f6801d010601746be80b10df630bc9f0804d073a01140bb8179024602f40688012817b0e740bc8115041a097c0628997238d01161ce82d71a4a350417385fd27c22f646b780e31aea05dc0bc81390296055409a80c5008a083412082390d7e1ae41018353225209443ba80390eae1eca058d3e10162013202ec021052a0072010c03b1a4a32e40f6801d27c22f641ef817d19f20b24122805d027a35f43de840d0dfa02f46a082e71186008205ec40d0f7a4e240a7841b018602f202ec03b197233e412282c91a4a00749f08bd907be05f4617840b032635f43de86fd00ba350417380cb0645017601d8cf9032635f437e8c2f0f7a102c65c8245059207b400e93e117b20f7c0be808300ba032c4488579064621843ba82e5099a0e2c09c836d06d60ebc03e82150099064e01d8cf9185e102c65c82450592349400e93e117b20f7c0be81931a820b9c2fd829b0dfe032c6ba9233064622442cc886111da140c0d9847502721e442c04193a09600ec67c8c2f081632e416481ed1aea17dc37f80cb2466224443081b302720e2c0bb416787be4ada07dc3df0dbe026c1488913273d03de16493ba810700ec07d80831972135c5a0808381f6020c2d280831e9a00ec0418f2d02ce2f62041c0fb01ee135c07d80f7007600746928083004b035c31c802504a626a42268d7d1aea17a409c814d028e35043bf80c505ce102437d87e3041a25b4929913c810700ec00e93e117b205f41ec80fb19f20b24122813d1afa1ef437d840d0e1a4234171839d01063504173878500430c8c0108d7481074e240a79341010503de07d81870f8607b41f5841501ee09bc2f093a3239a0d448ae93bd087a46bc3ec870d0f52064c29d88cb04424dea0c9cb930df6143c8514083881a1ef420d80c3019e15e4191877505ca0dac04190532126011417d907e831f106c11440fb807603ec65c818f20be313a07dc18f007603ec9e88193185e2eac8838c1702ca3d3461d419381f6063c0c9910703ed064e0c780fb0076064c0fb80599f060ee402c41f79e9a00720c9d05f032503ee01d80fb185e25cc60340fb831e07dc0f9803b18e200ec00e93e117b20a546be8d25073a0b5c0588d4103f20ebc1d981fd10ce3fcc07d82011ade01143b1855283fb0ecc1d782e705ae0e7414a8d7d081e4f845ec824104721ae410180fb1ade3fec7f087750dc60c6c6ba813f1d12327207dc2e70bfa103c7d785cb109a03ec88581af1eca030c16086f90fc61dd419f8f9f0f6507e600e82d7073a01f40d3c213034d02c616b839d0bc2083c9fe92d104721afc4338201016207e412886c90d9e13920fcc539007107de01d819312e60a5a0f7c5111921063e5a0818f1635019e16c8066831f063c7a68032831f07b40c784130a51063e0fb818f16b22d8c9508b4c831f063c0f741f7a3a207b20f7c9bb1a2907b601d8b70834f1ae411f4193937633e20c7cb4101ee2c6c14a81f882cf01d46b4416183a2407c3c482ad05023a5a05ec38b064615e41728968807700ec0f7803b017a07dc14a8ccc817b00ec0f7803b168202f401d81f7199a04f63129271028e18240c385e102cd02f601d80bd195e328c16581fd03ee33347308425182219147a68ca907fe148a05ec03b03ee33340fe81ef168207942128e290c8a304465180bd0502334205ecca902d22efa04bc4a5107d00ee212801d012e00ec0c980d713523e240a68147018a08343fe8c988133219c9d984e48077025c01d8099084a00742f081fd1cc202f480781ed1f121c343fe8e6517ee34546aa8d3905ce32643fe843102fa1bfc0b0887d048a2bb47f985e1059a0e748128f7b10860c8c06180c9018e4cd46d5813d0daa1c9c8ac87d521ce0ecc3ab86b9264600e209ec2452356)) (q (ReplayFast.packedGroup 6 0x3cb47a6880716062dac0b28b38818304fc0608b6102ca2cda027c0dd009e0164022811d028207140a982df09622c1c98781da82a704740e2815300ba09da0a9cb3f160e45440c48b7c82830164022804f01ba054c0a082df0961076e4008b8c8283050416f902903b5050608e81630281054e02c804f01ba054c154827727a21fec15681e319a90ab63fd816527922fca154cb3f0ff605944008b8f160e0c845c64153809e03740a982771e9a1fec2148d9a84ef4ae420b81da82a7013c06e814110021fec0f18dac82833d345be411d8ff6078c62140dd809e01140a98277095a02241c6811d0282071414f80dd02e1050606e814084ef013c0a984ad01120e3402c933301ba047495c841702e220043fd816519b5037625680dd0111054e027815304ee0ab40e2838d2572110420b82b105520b7c02e42b1a58e3d340b842ad84ee054c0278059071a4ae4220841705be0ab402e82a8855b3d343fd92b9082e0e3422082df100226ec66d42a98ff611ca0b8c8010941047608e8963014602b405c817084ef013c044829f04df3d341894153809e01140a940dd871a1d9406e805c82a70a7c1bb8f4d02830a7c18a406383922ea2027c059008a201c02784db185a3cb47a68bd7076e07140b1404f900e018c0448141009e0ce40a98162809f02241ca87fb100e1d941c0839727ee32f4224804f17b905061ca811701f21d941cb40639002201c30682371e9a1e4439e811700c62f6c0e28b73072a1edc34e9197137632ec0a0893682a7054c10bc1c509cd081e2688d58821f0b2c1648c0c80b30164087880719ba0e6c40087fb19c62554672413788b200b42a04059821e011402c8217026e081a10bc20706320172103c2070f76170c10b81c7038a2f042dc89630d224b1c0a98cf50122327c6798cf70a361b8430f856a842f081c4028c1280b3043c02c821704ee1fec13783191a2d09be13782778f9611ea137c26f00bb25cc02e426f8ff6345a10bc1e300b3200408782a900b105d63b28e65098a13ac907859f07721b9412b80710f621a743f5405980b21dc413b4059821e011402c826f04ee201c1f887650fb217841ca8c9f178233cc3fd89d919fa21340f2839722164b7a02cc10f008a4f449638c1919f60164684840102a63444995821702ea33b409f8490855309dc1f683950eca1f5c90786e5100e1fec67e80710f6509de4038cfa84df201c6094207840e071c0e28cfb27a22f02103cc13183207249e88b9a821f2d1c087838f10021fec5a7895516a104de0f1847a821f201c5a440598b8616fc6864045900e043c09b826f008a4f7c13b4045836a01643068207008909de26b847a84df337426b880119c5081e7a6844a821f201c306810f04de04dc3129255019e0aa413b808da4e2051c30484231d7649543e28187040e1db41cd84d7238a02ac04685e71d5909de92a80c31c5218946918d191a3e17ac20286ff141223e4449829904ee329214cc2c905310aa6137813724e2051c312810f02c20aa44b9880118c10586304818702c10aa60878297900e09ca13cc5b5202e0cca09bc26f021e09e409b8089069e09fa09bc26f04f2182409b810f04ff20045ad4279821e201c5aa4277855609ce4008d2684df043c13782730ff6200426b8d3a84e7043c12f426f821e201c11a425f8ff62d7211ac7fb1a51043e11a825f021d098601192590fe5097e92a80cf0846182475d825b82264bda087c235100e043c1f6927124aa033c21186091d76061c38884ed13de21dc7208dba821f078c087862c847b40842cc8322846b201c11a85ad047908fe4008c92847b1fec1de87651ac64d1c63a42398b0e356a11bc3bd0bc2088211ac5a5097905862f08160845f0fe40c9422997f628ea054d343124608bc08885a30151011617b8045030e1f14304925524e2051c086901f0bce15240468eac844339941de42178ffe201468b410d87e2108c3b284c50219043e1f88765021b1f5c80f8f45021900f6087803c842b144406982b9018a09e2022d11f12c602b4051804480b30164090821382a205ca107c58711e908062c3862083ef05348dd41d9841e0e243c9879d03b201ec35f823e83773a0c2314193830e1f14211901f03a249540c9927081430b9c2029193114d026620592ae812f0ed415f408b8bb609fa012d23701310076045802105c2325c045801d05c23a7200ec08b05c2317c00e802503da008404582df05b2407c0fc80a103a20ab425284e30b7a0b8492a80c322a20b1404b8c97189e407c37c8bb702fa3a0c0fb840518d1009604582e105b200748a882df058a00840128f9b217a47d45db8ea3192e3bb42e887f519b2311c06581f6804b022c16c82df058a00946548ce1183e102c06585fb03760a7c4488d3510c20a6c0d98d1b0272133a012c08b05c2008464b82c501160b7c00e915105c2025c5db85d123ea0b6437f8c07189e009420581f683f3465c31f913e83ef1b74122923301ff07dc445409781160b8416c8c56811703fc04582dd18e1022e0fc801d0042061c23184bb203e07443e284230c1249c4741878f06c2495406b808b079a0fe42f1870b0356025a0fcc02103f20b7449b41f981fe007469281f9004207f616b893683f332e40108463185e0b141718cf903f20d7c1d883af270635d42fb840b0376032c14d88911a82) (q (ReplayFast.packedGroup 6 0x32740c8409d85da2f02024c2f9045d00c606a80310642123c06a911727ee19ec0189151261e1bc432885e52396453c19087c3030a156430693990092044429582d2810f1fec63140418ff6302a018c031097a03549f080d508da0104987815f010d00c606a930f00824f849cc93d102be021c25b93f7222e1d5c0188d2d022245043e185590a56027408080910daa1d34306860b100e01141ec8127260a161c28d85430ff624049b08cfc810f34b408091172282021c04886d527ee1d341fb87c3030a3d241a48209079a0fec403930503fa09646798cb304fa34fa12cc259019628ec17a88e5027e222414c8caa83fb4c1461481fd1855096667a81fd9476161c28d917e83470cac7d18c9c8317062c65d40d581aa0c4c06a8141082e457c170814390022cca06ac0d5077a04f682f840281ab201c06a835f075e45440d5811d017e01041bc880119f6102c06582c905320a6c4488d4310c21e4c04c813902790356398832f0c1a0bcc403833904e6054c0d1811d02fe146c2c385c1008217ac24f80d5124602cc1f9859f033e3cf408081fd19f6350c0658143037d07f63dd875125e9068e93881d1203e495409c87750df2030c13c41179002350a06ac80119f6062465d40bb8176242c40e83331ab102ee2da8d5a8083068c02093e1222e4fdc33d83f708421f140c28f2d133e0a8c3ab87a1256a4dc491c93b91a5900be02a93e127a200ba020c80709be01040a0408581aa118425280852715010626f860d008202d405d861b022204b410689368083137c30681fd0346137c02a8041022e1834197827304b2054c179c11f14a624da12cc51b0b0e142c37992d9067217ac400825903b2244212cc49f02fe32ec6a183d90dbe101c1738fd721be15ac12c88da8347137c1de911727ee0fdc2f287c30082137c0c285590c1a12f40d1875702be34b4018811105e508de11b82348083137c02086390979041e28881068653020418e81c515fd0c9e57f81c916a90c76040804516210c6e05b820b8a22118410580d509c212543ac803082d71e4c45c816b0d6e03ca055c05f0156119498d833a86330c9c67e84051a8905d605c854681a70e540ba408b8f8a18142908a1702960554069808a85f71adc17d41378b8e04da18bc4192721095e12b80f2862305048de41d985ae0762177c40105dd037605780dc81070f9c04141818f1612e2040c2f90101013e17c804e807f060401f415d8cde0572185c10300890c1e1f580111fe6110c37186b707a1098e183903904c640d2183d0c90912437a182c5f1038a4ddc53e42ff873605e4962817701ea05b217dc47d09310bd651d93cb0131010e08f8a3d2182010c05180b902e50a3e95a873c805f17941fb87d90ec21d5c3e28185088a108414787a1005e34b2179c52b22dd0bc636e8da085df103c2058cfc85db01647d78cf485a303d409a418b937633ea069c18b01a50b3e5d08c0d1852059460942c5a19638d40b34119823232d47d78ca48233276408c8d650212347a15fcba121560ab215ac2b5183607145e3406380c607140e38bd6856b071c0e48b9c8323116c69f40d38bb616ec253808a8097048c2348552804b49c492a80cf00fe108c3048ebb00be051c31c80d3032202ac15a808b073a176c06284690b62009402542b5a4e2051c2118e2924aa1f140c3808d04260fe415a901e8427407c6dd86c91fc1034e99a80d3019e017c10941f79a7e135c6a840f78b8a05f46b6809b0dbe14340b380f7110a166478941ef99e6026c9d0414f8716053a0ebcd6d01361b7c34f41d58ec607bc2308511092a1b9c0eb40cd84a626a405385a9029a051c0454049882a0fa402493f504760ae40fb404184a626a406b859f0b5605340a380cd03aa0104013414f829e05da15ac549056908f62f68d45197a142c17386ff0592091411e42bb828e0582158cc2103922e7a154c2a918650ab65d381c918550aa60e48bac850f0ed4369406380c630b213ec2c9053509de6bb813f1a8509be1ac8cce83bb32d42c38cb682270e541f887c302260772130c42d196d093e35f8c54844b359c2c38d6482270bb476b8113031612ba0e9c3051ad9039e21084c480cf1f142108e3707da0b5405b8067078e04ba033c3ed04920b5405b80a701ba0a341438067004d03464038b6b1672051458140a7849e034425380a7011d035628891ce80cf03540e9403d8112019c06b841f097a00f40e0901f1d0607446f9807b01ce27bc035862302820b5c0f68e6509d641f424b8b2881cf022420f8141097a0fc42758e830382407c0e88df300f6039c33f89ef23ae0ca208cc3df0b8a0652073c3c105da046206ec2d504920fb4a0b406b80d60982040c0450102037407381c503c6089417a405d871e4ccc02e422581ba078c796831281cf078c91440dd82823cb43a04081809e016402280dd04ee0c4c914826f010103063fd8b6681034e8c2758f2d0eca0e3c1f28f8308820ee420893251eea0eb413e93ef01024dbc060906d044a405483180e720cd09de0f180dc8483200458e40dd81ba0502085c6c10481037606e804f0bd615640228f2d097a0d5c3b7877109d639943b2817503ca2fa437285a10b3e142c5ef80711bfe1fac082810b0c42249c8858807162a32745af40dd81ba05020a9c8011ae10506403862c823b201c08b40dd80b2) (ReplayFast.packedGroup 6 0x14011803a80a3121c58e4045800a008c2ac834f007725cc0a14023800a00c482f88010ff6008c01d808309460e0c1d883eb026611ec6248cdb001226ea01dc023000a00c42ac803b008a04f49d1805d05fd00ee002802320be00c42ac82f90076100c9d182fe8077417c26b84028047001420b93bf20be20040118c59082e4b2c16f93bf1002417c018803b18a226ec604403b90022ee40e28c088047001420b93bf20be20042ac860d03a2407c92a92712512033c0a3808d042a31fa004c171038a0c52002c005100e1fec5ba80310046001400488071606014401d92390df22d24064835709f22daa064cb390a961b3458a403b8ab218345a4803b0566124c0788b1480772d7c59c854b00762c52028c031004600140048559055607443c7901f100e020430680d10426465c2f08493026214743ea87a720ba1c9c82d4009800a008c018860d12ba201c25e8b4905563a0c0e8901f24aa49c41098b390a962d7c3ba86f9018604e45b6840502bd0016403800500461fec0048cfd00a203e404ec163137611241ab84b680a31fec00480050062011417c80510a160e2c0db802480a30114004833105ce0c643fd803117ba0f6c17c8cfd000a008c2858025056612dc05580f6804b2f742e285eb024e083c1a04009800a008c01885eb001238a41c587931ff60d8c028802506ae0324071402587161e4c7fd802506c607942f5850b013a05ac11c80d2813b17ac06488f5023100961b185eb0a162f5404e8200801300140118031001217142ac802501f6177414082b30ec63f8487b82cf04ba0ebc1e791970fe216a42a88101032a2134429910b11d609844dd81ee81f717142ac805101e2161c0648cf502c60d5c11240f18b8a17ac071c50b01a7027431040c98ab2161c0ee89bb19e901462f5850b1856161c3108929109e0dbc7a680d3059d00962e285eb0ab2074480f925524e20aac08682130eea1be40618139028e05842858119109a05644788a09044900260188bc1000a008c0048ba102c626ec2778357177900262858bc10556084c012858717a90016403861f0c3a008c01880050ff6002403c8f3d247201442cf80f30d3a22e2028c051012b2f040e28c1280f30aa40e28bdc80a3113c164838b0bd6107479e8793247207942cf8ffb0df20ad41ec8079038a0ab428d810900a21d3450f88fb1202240c444894110ae20841d082bf061e099c39d86b31171014602887d480f30b241228ba102fe102c065819d2042222c448859923262184024c2e51c8a0262013c189174100260a78005804600c42f5860d001206a40e28bc1179604fc0138357000a00ae0df91770131009e0e28bcb1782102c0d4827d089d002630f86170c3a008c018860d009203e45d089dd0562304c01380d306ae0acc15a8005055a0f6c1738109001204e48fb804c80131bfc28d849f080a05f42f5855900f20324063800911e6241c27e85b508ee1dec0158e9f1cde00fe07182d08057127c46d88bf007e091c47d81ca801305f44278183117606646f5802b00124c8203cc51b093e05f41118a0908f211dc479884f00f2060c45d81990a821efc3e0809508b9009e5d0810f089e05f437f80bb174a0a047a682ad056a009c23a81e10a22126c36088de804f0b9c28d8245080a17ac013827525ae0d1c153888b1122464c47680f08177026c0b386df0451012630f861d004600c42ac87fb00922f0467e81d1203e495493882ab0eea1be40618139028e327c781816111ca07ba024c7fb008a187c30b861d004600c4024835705560acc224831906622f7409382e70212146c1ed817d153217ac38686ff093e409c7ee88db117e22ec12388fb11e6150450f8137066613f422b874f019211dc102822a80931fec022861f0c2e18740118031004a0c6419884b717ba0b9c1ef82c902fa03dc2f0870d0dfe08f40248d73015707546b14049818605f412283df05ce17ac28d8109009213d47ee88da8093146c12282e70bd6009c13a92d702720d1c19f81b9054e0ebc44587d9113626da013c9071216464c40e80f0804b011417c81870f861f2c2f585590c1a18240e8901f24aa49c401281931b761e2406181470d9e14ac0b085bb0fa6009c5e581f701f632aa013d01f1b761b24938813924aa030c37c81d10eea011417c81930bd61014173811101760d2c9a3837302f20b8c1328c4b0336098a011c141100e20043068023037604740c58049006207f42e285eb0ab233ec85b850b02c6442c19c89270c424df418d93268047201c40080270316008c08e80490ab24c9c67d937d0636058c19c40278046047408b813f006207f42e28407031613a2011c18b0c1a118c2ac860903a2495493884231d76008c0678139028e009c0d0880710024c9c055937c8343030c3068463203e1be40e88775006207f42e2850b02b1062e024803103fa183423185eb0c3a187c0e281c9023a38a4185860903a2407c92a92711c36108c75d87750df2030c0678139028e009c08888011a8633ec173840506960dcc0d08936809300c43068463009204740e38801100e062a104c80706f1045e403811683fb201c27341c7838e085a0c8d2cf0a6e2e220c2d2cf165905662f5815882bf16d41639232822322ac456881d121a3c0204ec9271252442c42790b701390126024804481ab249c494910b109e)))) (q (q (ReplayFast.packedGroup 6 0x64012c15123ee1fec63a40238032112401780310bca4fdc88b892327ea4504696874d0daa12dc04880a302020f6405c814902ee0cc41b9848480330be401780310c1a4e343889383075e43dc00c8089004a4f841b18b030a3a4d54426910b162a42dc5a44019805e4e0c1d7879100621cf400c807d08861a9c34e87b71c0e0e746354019805e00c40268155029604e49c183af21ee0fec388938d05f2001401e80450046014c2858027005200646b28305185100a6609830519e900660269383075e43dc1dd87910c0a1c4418485ed02721cf437c87910c0a412c17c89dd06de3084615849f109a2144173810911e20a4427e80c300b6031c23a91ff0af6023c28c85a1017220c4079802900321a1c23540278bda13bc0158bc08047013409c9383075e43dc1fd8711271a17b41678027004606ba026d383077206041d787910e7a123419687610fb1009e2778bc1004e2ef2022c031005e00f49c183af21ee4c141dc818107761e44302871120961cf49c6861d0c2202545d28045241e123409c814b02aa014c015817d07b607146108c2b093e0b9c084804d04ae4a1408287b70f5e50fc1b9816f0e9a14641868e6f2361013614682dd17fd00ae0158ba0808b1c4401e8ba5271a02542278027038a013201ec5e512460a3a017c807000a07ec018802f06ae32dc5b7829519ee0b2437f93e1008a1b3401e8c2c808b0a54031803d857649c2017c00503f600c41db8b6f005e2f5c01e8cf7054618e465b806300e900f65eb803d017632da01ec2ab185a018c0b1402f9e9200bc2f28923185a33dc0c48cb680630014306846303ce4e34018804f052d00c6403814100621834231800503ce4e342259383075e12ec08e808b02a60d7c0fe81c702d100c63068463000a079c9c6844b09760be408e873d0df20ce401881c708e100c600281e702821834231873d271a010c499839d01620e5a012c35f12b9008e8fc81188013141c23883a31782213417640058046001401282d908260c7c00491af00b900260048005004a00ec16c92cb0826008c018803d27460c4a01ec7fb161a0c4c1f5919d08760dcc0608191163d002600280250076008c01891af001100ee20982d912e643c422083b3070a1302012c023000a00c42f583bd100e1fec5ee85c5004a08dc69484bd089208843b881130a1a167c09383310b0e00ec31089271252442c4278c9d03a6040c619403b84a601e2012c023097a008c1de802521ee0ecc1d78fe10ec60acc2ee88070ff6001401d80ab0062008c40387fb00f212dc5ee80750891009601184bd0062008c40387fb024e0be401e850b004900f6018802317ba001403c89a90206035c0a68147096e00f4062820d18e900f62e2844903ae4064865403b889a035c12989a9019a16a40a6900304ba4d1c8ba82c2804700ec002842105b20c7c9658023235e09fa01dc023000a00c401e803b02820a541518771064e034201dc03d100e008c00280310c7200ec13982b5178e0a541518d1f00ea329201ec80700460014018860d008a050414a82a301a22d5401e895c808b00c44038363004600142f585590c72011414a82a3088a142c02880810106035431081dd00ea0892041cc2900ea3032040c3630bd62e845ea80d504010146151829504620ad2022c80706c6200421085eb0ab204741399327038e37cc1ca850b0c42249c88592e524721e4c381807b1bca0c949be403b88421c1c72d8df30ace1a1425f4023800a01148d780050076008c0ec81428047001402286390062008c01d880100a20b644cf80810482020c5b283db0b8a327442d884f032e02440428b7881072d949678b868103200402883db0b8a267c17c842116ca09045c092cf193a01d45c3885b1686213c12490b305b6065c6ee809100ee04aa022c03b000a00c43068141052a0a8c068863912b900ee00281f3000a18e401185c5006217ac403803b052a1114151850b009a071406a86210b0e02043b18fe1008a1dd40418d3f00ea32aa041c2e7193a3e9c42d8373109e3f9410386c1189601d463640819aca01d465a404d87b617143068c29181a1b7c03a809b0d3e23bc42b81990202294c026403b9002201c0028639004617142f58559023a0714285803b044e35c499383c48077201c002850b004618e408e81c510020f6c2e285eb0ab2183408b92e504ee4b3c203885b10be21740948153109e2074454819726fa0244105833900ea127c10482d501021dd42af803a81030b9c1a5834d06e6080c7e48936808b0a8c14a82a126e100ee38993708047001401888071002008c58191af1615008e00281f3100e001431c803103fa11142ac802317aa43dc5d7899714a647dc08a816c804718e45d08445179604fc20382a3177a0a545e986df0b8217ac5d7839d004616d43ba914517a1008e5d08907121e239c43193f102f5001602280230102097c002803b07d6473401880050046011401d87fb161a4e8c0608b89010611fc9678b1e810710541a88b3480bb20043fd8d3a808b011400291d1008a00140118e83006244c4400805104822d0c4dd8b4e808b008c040804516a601140028023010200c402e93a315fe17141948059080a020418e8b57027e161c274405d808a008c040827e808b001420b803b06a2008c0228b25000a008c01893a315fa21ec0c28b0e8077) (q (ReplayFast.packedGroup 6 0x18c06381c301f504461d88eb4800b001485e401d800a0072010c005004100ce0028032821f00148fa410d800a37da084c005168104160028ca28207001468940ff800a367207dc00517e903e60028d4881ef00146a040f3800a354a078c0051add03be0028da281c700146ba40d7800a36a206ac0050399034e0028c3481a3001461740cd800a2dc2064c0051515031e0028d7a818b00146b440c1800a357a05dc00516b102e60028d248157001469b40a7800a2c2204ec005172102560028cd6811b001465c408b800a2cc2044c00518ad021e0028c68810b001464b4083800a2f62040c00517ed01f60028be280f3001464c4077800a31f2038c005178901be0028cf880c70014622405f800a363a02ec0051b5d016e0028cd880b300146c84057800a3602029c0051a0101463fe8d5a809f09248a69132809b358400282831af5012e025842106a9012e14e93e6808f146c022c49f1626282201ec005003200e46178d2517b233e401e8045000a32e4122840b004235ec2e8817d01960b2436e80ff053101160028cf91aea30bc2fb801d019601146a092c110be20740df8046808b00140108d7b0ba205f400e8005008a011e6b480b7003e357a022c0050f2633e4065840b0bee00846bd87bb093e1b6c14888f311f231c445d886325a206cc1a48569000d00fe0028c70807b001400c8021238100e60028021007218e42314039800a006400e8031084649c492a86091d76051c15c803900a6407c6dd86c9051607ac6384039800a00841174031800a03ba00cc005004a00840188039100634dc6d48bf5188a070c01e802b1aa647ec96780570eea368c1658d13192e4dc41ce8018807b0014010803d007e00140108d37000a070c0108163043e367442d80b7109e3ebc6d1820b1b1d00f60028021007a00fe68981f1192d00f6002802119ae070c4dd4039800a00c43e28025003a00840c386391c52108c93892550c123aec09c81470186200c69b8da91a26354c2f981d1203e36ec3ba83610da2233c1e688ab07f22074029829101d636742888d8e8063001401280ee805f200c6c14025805e0094315851526da174c2d389210dd61f14018907b084649c40e8901f1b76051c3a486d1079a0fe401c880318fd00c63158515007a4b0c018803f1006324a01fc1c3100634bc9678d4a8063200c646402f804a2484315851526fd00960118025143618ac289851523e61ff40f080751b090096011802f0ffa00944018d3b189241ec4d98d171b420b1479b8da6804b008c01787fd197e200c0e182cd04aa368437986df02ca422c4a882d71a2d008e011862b0a2a4f62011c031004a18ac28a87fd1992175c31585150a26189c2d4803f1436483c079804505aa008c01e8c0b038634c46c392cf1a99008e324838b00461e5c10c869d062d011628a8c390a2a144c0e180419a0a058c6c240258ffa00944018cda804b00c43fe80250072200c64d4039a0f600540a78a5305ba47dc1ce8039028e04d44fc8f0521fd0096012804105aa200c62481c3008a355c1ba80570e5e1c8c4a8839d034e42448ba9092808b073c64d40419006312468b81c302c632fc6d0403f8ec6400c7f0403d94a600fc8fb4039802a294c16e91f701ea048c02984ca806318ac28a91f2805f200c3fe8bf88057001488a402992de3d62013c17f07ba1eec1738f1f258100964018d3a80470e2c03787b680331c0c03b82850f6500463db87b90d0601c2004c99f050e0aba002c00912e6002401284410012004400c800500450096004801100320e3c043402385b2013c0434011801200948d78023004e0224008801900520c1c594402984361c342238b28804f002401293a3004600641cd93bf09ae0fec013802b00220c1c3ca87b70d42160409c804100520c1463c402b805600240118025004e0e6c9df83fb09ae0064233804125e200a42a381790272040421581ae805700240118025004e135c00c8041038a00a63fd8bba804f4fd48a080a302e9009600c840280470024002801912e609b200cc009000a0a7c20b80230032008c004829f000a076a011c009082e0a7c002905f277e08fa00cc351165d002640380090062006411a8f2d060200bc11b84bd070212dc22480250289002600c802f006200149c6804f27060ebc87b8d210b7e1c4460d85f10e7a1be49c680590f2218145aa804d0296055411d82b5001226ec68f83571949006600c84bd003200c401193e1060217142f0802f0bda009401380f9005200f409381091f5e2134428910b11e223fc28580450056144401c82510dc6093437c87d50b2e13f423a85810f4e126a01ec0a71fe61d8c7f090f711d2075402586e300be02e402389970b0224bc3d740399fe6011c2c0847d00fa00e41d88180805302740da4025805e071401280f88047006401880290566049c90783f500460c04224802f0a0e17b401e84d905aa092407c8ed3038a29f4426910b11e200ac17d80f30b42167c2d1849f008a0cb42be804708ea1b941b884fc808b04e40ab81af080e0cc201ec0190bda00c401482b3024e008c1808449004e03e453e884d11e206fc0da40298032008c1808449005e12dc01484d901f207140a24029803212dc01184490602009c01480f880571fec6b14029838a276442988eb109a442c17785ed0362032c0f74027805e) (ReplayFast.packedGroup 6 0x180403481c1009e02449b585cd10062e8436d8509000615ac28c85bb0ba62f5428d938d17ad00ee01180dd0f8a108471b812d0492002c073806707da0f2c02780910076016c24f805d009617441e1885311d606b4261405d804603743e284211c6e04b4124800b057a039c03383ed008a005c03481c1149e03a202dc03b0046009406e87c5084238dc096824900160af4073806707da011400b8211100631b201dc0dd0f8a108471b812d0492002c15e80e700ce0fb402280170422322401d80e70046009402681c30842002c06e87c51c6e04b403383ed0796013c04885cf0a4e214c47580e700461084124800b01ba1f1471b812d00ce0fb41e5804f0122012c34f403b81ba1f142108e37025a092400582bd01ce019c1f68045002e01a40e0821100763022025c6d5051207d4025403b8046009403383ed01ce002c21080dd0f8a38dc0968249057a011400b80690382200c1418c26804703743e284211c6e04b4124800b057a039c03383ed008a005c03481c1004608441e5804f01221c0c0ad82030df201b4042803b1006034201dc10f1bde00ec40180c480771eec2fd86db0a12127c001869f269a200c09788e5271a03dc17288f1114a038c20384fd027e15941a640178276005a018c3d707c20232017c42100f6025a016c10d0de609aa012c2d9259600ba011c419269100560108015004a008c02e80150199009600a80210976016c01d8015004a200c06681ab0079009601080310de6043400e801500b600a40d48033007a422c811818d01aa2194413846308461824714802524e201ac75d894d20b2436c866802d00c201ca018c01500620174040901f00e200841fe805b232d020600a805b01020fb400a84230016061c01f84b51c82016c6dd4081819a02a4312803c80e302dc005801f00250176401803a80b718e400a80308077005401080c700761ff402e403b8042027400a8021004a294c0424015802a169400e40158042005422083990109005604f805b002a001401d87f5010e020202dc0150fea12cc02d401583c60074259835d002a042431c800500420224081808700e102260f180890026008400280fb24aa030c07984050532222c43f816701fe14440be86ff0592095431c8e1b24e218243e28187003a02ac17391931e123d540fc82151e9e03ac6ea80fd0db209c413d8f38811318e40028087002a029a043c7f512e601e42d2801d08820dcc4b9817d0f7649c405181d102721dd404480a1010d028e0f180150175027e2698385003a1102007c5ff0459002e005800e811f00840478062803731dc00d81631801026e00981e0812b037c28a84c88017002c017ccbf0065002e00782830015008e1ca8179004a118a007c2df05ba02ba005c2dd05be002c057400d8bae440487280188017004c00582d505be0784007800d004633c40b18d588047008c49087fd0081008e011802e801b144c05b8a63012a0394006938e8047200c0b18d02801f4c0c613400b8016049400e85d305ba0b7c9b6800f272a01343fa8c74801f095416f800b024a047c00e85d326da4e9c011400b80160384315800e8017002c16a800f013e14540bc8173247e03941c58780801f0bdc00e400b814a026c007800b014605e40b9801307164e9c0b640a58ba6028a04dc09b01474bdc00e409b8c4e16a42a8854f0d0232fc23740958baa3e3c862408f81fe058c08140458496029404784a9087100a6014808d0596041201cc0c70596040a014c2c9059a01ba00ac4230029009692a80cf06061894090811b0071005695c801d2595004e05686030052004c01292550186005437f80950c4a286c6ae8d610be61eec04d933917a205f42e8939d1ab2011428d90771ab5026e05680250026005404a86251aba17cc014922b1a7a101437f9255018632c404d9233112223b450489b31ab10256056801316d2005601280ad002a4e740194025814602b200ac0ad012a02b400980a3002a4eb492a8025019e096a056c02100be200c060807792e601da051c0130146358c50d91828147286c9e9409b85960b246584013814641ec3018013239225fc6dd89b30d4a190414185a512e641dc05886c300660e6c3dc4013850641ec38688e10146001401489b30966004c056809b0fea360a056c7f517c9026e37e86f301361fd4663409b8dbe026a009c6f300261bfc6648be71b0a026e164809b21c6036c8224029805226cc01940a3882a2384301915d01be08b204fc6030ded02560ef85a10fc100a604a907b00520a0c6824029936600a483d828319fd00a6915907b00521fd450d8cec805341ec37d85f90ffa027c47088471436030c50487f5103a00a4688409f8c061fd431385d70099025650d907b050618ac68181ed2596200c678407f80420252032c1e30039006e62985150111004e13786df05e1001600280d900ca00748c8400587d20014088809f034a167c77980df2521001600281152375001600980a3015a006c8a880d900fe045477992550b3e472c07a8f31000a03848c84005804203a416c870d000a0434379853c822b004c06d9190802710541f4819f034a167c77981bd019e004c08d89ee813f03641f482fd0222067c0d2859f1de6033c04f801d01d504461f480ad01460adc0c740af804224da00bc3ed079a212c00b80af0221035e40180d68227))) (q (ReplayFast.packedGroup 6 0x2437990fa80131b0428890f2800700840068463000e4dc43c48775002a001440180d1002603dc9c680e3027e002c04686dd001e0b5c00185fb133e1084203803101921f1400485af076a1bbc4f1802f0d8a030c10192c110b6217443f895b1152206c1a683a505ca0b9c17482eb04d2250c1e680b9006a0fbc04185d101261f3c0ae866f0a3608742b94009a6e21e249f285ab21c6002438d86bf21c1001e0068015000a200c068801301ee101c005808d0042118c014806f000e1cf414d80e2800f1be400680051006002c046806f048a00a400a80d1002603dc20386dd006205fc3dd802108c607e4065819d05360c8c44880e310c21e4404c8343000d004e007800d000a002c0188803011a0054068817f0f760084231841d247207643c986f9005201bc205824501960c8c1528048801f0034057400b801a02bc010800d08c60014401800f00de0054068938d0bf6038c01180b90016076407b82e7027e004c008c70300021b04008810a8027101c124842122760b049b8820301861dd474481b2801f00340028803002a0084231800b0526003c05980d1015e005c07b801301720fcc20585fb0196006439e80e32582009c42d885f0002090c4ad881d051a06fc36a80c503fe041c078401987e60cdc3528f0e802f0fcc91c9283066d004e34880cc801f00340028803019a0a4c002880300420034231800f004200f439e87910c0a0e5c05e803f01620df434e86c122f6280a007c00d001602bc0f4810b00010016010800d08c600540078019000a005c34880390226004c0424005803a01fc00a802100c60034002801b02250076006802100fe005400d80fb022601d407f800d0042118c9c6800f084237cc4cf80af05ae093c0178001255a1b04713401b80320cbc007401980420034188401380160084081801500c6023c77780b7048644ba007c021001a0c44006802108c600540098113001e4e3439e8397008602c2007c00f003a0034010804d002610c479980150226035c00c801b016a007c000401b804200b200cc0150042018c2fb817f00aa45a449180bf020603bc2de80ff01961bfc0234013801e008400e801500c60034231804d210a00ac057904b03b200140478019017e01fa007c00d0042118c0268039059a4e3403f80550031003600689732596022a006c065001a25cc03c400d80421fd44b98084800b26ec0814001801e00340028d5d018200046b186010f221cf400983450b424db2009c00d001e2da2002c00d001e00046b180c10dd6026c01d800f001a004c6138c9d10b6256c012801b1ac2001402283e3095a101c791874d0db617dc09f8ecd0202239c43185590ba21eec0be8509270e018422a85531ab50096006800f1ab203042ea800126da358a00dc00d001e030400089211ac50006007800d0fea35845b4800d001e03042eb90e50c56144c000400f80ee32fc019801b03c2003c31592cb082a180c04a401ba5960b8496582d9001e18ac289800f0c56004c00d400f8042017c965801d0fea078c02c4005801e4544002400f801a030465f8005801e015c00680c1000a034c0f0802502c6014a012c00d09be0302007d3ad001e17648728025000200ca007d3ad0026078499c85d9001a439401287f51ac230dc66383e921e226ec681400d801a003c02d400d806e004c006809b1006340c61b81631b0500de01b85130baa1f9402d400f924200da006c00f006e4eb401b804b0a26011440180510136109403a8d83001a003c02782950065003e02887fd1006364c00787fd1b0a026c01b807500820112007c0370ffa200c6c980250a26003a028c05100b71ff486a80370ffa4b9c012405180a2026c01b860108421fbc3ba805b00ce200c6639101271a1bac653805d1985019e4018037084203b430087ef0eea026c00b8d2f271a1bac6c5805d941e00ea02dc037181e03b49614051a0f600da025c62b006f0084401805e80031f7c2eb87e103c200dc025911727ee4ce412e87572282052401d87a500021dfc0208d5c80971ff43ef80370bae1f840258c26806f4b2c1cd8895006e4f0c170800b04ba1d84361835a8097012c02d805d00a1016e2eb804b008a05f43f081e12202019c19e8faf235e016a033c5fd0f7a213442b910b1ed204e42a380619ab2387c6ae405da74625cc63c405b83c244046958c1d02c6337a020c5d7275a1ff4872802596f600940208d6300b2286c86a4041987207840128d631b1a01644018d93001a4fdc8a08d2d27a21d340808d310346052401d402580b2004c0f08c390c56016401285130081013e4018b78808b01f40228be50bae013c3f08ba2809f01f40228be50bae43945f081a9160a07849b68be70ffa1bec5e884c7278600ea025c7631fc2117c9c986f50c550116582804510062f42022d2cb05c22ec201dc03b1a7a011404d8013184603e40258601218a351c0b18ce904660fdc1fa8bcd00ea32b2025c03b27b634f201dc04b1a8e03e40128ce90026078401d404b997e03e2022c8031a9500ee0b18c22802f0fb43e2800b01ba1084033824901ce38dc09683cb057a0114381801702b6084401d8bb900ce039c21080dd0f8a38dc09683cb0e06056c01180250076012c4018bd280971eec03380e7084203743e28e37025a0f2c381815b0492002c15e83ed008a005c01180250076) (q (ReplayFast.packedGroup 1 0xa0c0004003801a02bc0018021001a0e74188400380420034231800f000e0b5c008800510060034010800f0016023436e80030e6a1ce439180010d82) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39039 : (runProg 6 (evenMask 217) (s39039,get4 s39039 0) p39039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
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
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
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
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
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
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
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
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [60] 0 0 (by decide))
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
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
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
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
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
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h36 h39 h56 h64 h68 h72 h80 h103 h108 h120 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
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
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39039 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 (R u56 Z3278 56) 64),Z6682,(R u1 Z3 1)⟩,⟨Z934,(R Z4261 u20 20),Z934,Z934⟩,⟨(R u29 Z1556 29),(R (R Z5198 u20 20) u36 36),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2411 109),(R Z6024 u68 68),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3530,(R Z7409 u80 80),(R u1 Z206 1)⟩,⟨Z1137,Z4527,Z1137,Z1137⟩,⟨(R Z1812 u103 103),(R (R Z5381 u20 20) u36 36),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2556 113),Z6228,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z459,Z3712,Z7846,Z459⟩,⟨Z1318,(R Z4909 u12 12),Z1318,Z1318⟩,⟨(R u39 Z2001 39),(R Z5546 u36 36),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u39 Z2807 39),Z6382,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4058 u12 12) u20 20),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u124 Z1443 124),(R Z5027 u12 12),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2239 u108 108),(R Z5756 u36 36),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3020 u60 60),Z6528,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3339,(R Z6809 u68 68),(R u65 Z30 65)⟩,⟨Z986,Z4327,Z986,Z986⟩,⟨(R u93 Z1594 93),Z5247,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2457,Z6078,Z2457,Z2457⟩⟩,⟨⟨(R Z270 u8 8),Z3569,(R Z7466 u80 80),(R Z270 u8 8)⟩,⟨Z1165,(R Z4555 u36 36),Z1165,Z1165⟩,⟨(R u45 Z1880 45),(R Z5421 u36 36),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2604 113),(R Z6268 u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z499,Z3739,Z499,Z499⟩,⟨Z1349,(R (R Z4937 u12 12) u20 20),Z1349,Z1349⟩,⟨(R u109 Z2110 109),Z5601,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6428,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4102 u12 12),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1473 29),Z5062,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2314 109),Z5816,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3043,Z6564,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3408,(R Z7017 u108 108),(R u65 Z67 65)⟩,⟨(R Z1041 u68 68),Z4403,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5298,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2507 113),Z6134,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z298,Z3595,Z7541,Z298⟩,⟨Z1198,Z4614,Z1198,Z1198⟩,⟨Z1946,(R Z5466 u36 36),Z1946,Z1946⟩,⟨(R u124 Z2674 124),(R Z6307 u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z533 u12 12),Z3829,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1374,(R Z4961 u12 12),Z1374,Z1374⟩,⟨Z2158,Z5658,Z2158,Z2158⟩,⟨(R u113 Z2921 113),Z6462,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z776,(R Z4151 u36 36),Z776,Z776⟩,⟨(R u93 Z1493 93),Z5104,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),(R Z5960 u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6604 u108 108),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3465,(R Z7293 u80 80),(R u1 Z104 1)⟩,⟨Z1108,Z4471,Z1108,Z1108⟩,⟨Z1749,(R Z5350 u20 20),Z1749,Z1749⟩,⟨(R u49 Z2524 49),Z6194,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z395 72),Z3649,Z7673,(R u72 Z395 72)⟩,⟨(R u72 Z1244 72),Z4690,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z1973,Z5516,Z1973,Z1973⟩,⟨Z2754,(R Z6336 u80 80),Z2754,Z2754⟩⟩,⟨⟨Z557,Z3877,Z557,Z557⟩,⟨Z1402,(R Z4993 u12 12),Z1402,Z1402⟩,⟨Z2198,(R Z5715 u36 36),Z2198,Z2198⟩,⟨(R u124 Z2983 124),Z6495,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z901,Z4211,Z901,Z901⟩,⟨(R u29 Z1509 29),(R Z5151 u36 36),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2363 109),(R Z5994 u68 68),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3216 64),(R Z6642 u108 108),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 (R Z3287 u60 60) 64),Z6692,(R u1 Z18 1)⟩,⟨(R Z958 u20 20),(R (R Z4276 u20 20) u36 36),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1566 29),(R Z5206 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2424 109),Z6046,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3536,(R Z7428 u80 80),(R u65 Z227 65)⟩,⟨Z1143,Z4532,Z1143,Z1143⟩,⟨(R Z1817 u103 103),(R Z5388 u20 20),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2576 49),Z6242,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z478,Z3719,Z478,Z478⟩,⟨Z1327,(R Z4916 u12 12),Z1327,Z1327⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5557,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R Z2835 u120 120),Z6403,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4078 u12 12),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 Z1448 124),(R Z5041 u12 12),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5774 u36 36),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u124 Z3026 124),Z6538,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨Z35,Z3355,(R Z6876 u68 68),Z35⟩,⟨Z1019,Z4336,Z1019,Z1019⟩,⟨Z1618,Z5259,Z1618,Z1618⟩,⟨(R (R Z2485 u80 80) u128 128),Z6086,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z281,Z3575,(R Z7477 u80 80),Z281⟩,⟨Z1172,(R Z4567 u36 36),Z1172,Z1172⟩,⟨(R u109 Z1917 109),Z5438,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2614 113),Z6278,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z503,Z3759,Z503,Z503⟩,⟨Z1354,(R (R (R Z4942 u12 12) u20 20) u36 36),Z1354,Z1354⟩,⟨(R u109 Z2122 109),Z5607,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u56 Z2852 56),Z6436,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z724,(R Z4116 u12 12),Z724,Z724⟩,⟨(R u29 Z1479 29),Z5067,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2318 109),Z5855,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3082 124),(R Z6576 u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3427,(R Z7080 u80 80),(R u65 Z71 65)⟩,⟨(R u93 Z1070 93),Z4422,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5312,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),Z6148,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u39 Z319 39),Z3615,(R Z7547 u108 108),(R u39 Z319 39)⟩,⟨(R u56 Z1205 56),Z4651,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1956,(R Z5472 u36 36),Z1956,Z1956⟩,⟨(R u113 Z2708 113),(R Z6312 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z541,Z3850,Z541,Z541⟩,⟨Z1381,(R Z4968 u12 12),Z1381,Z1381⟩,⟨Z2180,(R Z5667 u36 36),Z2180,Z2180⟩,⟨(R u113 Z2934 113),Z6470,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z793,Z4167,Z793,Z793⟩,⟨(R u93 Z1497 93),Z5122,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2335 45),(R Z5968 u68 68),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6614,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3489,(R Z7298 u80 80),(R u65 Z128 65)⟩,⟨Z1117,Z4479,Z1117,Z1117⟩,⟨Z1756,(R Z5358 u20 20),Z1756,Z1756⟩,⟨(R u49 Z2528 49),Z6202,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R u72 (R Z404 u68 68) 72) u80 80),Z3674,Z7725,(R (R u72 (R Z404 u68 68) 72) u80 80)⟩,⟨(R u29 Z1266 29),Z4703,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z1978 39),(R Z5522 u36 36),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2778,(R Z6343 u80 80),Z2778,Z2778⟩⟩,⟨⟨Z562,Z3881,Z562,Z562⟩,⟨Z1408,(R (R Z5002 u12 12) u36 36),Z1408,Z1408⟩,⟨Z2205,Z5720,Z2205,Z2205⟩,⟨(R u124 Z2987 124),Z6502,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z920,Z4219,Z920,Z920⟩,⟨(R u93 Z1529 93),Z5158,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2382,(R (R Z6002 u68 68) u108 108),Z2382,Z2382⟩,⟨Z3257,Z6656,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3320,Z6704,(R u65 Z22 65)⟩,⟨Z968,(R Z4292 u20 20),Z968,Z968⟩,⟨(R u93 Z1580 93),Z5217,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u64 Z2445 64),Z6058,(R u64 Z2445 64),(R u64 Z2445 64)⟩⟩,⟨⟨Z247,Z3542,(R Z7439 u80 80),Z247⟩,⟨Z1147,Z4536,Z1147,Z1147⟩,⟨Z1856,(R Z5403 u20 20),Z1856,Z1856⟩,⟨(R u49 Z2586 49),Z6254,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z486,Z3725,Z486,Z486⟩,⟨Z1333,(R Z4924 u12 12),Z1333,Z1333⟩,⟨(R u72 Z2069 72),Z5575,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R Z2839 u103 103),Z6412,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z686,(R (R Z4083 u12 12) u36 36),Z686,Z686⟩,⟨Z1453,(R Z5049 u12 12),Z1453,Z1453⟩,⟨(R u45 Z2297 45),(R Z5782 u36 36),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3031 124),Z6548,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3368,(R Z6944 u80 80),(R u1 Z39 1)⟩,⟨Z1026,Z4362,Z1026,Z1026⟩,⟨(R u64 Z1625 64),Z5266,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u49 Z2492 49),Z6106,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3582,Z7493,(R u72 Z286 72)⟩,⟨Z1184,(R Z4583 u36 36),Z1184,Z1184⟩,⟨Z1930,(R Z5454 u36 36),Z1930,Z1930⟩,⟨Z2626,Z6286,Z2626,Z2626⟩⟩,⟨⟨Z508,Z3773,Z508,Z508⟩,⟨Z1358,(R (R Z4947 u12 12) u20 20),Z1358,Z1358⟩,⟨Z2144,(R Z5616 u36 36),Z2144,Z2144⟩,⟨(R u56 Z2856 56),Z6450,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z748,Z4123,Z748,Z748⟩,⟨(R u93 Z1485 93),(R (R Z5078 u20 20) u36 36),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),Z5899,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6584,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3454,(R Z7189 u80 80),(R u1 Z90 1)⟩,⟨(R u93 Z1083 93),(R Z4431 u36 36),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5325 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),Z6172,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3632,Z7633,(R u72 Z329 72)⟩,⟨Z1228,Z4667,Z1228,Z1228⟩,⟨Z1962,Z5489,Z1962,Z1962⟩,⟨(R u113 Z2720 113),(R Z6318 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z545,Z3857,Z545,Z545⟩,⟨Z1390,(R Z4978 u12 12),Z1390,Z1390⟩,⟨(R Z2185 u108 108),Z5678,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2965,Z6476,Z2965,Z2965⟩⟩,⟨⟨(R (R Z803 u8 8) u12 12),Z4182,(R (R Z803 u8 8) u12 12),(R (R Z803 u8 8) u12 12)⟩,⟨(R u29 Z1501 29),(R Z5138 u36 36),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2339 45),(R Z5980 u68 68),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3201,(R Z6630 u108 108),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3498,(R Z7303 u80 80),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1125,Z4506,Z1125,Z1125⟩,⟨Z1762,(R Z5368 u20 20),Z1762,Z1762⟩,⟨(R u49 Z2532 49),(R Z6208 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3680,Z7789,(R u1 Z420 1)⟩,⟨(R u93 Z1287 93),Z4707,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1987 39),(R Z5532 u36 36),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2783 u120 120),Z6358,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z3885,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1412,(R Z5007 u12 12),Z1412,Z1412⟩,⟨Z2212,Z5736,Z2212,Z2212⟩,⟨Z2991,(R Z6508 u108 108),Z2991,Z2991⟩⟩,⟨⟨Z925,Z4235,Z925,Z925⟩,⟨(R u93 Z1533 93),Z5178,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2386 45),(R Z6008 u68 68),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3261 u128 128),Z6664,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3328,(R Z6770 u68 68),(R u65 Z26 65)⟩,⟨Z980,(R Z4306 u20 20),Z980,Z980⟩,⟨(R u93 Z1590 93),Z5233,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u64 Z2452 64),Z6068,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z265,Z3563,(R Z7445 u80 80),Z265⟩,⟨Z1154,Z4549,Z1154,Z1154⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5411 u20 20),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u49 Z2590 49),Z6260,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z492,Z3733,Z492,Z492⟩,⟨Z1343,(R Z4931 u12 12),Z1343,Z1343⟩,⟨Z2083,Z5587,Z2083,Z2083⟩,⟨(R u56 Z2844 56),Z6420,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z696,(R Z4095 u12 12),Z696,Z696⟩,⟨(R u124 Z1457 124),Z5058,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2309 45),Z5802,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z3035 124),Z6556,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3378,(R Z6975 u108 108),(R u1 Z43 1)⟩,⟨(R Z1036 u68 68),(R Z4381 u36 36),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R Z1653 u80 80),(R Z5276 u36 36),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2497 49),Z6122,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z290,Z3589,Z7523,Z290⟩,⟨Z1193,Z4595,Z1193,Z1193⟩,⟨Z1937,Z5459,Z1937,Z1937⟩,⟨(R u124 Z2663 124),(R Z6300 u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z512,Z3797,Z512,Z512⟩,⟨Z1365,(R Z4955 u12 12),Z1365,Z1365⟩,⟨Z2151,Z5646,Z2151,Z2151⟩,⟨(R u64 (R u56 Z2860 56) 64),Z6455,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R Z771 u80 80),Z4143,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1489 93),(R Z5086 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2326 109),Z5939,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z6592,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3460,Z7233,(R u1 Z100 1)⟩,⟨Z1098,Z4450,Z1098,Z1098⟩,⟨Z1730,(R Z5338 u20 20),Z1730,Z1730⟩,⟨(R u113 Z2519 113),Z6184,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3641,Z7639,(R Z352 u103 103)⟩,⟨(R u72 Z1235 72),Z4674,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z1968,Z5502,Z1968,Z1968⟩,⟨(R u56 Z2747 56),(R Z6328 u80 80),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z550,Z3873,Z550,Z550⟩,⟨Z1394,(R Z4986 u12 12),Z1394,Z1394⟩,⟨Z2189,(R Z5708 u36 36),Z2189,Z2189⟩,⟨(R u124 Z2975 124),Z6482,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4194,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1505 29),Z5143,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2359 109),(R Z5986 u68 68),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3207 u128 128),(R Z6636 u108 108),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),Z3505,(R Z7363 u108 108),(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36)⟩,⟨Z1132,(R Z4516 u36 36),Z1132,Z1132⟩,⟨(R u39 Z1783 39),(R (R Z5375 u20 20) u36 36),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2552 113),Z6216,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3688,(R Z7825 u108 108),(R u65 Z441 65)⟩,⟨Z1307,Z4732,Z1307,Z1307⟩,⟨(R u39 Z1995 39),Z5537,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨Z2787,Z6370,Z2787,Z2787⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R Z4052 u12 12),(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R Z5019 u12 12) u36 36),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨Z2235,Z5742,Z2235,Z2235⟩,⟨Z3012,Z6518,Z3012,Z3012⟩⟩,⟨⟨Z930,Z4248,Z930,Z930⟩,⟨Z1552,Z5192,Z1552,Z1552⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6016 u68 68),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨(R u64 Z3268 64),Z6676,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 (R u56 Z3279 56) 64),Z6683,(R u1 Z5 1)⟩,⟨Z936,(R Z4266 u20 20),Z936,Z936⟩,⟨(R u29 Z1557 29),(R Z5199 u20 20),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2412 109),Z6034,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z218,Z3531,(R Z7421 u80 80),Z218⟩,⟨Z1139,Z4528,Z1139,Z1139⟩,⟨(R Z1813 u103 103),(R Z5383 u20 20),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2557 113),(R Z6234 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z465,Z3715,Z465,Z465⟩,⟨Z1321,(R Z4910 u12 12),Z1321,Z1321⟩,⟨(R u39 Z2003 39),(R Z5549 u36 36),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2828,Z6386,Z2828,Z2828⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4072 u12 12),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1445,(R Z5028 u12 12),Z1445,Z1445⟩,⟨(R Z2240 u108 108),(R Z5759 u36 36),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3022 u60 60),Z6534,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3351,(R Z6824 u68 68),(R u65 Z31 65)⟩,⟨Z988,(R Z4330 u36 36),Z988,Z988⟩,⟨(R u93 Z1595 93),(R Z5248 u36 36),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6080,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨(R u72 Z275 72),Z3570,(R (R Z7470 u80 80) u108 108),(R u72 Z275 72)⟩,⟨Z1167,(R Z4563 u36 36),Z1167,Z1167⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5426,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2605 113),Z6270,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z500,Z3741,Z500,Z500⟩,⟨Z1350,(R (R Z4938 u12 12) u20 20),Z1350,Z1350⟩,⟨(R u109 Z2115 109),Z5602,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6430,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4103 u12 12),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1476 29),(R Z5063 u36 36),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2315 109),Z5845,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3044,Z6570,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3410,Z7022,(R u65 Z68 65)⟩,⟨Z1042,Z4415,Z1042,Z1042⟩,⟨(R (R Z1658 u80 80) u128 128),Z5302,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2508 113),Z6138,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z300,Z3596,Z7542,Z300⟩,⟨Z1200,Z4615,Z1200,Z1200⟩,⟨Z1948,(R Z5467 u36 36),Z1948,Z1948⟩,⟨(R Z2677 u120 120),(R Z6309 u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z534 u12 12),Z3830,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1376,(R Z4964 u12 12),Z1376,Z1376⟩,⟨Z2159,Z5661,Z2159,Z2159⟩,⟨(R u113 Z2927 113),Z6464,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z780,(R Z4152 u36 36),Z780,Z780⟩,⟨(R u93 Z1494 93),(R Z5105 u36 36),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2332 45),(R Z5962 u68 68),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6608,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3467,(R Z7294 u80 80),(R u65 Z125 65)⟩,⟨Z1111,Z4472,Z1111,Z1111⟩,⟨Z1751,(R Z5351 u20 20),Z1751,Z1751⟩,⟨(R u49 Z2525 49),Z6196,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R u72 (R Z400 u68 68) 72) u80 80),Z3651,Z7678,(R (R u72 (R Z400 u68 68) 72) u80 80)⟩,⟨(R Z1249 u120 120),Z4691,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1974,Z5519,Z1974,Z1974⟩,⟨Z2768,(R Z6338 u80 80),Z2768,Z2768⟩⟩,⟨⟨Z559,Z3878,Z559,Z559⟩,⟨Z1403,(R Z4997 u12 12),Z1403,Z1403⟩,⟨Z2199,(R Z5716 u36 36),Z2199,Z2199⟩,⟨(R u124 Z2984 124),Z6496,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z904 u20 20),Z4212,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1510 29),(R Z5152 u36 36),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2364 109),(R Z5996 u68 68),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3237,(R Z6644 u108 108),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3317,Z6694,(R u65 Z19 65)⟩,⟨(R Z959 u20 20),(R Z4277 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1567 29),(R Z5207 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2433 u103 103),Z6052,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨(R u65 Z232 65),Z3538,(R Z7429 u80 80),(R u65 Z232 65)⟩,⟨Z1144,Z4533,Z1144,Z1144⟩,⟨Z1845,(R Z5389 u20 20),Z1845,Z1845⟩,⟨(R u49 Z2577 49),Z6244,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z480 u12 12),Z3721,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1328,(R Z4919 u12 12),Z1328,Z1328⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5567,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6404,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4079 u12 12),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 Z1449 124),(R Z5042 u12 12),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R (R Z2266 u12 12) u36 36) u60 60),(R Z5777 u36 36),(R (R (R Z2266 u12 12) u36 36) u60 60),(R (R (R Z2266 u12 12) u36 36) u60 60)⟩,⟨(R u124 Z3028 124),Z6540,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3357,Z6896,(R u1 Z36 1)⟩,⟨Z1020,Z4347,Z1020,Z1020⟩,⟨Z1620,Z5261,Z1620,Z1620⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6088,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z282,Z3577,(R Z7481 u80 80),Z282⟩,⟨Z1177,(R Z4568 u36 36),Z1177,Z1177⟩,⟨(R Z1920 u103 103),Z5443,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2615 113),Z6280,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z505,Z3763,Z505,Z505⟩,⟨Z1355,(R (R Z4943 u12 12) u20 20),Z1355,Z1355⟩,⟨Z2133,(R Z5608 u36 36),Z2133,Z2133⟩,⟨(R u56 Z2853 56),Z6440,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z729,(R Z4119 u12 12),Z729,Z729⟩,⟨(R u29 Z1481 29),Z5068,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2319 109),Z5856,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3087 124),Z6578,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3430,Z7087,(R Z87 u68 68)⟩,⟨(R u93 Z1076 93),Z4426,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5316 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),Z6150,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3616,Z7559,(R u39 Z320 39)⟩,⟨(R u56 Z1210 56),Z4652,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1957,Z5474,Z1957,Z1957⟩,⟨(R u113 Z2713 113),(R Z6313 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z542,Z3852,Z542,Z542⟩,⟨Z1383,(R Z4973 u12 12),Z1383,Z1383⟩,⟨Z2182,(R Z5670 u36 36),Z2182,Z2182⟩,⟨Z2942,Z6472,Z2942,Z2942⟩⟩,⟨⟨(R (R Z798 u8 8) u12 12),Z4170,(R (R Z798 u8 8) u12 12),(R (R Z798 u8 8) u12 12)⟩,⟨(R u93 Z1498 93),Z5127,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2336 45),(R (R Z5970 u68 68) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3158,Z6616,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3493,(R (R Z7300 u80 80) u108 108),(R u65 Z129 65)⟩,⟨Z1119,Z4487,Z1119,Z1119⟩,⟨Z1759,(R (R Z5363 u20 20) u36 36),Z1759,Z1759⟩,⟨(R u49 Z2529 49),Z6204,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R u72 (R Z405 u68 68) 72) u80 80),Z3675,(R Z7734 u108 108),(R (R u72 (R Z405 u68 68) 72) u80 80)⟩,⟨(R u29 Z1267 29),Z4704,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u39 Z1982 39),Z5527,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨Z2780,(R Z6344 u80 80),Z2780,Z2780⟩⟩,⟨⟨Z563,Z3882,Z563,Z563⟩,⟨Z1409,(R Z5003 u12 12),Z1409,Z1409⟩,⟨Z2209,Z5723,Z2209,Z2209⟩,⟨(R u124 Z2988 124),Z6503,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z921,Z4227,Z921,Z921⟩,⟨(R u93 Z1530 93),Z5160,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2383 45),(R (R Z6003 u68 68) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3258 u128 128),Z6658,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3324,(R Z6726 u68 68),(R u65 Z23 65)⟩,⟨Z969,(R Z4294 u20 20),Z969,Z969⟩,⟨(R u93 Z1581 93),Z5224,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u64 Z2447 64),Z6062,(R u64 Z2447 64),(R u64 Z2447 64)⟩⟩,⟨⟨Z255,Z3543,(R Z7440 u80 80),Z255⟩,⟨Z1148,Z4546,Z1148,Z1148⟩,⟨(R Z1865 u108 108),(R Z5406 u20 20),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2587 49),Z6255,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z488,Z3726,Z488,Z488⟩,⟨Z1335,(R Z4925 u12 12),Z1335,Z1335⟩,⟨(R u72 Z2071 72),Z5579,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u56 Z2841 56),Z6414,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z692,(R (R Z4084 u12 12) u36 36),Z692,Z692⟩,⟨(R u124 Z1454 124),(R Z5050 u12 12),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2300 45),(R Z5788 u36 36),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3032 124),Z6550,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3370,Z6951,(R u1 Z40 1)⟩,⟨Z1028,Z4367,Z1028,Z1028⟩,⟨(R u64 Z1626 64),Z5267,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u49 Z2493 49),(R Z6112 u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u72 Z287 72),Z3585,Z7504,(R u72 Z287 72)⟩,⟨Z1187,(R Z4584 u36 36),Z1187,Z1187⟩,⟨Z1934,Z5455,Z1934,Z1934⟩,⟨Z2628,Z6288,Z2628,Z2628⟩⟩,⟨⟨Z509,Z3774,Z509,Z509⟩,⟨Z1359,(R (R Z4950 u12 12) u20 20),Z1359,Z1359⟩,⟨Z2145,Z5620,Z2145,Z2145⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6451,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z750,Z4124,Z750,Z750⟩,⟨(R u93 Z1486 93),(R Z5079 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2323 109),Z5915,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z6586,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3455,(R Z7198 u80 80),(R u1 Z91 1)⟩,⟨Z1091,(R Z4432 u36 36),Z1091,Z1091⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5330 u20 20) u36 36),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6175 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3633,Z7635,(R u72 Z331 72)⟩,⟨Z1229,Z4668,Z1229,Z1229⟩,⟨Z1963,Z5494,Z1963,Z1963⟩,⟨Z2731,(R (R Z6322 u80 80) u108 108),Z2731,Z2731⟩⟩,⟨⟨Z546,Z3861,Z546,Z546⟩,⟨Z1391,(R Z4979 u12 12),Z1391,Z1391⟩,⟨(R Z2186 u108 108),Z5700,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z2967 u60 60),Z6478,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4183,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1502 29),Z5139,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2356 109),(R Z5982 u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3203,(R Z6632 u108 108),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3500,(R Z7305 u80 80),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨Z1127,Z4507,Z1127,Z1127⟩,⟨Z1763,(R Z5371 u20 20),Z1763,Z1763⟩,⟨(R u113 Z2549 113),Z6210,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z429,Z3682,Z7804,Z429⟩,⟨(R u93 Z1292 93),Z4708,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1989 39),Z5533,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R Z2784 u120 120),Z6362,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z3886,(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨Z1413,(R Z5010 u12 12),Z1413,Z1413⟩,⟨Z2215,Z5737,Z2215,Z2215⟩,⟨Z2997,Z6512,Z2997,Z2997⟩⟩,⟨⟨Z926,Z4236,Z926,Z926⟩,⟨(R u93 Z1534 93),Z5182,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6010 u68 68),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3263,Z6666,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3333,(R (R Z6789 u68 68) u80 80),(R u65 Z27 65)⟩,⟨Z983,(R Z4308 u20 20),Z983,Z983⟩,⟨(R u93 Z1591 93),Z5236,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2453,Z6070,Z2453,Z2453⟩⟩,⟨⟨Z267,Z3564,(R Z7451 u80 80),Z267⟩,⟨Z1155,Z4550,Z1155,Z1155⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5417 u20 20),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u49 Z2591 49),Z6262,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z496,Z3735,Z496,Z496⟩,⟨Z1344,(R Z4932 u12 12),Z1344,Z1344⟩,⟨(R u45 Z2084 45),Z5593,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z6422 u108 108),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z714,(R Z4096 u12 12),Z714,Z714⟩,⟨(R u124 Z1458 124),Z5059,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2310 45),Z5806,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3037,Z6558,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3382,(R Z6994 u108 108),(R u1 Z44 1)⟩,⟨(R Z1038 u68 68),(R Z4382 u36 36),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R Z1654 u128 128),Z5280,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2498 49),Z6126,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z291,Z3591,Z7531,Z291⟩,⟨Z1194,Z4596,Z1194,Z1194⟩,⟨Z1940,Z5462,Z1940,Z1940⟩,⟨Z2664,(R Z6302 u80 80),Z2664,Z2664⟩⟩,⟨⟨Z524,Z3799,Z524,Z524⟩,⟨Z1368,(R (R Z4956 u12 12) u36 36),Z1368,Z1368⟩,⟨Z2152,Z5652,Z2152,Z2152⟩,⟨(R u56 Z2863 56),Z6456,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R Z772 u80 80),Z4146,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1490 93),(R Z5087 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2328 109),(R Z5954 u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6594,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3462,(R Z7272 u108 108),(R u1 Z101 1)⟩,⟨Z1101,Z4451,Z1101,Z1101⟩,⟨(R Z1734 u36 36),(R (R Z5342 u20 20) u36 36),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2521 113),Z6186,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z382 72),Z3642,Z7655,(R u72 Z382 72)⟩,⟨Z1238,Z4675,Z1238,Z1238⟩,⟨Z1969,Z5508,Z1969,Z1969⟩,⟨(R u56 Z2748 56),(R Z6330 u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z551,Z3874,Z551,Z551⟩,⟨Z1395,(R Z4989 u12 12),Z1395,Z1395⟩,⟨Z2191,(R Z5710 u36 36),Z2191,Z2191⟩,⟨(R u124 Z2976 124),Z6484,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4195,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1506 29),Z5146,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2360 109),(R Z5988 u68 68),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3208 u128 128),(R Z6638 u108 108),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36),Z3506,Z7390,(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36)⟩,⟨Z1133,Z4519,Z1133,Z1133⟩,⟨(R Z1789 u36 36),(R (R Z5376 u20 20) u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2553 113),Z6218,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3707,Z7833,(R u65 Z446 65)⟩,⟨Z1309,(R Z4904 u12 12),Z1309,Z1309⟩,⟨(R u39 Z1996 39),Z5540,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6372,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z618,(R Z4055 u12 12),Z618,Z618⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R Z5020 u12 12) u36 36),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R Z2236 u108 108),Z5745,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3015,Z6519,Z3015,Z3015⟩⟩,⟨⟨Z931,Z4250,Z931,Z931⟩,⟨Z1553,(R Z5194 u20 20),Z1553,Z1553⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6018 u68 68),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨(R u64 (R u56 Z3272 56) 64),Z6678,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u64 Z3280 64),Z6684,(R u1 Z9 1)⟩,⟨Z954,(R Z4270 u20 20),Z954,Z954⟩,⟨(R u29 Z1564 29),(R Z5202 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2420 109),Z6036,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3533,(R Z7423 u80 80),(R u65 Z221 65)⟩,⟨Z1140,Z4530,Z1140,Z1140⟩,⟨(R Z1814 u103 103),(R Z5384 u20 20),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2558 113),(R Z6235 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z466,Z3716,Z466,Z466⟩,⟨Z1322,(R (R Z4911 u12 12) u36 36),Z1322,Z1322⟩,⟨Z2030,(R Z5550 u36 36),Z2030,Z2030⟩,⟨Z2831,Z6390,Z2831,Z2831⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4075 u12 12),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 Z1446 124),(R Z5037 u12 12),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2241,(R Z5760 u36 36),Z2241,Z2241⟩,⟨(R Z3023 u60 60),Z6535,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3352,(R Z6835 u68 68),(R u65 Z32 65)⟩,⟨Z1016,(R Z4332 u36 36),Z1016,Z1016⟩,⟨Z1606,Z5253,Z1606,Z1606⟩,⟨(R (R Z2483 u80 80) u108 108),Z6082,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u72 Z276 72),Z3572,(R (R Z7472 u80 80) u108 108),(R u72 Z276 72)⟩,⟨Z1169,(R Z4564 u36 36),Z1169,Z1169⟩,⟨(R u109 Z1905 109),Z5432,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2612 113),Z6272,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z501,Z3756,Z501,Z501⟩,⟨Z1351,(R (R Z4940 u12 12) u20 20),Z1351,Z1351⟩,⟨(R u109 Z2116 109),Z5603,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u56 Z2850 56),Z6432,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4114 u12 12),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1477 29),Z5064,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),Z5846,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3051,Z6572,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3413,Z7027,(R u65 Z69 65)⟩,⟨(R u29 Z1044 29),Z4419,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5305,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2509 113),(R Z6142 u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z314,Z3613,Z7543,Z314⟩,⟨Z1201,Z4619,Z1201,Z1201⟩,⟨Z1949,(R Z5468 u36 36),Z1949,Z1949⟩,⟨Z2681,(R Z6310 u80 80),Z2681,Z2681⟩⟩,⟨⟨(R Z536 u12 12),Z3843,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1377,(R Z4965 u12 12),Z1377,Z1377⟩,⟨Z2161,Z5662,Z2161,Z2161⟩,⟨(R u113 Z2928 113),(R Z6466 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z781,Z4155,Z781,Z781⟩,⟨(R u93 Z1495 93),Z5110,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2333 45),(R Z5964 u68 68),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6610,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3471,(R Z7295 u80 80),(R u65 Z126 65)⟩,⟨Z1112,(R Z4475 u36 36),Z1112,Z1112⟩,⟨Z1753,(R (R Z5353 u20 20) u36 36),Z1753,Z1753⟩,⟨(R u49 Z2526 49),Z6198,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z3671,Z7680,(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨Z1254,Z4692,Z1254,Z1254⟩,⟨Z1975,Z5520,Z1975,Z1975⟩,⟨Z2769,(R Z6341 u80 80),Z2769,Z2769⟩⟩,⟨⟨Z560,Z3879,Z560,Z560⟩,⟨Z1406,(R Z5000 u12 12),Z1406,Z1406⟩,⟨Z2203,Z5718,Z2203,Z2203⟩,⟨(R u124 Z2985 124),Z6498,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4215 u36 36),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1527 93),(R Z5155 u36 36),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2365 109),(R Z5998 u68 68),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3254,(R Z6646 u108 108),Z3254,Z3254⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3318,Z6696,(R u65 Z20 65)⟩,⟨(R Z960 u20 20),(R Z4280 u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1568 29),Z5211,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2435,Z6054,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z233 65),Z3539,(R Z7430 u80 80),(R u65 Z233 65)⟩,⟨Z1145,Z4534,Z1145,Z1145⟩,⟨Z1847,(R Z5401 u20 20),Z1847,Z1847⟩,⟨(R u49 Z2578 49),Z6246,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z483 u12 12),Z3722,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1330,(R Z4920 u12 12),Z1330,Z1330⟩,⟨(R u56 Z2044 56),Z5570,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6408,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z671,(R Z4080 u12 12),Z671,Z671⟩,⟨Z1451,(R Z5045 u12 12),Z1451,Z1451⟩,⟨(R (R (R Z2267 u12 12) u36 36) u60 60),(R Z5778 u36 36),(R (R (R Z2267 u12 12) u36 36) u60 60),(R (R (R Z2267 u12 12) u36 36) u60 60)⟩,⟨(R u124 Z3029 124),(R Z6542 u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3359,(R Z6934 u80 80),(R u1 Z37 1)⟩,⟨Z1022,Z4350,Z1022,Z1022⟩,⟨Z1623,Z5262,Z1623,Z1623⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6092,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R u72 Z284 72),Z3578,(R Z7484 u80 80),(R u72 Z284 72)⟩,⟨Z1180,(R Z4570 u36 36),Z1180,Z1180⟩,⟨Z1924,(R Z5444 u36 36),Z1924,Z1924⟩,⟨(R u113 Z2616 113),Z6282,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z506,Z3765,Z506,Z506⟩,⟨Z1356,(R (R Z4945 u12 12) u20 20),Z1356,Z1356⟩,⟨Z2136,(R Z5612 u36 36),Z2136,Z2136⟩,⟨(R u64 (R u56 Z2854 56) 64),Z6442,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z732,(R Z4120 u12 12),Z732,Z732⟩,⟨(R u29 Z1483 29),Z5072,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2320 109),Z5862,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3093 124),Z6580,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨Z88,Z3451,Z7163,Z88⟩,⟨(R u93 Z1077 93),Z4427,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5317 u20 20) u36 36),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2513 113),Z6154,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3617,Z7573,(R Z321 u8 8)⟩,⟨(R u56 Z1216 56),Z4654,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1960,Z5476,Z1960,Z1960⟩,⟨(R u113 Z2714 113),(R Z6314 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z543,Z3854,Z543,Z543⟩,⟨Z1386,(R Z4974 u12 12),Z1386,Z1386⟩,⟨(R Z2183 u108 108),(R Z5671 u36 36),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2946,Z6474,Z2946,Z2946⟩⟩,⟨⟨(R (R Z799 u8 8) u12 12),Z4171,(R (R Z799 u8 8) u12 12),(R (R Z799 u8 8) u12 12)⟩,⟨(R u93 Z1499 93),(R Z5128 u36 36),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2337 45),(R Z5974 u68 68),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3169 64),Z6620,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3495,(R Z7301 u80 80),(R u65 Z130 65)⟩,⟨Z1122,Z4494,Z1122,Z1122⟩,⟨Z1760,(R Z5364 u20 20),Z1760,Z1760⟩,⟨(R u49 Z2530 49),(R Z6206 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z406,Z3677,Z7761,Z406⟩,⟨(R u93 Z1281 93),Z4705,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1983 39),Z5530,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2781 u120 120),Z6350,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z564,Z3883,Z564,Z564⟩,⟨Z1410,(R Z5005 u12 12),Z1410,Z1410⟩,⟨Z2210,Z5724,Z2210,Z2210⟩,⟨Z2989,Z6504,Z2989,Z2989⟩⟩,⟨⟨Z922,Z4231,Z922,Z922⟩,⟨(R u93 Z1531 93),Z5163,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6004 u68 68) u108 108),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R Z3259 u128 128),Z6660,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3325,(R (R Z6764 u68 68) u80 80),(R u65 Z24 65)⟩,⟨Z971,(R Z4295 u20 20),Z971,Z971⟩,⟨(R u93 Z1582 93),Z5229,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2450,Z6064,Z2450,Z2450⟩⟩,⟨⟨Z256,Z3547,(R Z7442 u80 80),Z256⟩,⟨Z1149,Z4547,Z1149,Z1149⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5407 u20 20),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u49 Z2588 49),Z6256,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z489,Z3729,Z489,Z489⟩,⟨Z1341,(R Z4926 u12 12),Z1341,Z1341⟩,⟨(R u72 Z2074 72),Z5580,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6416,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z694,(R Z4087 u12 12),Z694,Z694⟩,⟨(R u124 Z1455 124),(R Z5056 u12 12),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2301 45),Z5797,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3033 124),Z6552,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3373,(R Z6952 u108 108),(R u1 Z41 1)⟩,⟨Z1030,Z4378,Z1030,Z1030⟩,⟨Z1627,(R Z5272 u36 36),Z1627,Z1627⟩,⟨(R u49 Z2494 49),Z6114,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u72 Z288 72),Z3586,(R Z7505 u108 108),(R u72 Z288 72)⟩,⟨Z1190,(R Z4587 u36 36),Z1190,Z1190⟩,⟨Z1935,Z5457,Z1935,Z1935⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),(R Z6294 u80 80),(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩⟩,⟨⟨Z510,Z3793,Z510,Z510⟩,⟨Z1360,(R (R Z4951 u12 12) u20 20),Z1360,Z1360⟩,⟨Z2146,Z5638,Z2146,Z2146⟩,⟨(R u64 (R u56 Z2858 56) 64),Z6452,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z767,(R Z4126 u20 20),Z767,Z767⟩,⟨(R u93 Z1487 93),(R Z5081 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2324 109),Z5923,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6588,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3456,(R Z7200 u80 80),(R u1 Z92 1)⟩,⟨Z1095,Z4435,Z1095,Z1095⟩,⟨Z1712,(R Z5334 u20 20),Z1712,Z1712⟩,⟨(R u113 Z2517 113),Z6178,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3637,(R Z7636 u108 108),(R u72 Z332 72)⟩,⟨(R u72 Z1230 72),Z4671,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z1966,Z5498,Z1966,Z1966⟩,⟨Z2734,(R (R Z6323 u80 80) u108 108),Z2734,Z2734⟩⟩,⟨⟨Z547,Z3866,Z547,Z547⟩,⟨Z1392,(R Z4980 u12 12),Z1392,Z1392⟩,⟨Z2187,Z5701,Z2187,Z2187⟩,⟨(R Z2970 u60 60),Z6479,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4187,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1503 29),Z5141,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2357 109),(R Z5983 u68 68),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3205 u128 128),(R Z6634 u108 108),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z3501,Z7312,(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z1128,(R Z4514 u36 36),Z1128,Z1128⟩,⟨Z1765,(R Z5372 u20 20),Z1765,Z1765⟩,⟨(R u113 Z2550 113),Z6212,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3684,Z7808,(R u65 Z434 65)⟩,⟨(R u93 Z1293 93),Z4730,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1990 39),Z5535,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2785,Z6366,Z2785,Z2785⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3892,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1414,(R Z5011 u12 12),Z1414,Z1414⟩,⟨Z2230,Z5738,Z2230,Z2230⟩,⟨Z2999,Z6514,Z2999,Z2999⟩⟩,⟨⟨Z927,Z4246,Z927,Z927⟩,⟨(R u93 Z1535 93),Z5185,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2394 45),(R Z6012 u68 68),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 (R u56 Z3266 56) 64),Z6668,(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3335,(R (R Z6791 u68 68) u80 80),(R u65 Z28 65)⟩,⟨Z984,(R Z4310 u20 20),Z984,Z984⟩,⟨(R u93 Z1592 93),(R Z5237 u36 36),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u64 Z2454 64),Z6072,(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨(R Z268 u8 8),Z3566,(R (R Z7454 u80 80) u108 108),(R Z268 u8 8)⟩,⟨Z1158,Z4551,Z1158,Z1158⟩,⟨(R (R Z1870 u68 68) u108 108),Z5419,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u113 Z2602 113),(R Z6266 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z497,Z3737,Z497,Z497⟩,⟨Z1347,(R Z4935 u12 12),Z1347,Z1347⟩,⟨(R u45 Z2090 45),(R Z5598 u36 36),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u56 Z2846 56),(R Z6424 u108 108),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z715,(R Z4099 u12 12),Z715,Z715⟩,⟨(R u124 Z1459 124),Z5060,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2312 45),Z5809,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3038,Z6560,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3403,Z7004,(R u1 Z45 1)⟩,⟨(R Z1039 u68 68),(R Z4383 u36 36),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5284,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2505 49),Z6130,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z292,Z3593,(R Z7539 u108 108),Z292⟩,⟨Z1195,Z4599,Z1195,Z1195⟩,⟨Z1943,Z5463,Z1943,Z1943⟩,⟨(R u124 Z2668 124),(R Z6303 u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z528,Z3800,Z528,Z528⟩,⟨Z1369,(R Z4957 u12 12),Z1369,Z1369⟩,⟨Z2156,(R Z5653 u36 36),Z2156,Z2156⟩,⟨Z2893,Z6458,Z2893,Z2893⟩⟩,⟨⟨(R Z773 u80 80),Z4147,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1491 93),Z5091,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2329,(R Z5956 u68 68),Z2329,Z2329⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6596,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3463,(R Z7273 u108 108),(R u1 Z102 1)⟩,⟨Z1106,Z4467,Z1106,Z1106⟩,⟨(R Z1735 u36 36),(R Z5343 u20 20),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2522,Z6188,Z2522,Z2522⟩⟩,⟨⟨(R u72 Z383 72),Z3644,Z7663,(R u72 Z383 72)⟩,⟨(R u72 Z1239 72),Z4686,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z1971,Z5510,Z1971,Z1971⟩,⟨(R u56 Z2749 56),(R Z6334 u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z555,Z3875,Z555,Z555⟩,⟨Z1396,(R Z4990 u12 12),Z1396,Z1396⟩,⟨Z2194,(R Z5711 u36 36),Z2194,Z2194⟩,⟨Z2978,Z6486,Z2978,Z2978⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4209,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1507 29),Z5147,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2361 109),(R Z5990 u68 68),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3209,(R Z6639 u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z194,Z3527,(R Z7403 u80 80),Z194⟩,⟨Z1134,Z4520,Z1134,Z1134⟩,⟨Z1799,(R (R Z5377 u20 20) u36 36),Z1799,Z1799⟩,⟨(R u113 Z2554 113),Z6220,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3708,Z7835,(R u65 Z447 65)⟩,⟨Z1315,(R (R Z4905 u12 12) u20 20),Z1315,Z1315⟩,⟨(R u39 Z1998 39),Z5541,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u56 Z2796 56),(R Z6374 u108 108),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4056 u12 12),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R Z5023 u12 12),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R Z2237 u108 108),Z5746,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3016,Z6520,Z3016,Z3016⟩⟩,⟨⟨Z932,Z4251,Z932,Z932⟩,⟨(R u29 Z1554 29),(R Z5196 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2398 45),(R Z6020 u68 68),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 (R u56 Z3273 56) 64),Z6680,(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u64 (R u56 Z3284 56) 64),Z6690,(R u1 Z12 1)⟩,⟨(R Z957 u20 20),(R Z4271 u20 20),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1565 29),(R Z5203 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2421 109),(R Z6042 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3534,(R Z7426 u80 80),(R u65 Z226 65)⟩,⟨Z1142,Z4531,Z1142,Z1142⟩,⟨Z1815,(R Z5385 u20 20),Z1815,Z1815⟩,⟨Z2575,Z6238,Z2575,Z2575⟩⟩,⟨⟨Z469,Z3718,Z469,Z469⟩,⟨Z1323,(R Z4915 u12 12),Z1323,Z1323⟩,⟨(R u39 Z2032 39),Z5554,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6402,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4076 u12 12),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1447,(R Z5040 u12 12),Z1447,Z1447⟩,⟨Z2243,(R Z5773 u36 36),Z2243,Z2243⟩,⟨(R Z3024 u60 60),Z6536,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3353,(R (R Z6865 u68 68) u108 108),(R u65 Z34 65)⟩,⟨Z1017,Z4334,Z1017,Z1017⟩,⟨(R u64 Z1616 64),(R Z5258 u36 36),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6084,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R u72 Z277 72),Z3574,(R Z7474 u80 80),(R u72 Z277 72)⟩,⟨Z1170,(R Z4566 u36 36),Z1170,Z1170⟩,⟨(R u109 Z1906 109),(R Z5433 u36 36),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2613 113),Z6274,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z502,Z3758,Z502,Z502⟩,⟨Z1353,(R (R Z4941 u12 12) u20 20),Z1353,Z1353⟩,⟨(R u109 Z2121 109),Z5606,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6434,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z722,(R Z4115 u12 12),Z722,Z722⟩,⟨(R u29 Z1478 29),Z5066,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2317 109),Z5852,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3080 124),(R Z6574 u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3422,Z7029,(R u65 Z70 65)⟩,⟨(R u29 Z1057 29),Z4420,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5306,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2510 113),Z6146,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u39 Z316 39),Z3614,Z7544,(R u39 Z316 39)⟩,⟨Z1203,Z4620,Z1203,Z1203⟩,⟨Z1951,(R Z5471 u36 36),Z1951,Z1951⟩,⟨(R u49 Z2682 49),(R Z6311 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z539,Z3847,Z539,Z539⟩,⟨Z1380,(R Z4966 u12 12),Z1380,Z1380⟩,⟨Z2171,(R Z5663 u36 36),Z2171,Z2171⟩,⟨(R u113 Z2933 113),(R Z6468 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z787,Z4163,Z787,Z787⟩,⟨(R u93 Z1496 93),Z5116,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2334 45),(R Z5966 u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6612,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3488,(R Z7297 u80 80),(R u65 Z127 65)⟩,⟨Z1114,(R Z4476 u36 36),Z1114,Z1114⟩,⟨Z1755,(R Z5354 u20 20),Z1755,Z1755⟩,⟨(R u49 Z2527 49),Z6200,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 (R Z402 u68 68) 72),Z3672,Z7719,(R u72 (R Z402 u68 68) 72)⟩,⟨(R u29 Z1255 29),Z4702,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1976,Z5521,Z1976,Z1976⟩,⟨Z2777,(R Z6342 u80 80),Z2777,Z2777⟩⟩,⟨⟨Z561,Z3880,Z561,Z561⟩,⟨Z1407,(R Z5001 u12 12),Z1407,Z1407⟩,⟨Z2204,Z5719,Z2204,Z2204⟩,⟨(R u124 Z2986 124),Z6500,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z907 u20 20),(R Z4216 u36 36),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1528 93),(R Z5156 u36 36),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2381,(R Z6000 u68 68),Z2381,Z2381⟩,⟨Z3255,Z6654,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,Z6702,(R u65 Z21 65)⟩,⟨Z967,(R Z4288 u20 20),Z967,Z967⟩,⟨(R u29 Z1569 29),(R Z5212 u36 36),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2444,Z6056,Z2444,Z2444⟩⟩,⟨⟨Z244,Z3540,(R Z7432 u80 80),Z244⟩,⟨Z1146,Z4535,Z1146,Z1146⟩,⟨Z1850,(R Z5402 u20 20),Z1850,Z1850⟩,⟨(R u49 Z2579 49),Z6252,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z485 u12 12),Z3724,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1332,(R (R Z4921 u12 12) u20 20),Z1332,Z1332⟩,⟨Z2067,Z5572,Z2067,Z2067⟩,⟨(R (R Z2838 u103 103) u120 120),Z6410,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z682,(R (R Z4082 u12 12) u36 36),Z682,Z682⟩,⟨(R u124 Z1452 124),(R Z5046 u12 12),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R (R (R Z2268 u12 12) u36 36) u60 60),(R Z5781 u36 36),(R (R (R Z2268 u12 12) u36 36) u60 60),(R (R (R Z2268 u12 12) u36 36) u60 60)⟩,⟨(R u124 Z3030 124),Z6546,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3366,(R Z6942 u80 80),(R u1 Z38 1)⟩,⟨Z1024,Z4351,Z1024,Z1024⟩,⟨(R u64 Z1624 64),Z5263,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2490 49),Z6102,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3581,(R Z7486 u80 80),(R u72 Z285 72)⟩,⟨Z1181,(R Z4572 u36 36),Z1181,Z1181⟩,⟨Z1925,Z5449,Z1925,Z1925⟩,⟨(R u113 Z2617 113),Z6284,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z507,Z3767,Z507,Z507⟩,⟨Z1357,(R (R Z4946 u12 12) u20 20),Z1357,Z1357⟩,⟨Z2138,(R Z5615 u36 36),Z2138,Z2138⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6444,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z747,Z4122,Z747,Z747⟩,⟨(R u93 Z1484 93),(R Z5077 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),Z5868,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z6582,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3452,Z7165,(R u1 Z89 1)⟩,⟨(R u93 Z1082 93),Z4428,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5322 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),Z6156,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3620,Z7625,(R u72 Z328 72)⟩,⟨(R (R Z1222 u8 8) u20 20),Z4655,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1961,Z5480,Z1961,Z1961⟩,⟨(R u113 Z2719 113),(R Z6315 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z544,Z3855,Z544,Z544⟩,⟨Z1389,(R Z4977 u12 12),Z1389,Z1389⟩,⟨(R Z2184 u108 108),Z5675,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2956,Z6475,Z2956,Z2956⟩⟩,⟨⟨(R (R Z802 u8 8) u12 12),Z4172,(R (R Z802 u8 8) u12 12),(R (R Z802 u8 8) u12 12)⟩,⟨Z1500,Z5133,Z1500,Z1500⟩,⟨(R u45 Z2338 45),(R Z5978 u68 68),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3183,Z6624,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3496,(R Z7302 u80 80),(R Z139 u68 68)⟩,⟨Z1124,Z4495,Z1124,Z1124⟩,⟨Z1761,(R Z5366 u20 20),Z1761,Z1761⟩,⟨(R u49 Z2531 49),(R Z6207 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3679,Z7787,(R u1 Z408 1)⟩,⟨(R u93 Z1286 93),Z4706,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1984 39),Z5531,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2782 u120 120),Z6354,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z594,Z3884,Z594,Z594⟩,⟨Z1411,(R Z5006 u12 12),Z1411,Z1411⟩,⟨Z2211,Z5733,Z2211,Z2211⟩,⟨Z2990,(R Z6506 u108 108),Z2990,Z2990⟩⟩,⟨⟨Z924,Z4234,Z924,Z924⟩,⟨(R u93 Z1532 93),Z5173,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2385 45),(R Z6006 u68 68),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3260 u128 128),Z6662,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3327,(R Z6766 u68 68),(R u65 Z25 65)⟩,⟨Z979,(R Z4296 u20 20),Z979,Z979⟩,⟨(R u93 Z1583 93),Z5230,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u64 Z2451 64),Z6066,(R u64 Z2451 64),(R u64 Z2451 64)⟩⟩,⟨⟨Z264,Z3550,(R Z7444 u80 80),Z264⟩,⟨Z1153,Z4548,Z1153,Z1153⟩,⟨(R Z1867 u68 68),(R Z5410 u20 20),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u49 Z2589 49),Z6258,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z491,Z3732,Z491,Z491⟩,⟨Z1342,(R (R Z4927 u12 12) u36 36),Z1342,Z1342⟩,⟨(R (R Z2077 u103 103) u120 120),Z5586,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u56 Z2843 56),Z6418,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z695,(R Z4094 u12 12),Z695,Z695⟩,⟨Z1456,(R Z5057 u20 20),Z1456,Z1456⟩,⟨(R u45 Z2306 45),Z5800,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3034 124),Z6554,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3375,Z6954,(R u1 Z42 1)⟩,⟨Z1033,Z4379,Z1033,Z1033⟩,⟨Z1643,(R Z5275 u36 36),Z1643,Z1643⟩,⟨(R u49 Z2496 49),Z6118,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u72 Z289 72),Z3587,Z7514,(R u72 Z289 72)⟩,⟨Z1192,(R Z4588 u36 36),Z1192,Z1192⟩,⟨Z1936,Z5458,Z1936,Z1936⟩,⟨(R u124 Z2662 124),(R Z6298 u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z511,Z3794,Z511,Z511⟩,⟨Z1362,(R Z4954 u12 12),Z1362,Z1362⟩,⟨Z2150,Z5645,Z2150,Z2150⟩,⟨(R u56 Z2859 56),Z6454,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z768,Z4142,Z768,Z768⟩,⟨(R u93 Z1488 93),(R Z5083 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),Z5935,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),Z6590,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3458,Z7207,(R u1 Z99 1)⟩,⟨Z1096,Z4447,Z1096,Z1096⟩,⟨Z1729,(R Z5335 u20 20),Z1729,Z1729⟩,⟨(R u113 Z2518 113),Z6182,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z334 72),Z3639,Z7638,(R u72 Z334 72)⟩,⟨(R u72 Z1233 72),Z4672,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z1967,Z5501,Z1967,Z1967⟩,⟨(R u56 Z2736 56),(R Z6326 u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z548,Z3868,Z548,Z548⟩,⟨Z1393,(R Z4984 u12 12),Z1393,Z1393⟩,⟨(R Z2188 u108 108),Z5707,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z2973 124),Z6480,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4190 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1504 29),Z5142,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2358 109),(R Z5984 u68 68),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3206 u128 128),(R Z6635 u108 108),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3503,Z7323,(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1131,(R Z4515 u36 36),Z1131,Z1131⟩,⟨(R u39 Z1782 39),(R (R Z5373 u20 20) u36 36),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2551 113),Z6214,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3686,Z7810,(R u65 Z440 65)⟩,⟨Z1304,Z4731,Z1304,Z1304⟩,⟨(R u39 Z1994 39),Z5536,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R Z2786 u120 120),Z6368,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R Z4051 u12 12),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R Z5016 u12 12) u36 36),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2233,Z5741,Z2233,Z2233⟩,⟨Z3011,Z6516,Z3011,Z3011⟩⟩,⟨⟨Z928,Z4247,Z928,Z928⟩,⟨(R u93 Z1536 93),Z5186,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2395 45),(R Z6014 u68 68),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3267 64),Z6674,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3337,(R Z6798 u68 68),(R u65 Z29 65)⟩,⟨Z985,Z4326,Z985,Z985⟩,⟨(R u93 Z1593 93),Z5242,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u64 Z2455 64),(R Z6074 u108 108),(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨(R Z269 u8 8),Z3568,(R Z7459 u80 80),(R Z269 u8 8)⟩,⟨Z1160,Z4552,Z1160,Z1160⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5420,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2603 113),(R Z6267 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z498,Z3738,Z498,Z498⟩,⟨Z1348,(R Z4936 u12 12),Z1348,Z1348⟩,⟨(R u45 Z2096 45),Z5599,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u56 Z2847 56),Z6426,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4100 u12 12),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1471 29),Z5061,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2313 109),Z5810,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3042,Z6562,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3405,Z7011,(R u65 Z66 65)⟩,⟨(R Z1040 u68 68),(R Z4384 u36 36),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5293,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2506 113),Z6131,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z293,Z3594,Z7540,Z293⟩,⟨Z1196,Z4603,Z1196,Z1196⟩,⟨Z1945,(R Z5464 u36 36),Z1945,Z1945⟩,⟨(R u124 Z2669 124),(R Z6304 u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z531,Z3823,Z531,Z531⟩,⟨Z1370,(R Z4960 u12 12),Z1370,Z1370⟩,⟨Z2157,Z5654,Z2157,Z2157⟩,⟨(R u49 Z2895 49),Z6460,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z774 u80 80),Z4148,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1492 93),Z5097,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2330 45),(R Z5958 u68 68),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6602 u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3464,Z7285,(R u1 Z103 1)⟩,⟨Z1107,Z4470,Z1107,Z1107⟩,⟨(R Z1736 u36 36),(R Z5347 u20 20),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2523 49),Z6192,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z389 72),Z3647,(R Z7668 u108 108),(R u72 Z389 72)⟩,⟨(R u72 Z1241 72),Z4687,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z1972,(R Z5511 u36 36),Z1972,Z1972⟩,⟨(R u56 Z2750 56),(R Z6335 u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z556,Z3876,Z556,Z556⟩,⟨Z1400,(R Z4991 u12 12),Z1400,Z1400⟩,⟨Z2197,(R Z5712 u36 36),Z2197,Z2197⟩,⟨Z2979,Z6494,Z2979,Z2979⟩⟩,⟨⟨Z883,Z4210,Z883,Z883⟩,⟨(R u29 Z1508 29),(R Z5150 u36 36),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2362 109),(R Z5992 u68 68),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3211,(R Z6640 u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3528,(R Z7407 u80 80),(R u1 Z195 1)⟩,⟨Z1135,Z4526,Z1135,Z1135⟩,⟨Z1800,(R (R Z5380 u20 20) u36 36),Z1800,Z1800⟩,⟨(R u113 Z2555 113),Z6222,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z455,Z3710,Z7844,Z455⟩,⟨Z1316,(R Z4908 u12 12),Z1316,Z1316⟩,⟨(R u39 Z1999 39),(R Z5542 u36 36),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6378,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4057 u12 12) u20 20),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1442,(R Z5024 u12 12),Z1442,Z1442⟩,⟨(R Z2238 u108 108),Z5752,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3018,Z6524,Z3018,Z3018⟩⟩,⟨⟨Z933,(R Z4254 u20 20),Z933,Z933⟩,⟨(R u29 Z1555 29),(R Z5197 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2409 109),(R Z6022 u68 68),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3274 64),Z6681,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39039 ok39039)
