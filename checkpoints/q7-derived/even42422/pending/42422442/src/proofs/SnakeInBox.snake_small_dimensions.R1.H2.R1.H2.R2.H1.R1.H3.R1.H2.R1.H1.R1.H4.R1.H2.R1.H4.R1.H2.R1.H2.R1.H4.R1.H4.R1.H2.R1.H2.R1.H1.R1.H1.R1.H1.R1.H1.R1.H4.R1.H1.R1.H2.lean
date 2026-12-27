import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s29909 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 57349) (lf 57349)) (node (lf 1269899) (lf 116560447045686) (lf 1269899) (lf 1269899)) (node (lf 4228309023) (lf 1071965573368102982) (lf 4228309023) (lf 4228309023)) (lf 15906676933)) (node (node (lf 10268778631) (lf 6715389541134645952528) (lf 10268778631) (lf 10268778631)) (node (lf 127555698213028) (lf 936833944040112140) (lf 127555698213028) (lf 127555698213028)) (node (lf 1044953874766020744) (lf 936823494652854280) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 131407344877742)) (node (node (lf 1187857) (lf 7084324429206577840156) (lf 1187857) (lf 1187857)) (node (lf 7717969971) (lf 1130511268676403222) (lf 7717969971) (lf 7717969971)) (node (lf 9003002017000365523092) (lf 9445831925420820168724) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 70926889394241)) (node (node (lf 30238247673875) (lf 6715425585324827770924) (lf 30238247673875) (lf 30238247673875)) (node (lf 35737953558553) (lf 1044926383417786406) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510321749) (lf 127556503011396) (lf 6510321749) (lf 6510321749)) (lf 3375405))) (node (node (node (lf 1409392645) (lf 3195245) (lf 1409392645) (lf 1409392645)) (node (lf 1288063580369010710) (lf 138551351017536) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 11806492703664705601592) (lf 1098997066737025112) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 6912794663)) (node (node (lf 11476770955) (lf 9297969740255699828752) (lf 11476770955) (lf 11476770955)) (node (lf 26941055131661) (lf 9529679886) (lf 26941055131661) (lf 26941055131661)) (node (lf 183623811121166) (lf 936825693676109836) (lf 183623811121166) (lf 183623811121166)) (lf 2007157)) (node (node (lf 79724123619464) (lf 9297969746852769595420) (lf 79724123619464) (lf 79724123619464)) (node (lf 93091568025198314593222676) (lf 1269808) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441649815) (lf 7969822184643240591382) (lf 119311441649815) (lf 119311441649815)) (lf 3449251)) (node (node (lf 118209782161559) (lf 105564659515436) (lf 118209782161559) (lf 118209782161559)) (node (lf 516139) (lf 138002668585008) (lf 516139) (lf 516139)) (node (lf 15101321431) (lf 134154378182736) (lf 15101321431) (lf 15101321431)) (lf 3391803))) (node (node (node (lf 7231862348606289805445) (lf 3506557) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15369347237) (lf 138005084799003) (lf 15369347237) (lf 15369347237)) (node (lf 14295801989) (lf 1108016360619688046) (lf 14295801989) (lf 14295801989)) (lf 24160051302)) (node (node (lf 95118293049483) (lf 7084252369413516525592) (lf 95118293049483) (lf 95118293049483)) (node (lf 1062944631225090188) (lf 1044920335231418382) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916691) (lf 135249460641806) (lf 14295916691) (lf 14295916691)) (lf 2023543)) (node (node (lf 1220629) (lf 1277980) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 16846258284) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348761) (lf 135250937036836) (lf 53332287348761) (lf 53332287348761)) (lf 3162383)) (node (node (lf 48929945346069) (lf 100067235512366) (lf 48929945346069) (lf 48929945346069)) (node (lf 1400987) (lf 1130517868027969592) (lf 1400987) (lf 1400987)) (node (lf 9445746397716005191888) (lf 135256305746036) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3162439))) (node (node (node (lf 13355835527) (lf 6346382602065745772560) (lf 13355835527) (lf 13355835527)) (node (lf 15503646887) (lf 1107970729612066824) (lf 15503646887) (lf 15503646887)) (node (lf 14564253833) (lf 9445408580458776805384) (lf 14564253833) (lf 14564253833)) (lf 8389500973)) (node (node (lf 3154239499) (lf 98966247473176) (lf 3154239499) (lf 3154239499)) (node (lf 131403384938639) (lf 1130512368053829652) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704738771155) (lf 107762072190996) (lf 134704738771155) (lf 134704738771155)) (lf 14020088509751603462204)) (node (node (lf 117108525703317) (lf 9297978755151535980574) (lf 117108525703317) (lf 117108525703317)) (node (lf 101717107957911) (lf 972867689868099620) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827037) (lf 15838576688) (lf 1827037) (lf 1827037)) (lf 3359007)) (node (node (lf 101715094446217) (lf 7822239241346715402292) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559221) (lf 1130531062973005892) (lf 12953559221) (lf 12953559221)) (node (lf 1876069) (lf 9003056057440805912656) (lf 1876069) (lf 1876069)) (lf 3391829)))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 10478164998020038606868) (lf 123157516910646) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516127) (lf 1153059506604736582) (lf 516127) (lf 516127)) (lf 15369543845)) (node (node (lf 9731907717) (lf 94567664025616) (lf 9731907717) (lf 9731907717)) (node (lf 127555698196616) (lf 1044920335097200652) (lf 127555698196616) (lf 127555698196616)) (node (lf 7315529797) (lf 78074720927756) (lf 7315529797) (lf 7315529797)) (lf 131407344877742)) (node (node (lf 26939175854089) (lf 94568469331996) (lf 26939175854089) (lf 26939175854089)) (node (lf 12282388627) (lf 1130517865746268182) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254343) (lf 101165136543766) (lf 65426915254343) (lf 65426915254343)) (lf 141304157438144)) (node (node (lf 30238650327059) (lf 98967589650476) (lf 30238650327059) (lf 30238650327059)) (node (lf 12416639157) (lf 1130534359494672422) (lf 12416639157) (lf 12416639157)) (node (lf 761941) (lf 135253084520516) (lf 761941) (lf 761941)) (lf 3522863))) (node (node (node (lf 4630683653) (lf 3195253) (lf 4630683653) (lf 4630683653)) (node (lf 122606218043535) (lf 138552693194836) (lf 122606218043535) (lf 122606218043535)) (node (lf 141300197744825) (lf 1130533264412213352) (lf 141300197744825) (lf 141300197744825)) (lf 15638257831)) (node (node (lf 13624500363) (lf 9297978747454954586128) (lf 13624500363) (lf 13624500363)) (node (lf 59926672416781) (lf 747682759824424974) (lf 59926672416781) (lf 59926672416781)) (node (lf 794705) (lf 7674521152677973508110) (lf 794705) (lf 794705)) (lf 13724936101522781798452)) (node (node (lf 114358941221000) (lf 100066027552796) (lf 114358941221000) (lf 114358941221000)) (node (lf 134702322573477) (lf 13154607172) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116164759) (lf 9445669796933746163734) (lf 135804116164759) (lf 135804116164759)) (lf 3178761)) (node (node (lf 100615985488007) (lf 116559775957036) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564861) (lf 138004279394352) (lf 1564861) (lf 1564861)) (node (lf 70925010280529) (lf 129756868477016) (lf 70925010280529) (lf 70925010280529)) (lf 3277117))) (node (node (node (lf 2617319431) (lf 3408255) (lf 2617319431) (lf 2617319431)) (node (lf 99517413499013) (lf 1130484879457419272) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503909063) (lf 78074452492296) (lf 15503909063) (lf 15503909063)) (lf 7449976939)) (node (node (lf 95118293049477) (lf 6420178589958019465240) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433647) (lf 1107970730014720014) (lf 1433647) (lf 1433647)) (node (lf 1089988771796639890) (lf 8781541969884674048014) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 135805928259798)) (node (node (lf 46732801155093) (lf 6715389548831227346974) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 16509747227) (lf 1499191) (lf 1499191)) (node (lf 123709622509781) (lf 114360350015526) (lf 123709622509781) (lf 123709622509781)) (lf 3195157)) (node (node (lf 31337759285257) (lf 105564793733166) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548349) (lf 1130533261190987832) (lf 1548349) (lf 1548349)) (node (lf 1153045214564909264) (lf 7969930279830390702118) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3342663))) (node (node (node (lf 7305658333200028598407) (lf 7084252365015470014480) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035927981531652230) (lf 698140415009931276) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027366537) (lf 101164197019656) (lf 14027366537) (lf 14027366537)) (lf 138554371817700)) (node (node (lf 96216999387275) (lf 116558433779736) (lf 96216999387275) (lf 96216999387275)) (node (lf 1071961176664260750) (lf 1130522263658627092) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704470319253) (lf 129752305074196) (lf 134704470319253) (lf 134704470319253)) (lf 9445872513900345000124)) (node (node (lf 99516339626117) (lf 117658348077086) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669479) (lf 1098968479434702884) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810587) (lf 17180917808) (lf 1810587) (lf 1810587)) (lf 3490079)) (node (node (lf 972878684850667668) (lf 105565196386356) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12685058221) (lf 1098986071620747332) (lf 12685058221) (lf 12685058221)) (node (lf 7047258149) (lf 9003083094431732973676) (lf 7047258149) (lf 7047258149)) (lf 3424599)))) (node (node (node (node (lf 1204359) (lf 3309923) (lf 1204359) (lf 1204359)) (node (lf 121506572181645) (lf 7896161332227578953792) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819292335) (lf 1130534362313244752) (lf 12819292335) (lf 12819292335)) (lf 7986815079)) (node (node (lf 10268844169) (lf 7895990169053459496976) (lf 10268844169) (lf 10268844169)) (node (lf 11611234443) (lf 1130534357749841932) (lf 11611234443) (lf 11611234443)) (node (lf 1495254456089575492) (lf 101164465455116) (lf 1495254456089575492) (lf 1495254456089575492)) (lf 7986896979)) (node (node (lf 44531361882121) (lf 7084333436405832597532) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339638579221) (lf 1071941933532561430) (lf 31339638579221) (lf 31339638579221)) (node (lf 47834326425623) (lf 118757322850326) (lf 47834326425623) (lf 47834326425623)) (lf 3162371)) (node (node (lf 87421443301523) (lf 7822239236948668891180) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416639129) (lf 1130538757541249062) (lf 12416639129) (lf 12416639129)) (node (lf 761885) (lf 129755660517446) (lf 761885) (lf 761885)) (lf 3309873))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (node (lf 999903581552459918) (lf 138552827412566) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140750441922748) (lf 1130537662458789992) (lf 140750441922748) (lf 140750441922748)) (lf 16577781959)) (node (node (lf 1946263563) (lf 116557896908816) (lf 1946263563) (lf 1946263563)) (node (lf 95119232770189) (lf 1130504671069667342) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206673) (lf 9529851918) (lf 15101206673) (lf 15101206673)) (lf 139104664461525)) (node (node (lf 82814444134824463330082835) (lf 105563585773596) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702859493557) (lf 13959299099) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798002144061571270) (lf 91270471270436) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293449)) (node (node (lf 7895918115861830975622) (lf 138550008840236) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056381) (lf 138005084799024) (lf 2056381) (lf 2056381)) (node (lf 1585337444088905808) (lf 135255500439656) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 3506497))) (node (node (node (lf 2617434119) (lf 3539327) (lf 2617434119) (lf 2617434119)) (node (lf 1324087980348203014) (lf 747682759421771784) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 14027382981) (lf 7969660047360073564168) (lf 14027382981) (lf 14027382981)) (lf 15906726059)) (node (node (lf 774704907479523466) (lf 94568200896536) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 61026184060943) (lf 738675560972320788) (lf 61026184060943) (lf 61026184060943)) (node (lf 64327135158293) (lf 82473304375316) (lf 64327135158293) (lf 64327135158293)) (lf 135805122822326)) (node (node (lf 86321931657363) (lf 6641611579735509680158) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424767508503) (lf 17181139072) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709622509721) (lf 134151559610406) (lf 123709622509721) (lf 123709622509721)) (lf 3490073)) (node (node (lf 10330428896601853558792) (lf 116559910174766) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8389140541) (lf 1107986671322202139) (lf 8389140541) (lf 8389140541)) (node (lf 1594336947366314084) (lf 1062963868517138480) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3490125))) (node (node (node (lf 9739988966106397196292) (lf 9297861653864642740240) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416508041) (lf 747682759690207244) (lf 12416508041) (lf 12416508041)) (node (lf 15638143185) (lf 118756383326216) (lf 15638143185) (lf 15638143185)) (lf 1135037413930598572)) (node (node (lf 96217938911371) (lf 6346391615862070296604) (lf 96217938911371) (lf 96217938911371)) (node (lf 26941189365777) (lf 1130534358286712852) (lf 26941189365777) (lf 26941189365777)) (node (lf 119311307415701) (lf 8707610881700160389140) (lf 119311307415701) (lf 119311307415701)) (lf 210015311806574)) (node (node (lf 6641530511650192507012) (lf 138549069316126) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651925158) (lf 91269867372582) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826971) (lf 118759604551736) (lf 1826971) (lf 1826971)) (lf 3227941)) (node (node (lf 1269787) (lf 117659824472116) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 1153029267149291588) (lf 16980091053) (lf 16980091053)) (lf 7852564549) (lf 3277145)))) (node (node (node (node (lf 872488965) (lf 3260777) (lf 872488965) (lf 872488965)) (node (lf 990895282651873420) (lf 117660629778496) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1581121) (lf 1130531064315183192) (lf 1581121) (lf 1581121)) (lf 7449927751)) (node (node (lf 1138699) (lf 7084360451406527102992) (lf 1138699) (lf 1138699)) (node (lf 15771984011) (lf 698139315632504846) (lf 15771984011) (lf 15771984011)) (node (lf 5436399631) (lf 129751768203276) (lf 5436399631) (lf 5436399631)) (lf 16577880275)) (node (node (lf 10035389090457605750796) (lf 95667980976156) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 64325255864341) (lf 11007123492) (lf 64325255864341) (lf 64325255864341)) (node (lf 12617969311018801217558) (lf 135249997512726) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3260675)) (node (node (lf 100615985504407) (lf 9297978762848117375020) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953526425) (lf 138001863180336) (lf 12953526425) (lf 12953526425)) (node (lf 15101304989) (lf 118761215164496) (lf 15101304989) (lf 15101304989)) (lf 3424567))) (node (node (node (lf 13221601413) (lf 3391869) (lf 13221601413) (lf 13221601413)) (node (lf 1315106069726666756) (lf 2064508) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 6778691653) (lf 1130534364192292972) (lf 6778691653) (lf 6778691653)) (lf 1908841)) (node (node (lf 3020136461) (lf 1179664) (lf 3020136461) (lf 3020136461)) (node (lf 130303739076749) (lf 936833944174329870) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704933395) (lf 118756785979406) (lf 5704933395) (lf 5704933395)) (lf 1135041812513980596)) (node (node (lf 12013723795) (lf 116558702215196) (lf 12013723795) (lf 12013723795)) (node (lf 103915996881045) (lf 16846094424) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061472918) (lf 114360215797796) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3490059)) (node (node (lf 7896026205551422750854) (lf 9297969756748374245422) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056383) (lf 1130511270958104632) (lf 2056383) (lf 2056383)) (node (lf 141302345490641) (lf 135255768875116) (lf 141302345490641) (lf 141302345490641)) (lf 3195205))) (node (node (node (lf 10134560903) (lf 7822104113566684741648) (lf 10134560903) (lf 10134560903)) (node (lf 12282355879) (lf 936833943771676680) (lf 12282355879) (lf 12282355879)) (node (lf 14564335815) (lf 6124994647185017716744) (lf 14564335815) (lf 14564335815)) (lf 9224444023324234301610)) (node (node (lf 25840603766799) (lf 95667712540696) (lf 25840603766799) (lf 25840603766799)) (node (lf 91277957943850287122169870) (lf 828747553519894548) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327135043605) (lf 90169885884436) (lf 64327135043605) (lf 64327135043605)) (lf 2056427)) (node (node (lf 117108525670547) (lf 98966650126366) (lf 117108525670547) (lf 117108525670547)) (node (lf 93694038668630720082395158) (lf 828752501791981604) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564368537) (lf 13288128560) (lf 14564368537) (lf 14564368537)) (lf 3440925)) (node (node (lf 84122774184073) (lf 1425454) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094009373) (lf 936856485035114564) (lf 4094009373) (lf 4094009373)) (node (lf 1925351) (lf 9002983994349209714758) (lf 1925351) (lf 1925351)) (lf 3457359))) (node (node (node (lf 1188963496839159812) (lf 7084261372214724771856) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 15637880997) (lf 882790748511567884) (lf 15637880997) (lf 15637880997)) (node (lf 1044953874766020804) (lf 134149546344456) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 909415)) (node (node (lf 783705509597364358) (lf 9297870667660967264284) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1369129474381430800) (lf 747682760361295894) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 9003002018649834406084) (lf 9002902902068126203924) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2105473)) (node (node (lf 7822230220957683957892) (lf 7822203208151649861676) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653868811560468630) (lf 1130512369261789222) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 140749837434936) (lf 2056395) (lf 2056395)) (lf 3211559)) (node (node (lf 221195) (lf 7822284278442500816950) (lf 221195) (lf 221195)) (node (lf 4362592303) (lf 1130522267014070342) (lf 4362592303) (lf 4362592303)) (lf 16443580645) (lf 3440987))))) (node (node (node (node (node (lf 90119) (lf 3408225) (lf 90119) (lf 90119)) (node (lf 1286173) (lf 116560447045686) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 1130534361642156102) (lf 516151) (lf 516151)) (lf 15906676901)) (node (node (lf 1122439) (lf 7084324422609508073488) (lf 1122439) (lf 1122439)) (node (lf 127554490237064) (lf 1130517865075179532) (lf 127554490237064) (lf 127554490237064)) (node (lf 1044953874766004360) (lf 7969822176946659196936) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 131407344877742)) (node (node (lf 9346855575561) (lf 7822194192156302082076) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282405043) (lf 891797948437413910) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834291348) (lf 90170020102166) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 141304224555201)) (node (node (lf 30238650343447) (lf 7084360466799689891884) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953542169) (lf 1130531060959739942) (lf 35737953542169) (lf 35737953542169)) (node (lf 794717) (lf 129755526299716) (lf 794717) (lf 794717)) (lf 3457325))) (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (node (lf 1288063580369010702) (lf 138551351017536) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 11806492703664705601584) (lf 1108004265991782488) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 16040927463)) (node (node (lf 13624254603) (lf 7822239221555506102288) (lf 13624254603) (lf 13624254603)) (node (lf 33538393350181) (lf 10403037198) (lf 33538393350181) (lf 33538393350181)) (node (lf 183625824469006) (lf 8707800028486463782924) (lf 183625824469006) (lf 183625824469006)) (lf 68727329415253)) (node (node (lf 936828446616682632) (lf 7084369465202851627036) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101716973740197) (lf 2056240) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415255) (lf 9076626829067826954262) (lf 135804250415255) (lf 135804250415255)) (lf 3482023)) (node (node (lf 100615985488019) (lf 9298023798844391161900) (lf 100615985488019) (lf 100615985488019)) (node (lf 516123) (lf 118757658394672) (lf 516123) (lf 516123)) (node (lf 15101321375) (lf 135253889826896) (lf 15101321375) (lf 15101321375)) (lf 3473723))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (node (lf 12148056197) (lf 698134917183275016) (lf 12148056197) (lf 12148056197)) (node (lf 125358554259588) (lf 1130538762373087342) (lf 125358554259588) (lf 125358554259588)) (lf 24160051300)) (node (node (lf 86321394720901) (lf 7895909108658213191704) (lf 86321394720901) (lf 86321394720901)) (node (lf 1062952877763674252) (lf 1071941932995690510) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16309215443) (lf 140747018862606) (lf 16309215443) (lf 16309215443)) (lf 7986667575)) (node (node (lf 15944596496403) (lf 138548935098396) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002839869819446395028) (lf 15973179502) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287332377) (lf 140748495257636) (lf 53332287332377) (lf 53332287332377)) (lf 3457297)) (node (node (lf 31337759301641) (lf 9297978763947629002798) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056363) (lf 972878684984377400) (lf 2056363) (lf 2056363)) (node (lf 1013431976714764496) (lf 140753863966836) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3211591))) (node (node (node (lf 11208417415) (lf 6420169578360718196752) (lf 11208417415) (lf 11208417415)) (node (lf 15503515783) (lf 1153006725885853704) (lf 15503515783) (lf 15503515783)) (node (lf 15637995657) (lf 90169080578056) (lf 15637995657) (lf 15637995657)) (lf 13429788191944845590572)) (node (node (lf 3154370575) (lf 100065759117336) (lf 3154370575) (lf 3154370575)) (node (lf 855780147877691534) (lf 936833944576983060) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311307530389) (lf 108861583835156) (lf 119311307530389) (lf 119311307530389)) (lf 141304224719085)) (node (node (lf 99516071190661) (lf 105563719991326) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015777091735) (lf 1044925283906158628) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810643) (lf 15972810800) (lf 1810643) (lf 1810643)) (lf 3408159)) (node (node (lf 119309428007061) (lf 100067638165556) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953559213) (lf 1130533261996294212) (lf 12953559213) (lf 12953559213)) (node (lf 7315726437) (lf 9445831958406169002064) (lf 7315726437) (lf 7315726437)) (lf 3424597)))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 1138821) (lf 1138821)) (node (lf 10478164998020038606860) (lf 1490998) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575607) (lf 972891879123910736) (lf 12953575607) (lf 12953575607)) (lf 9003074085041038983332)) (node (node (lf 10268778629) (lf 9297933711458680799248) (lf 10268778629) (lf 10268778629)) (node (lf 3154485291) (lf 1062934733606715404) (lf 3154485291) (lf 3154485291)) (node (lf 5436383245) (lf 82472767504396) (lf 5436383245) (lf 5436383245)) (lf 1990771)) (node (node (lf 44531361898505) (lf 9297933718055750565916) (lf 44531361898505) (lf 44531361898505)) (node (lf 16308953267) (lf 1130522263792844822) (lf 16308953267) (lf 16308953267)) (node (lf 48934106488855) (lf 107762206408726) (lf 48934106488855) (lf 48934106488855)) (lf 141304157438144)) (node (node (lf 47832446984211) (lf 98967589650476) (lf 47832446984211) (lf 47832446984211)) (node (lf 101717107974297) (lf 1098969578946330662) (lf 101717107974297) (lf 101717107974297)) (node (lf 8389369941) (lf 140750642741316) (lf 8389369941) (lf 8389369941)) (lf 3178801))) (node (node (node (lf 4630814725) (lf 3162487) (lf 4630814725) (lf 4630814725)) (node (lf 855771350710796430) (lf 138552693194836) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115624304824) (lf 1071984265065775208) (lf 106115624304824) (lf 106115624304824)) (lf 16577847527)) (node (node (lf 7453250302387237781643) (lf 7822284257551779889168) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403915789) (lf 1130494775464869902) (lf 59926403915789) (lf 59926403915789)) (node (lf 663569) (lf 8781325797102559870990) (lf 663569) (lf 663569)) (lf 13724904574675183108148)) (node (node (lf 1204243) (lf 9297978754052024352796) (lf 1204243) (lf 1204243)) (node (lf 134702322573461) (lf 16845930564) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804653068487) (lf 9002983967960930648086) (lf 135804653068487) (lf 135804653068487)) (lf 3211529)) (node (node (lf 118208171532423) (lf 117659287601196) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548467) (lf 138004547862576) (lf 1548467) (lf 1548467)) (node (lf 12987084341976316444752) (lf 130856380121176) (lf 12987084341976316444752) (lf 12987084341976316444752)) (lf 3350935))) (node (node (node (lf 4764803079) (lf 3441023) (lf 4764803079) (lf 4764803079)) (node (lf 125905692565637) (lf 10402988040) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430036103) (lf 5534689829625983565832) (lf 14430036103) (lf 14430036103)) (lf 1630363545496281130)) (node (node (lf 6346382602072256233604) (lf 6420241640352802766872) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941189349415) (lf 698140415546802196) (lf 26941189349415) (lf 26941189349415)) (node (lf 1744981) (lf 7969930266636251168782) (lf 1744981) (lf 1744981)) (lf 135805928259766)) (node (node (lf 46732801187861) (lf 7084324430306089467934) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772796967) (lf 16510050422) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384981) (lf 118758396592166) (lf 14564384981) (lf 14564384981)) (lf 3277079)) (node (node (lf 48929945329673) (lf 105564793733166) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362575925) (lf 1071957876786708536) (lf 4362575925) (lf 4362575925)) (node (lf 1153045214430691536) (lf 9076734924254977064998) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3375437))) (node (node (node (lf 1122313) (lf 7822122127965194256400) (lf 1122313) (lf 1122313)) (node (lf 12416508069) (lf 10403020812) (lf 12416508069) (lf 12416508069)) (node (lf 15638143173) (lf 107761266884616) (lf 15638143173) (lf 15638143173)) (lf 1135037413930598572)) (node (node (lf 87420906365063) (lf 117657945423896) (lf 87420906365063) (lf 87420906365063)) (node (lf 1071961176664227982) (lf 1044920335634071572) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134705007239381) (lf 134150351650836) (lf 134705007239381) (lf 134705007239381)) (lf 9445872513899808129212)) (node (node (lf 117108525670533) (lf 117658348077086) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669463) (lf 1107975678689460260) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827027) (lf 107764488110136) (lf 1827027) (lf 1827027)) (lf 3522847)) (node (node (lf 7969822186296669536392) (lf 105565196386356) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12685058205) (lf 1130537660042870852) (lf 12685058205) (lf 12685058205)) (node (lf 7852630117) (lf 9445840982098098176110) (lf 7852630117) (lf 7852630117)) (lf 3490135)))) (node (node (node (node (lf 1204363) (lf 3178857) (lf 1204363) (lf 1204363)) (node (lf 846763051944411276) (lf 8265096213702441074752) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292319) (lf 1098992668690514000) (lf 12819292319) (lf 12819292319)) (lf 7047274567)) (node (node (lf 10268844169) (lf 95667175669776) (lf 10268844169) (lf 10268844169)) (node (lf 15772000427) (lf 1098963530625744908) (lf 15772000427) (lf 15772000427)) (node (lf 1495245659191148556) (lf 114358605185036) (lf 1495245659191148556) (lf 1495245659191148556)) (lf 16577896691)) (node (node (lf 44533509398541) (lf 7822203199355556839452) (lf 44533509398541) (lf 44533509398541)) (node (lf 29140480991253) (lf 1130534358420930582) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426781003799) (lf 127553416003606) (lf 65426781003799) (lf 65426781003799)) (lf 3187075)) (node (node (lf 100615582834835) (lf 7896026213243641315372) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953526453) (lf 101165472088112) (lf 12953526453) (lf 12953526453)) (node (lf 8389369885) (lf 130855172161606) (lf 8389369885) (lf 8389369885)) (lf 3391797))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (node (lf 8191210140077751713934) (lf 138552827412566) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140750441922744) (lf 1108013062084804712) (lf 140750441922744) (lf 140750441922744)) (lf 16577781927)) (node (node (lf 24740957921293) (lf 9298113855443775946768) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739125901) (lf 882790748645785614) (lf 130303739125901) (lf 130303739125901)) (node (lf 15034097808) (lf 101164599672846) (lf 15034097808) (lf 15034097808)) (lf 139104664461493)) (node (node (lf 10134659219) (lf 105563585773596) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 13959913552) (lf 101716973625493) (lf 101716973625493)) (node (lf 8191327264458147414166) (lf 11006246948) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326217)) (node (node (lf 7896026205551489900690) (lf 6715425586424339398702) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564851) (lf 135250333057072) (lf 1564851) (lf 1564851)) (node (lf 1585337444088873040) (lf 140753058660456) (lf 1585337444088873040) (lf 1585337444088873040)) (lf 3522881))) (node (node (node (lf 4764917767) (lf 5756068777307456864272) (lf 4764917767) (lf 4764917767)) (node (lf 1324114369164197927) (lf 828747552714588168) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 14564253893) (lf 8707529810309797806088) (lf 14564253893) (lf 14564253893)) (lf 16040943819)) (node (node (lf 774704907278172292) (lf 6641611576436974796824) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 25841409253391) (lf 747682760227078164) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327403610181) (lf 6789077440436839301140) (lf 64327403610181) (lf 64327403610181)) (lf 1112522164304265398)) (node (node (lf 99516071190675) (lf 95668115193886) (lf 99516071190675) (lf 99516071190675)) (node (lf 30239992635415) (lf 17181925504) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384921) (lf 135251071254566) (lf 14564384921) (lf 14564384921)) (lf 3522841)) (node (node (lf 10330573011789929414664) (lf 117659421818926) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4094074925) (lf 1130538758749208632) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 8781713129760258621496) (lf 1892581) (lf 1892581)) (lf 3539277))) (node (node (node (lf 1188959098322862084) (lf 6346391609265000529936) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15637880999) (lf 85221546786828) (lf 15637880999) (lf 15637880999)) (node (lf 14564335753) (lf 127552476479496) (lf 14564335753) (lf 14564335753)) (lf 138554371768492)) (node (node (lf 96217938911367) (lf 6715326497336932417564) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737416622097) (lf 10403102742) (lf 35737416622097) (lf 35737416622097)) (node (lf 134704738771093) (lf 7969822183543728963604) (lf 134704738771093) (lf 134704738771093)) (lf 210015311806526)) (node (node (lf 7822122132367603810436) (lf 6641611587432091074604) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653869361651925142) (lf 882796796832153638) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728715) (lf 129754720993336) (lf 1728715) (lf 1728715)) (lf 3309861)) (node (node (lf 237595) (lf 1474612) (lf 237595) (lf 237595)) (node (lf 16980091037) (lf 1153059506470518852) (lf 16980091037) (lf 16980091037)) (lf 7852564517) (lf 3293529)))) (node (node (node (node (lf 1409359877) (lf 3309929) (lf 1409359877) (lf 1409359877)) (node (lf 8117414155484147122316) (lf 117660629778496) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 70922862534705) (lf 1130533263338471512) (lf 70922862534705) (lf 70922862534705)) (lf 7449927719)) (node (node (lf 1006739467) (lf 7822230214356251344912) (lf 1006739467) (lf 1006739467)) (node (lf 1053937981860438154) (lf 1130484879860072462) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7449747471) (lf 134149814779916) (lf 7449747471) (lf 7449747471)) (lf 16577880243)) (node (node (lf 79724190736521) (lf 9297942725255005323292) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987297813) (lf 16845668388) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104419557713788950) (lf 140747555733526) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3293443)) (node (node (lf 118208171548823) (lf 7822284272944942678060) (lf 118208171548823) (lf 118208171548823)) (node (lf 864792845495992472) (lf 108862053597232) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16980353237) (lf 127557308317776) (lf 16980353237) (lf 16980353237)) (lf 3506487))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 1315106070263537668) (lf 137998641618964) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 5704818693) (lf 1130537662727225452) (lf 5704818693) (lf 5704818693)) (lf 197919140266084)) (node (node (lf 80999653353768227677749252) (lf 138548129792016) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304812884109) (lf 1130517865209397262) (lf 130304812884109) (lf 130304812884109)) (node (lf 12470512451469814947858) (lf 129751902421006) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 1135041812513849524)) (node (node (lf 14161207443) (lf 117658213859356) (lf 14161207443) (lf 14161207443)) (node (lf 134702322458773) (lf 15570526312) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777753) (lf 118758262374436) (lf 1777753) (lf 1777753)) (lf 3522827)) (node (node (lf 1253401) (lf 7084369475098456277038) (lf 1253401) (lf 1253401)) (node (lf 1466539) (lf 891813891691561016) (lf 1466539) (lf 1466539)) (node (lf 141302345474265) (lf 140753327095916) (lf 141302345474265) (lf 141302345474265)) (lf 3227973))) (node (node (node (lf 13355786375) (lf 83572547584016) (lf 13355786375) (lf 13355786375)) (node (lf 11745419399) (lf 1044920334828765192) (lf 11745419399) (lf 11745419399)) (node (lf 15638077639) (lf 6789077433839769534472) (lf 15638077639) (lf 15638077639)) (lf 1941613)) (node (node (lf 2080514063) (lf 95667712540696) (lf 2080514063) (lf 2080514063)) (node (lf 96218744414351) (lf 882790749048438804) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762974726248130400632852) (lf 91269397528596) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2072701)) (node (node (lf 117110136283283) (lf 98966650126366) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407855654) (lf 882795697320525860) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272217) (lf 13959299120) (lf 15101272217) (lf 15101272217)) (lf 3473693)) (node (node (lf 101715094462613) (lf 138550143057966) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389107757) (lf 972885282054144068) (lf 8389107757) (lf 8389107757)) (node (lf 1990887) (lf 8781713137456840015942) (lf 1990887) (lf 1990887)) (lf 3539279))) (node (node (node (lf 84122371432583) (lf 86871082516496) (lf 84122371432583) (lf 84122371432583)) (node (lf 15637717129) (lf 1130511268005314572) (lf 15637717129) (lf 15637717129)) (node (lf 972891882010476680) (lf 135249057988616) (lf 972891882010476680) (lf 972891882010476680)) (lf 7449927727)) (node (node (lf 783713206245908618) (lf 6420241642551826022428) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1369129474381414416) (lf 85222217875478) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 8117540287063797563540) (lf 9002947938064399990804) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8658067553)) (node (node (lf 7822230220957885309060) (lf 95669054717996) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515577) (lf 936839992360697894) (lf 1515577) (lf 1515577)) (node (lf 1663131) (lf 108864805060676) (lf 1663131) (lf 1663131)) (lf 3227943)) (node (node (lf 1286299) (lf 105565330604086) (lf 1286299) (lf 1286299)) (node (lf 4362592287) (lf 1044943975603830854) (lf 4362592287) (lf 4362592287)) (lf 15638241477) (lf 3473755))))) (node (node (node (node (node (lf 155655) (lf 3440993) (lf 155655) (lf 155655)) (node (lf 10478020865789331144716) (lf 117659958689846) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228243487) (lf 1098987171132375110) (lf 4228243487) (lf 4228243487)) (lf 16443547845)) (node (node (lf 84122371432581) (lf 7822194185559232315408) (lf 84122371432581) (lf 84122371432581)) (node (lf 1044936279761125512) (lf 972862741059141644) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15772246155) (lf 9445561702846107680776) (lf 15772246155) (lf 15772246155)) (lf 16040935598)) (node (node (lf 26939175854093) (lf 7895981168451274506268) (lf 26939175854093) (lf 26939175854093)) (node (lf 12148170899) (lf 1130512368188047382) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 91269531746326) (lf 1761367) (lf 1761367)) (lf 17249042656)) (node (node (lf 47830836387863) (lf 7822230229749414133804) (lf 47830836387863) (lf 47830836387863)) (node (lf 1405158271937314840) (lf 1130533259983028262) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 8389402717) (lf 130855037943876) (lf 8389402717) (lf 8389402717)) (lf 3457327))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 10551816850382935736334) (lf 117661971955796) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11806492703664705568816) (lf 1130538760896692312) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 16577798375)) (node (node (lf 11476787339) (lf 100065222246416) (lf 11476787339) (lf 11476787339)) (node (lf 26941055082509) (lf 16845488142) (lf 26941055082509) (lf 26941055082509)) (node (lf 183625824387086) (lf 81373390077966) (lf 183625824387086) (lf 183625824387086)) (lf 64329148440629)) (node (node (lf 114358941237388) (lf 7822239228152575868956) (lf 114358941237388) (lf 114358941237388)) (node (lf 101716973740181) (lf 12349300792) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116164807) (lf 9445561710542689075222) (lf 135804116164807) (lf 135804116164807)) (lf 3514795)) (node (node (lf 118208171532435) (lf 7896161321232462676012) (lf 118208171532435) (lf 118208171532435)) (node (lf 352283) (lf 138003205521456) (lf 352283) (lf 352283)) (node (lf 14967038111) (lf 140751448047696) (lf 14967038111) (lf 14967038111)) (lf 3506491))) (node (node (node (lf 1006706695) (lf 3359103) (lf 1006706695) (lf 1006706695)) (node (lf 15369412773) (lf 698136016694919176) (lf 15369412773) (lf 15369412773)) (node (lf 1630279) (lf 1108019656671526939) (lf 1630279) (lf 1630279)) (lf 1908967)) (node (node (lf 95117487743109) (lf 85772107743256) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709974640019669132) (lf 1130534357884059662) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134419) (lf 1071934784022118414) (lf 14430134419) (lf 14430134419)) (lf 13798700558169410289718)) (node (node (lf 29139004497941) (lf 138548935098396) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857884217955877012) (lf 16846274670) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549287205854937112) (lf 11140464678) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 3358995)) (node (node (lf 48929945346057) (lf 7822284274044454305838) (lf 48929945346057) (lf 48929945346057)) (node (lf 2056347) (lf 1130522266074546232) (lf 2056347) (lf 2056347)) (node (lf 1153045214564942040) (lf 140753998184566) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3260743))) (node (node (node (lf 13355901063) (lf 6641530507245635469328) (lf 13355901063) (lf 13355901063)) (node (lf 100617059360903) (lf 698136016963354636) (lf 100617059360903) (lf 100617059360903)) (node (lf 14564335813) (lf 91268592222216) (lf 14564335813) (lf 14564335813)) (lf 139104127639725)) (node (node (lf 81604190059559036492267526) (lf 7822284261949826400280) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1071961176664260774) (lf 1130517865612050452) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704470319301) (lf 114359142055956) (lf 134704470319301) (lf 134704470319301)) (lf 141304224653533)) (node (node (lf 117108257235077) (lf 105563719991326) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802505339063) (lf 1062939682415673380) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810635) (lf 16375513136) (lf 1810635) (lf 1810635)) (lf 3440927)) (node (node (lf 828746454143238280) (lf 7822284277342989189172) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559197) (lf 1071964473856475204) (lf 12953559197) (lf 12953559197)) (node (lf 7852597349) (lf 8781713147352444665944) (lf 7852597349) (lf 7852597349)) (lf 3539285)))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 1204357) (lf 1204357)) (node (lf 85837127663780156267462668) (lf 138550679928886) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575599) (lf 1044949473161969744) (lf 12953575599) (lf 12953575599)) (lf 1892455)) (node (node (lf 10268778629) (lf 6715398548333900709904) (lf 10268778629) (lf 10268778629)) (node (lf 3154468875) (lf 1130533258238197772) (lf 3154468875) (lf 3154468875)) (node (lf 7315529741) (lf 90169349013516) (lf 7315529741) (lf 7315529741)) (lf 7986913395)) (node (node (lf 44533509398543) (lf 6641611578635998052380) (lf 44533509398543) (lf 44533509398543)) (node (lf 1089971177462849682) (lf 1044920335768289302) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 65426915254295) (lf 108861718052886) (lf 65426915254295) (lf 65426915254295)) (lf 17248813248)) (node (node (lf 47832447049751) (lf 9297969755648862617644) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526455) (lf 1130537658029604902) (lf 12953526455) (lf 12953526455)) (node (lf 6241820701) (lf 114362497499206) (lf 6241820701) (lf 6241820701)) (lf 3211569))) (node (node (node (lf 9463472261) (lf 3211639) (lf 9463472261) (lf 9463472261)) (node (lf 999886538786652302) (lf 123159664394326) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1153027620231151800) (lf 1130534363923857512) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040911047)) (node (node (lf 1155085) (lf 105562780467216) (lf 1155085) (lf 1155085)) (node (lf 90673421238059478307651596) (lf 85221681004558) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6510223377) (lf 9076473702282449567758) (lf 6510223377) (lf 6510223377)) (lf 139104664576213)) (node (node (lf 1543675923) (lf 7822284264148849655836) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447589) (lf 13288824902) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976533143) (lf 9076870023447705403414) (lf 122609976533143) (lf 122609976533143)) (lf 3227913)) (node (node (lf 118209782210711) (lf 117659287601196) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548459) (lf 130852286480432) (lf 1548459) (lf 1548459)) (node (lf 1585320401323098192) (lf 135254426697816) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3375425))) (node (node (node (lf 1543626759) (lf 3473791) (lf 1543626759) (lf 1543626759)) (node (lf 1026919682631049348) (lf 16845438984) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 15503777927) (lf 81372987424776) (lf 15503777927) (lf 15503777927)) (lf 16040960235)) (node (node (lf 702640716170477700) (lf 7895981166252251250712) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 26941189316623) (lf 10403086356) (lf 26941189316623) (lf 26941189316623)) (node (lf 48933972369477) (lf 9076734911060837531662) (lf 48933972369477) (lf 48933972369477)) (lf 135805928128694)) (node (node (lf 83418980732527781374738436) (lf 94568603549726) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339772698647) (lf 16846340214) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441764505) (lf 129753513033766) (lf 119311441764505) (lf 119311441764505)) (lf 3375385)) (node (node (lf 48932092846101) (lf 7896161322331974303790) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362575917) (lf 1130534360702631992) (lf 4362575917) (lf 4362575917)) (node (lf 843877) (lf 936857579513495600) (lf 843877) (lf 843877)) (lf 3391821))) (node (node (node (lf 13745036271623) (lf 85771570872336) (lf 13745036271623) (lf 13745036271623)) (node (lf 11208532105) (lf 16845471756) (lf 11208532105) (lf 11208532105)) (node (lf 14564237449) (lf 108860778528776) (lf 14564237449) (lf 14564237449)) (lf 130307833233580)) (node (node (lf 96216999387271) (lf 117657945423896) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959233624260750) (lf 1130533258775068692) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510599237781) (lf 135249863294996) (lf 121510599237781) (lf 121510599237781)) (lf 9335178535360133824700)) (node (node (lf 117110136348821) (lf 1294366) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968320663) (lf 1153011674963247140) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827019) (lf 108863999754296) (lf 1827019) (lf 1827019)) (lf 3178789)) (node (node (lf 972878684850667656) (lf 7896161325630509187124) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 16980091061) (lf 1107993270875504708) (lf 16980091061) (lf 16980091061)) (lf 7315693637) (lf 3178841)))) (node (node (node (node (lf 80273610948740) (lf 3211625) (lf 80273610948740) (lf 80273610948740)) (node (lf 990878240020267148) (lf 116561118134336) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819226783) (lf 1107999867945271376) (lf 12819226783) (lf 12819226783)) (lf 7047274535)) (node (node (lf 1187977) (lf 95667175669776) (lf 1187977) (lf 1187977)) (node (lf 11745452171) (lf 1107970729880502284) (lf 11745452171) (lf 11745452171)) (node (lf 1495254456089575436) (lf 118756651761676) (lf 1495254456089575436) (lf 1495254456089575436)) (lf 16443662547)) (node (node (lf 44533509398537) (lf 7895990175650529263644) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339638464533) (lf 1098963531296833558) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 129752439291926) (lf 65426780905495) (lf 65426780905495)) (lf 3195139)) (node (node (lf 118207768879251) (lf 100067101294636) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288703129) (lf 138001057775664) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305045) (lf 135253218738246) (lf 15101305045) (lf 15101305045)) (lf 3424565))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 1835104) (lf 1351717) (lf 1351717)) (node (lf 140750441906360) (lf 1130538761970434152) (lf 140750441906360) (lf 140750441906360)) (lf 15503777959)) (node (node (lf 1946296333) (lf 117657408552976) (lf 1946296333) (lf 1946296333)) (node (lf 103915460010125) (lf 1130511268139532302) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 108861181181966) (lf 1728595) (lf 1728595)) (lf 139104664330421)) (node (node (lf 12013707411) (lf 7896161312436369653788) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 16846028880) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571222) (lf 101166076067876) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3358987)) (node (node (lf 7896026202252887867526) (lf 7822230230848925761582) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564843) (lf 138005219033136) (lf 1564843) (lf 1564843)) (node (lf 123710025179345) (lf 130857722298476) (lf 123710025179345) (lf 123710025179345)) (lf 3547567))) (node (node (node (lf 4765048839) (lf 6641512492847125954576) (lf 4765048839) (lf 4765048839)) (node (lf 1324114368627269638) (lf 882790748243132424) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 15637995717) (lf 9445399573259522048008) (lf 15637995717) (lf 15637995717)) (lf 16040943787)) (node (node (lf 774704907479523460) (lf 6715398552731947221016) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 34637770711055) (lf 1130494775867523092) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933972254741) (lf 7969669061156398088212) (lf 48933972254741) (lf 48933972254741)) (lf 2072827)) (node (node (lf 117108257235091) (lf 95668115193886) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638307581975) (lf 747687708499165220) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272277) (lf 140748629475366) (lf 15101272277) (lf 15101272277)) (lf 3375389)) (node (node (lf 10330573028832560988180) (lf 117659421818926) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4094074909) (lf 891820488761327684) (lf 4094074909) (lf 4094074909)) (node (lf 1925349) (lf 9002947964452679057476) (lf 1925349) (lf 1925349)) (lf 3359055))) (node (node (node (lf 1188963496369373188) (lf 6420178585559972954128) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15637733513) (lf 828747552983023628) (lf 15637733513) (lf 15637733513)) (node (lf 15638077577) (lf 129751499767816) (lf 15638077577) (lf 15638077577)) (lf 1957999)) (node (node (lf 6420178585566483398790) (lf 7084261378811794538524) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 35737416605713) (lf 16845553686) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510330671253) (lf 9445561709443177447444) (lf 121510330671253) (lf 121510330671253)) (lf 210015311740990)) (node (node (lf 7822230220957885309074) (lf 6715398563727063498796) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076626847213796245654) (lf 1130511269750145062) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056403) (lf 130854232637496) (lf 2056403) (lf 2056403)) (lf 3326245)) (node (node (lf 253979) (lf 138550545711156) (lf 253979) (lf 253979)) (node (lf 1564735) (lf 936857584546742342) (lf 1564735) (lf 1564735)) (lf 6778560549) (lf 3359067)))) (node (node (node (node (lf 2483101701) (lf 3342697) (lf 2483101701) (lf 2483101701)) (node (lf 1302559) (lf 123158187999296) (lf 1302559) (lf 1302559)) (node (lf 11806208975238779568176) (lf 1071975468972752984) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7986798663)) (node (node (lf 9813857012692421804043) (lf 98965710602256) (lf 9813857012692421804043) (lf 9813857012692421804043)) (node (lf 1417261) (lf 698140415144149006) (lf 1417261) (lf 1417261)) (node (lf 7449665551) (lf 135249326424076) (lf 7449665551) (lf 7449665551)) (lf 16309182643)) (node (node (lf 114908697059469) (lf 98966515908636) (lf 114908697059469) (lf 114908697059469)) (node (lf 93089501971846011145191444) (lf 11141341222) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311441748119) (lf 7305658333195195957270) (lf 119311441748119) (lf 119311441748119)) (lf 3350935)) (node (node (lf 100615582834823) (lf 7896071249239915102252) (lf 100615582834823) (lf 100615582834823)) (node (lf 516157) (lf 138001997414448) (lf 516157) (lf 516157)) (node (lf 14832803997) (lf 129756331606096) (lf 14832803997) (lf 14832803997)) (lf 3277113))) (node (node (node (lf 13221666949) (lf 3441021) (lf 13221666949) (lf 13221666949)) (node (lf 12148121765) (lf 2056219) (lf 12148121765) (lf 12148121765)) (node (lf 1459221260487139332) (lf 1099009161364930670) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 197919140266084)) (node (node (lf 86321394720907) (lf 138548129792016) (lf 86321394720907) (lf 86321394720907)) (node (lf 846771849111306380) (lf 972862741193359374) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14430150867) (lf 130851414065166) (lf 14430150867) (lf 14430150867)) (lf 1103514964915290292)) (node (node (lf 14161436819) (lf 117658213859356) (lf 14161436819) (lf 14161436819)) (node (lf 6936804533563976614036) (lf 16846225512) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348821) (lf 129753378816036) (lf 53332287348821) (lf 53332287348821)) (lf 3195149)) (node (node (lf 13745439023113) (lf 7822239238048180518958) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466523) (lf 1130512370469748792) (lf 1466523) (lf 1466523)) (node (lf 141302345474257) (lf 135255903092846) (lf 141302345474257) (lf 141302345474257)) (lf 3293509))) (node (node (node (lf 10134610055) (lf 83572547584016) (lf 10134610055) (lf 10134610055)) (node (lf 15503581351) (lf 1071941932593037320) (lf 15503581351) (lf 15503581351)) (node (lf 14027382921) (lf 7305586267904576503816) (lf 14027382921) (lf 14027382921)) (lf 8389501035)) (node (node (lf 3154255887) (lf 9297942723055982067736) (lf 3154255887) (lf 3154255887)) (node (lf 131403384971431) (lf 1130511268542185492) (lf 131403384971431) (lf 131403384971431)) (node (lf 102762974726248130400518164) (lf 9932505108) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 14020102025498824769596)) (node (node (lf 86321931657349) (lf 7084369466302363254814) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407855638) (lf 891802896575283236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008925627905638552) (lf 14496235568) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3490077)) (node (node (lf 119307280507029) (lf 138550143057966) (lf 119307280507029) (lf 119307280507029)) (node (lf 8389107741) (lf 1130522266879852612) (lf 8389107741) (lf 8389107741)) (node (lf 1990891) (lf 9076897071433748742214) (lf 1990891) (lf 1990891)) (lf 3162451))) (node (node (node (lf 9731907719) (lf 86871082516496) (lf 9731907719) (lf 9731907719)) (node (lf 15637880969) (lf 891797947766325260) (lf 15637880969) (lf 15637880969)) (node (lf 1044949476048404616) (lf 140746616209416) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 909359)) (node (node (lf 783713206245908614) (lf 6641602571436743295004) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1466419) (lf 1130504671606538262) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 9003074038853966594068) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8658067521)) (node (node (lf 1237015) (lf 95669054717996) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 1130517866820010022) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956932425629850) (lf 114362363281476) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3309863)) (node (node (lf 1302683) (lf 105565330604086) (lf 1302683) (lf 1302683)) (node (lf 532543) (lf 1130531063107223622) (lf 532543) (lf 532543)) (lf 15638241445) (lf 3539291))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3490145) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10478164980977407000588) (lf 117659958689846) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516143) (lf 1107994370387132486) (lf 516143) (lf 516143)) (lf 16443547813)) (node (node (lf 9731907717) (lf 94567664025616) (lf 9731907717) (lf 9731907717)) (node (lf 127555698213000) (lf 1130522263121756172) (lf 127555698213000) (lf 127555698213000)) (node (lf 15705137290) (lf 8781713103371979554824) (lf 15705137290) (lf 15705137290)) (lf 16040902830)) (node (node (lf 44531361898509) (lf 94568469331996) (lf 44531361898509) (lf 44531361898509)) (node (lf 16308936883) (lf 936833944711200790) (lf 16308936883) (lf 16308936883)) (node (lf 48934106587207) (lf 10066722838) (lf 48934106587207) (lf 48934106587207)) (lf 17249042624)) (node (node (lf 47832447000599) (lf 7896017206044386557996) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288719541) (lf 1071947981182058534) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321693) (lf 134153572876356) (lf 6510321693) (lf 6510321693)) (lf 3506479))) (node (node (node (lf 2483200005) (lf 3178869) (lf 2483200005) (lf 2483200005)) (node (lf 105014031999119) (lf 1736788) (lf 105014031999119) (lf 105014031999119)) (node (lf 11806492703664571351088) (lf 1153059507812696152) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 15638257863)) (node (node (lf 13624270987) (lf 100065222246416) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416805) (lf 738675560569667598) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712209) (lf 82472901722126) (lf 1712209) (lf 1712209)) (lf 68727329169461)) (node (node (lf 114358941237384) (lf 7896026204447548293148) (lf 114358941237384) (lf 114358941237384)) (node (lf 99517816152213) (lf 16845832248) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211661586583) (lf 9002902903167637831702) (lf 118211661586583) (lf 118211661586583)) (lf 3547567)) (node (node (lf 118209782145171) (lf 116559775957036) (lf 118209782145171) (lf 118209782145171)) (node (lf 11584834534455200006170) (lf 127553751547952) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1843297) (lf 127557845188696) (lf 1843297) (lf 1843297)) (lf 3522875))) (node (node (node (lf 1543577607) (lf 3383707) (lf 1543577607) (lf 1543577607)) (node (lf 15369281669) (lf 698139315229851656) (lf 15369281669) (lf 15369281669)) (node (lf 1468229559387742214) (lf 76974940848136) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 1908965)) (node (node (lf 95118293082253) (lf 85772107743256) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062952877763625100) (lf 1098963530759962638) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16309182611) (lf 7674737325460087685134) (lf 16309182611) (lf 16309182611)) (lf 135805995245751)) (node (node (lf 46731190542357) (lf 6420241643651337650206) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424645268) (lf 16846323828) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1549291054346977304) (lf 107763280150566) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3522835)) (node (node (lf 48932092846103) (lf 7896071250339426730030) (lf 48932092846103) (lf 48932092846103)) (node (lf 9224227824150015983770) (lf 1130531062167699512) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1153045214564942032) (lf 8781713118765142343716) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3293511))) (node (node (node (lf 13356032135) (lf 6715317483540607893520) (lf 13356032135) (lf 13356032135)) (node (lf 127005875364007) (lf 698139315498287116) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638077637) (lf 9127198728) (lf 15638077637) (lf 15638077637)) (lf 139104127590573)) (node (node (lf 87420906365067) (lf 105563317338136) (lf 87420906365067) (lf 87420906365067)) (node (lf 1071952929991475342) (lf 972862741596012564) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 117112149942421) (lf 118757188632596) (lf 117112149942421) (lf 117112149942421)) (lf 139104664527069)) (node (node (lf 117110136316053) (lf 116558836432926) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107859607) (lf 1071946881670430756) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056413) (lf 16509747248) (lf 2056413) (lf 2056413)) (lf 3473695)) (node (node (lf 972861642219094152) (lf 7896071253637961613364) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16980123837) (lf 1130534361507938372) (lf 16980123837) (lf 16980123837)) (node (lf 7047258181) (lf 9076897081329353392216) (lf 7047258181) (lf 7047258181)) (lf 3359063)))) (node (node (node (node (lf 1138823) (lf 3195235) (lf 1138823) (lf 1138823)) (node (lf 103914386137229) (lf 138550679928886) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575583) (lf 1071971070926241872) (lf 12953575583) (lf 12953575583)) (lf 7449944167)) (node (node (lf 1122437) (lf 7822203192758487072784) (lf 1122437) (lf 1122437)) (node (lf 11745468587) (lf 1071941932861472780) (lf 11745468587) (lf 11745468587)) (node (lf 7315431437) (lf 9395634188) (lf 7315431437) (lf 7315431437)) (lf 7852679251)) (node (node (lf 26939175837705) (lf 6715398554930970476572) (lf 26939175837705) (lf 26939175837705)) (node (lf 1482805) (lf 1130533258909286422) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 114359276273686) (lf 65426781003847) (lf 65426781003847)) (lf 141304157438144)) (node (node (lf 84023517546404981246148614) (lf 7084369473998944649260) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288719513) (lf 1107976778201088038) (lf 106115288719513) (lf 106115288719513)) (node (lf 1024093) (lf 118760544075846) (lf 1024093) (lf 1024093)) (lf 3244337))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 999903581552459926) (lf 1753174) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231151800) (lf 1099005862830047336) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040911015)) (node (node (lf 24740957888523) (lf 105562780467216) (lf 24740957888523) (lf 24740957888523)) (node (lf 90673421238057828838834188) (lf 828747553117241358) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6510223377) (lf 91268994875406) (lf 6510223377) (lf 6510223377)) (lf 139104664576181)) (node (node (lf 5570207763) (lf 7896071240443822080028) (lf 5570207763) (lf 5570207763)) (node (lf 103916265447573) (lf 16845946950) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116066455) (lf 9076897045045469675542) (lf 135804116066455) (lf 135804116066455)) (lf 3260681)) (node (node (lf 6715326495144419672198) (lf 1409068) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548443) (lf 134150821412912) (lf 1548443) (lf 1548443)) (node (lf 1585337444088905816) (lf 140751984918616) (lf 1585337444088905816) (lf 1585337444088905816)) (lf 3408193))) (node (node (node (lf 2617368583) (lf 3506559) (lf 2617368583) (lf 2617368583)) (node (lf 1368103) (lf 738675560167014408) (lf 1368103) (lf 1368103)) (node (lf 126458200121478) (lf 6789068426640514777096) (lf 126458200121478) (lf 126458200121478)) (lf 15906726091)) (node (node (lf 774698310208405636) (lf 94568200896536) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 61026184060967) (lf 16845537300) (lf 61026184060967) (lf 61026184060967)) (node (lf 64327135158341) (lf 9445804900524521013262) (lf 64327135158341) (lf 64327135158341)) (lf 1112522164304265398)) (node (node (lf 83418980840614172431630340) (lf 94568603549726) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424767508519) (lf 17180917787) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101272279) (lf 130853024677926) (lf 15101272279) (lf 15101272279)) (lf 3424537)) (node (node (lf 48932092846089) (lf 116559910174766) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575901) (lf 1130537659237564472) (lf 4362575901) (lf 4362575901)) (node (lf 942187) (lf 972891874627551280) (lf 942187) (lf 942187)) (lf 3457357))) (node (node (node (lf 9739988966106397196292) (lf 85771570872336) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637733541) (lf 738675560435449868) (lf 15637733541) (lf 15637733541)) (node (lf 15637979273) (lf 114358336749576) (lf 15637979273) (lf 15637979273)) (lf 138554371817644)) (node (node (lf 96217938927759) (lf 1245208) (lf 96217938927759) (lf 96217938927759)) (node (lf 35737416622125) (lf 1071941933398343700) (lf 35737416622125) (lf 35737416622125)) (node (lf 134704738771141) (lf 140747421515796) (lf 134704738771141) (lf 134704738771141)) (lf 8658018415)) (node (node (lf 117110136283269) (lf 138549069316126) (lf 117110136283269) (lf 117110136283269)) (node (lf 7010591510958326464662) (lf 1153059504323035172) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056415) (lf 114361557975096) (lf 2056415) (lf 2056415)) (lf 3195173)) (node (node (lf 972878684850651272) (lf 9298113875234985246772) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12684992669) (lf 1130538759554515012) (lf 12684992669) (lf 12684992669)) (lf 7315693605) (lf 3211609)))) (node (node (node (node (lf 1089541) (lf 3228009) (lf 1089541) (lf 1089541)) (node (lf 990895282651873428) (lf 116561118134336) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 864796144030826654) (lf 1130538760359821392) (lf 864796144030826654) (lf 864796144030826654)) (lf 7986864231)) (node (node (lf 1253513) (lf 6715425569931664982032) (lf 1253513) (lf 1253513)) (node (lf 15772016811) (lf 1153006726154289164) (lf 15772016811) (lf 15772016811)) (node (lf 7449747527) (lf 127552744914956) (lf 7449747527) (lf 7449747527)) (lf 16443662515)) (node (node (lf 10035389073414974177288) (lf 95667980976156) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64325255864357) (lf 1130538756467507222) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104419557713788998) (lf 130851950936086) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3219847)) (node (node (lf 87421443301511) (lf 100067101294636) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416622745) (lf 107762541953072) (lf 12416622745) (lf 12416622745)) (node (lf 16980386013) (lf 140750776959046) (lf 16980386013) (lf 16980386013)) (lf 3408183))) (node (node (node (lf 11074117765) (lf 3375485) (lf 11074117765) (lf 11074117765)) (node (lf 1315079681447600132) (lf 138553498501216) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1613893) (lf 1153059508886437992) (lf 1613893) (lf 1613893)) (lf 9076870068535266164902)) (node (node (lf 3020038157) (lf 123154966773776) (lf 3020038157) (lf 3020038157)) (node (lf 130304812884133) (lf 891797947900542990) (lf 130304812884133) (lf 130304812884133)) (node (lf 5839167571) (lf 114358739402766) (lf 5839167571) (lf 5839167571)) (lf 1135041812513980628)) (node (node (lf 14161191059) (lf 116558702215196) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 14496784472) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076770979996205891734) (lf 107763145932836) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3457291)) (node (node (lf 7896026205551489900678) (lf 98967723868206) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564827) (lf 882806692436803640) (lf 1564827) (lf 1564827)) (node (lf 141302345490649) (lf 134156257230956) (lf 141302345490649) (lf 141302345490649)) (lf 3178821))) (node (node (node (lf 9597689991) (lf 7084234350616960499728) (lf 9597689991) (lf 9597689991)) (node (lf 1324114369164140550) (lf 891797947497889800) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 13356277897) (lf 82472499068936) (lf 13356277897) (lf 13356277897)) (lf 15772246187)) (node (node (lf 1171471) (lf 7822203197156533583896) (lf 1171471) (lf 1171471)) (node (lf 61026049777679) (lf 85222083657748) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327672045637) (lf 9445408587055846572052) (lf 64327672045637) (lf 64327672045637)) (lf 2056435)) (node (node (lf 99516339626131) (lf 9297942726354516951070) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633159703) (lf 90170355744804) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622493337) (lf 13153894448) (lf 123709622493337) (lf 123709622493337)) (lf 3391773)) (node (node (lf 10330573028832560988168) (lf 123156980039726) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8389107765) (lf 1130512371275055172) (lf 8389107765) (lf 8389107765)) (node (lf 1990885) (lf 9445669823322025230406) (lf 1990885) (lf 1990885)) (lf 3408207))) (node (node (node (lf 1188963496839159814) (lf 6641539514444890226704) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12416491657) (lf 1130504670935449612) (lf 12416491657) (lf 12416491657)) (node (lf 15638143113) (lf 130851011411976) (lf 15638143113) (lf 15638143113)) (lf 909419)) (node (node (lf 711647915559436422) (lf 86871887822876) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1369121227842879504) (lf 738675561106538518) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 134704470204565) (lf 9002893894868871446548) (lf 134704470204565) (lf 134704470204565)) (lf 210014640652350)) (node (node (lf 7822230218758660702340) (lf 7084333445201925619756) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651826838) (lf 891803996086911014) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728667) (lf 135252279214136) (lf 1728667) (lf 1728667)) (lf 3162407)) (node (node (lf 221203) (lf 138550545711156) (lf 221203) (lf 221203)) (node (lf 4362592311) (lf 972886381565771846) (lf 4362592311) (lf 4362592311)) (lf 15906709733) (lf 3391835)))) (node (node (node (node (lf 4630585349) (lf 3506539) (lf 4630585349) (lf 4630585349)) (node (lf 1288046537603203086) (lf 1572928) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 96718788228421268288241712) (lf 1130534362850115672) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 7986798631)) (node (node (lf 9597722763) (lf 98965710602256) (lf 9597722763) (lf 9597722763)) (node (lf 26941055131685) (lf 1130485979371716622) (lf 26941055131685) (lf 26941055131685)) (node (lf 183625824469062) (lf 140746884644876) (lf 183625824469062) (lf 183625824469062)) (lf 9224480056519836713138)) (node (node (lf 114908697059465) (lf 98966515908636) (lf 114908697059465) (lf 114908697059465)) (node (lf 93091568025198314593337364) (lf 16845684774) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415303) (lf 936831191234248726) (lf 135804250415303) (lf 135804250415303)) (lf 3416479)) (node (node (lf 118207768879239) (lf 105564659515436) (lf 118207768879239) (lf 118207768879239)) (node (lf 499763) (lf 114359611818032) (lf 499763) (lf 499763)) (node (lf 16980353181) (lf 130855843250256) (lf 16980353181) (lf 16980353181)) (lf 3359035))) (node (node (node (lf 13221798021) (lf 3473789) (lf 13221798021) (lf 13221798021)) (node (lf 11611185285) (lf 138001057775643) (lf 11611185285) (lf 11611185285)) (node (lf 15369674949) (lf 1130537662861443182) (lf 15369674949) (lf 15369674949)) (lf 197919140266084)) (node (node (lf 95117487743115) (lf 6420169582758764707864) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062952877763674276) (lf 1130522263255973902) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16309199059) (lf 134149948997646) (lf 16309199059) (lf 16309199059)) (lf 1135041811574325428)) (node (node (lf 7748434236364146507923) (lf 9298122869240100470812) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 15838961772) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106603545) (lf 134151425392676) (lf 48934106603545) (lf 48934106603545)) (lf 3244301)) (node (node (lf 31337759301653) (lf 7896026214343152943150) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056371) (lf 936849887965347896) (lf 2056371) (lf 2056371)) (node (lf 141302345441489) (lf 140753461313646) (lf 141302345441489) (lf 141302345441489)) (lf 3342661))) (node (node (node (lf 11208351879) (lf 5829873768000938803216) (lf 11208351879) (lf 11208351879)) (node (lf 12282290311) (lf 1098963530357309448) (lf 12282290311) (lf 12282290311)) (node (lf 15638143175) (lf 7969669054559328321544) (lf 15638143175) (lf 15638143175)) (lf 8389501029)) (node (node (lf 2080497675) (lf 7084360455804573614104) (lf 2080497675) (lf 2080497675)) (node (lf 105015105872015) (lf 891797948303196180) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311307530437) (lf 101165002326036) (lf 119311307530437) (lf 119311307530437)) (lf 14020102025498287898684)) (node (node (lf 99516339658901) (lf 100066161770526) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107957927) (lf 1130512369127571492) (lf 101717107957927) (lf 101717107957927)) (node (lf 190221686292506) (lf 15570108464) (lf 190221686292506) (lf 190221686292506)) (lf 3522845)) (node (node (lf 119309428007063) (lf 7084369478396991160372) (lf 119309428007063) (lf 119309428007063)) (node (lf 95509714830349899516968988) (lf 1044942876092203076) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 133056612319460) (lf 9445705857616602398800) (lf 133056612319460) (lf 133056612319460)) (lf 3293523))) (node (node (node (lf 10268778631) (lf 6641602564839673528336) (lf 10268778631) (lf 10268778631)) (node (lf 101166211170440) (lf 1130512367516958732) (lf 101166211170440) (lf 101166211170440)) (node (lf 1044953874094915720) (lf 7305658325498614562824) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 16040935654)) (node (node (lf 783713206178758790) (lf 6715389547731715719196) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3691421747) (lf 882790749182656534) (lf 3691421747) (lf 3691421747)) (node (lf 9002984002601856041108) (lf 9076897043945958047764) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8657838145)) (node (node (lf 17044108140563) (lf 9297942734051098345516) (lf 17044108140563) (lf 17044108140563)) (node (lf 31339772813337) (lf 972868789379727398) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810525) (lf 118760409858116) (lf 1810525) (lf 1810525)) (lf 3326247)) (node (node (lf 1269907) (lf 7896161326730020814902) (lf 1269907) (lf 1269907)) (node (lf 4228309039) (lf 1130533262130511942) (lf 4228309039) (lf 4228309039)) (lf 16443613413) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p29909 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x72c6b841b78392073c67341b3836e00440d94f3f9b86350c18d8cee9e7b313463c831b18c53b161fd8ec48d7f04cc0b846bb8b2a15542e146738d7e175c35d466f8ce61754337483f8b1e02dc7658661055a1e0e41f88250f05389610a81331c493cee38385c89e73184c31f4f378c12093279ac36d06d60a02799c4e70af93cc632686809e5f1a4c35c4f2d882610541344f2b88220dba794c13303611e163c282d89e4f1eac40e4f2580460aac11c4f23826605da790c16d06813c7e04f80ce8da31b5438446cd8d9a176c3684e3583fa38d42be4f1582b23c5278ec63304d13c6e33e88d88b97165422145c98b9615842e447a790a20e9c3da87a69e330d74425879990621e6278bc6050886167427b84269e2b16742134f13857e0b1c14880cc843307ec10c4f118b46170a787c09f01993c3610081fb01993c2e25f869e905320d44144f09813e03da783c32502e13c1614880149e070d3c12b4f01881a10aa77fc055088d3bf618183c69df70ebc1e082bc9df318bc2ef4ef784ae3bd634387289de709dc15e4ef180e61dbe3b78eef906a1caa417c8170f1f20bc3c74eed8c7a0954775c68710251e2e419878a9dd301cc773c7c110661ca2772c011002603da771c28f05c51f8e41887e29073177c36b86990af9107e1fc841e8e3f20e438f88030b5d3b8641987c09dbf0b8c3414edd84b61a0a76dc6d70d2a15f276cc3150bd2009c11d4ed78bce18fa76aced50226041465b4ed5991204346494ed38d6a1ba2249c13302e503562c1849281a3034400580d49c3b104c70e4ec59d8a16ba768c1f50802060c1104ecf83ea101407182229d730fe475c4ecd8d621ab42ef4ecb87b6198436f4ec987a21614763c5b11d8b108c51bc80710121ec2117c1fd045d1bae28d87210ec910d650e86fd146d05ee36a86e90dd61a4c2ff85de82eb05d4006817a886710d41d484328e2f1cac38ac0070e2e1c52761c653090d3b0605180ce8eeb01943ba4e9b8b6239e637a8d65908a20023a7c8310e9d1dd62978e768dcf183c32040058096043c0028d5881fb17a411c4005821e011c6838005021e04040248045008632c46a28d6305c203f2002c10f022200146ad40fd9ce618d407e81ad089d0016087806d0092012c0218d450c6a116c22c844f1abe357428284510c1e355c3ba8e9b000a34cc26584d319ba3594099803b067605dc37381a11cf13afe279855c9d37000474d4ebd86160f1a75dc30306e13ae61e884229d6f004c0d84eb59066204a759cdf9016e242274cc13303691e76411879c8dcf18d4087806d008a010c5918cb116420b8422d844f1ac6357c22c85050a5a149c6ae848f000a1dd46b08cdd1a6604cc01d8603002a3a6405384cb09a615f46b286e706761afa758c03f00293abe26585449d5b18042214eab8fde18fa754c28f05791d2641a87489d4f2b14561857c8fdf3a9440a47bd8ffe1ef2002c4d5000a00043f74ea5906a1dba367c6930d9d3a8e187839a9d4304d41e34e9f82663a7601d833b02ed1dd630785e7000218fc05b881d04721c7638e8774815708040554e998002179c3078e989d37179c74cc63f1d2f397421e47ef8a8a1fbc41a80b50e9205323f8c8230fe13a5605380f69d2718b431a82e49d23396c5564e83847e0052393c76b0b621c9c40547619d061d82747c67505d112862508e8d8e461d9a70cc6030cd91f6670c87d89d17193433f4e89827206ba743c133035d1d762cc875c9d0b0fbc10b4e83908e2002740c16b02b2005273fc15502ca005273ec5dd0d7139ee14782e89cf335647398d44842f167410b4e778c62113a73ac635089d39ce31a82689ce30f94218473f905e1cfa731c1fb1cc51f5642387d49cdf165c1f68e6d8daa1baa735c8350f7139a640087e7908e1f9a733c75710051c8e39187d89ccb383c40147eb90121faa390c7210fd139660fd8e589cc70f9410c4e618f7a1ffc3b94e5f87c639023cac79510621d6272cc59f1cb139763dc88351029396e0fe820101ed39661f98218907b1e54418883c9caf0a3c1724e558ba61b2a729c5db0bba19fa728c5d30baa19fa727c72510813936056865b1c81392e42288369c930f8c2154e47873210aa722c3951c05390e1bc83bb05d9390614782c29c7f1ddc41987b69c7b38a42104e3b8e461d0c08c4e398f5e1d5e41d87569c6f08f41f482bc9c6b04ec117479390761e4a719c4b70a3538c60a086a109f938be1818e2d851e0fa41e34e2b83e6164c1044e299c1e1eba713c3eb02be109a712c219042a0fac0bb4e23872207b2710c5930db9387e0b381ee9c3b07f40cc822e9c371db4343c8330eed1a1634285d90d0d03ee07d800f01f92036428841f0f671c9c3d947898e4e1e22389c713101a17423c2c7850de93866412884c8f0b213441287849c2f10343834e1582660052118c1fd0461384e25e84fc9c23090c1424e0f907620e2706c7ad1c17211c3b04e09909e1da64048768908b211c4224e0787560dc2702c3931c070f842154e01851e37fe1f482be9bfb108c6fdc845108e1eb23aec3ef04311c96392875c9bf302e405a88889bef17742ea83f30b3e109c10b86ed02be1af210bc1fb02c2085a213c1fb042d1096213839d084937d60f98587079e08226f9c1f507f608826f8c09703dd37be1c083f7084937b632c83c10af9) (ReplayFast.packedGroup 6 0x3e062938f809cc317d411c8e61087940be1f1842b076a0b0a281cfbf0a16140a816c5e91d5540ae2798176a05300ac2f4863d102a3a9411c9027853a3d323e0c02b087a08ec26587c09bef18546fb47978f2e0d72812c0491f813fbe3438f911eea004c7f74f918c4201543438f9104a9408e45a88b7204314f4458501f85c218bc134501d82660b1c79444ed898e1a6c09f44e389da138a7dfc0531f7d406e1c7842aa0330acc3289004a02f102c21650158b5e1e84401501386060cf2808c5411169403e1858f0aa01b0a5c2ef500b9cba1902804c4f70885401e2ec8668a00b028414d5003881e10c2800c8ef1fff15045174ffd89f205da7fdc3ad04313fe619b84f89fef18b42274ff58b2a13ea6fbcdf7107d190e41f86870c853fce4098f389fe319347ac4fef869206d27f6c15b027d3fae2f8843c9fd3061c2234fe78bce1ffa7eac3a906f13ef61f284269f43103c1154f639ec619027b4c305027d3c1e3128fa49da70c2409f4ec98ada170a321c8130c83190c2e686409d87168c1164b5f96ba2d7c2be4e438822390a74bc3bb06f1389672e8ed69bef3bac76b4ded81463b0a423ced70bce00a474b483f809e3ef241dc61504a90c467b48f7485430a84188873a906b02f400a48339ca63f5a412c4131047168c118481f8c463a2a408c599042920260fd8e24900f1c0476447ff8c2a3f523fec6150c811fee02a8fa087b70f6c41f47f98db237b23fbc6d91bed1fd60228fbc8fe701247b8435780aa0d5a3f6c0550fd91f7e09a8f068f6b1b5476940d589520352104c1f30411088e0fa8222841707cc105420d83e60832102c1f30409081e0f98206844b07d4112422183ea088210fc1f5043d1cd63da87348e731ed439c476b8f6a1daa3afc7b50ebd1d4e3da87528e6f202439b47d19012201a3d5c8090fa11d4640487508e671eac39947478ffe1d1a38dc7ff0e351f763ff87f28f8f1ffc3e34719904a1c623e7c8250f9d1d0e41287428f4320ec3d0473b90761cea3e6c83b0f991e8e42387a28263211c098409d908e02721efc82307bd1cf641a873c897720cc25d471190661c42325c81f0c95174640885d08abf1ff42af47a98ff2157a3d2c7fb0abd1e8e3fa855e8f431fdc2af44bb8fba12ea3a3c7df09750f7e3d483de874f1e941d347458f460e9a39dc7a1074d04c63a281308e6b1d1c098409d8e6a027239cc73b01391cde39c809c8e331cdc04e40078e32001a388c711000d1c6e38d80069ebf1b8c2ff8f5e9f3f07ec7cf4fe58b323c427a3c5491e8d3dd602a8f749e171b5c7854f258bde3c92724c40d1c911d760fd875c827f07fc09f469f8dae1a7a109c1fb042508560fd8214843707ec10d46598db21962374c6d50dd108b60fe822c846707f4119422b83fa08aa376c6d50dd938861ee8e209ce7019c7394fe387760ed41b84fe1897a14c27efc19100290b1e073801485830b041d682c69fbb0aec1e34fdb80523f3a7ecc01301953ad632686688eef184c3bb8eb51e7138be2088e2e8f830c3c0bb47778eee1f0412b8447069214140da4fd78c561b227eac2cf1dd93f4e0148ed71cba3f3a3f4c55f0fd2146a7e8c5e71e711f8641d87e09f9f179c7ab4fcd9c721072367c63306d21b3a73ac0651ce93f2e76d857d027613227e4c0671ce93cce09b857c89eb13d47994fc78bca18fa7e2c10300e53f0e031836d1e393f0600d81cb00e93efe28584469063157c3f4c7e910621fe27dec6151ee13eee051857c9f7301842274fb78bce3ed6307863c9f67043c0394fb18bca3ce27c3c6930c0a3e1a7d7c64f0af9207640e87329e4f3c9c399452b9dea01ba292c52b0a491cc639882f70ffe1e42271c4e30af920b630b86490d8a203c4164821906a20823a0c8330e813eb63c582f69f5703fc16482f69f53004c07f479f908e1e7c1d34fa787d20d127d2c6930d913e862858fa09f4717dc03b4fa18c423e843f6c34d1ee9140e3e088330fda151227fc4ff0ac6140a7ccc0551f313e867b484469f3f167410a478b8f161dda7cec34d04ad3e6e1b581b2865f0cdc27986bc864b0cbc19283c69f3318747b480789f2f0cdc0ba4f958a0a1b327c9c361078d3e4616480f886af0d5c7aa8f751ed33da43e345258a4a15f23dcc8350f7214e27c7c1a103d93e36025861c9f171a5c1e34f898dc61c1a407c835101e1742415c83310553e1e27b83370d793c0e00980d280f3187c78140778c9a19b2000c077000201e27c2c01f08793a660ed8e989f07188c3414f5d9eba19a27c0c52d0af93dfe3ab87629efb0a5c1e34eef9dde1ee27bdc20f02f13de600f85389eef187c1ab82569eeb188412b4f7388360be277bc1c3069a3bdc03b4f71859a09527b7c2c901fd3db601a84928c3b187428484468eff20743bf4f6b89e205ca7b4c7ff0ef93d9e2f1863e9ecb18ac36985dd0d113d8e77088129ec30b3c12a4f5f8cd63d762ee86b68a7317c4269843c8a6f14dc2b585389eb712f429a4f598d2618142ef4f5789aa10f23a5c3570e9520763d5881d0c753d5630e8515088d3d4e79c804b1ea3206c7a7c07506ef1ffc398437586ea0ecc1bb4f4d805a046c78f4f4b801a00240d74f49801206c23a5c61500a2095a1a3c8230e950d0e1a383ab06853d1e2ca8f458b42170a7a1c19b0b4a14d27a0c1610b3a13f20dbc1b719be)) (q (ReplayFast.packedGroup 6 0x2a042478bd8a387115c22a8282a383047c07a51bf8096184c8dec5e720c53aae75580fca37707fc1008014a3730a9c53751b7840207fc30791b3002946d60808e5aa367005c018803b1486299c31e881b06ee46c40e4826b14e946c610081fd00020d5408080f714c946be0c2821e8f6b166c1f687b4a35b02e410551ab84b20e4414351a98952160c05c820b218646428d3c6010bfe13e28d2c7010b0a38f436f51a38db2194c2be51a18b0e438a8cfce59006a45328cec1a5035600528cdc1f30b0e1e828ccc4bd0a9613ea8cbc2610505465619d915ea3270a5417451918b061252359c6af0d66177a8c1c28b01ba460a8c7c4130b4a06b4117518d8bb6174c35e518b890611ec313844ea313104c0cc822aa30f16940cd822ca30b16940cd822ea3070bc48c0c4070cfa1e128bfc413035208aa8bec58722de45ee73385aea2f312b48bbc58722de45d673385b0a2e7088c8b8c7610b5d45be1ec80b3041545b62ed86bd1e2a00528b5c25905cd097e12f8374a2d3193c243516780fa049a8b2c3f30dd1458e25b853f09b544ce2cf9132a29b167c8a65161812204a28afc6070499453e2cf914e85d7096c13f42e785d60ed4173515d82c23e7a3c4c3eb0f113b2e2c190f31d95456e25b87a2a2b309641ba51578b1241628aac19f03d9454e2fe824ca2a31664713514f82be45361f98426a29716842a885c2a277165c89d514982a2451e262813ea28b1034723514387ca406a8a0c3e70e0610c289fc4090de91e260af821285b30b643c484a2a1fb050487e513d881a3912370c3d9219a1a9c3af88430dc10b562ff82d50cd944ee3818e6c863b0a7c18e513986ce018c743442f87c210ba747c0d71d1d1e1e16c87690f0d0c4e189820ca18b1654862513784b20b9289ac6070c061bb2370c6610b1e1b82899c3f31cd944c62c78ecaa25f0fcc10b483d8d4e20f2896c5a10b8d44ae2ff8076a2530994795512787fa1bca892c5ff0cd1406e205901aa2470f5c35386dca23f031488f5121847a0cf288fc0bf0029447611e827ea2370c0c1a0511984be0dba714ce290dbd445e2cb86e8a22b16643ae8427006a03040a88014907b0f5c41e86dca2271e643b251118b32109a886c3ef2219443e260813e8fcb1d7c3f2510d8b3242f2885c0e3044944261cc807f03d9441e11e9103220b1b8c15f5103847a0cfa880c3e321a543fe0638e58a1fb1a841a050fb818e084a87cc4b10b9143de2d085510b8943d602f8014a16f175c85b435b85960d6a879c8410fa216aa878c3370ce53a3674684a2a1df168c70e47a78d860bfc3d350ed87ce434a865c4152195144e071867d09461f5c3ed87230f421dac42682250a261bda875c703147143a633e86f4a1cf0e6472450e58d8628ba871c145041120f641e831ea1c31bd43ec84a2a1bf0d141dd82bea1bb10ac1da82bea1b705b421350d98cfa276286bc67d122d435633089428f4f1e9c37b50d3881a10c2270c4e10af943462cc8fbca19f1b0c37950c58b424312866c3d30b1202e40a5820ca19703bc41150c98aae16542e250c7873210ca862c5490b891e263c487daa1871f3c3ad47eb8fd6213a860c7ab108142fe243857ca17b031c10c50bb871a10aa85cc5ff0d7242de2ee8668a16b102c1c38e02a1670e3421943218f2a0c82858c661147142be0be86c106e542b612c82e29cc716647314d1d81c6276263fc599043131763a1876698b3347462e805500a6316262ecd1d18fe014462e4d1d808e01240258d1c9dcf012431080751dce111a815c5f520891d160ec8f2886ab0114084806e86a70724821876f00010a8e09981dd006a40aa108c03502f207ec108857c83171cac3948ea50d0e3b8411c8f75088e0a8c14f835506a6062c3a287190e29385602e8e14a157045400050a98c420952853d045021e3bc2852c3770001428e09a830ca143017c80f509f89e63a727d4c05d1f5206e284ec01d021e3bc483b509b8b4a08ba84cd01f05c206b407f5097839e001603a8005000142562f4863ca127006c7e08eef1f9d424601b81289fd713647f5508f9cd6007c2f3843d0b12128c39187a4a11b185431f47818c2a3b5a16ac5dd0d790b4e1f2842a855b17a400e8615008a1cac3948ea50d0e03f411d87f51076095c17f83d305a60b543cf87810559422e00d8f56a1130c5411b50878a42113a842c77d06ee01ca841c5f3063601bc840c76f04751f062fa87c0a0ff1694118507d824e034283dc69706190e1620d83849ef700d47bd50798a5a113a83bc5e9208941d6304803f088541ce81d8000a0e301cc81dc377207541be309801d20db17a4831506b803e01d2834c1370991419e2ee85d50d7941962f4860f1d5641127e2c019008a3f12831c81d00e541860e78000a0b7179c82d505f8bea3d5a82ec5f504720a7478f505b887a162425b9059892a1f3c3d24f618c363d8282bc61b0fe5415618b9054a09b186c00c8103209941562f9823aa0a70c0c1b9505189aa3982827c61b0092042c826c2d7209701cc824cef504a9411e02b811b013e3e42822c023054a08e2821c029062a08ea7cec0511f391f8e3f187a8a07b00ac81e823a905f0bdc4178640a083065409f503f881a381281ecea5102a3ce281dc81b0c8140e62ca903789f640d62b585c2a06700ac2fa8f57062a40c63df871d0475) (ReplayFast.packedGroup 6 0x73c0e2804916b22bdc3c58b54a13317a483b87ef23712c9600c9077213a41943b9804b00920ddc3368b250c9a300284bca9516d642748328049008a31045c791b515913f4e0008005022a2a02522cb21148a00ca7cbcf970c5e18ac5c74f97988218cc5c34b259f2e18b43188c40962b012c2234a45a076291400f90970bce2c5473588151f6e3b5c8dc8f390c1a18545928f9714fa30046038b771f8a0da48508ab69f2f14ec2b885770402113c7cb8b8f0a6a310454a90991f8a2b227cbc7751d162a3c8ea8b10964b3a2c5e54b15803e179c21b8fdb087a14e42658b251fa6043c002807303762c5402481fb17163e5c5694b159fa600140e281bb03fe08041358b150082005258ac1fb03fa2c527e9c1fb14ce2a4c19b81750376076c03a804714d12c5689c8175066e2c52530c1ff03f600ec0b94a45a12e290c5298fd30c1a183c308861514ba2984528836904d2428413582c9148a293c08282a5105d3f4e01285e703fe07ec31f8fd3102a291c7358ea5087a14e481584cb14be293c19b803b02f1425e2f381ff03f6425c31f8fd3102a206c7358ea506ee476c5218a47004a40ac21e8539149e132c52f803b067605e284bc60d0c1e47743958e8b212d47760ff82011cd63a947ed864110360ddc8ed8a43148e40ac527803b0029476e00f81cf000a46c284bca5d151e007c84b51d78c9a3be27fcc1ff03f615a42bb81731ff205c28eac1c5000947460ff81fd0a4206c28e2c5e70bd22e5c01f8b56a373184431f4fcf8dc60f041d78f5f0ce63c9612482bc96cb012c545c1cf00e919ee37e89f680672c840198b3e80df011c0de806e806746ec33d8a4b151600cc2478b289517005c5218033006200bc53c8a8b14de299c5b28a8908ea47125b2c0fd0ee61ef42448fcf150211cc542467b8cf629aa39fc04b040207f407f82e115d629c233dc67b2376005c0878b6523a246e4025873f103a2b048e582e117022bae31091c8903b012c2f1861320c51cfe025810f0552005c04d881d091e2f7c01f803d16c62bac792876d0ee21dcc388873f06ee02ec0a1806e903b178c309881d1f8946e600b91d5021e0aa45fd91d70e561de43c682f7059246e401e8adf23962adc41f835516ee06f40e4862f04d22c0c8ecc3671775475e2bd81ff0ae215a42bb82011d4a3c945af8eb12371475610081fd08a247548eb80ff05c2123c822cbdf208a2dca8ebc48f156547562478bdf23a740ec7e251d196ca043c154806b2376005c1d783c1058612348e28c0d007e34e483b876d0ee21dcc3c7837705ee0b248e58123157201148e98354a08b012430a91c896cb46ec00b8b650bde41148e8804b214d474e00b81fb10c212348e280b1007a1c440a18ae2a3a312348e2845517e941165b285ef208a1dcc1bb867b2376005c10081fd08b6429c7e2804b00922adc7da8b76a373123c5ea51b78836267a5b2c10f055246ec00b83af07820b0c0ff85690aee08048db8b651d6200ec2fe824304f246e424791c5176e2dcc56d81c9009201bc394868700f22fb434986bd08e213ea8dcc48f176e2fa456d8319131146de1378b64a36b08040fe8fb585c203fa5b2cb65091e119c5ad4b65891a34e233dc3c1076e19ec17482c9237608040fe8b65236e005c7da8a43006600c453c8a8b14de17b417b82391d4a1e327dac2a905ee1e34752848f1e4a3ed401f8033149d3ed652a803116b52d961e083b70cf60b9416491bb002e3ed45458b650bde08e43b8878f05ee0f041db91b505d13ed61e083b70cf60b9417491bb040207f47da91b7820203da7dac03b0592005c7da91b72371473e1b38f4aa36f08040ff8eb100e61cb43c782f7055229e42f691b704de2a228dcc2c9151e0aa4137882f18553ed610081ff1d623ed4000872b0e5a39ac3c7804b05ee0aa453c8a6714fa17b48458a8508b247127dac047009608040ff8eb103fa06ec8dc81b1035e3ed41b38adf03922eea7dac047237209ac7da85210392073c57351b994d2123c57f4fb594ea123c5db4b65802e2a2c537810f05ee1e441bb848f16b600f456880050ff307fc0fe81bb039206f45ac8af70f170d9c0d7467b8f162c6433d878b16862a2c79287710f1e46cc10081fd01fe2a8a33dcb65075e0f0416191bb0f162d0c54585690ae215ec2bb87f9002e29bc52185ef04721db4343867b14e21a2e0248f608cf7192453785ef002e08e475288150eda0ebc1de8fb5151218a41398a750cf647148dc87130d16177c2fc8a9323830cfc18b8988a373186422d8a7c8cf729d453783af077a00f42fd8a67067a177c18a868b12e619ec3894b6594d646ec019878b16862a2c10081fd16ca3c943b8878f091e47148d991c1156546ce168810505ed2d96019848f16b51e2e5a191bb007600c410081ff1d62005c5b282a9091e295456d810f23662dcc167861b00920bdc3c58254a36708040ff8eb104d609bc5db8bdf0392183c7b38f2700092d9601d8031040207fc7588a791486299c2f68b6514e209bc544860f23652d9610081fd059e186c02482550ef239ac8458a8501fe299424e849b14fa11645404a8b96ca46e45454b65854a0aa45b251cda39a0b441668b86a39b15ec2b885690aee2aa41678ea6a39708040fe80fea39308040fe80ff1cb60b24080904aa38f0fec21051c5a38a12342448a78a38b))) (q (q (ReplayFast.packedGroup 6 0x3a9413783c1075e0af45ad866f20aa1b8c5f44a638082298a537cbb7039e2f6a528cae7039e2b62527ca510082293c531c45514b2290c2458a5494a32c8402091e3149e00cc2fb83c103fe0ebc1008a6314e20124528866b00e61ca43438f6114de2a3a5fbc0731dea3d82592c03d15c514ae024852b1ec1298e590804123c6293c01985f7078207fc1d7820114a2298c537c64d0cda3a0c15e4a638032298c02480730e521a1c7b08c0f09162f92529ca5314c72dec52fc48b16e5294e00c804900e61cac3948ea50d0e3d845b3902b17c9294622a8a4f8082147c0ff8201151230342458bdf1d620a0a020c51f00822cea523c1ff03f600ec19981e302e1275e5c38b77136b12745544041875e0f0402082bd03fe0804741497b85ca472a335c019003e29e2280c3af076e10aa26cce7d0cd5010623384d90ee22c841e081ff03f60edc2b485770402005428089b508e213e4139827905ca01048e591d5239a25ec1c9839902e925ee019865b03f625ec4e4891711260f3425891a913ad26d6280820103fe005400b846709b21dc459083c1076e26d4137803b05ca11c422d91cb23aa294c527872b1cd629445238b2517b5293e0398a4f00962eea529c0010e5639ac5288a4717ca47645ea4a51980a30f424e8ac6948f3fac7bc8ae6936b15a41d78501040207fc00a801708ce136459081fb077a15dc020833f08e213e40ba81bb08e226d45378b5b16c22da40028eef1ef126d68f0847108b626d4527872b1d4a41545f4902b1525140610081ff0066005400b866f08ce13643b88b2107820edc0fe86e308e2116c28091cb05920b941378273136a03dc0808a4f148e2c62527c0730002012c0e78bf6948f1cb43c78a471ee62a5a523c72d0f1e0a9417b49b594ea2eec5db8b59009617d48534501824211c42b880330cde1b8c2b485c5096513663b88a4300662c843378a5d07820edc527826f05ca09e41378a51059e140437184d88a03294c1d783b714c610b420d89c889b3294c52a85690aee297c8dd803b0486291c28084d9063226d2527cee9149e0a94139919514a60ebc1db8a63085a46da8caca53149e0ebc1de86e32382297a774ca4f054a29741e083b714a20b94167897a94c3007400c8a6e919f00ec8ca47718a3e1dc459d48c580963ba47c6478b8a0a2c523b8c81f0065147e59081ff04021e2c52588c51d621dc400c810f119e147c530804b00e60ddc40d91b0a3bf3edc8ecc49d156546c65a18fb71651147e3c5851f08b22cda84ccc1d1f6e2f6a832c04508b22af2530c10f003208040ff8eb103fa30045ea8fb70bce205440d8e6b06ee10f40028073099606ec024804714c22ddc5818adf035e07248ec48cf8f16147c46288cf14962c843b8810f003200cc83284591d1618343178b77009247240398ab70e52425e34387f4a0cb231410081ff1d6218e484c501f8c5a19fa7dacbdb08b22f52467ca4b16421e2c4628771021e006402590708ee32a1459080330ee2479a462c51f1642292c3c588c50032043c467901f08b247c45b048cf8c26012c837807316c20ddc40d8ed708ca2d6a462cb21150a11648ef87718202396c8ea451f9642292c3c5803323c61dc454291e523ce29bc2f4801d23620ddc40d863d0c1a184428f90968ee32c8452587711f6a08040ff87710066180c00a88c50c9a08fc33648c5840207fc3b88eb11642292c8f1878b20ca23142458bda918b2c8452591e30ee208040ff801500763ac411a803303f647b456d8be523de183c31e85e517d247ac4628603048608fc33685dd0ab21af2462c8c5047e02e446751eb837606f48f551f5a3a22bfa832c20103fe3ac460591ed17b11dc65908a4b23c61e2c832901f16321dc48f85065803208040fe86130096427469c849709322d9c55391c901fe0b845aa501f8c7215ec2b885690aee2d7c84e9065009201140238c0116ee2adc581901f23e70d9c144504597aa41bc5ad4fb58032478c31c81ff040207f475891f317aa2f6424b849917ca2acc7da9044a3e7006424591bf17e947c684e90650092011460e8b7f236a2af2057c0af0e2147be00c881b06ee001403781bb23d747448f551ed803247bc40d837723da122c002806f0376474458351ef9f6e3b5c30686110a3e31028f6c1ff04023ac400a803b15c6122c56d51eb83fe080457b8b071d6247a62458afe8ee300641529077213a1dc43b98045008e1e3c1bb82f7000a0b240dd91d123962a728d8d1b100e606ec02391e8a3cf47940ff82010c063ac400a8a79002e00ec53391e7236201bc0dd91e9a3a229a28f3c72b06ee39ac40d8feb1f6e3b5c5498a8f0c2218543268a9514e21a4c77c51e583fe080453e91df0c26012c7588a79003e46f28f1c115021e2a028f0c10f14d5477e5378a7d20df012c83751dd80e6012c59651d58212043c5324a4580aa1ffa28fc51f089d1b3e28f86ce8f172c840ff8201148a1e2c5218a551d62293c83b8ea5102a19023c5c78b16514266019847f1ff318b47454b258a7606ec0e781cb176e2b6c01d8ff88f172c8401983c103fe0ebc0fd82011d620af43c58a6f0bd20074320881510363a941bb823b23620c3c0dd81c5039629a4533803d0d7d1e2e300878b21322c923c5c10f040207fc75886010f160ddc40d86e700ee2d9a3c5c01903fe07f400280730376) (ReplayFast.packedGroup 6 0x3943988bfb14fa474c55b47318e62039400180430e7e22443098aa900c629e400c80730e520ddc770881b15022a747df8abd1582293c561846523bd2b060218063153a3d545648613167e180c3268ef9158e18f2540c00300c62cfc24c849d15022bdc5884a818c26010c1278b3f1eaa3efc7cb8fd115822a047458c1c9583093c7cb8b3f17b2303c60a864d1eb23ec46094a81849e3e5c59f84651d162f9253cc61303e229945348fc50e561ca47358ee1088e3efc24c8a8515021194335905b14f12aa6309800300862cfc1e083b705c62aa4335801914e6299453887f5093a12643be8a8f15021f1c3268465088e1a0c542850915292aa61db83c105c601ac00180690c26010c39f8b3f0af615c42b4857703fa01cc39486871dc2111c2828ac1155a2aa47b08f751d4e0d2432681b317261a0c5644b9380e61ca434388c500f22af40ef8aae9583184c00180430e7e01cc3948ee1088e141434383b707820b8c0358069167e07f424e8ac1175a2dc43268f7506921a0c0d98bb3118a01e45d181df17252b0641f868513ad224600180430e7e2e9c5448ac1003201cc394868711222c340318b8116c718843f948919582000c072806b02fa22440344b0785923cc2448cb3f093a30ac317864d1db91cc6072800300861cfc1e083b714c201cc3958ea50e62224412d82e28e632fec5cd873101fa2d72448c00300d60a0c131873f11222c1c8378874960f3cc459f4891800601ac141826300c61cfc0218a61167e01cc3948ee10e563a945d38b6315122b04586902b214e12747aa8bdf0be630ac6198ff1185d21d6553849d16cd0396001806b00ce0a0c1db800300c20f0403382e300862cfc0728eaf08a221d45d68b71155a4134539487590ea2b0c5608aa91fce2aca43acfc50e520ddc343881b0a3e1fd482b8c2a8a3f2e045c38fb716e50396035800300ce0edc03083c105c61cfc0918fd300c20194033804301ca2a245868ac11702147c7b740e58086019c0328061013607f481691cd10ea112c44880e515522a745618a65030a006429540e59f8a126c3949097170d026e55c8b0715022dec7e2801901360b34072502d967e1934301862d0bbe01840328067008640b45548a9d14ca185400c80730e520ddc343881b0e9618f45648ac78bca1a4c563502d80ce3f143948687107e2c727e2cfc514d53f4e1db800300c20f0403382e3167e2dc45568a73173e00648278bad1d5f1934340c62d0d012bde3178e8a8f8b18045b0857b03fe15c42b48577040200f43a0801516be018c3098af7038a142c7df87c50fe23abc2214fcf8236000a7d6cf0d00053eae004802d00053e0e1d785690cde19b42ff86e88d0718ac3414f7385921a1c12a4f6f80323f1404d80e581ca1ca21a6c2cd03860d341aa8f6b9dea0942778c0391e193bbe1e083af03f6080406680d1006e0afa3a0c1ff0402019c00a47118bea00ac77882388313070c00040e58e821a1c12880e503121c42774c61520d939f603091ca9cbb002407f4c0d80be03fa59bd1bd17b12c965cf8c0f1ec22dea575cc0116222e1c3b88c1c95cf164c1ee86de95b32e7c24b8b9a94df38342104a5d949e126c52dc499180129663d7841c94af126c5474a559bf221ba527c57b0ae215a42bb8ab91d4e125c55b4a4383fe07ec7b54a1d9e4e3d9a4bdc2cf1f5a3d823c8c2a905ed1e3672e8fc68ee307142858ee68e7f000c5908a6b020a043c55180571495000e001808f23751cf681690768e6315ec2b885690aee29f41528b5e8a3f2b041668b8085f72d541668aa6846f19347c140bb96aa20fc5b1404187820edc4bd400387820edc10081fd00820bec0018bf50ee2303c05d82e501fe127455c40bb8082000c52c82fb17ea295459091e31502147c50e81ff040202ec69c8273177e005402582a500e6429c39585f51d4a2f648448b2481772c84020851f05f609bc50e403387820ebc7d1826f0579000e5218a551642147c02082fb143a00cc00180bb091629f439f8a4e81772f54025849709322f94559864d0c461a0c1708aeb16e5000e5218a55164201048f1851f05f62874019857b078207fc1d785710ad215dc1008eb1057a3e8c527873116be30041528a5b0f1a1e4439e8ea506ee08dc0398fd3000602ec00a8145007a2b7a398c57b0ae215a42bb820103fa012c24b849916ce3a9c15280ff00e60b243984a4f949e29f252ac1ff04022984758866a94872c8428f804105f6287401983c103fe0ebc1008a4314ae122c52a8eb1057a3e8c24b8a5c94c70e5c13f4a5b840207f48d982f71ede2ada527c497151d1cfe24c873f14c928765448a5b181a2fec8f1804b003207fc10081fd09162f7c7588b63054a01cc396878f09323eac56042fb8a3e2cec52782731642010453191e308be115452783af076e29bc2168a1d05f62efc54bc48b176d0bee17d8001039e2cda17dc72d0f1e1cac75281fb05f6106c5f8902b04de2db217dc93101720bea50ec5690ae217045408a75150a2a5c20d85a9143929be531845f0ad2115410081ff002a005c59080330aee29bc53a8a79150a476c3958e6b0a722a4c3718fcf217205bc27d4a6f94c6117c22a8a4f00822c845378bd9177e302c8ed872b1d4a40ac1378d3894df2c840208a6308be115410081ff149e005400b803309162edc5378fd30e56)) (q (ReplayFast.packedGroup 6 0x1ef400487c3020204540858e908f8702bc3de80350012190c05d87c300e60004024804703762b4c57c91d103962dfa3e1c0af0f7a00dc01a80390c8602ec1bb881b0f861f140248ee88f8b0ddc40d872b1cd62cfc5b9851f15a619343168feb1dae2e2c30885ff171e1a4c2ef47c396b61e045aa47bd81761d0432180af03f608040698f0d053a04043de80fd0ee60ddc039804916391ef67868101167e08040fd80d305721d045ab8b55009201cc39486870fea1ef441d4643817602bc59f81fb0402005c00e87ef0e820454069829d05722d54321882f0f7b290c1648e7c81cb2d6c56d8603057209341998286817702bc0358b3f01ca19343de87c3002e007c00e801b148e02ec25381fb0402034c15c8b5b15a2180422184f1090102ee59f81fb040229e406982b91a722d6c56886010886119427b87c516d202ec7758fb08f8707ec10087c311220404066489191221f0c59f81fb0402291402580730e563a940698a67053a03f453c4a67809601cc39486870e563a9459f864d03f615a42bb820101a60a7415c80fd237e34e405d8b5b0c5e180422184650cd21f1476684fc948b2cfc0fd820117ea3c3408e80d3156e0a7415c804516ba01cc3b780fc91231f0c08a88910e564772448c115167e15ec0fd85710ad215dc1008ea511222ca4069829d057203f48df8b5e91230454253806b167e15ec0fd85710ad215dc10086010886034c24084ef053a0ae407e8b5f16d2012c30985e520c51f0e59f864d112200dc01a8009053a03143e18ea501fa2c623e1ca4503fe07f439587c300e601d408481bb165a184c22385051cb606c454c81bd1539291610081fd009601240228b77156e0b8407a4891806e00d401c81fb03fa034408088910e5601cc000804b0092011c0dd8bd515be2d745bb8b030bce0d4c8e78bba91232cfc752889115b62d6c2f4823b0cda0c6c2ff8be8912339ac59f91bf15be3fac60285ff0cd91ef659f81fb04022e6c02587bd0fde01cc3958e6b1d4a22440698039006a47145cb8ad7087a3fac2658baf1ebe3e0a448cb3f053a0ae407e8b568fdf07ec10088908f7b012c0fd820102021ef400b80cc8f7b04040fd8201019a040430980ad03e207ec01c8037172e2d5c068829d01fa1db43b98ee10f7a111c255905a81cb02bc07281010fde2e6c5d6804b1e1a005c30980ad03e207ec01c8037172e2d5c24b80d1053a03f43b687731dc21ef452247ef820215ec2b885690aee042408a87ef14ce3a9c78680091cb5299e30981fb14ce3c340688017007200dc14e8b5b0bd23aaa533c613009602b40f8801f1f6e20544098e6b1dc2291682d84468fdf07ec6008f0d1de2034400b803717aa0a745ae8fb70fde03f2072c0af03fe07ec0fe80e514ce2914600860f15023edc2f38815103639ac1bb843d00e600042658043008e06ec58181af06ce2eec0e48f6d15bd2a0659f81ff04022f5401c8015148e010c8364a45967e07ec100804b00e61cac1bb8ea510362a045448a4501fa2a4e14e80d29513184c01c8ed717c92a0659f849d092e3edc8378a79007200dc8224a7983f6080452180cd01a60474539c2b91a71299e59f81ff0402005c00e8a45148e127487a8a42948f15ec0fd85710ad215dc100873116bd29160fd82010e622d9a521c1fb04021cc45534891802e22421abc11d1cb5039605783c1076e0b940728b9b175a12741ab8aac912300745ab87318572034a1abc1fd15b2047407d40e581ca02bc5a1804903f608047b0897b0efa0a741bb8073002e034a072c0af167e07ec1008b7720de2d5415c803701a502be001873f00860394398805f00ba02bc1ab889114e22ddc57c8b870032184c24b807316f61ca41bb8ee110363efc28f846516fd2246001873100be02bc072835700ba010c39f8615148619ac00c801b14e629f45348891151e299c5228ef70bca29d47c38a9294871854001805d00861cfc039872906ee1a1c40d883b14860b3c5cd8afb0ee22b645d184651dae2e5a521c0030086185439f80730e523b8439583c1076e017c172805d01ae01ac0f881fd18022c4457584470a2203ec09484a708ca423c5f243578006010c39f8ba715122e04615801917ed02be3988b3f0c9a000c02e805f01ca010c39f8357015e29f45bb8b03003201cc394868710761d2c1648683180d02be39f800300860394398805f00ba2cfc32680af06ae29ac06b801900e61cac39486871dc22bcc3098447094e2cfc326867503e23d547df8511148620ec16486831846423c2328bec948719d459f8f971d150d5e5fd8a8917022c3400c862106ae01cc61987291ee61a0a057cb3f0c9a000c398805d00be03940578a4317f62e0458683570d0630ca521c0e50e62000c02e804300121cfc523877d06ee1f1c03980010cd6006400d81bb14fa29a45338a430c263efc5424a4781ca1cc40578b3f0c9a000c02e805f0d06291c5bb8b030e96301a523c0030e62017402f80430e7e29e2057c00300ba017c02182c901da02bc5fd8b77150220ea057c00300861cfc0578a8917020064310904a815f000c021873f00d607ec540883b16e229c457c909d00322d544368073050e1204394872d148e1e3c56982f7025a02ba540c00300861cfc3be837700e600645354a79912200648388b81161a0d5c619489194d229c41ab8a948e63) (ReplayFast.packedGroup 6 0x2be1a984451642010405780bb149e297424e8c0e817707fc10090f4815f012c1e083b703fa0b9405d80fb020201cc3948687015d02ee2228a4f14ba02ec5bd4437822a22421a9c06f103e2cfa18acb3f00de207c18a40338c4619341e083b700663b7a18ac04b0e7e01cc394868700062c84037831503e2018c1a985cd0c322a3c853826f10e90d4e02580730e523b842bd85710ad215dc22383531d4e2c4424c850b181e11c460e4353892e127455c8a9d08e2142c55e431580961cfc03987291dc21a1c001805f00ba0c542238353092e3d845bd8af908e2142c5bf43538006017c0fe83c1076e0b9407d805d088a01ac575847102510c5630c8621170d07c622289d7239a42a2057cb431ec22c72020cb210012000c01b80350072005c03780af008207c418a827306a6012c21b851f0a560e1443a452ba3b22f9228fc009000600d4577849d153110de5e5849d155d0e1617d81c91e9e1dca1a9cbd515be2d7455b8bbb0bea04241a943158012000c05781f1062a07f47844315823a2cb45998497168507c603780410c523a2c59f404183e202bc59f806f103e00245bb8b87008226d20f8c0af001201bc59f824f009207c440f8041239a0c5439486871ec209543108c00862b00240018035002e01cc03a81090f8a072c55e41f1815e2cfc0378471103e093c00b80090082293c05dc049049e042403987290d0e3d8452d8b24815f0024001806f0176116c22f80490c4e00dc01a8039002e002459f85f7015e07c45688ae3022a01cc3888729053a1a1c7b08fa315dd07c60248037002e2cfc0f8872b0e5239ac3438f61062a04541c2908b16c23074388829d1f450e1601b8b3f0b9a17d412a8b0716cd0c5669c905f181507c60398fc1022a302a057c049167e2b6c5ad8bd917b602bc08a8fc10a56420c3948be517d21a1c32685df0d262fb430f87f323922aca05dc06f08b62c740378009000600dc01a803908be07c408a8273017507c60378009000600dc58e845f0072005c0f88273086e072c000872b0e5e39ac752879d062a2edc82f8b58862b00240018039006a00dc05d83af077a0cf42bb856909f6005c59f831516b613547f58b69070a1b8c85c4385875e15c41db8569085a17045b6841b0b52284a18acb3f062a0bec8449055053a2fa47af838517e110de5ed8b6117860d5e2fa835285f717d482142ad855a21540a38864855b052c0a4885283e300240018035159903963df8733000102ee5ec8ae31a722efc8198c0a815f072c5ed81bb037a47d203bc037002901be59d80af00d62cfc0fd82010176190c0378017003e007400d874101ca034c2288a7280df190c05d80af167e0bec0f8806f06ae07c459f84450e8246d401c8035006e2acc5ec8b9715b62d6c02281091f6a01cc0e5872b21063a9403b8be880df02bc05d864305f607c41568741007200d401b8b9700de04040848e5b15650ab605780bb0c860bec0f881ff04020ab475884511a72303c5cf8b7b0bd21ef2156cb730d9e01245cb8ab3021201cc5cb91cd0a3d07c659f80ad03e207ec10080090086019c03080d31e1a1fd415c810108a22d6c0398b73055a2aca17dc0bb015e2cfc1e081fb076e080421b87bb0fde0024021806105c63abc78680d302020a7415c80730e222d5c17d851e8feb2e7c3fa8b7a86af0d5c5bd80490ff10d5e1e083b71d5e0d5c17147f98c2a1fe23facab9021242143fa47f9967e0f041db8eaf23920b8a3f7c7bb015e01ac8dd803705051f0e08480728a3f1ca41bb8687103620ec28f47bd80921ffa367c0d71cb61b3c080811d0c1e2dec0248b368f77190c05d80af00ce1d0401a87c302022c8408487bb1cb62a623ddc7ef02021d0401b80670bce042436787bd0c1e205440d88471d4a0ddc26a87f900ea396c3dd47ef8e8200dc01a8067236a1f143f78b9f1123042455c47ef820207ec22c80d1053a1fbc022810921262e8a3f7caa720a22af23e2cad702122a623e1c0af01761d0401b80350c6a179c59f88910f863edc7458aee8f8702ec3a080af006a00dc2f3889100ce190c03581fb0f861cac7358ea51fd63f6c3e291b50fde34e407e829d20f91fbe59f845916c2308403bc0fd0bfe0a7403b47c5886e3edc84c8459181d1f0e3a08035006e179c448806700e6000402281cb0f7646d43decfb70d9d1eee022906515711b3e2bd85710ad215dc7538357181d190e05d80af0c861ef40048039006a00dc3e187c516421fbc8da806f0bce22447db8ed716ce2bbc308835318822f2c1b48f1d05921b3c3dd87bf0f1e1ccc38e82f9000208ec20c81bb1d451b3e7db8feb1fb630f43679098912300240fe8815103639ac7528377087a01cc000804703761fe456591cf23a229423fcca430ff101be0fe8b5b15b617a45f2860f0c7a205440d8ea506ee3b64000806f176e06ec8e78afe8fdf002401c87c5006e00d459f889116b62b6c55985e9008a01cc39583771d4a206c11d863d063618443078be917da1fbc5f2489180121f1401b8035094e01ac59f81fb148a049c068829d148e1cac1bb8ea5103603f47db8ed715a218447f58890948f01cc0228aa2948b07f43df8e6b0e66205403980011dae011402381bb0c222a74564836d1e95290e0a4823a91232d9c5b58b690fdf193434985ff1df11f160fe8101022a042c7848aac8f87)))) (q (q (q (ReplayFast.packedGroup 6 0x1c5c03a4ed9881e391276ac5750ace13ea75cc17d03a93a9e19b914c958316445604ea3879e2ebc748ce39084139862c68e609d1f167c8a683370dd939f62c683cf1cc3051c1044e3d833a44a271dc14722c538ce221907500720af2716c3e904922f7a600c3e9049230025cdc6c102fa2e6a6f5c0b5040d358e2b680c1015535161ee866a83af075c3b24c4187ba38aa375c4b70dd52e5e2048b97227d2fb62048bec987b0c0c1b74c338cfa37aa0ebc74f03ad30be117805d046130ae41b884514e10b5e6a28cb105ae358a611c2cf1b79308602c81ae983b0eec15e4c158c4a1b2a609c4c90af9303e2048a71031a2e5a605c3e9049205a419e4c078992468a602c0590369300601682bc97db0a3c1718e5701ae19d45f6822297f7099c1724bf5881e38125f8c6d70bbd2fb6704913e97d306a488c4be5882a38b25efc0c905792f6e29f8e3297b3060c1ae4ac98b3a2b22246c58f091a1b7a5eac3f7070210825e5c293057d2f0e1e886dc840b3f341024bbf847a0b025ddc3ed220d2d6e5ad866a976f3dfc3354bb384860cf25d7c3cf0cd52eb601c84fa974f077c1174ba3908621425cfc19f089614da5cdc9b5172f38241104b93936a42bc1104b8f8eae0bd45c5c7af08452e1e89f8e8f04452e0672786ce96ff057c8904b7b8afe389a5bbc6d905260f1a5b9c1971fbd2dae1798b6a96e338ec3b34b6d8322443a5b5c0fb19612d862c983dd16c2082259dc55303d903ce0798b3a96d344c48608ac296cf0364202822296c3393c7104ae38462027c5714b5f846202945714b5d82ae05a400a4b5b9c72108a5acce0d08452d5e1f58f2096ab38341114ac38b1e19845614b43a0ea0a2259dc0f100292cde0a98014966708bc71a81b4965b0c1c34f4b29860a00523c3cecf080a1e1a592c25b01e60b9a590c03909052c462138b1104312c7680683c696330fec1ed4b11806a033a586c219084e00d478f43a185ea0e82581c23d05052bfe76a8c8f1ab6041c6584afb8222323a57cc307078d2bbe0c6822495a30fa45684aeb94de3b42571c22f0462017407c4adf8072110a56dc01303692b6670d823a95af1a642ef4ad389663692568c2bf15970c8c1e34ac982da086a563c2f31d71284e2ce8a12958702dc560c4ab09292af625f84f895730fdc71e48438f6610821edc0db04450e861e8913107b6210c1d087b308452ade20983c6956705f40f44aaf8ed61e7252ec3eb14b92ab612282889553164c8b74aa787d6109a551c28f057d2a760139082953318547b34a9787a24692545c04915152a560158e60952717d481e4a8f80923bda544c5e5237102be2f980ae950b03b48b34a818952464253ec3d521c5001600c800494f30fa48814a7580523d5a539c04f1ee11cd60fb8734826307dc098473783f21cda04ec1f901391ce60fc87388e3307e438c4a4f87b2293a538c403219d1b3e1ee86ce94d701548544a698b16448a533c0291fd52996316907894c3076c89c474580b21d1252fc3ef217929762ce90da80a7014c7aa4a5b881e208a30ec3e5042d1516301861c86570cac2a244378c0a10da52bc3e72275294e2cf9164807f00fc79b4a51881e4612527c5912359291e2d185570b8929162c884211c7246b2521c219233e033a509c4270432027c74049d782d6086a4dac4090de525ee1ee85930eae383c10490fd1c4122462c5814707ba082243ac2591e5521561e682f50839214e705884504420d44379466b8b2219aa423cdcf038a347a41dc6ff0b5d1fe61f791148feb161c2d746eb8dd608823f9c3b507520afa3f8c18504411fbe2d787c59aca1bca3dec53d1c651eee20890ac8f3b16242af4731847a0afa397c2e505d2027c87a46cf8b26082a335c0b50415190e11e82888c3b00dc15c824c8c3317fc8eb45a9803e179c7a986130bce3ce400f8815102639ac770843d0a7e2c52250c4a1043d15ee00e85e91ea515a601a820f1e063dea2a2c13520f514ae024883a8a3f39ac75287c0886f00f480443b7805617d421e435380b204cc0ec81b4869b06140c3895e80ef07fc1008076862b17fc7ae41f194d6040c55140bb8072034a057c31b047501be02e80fe806700cc0378a4a8137015c7e7406f80de3eac0ff820100fb01f400a406f9f56020c7d64041805617d411c403380de00cc22d8040806700cc020c0af165900ce020820103fe0054019806f167e1154020874116420f040fd83b70402010c03082e301761cc404d40bb8c4e3cc204dc437013607ec1008b6717ca2a4c388409b83f60804549897b16aa1c445b94033815e2c840208b3f00de000c39f809b00661d04030845501763bec7d18a5314ae2992019c041164202bc001873f0136010c59f806f14fa006403987290d0e00cc02f8b771ec2207c60040338066297205dc041164202bc001873f0136010c037874100ca018422a866b04f202ec5388a6914ca0d3453a40bb94be2a5c8f4834d09162aca04dc04317ea1d040328061013502be05780bb0cd6298483a806f017602bc00c866b08d62a14025873f14c209e453a81cf00021ca4770861d152a189439787f10d0e2cfc0018b21099615142858a6900ba018c74581f0817702bc00e8b19167e01040fd82010e6102be025804100de2cfc0fd8201062a0d4c05784671e1a04740698101053a0ae443a87110a55) (ReplayFast.packedGroup 6 0x3a32912c3d50411488e20387ee9bd716446f552218dfe28d25b2c01d16c9268e1e789a295df10045775033872240ca5b6c15516d943a620390e8948f165452340af804e02ba8d0c3d5234129960328a6487830f04019865b075e0b0a90fc01d1a71062e02a818a8eef01543bb516d8ba645b27f7c05d1fdd4176015905c8f4f100c3d345138812144a80ec05d2039130622084c10029487620189baa42b0f3c90a4e799cf216ba90dc0d3002605ca90cc3d90415268e1ec89a292bb29c44ae5217801e002406952159d22082a820c1532081459630284429c9f393c898501187f61fc2065c00f0012032a644c6350bbd31263aa87571c16200c111810d0b61311e8b28c471892043c6444fad9f5a40446248115196d0a6614c8658a4270fb43765211a3a2213a3e2c7c50b61483e1d983a9067d4836009800d019d482e09b8172a413167c376520787fa3a6a052c0a5078d268e1ee89a29fdb39cc1434ac987d62b22260c4c11fd9481626081b8956f07f455b4a4587b22912901cb5d084d480605691ff879e082a775c3d11dd541062629040a3fb47f448082f311f547f617a82f1122147ee0d08c3ca3f30a9c1528ca29487167c72c809f14853a3e1f68e8ea3ef1b0c50d51f592ce14f44b551f187da1acc37651db87d605a401c821295f7476c57d4c13860a0efc1838c12a3df0fac5948b5d068147b67e18530a3d705f48b84559872e059c2ac51e9816a23c25d9cbb301a53fb61828feca0830c1482050119f5a04240868c6e81eb002c00480f489d7404442e44e189d613828f3c9a1149e24ca8f2c095024d2cde01a8b36a3c7034c09450df87d2437a8f0c60115bd477e1828344988f04240828c46992332cc6b781071921044608891df1926040c63751df820e042c62351dd8ec20882088ccb71912044462451c19ce60a0a7d6ccb11f5a356a8b8d17104412b2e1fd8b54865b0cb456548e9a38223b429e88e8a3b7476c649810f18dd476e0898115188d47661dd83ad06892bee6ad8afb18cd47268e48a1aa3ab2ca41e351d385a20b346a751d18fa216c2811c5a72045473e2ed85d30d6d298e11e8a62a39b0fec8e5c5b10ec2088a8e4c53d142d47162b1813ea2e70fec8b951c18a8232062a18a24908f211c6404adb801e2b6a8dfc59d14bd46f65278e391df546ee0488126a257294c8959132a36f166c76686e8a36b061477b87f0a3670bfc88951b1833a09941ba41d7830a075a8d6c52b1dea40928d4c6070d710e1600f8384a34b01d43b78238a347167410c5195871a0e4c186519180ba06c28b7d13b1dd12f7e11f8bdea2cf03240ae8212a2cb323c633810319613c860058f20a2c7002c00480f6a277004c00880f495af2b5c2be5139812e09fa894c69b06193ed62008fb4a20f03748835123a29a05448919188a067064c819480d901a29c278cc18d1e3110be1c9842ea0130f8c206900893af16741f780c913ad1bde20186f6970f10445c341d183a20882891d19f01e544661e886dea22b39648cf8a431e3e464a41cc6311071444e14583d30e752f6617f837f17b1441e33e905e863f0dfc18f51038016004c0bb50fd8d0a18da87ad14d233e05da5cdc41104b2102443a8b9b06e1438e1f2842ca1b7394475a50cf87ca400a85ec26b05792ede5db83daa17719d484b45598ab237c285cc3f1078d3fae09d857c9c573fac71550af857a19343018668a15b004c00880f88f2b1e5453e50a9806a05c284cc69d098a0c32575c40915d52fb612c841117d9425e12c90938822395a3c1c3fd0f05423e009800d0199422e00980cca1130f5433550838cea1bc283ec40b21752d6e1e78b5aa0f33f7c7278a68a0cb0f74832506d87063a4453e506590922144421cff11085417e25584a2a0b700b40664e47881e391a82bc1871e3141461848372a09f103c1f1843090ab382c42a504d8966324a216c40b071a10b2822c3ab06e508ce20982329ef700d47ec8f7aa0871a4c8c686caa07b096472148558f5a2152778c7bb077621d23accef10eb13fc61ee8ff0a0670c2443a4f1988061b0c78c8a7089b317fc26c502d84ca0b8a5c9c309078d2e1e705884517260eec5c35009851e39344248763170d3fc63ab8e0f1c560c647104feb863638827efc3d50b1a052c104483d8b26052c41e4fdb87ee1082726c3dd0b261d5c7078e4c970f10245c34fd3805e05c27e7c5d30d7139363678e4d0dbd3f163ab82089f6f00440b84fb5831a0d748898220945b17e435c4a0994121b0c5164fad8216319a7d5c34100760cfa7cbc2e905ca017c7844f83801e00240674f7d881208827b9c3ed0d6a166c37648538812214a7b8c40904453dbe20a84309edb0f847804f5d8cde36ea7acc44909013d5e33a80d705cd3d563a787649747018c173478397461bd21acd11306b10abe3c182ae9ea7015c78446f78d861bda7a7c6d91ef93cde16d8f2a835306a40d1801495f31b5c57c4bb3806a2eca790c00901f13a9e7538a529e070fac0b48bb29df70f342114b578d6a2d5a0e9c14103a53bde3b28ef18e9e07522eac5d50d6d2e4e2048e0b108a2e4a16cc40701ba19f425582d897d3104c5f44ab786062ada375c53f0dd507463b2874f03a11eae3d584949dd70ff437e84229dd301740d74edf8c5209a2119c5a5035a08ca701c40f1c053b7631886ca8e2f)) (q (ReplayFast.packedGroup 6 0x14141ef8beb0c0e02745cc861300960e9c58085cf17de3e345ee863714f6060440d837700ea006c56e833b0545060636c86d51ece06045f146378dae00640878005103a0ddc5f1881b0dce475c5f345cf8dae18cc1b686d2874f141436b8053074e2fba1efcb2b013a09ac1ef804b003e16a40fb8a67099e3ec4409881b06ee41ac03984ab0c263b8458a85050b12179426b85cf038628f43d4872116462f6c346810f02121e8c3d087cb0fae125482f86490e25173e51f8bd30f3a014c3a981d489af1b5c1d343df8c261e321d3c6330d91027604e8b1e866b151409443018dae3b7204ec079149a027434388130c822aaa0fbc5e71f0906063018131857219c204ec88d0dae1b5458b8aab066a18dc098809d168d04c6024888d15560cd4591881b06ee3ecc4098ee11ec220fc30a8257069214ac1648be7156a29ec04f81310e962c0402e818117ae3bfc7c8850502023a64039801b15b9060636c868082632f9c36c868317dd0276024888d15560cd4591863710360ddc7d988151cd6208440c92450a560b2c41f861504ae0ffc1bd801f1f0a299c26b906b0a7248c40fb811505e60bc404e880f06021a8c3528663030212541d387d307be1d7c103409d911a2aac19a8b230c6e206c1bb801f2462045440a8e6b0a72012483592451f0a133c26b8a671f6620a429582cb1ec220fc30a825706f6173c32581810cba1e6c35482ff0e6e1d2c0ea874d013a04c438a4737955614ac446837b0c2a012412b83ff10360ddc83582ff17b20d740be818707721b544b8909b146506063a8873703aa060438a464b8f56192a31bd24521190cd659180491556185444682791ec22b545ba8c11022a18dc19a8333187e2bc42f2801b151318f479392308c6f01247b0883f158a182430a825706921b642bc83c50ade159c31b8c431072300c5448fb300022a442a28c391532204c7708eff030e2c4c02e8b7c95131ca47708f951dfd18de0248f61107e2b1492486d70daa1b043a58637162601845be8a911f660ddc40d8a8915d12df60248545013e30e47588a990266206c5788377003601ca5bacb7515552de65718afa962f0cd48d44ad59556185441f80491ec22b54409881b06ee3ecc58b8b758a562c9e1648684962f3b845628a9108ca114408e809f183e300c7c88fbf00ba2c4a56ac0491ec249243048aab111a09e403c86d90af21b5c1e2856f0ace1b5454c8ad50c5620e461c8c030ce23ec45818ae9a35230fa56ad24915d218b456a4ae9a492114431b4ad5a49214ac16490fc9557223413c8b3c862306ec79141f986223bfa0fbc1f703f21c6a54fc1cf03922ba2446c079050e17f4322882a888f1854024881310361a1c77083771eea111c0c3906a90571b645f846c587721b5421587068d131b5c60a44d38a661b321a9ca0b0702287a1a7c9af13b20bbc50f407984f60d4c03c8bfd08c20d3a03cc35304f6492c343826d17062ea4770805514d63dd477f8f6105920d2403c85051eca30b21a7c27b04da09dc1a98ba908ae492c3438bc717061b641e18579078a15bc1dc856710560b94616861b059e094c269834f107230d2269cbe11832159c2ba8607186213e426989ce86a7492c770868704ee09b436c83b9077e2c8c1a9836f0d8a185441f888d0d121b5c2b7857515fa2a7c02b8aab162e2b54582853300aa1b4c7b0862b16252b5636c8579078a15bc2b38631107249243018b01161e122422e8b0895572c2c2b785750d820d3c7cc853504a62c141678ff7162522364468afd15562c5c1a78f7508c22c12555c461160a01545358eff1ec20b242828f651625223630a86d90d1301447ce874b04aa3d845e68bd305921a0a1a9c26d0c82205473586890c1a18541a98b788d13492c59186870dae1a243628257069201e444686310a5e1b4a446cee10d0e3d8412b834904aa0b2436686d90a0a111c446407984ee2c9c925868700f22d32362c26d163d0d4e1df83b904da09dc362837100621b6436b85670aea49242ef8b750c0e09145c68a6715aa0d4c0ec81330a423ff2362c6d90af20f142b785670c6220e4924845d0c062dd45be848917091a2634487750d8922363418c028d8b09b4362468984da1a24362cb2f00aa2c7a344c26d04ee1a243628b1e90571b6480f46c5964e0d3c5a64689877e0ee4136827706e2492c59186870db20f0c34482e30d8a20ac41f82cf0d022b12415c6d915560b443408b888d8b094c555845d012a2df4086888c8d1309b492586870d12094c58f468984da2c8c36c82c90d122e44167868118851a261368b1f04da09dc9258b23059e0b241df83b906e201644158097012a1b6436b80f915b6141422486c50bbe1a243468607187d492e13d88130c822cf2924c6d90dae18242ef52479ece3f1c61d4b798c2618545bc52458bce17945f54a738c4229cc70d8040a34f0f9c8d35243854e08e2027c04f059a3bb2920c6ff224d48fe33088baa47b0f941094eed8c2a3bb291dc3fb1d8d48e62d1840f045d48de0c18ed106fe3bda91ac01f0bda10f28d2c2a723493d4600f86131ea23b5a7d9c0191f6548ce00e8072a46301240394eff8c423bfa908d211224d269e33089a6a34f1c0c3744e138b2a15247094fafa34e19a436c8faea45f3104916cf7f044148ae53e8f7f0fe1415e17f9056a453161c437522781c6) (ReplayFast.packedGroup 6 0x16042d58801108a1bcc1d187a2970b1ecc53d4a378b0e20ec51b86d297070f2c1c18420970345cc76282d11cf11b4e1e786d296fb13cc5294b759ade07246724b718ace15bc2e342d781ae0b5a5a2c40d1cad0b5e8e982d696430f8c83e47f188121fc258fc38f03322c5e822901a96270aac1528dd0961f101c33e80dd21c12c2e38f86de96130ee42184b059c9644c2580c413045d20c64188bda95fb0f948a24af1871e3922576c6ff240d2a261f08a8895d30f8c723479b81de1e6a573c37b20a52b961cc82d295c320641388e4895bb014c1e183b1057d2b565b88222958b36346cc850b1a1d2afe0e48cd49537161c54d4abba02238348e34ab58b0e0f3c91d4a918a822a448084ab18e022f0a557ca3708412aae1f88e6c953f12a42d84a9b8b5a399c8d04a918ec216b23c3c28b01c61e1a547c1f5096e2abc808421b87e6086a544c387202d0d061f68340950f14546954a83812607ba53fce39041129ee1e88bd494ef12a47654a67880e39e2520d05f0faa1d5226acdaf1b1613546774a3f895e16c251ecd650b5528ee3af879c92f712ac28941f19cb607c4525488d8b4214c241cc6331a2120a62d085329043103c83f4819881a3b8a407c5a30fd316642e247e3854e01023dcc41523091eae2b084268f371054118478d8786014c15f47538b6e16ec2be475186060fa4890474d9c9e293a3a5c38b23f51cde06d8f708e270f84373c303070e25ea369c3fd08411b3e1ee848d8eae383c24686ce8d6f2e0457346a9805a2c8204ec5e701391a962f791a48d47193432882e88d07174c2ec866c8cbb011c32e46818d0e3b84331cfe904ad197600e81c300e9192e1f290d28c93168c2e246379aba31c40848cb88c6718cc686850d1b2918ce28585091a31173e2f792428af316542e14539886610ac1f387048a471f442d745038c42045454743df8b2e469a188c4cb20e9098e28281011fdd09862d3870484bb155483a424780ba3c22121c615022a2a220c4c0491dd906060878049209504c6712853881cb071c281409d902a204c40d8e6b1dc20ddc3098f8501ca2c5425b85890fd101e6025801b039201d2029c31104ba04c4121809d04de098c3038241048e01e402940e5808e070c8354079967a040400f8079021e04240728a831e3e2aea072c459168e190440a8e6b1ef22a1c78f8abe80f32ec45d084590c822e943dc881480a702741318245048e181c12e80530262090c135826f0ace15d403c8ba9172a2e840c4845909f2148a03cc09d04c6091412382410c0e019c31a825d00a6090c135826f00f203940c0818915fa011c32486408313190440d837703122bd2072c3df0ace15d422c84f90a46007c5e38c311832098407285388a47007c2918bcf178a402c29c4523a0e609860dd8f23153d0976595805380a6098404e41318486014c04e826b04de04c43038263177a2ff45ce81150a462f5c12e86408a470274098860704c6014c2918bff0db21b542458671057229fa291c09d00a604c430382630a4612245eb45238486027402981310c0e098c5ce811504de2ff41358bbd249218347b3825d90360ddc0c48001160a06ec0e781c917f22b842778e9e8263090c04e826b04de01e412e8131062218d413192490bc2148c2bc863d10360ddc2448bb917322c0408a81888af312245f0452380ce18d484384a709050f7e84384828623014c597413180a6027409882618c12098c597413184c20974121809d04d604c43018247048a2f245f18bab1876491c08a8815103639ac1bb81f714ce062400084cb15da0c44587413180a6027436c86d504c62f5c2458a7f02622ffa131c6d90dae3222130c053013a09bc36c86d717fa30a431a852284bb090c029809d04d609bc36c86d70c1a4924130825d0a4630a212ec09d04de09ac02982430c1a4924130825d0db21b5c3088263022a0f7c291c6030bbd0f7e5e48db91876190440a881b1cd60ddc7bc81891836148c587426380a61b642bc83c50ade159c5ce8bb51756180c41c4261891209765dc8be117322f5c308811517de190440d837703122c0429785ce848701e4526405380f229340298181813a09bc59e4053813a1b6436b86130302182477c80530db21b547b386e70cd230e2029c243013a0604924863304c6098412e86d90dae182477c8b230c26204c7708b150a0a206c1bb83df00a63e345a643df892e2d12029c04b0c96006c02983df000206ec0da8133153e119457243df820204241ef8b3908ca077457240538c6e014c6128465182d192e03a8073037607240e1810102120f7c31bcb0b08ca2c221efcadb036a03e40998a9a848702740c092490c661b6436b86091df209ac5e68bd30c82204c7708f8d092e2f142328bc08303184c025809d04d60f7c0c08b9517722f3c31b8243047a3b5c324c01f10360ddc0398101021e042453b8f1f156106061ef8613030216a43258a410cba072432445238a46135a32ec04b1ea1192e02586d70daa181c31b833b0c9641ac3958e6b0d6e132c0fb464b8b52184c0e48a3b0c933f4440a88131cd63b840fb8b150b1212dc3f184da8c6f1b5c36a91a883030f7c5f581810376073c0e481c317ba2b7458084f31d3d06061ef8beb0c26012c31b8181162918de3e487c70e66206c03a80051ece006c53d8be315ba0e9e19d85448303))) (q (q (ReplayFast.packedGroup 6 0x1c64599857f0f4917be2f7868188ce368a314c2731aed17be2af84631aa614ec67685ef1ace11bc63d8115039609cc6f8885a8bdf129c6b38629004e17ec080846b1b5a11bc22a8c7b025236540e5804b092e1a9454e8dbd1b72370432691e11d9a19a22afc46b1b59118e6b381818abe31ec0c08d9508c6115c6c4446388c617bc6d144638d0233042af8c7b03023654231848b1b62327430a90288d03157c63d81811b2a37dc2318db08bdf157c63d818108ba36522afc5ef1b621a046c480490302365422d8da3022a157c3888dbd09120a747d18db88bdf1a046c485f5009206046ca8615178a17bc3ff8db905923abc6de4681803a06046ca86811b6217a422882431b451a060c0861b88aa36522f7c6150a561a1c7d9418b8ee60ddc3e141818316060463d8f9508ea368a0c0c18b0c42015400e876d1b461a0464e8023021e06042f7861b059236e411b8dbc8edb00740c5862100aa125c08a8dbd17a6188c39587291d4a1a1c2e78255160e36e2340c01d0316119c6c485f50d021ca43b687c30b9e08e46608db9053a3e42340c62100aa1a1c7b08255164e36f20c5c0551b6217a43408c7b003a090c011818b1b451a066d886211f2a368c39e8db1031732742f4862100aa2d247ce8c7b003a3ecc3438b630a563304164811d013e03e402e8d190d02062c03a4fb38bd2204c31e4f9d8bd23fcc7ccc687208e20fc6604f958c4212646608f951b6217a479c873d1026411c64e4f95893233047cc8c9d005a411c08d876d20ba3e527ccc48b1f2b11bc6c4455f822a186a14fc01d1982027c0568b4900be00547408c110256478468c8d89008e17d40398711092e1cac14f8d951cd61c547c287390b12117c6d684cd0abd3e465f5811d0cde467c0684e758c1e045424b90630c7a3654023881b1a320ddc608800119da072c73a85211b593e360e581c519da304468c4f7b87e648225ffc22d045615845ff4f6789e247821a8c00d001206d20c7c12d06a206fc0c7435f86ce0d7c09f4f6583fe447c1e04cf3851e1eea5d0d1a11cce30ea5c9c411051e0b8c13286d507e22e8488f81ff17252e861f886d508220a3c1e08ebd1741320e67981bd1905328629d84fc96272c4c6504f57841e3dea28cc53d0a312aee1e58aba976b16345da4be583fa2f92621c0491f652fc61bf90568a9315245f84c3f8b4a310a609c00d187d2ee62ca8bb896df014c5b74b33985e2cca289c1f50a251a7e1f59202877b0ef460940238046429a196c05306590c2e185869e9ea30fec5c64aaf955e16ba78cc6d521711ade05a86b695972b2c8e34cb18cfa36fa657c4b10ab63c425aac2ff1e310b5e16b8cae956b164490a4107879e0fec55a8423020e2d52657ccaf197a0b3c6584f4987fa1bfc7634f27866e0e6a77bc3ed156d3bd620883789c9f0e247274c8d8b4608ba565c7ad1c16211477642a98a9e1722152c2a519320aa45658c8c956316145584e91879e3a4473e4eed9ee23d5c89f447988f609f423c421b8b3e086a35dc4b10d753b8e1538cd89c5714246cb4d358eae383c7f88e2b1a693b763618fb4984b06146124ebb83ea416242ac85507b53ac60be8f7c9d5716244bd4a598e76296274fc3d520d92b2e1538c8e884b1c3473642ab95961092152c2a91a7a0a946b042a985560aa46994e838182032400a4e7b811608fc13f4e5b8c4e3ee2727c2591d7538e691f88869c630ba48eb82e29c53003c00480cc98831d646204e09881e4502537ca6f044137461fc82ef23792d661fd82f316b22d9a520ca410cd5363e2c184af247534ae0c2854122e1335620a80ef0455322620a8c28883f0bbc20f47618e6e1d8451f497b83ea25ea624c3e50b3231fc6188426988713140d28534987f004c00891ee987715043fa4c35892e1e8442486f0986348e46088a5a971f0f44714842281670f3c0598b8f24311c7e2c086fb0e3e29a2616c6ff1705305637f8c1497430a3c73d82e31c822e8415e4a7f879e29fc3694bb18dfa2ec2614c5a3104638541174c2587f6306e77b82208dbb1d5c7078c411c621b7260cc3ed0dd1305e9138ece982b0ff43f746eb830a1baa046c08d01020052608c09f006a3852601c23117ff0ea410c46718b2e168c1f9842718fe467c411822f013e385230cc6190c9a1ab433847c3808a1f0a5eec1bd17b90d5641f8ef506a92ff6326862d0bbd2fe62c085ae8a3312dc28c44a181b612ac2504bf18b423f825f7d1dd0b592fae08e8f1e97cf00e48f084430c0a1bb25f1c64f0146121a5f0c11520e52c2e2c28b0a97bb0074023807497b320dc5ebc84521d1147e09981d9005e147a269c37d1fb50c062b785750602134a4fac6d70ace1b542ba86b90ce6181427d498993ea19844c44aeb87022baa5e9c04924652f3e2c99214979b184c84a4bc9822a41ba58dc05316352f1e1708126978b17b401582a71d55186e167861b0092412491949d38cfa274a5e0c6250d912ef609b8e350752109a5c5c3fb079e161c105875718922e2a55dc38315752ee625e854909f12ed60a3820697632b1c7068b6697570b0c15f809f1d052ea61dd83ad067920d60618834974b342463481bd19bd2e8630191d680ef01dc0014b9d801a3d225ccd0e91c123b3a5cac37b170d2e4628a8d8e971b0bd477d4b89882606641c590528de703bc8c443a3896e) (ReplayFast.packedGroup 6 0x45ba022c0231aa63dd41a58a6b05921fb40138d411dfe01146dc82371b7a1a2c6b34045809200146c4801f169248d425b8589008a1ea439587211516146a04cc2c90046354c11b8c231acd011668c80051b122d2425b84390b121ea4390851b14ea33b4022803b0e2a02640708e151981011625c87350f39009e0228023847233b40028d8904de35042fa827518f6007c1398d771ace009c6ca804b0046327414f872b1d4a173c02082291b720a746d18fa3092e36f214fc0051b12007c3e1865d08c508a60028d8904de35042fa8d6704ea31ec0138d950096008c64e801f0b9e01046dc829d1f463e446de849d1981009e0028d8904ea31ec00f82731aee359c1378d41053e1cac3968e6b1d4a1e3c1db85cf008241542658db9053a37047af8fa31b8a36f420d845b1ace09bc6a080051b1240ac64e823919da09d463d8da30452009c16882f8853f08e467680051b1209d463d801f04e635dc6b3826f1a821f0c32e8cc11a32116c6088da30916327211cc0051b1209d463d82731aee09bc6a082fb0ee60ddc03c8d9508b60d5c114cda318f604546b34027800a362400f85f504720a742448db91f4636f401a8cc120ba027c6b38101053e034a002c00518f6009c6d8822904ea354a114c0271b62001463d80e584f602ba013c2291a82001463d84691b4611b46d680e51b2a184c01382cb10263b847df84991a3233046088d670e7a3272165c2291a8217a40728f391b2908a601385ef01ca3654309800518f611b46d682291a323efc3e3881b1f8d08a60028c7b045209b46a94229800a31ec013813303b208a46e085e500b203943bb8d94845313dc74e40e5800a115c63d400581ca36c430d802701ca36c41658d4104f235dc5a5803d062234641378d53026611ac6d681cf169a0c5c660805d1822385464e80a70032001477387290a0a1a1c7ba8349037208a427a9074862f0b2c6a080e51b6209bc6a9846b1b5a09e46bb81cf1ace2d8c08490a50ef90c460728db108d636b41658d4104f235dc1888d950ff609bc6a9431181ca11546d842cb808a009c0728db108d636b422a8d95086e370431482358be600745b283172101039601383111aa608d46ca8613086e37041aa84651b5a03946a0857b1f62073c0e288131aee3464770806306ce1e2c74c40e586aa11946d683111aa608d46ca8613059609ac83a80631aee132c0728d1886ab0c446a982350c7201ac0138da309020d5427890751a810d561888d53046a36545e48d6686230c441bb881b004e10dc6e085e521190c460578d67188632740138311066615146dc85e31ace013c6608c111a322a644098ee10c2a41d42788dad1f1a3efc23743119ace35dc31c806b062232741438019046a3654025909d1a820b2c02f8063198234640e1835486231864188823580ce08d230cc63900d60a1a231cd1918223302188cd951aee0c44165805f00c6330468c81090386118c30c8dac862318e403582888597359c11a8d950096184c013826b1aee0c4464e8019021e0b2c03945ef886e3702188cd950c2617bc68c81c30c3236b418880e48c33184c01384651ece368c6dc8a1d215517be0138c11198204242318dad09e241d2231cd950c26009c0e7800105970ddc21b881b1f8e370211acd6708a2368c11a84531b5a18d45f08027007a073c0e28d771a3204cc5308367002a3cb413480f3232508d62288da308a636b431a8027046a35dc6b38be1038a3464530836714ca3cb48508230846b11446d184531b5a073c5f08d66831709b46a040af88c63502022c4631aa5009e6b382cb1b62009c6a080af03163654022850504da354c7b18efe808b02bc23680271a82011483a40a581f2089c0524045859602bc0c58d95008a33040138d4104ee132c6d88dad0c2635dc07286411a32204c04a826d012e3fbc6a9418b88ae02be63d80af1aa601241658db119da006c0c58da3022a41c20c5c2cb1b6233b40578d5308ca36b4812837710361ff207ec2e10c5e3cc2057c2cb1b6240ec0138d4119da02bc6d1845108ca36546d6804b1f8102be08a8001039209ac6bb4027808a33041658db119da009c0c085e91aa6062c63d82351b7218042f788151d4a41dc07e80af193a0a746e0803923c22fac30c8da31cea36f22f7cdb10bde06046a98db10d4a18d41708f30846b31ec0c08d531b62009c11a85cf0ee63a941bb8815212a2f743078d191b7a47cc850418b9b62062c752881508ae17be5e68d94831741dc07e90271939011634085ef1a8206046a982cb1b6233b401380450f8642740c5872b06ee32746dc8ea5103618048f080fd015e0a746e086190d4b36f43079094831717bc6a08ced004e062c2e745ef99da17bc00d86808bdf17bc340cc7b08ae365424c84691b4517be1658db119da04241aa81c91aee09ac6a9883f0efa0ddc918435586aa11be6ca845117c2368a1aac3551aa6042440e849d1b722bdc6de42cb8c361a04165849919810b2e165805d00ae018402f8d1918f636546a984631a82359c237855f84f235da237c5030d010b2e2af84551b2a359c2f78d4108de31ec1378d5319da072c00d80490a762d245a687711dce3464282850700ea1ca4343868b1b7a1a0402480750e521a1c7ba834914d60b247d48229044e0b2c06b84a704f207bc0da8fef025604a438b80ad1bda)) (q (ReplayFast.packedGroup 6 0x3dc462e811690eb362c2df8d7e8fb30bd4165459d87fa02ca13ad1070fb243a212dc3e50b3a3c544eb842704ea03cc12d881890ab12b458741079716041c0828113239920c6474855d1ab91ffe3a689ac8ffb025c8d547fb8cc244c43f6d0c115011f9633e84a921c11f8e205838d05a51f262548ecf01c619f474647c787fa0f3487482ef1bf91ede2c287b68f8712a43e0c67d15d91ede8988e65153d1eae3b18f7c8f531c0c88047a581ae461a0f5c09103d51e2e29d81e88f0f0a540d44785858e08c23c0c38307f621523bec8351cb11de62fc85f71ef51dde01c8f168457085c8ae83ab0752030c05e822a823b04748c3815d02a20b1a3b9c3ef21f504760cd9185230e04741d983a901d6109c8e288348edb1694163822d0eda300a3b8c5a51042103c72c914d182208ba0b6c59f097a1ad40b6854b09f91db605e919c8e7b13140d281571ed108ae5b682c716e608aa39acbff058f03ac1634733a3121c5c163472d882a03cc11547198e2e104c2ce822b0462068c2b6883506aa1a9238bc0eb22fd1c062c287010b5d1a967408f9e8d170fcc2cf8be7043600f421b84430c023dea340c6ff084119762cb87030b89190628689b48c7b0fbc3ae80c1084e0324644460f8692183a317c6cd000118a62a780230b92186e2cb87068c3311048cc460f8d9a1b0c00045ef8fca39822f6c5a30b32171a2f2c5550b8917361e891c68b5316642e1458f8126079a2bdc4a70b91037606e80db12a510d621a86ff086a157e37d8a228a430ac4196451f86060e247818be90029146e1c4911a899f0ff414583cd14b112e6208825905ca2b2c1dd837b17350d061818340891f0be4237ce672111118e2c786fb147d111e1f9859f2229106e1f780c71c810e9e1e88ab917850dfe1d3837f070227aa1d3c8e106fa239a1abc5970dd90d5641a8ffb01550d2e8fc8b128673054441a43278b4606a4117418b8056062a18bc40b10ea456412c83bb0d82420c1724311833246240f280e701d639fa17dc1fb177a15f217cc583147d0b461f98a4285970f347a4429f85160bc416c4275802a05c40bb80c12345098e1f78218847343fc3419132845303bc173418b876e17d4818418180a23dda098cf8b0dd104761098215075204562b0822e81fb19f43c340f98a7e0752072c4070f0903862cc914a815f3b447068dee813b161451f40798b0a43cc534404f8b0a1c045c74025838e070c63840238a9e3d12002c249165100066b3804f1aa6009463d80051b12007c03c881b06ee1f0c660805f004600046d1847d0906045431a809c8003013c6a9802518f600146c4801f00f2206c1bb87c31982017c40a8ea516962d34000848f0fc632746a0809f023a3c2401b80f9082a03cc78780cf05b60fbc1e38139026a02963d5822e800336e4253804f1aa6009463d80051b12007c03c881b06ee1f0c660805f004636c440a8e6b03ee204c77085e7169203f46de860f014a365422c8dad14ea33b40008101021e12cc64e809f1e1200d464480f8800301e440a80051b12009463d801f10360ddc3e18cc11d4a013c6a9800120c23e346bb8c9d04d640ac6a040a58b12007c0258b1500e612dc0879058813b01cc023844f0a42346203cc0230c8236c2027c0051b12008c6d885e7211a009463d80051b12007c0118db10bce090c6d1804f1b2a11646d680491026206c3438377107e41ac6218cc11f1a3272027c02518f601240118db10c2a00146c4801f169211142d4847f009e204c40d8447013a1a1c77083771a3235dc41f8b1500e6077c1318cc0809f008c6d88615000a3b5c6c44025804636c40028d8900f2354c3c0804f1b4611746ca80231b6201e46a986151ace00146c48813015e3e640128c9c809f013c6dc8d6700f2354c0c08d41004636c40028d89091637dc64e8cc105723d32027c0231b6201e46a986151ace00146c485e70c7a013c4098cc1091e32748238d9508ba12246d14079804636c403c86131b2a11746d184611b5a00146c485e70c8220547358ea514ea122c6768c9d04da038203cc0a5000a36240118db10bce18f40578da30912122c6dc8c9d00f211846ca8499198240a47a682b91a8101e60028d89004636c405285e70c7a02bc6d1848b193a20547358ea51b5a04c453a8dc119da01e4070cd41012e010414e802d0f82025490640af800a36240118db10bce2054735843d0996204c770847308ba36b46ca813114ea3efc6e08ced1a32076428f81331d3a3502052c0051b1200ac0c540998dc60c52022c309228d009e2ee866c8047009c63d802301ca354a013c0231aa602bc2af80231aa601240028d89003e2d240138d41008a1de43be8e6b06ee1f1c54580751b5a06ec0e481c319da3464099845f213e36546e08eff0be23e142c484cf106101160118d53009200146c4801f008a1edc3df8ee10e662a2c03a80731b5a06ec0e1810101c2346422f8d951dfe14147f74045804e35040118d53009200146c480451b2a117c6d6845b1ef2368c6e080790b9a17b412a80991b7101e60028d8914ea12242458ced1b720e9c64e4045804e35040118d53009200146c4801f16962d343f68a6b1eea34641648349008a1f243998a8b00f201d40398dad19da06ec080803b0266427c6e085f11f0a132c0bb832706720294070ccc10212359a052c05d014a) (q (ReplayFast.packedGroup 6 0x246c3b683d107fa48446168681082606b43608ae71219050e2c18a9f1006383c3ab88010a0a07cc6fa8e7d14fa050c4ee911917861e8c32f868f0976209c355412f8b0622fc46e81f315da484454f86770cf2200440187a30eae383c3488df522322f0c097865f09a217423e1ca7b14151db648d8a7b121d1b4650f86ff143e1f0c36889e50b061db416582f511291db63e1876d12f927963a38a1e91b30fe446c46d18b4e1b4246cc2ef1df51f0e50f8583153e200c3ab85a70e1a1d1c46c89171cfa29f44e887b5136d1d1e2c187c28ba31d1c2e8476da1fe37ba242c14713c906ae2d287e501ae08c411683a9034a06ac41a8485042646740178120883f0f3420f46d18da21db20b4c5a50e7a05a406180bd058e467411641698b4a1cf40b48735233a0b1c2424a3d947a43a20b4c3eb02d2084a3b6c5a50daa44cc2cf8e59233e2f8c17d876c8da316940fd87090da2167c1f98e59229a467c3b681571e2a0bec5ef8be31ac5121611883b51886300a14cc48505312e3e126803b006e086a4d1c9a30415207600d881c878300cc61083c095c321f4071889494e705d467548939ce647b239fc87b0f92224a196c5df16c6368a07ac8b91bde03d4880832c8a3b2e3c692432d9bde03d41f18a7308610c961cc828681eb37bc07a8bbd1bde03d42d3851d1c921cfc206828f07c61c1425986d51e322b848b18ee518020cb419282bd229a3c3a600c40d051e0f8c1868e53168b2d147cb90bc8a3b03d439f8def104203c407985a5081a08bc14783e30b4e1c1425986d51e32467c43586e50cce12f429390990a3a38cc600847a90d70a3c1f1886a8dcb1b9433290be985f01747444ae195c23eb239fc0330e7e308632d8eee97c339fc0f74ba99efe081a2ebc5d71ca903d66f783e301ea10ac539c40f0b4e12cc53940519ab6343c6a48d7d1b36367c0288fe68d8f130c3634b799f8614ca571c23d17512a5622f84611fd901a62258068834f11ec24080391b5901160d380448d8f1b1c1854a73895a03ec72f468d9e0a2eaa07acb7901ea37bc21483e314e60a747d6827104ee118423684ad0d1929ce79080fb215a16946178ae31e0a3bcc57d468d9ab632dc6a48d391b1a29cc6be40f58b4e12cc07a42619e9638a473240f58d1a132c07a8def08520e4c1c6839904c203ec57f8fad04e209dc0478def07c60a74256905b1e1a2cd469c801305222a5461083c71afa44a48e185368d1b1a345bcc5a709651a366f7842904c203ec6f780f507c63eb4138808f04fa09dc57f8f13095a47846fb426187c61694410822f034a2de4047827717c2467404f82bc81eb37bc1c983990b4e09843b8914d1cb2030407a8e81010603ec34640f5a29a37bc3b885a701ea12b42598e5f81ba32da435ce5f10d60afa6ffc3c71bfe44a429a4e65a11606ba0dbc1b7189a31a40e68c709cc3174c80345778aee37fa6fbcd9b1afa35246ad8df7196d392e0ff8ea081eb44ec07a81769c5b0b0c30182bc9bff15d484c83c69bfb005474180aa84c70a44131431f85fe051418f455f8dfe157a6f7ca1f0dfe256a6f6c0e3239537162d38dc1895a2b4a6dec67d112932560e58c7c92b7256c45c4b65897a14c40328f5a92b712b42d38b64820f161c083489b92b625c2435c0371e1d216664a8cb8855b0ab44358859028a226a64ac103192936c6240847b1b5b17ec2214da385260b0a6cac5d30885362616182c100763c126bbc3ef084d359e3328d63a0ce3dea6a9c6531a83029c243437f9a820dfc4fe4285850a41d423f4d4186fe238c1c189e29a3327ac51186a7142d214e1fe88011016214c3d9868099db22c445e86a7113d327664e8cec99eb174c312844308fd327664e88b099db22f444f871f116133061818378993b150c42e4c8987fa30b2640c0610a6d31ee33e89ca98bb0ff4203921c98871594055482d851e20b25efc013098a42fa416c3ef17bd0bae1478e3705d638b441642eb872e08f403f82ea89a70f2c2694bd9833e2f62611c6670d79302e1848f18905b030400a468d89663eb22e6c845136a2ac488c85cd0d1a17ac429882c97ff121c2ee85d90d952fa617989d897c30ed46178f0481e7169420a8231045e06940794b9f8aa62e7a1d3c37d0d4e0e9a5eec19f2211256e4b386a712b52f660ca801497a72f645344bcd880a038c3f2408d8aa600540469154979312a403c4bc5889614ca5bfc6fb1175098e06080ab0aca098a5b3c3ef16fd1c9e3938b66977b0e347244ba9975244141a1432b878e0cac8518f7b004f175c0134b9b802200240bb4b8f837a33d2475cc8111d52e2e1338ef4840b0e0c0a282048557036c1554b1d9c86099c58e4b6d87121b321a3c4150ce1001e1a3800696cb12cc3868da496c7199c33285de969b0e2411e8303156e2ea45f48c0b0522055c00a4b4b90660b925a4c411226d2c9e8728a0488c735147338462962b105414783ef15ee029439680f316e6358c11840a5832205440524b1387aa082a2bcc5570af12c1e1d48ae295732ae44f84af787de459a565ce4b14d12ae63538a248e371c6c2e84a9d8b0a16c4732913081930574064923c95331b5c75e4a8b847a37fa31ec5990c7929d66fd90e894c30e045034a598dfa0e82521cfd90361287620683e3051e3e4c724442d87c610b24ebc46709f123a60e28d1a822f) (ReplayFast.packedGroup 6 0x27a44cf89c91c5e15bc3cd496f8a82160c2d78801108a29c450589410b0615042d788030eae29f44a8d0b513e5251e50c85a512c5243e48685830b4a25b2486c007145d235e8fb89fc91a3160c443c4a91479216e25486c3031d1ffe53890e9121d1f068cf8f2322991cf64958a9d11fd16962048d2a8a3f2004223c84521d2272a119ca7112bd05ae2c1816b1876200c3ab8a4f0f82479c38989b082d71ffc5194021804230ea05bc67d12a9001e05b816b0b4a001c3cd84dc816f08cc449800702d616943cd80f504661be405b83e71edd02de37c89af16fe02dc867866f0b4e12cc06890b1194508ce2548447128e08cc2c188870fb2216a223c94701ea2344119c94709ba160c4438aed0cea2434119894701ea001c0b58415088d08ce4a888870b061f644a888870b06001c0b5894701ea243446b858305f2202c3d987d9191208cc078898b0e7a147a4a8c887128e03d42c189510b62202c3d98889079a17441c088a692af0f341e5887e921b221c4a380f512a22432443c94709ba05ac4a38957110e25bc4b980b705f2200c3e6816b0ee2169c3868821226525ce3b888ac92df1dc407a899e910f251c07a85a701a2221c4b780b7209925be4a380f5135d221e4a38887128e160c2d888030eae293c437488781ea221a4abc9470b4e1c14569469190c229f443f41d58d2207524a8d18f02d50c5e1c68316928f05ac2d2879b000d24362c1890d079a160c2d8880310161d5c3d98a4f0ba20e04494490d8b62237640587b31212050c4cb48d78b62202c4d88b85132d05ae0b588ee91ab0bd41e68d8e82d705ac449800702d61be4876816e91a72534330896e919719d48b548c98b4e1c146e247e588223bf2359c85f017221ca0b5c6b312d905660b581590fab03a407680148d6717343ea87e48a37096474b87ba84cb1b540fd83f308220c0c1e382951e9e099c13286b316ba146a20dc41103f60fbc14780c708362a647168e30917f27dc898898a9153293c4d748938b4e209e9108a1e8fab001c3ea85cc9043196c54047e59002382c7688a0a8fab20044228e0b04b23bb23e4c67517f51f0653e876d949e262a37dc6ef1b55001e00389d882df1bec51c400782de1bec37c800714720f9c80187c912d91c6e20391b28da302dc05a890882df12a40b7467993ba44c44be45b38b66200c3ab86788d57220476588a88d231a44485848f13191a463ab8d45121119e65278ecb10e1150e05b91e883ab222445e874d10dd069673385cc82df276434881a502de001c0ea896d1042035c33c840f0b4a08bc29d85430b4e1c143428a271ad236fc25e82cf112635520eac1d50b651a460d2918f12d9069610e81a48d1f0b3c6aa455f8abe121a340cd5b1b3e0b3c6a4424ba23e2d8c16182c105263c1412585de8cef2de4298416f895205ba30cc6b3165905be0b781a5000e03d42c187710b62075444a891922f225f20eacbd7100105be0b781a58b0619da0b7c00707ce1b542d381fd081e16943b88821045e463c06b80e702fa069429c919d06f619e40ea853b0a86289c2cd84bd088218642be84f902de121c83d855f8cae0f1a0eac5b3100220143ea874f03aa05042af8619144e051c86b46198b36186233cc5830cf220042d846798faa3c6c2af46778b622004705896d1d9e276232fcf051bf9185e37f92108c1f0fbc5a645e9880e1f922e8c3fd0d0117362c18a9e8abf12a4251431f87aa0c7a26ec4ad117113461cb8b66897714f45fc44918bd208ea193c413064d1236282860e88771bfc51b443981ea28ba1fcc4111c9d0e9e1c9867287470f7469a41f187f629ba0c7c53d074505fe56e8ad082db1bec585412f820207c2072c0d701c904b6062812881bf0fe41fd8952816316141e88aae809b161c1e78aae800f12a4003402187ba12344014007800e1bfc4e580070dfe1f240978964800f0e9c25d804d0a0a04bc2c18021000e02c41fd85b110161ecc5c189b701be277454e897c81bf16c44018e0f1bde031c4ee91190cb62efa058c58312ae0ff42d88a9d1006202c4a38e0f0f6637bc06391191706196c5df8950804323744648aed0b622004401880b1c1e1ecc2e640078b06001c4aa83fb0041001e00388c8809b160c09684bb08720fec1d385b110161ecc5c189b7016205b421c812d09760e9c1fd85b11002382c110817f239a013440187e10f9a4844576861703ea1e8434889d10a86037a096c3a711b502c62c18505074e12ec21c83fb000e00862d888011006202c70587570f66088421d8918800f0fec45f8583242216c48e688011006202c70587570f6608846fa91ff0da604b4026818f004202c40034439874e04bc4aa40df8b06037c33b84390922035432d80ad1ef6086c350814109b910ee1e78df5037e471a1d3c5830f820e9a21cc43b08721c6a027c3f9009d0a461488293090d12ee4e583a7825e160c2d888011c163b3c4b241ad880a37b20a1c3810da504be09786d10abd04be3688a1f025e1d1c0a18583153e202c3d989dd07a22a7453d897507fa48446168681082606b43608ae712e506ae4bf89c3079a2f520a1c8cb153a2372027c2ef0cc2013a097ca1f0da204bc2c18def237e05a48c783fd0356050c1d391d10f610e9e5c189b314f626e20a1c8dd11ae234c1d388d4825f14143a3812f0b062a7c40587b30286)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb0e5278757100612a42d641d5867a05be01081d50586224c010800702de1be48998a530bfe19b432685dd0d06167c7ff80070b4e1b247de80011d7e1bea161c16f03aa001c7ff8583145e0b0c257859f14be22e2161c2c312d907564b68007004205bc0ea8a2e893b05143ac41d58df21fc43b184090b0625040ea922b144e1ed44f942c3830a0b0a0b7c16f0041106e1bf839b1a110e760c386c317b50d0638b871901ce284c3528e810756030c41a81a9221d0cf601086f9209d0b0e2048bee84cb0e2461e425b873a19aa114c30307122d5a0d6c9a7145106ae25481ac80570a543f240218042160c0038341035612bc51786170fb21b0c114802b132e001c0108341035608a40158583095e185c36087d90e8e0fe44be402b8056160c2578a2f070e185a015ca2f0b0612bc548825b00561b540fd8e2f0c1e2552015c4af04b61064517854107fa169c384802b13ba2fa4403425b8b4e0bcc52e8830845300840d582f910061d5c5d78007145e160c25786170d861b043ec8341045223fc1fc874711f508a601081ab05f2200c3ab8baf000e28bc2c184af0c2e1b0c494802103560be44018757175e001c5178583095e2a441a083030452096c36a88f717ca246212dc4190b4e1c2c5a98b511c5e245a114c2f910061d5c5d7880b0f662b1c19e894283570d0401085830586096c2a08c150d8606ac45385830a8220ec40587b3182a1b0444488d907f222520d5c0210b06096c2a0883b10161ecc4018e0f07fa39e433a8c150d861694161834109e208a413288d9226206ac2cf89c112be10540778b2523261a7a0d5c96103562c9420a80ef0f36464c2b0869e84cb160c2a0883b10021f9c60a86c307fa39e42d2894914ba264425b874712ea03bc66a817d0a32405424e8aa084530d04010825b0b06150441d880b0f663054360822911b20fe44ec422986820084161825b09e2160c2a085a50e8e0ff42c18e790cea106c4be894f04ca08a220dc58310761d1c60a86c11006383c20d44f18b06150441d88030eae305436184f10aba293c494455d8b06237441d44f18b06150441d880b0f66200c3ab8c150d8226bc46c8a4f07f2245a231c787156d106e1fc867884b70b0c01080070836096c4d683cd14c2174220dc3410042001c2c1874713aa0fe436084a90c2d0b0e1a080210b06001c161841b08c6150460a86c309e243fc45344f1867a118e45a90ff04b628140a1893a88370b0c36a83410042160c0038a2f0b4a106c307896c883728bc19ec5830a8220ec40184190b4e1c344a087b503aa289a161c3410042160c00382c3067a28bc2a08c15076f1b0c452433d8b060cf42a08c15070f1b0c505433d8b060cf40638ac9070e1ec43e888eb10750e1e3e18a30867b160c5028381070e1ebc3d887d10b6228c4367893a858700841a08007058628bc2c185411076200c1fe83b685870d04010800705860c0c51c854108350b0e2c1833d018e2b2451888eb1076200c7078c150d820ff4161433d8b060cf440190011075106e2c1841a876f0c0c45e8e0f076d0b0e1f483d115621b7c55786a10cb60dec88d8c13058636241da8fe300c6414a20dc83b1006383c1fe83b787a22ac455786a106f629e21c3c3fd0da610841e8893e867b383c3ab830307d208f41c4833f067a1a840a08ab11bea24fa1a0c02113e6322412dc7b10fa217320b5c883149e21a2015c1fb14ba38bc2ae8c268043001c20d8021145e15042d3870d115e12bc6d78da50aba1164232847308e2132c6cb8d8b18fa36cc3098e2503ed008620d80070b4e0084517854102d6167c45c84af05f220143a7890f1f7a39640a084b31b32157475f84f1099629747bd8da11afa151469c83b700561efc38e8041053a0b4482a8eb91f4105ae46484a902d622f454e888882d7001c51785410b06169451785830b5e20044228a71114e21f485a8c9d04b6234444a4021883605ac254890d0042243c1a089410b0615042d78801108a29c48bb89970a82160c2d79177100607543ab8deb0282123c1f3898b13520e1c4b943418b0615042d78801108a29c4401886f0eae0f9c36a85411536293c43f8881070e0c0c55b81d5110a1ad47b9833f0ca238620eac4b7233505ae20d8021121a15042c185af1006383c0b584af03aa2184898887083ab1d5c3678a4f111505ae20d890d0b0615042d78801108a29c40108007068205ac39e890d004242d42a085830b5e200c0ea8ecb128905ae2c185410b5e20044228a7108c645dc0b589988683160c2d788030eae1aac2d9869110c21c4c445402189ba24342a085830b5620044228a711416243401088b9128215042c185ab10061d5c05a8deb091e2ed40a089f3070e0d0435a8a268043243437384af1176008443646e7921a15042c185ab100221145388a0b121a1b9c4a0846314711b9e1f185410b0616ac401886d117a1b9c3f749478b56200442290e912311fbe2a0886f1536227a20dc96f000e1fbc20d8a0b143229c43618bf1030e212c4f4872114ba2f6c50a441b8fde25bc003894709521c5c50c854111a227240778cd50836068c4cf88351d96396451049478b06251a3f7c96f000e1f8c2c18a0b080628bc2a086c30fdd25ce35a911a92df2434487896f0a82160c2d78801108a29c44fd85410b0616bc401875703fa24c453e8a4f11a2) (ReplayFast.packedGroup 6 0x1e8c3e7880301aa13342d5498f82c61ee44f347bd8f7a00c44db853d110e1b4c4bb47bd806226dc66a86f302fa1ef4369898e936f058c379874b13bd15a60cc838f094e406c04891610ad207924a3c53d128d1e963d285e8914714f43ff8523109d1e5e45188830f2d225e3a58896934712b4432497f97a628ca48bc705218d23861f3901a8e371c6c4f248d185160bbc3c3c67d01c91d2e4db8a708e37266c38d89f8870b25fc48b41ab831a1ef2018c1ab061e00c44e141ab8b0600c40d589d8806300c42ac897280630e14018896c8e3b07bc0f2853b23d5126e7068f50870b126c1c244d589ba16c224dc53b12e6126c0af8786870b25cc24d89af070a287c5bd872c893726bc24d8519006223da24dc941144e1c744b9874b0a7a28bc24d84d51415126e2c383fb079a214c2d8849b0eaa293a3a5c5870e5b0fec1e685af155e20041bd8853170e282a38ec71d12e5135620884d48e3b44f450f4519834a293a287c09703d9135612c874a884b238449e43eb935a14f44d44385a27a25ca118c18d03e1062e8fa853d181e280a0a9c3031c7a00ac0a9411580ba2e8a015c201005500c64b98031012225cc1cb80310f3615840778ac9082a169c08a83ed0e1a109437485ff0d4619b208ac97300621bcc20a91850d9a000407788d11592169c384871d237602b425385830b62200c3ab89a3127a045470f88e11b5d04565a7853b08b2365c287901480632b2420a830f12e600c48a783eb0f12085c0af8e270ac20454118817d1e3e3d3401b91db230a28bc2c185a70e1231f46778d8b1a86062c6d784d5239222c44d48267895a1f620c5c53b174e16bc6bc8801070a062c3f3804b0a3100c620a897315a20c0c0cc8b89071638f47958267230a38748c4856b01e2054c0f2813f0e5a00c47d2834295a310544b99185158e28ba564c4151c8a25ca563c48d12522afe4cb9179114d2ace0a08a6e919b001c46688c2840f161c8bd820684a3012456c8250956338fc0fb4aa19dca46422d2c5410b492a7e7e288029537377c694850b1bad2a467498fb892b70b9c17186232019147628e895a950333bc0e48c7c94f70a5c1744a6f87b2161c1044a618c8a191c2ef462d9f9218b41734a5f8b3e3f2c7bd462d85c6394c728862d201928ee14783e91e4928de55f8c5e8d4b1a943b14a31982207b233bce730ced1c9e257872694132acc6f949e9810a00524f2c84921d1272e5cc89d89387058c4b649b992c60bbc4a6449b9c162114111849b227d26de42586c30e42141a4d9c5db1f9d058e0b189f293330f9c72348bf9c1e22fa4c6cb0521d1258636680010d86278a186c69d0619147628e81c90386335a4adcc61190a06fc62a4949900612ea283c58703e612dc29e8949031d058e28381631db2287a4a4cc350a2d239e29e917c91c314f449c48078d8624a23b9c02111cd141e0b18772893f466c283849e8ee700845fa88e682c71d1c0b189b68cbf1dcc52f8af702a2159432f4169804223820b1c7471292058c403895a82c705a40b18006900f201c46ec9d5087712344e0416391ba066c4b0808502c614ec48c843b03c9233652788cc88770dec21d497f85de241a4bac021118d25ce01088ee92df282c49d885b126d23467138789018602f4468496191ba058c46e819b010a079a4adc02111b5252637f841912b524fe17788848fd7008442e47bd8d8629c43f587bc8f3f1b0c3e2459d8b0e1bfc2ce479794e2228a392c1971f410c4e2a68be0855f164c1e980b9055e44c441b88410f3e1c9418943ff85fe0ffc8898796880b101488542af8cc202e41579130921f064c82848ff87563f52476cda918ea072c67448eb80ba3adc03748e599ce33440e28c4c91c701940d840898016397203ec08900f91bde1ce87eb0ded237e2c88e9e91bb461c82082c691a32dcc2b18561045e08b41d980eb058e2cdc09f4807a312066438b838b100d23265ae914c9177194c77c47a787a60a2c3d348a5a42e034c73f8bac91270c240aa910e8f2700fc144431d87a61e4c18e873a91071c6c42448818122388a212c3ed08490b761e382dd06f1146e208851a90db0fcc2cf9135171d20c60498b3a901b1b3450480008f4f19f43d3480781ce02440a981e48e6b02441c8831081cb03948c4465f818e0b1c39a81970cbd084e1f78af7018e084c38e81510fa908560ae8214900b02fc88f8bd900f607b23f7c3fd10191f0e11f817885ab1c3416a47bf8d0a32c23c3c3971be11d6666a80ef0322065c88f871c8e7b09648198cf3072203b40748e7b00291c76048812082a7054c0b180148e33167c713912f05ab44cc16a8a528417166c1ea83f1244a082c0a080ad09fa1b8c720471387223bc237dc6c311c5129628884a48dcf027c07f42498492005236fc28b05de460236ecc2b22610cfe1c4833e8da707cc86684b714751b3e1718271024d1aae2ca84fc8d4b0f7436e469f875a0a545884691949e1d541fe8b951489199e17f8edc8c9b0fac5538157106a0862267c2ef06fa0bfc267460f8b2247fa2d9c3f10cce17e437645ad91da169624688e28abb0a3c2088c0a89e346b46aa449d918223940a588de883b127453e42c3a41a3e0c0d841d587060f2c20e416f806a486a010c16f112600820b7c16f00421be486780071ffe07542c189af0586250219ec7b5144d)) (q (ReplayFast.packedGroup 6 0x2664491431781ca013410a831706561d1c4be432b831e374439a88dc862f1bcc28c8996842b01341158215121224644688928842b1bcc494419ba3121c5c0cc838f01ce224c4f4831081cb01340c7822b091a24ec0728a1b133228ca072c04d031e00c44f880e51359063e8c380eb01ce39fc0cd854d0b1d0396201837d1489029633e88870952127a03cc93d135a07cc266404d809a01e4052850723062742052c079014a22c2026c079031e01345b489a8809b029403c804d00620394515418f814a01e4026803101ca1ee444288b3204629da03cc0a5031e058c10a8079145e29442d38709006219cc08e80d50b02288c13389b080f3058c18b84ad0a7a160403c8a3d13b90c5e08e8162842b085402680a505a2461c5179189031e12b429e85810b5620044228a71147a270210ac04d014a0b448c38a2f031e14f42c088871129063e05287b9145e085418b832b06aa12b429e85810b5601e4400884514e2288c0c784150d822c7c50743558a7a1604256871f0fb226c2195c53d0b0200c425685ab117e200a18bc53d062e2f2445e4317806221fc53b88a0842b0134052803101c9047644a8bd31179039620a81fd0daa45342cf912307e62c4414a832a81ab1a9c6e140a5809a047406a80e5042a0c5c4e880a51352263451540a5881e0f94052919f0efa0b1c3924317a392160c44389c4842b013406a8163023a085418b897f009a0854267831781aa04744ea80d50976058a10ac58101ca013406a811d229a467c72c8151017a1ccc1638b731f42472410a88d7244508564e3885b1375039602680d502c6047407289d10b0608541f58886842b289414582ef042a1e1c50140e5809a047420f80e507d60d52072c41f009a03540b1811d05de0a2c26783170cfa039450344cf8b0214f4443441f809a03540b1811d083e275425dc53d1792277220fc419009a00c416ac5a705a90d562c08886862f0df453a841e842b0bbc0c8c3cb0fdd03563cd8cd501de15842b68197032220d41aa8215002902ce8bc89a0809b02cc06a804d14a20c5c25d86f10e350c5e026819b14a2035405984bb0e36161c018859d130a12b451f861710161b043d984d30a2e2642026c0d501660c5c02691790a0d013618b8163099e03542c381f301660134018888f116a2214455879703320e3c8c490ad1e4219f40bc878b14cd0c5e26780d5016612ec38d858722f228fc4d28801108a29c44c88199062d1c6e8bc899a8de31674283c85512f1133e06a80b3097616744d444bb8166013445840d5927202ce026858101aa02cc2678fdf0eae200c25d850714a228fc4574507947e22d2267c163082a1d2c378871b0332133c3608a2f097639a4283474b8062294444c917913051c6e018871b0e9645e44c3474b806214f48be874b13011c6e44b88b48de300c4517889911ce260a059c0d503e6160405981631fbe1d543ab8845100612ec517924110761b0429d8f43096a1e8a059c0d5009a02cc0cc86f11fbe1d54422871b24811bc62c086f1095a185c38dc6c10a2d02ce2c080b3029629fc1be8abe81670ff42c080310de202cc4c546f18062227a06ac6f101aa058c2c0804d0e36240452884250f4a16bc4018e0f14d2238448d890a8f4b03542c084250b5e200442290e90ffe245238dc58110d2218c33e8a51084a299a378c0d507fa058c1e584190b0201342b491fd095a3b1a2b4c8610f8e218a28bc39122b103563dc8a2f0b021ee40268425158e035449985810f72105421285af033212dc40087e7108a133c36086f10a2e125c0c744cf871e2c5a06ac031009a03541e581990b5e202c3d98c150ba21b041bd915881ab23f443289a30fb1013602687a50ad203542c389d1033219f44408a66809b1e940f9856902c603540268a51099e27fc4d284cd1399133e06a848d140501360f98163099e013438d89c4809b058c026837d120501368c283f50766066c8c3858714fe01340a0853b228e228c0f344cf82c607cc26789c5133628443d389f8899f07cc48289ff134a133c4e649058f7a240e4c887c713791ef65388dfb09a51e962b480d51206244c3d28925091a24d452887c712591e9606a85691226462406b85e88ad3035401887b9012203bc37985690b0e1e940938121094e02b42d88e6716251e964f089ed08061b0c25487c48ad32494246893481ab16043d281630ad23f7c1ea87550eae21143d7880309761ef44bb80d48f7b12ec0b18581120a1ef40cc85af110314ec4404905a30a0fd40cd918708420dec893883b0d8214ec61f81ed1147021416347bd89a626fc46c89928ad31e942c080310f7a294448288a30ad2251a482c91521d235942e647bd8f4a1604482918f0f7a12a44a349058f4a160445187bd230e035c2f489188f7b24bc48a87c712091e962c0809101de25bc4ce87a50f7a049c7ef84a722e926764b787b901de02442c080d5133a26dc0d28fde936f00c428c8986933b160425d88030eae4804090496f8f721bcc4b749019202460c488491b90e2460c48d498f85de1fbe1be87ee92ef294451747bd806229444f847a5895212dc29e85ab2336200a06ac7bd01aa1e94441d189231e035c2f489c68f4b00c44c78883133a1e944bb488398ba43343aa884518f61bd2266c88321d10356018898f03e61ee44ce80b9219a12a43aa875b0eae) (ReplayFast.packedGroup 6 0x1364d78a27009a01a44b685810ec101a603488b8835745840c5d1bb00f328c40f7406980d214ec027818b006201e41cc914d02a2396441a886d012607b4031827e8317013c1cc82cb031601a429d84090122064e2c3871d03da05040be922d14dd062e49c82cb031608240278941073220c47ef87551c163ac20c5c19300d2013c02684250356289429d818b06560e3c3aa8ab3150506ae29e8a2e832701a402691f481bf2a7c2d74069809e01a403cc5a7122d01a603c806901bd01e610480791281037e02680df12da28bc0278a270356450c50540df806227cc4a08a270172037a0b6c133037101e62c185af10061d5c7ef8a26809f013c4d08079009e01342c189650ec222ba03cc04f00f2169c0b6912f0cde1c3c0b58dba82db05b403c804f239201a43db8a2282db013c03c816d225e064a0b6c16d009e064e2c185af1006383c8988a2282db01e40348079009e160c2d788030f9a1f8472c80ad229a050450d8a17096e136c35088211ef505ae3308a20809f26bc0b5804f11aa22e20b5c04f0b060134133887c80f70684711404f82d601e4018819303d60fec0278207226205b454e8837094e382c11180d700f6049a103c583079a0fec10382a1238e1eb43d88e0b0fa2088c2d880d7094e46ea150c091079a0dec1be81ed141e14ec8b98ec501ae0bbc38989dc840f05f40d081f106fa283a027c04f13ed01ee092807b0671013e0b6804f153a05440ae89d9094e1f548dd41eb832601343db8970832701e40b58069a29a396419c807b233e02f45ec8151225e1a2c2a9808d089611ec23f8beb04e601a20b6c3fb2262081c420853b0fa21c020b5c16b07fa2e343d887d105f105ae45c804d079a01e40b58161225e3e7c0c983fb03d60a8433082070a7605b2150d12f146507ae0268079225e05847cf81930b060fec0b081eb2262081c420853b0a4507ae0b08f9f0186085c1d683a9225e12340f58a0f13ba063c41a87d52059081e8988661106e2a5c705837b141105ae01885a702d60a8438486731b862ae4519416b809a01e40b585a705421c241038f5c854300c416a807882d70f342c191f50b5e202c0b587b3229a396446c833912d6123460a85d112be2554360837b236107ae1fd83cd11b207ac5c042078b060fec1e68661145214f45c0872d13b507ae19587ac832702b43fd897082d7200c707913112e101e6026816b032607ac2c3807901ae102425491ca834b160c3934193926605ae0b580790326035c2c384a92399064e0b58355009a02e40d2418f8326224a0b5c0790542035c1fd82231c161eb40b5818f173223ea0c7c8d9123105ae06b890907f6088c3b4884f1c161eb401883cd123e134c494814ba27e19d425c4107895e063a072c8490ec6200c18b85ae81bf052c1034079809a037c03c84a901ca161c15785b110061d5c1e9816a81cb21a420388f480f3013406f83eb00f2041c07284a9070a2222072c03110fe12a407240798b0e01e42a191ff0eae200c51f40798b0e00c443b8873095201e21f5c3eb0806101e2c1876088070fec01892290ad2255c2e684a910a63a6c465886687d7217c478858304cd0f4e2c38760870b161c03c431189362c62157c94b22f221e20f5c519129506962c188f7034a47fa03cc5b11006202c3d9875723fe37d40f9807881bf287c16580df128214ec0f585cc85171a4450540df8622037c2c1828b0b5e200c3ab88a881bf013415782a1129a037c8de43118b060b2c1fd85af22e2200c405817d0eae1ecc145831109a6293c3898994862300c43b6428b85160c421aac04d129d0cae7058845062f19047be423186fa08c2104c03113e507ae1e785871002200c4058e0b0eae1ecc6f98209238e05f40a0837b03d50c46018891c859701344b642af9372254a150c04d11ed0a2e1fd83cb1d8a45c4557817d06fa0e143898a0a845705e40ff8f32842b328c0cdceb314a9063e23785b081cb45dc2c38899017245d430740b18f7a24a203cc3d307fa0b2c15085d0809b01e402685a701ca44bc30e870b1b8202c2072c07901a2169c25984dd128237e464940b180f222e2052c6311f71021668f8dcf0a16373203cc04d031e08ac0728079014a02140588163062e264c49389d503e6101c14540b18de6281a042c0a500f20394026818f0456066c8c487170332039c1fe88931cfe0054042831103ce0dec29d80b08337264c3a68926814b01e4072804d042a029415791890e2e06640cd80e7112639fc00a808503ce14ec2548ecb1341029610a80a500f201341958735132d085607280a500f20134115821507d608ac499819b0ffd029603c80e50de60294157c9972262198405c87ec814b1bcc03c804d045624a203cc04d031e08ac05282af02c601e44ea42af814a0394026818f01de024409080ad0ff626b2052c0e50b0a1b6c026822b080629c4424884d1c1e1c8c1aa80a50cf10a2e14582ae880703942c2804d04561e6c07780910ad615845388849109e1d5c70787d108060f7471086a10242049c05684a7041a16ac0a08ca0880729c41f5c8491c1e0d568988908862f066c44140e581ca013418b83550b0e0fac50591890e2e06640cd80e7112639fc00a808503ce14ec254851f0b550fae37989fd1332283a1aac31701ca01341158355141646240cd80d70bd224421aac6f31256))) (q (q (ReplayFast.packedGroup 6 0x20dc42280b70de9039643e80d9805602cc1fe804d07ae22e407285571d0a457405680d914b225f206cc0d916b20bcc56a80f58df215ea072cbb113a21bf453488371c162c6206fc2cb000102ce4ec896d1172287c026861d144e162c4bd404d809a2762058c5891d750136026896d117203645b5409d831a1b0c656404d943e00ac02689dd143e00ac0268971013a287c015804d0c3a3aac514409d943e00ac45e804d8e06431a018c007116d00ae0038a348043035c36f4007800e0ff44b98163069602c42c383cf034a013453886c3109221443e287570f6647fc0898422800f02cc04e8587000e0d2c018897302a60a3c06f80f5004210540158163095a16c4400884514e2282a059c007069625cc0a980df227a22b204ec00712e6054c89e84ba80570fa455b819907162e2426b8c3c8043001c4b98163069600c40a983e90056008404e80b31c9a212411940b3899e02761a58007006225cc0a9849d004200ac2c2816307d2303c20f80e4805700ac1ec89730042161c0b1809d070e0d2c4b980df10f50276003897302c60d2c06f8153227a127c43c404d941600860a9834b000e00c41478973227a0fa42d380210e162d445a987e48057001c4b981630696037c0188153227a127401588f911ea217c01083fd0b060922015c34b12e6058c6078a0b000e25cc1a58031093a054c4a180218daa0824015400786960b540b48007069601340b180f500420f8c059402184160d2c010875710060be2010c021000e02720b4c00702d1082e003889e8167406c4b0409d93d62ebc44f4021800e127448f400786960b5426680210872001a010c0b30042054c1a5804d07c602740b1820b1c9a2124538848f069601341f1901b114d082e1a5848f1179027624e8163069601344a2886f013a0f8c400884514e2406c49440b3816200841a5848f06960c342e640b1893a2502010c34b05aa0082003c49d000e15044634021816225ca003c021000e230a058c0b1099a058c059834b009a03d436683e702a6134c2c3828f081a1b5429d849d084a0f0440183c70eae081c880820b093502ce47080b186960b5426680b3080e02c41e5837f0ba21ebc3ab85a5097102c60b1834b0f7a127428380b0880f02cc3b9834b009a058c07a8107859618ba059c407020e02cc2668439921a0d2c282848f09d5041e26681630696013405981070872166c1fe8153051e0fc42c384110696169c38684dd0dd239b474d86ad0f922d8a21cc34b091e4082059c407095e058c21c8a2f231e127448480b3118e11bc43740b3893a02cc46044af899a12742a088c70696013424e8153126621bc2c184af21762bb226acecd201d133620384cc899f127447b430d869622bc1fe830d117913361a584cd09b6135426784db8696058c26d87f5100221145388507891e229a26dc34b009a03d436684d382c612744038000899b0d2c26684d309ab161c2d788030eae4684247885c89a71334267c49d12e91336266834b091e22e2083c49d020d13360a9834b009a2bc41a5804d09760ff40a9834b0b0642ec73c44bb893a24ca25cc021093a058c21c88cc893b25cc0d283d909390e1e1fe834b095a0e1c3e2449d897212741fe84ad0b06054c1a5804d162a058c3e286c312bd12e624e834b009a12b42c183fd02a60d2c85d8e9a893b054c1a5804d162a058c24e84a9891a257a24fc34b12ba359417c449d869601340a98b15228625921ecc1a50b060d2c3b041a5880e22e20a9c02102a612740b1c34b009a037c21c4153834a0d2c16a849f07b2054c0b1834b091e246224fc3d9112906961ec849f034a236a24fc34b05aa0f642c1834b09ba16c440085a709662cc48ad89ce893b236c1ecc021069621541ec449b891a1b3400088070936280a1ecc4a9093a0d2c02683e301be10e480d83d8893b12743a3834b093e0b5442b44a986960b543f5449f8696037c457449b8696126a24ec34b10a9126e24d8fde82a70d2c16a815284930d2c47984af0f3d06961a5849c81cb0d2c072415382a625541a588550e7d054e45c89d906960692015c3e9071600ac0a98303202638f4124449d9d0a0132059c34b126622bc5d084390165041e2c1834b1266041c457449b8eae2522242c13702ed097e1c8890f1d06067412f40078696001c07a804c88df1e0447b44258696135220fce4d1251101e1a582d488070374570434b8b4e0d2c41343eb900e24f21ecc48d114d0f4e6668ca90a2a331a1c2cccd19961424663435580b206c21a5c6f9218e25ca19ccbd922920052177c49d05de1212116cb7304590cae2e98fb885df05140a4892c85ab037c4b9421381d63e8402c812681bf013416a90e7009a0b5439e82130b0e12a42d88a0b143e0bbc10983cf01bd0bbe02682d50eb225b216ac9cb05aa0bba186c3d51006210c40542ef93b2169c38687be85ab25b4574804c84272504026821305aa2f344ec42d59282013432f896c82a70e2c0a94251803a0942165c50511ad0abe2c68e3a8543176c30c4267818a28ea104c1ff0ab9081e09e830c804306ec01041eb8daa1b920dcc3e915c5064e0ff8bde826318c467a40df8dfe214a034c6d7026101364d78069009a45e445c404f869634e2026c04f009a18744a040698122013c1cc82cb009a18742d3853907ea25042c383d903261c7429d814101bd) (ReplayFast.packedGroup 6 0x90435f8f2f0e0e054c6bc8da5193e35a46e18cef02260c6444e4217a1b60b020ccc1990581077631584ed008a1b220d2ce5303423f5a07eccef1a3606f463e40c7834a20b40638cf3013e03f40d4824681fb09642088265034a1f8c0ee80c701fa23bc84b8675005618f410b822307960e0c3c1422397da259210bcbed12b1077637c90e302a50696679909704b20b241a481a507c60fa415d82b504160a0c13f839111de077406281530e0e394c516821702ea1afc47f88330a96087e63e88e91b5d085e79f8dc31b76355463e8d430bd609420eeccf3212e06941f183e9056a0964105827f042e0dec056894103ba28e210bc93300563c3c01a803907223944383821705de346433981531a01085e2aa84ff1ca61ae2105c09f0236416a0eec3fd0dfa2f3a0d2d09719e609641478411034a03b47b2911f06120f1c7288eb515b9069604f8e29211e3c3c82d8bab047e066675a85f70505065e14790af1c8106462cc8e2701190026005800904ce03fa0c6c5f71d69058e1e78fcd1cf9001e003880c82bf0204026839709a2057c51783050f122bdc0608e8317b201fc0f240fd8102134418282ea81c7166455340c9a1d22124426884f0f421c8c3b480e2816300ac51780fd0162032407e90ef219606440c683cd032e054c0cc898f02c627720ccca0f0dc2280a0cbd0ef0cf627dc36e89e283230f3448f89451252246437e898e81fb03244a080fd12da27cc25881910df217242ab86d3144d0646246828a81fb25b4064829d069e03f44ec418d8e0e291a0b4c0611fed041e3198b91000103260038a35019227ca071c4050cfa038c25240c98192041c4d7416383e60f2c1fe837d05fe1b0c0c88a71107a212442589d10e761e641ad410787fa1c1c51c8153128228bc2c9810712da41e48328a270aae43242ca8daf0ad61a9418b4107a1de1d643668a0b13b21a148728c32819326bc4f980c9020e28bc0038a350aae25b42468a0b02c61cf44ec4163973219f407a8c1682c3447c0944107945e0ff4513896d12823f7c24687551416382c11180d717263472064c007146a02c62cb8cae811b0234083802a811b025c0268a2f03f600ac2d085990daa452c0408e59233e3b042be84c3096a02b489783f3094e032404687790d7a0d5c32d8a27016225b2064c04d145e02040b0408d805639642cc83f301020134517914b01920d5c2d085510cb602341bd81fb0daa467c760857d096a02b489785c50df2129c45c816301ca0aac4b6416392c602c450a40c9805644bc0268a2f03f616842cc86d5010239648cf8ec10afa130c35e85e10aa206ec06482d10a4a22e431b816301cb039450f4163800e151c3ee881b000246e46af408d809a0234517416185a2461a046ce59233e45340a8808d0146154c897859f0daa07ec0f68f8101931a2c23f408181020fbc8a28163010203240268a2f14a22b945ee83b302c20ce20b1c04d0aa628ba0b0c0fb04c5047656589b4810300ac04081078b32013451785a10aa2036638385c481030134517802b0ff20fbc2cc8af7042e1d742d0855117ce359c36a800f009a28bc0fd8487173e112c040813108fe1de456b404d809a03568a8802a8167054c6dd404d93e6013406a86f90c960354015811d0df202cc0838a0b01b225b2083c505020d0476026802b01aa1be408e815394721bf450f411d882216640fd83f3225e294c89985ff0d7a2a6406fc28f0d3d03560268afd005603540a986db0e0e037c059896d07ae047206fc1530db61c1c06a802b13fa22bc5388849109e383c3b48a69142e291c06f896482a703540158153147201341a3896d079604720a9c0d50056013451189fd115e0d1c5388965109e06343b480db043d04761188a0a81cb0bd44d740df81b62bba06ac02b009a039406f86db0e0e19cc06a8a2681cb10448778599225e05842ab821722ba1c1c1d685c50ad613ec7a086050d72394c7cb40df805643bc0268505023a25c472c80df01c90476015804d147239645f680e5809a0964819914d07e61b5420890ef0b3214140fd8b0d0d3e2c44345871905da2a640518fd7099215f428b8a650b6e16e43a2847a81bf104484b883304bd03661be8666809b00ac026915113e5013606c802b009a43bc21d40d981ca058c06f804d01b200ac87786fd02a6058408e82f3127d03960b180e501b1058e282804d01b200ac8778c4901be1b6c18786cd0596058c0a981610ce634644fc899b188a1e9a0b1c04d0056312406c80df0b32168c0a981630df2203c0ee8ec3045e0ea4586416394d2111c41b41538b32168c4088b07084d037e02680d90056312487785a30db60c3c3fc8e8515ee003c0cb822d00c2037c07288b10dfa0bcc08ec1911405039607286fd04e9039636d86fd0239037e28286cd0ce634641658d2f1bba142c2ad8de681b3276445c802b01be039406c829f136103661798e8501b228aa072c04d229a054472c912f07e61b542cc85a30a0a07ec07282d116223b0c051857d14be009e01384c881cb45340a88e59225e1b54179859921de168c187850503f6359c06084870afa132434a8a530df2064450540df8056013487785050d9a312406f40d9896e162488382d90fae0e943d040b38ab6203a026c0b3009a036407289550dfa054c4b38e852306253a0a9c0d9009a02cc37e83fd14d2)) (q (ReplayFast.packedGroup 6 0x444177839300620ab46768cfc85df0b541388273052a03cc1b38063035e3b9401580230b32098408884831e9609ac7a391650b921be47438e8904d20dec1cd834523b20ea41e482e9115e19d43c140f386ce09cc14a82d500c609a417786a901e50bbe13883670056018c16a826921960bb657d88b885d707f47a5874085b3121c3298a7a85ab09c414a82731eb10b46102802a8597170c01542959f9209cc1388480840f27cc0cbca390d4e289a049c4b1012500167b28004815302a41e3413d8f2a0c7a05dc3bb1e6d02ae14a919301560b8c7288e531175000e206914107c60a3c7248003057a09ac0cb82e4800744341558e49073240fc0ba828f07c602ec2069141023a000c8f082070bee12c404a848308fa153c54886ce800739241cc88ef018a4434155903f02ea0a3c1f180bb2196047420682bf15ba09dc13582e505c6354c00180ed0faa0f1c744813d0595081e47790cb0cb619a401986d90d46193c7a78c2f0236081c165c75302b10aee548862c856f0d3437d42ab8962047415542b5892e3432155cf47053f1b34145c27500010a061a68b2684eb43945054265810e424205dc433073202ec08e840d04ca10c41d6842f08664404738914121960b2408088ef012a12c415490f9024e04a40d9855501d22a4433980d308fa005c01b82730cde31640f989891e7a09d403987290d0e29ac6a88cdb063634c205dc40d220239c404a84b1024e04a407480ba84eb34340de8ce284cb103421789f321f21034738842f023a10cc1bd9141219614ec0ba90c502822504366896d000216b45939237030a3104506411d823a1be4859411d823a0994206825920fa0eb45a5418b936a25b208ec02b12a2432c13286c109623d1c1c6843321d625b408e8a268127156c12f80930315099e2cb802a84cb0e342088f01075609641b84249828a0922128c9f3028a0942034c6e91cda01a4611426387121d4212fc093096204a2121c633184908e66d58c77038a345a114c4fd1d5a0d5a102c563206907ce68a81f318e907d6277916483e706f467441d583aa34fc2f88d3683ab17d42f98d86833318040cc41cf839e34420acc8e502b206f40e58d1082b331c40e08c5681eb174c22740c992c624c42c88a191392032407a8512819324c44e48963143207cc2c880c8829713542ef40f98aca3b22071c3cf0409008601580210296282c1c0834d037614140d98419128225b4808876508361d3c0718a5d028203e4513414b804222e44a0910d12da404470587690f5a213c0ac8a39135e0f3420c81531dd6052c1a74159a022382c3d6876307f607d445c910d135e07ec28284190daa0fcc72c914d017a05045478a2704523a044f983831576075437c834f063a294c11c912b02b20bf435686b11f4a0454121425193e609260a48936804322e401582490042104c3388940804322e40158021141625040c38381117206ec8658419221a141436689d9144e26bc52e86c313e60e6c5e883fe8493008420c8941144e0d0452e8a0b13e6054c5f84021928200ac86580211416436437b40218056432c4ec910d135e106420986711046054c0104247897a13140bb424388222c72119c5a10aa21972118c5971831088e2e4861b0b85085e2948bff0af907e62d186ba83bb16542f2410398ea32640818cba839b2e9462b81c919a106960d28a37039e073462541a598b634840e58cd28137435448340319c72295c0184003834a07fc1d781fd0faa03b404d800320fa00d477488ef03532b3452581bd15e506961cc840d075e10aa003d0cf000e1dc46248704831335cc63a81c919d1001e3f18c49000d00161f483c723aa00140628188833300f422141898756307208fc6d507da2adc20985a303fa165c18185dd0bb2194432b86c924263dcc7e5838906e503c61fd838103062bac768839f06b103be2ad81ec818f11f42df847e8033425c0638217023e1ff447780ef19e6425c00c8259018e08cc0cb83e307560a3c15b818904ee03c447f81dd0faa12cc419854f0e0e054c4728c951b5d03c620880f1034a1c1c0a98198834b017454881b11dca12c421a870f034903c607881a8834b01740d88ee5020236cc6778c7d1b7620746cb4199859201143ea84b30a9e36cc6778daf09e231f20c4c41106923cac1b887750e0e054c41985051b2e07e46aa411fa12e006412c80c70466065c1f783e307560a3c71b8411031a11d416082791e560dc43838153046103be84b8259018e08cc0cb83ef07560a3c71b841101de063416082791e560dc40d286be81df33cc84b80c7032e0964119801901de0fbc1f1828f1c6e0b243fe81711dca047c2588199086a1c3c15b8db318fa35546dd85e3031103be07780f1064e12ca00cc0c7212e096414e82c90692088c00c827d04ee0b0475a86010486091c6498d391ab6352483b86151c36094a123c247191e122c6ab4247895620ba121cd9b192e122c6c040198446096484b80c7032e0f8c0cc82b704f20062120c48104ba11f200cc70702a636cc63e8da5193e35a46aa8dbb0bc600641214233847e023c0cc422384b2088c11f808f04fd088e2088259018e425c0cb83ab06e23cac1f783e3051e38dc111818d05821c1c0a9827b0463069447786bf045b2a046bc4223882209641d583711e560fbc1f1828f1c6e0a1c1408097012a) (ReplayFast.packedGroup 6 0x99c8f84157846200aa09bc26724250456062880481e3104416e4089811204dc0b940af943e02bc51c83d102a62baa057ca1f043a03c47688769109e045437c818b015e439208aced10eca1c843da8a27073a02bc51740f193e6287c1c08667035e28ba057c02b0b42165c057854f0b8902be0dc8a270702060c20086f91d2225047688aeb172e03c40578e59229a055c3b2839f079a19d412782cf02821e644d789d918360d7474182e70a761b0408a8c80837300ac52e90c512821be41e78aea835f060c1a481bb043a00ac18782f50736287c1e5841b1e9606bc86286f915d506be0dd87c1092606ae1288cde820f041c41c41a59bba376469385370a1a28ba0c9c55f0af9059e218840d01f5056e2e5802280cf18d403385a1089d04fe15c866c825b30440db4009805612c4004405980b2301441281b0824707bc0db88ee819303240df81cc8243079c14a407797c6121c0538120808b029c0924009812a0022019c02b0aaa1722004c02b04ce01dc0048033008a40da064c1a5190607040e28c4e808b01dc13380090066120c02282ff0d5a2af2022c0770056002402281ed019200cc13384830b6644341f88123025a17742ec832d231603147db412d890604b427c86ad14c104b625f8a608247099c7b986b5047a29e433284f90d3a0552022c009019201140ed81aa819300cc034cf4700550116019802b04ce0024788910d07e22e740d986bf0d6a0c0c11e833e806701dc00484830066011472d8126808b00241338077090600ac019830d1e220fc436a85a12296112c2e0804500d203240c985dd0cca0bfc1ab81b920cd03267b2911f035e048c06487d51e0a105c71b8dfe80d3002401582670b42170403b84830066112c8a58f11221a0fc40ba8069223e05cc064812280d300ac2d082670daa064c09a85dd052604b2022c0090056099c2d085c100ee120c01986270896452c88686d500d2064c02283090bba0a4c0ba812d85fe2eea034c0090056099c2d085c11e220fc488f824b0246032436386e30d1900ce03b847b0013049c015812d0ab6002401980ed01d200ac00182eb002a0824034839b03ca153c0d94069806603b4074801500d23d941f8828f04ce1b548ea82df027e121c2be84c714c22c0a09fc033051e0fc43328730801301a403c803301da3d94074828f05d600ac886826707e21b5405f817500122ca400a8e15241615f4243864f06ae059c15f40bf8ab600aa034c079006603b47b2802b07e2000c14782eb04ce15ac2d085b71cda1ba4094911f057208240348f1905be02fc09f815b03c609fa0adcf2704fd02fe0d981df04fd01a61f883b3060a01a203cc555005500ce01585550065010e05b818513a500ce015826707e21b5403c8137008602fc0ad86ed0dd2196c33285b70066121c094857d05663c6434e80230991056e133807700f2010c05f80ff00c211f42d98c0d00de00ac09b8089221a45040ad81790d7a1a4c34b83790451056e23e854f1e0e000466082748087010c05fc0bf0251010e03c8137011201dc015826702020a7403780ff181a010c03081c70e06295c20581290572431c381912d0d9a1a14477815b00020a040f5cd0d092e345a0e3c417038e298c015910d02e6098a0e3c02b0a7644342ad854f038e23ba0adcd7d18de1c4469c41378026004407f40798056099c1f886d503fa38242d180e701d604a42e3911f018a0c9c03c815b0766089c10286ed057207ac09b8345045307942ad839a83cb0794477837f1749081613383f10dc60afc30381671db608f435e41678ae6121c09f833b20cd056e0fe802b1e3204e46464079876a0a4471a407780ee0c5c277807880ef01dc093415594c20a2203bc07700f304a413383f117cd01de03b80791ee61ad43328a790c860c1c5304079805601dc03c82671e220fc40aa80c5019101e603c812882ab00ac1338f1100ee44341f88129017e23bc2e181b70ae210dc0b886ed002204d415c82b301fe3c6416f827e80ef01dc09440c9847e3aa4044407784ce01dc1f88be7018a0c5c01583df024e081411480c90faa08240aa815b07350326093807707e20c5c0628267005608141148c110dda008c1598be7017e3c4432d803307be443407f80610486059c05880c8848700ac342814106f6443447787df1e32105c1b2823918f6274c12180b6862f099c1f886ed0cb600cc374802b0b6e04a405f8be709be07aa03bc26707e201dc2778be7025101de015910d04ce0fc40948be7086e139435a86ad061a01dc8a580b1143d01de186839b05fe120418b826b00ee447c032829480ef3b4c184836300ed0c5e1f88283232e019c1af824a861b00ac38190f880ef0bfc240828300ca0ac403b8f1885ff0fc413c8a610cca2f2a0e3c1c7128227cc2c882f508390bf651381471281071e4b68185145d06fe0df81c70386314217cc9f305eb0e0c50f42d785ae2762179c9a10e0626c2177c0651fed0bae865802a85b702d456042d5a11e42a2160c5430d650a560ac88ee82ff0f3c5db40f3852a03cc01585a10732088a079c02b052a09cc13884810a5a0b042d4836700c603cc0d780131e960bac24182d504d204a47a381271d5a034c16f82db02fe000c1cd42c186ce018c07981af1d0e3d2c015829504e609c4241826b1dca008c7a385970b323ab48b282610582)))) (q (q (q (ReplayFast.packedGroup 6 0x12c436a80c1027e014c0408add21b60412040c02b0daa15bc2b380d880a700ac2b3856f0052171436a87070056159c014856f078a15d4258802d084e086401a8081005e014c1e183b90daa0afc7d783930fc63c8c0bb82dd145d01fe6de8e39187100b6015802d0ade159c01485c509621b5401782b30e0e22e403f8b2280b328b44eb402f805615bc2b380290d8a1712016c029005a00ac2b785670b8a0ee436a824a805b00ac01488ef09620754016802f159e0b545268a6d021e2c8a017cb3903962932016c02b005223bc258805307861174234802f1daa077c3c682bd00561b542ba856f21b611d422e88ef0962014c1e183b9211e082c016872f1046091c5178059042e259c05b853f183d091e29885331e6a09820efc6d50cde2d044c4809b028a2b3a017c02b11de15bc2b3805307860f141dc86d50aea0b540ba8fd3005e3ebc0098133059e0b146148a2f042e0b044698a8c83ab00ac01484b10ace15d40ea89f5159e13f415641d580a60f0c1e2856f0ace1b542ba82d502ea3ebc1628e39168100a60ef824700561b542ad84730aaa116423884b108ca19cc4778175050a2b3c02982ad00da2cac58d8b2f167a07540148f38850b094452441df83be091e1878247005616fc5b7845908e211946048c3715262fca123c6d502a600ac2df8b0883bf00ac2aa802b0b7e073c0ef85670432109c01a856f07721b54791822f0a9e19cc51788ef168e226c10bc18515e9073e258802a82ab15f4271848482a34444015405b80b63fda098cfc908f904262058e07203503de19a828281df049c094809f176502a604382a080eb01d401540a184fe0a1c01d915280eb01ac03a810107ca398c8688599006a03bc477808103be454430e804d229616fc2dc82a301ee10a43398ec103f62c4433780a1015103de07788ef020201ac02685992296077c2df82a30b72398c86880350102054430e915100ea0f940fd81ed033e2f64050866f0ce600d40808ec100d602a41dc840d04221a1426185270cb203dc126815481ef01ac2e982690c8e0a12054c5770afa0efc02980a90a62116c22484510c1620aa077c599039e153c2d087e30376398c86880750202001c0fd80f7026206bc1698e87081a018c07740f7837601ac08084bd01ee3ebc31b81c502123a1c0078b651f062b7410b4131839e153c2cc85a10b8a10a43f181bb1cc6434401a83e503f60e4c0bb40a98bae04c441586cb0d3202a20bbcf2302ee091c09a8535060202a2084cca70212341a0e7c7e3053d03de04f80f718222f120d7c06b035e070c0e742a3809a0e3c7c740758056396416b913317c6001c08083e50862103420583f508663a9c2cf86e9229a17fc0ef88ef05460b5c08081df000e0f94218840d081601d42cf86e9229a233c16f407585ae44cc2cf83e50dd217fc08080070056199473190d1010223bc3d480750866450475383f508162f8c15182df8cba17242d08a2f03660b76366810708ba116c8e042a38d0a0dec0a081fb0a7613cc151832f20863b6c2d08a2f05ba010c60d80b685bb09d41a68d2c85af1c0c01542cf898a20a215bc5530a1d0ace1c78706854b154401542a1807204a205cc8710172222a040d15101010a4e2ad88ee8503018423e426d82524784241419389d241a2054c0a90325098e1f083931c0a08f4907831521b904fe2cc83b9076230a421340758c0604fa014c029102a206c7358ea506ee10f411d814900e9096e714908f0361093e0248bf6849738143834229845222e2121c397016108fe2ad8e5b08f508d62cc864c846337946e98dc7190e376c11a8de8815302a42be41ff87120d0a0f4cadb06a2034a0b5c16b133d051e4f78147124104b608d812c83bb164452790c303b905960ff8fea820b103414783e31689023e18183f904b2118c7d5808f1e0e3842063cd5d0a123562045c5dd200a2be203fc39902ca01fc04b828880ff0404015807f0732081405f808b000209d40b28105018e09b407740c7873210cc1928e7320ea031a0b2c02b00fe081405f808b000209d40808bdd1dbe03be07d868505ad022e1cc85010866040436685a117ba3c740458689012e37c40779139026614a407d803b002a3eb462385bd1f75022e1cc86cd17ba3c7404541058a9239cc045c097050d01fe082802b081a0e6421583b1075e392405f810100fe0a7c0b28595081a16845ee84bd0afa39fc76080a7015501fe0158105081a0e642198e4915fa45047228419017e081408081e903de05f403f808b046213648af823f01a20a9211fc6f912120bcc4c5894f07461eaa118ce13240a1aaa082c399017e37c4015840d1c9210ac72281011eae2bf48a08673040e08140808c9b020a043c65f8c7901163b940bc404d809a28ba10ec0fb188d0816102821d04532fa450f421d840a2ba44ec82f1135d0816102802a841331b42848c70840b10548c290ef053d079615b800083c735d463b81c31a2d06be6348d71038a34220d2c1af0349032e5ce80cb1485077e2cc804d21ee28ba0eec0b90cc212520edc8ef1282287c4f98a2f028a30920e6c5c903ba11a42b58ff4835f06bc5438de6838f117422b90388383369c2868d12837f096c1ed41b9943227cc4b18b5513f506be28585091a5d047e08f802a8063196c01840b1883202c20c8c1010321062e2ee82a082e7) (ReplayFast.packedGroup 6 0x99c0e78023039e00e40048fa300be188c13e867f0d0a19540648a852315032607780c91ef60fcc3bb82c481df073c05440c98c8e0b3c00481cf08863dcc1cd87bb01d2478a01cc62300123e8c02f827d04ce073c12f813f05a6049c11f867f00721fdc069405f84ce073c011862300123e8c16780c9026e05cc1a086b50ca60254077827f00be02540e782230252019c0d3405f87da002413381cf043204a409383bd013e017c4648bb281df0fb409b8009039e0cec194914d01dd032604988ef00123e8c13381cf00e2092c11e827b0bfa09bc12680a1019108f60e780950d0a2f1c13f423585da00ba0fac1f5045f01e48f0420d81a6485c75b41f58072049c04f805d182208d406981f521bd06ee0e78129039e09040dd8b9d00ca238c11a8013047a034a101c389050d07ce105807115be174c1228aad05060e2403181b305d609a20c7c1cf0182008c0c741e780ce113c0328378835b17747668f0b075646da0c1c1831781068e0688035027e034a0c7cd951f710496366862b0d921a6c1b740878252049415082c5010e039c1d482fe831312ac45c4183897e1a4c19c416b9aee033c1504169869a28140c1896882ab075458041478826068c11740f58806436466740b383aa05a2038c0950043073c0938129041601e405f807102ea00d4107901d00420554181820680e301c405980bf11de082c03c818904a23132059c0bf11de01c41058079039e051c132814f016611ac8a98009054605aa059c0bf00f2082c0a381cf04ca053c09388ef00e2062405980bf11de01c41058079039e114c030816b001203d4126416b84a219cc14a8207091233da0a7c1cf024e05d41519153049a0cac1204147817e23bc038820b00f2053c0a3818904a233720a3c147039e049c09480bf041605aa0a7c147039e049c094820b017e053c0b5c035203a008605f807902ea0a8c1058a2f0406083c4778071020200840aa830302d641f417a834d04ea1b34697414f839e04a405680bf11de01c41058079029e27cc0c4818f059e00244a08a2705f216341ea89af041a0a9c190418f841602fc477818900f2073c0808673052a34fc244801d19ee012c2298cf8831304041018a2f05c64534151802102d5053e4f982510292453415181ac828f02fc477807100f2051c0a78189040e45341284189840e002477189ae829f34cc4f9831b19b9051e35081751ef6081a00ec01d0b9e1dbc91940b3839e0902058c249028d01060e7810108be0102038c07101621c1c05940b1812a082c03c80bf02020b3c1498d61016245340c481f307360d9c0a78017173a0bac34282511b6a314c1278cf0829f073c04a812701624534094809f029b002406940b1817e01e40ba81551ef501c616780790ce6081c6db40419b22012c00d807100e623bc058846b0416050439587291d4a1a1c09481271b0607cc0c48d9d168209cc24b8d4d1b6a29ac6a98f7505920d2447581d5044e2ccc06080dd03d20a748278041073608f469e40b1828223b2038cd910096006c0a081bb017e097c09f81e700e211ec093805d0e5617ec01c80150e92110c5ec8b730256063c26586cd1f52053c0a68db905560c3c10180b111ad07c61e781f0862300247b9803e85db12f490542cd839e049a15cc83f059a1dec3c7879081932e740644029876200a20aac4f3017e419c339817522061b54133913303f608648cf848702a90ade8a68d770cdd068e20981a30f0901165f1804522d10a56103825119f507862c7829483b3287c45c8b5b128106fe18889ae83330a940bfc2470445045616d87cb0fa6382c3af81be819b0fec0bf407b86860a940bb82d304ce076404b8069068a066423d807b013219bc0c6856705a203e407081ed03c2065415282471822045401a82110572033489c920f232639ca0f0c12905d90766034834503320a9424181e103b20ada1a2c097054a07bc1a1c399060d04fe12f809f024d00ae09f802a868339bc0154235846a00aa11fc23f00550a4e149802a838f071c01541cd839a00aa19fc8290055019e033802a86731aac0154335a22e00aa001c00300550386070802a85570aac0154093812600aa197ce090055097612e802a846708cc015432d8b5200aa0adc15b00550aa6154802a81f303e401541f983f200aa111c2230055097e12f802a864f3234015431f8af200aa120c241005506460c8802a863b18f40154319868e00aa18bc87500550c563f4802a861b17b401543078c5200aa181c3570055008e011802a8603192401542ff985200aa17acc3100550bce407802a85e32dc401542e9977200aa171d0d100550b7e91c802a85bb296c01542d3a29600aa167ca5700550b1663f802a8583398c01542bda18a00aa159cf3b00550ab6877802a8547443401542a1902200aa142cfe5005509862e5802a84973c4401542478b4200aa10cc5b70055085e2da802a8417153c01541df8b2a00aa0eac5a3005505de2e4802a82d3171c015410f8b8a00aa082c5bd005503762dd802a81b316e401540c18b3200aa05bc6830012398203bc64f00ed0206230807f82d2049a029cfb91f920b9a017c88d005500b60158567077212c4016802f161a208c029807f01ba2a9203fc6850daa19bc03f405387721b641e186d705c60ba47288ef8805f00ac0178567005a109c10c80350052)) (q (ReplayFast.packedGroup 6 0x73c04a812901a601dc1488a8a807b073c011804501661c1c0e78023008a009c01e80b30df2013c477802b05d604240738d4100fa047c0948c5d015a287c4a08353156900f60e78023008a02cc0fc81d503fa1c1c36a81370afa1abc2644027807a009a022c04f039e0b7c85a8213036900f60e7810901ce03ac03e8160804f073c022802303f207540fe866f0daa009c2be402b83aa073c0608285010e02f406180950056049c07582c70c9a0bec03b807080731a14729841112b500be0e78127009e23bc09d81cf08f600f40db81cf08f612042fd815d009e04145ce805d036204ec6d88013005e19141c680ff029e00e40a5829716910416082813b839e120423d85fb027602a4130413b859a04ec0e78022827701740e7848108f617ec0ae804f173a06c479482611b6204ec78384fc82bb073c23d81f9015236c20a7c1cf056500be0d98ee9027600ba095cb9d036209840b2403d809e073c01e901d048e0cb411a4105839e0b440174017802e02540e78c6e802f041402781cf00d6053c0af80790252005c095847d045e07ca095c20b04e609e40e7806b0252049c6a4805d015a035c025804f0202487c03981330e561ca41a48687036a29ac0958715051a1ce43ed84a30cea1a0200bc01702b9057e00b81cf1a1e053c0e7806b090204140af816d03be069c094416d809e073c12580230365057e0e780f306920dac0af8279243d057e0e78101026637244628dca8267012c080813282bb073c687402180f24784010820b039e06ec0fa414f809e23bc00b81cf1a1e01ac0e78127025230445ba4017839e005c0a381c31add0536235825d051104ce8428f74802f01ac0e78133002e487c00d80ef00d6082c03c804f039e3394199814e826704cc0a3c04f11dd04ce0e781c51b3201ac0e78133025104fe77086870c42198a099c1bd020a073c67280ad00f2082c025810100e61cac7528e6b039e04cc038865b23c215145178b311afa34e428885f522ae10f2099c1cf061e0cdc1998d39092208ec2fa85f31bc211ac6ea412f845e1202084c1cf23c904160e78d8c820714bc7cd40ef84f21202070c45d02ed034600588ee80af015c14040cf80720632063c1d7235d02ce0e780b2817317bc15740ab80ca3ca2053c6cd03c9028e5be821a81430b84606409b83aa051a04bc2fd11dd024e70b8e56812314fc513407b84a223ba031cd07038a357202cc0c70001013e05f81cf00160acc05f8091039e049c12f804f0902120c3548059031e04fc0a64059817e073c0278091027e049c240806109060b440bb800b0ab20c7c0348e7f00ce0ce47dc8f8913660c448e1404f817e02440e7813f05a2097c005804f03be0acc89780091149013e02c80bf039e0244027858f04be00d40938e5b1b6101660e7800b060d013e0e7800b033202fc0498397072202440e7812704be30440bb86f906f6002c111870703aa453412181b8807f041c517403b9b5e365c2858d1a806312a44b5400b817e025c01d832501de013c01d800b07322ba43c9400b8062002c1cc8df103da018c0b640318076002c1c781ed086600c406c84810eea3f240844031809e0e3c0f79143216a00f40f6813302f213dc27381df033a005480d83e3007e0ec4280809311c20ab4205831f09ea3ebc0688e9508a202ac342821d00620162027c03b08fe002c7e4832480770e64005803b07c6406c03d403b809e002c0f7803b00f71b3404d404f809e0b440e7800b009a034403d88b901360ab412c821c809f002c03d80a108160ab41c788e1012607b4026819d203610cc280810907620f8c13780d10cde0624027810501b215f445c821d1d2a02ac16c404f95f6013c44440a180f6026e005828a80f7002c366838f203607bc0f683e306da00ea02cc0a3046100ee85a80a0801700ec11982a50016077c2ac8069097a116c2338059005e1a4c174400b80160e64049400b87320a9401d809703da06540d0819f03de08cc005866f02be098c72481791dbe39ea005c2a5012e07b40ca81ef0466002c0af83e304c61f0c86e400b80760a9404b81ef03da294400585630ae6130c530807b0582026c8b180a7188e00c2053c1031171026e0e8824717b208ac14c903f0d0901ee0688035019e083c14c91450d09002e152809703da06540f781d1048e002c06880351d820354108400b846600ec152807b08b600bc322809703de07b40ca81a1033e05f40a081d114a2091c16086cb01361774243800b01de05e204dc2c1014e00c404d88d3025e10242be922f044215fc05c8ba8814f2cfc2be81050865028e0818dbc80f70a9404b81ef031207b40ca81d10466091c16880f901c201ec05181a3042a2bec01840a384c60844817403b812e0e6407780a3054a07b40f7813301260744123803b0582057c0ae8ec10422149c5a1847e807704cc0bc803b0511028e15281ed0342067c0e8824703be12f418982010afa028c0538287048e19dc20680aa81df0e547b680ee83a3159c01682d28353100c66240ef872a024c86c80ef0d0a0b742018cbc82e7282c50f83f703b103be76c80fa819300047158dae81731b4405c402d876200b202fc409030a074201cc0091f46099c0e7862300be09f401c80bf041601e403888ef026e05cc1a0833707121abc10c914d0252049c04f80d303d200340d48c068073) (ReplayFast.packedGroup 6 0x8c1548069065a0784133816f01123ad404940178042073c0358127004e03b400d8e5b002e00840e7806b024e396c004802701da08dc0948037045e00ac00f804f11de007400d8d931a2e353c0998187145d005e02788ef002e00140174037809e23bc0048021039e01ac093802701da08dc00d8e5b002e001411c802f80860ad2013c02100d6002400e829f039e049c0028129013e03fc06784110bee424c17282970cd9008600e801b039e01ac0948127013e00240108481090601848f08025898203da010c01d0036073c0358129024e027c0048005041608bc02b847d01fe39dc022841106f20eec548401d839e01ac0948009003a0084105822f026100860e781290902120c3548fc90c02056a00ec01b009e23bc00e8273035d007602788ef039e01ac0948127013e0014050801b08be09cc00b81e3092e34340e18d6c8037073c0358129024e027c0048005009e01bc006820b036609640358009002b073c094800d045e082c093809f000a01bc60880150102033c23e4015800a013c0d98411173a0b9472b83ad02a20832006c1cf024e04a404f800500de30440bb800d004601a4091826723c203cc241818d012619ba006c1cf05a205dc0938129013e0014037805d1822013c8c581b323c204747c483388013073c0108095024e04a40048c71001a011c0248d111a9630440798122801b073c0048021004e00dc04a8c711b5212246bf80a90252049c04f8005009e040400e8d3b0c12056c0068c1100de06cc67382c90692006c12c80731ed6352a006c0950042078400480211a22073c01b809518e236a42448d7f015218240ad804f11de073c0948127013e00140d7826b01de0ccc0308ff7049a03fc8498168801302540138021039e04040a38009001a07140d78d15002a12046868279009600746814015801202540a3800d038a00dc68a84891a1600840ac81cf0252049c04f800500c2115407f8d130592178c00a8fc91f723414306877f0a55005601a804f039e091c034832d01a605d483a8e00801b073c04a8129028e00840048159006a049c04f8005009e315c0128c69001a018407f8015026a00bc1238069065a034c0ba83331c0100be03080051f7239dc5c58168801b02540a380210012315c0128c69004e00dc63a81cf0252049c04f82d1000a1204636833f04f2142c6318497054e08e441980a10d0a05a44d588ff1545002604a8021001201540174009812a051c010800d039e04a40938c1111da01040e58009006d015604a81cf028e008400680f30252049c60888ed0082072c632804f000a040c000861f004e027c03782c90202115463985e30c76204c40b86870f1e094c17b8349054e06cc631806920e901060e78095024e04a404f800500de0084079805d182200dc01380f9009e04045678c4d19b612240248ce1003a02a466c860902b606cc09580ef14ca424c1c4824c806f073c04a8129024e00846cc8c6f028e07140e58d0f18223392013c095004235740e781270252319c0a380630396304466e402180e200dc0138077004231cc23684891b0100de0e7801708c231ba010c0770bc6073c01380710526001404a8127025200dc020805508a600848508c6d18ae31646328f39027e204a03bc1cf00e2367463a846d08c2360c6c8848b0932326408d8cba80e301ac105829f00ab009c0e781270252027c00280410142080c0384041839e04a41498027000a00dc0108453024e027c038820b0082303412c804584160a7a020c017000a080c0b481ea806f073c0938129013e009c038820b000a11f402b8e7701fe00041fc8274804f117c2358017004e00ac2448db5092e3642015c0171af6125c6c24027839e11dc0938129013e0014050845f002e073c23b8129024e11ac149820b020200240138d831a9a3644020801f00aa33a40398c110e5204fc68a4027802e013c08084891af6355c6a3804b003a34dc01b82791ad6140c0e48d0b203a3382004cc75091231aa002c095000a0b7c0048267009e23bc01581f9039e04a417a8027001a0e9c1c9807b007b081c6754027800a0b7c004804f0056082c06e8433209e0e340f440058012099c0e780950252001404d80c50cde073c01380950252001404d8037024e00f4608807103fe009c03880050012159c0fe81f905d6099c0e780dd012a04a409380e7007a089c608809b006e03140228ab7009e23bc1988153045901161d6829b23b2022c2ea4005839e002401380dd012a049c094803d1822089c07580e70416099c2b3804f00560bac0fc81fd03d206d409c807700e20fa400282b10d0a054c8ef91cf008901de80c8fdc807b0c9c209804f007a0e6c013820b039e002406e8095024e03ac094826711de00ac17581f90d0a054c07e816f06661fcc05b804584d223746b4868f1b7d00f61938413039e002401380dd012a049c075812904ce013c477802b05d607e454a814d02a611f428e8edf02ea44740b7402783aa073c111400d839e049c09681288013073c125800900e2009c0e7824b0046003404d800900e2013c01581f902ea02cc4778099007a0b5c1cd837f035500f6366804f03f205d403d820704ea33fa004c1cf016600ac0ea81fd007a004c0068305012a04a4069800907d20114383840f1c060bd471a8b770a423e9c8928adc808b00f400680130056))) (q (q (ReplayFast.packedGroup 6 0x40d986cd002a02745054001802a0014204800f00221da442789b5048e28bc47786eb02a61be4004800119660cf417c40119ee20012007c0030012000412381d50d82003c033837505de238c18483710822004a007c003000a1024008817d002a089400787670cea1c8c82f88b8802b000c00280db1171003e00480150dde003c65a8009048e28bc2848cb8801f00240074015801232f2009c22921b206a2008c003048e28bc3608009000207548ac868521b2100c00885151991004600181d50d0a43642018caa8013000c0ea80fb00220b8400080090025004600180110002091c0ea8aa106ea004e0018011048e07545508001145e23bc1a6827506a6348a008c003048e000436681d5154203ec00984110176004417240138006091c36681d504b203ea008c00303aa03ec12386cd08220b84092400f8432330a004c003048e07548b58b49154202ea002c1d512d900060ea896d001200140008247145e102429d837b0526025c8da400983aa00041238a2f11de00244b6818501223442004c8ef03aa0014000837b048e28bc0d9838912da02440ed40058012086410b80050006054c0c48da4800b000c0048217043200140008247145e07547538a53229a0e6c3e090f5231a2e6c7728e8b1f4a113c81e818908060f4a004c00500120acc8a68e59000600048f084791ff2019c159824703aa062400780110c4e113479480508023091c2b5844f16c62e6c5b6818a801f000c12386831f06113a004c00500120fcc1f7866e8013158400282b701b200041238a2f058a00247538a530f8246348338b9b02f6003a004c0350002091c517815321e242dc73086c900220e247918b9b089e0022008c24703aa06cc68d816911dd001600080050ac2091c0ea8b9d101206cc1c48f231aee005a007c44f020d00164778247145e001406c82172266054c10f80e1007500164778001001e0e2400282190566091c87a868b07e63dec8cf8013002211e48b6844e800b000c1238a2f03aa44cc00281890ce6054c0c2889b1bc5003e4778247145e07541cd8e8f069a1c1c002c1531a350006001800f000201e41388247145e075415988ef0312006c7b9808304fa09dc1cd800515421d141aa80151e6a071c8478059070a2bfc6498d9b1a920ae46ce4005848e28bc0ea8ac51a1e016c00280431b3d006e001856b0ac2003c03c8177031200041238a2f03aa3e2427c833908ae1d14562400f800201e406c81cd11de0504035837b048e28bc0ea805f12d9000603c8003003e036400e801b001e132c1238a2f03aa23bc10f800102a622e44b687b5030a0e6c08381c118ae0d2403384510c2201b46828d0b1562095a00fc003003a006c007824703aa1204241806702ee1be4220843f0242000427b802111fe007c07d80611f722e2c50987de803f000c0008247145e075400f840319721434653402180060dec1238a2f07360edc46b8a5d07fa3a8c1f5401f80ce15c42b7856b11fe390c18580f117fa1f7c7bd82b2803b003c00e800311de06246cc8d0f038a31ba00ec2470ac215ac00e863108a23e9427c401d8006036400d800f03aa11fc22088ef0242087c7c3815311721ed4529817105aa3b94623401b801e091c2b0856b0036116c00e8f0713ad006e0078247145e006c72d81070006091c00d8e5b08f607548b18ee501f6003c00182470c4a1b242ee86cd06d23c1c0c185fb145e20cc84983890cda06240b88f7b02a61c1c54d401b8006003c1238a2f0ac215ac00d86cd1e0e0da427c845510660b9c0c482290109006e007801b003e115400e401f8ac215ac27c8f2709f50076123803e803723bc001800f0a3606241148846801f000c12381d503662a841b1836106ce0dac00d801d00f2003c06c847b0bf6000c00e8247145e06241c2801f00720b9a00fc00303aa100a007c003048e07545ce8aa1003606cc1b5807906ce15842b5803308ce13e427d85f9066e3ca435f800f0c8a00e400f8153035a44cc1f98b631621007e00182e703aa03d200ec2470c4e079a00dc079000607541238aa1173a05f41bd856100361be406c848100ca238c794801302d6096c08888af10de07c443e401b803e075412381b306d6007401084f70036000c477824703aa2a8451781531172453412d80010412216428481cb19c5008612381d5173a15ac19c81530f6a294c35f401d803a007e12381d50ac215ac27d80ab08fd00760ea824703660dac51780c9003711440bb40178006091c0ea82c2802b000c12381d50ac22e743a28355002605aa006c75b0f9e0b6a004c20703490016208844f1cee0aec1dd8b8a800700240028003002e073c04a812718de31dc6398e5b092e31b2004c005002e002440f809518e500160048639000a02540e78129025e11f2002c003000a073c02d807e800b000c7e48639000a00240e782e700c203a400a845308ae006c0068024802b000c7e4800505ce029400080530c1a005c004809518ca31ac2f3863f10261a1c00a818118ad001604a80170012073c093812918de00140308c6d092e31dc11b812f00ad001600281cf024e1b9c094401b839e09b2001c1cf0416091c1968069001200140278003012a049c006808903c1000e0e7820b0012008c133866f000605fa00bc009000a013c0e7806b024e04a400d801d004217dc00b82470416) (ReplayFast.packedGroup 5 0x287c4a0896d002628e4010873717321d8c4ec875720122aa44d740138006008400c896d01b6004450f82d707ce059c66140118012006400940098042000c00f8019001239640568419002223bc4b680db163206fc057876714161d0c0c4811917da2fa200fc021000200440608019143e23bc4b680db00ea0b041f280ad1732045c4ec84a7081a0b2c105842b0a7628bc1bd80c6803b000c0c440198042000c00c801d11de0044013401d8002000c00c8a1f001200ac01283ed0daa00b41a9801f231e104c0aa801d16bd009601083cd079e26bc4a0831d004900b60108019143e00241fe8783084243643d783190eae2ebc4a0402b8032287c00489f3079600b447782f900560c6486c8782805b006450f83cb055a282c14f837d0f061ee486c402b928227cc00c8a1f07fa237a00cc32f00130084001800911de002c0088019004f0ab410281728033287c009c021128203344b64009804228e400c80270026001c18e8009074226ba009c0030002008400c8027059203040c4801300561c1c6d28b4f021e14ec238845908e611941058db31b2e31f418b8a2f0c26012c2f3863f102a204c735868703ee095425b8d550f3a09643b58737006100ae00180c101be07ec17182c107ca10342158f971c960f1c7299194804f0084012c0030312009200cc0030042062400c8025961e276200cca390042000c4a086b71a8a1d3432d8757135e1ebc1478019143e0f8c724886b057e09ac40c4019828600645054023804201d40e982e28043000c45c401f8daa3bda00ec389011d006e1338aaa802f1a540c94015817e0c02009c02d166900460058190801f00b4178400d80060354005808c80130c745b489a0800b0c3c00280b10ce6002c0ba803c800b00140048593028a00344d3819716c21be409e842d140100362c9800d14f9002649c80058d4e05241878673001629ca000c247145e000c45c824703aa001410b800100121b34007810700621114250400980120042000c0110002002c12381d5071a06ca008c00501b210cc0004009871a0002002c00101a200240c28004801f0004005824703aa029a004c247053e000c000800b048e07540048aa11f5a000c000800b048e0754550874516420b8c0658afe801300246878c571a0e000c0ea8113021a322c7a98ca680130024007800101a20e340d7400f800600040358247001607545508fac8013000c123800101a201d4035800b03aa086403c8a8902ea00240e48b21071a2e940658aa11921002600180010016091c0ea8ce519a2042c5508ca48003001400188b9143e000c0008247009a03344a04001801200141238a2f03aa)) (q (ReplayFast.packedGroup 4 0x1fc43b187570049000e0048153000e25b4009800d07aa002c00f8033000200740018a1f07f600c2009c00700121be44f983410cb625b4008c0370019001e00486f904ce005400388ee801b00044a0400b80121be4005801a800f000400486f9143e25041fe8007144e1ed400c4007943e00044a083cf000a002437c80b90d420cd40ab83f105f200cc0b14001800a141400486f9018207ec0008007061a0bcc014815314a644cc8a68e59002e2f8c009400192da000429d800d03f6001400486f9002223bc0a986d514a644cc0108a2701462f8c0154021800a2a3c50f401181a206143f88f550045002e32d8020800b00d45178039000a03040084005947225041ee800512da10240164005947225041ee800b11de002437c82dd001e0af406b8a2711221d6c3e78005004200bc01389f30cb643644d78f6d17ca0c8c7004039806a054c004403584ce0044517401980121be450f89f3079e00641fe802101c6196c00d80328023002437c820b0021000600486f90001008601290c3006900160028020806f0454010403585b60082019c0e50041000e001819a80632b54010400180020c52017ca41004100b65db802080570004270402795860082012c66b0041007e06d8020803302d40104013800215f2008c001021d002600880090032) (q (ReplayFast.packedGroup 1 0x1c00782dd01ae0b7c0fe801d000a14140008a3912820f7401781dd053e436450e89ae800f25b40008941000e0f7451c40078002000c4a0800501a2) (ReplayFast.packedGroup 0 0x60004197896d00060004167865b0021000600486f90006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29909 : (runProg 6 (evenMask 217) (s29909,get4 s29909 0) p29909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [12] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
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
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h56 h60 h63 h80 h84 h88 h100 h102 h103 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u17 := (R (R (R (R Z4709 u56 56) u60 60) u120 120) u124 124)
  have u81 := (R (R (R (R Z4710 u56 56) u60 60) u120 120) u124 124)
  have u33 := (R (R (R (R Z4711 u56 56) u60 60) u120 120) u124 124)
  have u97 := (R (R (R (R Z4712 u56 56) u60 60) u120 120) u124 124)
  have u38 := (R (R (R (R (R Z5811 u56 56) u60 60) u102 102) u120 120) u124 124)
  have u39 := (R (R (R (R (R Z5832 u56 56) u60 60) u103 103) u120 120) u124 124)
  have u37 := (R u45 (R u39 (R u38 Z1873 38) 39) 45)
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have good : Claims4 f s29909 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z5689 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1565 29),Z6586,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2554 113)⟩,⟨⟨(R u100 Z176 100),Z4801,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R (R u84 Z1037 84) u88 88),Z6070,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u100 Z1869 100),(R Z6821 u88 88),(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R (R Z2835 u120 120) u127 127)⟩,⟨⟨Z353,Z5091,Z353,Z353⟩,⟨(R u29 Z1267 29),Z6256,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2187,Z7291,Z2187,Z2187⟩,Z3280⟩,⟨⟨Z515,Z5431,Z515,Z515⟩,⟨Z1419,Z6426,Z1419,Z1419⟩,⟨(R u45 Z2330 45),(R (R Z7447 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3811,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z747 u16 16) u47 47),(R (R Z5748 u56 56) u120 120),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R Z1629 u16 16),Z6642,(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u49 Z2591 49)⟩,⟨⟨(R u65 Z226 65),Z4836,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1098,(R (R Z6109 u16 16) u80 80),Z1098,Z1098⟩,⟨(R (R u39 (R Z1999 u37 37) 39) u47 47),(R Z6974 u88 88),(R (R u39 (R Z1999 u37 37) 39) u47 47),(R (R u39 (R Z1999 u37 37) 39) u47 47)⟩,Z2946⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5125,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1333,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1333,Z1333⟩,⟨Z2224,Z7346,Z2224,Z2224⟩,Z3333⟩,⟨⟨Z548,(R (R Z5461 u60 60) u124 124),Z548,Z548⟩,⟨(R u29 Z1474 29),(R Z6464 u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2409 109),(R (R Z7465 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3591⟩⟩,⟨⟨⟨Z87,Z3878,Z87,Z87⟩,⟨(R u84 Z922 84),Z5942,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u100 Z1753 100),Z6694,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60)⟩,⟨⟨Z281,Z4910,Z281,Z281⟩,⟨(R Z1144 u88 88),Z6146,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2116 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2999⟩,⟨⟨Z459,(R (R (R (R Z5187 u56 56) u60 60) u120 120) u124 124),Z459,Z459⟩,⟨Z1356,(R (R Z6332 u16 16) u80 80),Z1356,Z1356⟩,⟨Z2249,(R (R Z7409 u16 16) u80 80),Z2249,Z2249⟩,Z3382⟩,⟨⟨Z569,(R (R Z5529 u60 60) u124 124),Z569,Z569⟩,⟨(R u93 Z1496 93),Z6504,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2482,(R (R Z7486 u16 16) u80 80),Z2482,Z2482⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4753,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z971 84),Z6022,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u100 Z1853 100),Z6778,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u38 Z2754 38)⟩,⟨⟨(R u39 Z316 39),(R (R Z4988 u60 60) u124 124),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1193,Z6200,Z1193,Z1193⟩,⟨Z2165,(R (R Z7192 u16 16) u80 80),Z2165,Z2165⟩,(R Z3183 u61 61)⟩,⟨⟨Z498,Z5256,Z498,Z498⟩,⟨Z1389,Z6374,Z1389,Z1389⟩,⟨(R u109 Z2313 109),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3460⟩,⟨⟨Z605,Z5591,Z605,Z605⟩,⟨(R u93 Z1527 93),Z6548,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2522,Z7805,Z2522,Z2522⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z694 u16 16),(R (R Z5699 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6600,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u113 Z2558 113)⟩,⟨⟨(R u100 Z180 100),(R (R Z4810 u60 60) u124 124),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R (R u84 Z1041 84) u88 88),Z6078,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u38 Z1936 38),(R (R Z6886 u16 16) u80 80),(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨Z359,(R (R Z5099 u60 60) u124 124),Z359,Z359⟩,⟨(R u93 Z1292 93),Z6264,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2197,(R (R Z7296 u16 16) u80 80),Z2197,Z2197⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z524,(R (R Z5439 u56 56) u120 120),Z524,Z524⟩,⟨(R u84 Z1441 84),Z6436,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 (R u38 Z2334 38) 45),(R (R Z7451 u16 16) u80 80),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3843,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z768,(R (R Z5848 u56 56) u120 120),Z768,Z768⟩,⟨Z1639,Z6656,Z1639,Z1639⟩,(R u113 Z2605 113)⟩,⟨⟨(R u65 Z239 65),Z4847,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1111,Z6118,Z1111,Z1111⟩,⟨(R u39 (R u38 Z2032 38) 39),Z7060,(R u39 (R u38 Z2032 38) 39),(R u39 (R u38 Z2032 38) 39)⟩,(R Z2968 u60 60)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z5135 u60 60) u124 124),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1342,(R (R Z6310 u16 16) u80 80),Z1342,Z1342⟩,⟨Z2231,Z7376,Z2231,Z2231⟩,Z3351⟩,⟨⟨Z555,(R (R Z5491 u60 60) u124 124),Z555,Z555⟩,⟨(R u93 Z1484 93),(R Z6472 u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2452,(R (R Z7469 u16 16) u80 80),Z2452,Z2452⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3882,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z926,Z5964,Z926,Z926⟩,⟨(R u100 Z1799 100),(R (R Z6733 u16 16) u80 80),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u49 Z2682 49)⟩,⟨⟨Z290,Z4923,Z290,Z290⟩,⟨Z1148,Z6162,Z1148,Z1148⟩,⟨(R Z2133 u97 97),Z7141,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z475,Z5210,Z475,Z475⟩,⟨Z1360,(R (R Z6341 u16 16) u80 80),Z1360,Z1360⟩,⟨Z2269,(R (R Z7415 u16 16) u80 80),Z2269,Z2269⟩,Z3413⟩,⟨⟨Z579,(R (R Z5538 u56 56) u120 120),Z579,Z579⟩,⟨Z1500,Z6516,Z1500,Z1500⟩,⟨(R Z2486 u80 80),Z7605,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3651⟩⟩,⟨⟨⟨Z139,Z4757,Z139,Z139⟩,⟨(R Z988 u81 81),Z6038,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u100 Z1857 100),(R (R Z6782 u16 16) u80 80),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R (R Z2781 u102 102) u120 120)⟩,⟨⟨Z329,(R (R Z5039 u60 60) u124 124),Z329,Z329⟩,⟨(R Z1198 u88 88),Z6208,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2172,(R (R Z7197 u16 16) u80 80),Z2172,Z2172⟩,Z3207⟩,⟨⟨Z502,(R (R Z5299 u56 56) u120 120),Z502,Z502⟩,⟨Z1395,Z6390,Z1395,Z1395⟩,⟨(R u109 Z2317 109),(R (R (R Z7433 u16 16) u80 80) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3465⟩,⟨⟨(R Z614 u80 80),(R (R Z5604 u56 56) u120 120),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1531 93),Z6558,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2526 49),Z7843,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3773,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z715,Z5732,Z715,Z715⟩,⟨(R u93 Z1590 93),Z6616,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2577 49)⟩,⟨⟨(R u84 Z184 84),Z4820,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u93 Z1076 93),Z6088,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u38 (R Z1945 u37 37) 38),(R (R Z6935 u16 16) u80 80),(R u38 (R Z1945 u37 37) 38),(R u38 (R Z1945 u37 37) 38)⟩,(R u49 Z2907 49)⟩,⟨⟨Z366,Z5104,Z366,Z366⟩,⟨Z1310,Z6278,Z1310,Z1310⟩,⟨Z2204,(R (R Z7300 u16 16) u80 80),Z2204,Z2204⟩,Z3317⟩,⟨⟨Z539,Z5447,Z539,Z539⟩,⟨(R u84 Z1447 84),Z6444,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 (R u38 Z2338 38) 45),(R (R Z7456 u16 16) u80 80),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z774 u80 80),(R (R Z5858 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6664,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u113 Z2615 113)⟩,⟨⟨(R u38 Z256 38),(R (R Z4886 u60 60) u124 124),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1127,Z6128,Z1127,Z1127⟩,⟨(R u100 Z2074 100),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z2989⟩,⟨⟨Z429,(R (R Z5144 u56 56) u120 120),Z429,Z429⟩,⟨Z1346,(R (R Z6317 u16 16) u80 80),Z1346,Z1346⟩,⟨Z2236,(R (R Z7398 u16 16) u80 80),Z2236,Z2236⟩,Z3357⟩,⟨⟨Z560,(R (R Z5506 u60 60) u124 124),Z560,Z560⟩,⟨(R u93 Z1488 93),(R Z6484 u88 88),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2459 u16 16) u47 47),(R (R Z7477 u16 16) u80 80),(R (R Z2459 u16 16) u47 47),(R (R Z2459 u16 16) u47 47)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3886,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z957 u17 17) u20 20),Z5978,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u100 Z1845 100),Z6757,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z297 u102 102),(R (R Z4963 u60 60) u124 124),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1158,Z6178,Z1158,Z1158⟩,⟨Z2146,(R (R Z7173 u16 16) u80 80),Z2146,Z2146⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z486,Z5222,Z486,Z486⟩,⟨Z1370,(R (R Z6346 u16 16) u80 80),Z1370,Z1370⟩,⟨Z2275,(R (R Z7420 u16 16) u80 80),Z2275,Z2275⟩,Z3437⟩,⟨⟨(R Z586 u16 16),(R (R Z5569 u60 60) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1504 29),Z6525,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7662 u88 88),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3677⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4766,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z1023 84),Z6050,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u100 Z1861 100),(R (R Z6786 u16 16) u80 80),(R u100 Z1861 100),(R u100 Z1861 100)⟩,(R Z2785 u102 102)⟩,⟨⟨Z340,Z5058,Z340,Z340⟩,⟨Z1204,Z6220,Z1204,Z1204⟩,⟨Z2177,Z7222,Z2177,Z2177⟩,(R u63 (R (R Z3232 u47 47) u61 61) 63)⟩,⟨⟨Z506,(R (R Z5310 u60 60) u124 124),Z506,Z506⟩,⟨Z1408,(R Z6402 u88 88),Z1408,Z1408⟩,⟨(R u109 Z2321 109),(R (R Z7437 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3491⟩,⟨⟨Z618,(R (R Z5640 u60 60) u124 124),Z618,Z618⟩,⟨(R u93 Z1535 93),Z6566,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2530 49),Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3797,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z721 u80 80),(R (R Z5739 u56 56) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1606,Z6632,Z1606,Z1606⟩,(R u49 Z2587 49)⟩,⟨⟨Z194,Z4827,Z194,Z194⟩,⟨(R u93 Z1088 93),Z6102,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u39 Z1984 39),(R (R Z6941 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z377 u16 16),(R (R Z5112 u60 60) u124 124),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1323,(R (R Z6294 u16 16) u80 80),Z1323,Z1323⟩,⟨(R Z2211 u47 47),(R (R Z7305 u16 16) u80 80),(R Z2211 u47 47),(R Z2211 u47 47)⟩,Z3323⟩,⟨⟨Z544,Z5452,Z544,Z544⟩,⟨(R u84 Z1456 84),(R Z6456 u88 88),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2359 109),(R (R Z7461 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R (R (R Z5869 u56 56) u60 60) u120 120) u124 124),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u38 Z1729 38),Z6676,(R u38 Z1729 38),(R u38 Z1729 38)⟩,Z2628⟩,⟨⟨(R u38 Z267 38),(R (R (R (R Z4898 u56 56) u60 60) u120 120) u124 124),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1140,Z6138,Z1140,Z1140⟩,⟨(R u45 Z2090 45),(R (R Z7075 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u65 Z446 65),(R (R Z5175 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1350,(R (R Z6324 u16 16) u80 80),Z1350,Z1350⟩,⟨Z2240,(R (R Z7403 u16 16) u80 80),Z2240,Z2240⟩,Z3368⟩,⟨⟨Z564,Z5519,Z564,Z564⟩,⟨(R u93 Z1492 93),Z6496,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2469,(R (R Z7481 u16 16) u80 80),Z2469,Z2469⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4744,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z967 84),Z5998,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u100 Z1849 100),Z6766,(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2731⟩,⟨⟨Z308,(R (R Z4975 u56 56) u120 120),Z308,Z308⟩,⟨Z1172,Z6190,Z1172,Z1172⟩,⟨Z2156,(R (R Z7188 u16 16) u80 80),Z2156,Z2156⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z492,(R (R Z5243 u56 56) u120 120),Z492,Z492⟩,⟨Z1381,Z6358,Z1381,Z1381⟩,⟨(R u100 Z2283 100),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3454⟩,⟨⟨Z593,(R (R (R (R Z5581 u56 56) u60 60) u120 120) u124 124),Z593,Z593⟩,⟨(R u29 Z1508 29),Z6538,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2511 113),Z7779,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3684⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4773,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u84 Z1030 84),Z6062,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u100 Z1865 100),(R (R Z6790 u16 16) u80 80),(R u100 Z1865 100),(R u100 Z1865 100)⟩,(R u63 (R u39 Z2804 39) 63)⟩,⟨⟨(R Z349 u103 103),Z5071,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R (R Z1226 u20 20) u56 56),Z6242,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2183,Z7262,Z2183,Z2183⟩,Z3264⟩,⟨⟨Z510,Z5424,Z510,Z510⟩,⟨Z1412,Z6416,Z1412,Z1412⟩,⟨(R u109 Z2325 109),(R (R Z7443 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3500⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5656,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1555 29),Z6576,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2550 113),Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3759,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z671,(R (R Z5690 u60 60) u124 124),Z671,Z671⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6588,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u113 Z2555 113)⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z4802,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨(R (R u84 Z1038 84) u88 88),Z6072,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u100 Z1870 100),Z6832,(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z354,Z5095,Z354,Z354⟩,⟨(R u93 Z1281 93),Z6258,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2188,(R (R Z7293 u16 16) u80 80),Z2188,Z2188⟩,Z3306⟩,⟨⟨Z518,Z5432,Z518,Z518⟩,⟨Z1425,Z6428,Z1425,Z1425⟩,⟨(R u45 (R u38 Z2331 38) 45),(R (R Z7448 u16 16) u80 80),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z748 u16 16) u47 47),(R (R Z5750 u60 60) u124 124),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R Z1630 u16 16),Z6646,(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u113 Z2602 113)⟩,⟨⟨(R u65 Z227 65),Z4842,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1106,(R (R Z6110 u16 16) u80 80),Z1106,Z1106⟩,⟨(R (R u39 (R Z2001 u37 37) 39) u47 47),Z7011,(R (R u39 (R Z2001 u37 37) 39) u47 47),(R (R u39 (R Z2001 u37 37) 39) u47 47)⟩,Z2952⟩,⟨⟨(R Z402 u88 88),Z5127,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1335,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1335,Z1335⟩,⟨Z2225,Z7351,Z2225,Z2225⟩,Z3335⟩,⟨⟨Z550,Z5462,Z550,Z550⟩,⟨(R u29 Z1475 29),(R Z6466 u88 88),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2412 109),(R (R Z7466 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3594⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,⟨(R u84 Z923 84),Z5954,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R Z1763 u97 97) u102 102),Z6696,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60)⟩,⟨⟨Z284,Z4915,Z284,Z284⟩,⟨(R Z1145 u88 88),Z6154,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2121 109),(R (R Z7081 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u63 Z3018 63)⟩,⟨⟨Z460,(R (R Z5188 u56 56) u120 120),Z460,Z460⟩,⟨Z1357,(R (R Z6334 u16 16) u80 80),Z1357,Z1357⟩,⟨Z2255,(R (R Z7410 u16 16) u80 80),Z2255,Z2255⟩,Z3395⟩,⟨⟨Z573,Z5530,Z573,Z573⟩,⟨(R u93 Z1497 93),Z6506,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2483 u80 80),(R (R Z7487 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4754,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z972 84),Z6026,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u100 Z1854 100),(R (R Z6779 u16 16) u80 80),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R Z2756 u56 56)⟩,⟨⟨(R u39 Z320 39),(R (R Z4999 u60 60) u124 124),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R Z1195 u88 88),Z6202,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2166,(R (R Z7193 u16 16) u80 80),Z2166,Z2166⟩,Z3195⟩,⟨⟨Z499,(R (R Z5264 u56 56) u120 120),Z499,Z499⟩,⟨Z1392,Z6378,Z1392,Z1392⟩,⟨(R u109 Z2314 109),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3462⟩,⟨⟨Z607,(R (R Z5595 u60 60) u124 124),Z607,Z607⟩,⟨(R u93 Z1528 93),Z6552,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2523 49),Z7816,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z695 u16 16),(R (R (R (R Z5702 u56 56) u60 60) u120 120) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1580 93),Z6602,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2574⟩,⟨⟨(R u84 Z181 84),Z4811,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u29 Z1044 29),Z6082,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u38 Z1937 38),(R (R Z6917 u16 16) u80 80),(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z2893⟩,⟨⟨Z360,Z5100,Z360,Z360⟩,⟨(R u93 Z1293 93),Z6268,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2198,(R (R Z7297 u16 16) u80 80),Z2198,Z2198⟩,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z528,(R (R Z5440 u60 60) u124 124),Z528,Z528⟩,⟨Z1442,Z6438,Z1442,Z1442⟩,⟨(R u45 Z2335 45),(R (R Z7452 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3850,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z771 u80 80),(R (R Z5850 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6658,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u113 Z2612 113)⟩,⟨⟨Z244,Z4852,Z244,Z244⟩,⟨Z1114,Z6120,Z1114,Z1114⟩,⟨(R u39 (R u38 Z2034 38) 39),Z7064,(R u39 (R u38 Z2034 38) 39),(R u39 (R u38 Z2034 38) 39)⟩,(R Z2970 u60 60)⟩,⟨⟨Z406,Z5136,Z406,Z406⟩,⟨Z1343,(R (R Z6312 u16 16) u80 80),Z1343,Z1343⟩,⟨Z2232,Z7380,Z2232,Z2232⟩,Z3352⟩,⟨⟨Z556,(R (R Z5495 u56 56) u120 120),Z556,Z556⟩,⟨(R u93 Z1485 93),(R Z6476 u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2456 u47 47),(R (R Z7470 u16 16) u80 80),(R Z2456 u47 47),(R Z2456 u47 47)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3883,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z928,(R (R Z5970 u16 16) u80 80),Z928,Z928⟩,⟨(R u100 Z1800 100),Z6748,(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R (R Z2705 u37 37) u61 61)⟩,⟨⟨Z294,Z4952,Z294,Z294⟩,⟨Z1149,Z6170,Z1149,Z1149⟩,⟨Z2136,Z7145,Z2136,Z2136⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z478,Z5211,Z478,Z478⟩,⟨Z1362,(R (R Z6342 u16 16) u80 80),Z1362,Z1362⟩,⟨(R u100 Z2270 100),(R (R Z7416 u16 16) u80 80),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3427⟩,⟨⟨Z580,(R (R Z5539 u60 60) u124 124),Z580,Z580⟩,⟨(R u29 Z1501 29),Z6518,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2487 u80 80),Z7610,(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3671⟩⟩,⟨⟨⟨Z141,Z4761,Z141,Z141⟩,⟨(R u84 Z1017 84),(R (R Z6042 u16 16) u80 80),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u100 Z1858 100),(R (R Z6783 u16 16) u80 80),(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R Z2782 u120 120)⟩,⟨⟨Z331,(R (R Z5043 u56 56) u120 120),Z331,Z331⟩,⟨(R Z1199 u88 88),Z6210,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2174,(R (R Z7199 u16 16) u80 80),Z2174,Z2174⟩,Z3208⟩,⟨⟨Z503,(R (R Z5300 u60 60) u124 124),Z503,Z503⟩,⟨Z1396,Z6394,Z1396,Z1396⟩,⟨(R u109 Z2318 109),(R (R Z7434 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3467⟩,⟨⟨Z615,(R (R Z5605 u60 60) u124 124),Z615,Z615⟩,⟨(R u93 Z1532 93),Z6560,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2527 49),Z7851,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3793,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z718 u80 80),Z5733,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1591 93),Z6618,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2578 49)⟩,⟨⟨(R u100 Z185 100),(R (R Z4822 u56 56) u120 120),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u93 Z1077 93),Z6090,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u38 (R Z1946 u37 37) 38),(R (R Z6938 u16 16) u80 80),(R u38 (R Z1946 u37 37) 38),(R u38 (R Z1946 u37 37) 38)⟩,(R u113 Z2921 113)⟩,⟨⟨Z369,Z5108,Z369,Z369⟩,⟨Z1315,Z6280,Z1315,Z1315⟩,⟨Z2205,(R (R Z7301 u16 16) u80 80),Z2205,Z2205⟩,Z3318⟩,⟨⟨Z541,Z5448,Z541,Z541⟩,⟨(R u84 Z1450 84),(R Z6450 u88 88),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2339 45),(R (R Z7457 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z776,(R (R Z5860 u60 60) u124 124),Z776,Z776⟩,⟨(R (R Z1657 u80 80) u88 88),Z6666,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u113 Z2616 113)⟩,⟨⟨Z261,Z4887,Z261,Z261⟩,⟨Z1131,Z6130,Z1131,Z1131⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R Z7071 u16 16) u80 80),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,Z2990⟩,⟨⟨(R u65 Z434 65),(R (R Z5145 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1347,(R (R Z6318 u16 16) u80 80),Z1347,Z1347⟩,⟨Z2237,(R (R (R Z7399 u16 16) u80 80) u88 88),Z2237,Z2237⟩,Z3359⟩,⟨⟨Z561,Z5509,Z561,Z561⟩,⟨(R u93 Z1489 93),(R Z6486 u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2460 u16 16) u47 47),(R (R Z7478 u16 16) u80 80),(R (R Z2460 u16 16) u47 47),(R (R Z2460 u16 16) u47 47)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4733,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z958 u17 17) u20 20),Z5986,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R u100 Z1846 100),Z6759,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z298 u102 102),Z4966,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1160,Z6182,Z1160,Z1160⟩,⟨Z2150,Z7177,Z2150,Z2150⟩,(R Z3051 u127 127)⟩,⟨⟨Z488,(R (R Z5231 u56 56) u120 120),Z488,Z488⟩,⟨Z1374,(R (R Z6348 u16 16) u80 80),Z1374,Z1374⟩,⟨(R u100 Z2277 100),(R (R Z7421 u16 16) u80 80),(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3439⟩,⟨⟨(R Z587 u16 16),(R (R Z5573 u56 56) u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1505 29),Z6528,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2506 113),Z7723,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3679⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4769,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1024 84),(R Z6054 u88 88),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u100 Z1862 100),(R (R Z6787 u16 16) u80 80),(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R (R Z2786 u102 102) u120 120)⟩,⟨⟨Z343,Z5061,Z343,Z343⟩,⟨Z1209,(R (R Z6234 u16 16) u80 80),Z1209,Z1209⟩,⟨Z2178,Z7241,Z2178,Z2178⟩,(R u63 (R (R Z3234 u47 47) u61 61) 63)⟩,⟨⟨Z507,Z5418,Z507,Z507⟩,⟨Z1409,Z6410,Z1409,Z1409⟩,⟨(R u109 Z2322 109),(R (R Z7439 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3495⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R (R Z5647 u56 56) u60 60) u120 120) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1536 93),Z6568,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2531 49),Z3730⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3799,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z722,(R (R Z5740 u60 60) u124 124),Z722,Z722⟩,⟨Z1624,Z6636,Z1624,Z1624⟩,(R u49 Z2588 49)⟩,⟨⟨(R u1 Z195 1),Z4831,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1091 u81 81),Z6104,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u39 Z1987 39),(R (R Z6943 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u113 Z2934 113)⟩,⟨⟨Z380,Z5113,Z380,Z380⟩,⟨Z1327,(R (R Z6296 u16 16) u80 80),Z1327,Z1327⟩,⟨(R Z2212 u47 47),(R (R Z7306 u16 16) u80 80),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3325⟩,⟨⟨Z545,Z5457,Z545,Z545⟩,⟨(R Z1462 u124 124),(R Z6458 u88 88),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2361 109),(R (R Z7462 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z907 u17 17) u20 20),Z5886,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u38 Z1730 38),Z6680,(R u38 Z1730 38),(R u38 Z1730 38)⟩,(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨⟨Z268,(R (R Z4899 u56 56) u120 120),Z268,Z268⟩,⟨Z1141,Z6140,Z1141,Z1141⟩,⟨(R Z2107 u33 33),(R (R Z7077 u16 16) u80 80),(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R Z2995 u124 124)⟩,⟨⟨(R u65 Z447 65),(R (R Z5179 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1353,(R (R Z6326 u16 16) u80 80),Z1353,Z1353⟩,⟨Z2242,(R (R Z7404 u16 16) u80 80),Z2242,Z2242⟩,Z3370⟩,⟨⟨Z565,Z5521,Z565,Z565⟩,⟨(R u93 Z1493 93),Z6498,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2473,(R (R Z7482 u16 16) u80 80),Z2473,Z2473⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4747 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z968 84),Z6006,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u100 Z1850 100),Z6768,(R u100 Z1850 100),(R u100 Z1850 100)⟩,Z2734⟩,⟨⟨(R u39 Z309 39),(R (R Z4976 u60 60) u124 124),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1186,Z6194,Z1186,Z1186⟩,⟨Z2159,(R (R Z7189 u16 16) u80 80),Z2159,Z2159⟩,Z3158⟩,⟨⟨Z495,(R (R Z5244 u60 60) u124 124),Z495,Z495⟩,⟨Z1382,Z6362,Z1382,Z1382⟩,⟨(R u100 Z2286 100),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3455⟩,⟨⟨Z594,(R (R Z5582 u56 56) u120 120),Z594,Z594⟩,⟨(R u29 Z1509 29),Z6542,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2512 113),Z7787,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3688⟩⟩,⟨⟨⟨Z172,(R (R Z4780 u56 56) u120 120),Z172,Z172⟩,⟨(R u84 Z1031 84),Z6064,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u100 Z1866 100),(R (R Z6791 u16 16) u80 80),(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u63 Z2805 63)⟩,⟨⟨(R Z350 u103 103),Z5088,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R (R Z1227 u20 20) u56 56),(R Z6246 u88 88),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2184,Z7269,Z2184,Z2184⟩,(R u63 Z3267 63)⟩,⟨⟨Z511,(R (R Z5427 u56 56) u120 120),Z511,Z511⟩,⟨Z1413,Z6418,Z1413,Z1413⟩,⟨(R u109 Z2326 109),(R (R Z7444 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3501⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5659 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1556 29),Z6578,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2551 113),Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3760,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z692 u16 16),(R (R Z5694 u56 56) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1567 29),Z6590,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2556 113)⟩,⟨⟨Z178,Z4806,Z178,Z178⟩,⟨(R u84 Z1039 84),Z6074,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u109 Z1917 109),Z6838,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,⟨⟨Z356,Z5096,Z356,Z356⟩,⟨(R u93 Z1286 93),Z6260,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2189,(R (R Z7294 u16 16) u80 80),Z2189,Z2189⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨Z519,Z5436,Z519,Z519⟩,⟨(R (R Z1439 u20 20) u60 60),Z6432,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2332 45),(R (R Z7449 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z750 u47 47),(R (R Z5840 u60 60) u124 124),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R Z1631 u16 16),Z6648,(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R u113 Z2603 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z4845 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1107,(R (R Z6112 u16 16) u80 80),Z1107,Z1107⟩,⟨(R (R u39 (R Z2003 u37 37) 39) u47 47),(R (R Z7038 u16 16) u80 80),(R (R u39 (R Z2003 u37 37) 39) u47 47),(R (R u39 (R Z2003 u37 37) 39) u47 47)⟩,Z2956⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z5131,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1336,(R (R Z6306 u16 16) u80 80),Z1336,Z1336⟩,⟨Z2229,Z7352,Z2229,Z2229⟩,Z3337⟩,⟨⟨Z551,Z5488,Z551,Z551⟩,⟨(R u29 Z1480 29),(R Z6468 u88 88),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2421 109),(R (R Z7467 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3880,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z924 84),Z5958,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1765,Z6701,Z1765,Z1765⟩,(R u100 (R u84 Z2664 84) 100)⟩,⟨⟨Z285,(R (R Z4917 u56 56) u120 120),Z285,Z285⟩,⟨Z1146,Z6156,Z1146,Z1146⟩,⟨(R u109 Z2122 109),(R Z7114 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3023 u60 60)⟩,⟨⟨Z471,(R (R Z5190 u60 60) u124 124),Z471,Z471⟩,⟨Z1358,(R (R Z6336 u16 16) u80 80),Z1358,Z1358⟩,⟨(R (R Z2266 u36 36) u60 60),(R (R (R Z7411 u16 16) u80 80) u88 88),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,Z3401⟩,⟨⟨Z574,Z5535,Z574,Z574⟩,⟨(R u93 Z1498 93),Z6508,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2484 u80 80),(R (R Z7488 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4755,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z979,Z6030,Z979,Z979⟩,⟨(R u100 Z1855 100),(R (R Z6780 u16 16) u80 80),(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2769⟩,⟨⟨Z321,Z5005,Z321,Z321⟩,⟨(R Z1196 u88 88),Z6204,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2170,(R (R Z7194 u16 16) u80 80),Z2170,Z2170⟩,Z3198⟩,⟨⟨Z500,(R (R Z5265 u60 60) u124 124),Z500,Z500⟩,⟨Z1393,Z6382,Z1393,Z1393⟩,⟨(R u109 Z2315 109),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3463⟩,⟨⟨(R Z612 u80 80),Z5601,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1529 93),Z6554,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2524 49),Z7823,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z696,(R (R Z5703 u56 56) u120 120),Z696,Z696⟩,⟨(R u93 Z1581 93),Z6606,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2575⟩,⟨⟨(R u100 Z182 100),Z4814,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u29 Z1056 29),Z6084,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u38 Z1940 38),(R (R Z6932 u16 16) u80 80),(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u49 Z2895 49)⟩,⟨⟨Z363,Z5102,Z363,Z363⟩,⟨(R Z1304 u81 81),Z6270,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2199,(R (R Z7298 u16 16) u80 80),Z2199,Z2199⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨Z531,Z5441,Z531,Z531⟩,⟨(R u84 Z1444 84),Z6440,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2336 45),(R (R Z7453 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3852,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z772 u80 80),(R (R Z5854 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1654 u88 88),Z6660,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2613 113)⟩,⟨⟨Z247,(R (R Z4855 u56 56) u120 120),Z247,Z247⟩,⟨Z1119,(R Z6122 u88 88),Z1119,Z1119⟩,⟨(R u39 Z2039 39),Z7066,(R u39 Z2039 39),(R u39 Z2039 39)⟩,Z2978⟩,⟨⟨(R u1 Z408 1),Z5141,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1344,(R (R Z6314 u16 16) u80 80),Z1344,Z1344⟩,⟨Z2233,Z7393,Z2233,Z2233⟩,Z3353⟩,⟨⟨Z557,(R (R Z5496 u60 60) u124 124),Z557,Z557⟩,⟨(R u93 Z1486 93),(R Z6478 u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z7472 u16 16) u80 80),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3884,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z934 u81 81),(R (R Z5972 u16 16) u80 80),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u100 Z1801 100),(R (R Z6749 u16 16) u80 80),(R u100 Z1801 100),(R u100 Z1801 100)⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z295 u102 102),Z4960,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1154,(R (R Z6174 u16 16) u80 80),Z1154,Z1154⟩,⟨Z2138,Z7150,Z2138,Z2138⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z481,(R (R Z5218 u56 56) u120 120),Z481,Z481⟩,⟨Z1368,(R (R Z6344 u16 16) u80 80),Z1368,Z1368⟩,⟨Z2272,(R (R Z7418 u16 16) u80 80),Z2272,Z2272⟩,Z3432⟩,⟨⟨Z581,Z5566,Z581,Z581⟩,⟨(R u29 Z1502 29),Z6520,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2490 49),(R Z7652 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3672⟩⟩,⟨⟨⟨Z146,(R (R Z4764 u56 56) u120 120),Z146,Z146⟩,⟨(R u84 Z1018 84),(R (R Z6044 u16 16) u80 80),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u100 Z1859 100),(R (R Z6784 u16 16) u80 80),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R (R Z2783 u102 102) u120 120)⟩,⟨⟨Z332,(R (R Z5044 u60 60) u124 124),Z332,Z332⟩,⟨Z1200,Z6216,Z1200,Z1200⟩,⟨Z2175,(R (R Z7200 u16 16) u80 80),Z2175,Z2175⟩,Z3209⟩,⟨⟨Z504,(R (R (R (R Z5307 u56 56) u60 60) u120 120) u124 124),Z504,Z504⟩,⟨Z1406,Z6398,Z1406,Z1406⟩,⟨(R u109 Z2319 109),(R (R Z7435 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3488⟩,⟨⟨(R Z616 u80 80),Z5632,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1533 93),Z6562,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2528 49),Z3725⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3794,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z719 u80 80),(R (R Z5734 u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1593 93),Z6622,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2579 49)⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R (R Z4823 u60 60) u124 124),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u93 Z1082 93),Z6094,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u38 (R Z1948 u37 37) 38),(R (R Z6939 u16 16) u80 80),(R u38 (R Z1948 u37 37) 38),(R u38 (R Z1948 u37 37) 38)⟩,(R u113 Z2927 113)⟩,⟨⟨Z372,Z5109,Z372,Z372⟩,⟨Z1321,Z6282,Z1321,Z1321⟩,⟨Z2209,(R (R Z7302 u16 16) u80 80),Z2209,Z2209⟩,Z3319⟩,⟨⟨Z542,(R (R Z5450 u56 56) u120 120),Z542,Z542⟩,⟨Z1451,(R Z6452 u88 88),Z1451,Z1451⟩,⟨(R u109 Z2356 109),(R (R Z7459 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z883,(R (R (R (R Z5863 u56 56) u60 60) u120 120) u124 124),Z883,Z883⟩,⟨(R (R Z1658 u80 80) u88 88),Z6668,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u38 Z262 38),(R (R Z4891 u60 60) u124 124),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1138,Z6132,Z1138,Z1138⟩,⟨Z2083,(R (R Z7073 u16 16) u80 80),Z2083,Z2083⟩,Z2991⟩,⟨⟨(R u65 Z440 65),Z5172,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1348,(R (R Z6320 u16 16) u80 80),Z1348,Z1348⟩,⟨Z2238,(R (R Z7400 u16 16) u80 80),Z2238,Z2238⟩,Z3361⟩,⟨⟨Z562,Z5514,Z562,Z562⟩,⟨(R u93 Z1490 93),(R Z6488 u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2466,(R (R Z7479 u16 16) u80 80),Z2466,Z2466⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4738,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z959 u17 17) u20 20),Z5990,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u100 Z1847 100),Z6763,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z299 u102 102),Z4967,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1165,Z6184,Z1165,Z1165⟩,⟨Z2151,Z7181,Z2151,Z2151⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z489,(R (R Z5232 u60 60) u124 124),Z489,Z489⟩,⟨Z1377,Z6350,Z1377,Z1377⟩,⟨(R u100 Z2279 100),(R (R Z7422 u16 16) u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3451⟩,⟨⟨(R Z588 u16 16),(R (R Z5574 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1506 29),Z6534,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2507 113),Z7745,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3680⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4770,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1025 84),Z6058,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u100 Z1863 100),(R (R Z6788 u16 16) u80 80),(R u100 Z1863 100),(R u100 Z1863 100)⟩,Z2787⟩,⟨⟨Z347,Z5062,Z347,Z347⟩,⟨Z1215,(R (R Z6236 u16 16) u80 80),Z1215,Z1215⟩,⟨Z2180,Z7247,Z2180,Z2180⟩,(R u63 (R (R Z3235 u47 47) u61 61) 63)⟩,⟨⟨Z508,Z5419,Z508,Z508⟩,⟨Z1410,Z6412,Z1410,Z1410⟩,⟨(R u109 Z2323 109),(R (R Z7440 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3496⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5648 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,Z6570,Z1553,Z1553⟩,(R u49 Z2532 49),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3800,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z724,(R (R Z5743 u56 56) u120 120),Z724,Z724⟩,⟨(R Z1627 u16 16),Z6638,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u49 Z2589 49)⟩,⟨⟨(R Z218 u37 37),(R (R Z4834 u56 56) u120 120),(R Z218 u37 37),(R Z218 u37 37)⟩,⟨Z1095,Z6106,Z1095,Z1095⟩,⟨(R u39 Z1996 39),(R (R Z6944 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u113 Z2939 113)⟩,⟨⟨Z383,(R (R Z5123 u56 56) u120 120),Z383,Z383⟩,⟨Z1328,(R (R Z6298 u16 16) u80 80),Z1328,Z1328⟩,⟨Z2219,Z7323,Z2219,Z2219⟩,Z3328⟩,⟨⟨Z546,Z5458,Z546,Z546⟩,⟨(R u29 Z1468 29),(R Z6460 u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2362 109),(R (R Z7463 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z920 84),(R (R Z5894 u16 16) u80 80),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R Z1736 u33 33) u36 36),Z6690,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,(R (R (R Z2651 u20 20) u36 36) u56 56)⟩,⟨⟨Z275,(R (R Z4901 u60 60) u124 124),Z275,Z275⟩,⟨(R Z1142 u88 88),Z6142,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2110 109),(R (R Z7078 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u65 Z452 65),(R (R Z5180 u60 60) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1354,(R (R Z6328 u16 16) u80 80),Z1354,Z1354⟩,⟨Z2243,(R (R Z7406 u16 16) u80 80),Z2243,Z2243⟩,Z3373⟩,⟨⟨Z567,Z5525,Z567,Z567⟩,⟨(R u93 Z1494 93),Z6500,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2475,(R (R Z7484 u16 16) u80 80),Z2475,Z2475⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4748 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z969 84),Z6014,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u100 Z1851 100),Z6770,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u38 Z2742 38)⟩,⟨⟨(R u39 Z310 39),Z4977,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1187,Z6196,Z1187,Z1187⟩,⟨Z2162,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2162,Z2162⟩,(R Z3181 u61 61)⟩,⟨⟨Z496,Z5247,Z496,Z496⟩,⟨Z1383,Z6366,Z1383,Z1383⟩,⟨(R Z2291 u124 124),(R (R (R Z7427 u16 16) u80 80) u88 88),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3456⟩,⟨⟨Z595,(R (R Z5584 u60 60) u124 124),Z595,Z595⟩,⟨(R u29 Z1510 29),Z6544,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2515 113),Z7794,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z4781 u60 60) u124 124),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1035 84),Z6066,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u100 Z1867 100),(R (R Z6792 u16 16) u80 80),(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R u63 (R u39 Z2807 39) 63)⟩,⟨⟨(R Z351 u103 103),Z5089,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1254,Z6252,Z1254,Z1254⟩,⟨Z2185,Z7284,Z2185,Z2185⟩,(R u63 Z3268 63)⟩,⟨⟨Z512,(R (R Z5428 u60 60) u124 124),Z512,Z512⟩,⟨Z1414,Z6420,Z1414,Z1414⟩,⟨(R u109 Z2328 109),(R (R Z7445 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3505⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5660 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6580,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u113 Z2552 113),Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3762,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z693 u16 16),(R (R Z5695 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6594,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u113 Z2557 113)⟩,⟨⟨(R u84 Z179 84),(R (R Z4809 u56 56) u120 120),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R u84 Z1040 84) u88 88),Z6076,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R (R (R Z1920 u97 97) u102 102) u103 103),Z6874,(R (R (R Z1920 u97 97) u102 102) u103 103),(R (R (R Z1920 u97 97) u102 102) u103 103)⟩,(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,⟨⟨Z357,(R (R Z5098 u56 56) u120 120),Z357,Z357⟩,⟨(R u93 Z1287 93),Z6262,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2191,(R (R (R Z7295 u16 16) u80 80) u88 88),Z2191,Z2191⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨Z522,Z5437,Z522,Z522⟩,⟨Z1440,Z6434,Z1440,Z1440⟩,⟨(R u45 Z2333 45),(R (R Z7450 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3842,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z767,(R (R (R (R Z5847 u56 56) u60 60) u120 120) u124 124),Z767,Z767⟩,⟨(R Z1632 u16 16),Z6652,(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R u113 Z2604 113)⟩,⟨⟨(R u65 Z233 65),(R (R Z4846 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1108,Z6114,Z1108,Z1108⟩,⟨Z2030,(R (R Z7053 u16 16) u80 80),Z2030,Z2030⟩,Z2965⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z5132,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1341,(R (R Z6308 u16 16) u80 80),Z1341,Z1341⟩,⟨Z2230,Z7367,Z2230,Z2230⟩,Z3339⟩,⟨⟨Z554,(R (R Z5490 u56 56) u120 120),Z554,Z554⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z6470 u88 88),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2435,(R (R Z7468 u16 16) u80 80),Z2435,Z2435⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3881,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z925 84),Z5962,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R Z6716 u16 16) u80 80),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,(R u100 (R u84 Z2670 84) 100)⟩,⟨⟨Z287,(R (R Z4918 u60 60) u124 124),Z287,Z287⟩,⟨(R Z1147 u88 88),Z6158,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2128 109),Z7137,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3041⟩,⟨⟨Z472,Z5208,Z472,Z472⟩,⟨Z1359,(R (R Z6340 u16 16) u80 80),Z1359,Z1359⟩,⟨(R (R Z2267 u36 36) u60 60),(R (R Z7413 u16 16) u80 80),(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,Z3410⟩,⟨⟨Z575,Z5536,Z575,Z575⟩,⟨(R u93 Z1499 93),Z6512,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2485 u80 80),Z7557,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z980,Z6034,Z980,Z980⟩,⟨(R u100 Z1856 100),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u100 Z1856 100),(R u100 Z1856 100)⟩,Z2778⟩,⟨⟨Z328,(R (R Z5009 u60 60) u124 124),Z328,Z328⟩,⟨(R Z1197 u88 88),Z6206,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2171,(R (R Z7195 u16 16) u80 80),Z2171,Z2171⟩,Z3201⟩,⟨⟨Z501,(R (R Z5295 u60 60) u124 124),Z501,Z501⟩,⟨Z1394,Z6386,Z1394,Z1394⟩,⟨(R u109 Z2316 109),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3464⟩,⟨⟨(R Z613 u80 80),Z5602,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1530 93),Z6556,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2525 49),Z7830,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3767,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z714,(R (R Z5705 u60 60) u124 124),Z714,Z714⟩,⟨(R u93 Z1582 93),Z6614,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2576 49)⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z4819,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u93 Z1070 93),Z6086,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u38 Z1943 38),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u49 Z2901 49)⟩,⟨⟨Z365,Z5103,Z365,Z365⟩,⟨Z1307,Z6276,Z1307,Z1307⟩,⟨Z2203,(R (R Z7299 u16 16) u80 80),Z2203,Z2203⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z536,Z5443,Z536,Z536⟩,⟨Z1445,Z6442,Z1445,Z1445⟩,⟨(R u45 (R u38 Z2337 38) 45),(R (R Z7454 u16 16) u80 80),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z773 u80 80),(R (R (R (R Z5857 u56 56) u60 60) u120 120) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1655 u80 80),Z6662,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2614 113)⟩,⟨⟨Z255,(R (R Z4856 u60 60) u124 124),Z255,Z255⟩,⟨Z1120,Z6126,Z1120,Z1120⟩,⟨(R u38 Z2045 38),(R (R Z7069 u16 16) u80 80),(R u38 Z2045 38),(R u38 Z2045 38)⟩,Z2979⟩,⟨⟨(R u1 Z415 1),Z5142,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1345,(R (R Z6316 u16 16) u80 80),Z1345,Z1345⟩,⟨Z2235,Z7395,Z2235,Z2235⟩,Z3355⟩,⟨⟨Z559,(R (R (R (R Z5503 u56 56) u60 60) u120 120) u124 124),Z559,Z559⟩,⟨(R u93 Z1487 93),(R Z6482 u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2458 u16 16) u47 47),(R (R Z7473 u16 16) u80 80),(R (R Z2458 u16 16) u47 47),(R (R Z2458 u16 16) u47 47)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3885,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z936,Z5974,Z936,Z936⟩,⟨(R (R Z1817 u97 97) u103 103),Z6753,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z296 u102 102),(R (R Z4962 u56 56) u120 120),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1155,(R (R Z6176 u16 16) u80 80),Z1155,Z1155⟩,⟨Z2144,Z7169,Z2144,Z2144⟩,(R Z3049 u124 124)⟩,⟨⟨Z483,(R (R Z5219 u60 60) u124 124),Z483,Z483⟩,⟨Z1369,(R (R Z6345 u16 16) u80 80),Z1369,Z1369⟩,⟨(R u100 Z2273 100),(R (R Z7419 u16 16) u80 80),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3434⟩,⟨⟨Z585,(R (R Z5568 u56 56) u120 120),Z585,Z585⟩,⟨(R u29 Z1503 29),Z6524,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2499 49),(R Z7660 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3675⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4765 u60 60) u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1019 84),Z6046,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u100 Z1860 100),(R (R Z6785 u16 16) u80 80),(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R (R Z2784 u102 102) u120 120)⟩,⟨⟨Z334,(R (R (R (R Z5051 u56 56) u60 60) u120 120) u124 124),Z334,Z334⟩,⟨Z1203,Z6218,Z1203,Z1203⟩,⟨Z2176,(R (R Z7201 u16 16) u80 80),Z2176,Z2176⟩,(R u63 Z3216 63)⟩,⟨⟨Z505,(R (R Z5308 u56 56) u120 120),Z505,Z505⟩,⟨Z1407,Z6400,Z1407,Z1407⟩,⟨(R u109 Z2320 109),(R (R Z7436 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3489⟩,⟨⟨(R Z617 u80 80),Z5636,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1534 93),Z6564,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2529 49),Z3726⟩⟩⟩,⟨⟨⟨⟨Z35,Z3795,Z35,Z35⟩,⟨(R Z720 u80 80),(R (R Z5735 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1604 u127 127),Z6624,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u49 Z2586 49)⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z4826,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u93 Z1083 93),Z6098,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1983 39),(R (R Z6940 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z375 u16 16),(R (R Z5111 u56 56) u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1322,Z6288,Z1322,Z1322⟩,⟨(R Z2210 u47 47),(R (R Z7303 u16 16) u80 80),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3320⟩,⟨⟨Z543,(R (R Z5451 u60 60) u124 124),Z543,Z543⟩,⟨(R u84 Z1453 84),(R Z6454 u88 88),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2358 109),(R (R Z7460 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z904 u17 17) u20 20),(R (R Z5864 u56 56) u120 120),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1712,Z6672,Z1712,Z1712⟩,Z2626⟩,⟨⟨(R u38 Z263 38),(R (R Z4895 u60 60) u124 124),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1139,Z6134,Z1139,Z1139⟩,⟨(R u45 Z2084 45),(R (R Z7074 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2993 u124 124)⟩,⟨⟨(R u65 Z441 65),(R (R Z5174 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1349,(R (R Z6322 u16 16) u80 80),Z1349,Z1349⟩,⟨Z2239,(R (R Z7401 u16 16) u80 80),Z2239,Z2239⟩,Z3366⟩,⟨⟨Z563,(R (R Z5518 u60 60) u124 124),Z563,Z563⟩,⟨(R u93 Z1491 93),Z6494,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2467,(R (R Z7480 u16 16) u80 80),Z2467,Z2467⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4740,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z960 u17 17) u20 20),Z5994,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u100 Z1848 100),(R (R Z6764 u16 16) u80 80),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u113 Z2726 113)⟩,⟨⟨Z300,Z4972,Z300,Z300⟩,⟨Z1167,(R Z6186 u88 88),Z1167,Z1167⟩,⟨Z2153,Z7187,Z2153,Z2153⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z491,Z5233,Z491,Z491⟩,⟨Z1380,(R Z6354 u88 88),Z1380,Z1380⟩,⟨Z2281,(R (R (R Z7424 u16 16) u80 80) u88 88),Z2281,Z2281⟩,Z3452⟩,⟨⟨(R Z590 u16 16),(R (R Z5577 u56 56) u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1507 29),Z6536,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2508 113),Z7775,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3682⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4771,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1029 84),Z6060,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u100 Z1864 100),(R (R Z6789 u16 16) u80 80),(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R u63 (R u39 Z2801 39) 63)⟩,⟨⟨(R Z348 u103 103),(R (R Z5070 u60 60) u124 124),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R (R Z1224 u20 20) u56 56),Z6238,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2182,Z7254,Z2182,Z2182⟩,(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩,⟨⟨Z509,Z5420,Z509,Z509⟩,⟨Z1411,Z6414,Z1411,Z1411⟩,⟨(R u109 Z2324 109),(R (R Z7442 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3498⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5650 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1554 29),Z6574,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2549 113),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3808,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z746 u16 16) u47 47),(R (R (R (R Z5747 u56 56) u60 60) u120 120) u124 124),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1628,Z6640,Z1628,Z1628⟩,(R u49 Z2590 49)⟩,⟨⟨(R u65 Z221 65),(R (R Z4835 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1096,Z6108,Z1096,Z1096⟩,⟨(R (R u39 (R Z1998 u37 37) 39) u47 47),(R (R Z6945 u16 16) u80 80),(R (R u39 (R Z1998 u37 37) 39) u47 47),(R (R u39 (R Z1998 u37 37) 39) u47 47)⟩,Z2942⟩,⟨⟨Z386,(R (R Z5124 u60 60) u124 124),Z386,Z386⟩,⟨Z1330,(R (R Z6300 u16 16) u80 80),Z1330,Z1330⟩,⟨Z2223,(R Z7335 u88 88),Z2223,Z2223⟩,Z3331⟩,⟨⟨Z547,(R (R Z5460 u56 56) u120 120),Z547,Z547⟩,⟨(R u29 Z1469 29),(R Z6462 u88 88),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2365 109),(R (R Z7464 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z921 84),Z5910,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u100 Z1752 100),Z6692,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R (R (R Z2652 u20 20) u36 36) u60 60)⟩,⟨⟨Z276,Z4907,Z276,Z276⟩,⟨(R Z1143 u88 88),Z6144,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2115 109),(R (R Z7079 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z2998 u124 124)⟩,⟨⟨Z455,Z5181,Z455,Z455⟩,⟨Z1355,(R (R Z6330 u16 16) u80 80),Z1355,Z1355⟩,⟨Z2246,(R (R Z7408 u16 16) u80 80),Z2246,Z2246⟩,Z3375⟩,⟨⟨Z568,Z5526,Z568,Z568⟩,⟨(R u93 Z1495 93),Z6502,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2478,(R (R Z7485 u16 16) u80 80),Z2478,Z2478⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4751,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z970 84),Z6018,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u100 Z1852 100),Z6772,(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R u38 Z2751 38)⟩,⟨⟨(R u39 Z315 39),Z4980,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1191,Z6198,Z1191,Z1191⟩,⟨Z2164,(R (R Z7191 u16 16) u80 80),Z2164,Z2164⟩,(R Z3182 u61 61)⟩,⟨⟨Z497,(R (R Z5255 u60 60) u124 124),Z497,Z497⟩,⟨Z1388,Z6368,Z1388,Z1388⟩,⟨(R (R (R u45 (R Z2312 u37 37) 45) u47 47) u61 61),(R (R (R Z7428 u16 16) u80 80) u88 88),(R (R (R u45 (R Z2312 u37 37) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u37 37) 45) u47 47) u61 61)⟩,Z3458⟩,⟨⟨Z601,Z5587,Z601,Z601⟩,⟨Z1526,Z6546,Z1526,Z1526⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7802,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3704⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4800,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R u84 Z1036 84) u88 88),Z6068,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u100 Z1868 100),Z6809,(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,⟨⟨(R Z352 u103 103),Z5090,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1255 29),Z6254,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2186,Z7290,Z2186,Z2186⟩,(R u63 Z3274 63)⟩,⟨⟨Z513,Z5429,Z513,Z513⟩,⟨Z1416,Z6422,Z1416,Z1416⟩,⟨Z2329,(R (R Z7446 u16 16) u80 80),Z2329,Z2329⟩,Z3506⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5687,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),Z6584,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2553 113),Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29909 ok29909)
