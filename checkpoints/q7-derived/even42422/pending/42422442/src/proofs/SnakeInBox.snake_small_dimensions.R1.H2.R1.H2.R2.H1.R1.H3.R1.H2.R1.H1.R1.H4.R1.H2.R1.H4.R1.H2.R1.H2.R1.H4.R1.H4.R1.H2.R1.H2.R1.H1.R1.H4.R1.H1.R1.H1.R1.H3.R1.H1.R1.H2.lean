import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s39425 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277077) (lf 107761669537806) (lf 57349)) (node (lf 999903581552427150) (lf 1008913530458210348) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12685058221) (lf 1143997876692156440) (lf 12685058221) (lf 12685058221)) (node (lf 8523603999) (lf 7896161332227578953792) (lf 8523603999) (lf 8523603999))) (node (node (lf 13356032135) (lf 3547567) (lf 129753378816036) (lf 13356032135)) (node (lf 128104447385737) (lf 138546787147830) (lf 128104447385737) (lf 128104447385737)) (node (lf 963880284776317062) (lf 9298122870339612098590) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676901) (lf 1130500272888872972) (lf 15906676901) (lf 15906676901))) (node (node (lf 711647915559436422) (lf 3195245) (lf 8707610890496253411364) (lf 711647915559436422)) (node (lf 91277957943850287122137102) (lf 1135030259721961539) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12322920488879407054862) (lf 900814488306368556) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 69826438291503) (lf 2056320) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14295408773) (lf 83567984533528) (lf 1062977062656868440) (lf 14295408773)) (node (lf 12148170917) (lf 954842291477512208) (lf 12148170917) (lf 12148170917)) (node (lf 1108007568553951430) (lf 117659421818926) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1007731) (lf 8707538817509052563464) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1597575) (lf 3309861) (lf 8781713106670514438158) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 11678277678) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341855) (lf 7895963155152276619294) (lf 8523341855) (lf 8523341855)) (node (lf 12987084341976450695248) (lf 117661166649416) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 84122371432583) (lf 3457357) (lf 108863462883376) (lf 84122371432583)) (node (lf 1417261) (lf 13087801408) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 98967321215016) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 1062927584632987662) (lf 15638257831) (lf 15638257831))) (node (node (lf 10035389073414974177288) (lf 3219847) (lf 7674638259462424887334) (lf 10035389073414974177288)) (node (lf 8781442908838841073806) (lf 6346391609265000529936) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123159329702032) (lf 954857684640301100) (lf 123159329702032) (lf 123159329702032)) (node (lf 16443662515) (lf 1130533260654116912) (lf 16443662515) (lf 16443662515))) (node (node (lf 118207768879251) (lf 810737553727979550) (lf 118207768879251) (lf 118207768879251)) (node (lf 11437512784544503578646) (lf 7084261376612771282968) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103971162662587912732344344) (lf 9371810779537410097204) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 9335178535360133824700) (lf 8560027915313891016712) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630683653) (lf 3457327) (lf 90170020102166) (lf 4630683653)) (node (lf 783718705347707014) (lf 963869282075574307) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12953559217) (lf 7379508364282998194206) (lf 12953559217) (lf 12953559217)) (node (lf 1892581) (lf 9298122900026426048596) (lf 1892581) (lf 1892581))) (node (node (lf 1006739467) (lf 3424599) (lf 135253084520516) (lf 1006739467)) (node (lf 90673421238059478307602444) (lf 117653516156963) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107132035269) (lf 954855485617045544) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108608430249) (lf 1130538756333289492) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7674638247921714299016) (lf 10939293750) (lf 8707800048277673082928) (lf 7674638247921714299016)) (node (lf 97318524526761) (lf 7822194185559232315408) (lf 97318524526761) (lf 97318524526761)) (node (lf 64327672045637) (lf 9372080991117006307372) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980549875) (lf 1130531063107223622) (lf 16980549875) (lf 16980549875))) (node (node (lf 48929945329673) (lf 10940039198) (lf 48929945329673) (lf 48929945329673)) (node (lf 499739) (lf 6641611576436974796824) (lf 499739) (lf 499739)) (node (lf 1810643) (lf 105558217064502) (lf 1810643) (lf 1810643)) (node (lf 1729453183732547648) (lf 1044909887320686600) (lf 1729453183732547648) (lf 1729453183732547648)))) (node (node (node (lf 4764803079) (lf 3506487) (lf 9076536757075279380502) (lf 4764803079)) (node (lf 10920688686960707141640) (lf 107215269134390) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 97926681115941660810297348) (lf 7822284265248361283614) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 1130484879457419272) (lf 7315726437) (lf 7315726437))) (node (node (lf 11610988677) (lf 3473761) (lf 15972810840) (lf 11610988677)) (node (lf 8707709976289488486540) (lf 1135023662652096579) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388872717) (lf 783720898263105580) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792429613) (lf 13154345028) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 46732801155093) (lf 9664225296) (lf 107760730177604) (lf 46732801155093)) (node (lf 1466419) (lf 98965710602256) (lf 1466419) (lf 1466419)) (node (lf 1098995421161226388) (lf 8265006131814288850990) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13798732086116386390102) (lf 138005219033176) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 14765162636) (lf 11275624488) (lf 14765162636) (lf 14765162636)) (node (lf 1466539) (lf 10200989720) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 14362001462) (lf 15101305045) (lf 15101305045)) (node (lf 3211529) (lf 129751768203276) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286727) (lf 3490073) (lf 127552879132686) (lf 286727)) (node (lf 352291) (lf 1135001675037114412) (lf 352291) (lf 352291)) (node (lf 16980091053) (lf 8265105198911463276568) (lf 16980091053) (lf 16980091053)) (node (lf 17114587351) (lf 8265105220901695832128) (lf 17114587351) (lf 17114587351))) (node (node (lf 22541129293831) (lf 3260741) (lf 11006902308) (lf 22541129293831)) (node (lf 15637749897) (lf 900825483422752832) (lf 15637749897) (lf 15637749897)) (node (lf 1646665) (lf 139648580960286) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1130531059214909452) (lf 1892455) (lf 1892455))) (node (node (lf 783713206178758790) (lf 3482023) (lf 8707655926492527198244) (lf 783713206178758790)) (node (lf 105015240155303) (lf 16912449603) (lf 105015240155303) (lf 105015240155303)) (node (lf 5436448841) (lf 11543167020) (lf 5436448841) (lf 5436448841)) (node (lf 139654017663206) (lf 1130512369261789222) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1237015) (lf 10939990040) (lf 1237015) (lf 1237015)) (node (lf 12685058197) (lf 116557896908816) (lf 12685058197) (lf 12685058197)) (node (lf 1108007568553853078) (lf 9298167915131978907694) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056435) (lf 107761266884616) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1335443) (lf 3227943) (lf 90169885884436) (lf 1335443)) (node (lf 6641602578041397330052) (lf 1144009973803499566) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819226783) (lf 7084324430306089467934) (lf 12819226783) (lf 12819226783)) (node (lf 15101313244) (lf 963886874261880908) (lf 15101313244) (lf 15101313244))) (node (node (lf 110510650499205) (lf 3408207) (lf 129754184122416) (lf 110510650499205)) (node (lf 59926403964965) (lf 1144019869408149568) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259970569) (lf 11274731560) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 1130538755930636302) (lf 16577781959) (lf 16577781959))) (node (node (lf 79724190736521) (lf 3441021) (lf 8707800042780114944038) (lf 79724190736521)) (node (lf 1450033) (lf 7084261372214724771856) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 1135001672419475500) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056519836713138) (lf 1130512371275055172) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118208171532435) (lf 864780749256523806) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953493657) (lf 9371657641756916432920) (lf 12953493657) (lf 12953493657)) (node (lf 778333) (lf 1135006070465986612) (lf 778333) (lf 778333)) (node (lf 115457138711704186634616894) (lf 7674593206973476683784) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11074084997) (lf 3211569) (lf 108861718052886) (lf 11074084997)) (node (lf 1035923583015338118) (lf 1008913530995081268) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 614467) (lf 9297969747952281223198) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 139652204838996) (lf 1876131) (lf 1876131))) (node (node (lf 13624254603) (lf 3211609) (lf 127556637229126) (lf 13624254603)) (node (lf 95119232770189) (lf 1597516) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044949476249747652) (lf 116559507521576) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449976939) (lf 1130511268676403222) (lf 7449976939) (lf 7449976939))) (node (node (lf 1543675923) (lf 810727102260609040) (lf 1044931879163985968) (lf 1543675923)) (node (lf 97318524493969) (lf 783705503623921680) (lf 97318524493969) (lf 97318524493969)) (node (lf 102762974726248130400632852) (lf 9297969756748374245422) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980549845) (lf 1130538759688732742) (lf 16980549845) (lf 16980549845))) (node (node (lf 1261056275853246472) (lf 1134993975838007326) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 516123) (lf 7822203197156533583896) (lf 516123) (lf 516123)) (node (lf 1827019) (lf 1144019866924613686) (lf 1827019) (lf 1827019)) (node (lf 3260675) (lf 8707908112678497615880) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617434119) (lf 3440955) (lf 792716006379618326) (lf 2617434119)) (node (lf 128104447402149) (lf 116559171977270) (lf 128104447402149) (lf 128104447402149)) (node (lf 954873085387358340) (lf 9371810767442782191646) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7852630117) (lf 1130511267736879112) (lf 7852630117) (lf 7852630117))) (node (node (lf 2080514063) (lf 3162467) (lf 135255500439656) (lf 2080514063)) (node (lf 26941189349415) (lf 1008923977362178134) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344237589254090412032012) (lf 95669054717996) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429720636300764741676) (lf 16846028880) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10182981059645284720644) (lf 1143993478645571600) (lf 8707800060372300988486) (lf 10182981059645284720644)) (node (lf 92487031301390908245950482) (lf 79169937915920) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426915254343) (lf 900815588086579246) (lf 65426915254343) (lf 65426915254343)) (node (lf 17114783959) (lf 1130537662458789992) (lf 17114783959) (lf 17114783959))) (node (node (lf 1302559) (lf 783720904101576748) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 7822284261949826400280) (lf 1548349) (lf 1548349)) (node (lf 1810645) (lf 1135030259721961526) (lf 1810645) (lf 1810645)) (node (lf 3358987) (lf 7674593209172499939340) (lf 3358987) (lf 3358987))))) (node (node (node (node (lf 1106053) (lf 3440927) (lf 9530507278) (lf 1106053)) (node (lf 1400995) (lf 1144021519279570988) (lf 1400995) (lf 1400995)) (node (lf 4362592303) (lf 123155503644696) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 9298167925027583557696) (lf 1843297) (lf 1843297))) (node (node (lf 40133852274697) (lf 3211591) (lf 114360350015526) (lf 40133852274697)) (node (lf 3020251147) (lf 963875884313002048) (lf 3020251147) (lf 3020251147)) (node (lf 40136939708425) (lf 94569274638376) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 1130485979371716622) (lf 7047274535) (lf 7047274535))) (node (node (lf 26939175854089) (lf 3277173) (lf 9076689887159191650340) (lf 26939175854089)) (node (lf 131404458762415) (lf 17047249022) (lf 131404458762415) (lf 131404458762415)) (node (lf 6510223377) (lf 8265006130714777223212) (lf 6510223377) (lf 6510223377)) (node (lf 139654017630382) (lf 1130534359494672422) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 30238650343447) (lf 1135014318682636312) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702322458773) (lf 123154966773776) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106603545) (lf 9372080992216517935150) (lf 48934106603545) (lf 48934106603545)) (node (lf 114852675792889672658419772) (lf 127552476479496) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 872488965) (lf 3375405) (lf 114359142055956) (lf 872488965)) (node (lf 8412526040113556504708) (lf 107214463746100) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 7084333437505344225310) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 14362001484) (lf 843877) (lf 843877))) (node (node (lf 110512261243017) (lf 3244369) (lf 11812208688) (lf 110512261243017)) (node (lf 59926672416781) (lf 109964249628744) (lf 59926672416781) (lf 59926672416781)) (node (lf 57730333745161) (lf 8265006128515753967656) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908841) (lf 1130511268542185492) (lf 1908841) (lf 1908841))) (node (node (lf 114908697059465) (lf 3359103) (lf 1044926381605847078) (lf 114908697059465)) (node (lf 35737416622121) (lf 7379454313390888255504) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430134419) (lf 9371900847131911159852) (lf 14430134419) (lf 14430134419)) (node (lf 64329148440629) (lf 1130531062973005892) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 963857191877664914) (lf 954852741804097566) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12953395353) (lf 774702702415675416) (lf 12953395353) (lf 12953395353)) (node (lf 761883) (lf 9371900851529957670964) (lf 761883) (lf 761883)) (node (lf 1148555360443678910) (lf 7674638242969750470664) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 13221601413) (lf 3391797) (lf 129752439291926) (lf 13221601413)) (node (lf 57727112241189) (lf 1135006073083625524) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663171) (lf 86866519310366) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 139652339056726) (lf 1892515) (lf 1892515))) (node (node (lf 1155085) (lf 3440987) (lf 135253218738246) (lf 1155085)) (node (lf 97318390243469) (lf 139651063988300) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044949476249731208) (lf 123156577386536) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726059) (lf 1130534358420930582) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161191059) (lf 79169938022416) (lf 891820484265033796) (lf 14161191059)) (node (lf 106114751766673) (lf 7895990169053459496976) (lf 106114751766673) (lf 106114751766673)) (node (lf 134704470319301) (lf 954858784151748654) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461525) (lf 1130533262801600592) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10268876937) (lf 1144021518340046878) (lf 10268876937) (lf 10268876937)) (node (lf 94905178124558540946620442) (lf 9371729699350954491928) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1126021967398977738) (lf 117653516156982) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3350935) (lf 1071931486695702536) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3277117) (lf 9003074039953478221846) (lf 10134560903)) (node (lf 11342766217) (lf 117653516083254) (lf 11342766217) (lf 11342766217)) (node (lf 1630279) (lf 963857187447865374) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 1130533257969762312) (lf 7852564517) (lf 7852564517))) (node (node (lf 87420906365067) (lf 3342691) (lf 135255768875116) (lf 87420906365067)) (node (lf 61026184060967) (lf 1135024764781297750) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114897932) (lf 7379508371979579588652) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135037413930598572) (lf 16846225512) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12147925139) (lf 783715955561054232) (lf 108860241805382) (lf 12147925139)) (node (lf 1482805) (lf 1143993478645465104) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 1008901980485681198) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896681) (lf 1130534364192292972) (lf 16577896681) (lf 16577896681))) (node (node (lf 10551960982613777399822) (lf 94568939175980) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094074925) (lf 9298023787849274884120) (lf 4094074925) (lf 4094074925)) (node (lf 794719) (lf 900825483691229248) (lf 794719) (lf 794719)) (node (lf 3244301) (lf 1071933685718958092) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 8781442890692871716878) (lf 1597573)) (node (lf 29140078338053) (lf 95662612267043) (lf 29140078338053) (lf 29140078338053)) (node (lf 4228309023) (lf 9372080980121890029592) (lf 4228309023) (lf 4228309023)) (node (lf 70925010280529) (lf 13422395464) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 79791760605864921497911300) (lf 3457353) (lf 130853024677926) (lf 79791760605864921497911300)) (node (lf 15772000427) (lf 1008911876090257472) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745223) (lf 7895990182247599030312) (lf 57730333745223) (lf 57730333745223)) (node (lf 6912794663) (lf 1130511268139532302) (lf 6912794663) (lf 6912794663))) (node (node (lf 44531361882121) (lf 3252619) (lf 8781713118765142343716) (lf 44531361882121)) (node (lf 105015105872015) (lf 7895891089861657165840) (lf 105015105872015) (lf 105015105872015)) (node (lf 123709085524113) (lf 7822320301741961707564) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986896979) (lf 1130511270421233712) (lf 7986896979) (lf 7986896979))) (node (node (lf 47832446984211) (lf 756691603313459230) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638307581975) (lf 9372080975723843518480) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332425) (lf 1144013269854765108) (lf 53332287332425) (lf 53332287332425)) (node (lf 1139548161054703836) (lf 135249057988616) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1409392645) (lf 3506477) (lf 134150351650836) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 98966985867316) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11806492703664705601584) (lf 9297942726354516951070) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 942187) (lf 16912449612) (lf 942187) (lf 942187))) (node (node (lf 7379454317793297612932) (lf 3473749) (lf 127556503011396) (lf 7379454317793297612932)) (node (lf 90673421238059478307651620) (lf 1144024264971190339) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 110514274869385) (lf 7822320299542938452008) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282128667113555558440) (lf 1130531059751780372) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 114910844559501) (lf 3473791) (lf 882802292578353200) (lf 114910844559501)) (node (lf 26941055115281) (lf 6641602564839673528336) (lf 26941055115281) (lf 26941055115281)) (node (lf 46734814781461) (lf 9298167914032467279916) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936101522781798452) (lf 1130538759554515012) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1253401) (lf 963877533244899358) (lf 1253401) (lf 1253401)) (node (lf 105565197238424) (lf 7895981166252251250712) (lf 105565197238424) (lf 105565197238424)) (node (lf 778267) (lf 123157382692916) (lf 778267) (lf 778267)) (node (lf 70927023841377) (lf 8707745983091911983112) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1105927) (lf 3359031) (lf 6493992586751244533782) (lf 1105927)) (node (lf 26940786647049) (lf 1144013269854871604) (lf 26940786647049) (lf 26940786647049)) (node (lf 55531042086981) (lf 10603642910) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990851) (lf 139654889193596) (lf 1990851) (lf 1990851))) (node (node (lf 11610988683) (lf 3318163) (lf 135253889826896) (lf 11610988683)) (node (lf 130303739076749) (lf 1008922877850550356) (lf 130303739076749) (lf 130303739076749)) (node (lf 614411) (lf 139649252048936) (lf 614411) (lf 614411)) (node (lf 68726792478797) (lf 11811553307) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 945853788350218387) (lf 963849490866397200) (lf 1044942872669519940) (lf 945853788350218387)) (node (lf 797232803100295312) (lf 810727101388193808) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 134704470204565) (lf 1144009971319881774) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 129749620555803) (lf 2023543) (lf 2023543))) (node (node (lf 221195) (lf 900812289283219496) (lf 221195) (lf 221195)) (node (lf 2056381) (lf 83567984427032) (lf 2056381) (lf 2056381)) (node (lf 8389402717) (lf 14227767350) (lf 8389402717) (lf 8389402717)) (node (lf 3514795) (lf 90169349013516) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 108862657576996) (lf 11208351879)) (node (lf 97318121808009) (lf 123158389325878) (lf 97318121808009) (lf 97318121808009)) (node (lf 118210990497927) (lf 116558836432926) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 137997837139976) (lf 15638241477) (lf 15638241477))) (node (node (lf 96217938927759) (lf 3260777) (lf 15972958318) (lf 96217938927759)) (node (lf 61026049777679) (lf 15033720928) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449698375) (lf 98967589650476) (lf 7449698375) (lf 7449698375)) (node (lf 138554371768492) (lf 16509747227) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 14295441557) (lf 864780748853870616) (lf 1062963868517204048) (lf 14295441557)) (node (lf 11363464594523139899412) (lf 105562780467216) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 103367511432038389123694614) (lf 7896161322331974303790) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16510779624) (lf 1130538762775740532) (lf 16510779624) (lf 16510779624))) (node (node (lf 104464276177038) (lf 954857689941966892) (lf 104464276177038) (lf 104464276177038)) (node (lf 12953559221) (lf 954846689524023320) (lf 12953559221) (lf 12953559221)) (node (lf 8523604055) (lf 1008911876090331200) (lf 8523604055) (lf 8523604055)) (node (lf 3522833) (lf 675618015336906766) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 155653) (lf 3326229) (lf 108861181181966) (lf 155653)) (node (lf 1335331) (lf 11544059948) (lf 1335331) (lf 1335331)) (node (lf 1548469) (lf 7896161310237346398232) (lf 1548469) (lf 1548469)) (node (lf 15101321431) (lf 8265096213702441074752) (lf 15101321431) (lf 15101321431))) (node (node (lf 7305658333200028598407) (lf 3178821) (lf 130852890460196) (lf 7305658333200028598407)) (node (lf 11879653513) (lf 139648916504630) (lf 11879653513) (lf 11879653513)) (node (lf 1035937878814244998) (lf 9371909846634584522782) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547845) (lf 1130511268005314572) (lf 16443547845) (lf 16443547845))) (node (node (lf 783705509597364358) (lf 3244397) (lf 747687706687225892) (lf 783705509597364358)) (node (lf 97318524510375) (lf 1144037461594194016) (lf 97318524510375) (lf 97318524510375)) (node (lf 12322920488879407022094) (lf 94563100704812) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 8523735087) (lf 90168543707163) (lf 8523735087) (lf 8523735087))) (node (node (lf 14295670933) (lf 963859940656201752) (lf 8781713156148537688168) (lf 14295670933)) (node (lf 12148170901) (lf 9664299024) (lf 12148170901) (lf 12148170901)) (node (lf 999917328870719638) (lf 9298122879135705120814) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1007723) (lf 90169080578056) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1204363) (lf 3326245) (lf 1062927585975828494) (lf 1204363)) (node (lf 99517413531813) (lf 13087653934) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575599) (lf 92369580261406) (lf 12953575599) (lf 12953575599)) (node (lf 12987084341976450662480) (lf 123158724870216) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 110510650499207) (lf 3490125) (lf 114361021104176) (lf 110510650499207)) (node (lf 26941055131685) (lf 1135012670153392192) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120437257) (lf 9371756729744811786280) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 1130533258372415502) (lf 16577847527) (lf 16577847527))) (node (node (lf 10035389090457605750796) (lf 3375485) (lf 8560081975002093977638) (lf 10035389090457605750796)) (node (lf 8781505959783715651726) (lf 6420178585559972954128) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728595) (lf 963864884029259820) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 1130534360165761072) (lf 16577880275) (lf 16577880275))) (node (node (lf 87421443301511) (lf 810734798842003486) (lf 87421443301511) (lf 87421443301511)) (node (lf 11437512780695877238806) (lf 7822131139562495524888) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12691760790363645214744) (lf 954862082686812212) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2089087) (lf 8707601867903835865096) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630814725) (lf 3506479) (lf 91269531746326) (lf 4630814725)) (node (lf 1035923583082487970) (lf 963877534721294388) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 106115624304816) (lf 810734799445983262) (lf 106115624304816) (lf 106115624304816)) (node (lf 1925349) (lf 9371909876321398472788) (lf 1925349) (lf 1925349))) (node (node (lf 80396297311661228071944203) (lf 3473751) (lf 13154385988) (lf 80396297311661228071944203)) (node (lf 97318390292645) (lf 123151745384515) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455598217) (lf 963862685006004264) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241449) (lf 10067337238) (lf 15638241449) (lf 15638241449))) (node (node (lf 936845489248256136) (lf 878285499884830736) (lf 936845488106897456) (lf 936845489248256136)) (node (lf 106114751783085) (lf 94567664025616) (lf 106114751783085) (lf 106114751783085)) (node (lf 64327135043605) (lf 810743594062610478) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662549) (lf 1130533262130511942) (lf 16443662549) (lf 16443662549))) (node (node (lf 1261021641035644936) (lf 10603749406) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1007677) (lf 783709901670432792) (lf 1007677) (lf 1007677)) (node (lf 1810635) (lf 963875879145439286) (lf 1810635) (lf 1810635)) (node (lf 3187075) (lf 1062924286098604040) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543626759) (lf 3522871) (lf 6494001593950499291158) (lf 1543626759)) (node (lf 97318121824421) (lf 109955995164726) (lf 97318121824421) (lf 97318121824421)) (node (lf 97926681115943859833552900) (lf 7896071241543333707806) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 16845438984) (lf 7852597349) (lf 7852597349))) (node (node (lf 774698310208405636) (lf 3490145) (lf 16509747288) (lf 774698310208405636)) (node (lf 8707709974640019669132) (lf 1135023667417153620) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162573) (lf 7822203208151649861676) (lf 59928820162573) (lf 59928820162573)) (node (lf 59930162339885) (lf 16845930564) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 10182981059645284720658) (lf 13087408144) (lf 8707908145663846449220) (lf 10182981059645284720658)) (node (lf 3691421747) (lf 9297969740255699828752) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 105564793733166) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13798700558169410289718) (lf 16845373528) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 14765490324) (lf 11274838056) (lf 14765490324) (lf 14765490324)) (node (lf 2056371) (lf 1134990677303017496) (lf 2056371) (lf 2056371)) (node (lf 16980386013) (lf 1135024762163740726) (lf 16980386013) (lf 16980386013)) (node (lf 3260681) (lf 135249326424076) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548871) (lf 3522841) (lf 129751902421006) (lf 548871)) (node (lf 417827) (lf 1135001672419401772) (lf 417827) (lf 417827)) (node (lf 2072765) (lf 117657945423896) (lf 2072765) (lf 2072765)) (node (lf 14967038111) (lf 117660629778496) (lf 14967038111) (lf 14967038111))) (node (node (lf 40133315338247) (lf 3293509) (lf 96768163708966) (lf 40133315338247)) (node (lf 8560081976655523119240) (lf 105558217089088) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535120453701) (lf 9372080983420424912926) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 1130533258238197772) (lf 7449944167) (lf 7449944167))) (node (node (lf 1187857) (lf 3539315) (lf 792723702961012772) (lf 1187857)) (node (lf 97318524477583) (lf 16913031292) (lf 97318524477583) (lf 97318524477583)) (node (lf 6510223437) (lf 1135001672419295276) (lf 6510223437) (lf 6510223437)) (node (lf 1144045712696983726) (lf 137999850078246) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 17044108140563) (lf 10201096216) (lf 17044108140563) (lf 17044108140563)) (node (lf 12148056213) (lf 9298113855443775946768) (lf 12148056213) (lf 12148056213)) (node (lf 9076798001593970114710) (lf 9371954891426951331886) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056427) (lf 108860778528776) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1597587) (lf 3309863) (lf 96766955749396) (lf 1597587)) (node (lf 8412526040113757855906) (lf 1144009971319988270) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325167) (lf 774706002426953758) (lf 17114325167) (lf 17114325167)) (node (lf 123709958095056) (lf 14227767372) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 92919001391241) (lf 3440975) (lf 130853695766576) (lf 92919001391241)) (node (lf 33538393350181) (lf 1144019866924638272) (lf 33538393350181) (lf 33538393350181)) (node (lf 57730333810761) (lf 7379562412976084877352) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781927) (lf 1130485979774369812) (lf 16577781927) (lf 16577781927))) (node (node (lf 97316511015053) (lf 3473789) (lf 1071947978161979430) (lf 97316511015053)) (node (lf 26941189365801) (lf 711647911062257680) (lf 26941189365801) (lf 26941189365801)) (node (lf 16309199059) (lf 1144008871808434220) (lf 16309199059) (lf 16309199059)) (node (lf 2007157) (lf 1130517868833275972) (lf 2007157) (lf 2007157))) (node (node (lf 118208171532423) (lf 864777994370547742) (lf 118208171532423) (lf 118208171532423)) (node (lf 1581237) (lf 7379454317788934766616) (lf 1581237) (lf 1581237)) (node (lf 761939) (lf 1144013269854945332) (lf 761939) (lf 761939)) (node (lf 115457138711704186097745982) (lf 8560036922513145774088) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 13221568645) (lf 3244337) (lf 114359276273686) (lf 13221568645)) (node (lf 1384489) (lf 12080930868) (lf 1384489) (lf 1384489)) (node (lf 680003) (lf 9371756724247253647390) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 9372081013107238862932) (lf 1925351) (lf 1925351))) (node (node (lf 11476787339) (lf 3277145) (lf 129755660517446) (lf 11476787339)) (node (lf 130303739125925) (lf 138546787221571) (lf 130303739125925) (lf 130303739125925)) (node (lf 936859236700815496) (lf 9371900844932887904296) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 109412288176133265261412394) (lf 137998776336406) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 82814444134824463330082835) (lf 89619861782544) (lf 1062946277673500720) (lf 82814444134824463330082835)) (node (lf 106114751783057) (lf 7379481334988652527632) (lf 106114751783057) (lf 106114751783057)) (node (lf 102762974708232082422267924) (lf 9371756733043346669614) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16980549813) (lf 138001997889606) (lf 16980549813) (lf 16980549813))) (node (node (lf 84122774184073) (lf 1135014319085289502) (lf 84122774184073) (lf 84122774184073)) (node (lf 1007679) (lf 7895990173451506008088) (lf 1007679) (lf 1007679)) (node (lf 2056415) (lf 963880277192015926) (lf 2056415) (lf 2056415)) (node (lf 3285391) (lf 1044909888931430408) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764917767) (lf 3473723) (lf 1071939182068957206) (lf 4764917767)) (node (lf 11879653543) (lf 116553870237750) (lf 11879653543) (lf 11879653543)) (node (lf 1026930679425286276) (lf 7896107270340352737310) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693637) (lf 1130512367248523272) (lf 7315693637) (lf 7315693637))) (node (node (lf 3154255887) (lf 3195235) (lf 15570305128) (lf 3154255887)) (node (lf 26941189349391) (lf 14362632278) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344827885064449117683724) (lf 9297942734051098345516) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127639725) (lf 720923) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10268876947) (lf 734173610880778264) (lf 1044943972181147718) (lf 10268876947)) (node (lf 12148170899) (lf 954842291477331984) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 109962840309806) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 1130538761970434152) (lf 16577781975) (lf 16577781975))) (node (node (lf 10551816850382935736334) (lf 783720897659125804) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575925) (lf 7896071238244798824472) (lf 4362575925) (lf 4362575925)) (node (lf 2072797) (lf 16912449590) (lf 2072797) (lf 2072797)) (node (lf 3457291) (lf 792710506137124876) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 1138821) (lf 3473695) (lf 738668412804562958) (lf 1138821)) (node (lf 1466531) (lf 810743593928343587) (lf 1466531) (lf 1466531)) (node (lf 4362592287) (lf 9298167903037351002136) (lf 4362592287) (lf 4362592287)) (node (lf 53332690018385) (lf 138551351017536) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 40134926082057) (lf 3260743) (lf 11140792358) (lf 40134926082057)) (node (lf 7181017131) (lf 963875879145463872) (lf 7181017131) (lf 7181017131)) (node (lf 48933703852103) (lf 9371720700947792756776) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986864231) (lf 16845488142) (lf 7986864231) (lf 7986864231))) (node (node (lf 44531361898505) (lf 3309941) (lf 1107975676206186532) (lf 44531361898505)) (node (lf 131403519221903) (lf 1144052854756982908) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750395977) (lf 105564659515436) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144045712696983726) (lf 1130537658029604902) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 47830836387863) (lf 1144003925751349272) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857884217955877012) (lf 9298167898639304491024) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348809) (lf 864790088797044788) (lf 53332287348809) (lf 53332287348809)) (node (lf 114852675792889672658288700) (lf 129751499767816) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1409359877) (lf 3391789) (lf 9932832788) (lf 1409359877)) (node (lf 1368103) (lf 864790088998453300) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702576) (lf 7822203200455068467230) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 942181) (lf 1135024762163740748) (lf 942181) (lf 942181))) (node (node (lf 6198790635083801870468) (lf 3375445) (lf 108864805060676) (lf 6198790635083801870468)) (node (lf 59927477723173) (lf 954873085252239432) (lf 59927477723173) (lf 59927477723173)) (node (lf 99135164195684672269221896) (lf 105564391079976) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1621353597059760200) (lf 1130512368053829652) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 114910844559503) (lf 3383707) (lf 8781713119864653971494) (lf 114910844559503)) (node (lf 26941189333009) (lf 92368640737296) (lf 26941189333009) (lf 26941189333009)) (node (lf 8929188018558074372242) (lf 117659287601196) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329300565) (lf 1130533261996294212) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 963853893275631750) (lf 954849988058832926) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1581225) (lf 7084324427007554584600) (lf 1581225) (lf 1581225)) (node (lf 778323) (lf 117659824472116) (lf 778323) (lf 778323)) (node (lf 1148555360443547838) (lf 8560081958509419560968) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 11074183301) (lf 3424565) (lf 130851950936086) (lf 11074183301)) (node (lf 26940786663433) (lf 1135006070465912884) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728707) (lf 954849988058726430) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 9372081014206750490710) (lf 1990891) (lf 1990891))) (node (node (lf 42334217707533) (lf 3473755) (lf 13288603718) (lf 42334217707533)) (node (lf 130304007577765) (lf 963886881576763476) (lf 130304007577765) (lf 130304007577765)) (node (lf 630859) (lf 9298167911833444024360) (lf 630859) (lf 630859)) (node (lf 16040943819) (lf 1130537656955863062) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013723795) (lf 954852740864573456) (lf 8707755023276515573828) (lf 12013723795)) (node (lf 106114751733905) (lf 95667175669776) (lf 106114751733905) (lf 106114751733905)) (node (lf 117112149942421) (lf 963865983540707374) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461493) (lf 1130534362313244752) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 84122707067016) (lf 774711505823563816) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564861) (lf 98966247473176) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 622646) (lf 1810525) (lf 1810525)) (node (lf 3416479) (lf 7674485122781442850828) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 91270471270436) (lf 11208302727)) (node (lf 15637749927) (lf 117660831105078) (lf 15637749927) (lf 15637749927)) (node (lf 5839069255) (lf 10603823134) (lf 5839069255) (lf 5839069255)) (node (lf 6778560549) (lf 1130534357481406472) (lf 6778560549) (lf 6778560549))) (node (node (lf 96216999387275) (lf 3178857) (lf 15838740588) (lf 96216999387275)) (node (lf 61026184060943) (lf 1135024766928781398) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449747527) (lf 810742496027377708) (lf 7449747527) (lf 7449747527)) (node (lf 130307833233580) (lf 16846274670) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 14295408787) (lf 810737553325326360) (lf 8707908146763358076998) (lf 14295408787)) (node (lf 29140480991253) (lf 7379562399781945344016) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151174) (lf 11677564974) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023669) (lf 1130537662727225452) (lf 2023669) (lf 2023669))) (node (node (lf 86441664369572064459407374) (lf 864785697394393132) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8389107765) (lf 9371810764144247308312) (lf 8389107765) (lf 8389107765)) (node (lf 8523620447) (lf 109964048269376) (lf 8523620447) (lf 8523620447)) (node (lf 3375377) (lf 82472901722126) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 9076590795872761413646) (lf 1138823)) (node (lf 55528894341157) (lf 1008901984982138926) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341879) (lf 7084306415907579953182) (lf 8523341879) (lf 8523341879)) (node (lf 106390194929471084095537232) (lf 7896161336625625464904) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 79791760605869319544422404) (lf 3375437) (lf 135251071254566) (lf 79791760605869319544422404)) (node (lf 11745452171) (lf 1008913531800387648) (lf 11745452171) (lf 11745452171)) (node (lf 48933166964745) (lf 8264925063722461151272) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040927463) (lf 1130512367651176462) (lf 16040927463) (lf 16040927463))) (node (node (lf 44533509398541) (lf 3277175) (lf 1062939680603734052) (lf 44533509398541)) (node (lf 131403384938639) (lf 83572547584016) (lf 131403384938639) (lf 131403384938639)) (node (lf 15034097864) (lf 7896107278036934131756) (lf 15034097864) (lf 15034097864)) (node (lf 111830139851395719213236274) (lf 1130512369932877872) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 47830836371463) (lf 774708756708950046) (lf 47830836371463) (lf 47830836371463)) (node (lf 65424633159703) (lf 6420178589958019465240) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287332377) (lf 864790089602433076) (lf 53332287332377) (lf 53332287332377)) (node (lf 1139548161054703804) (lf 9127854088) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 2483134469) (lf 3522861) (lf 135249863294996) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 98961147322420) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441222253865320496) (lf 9371729702649489375262) (lf 1441222253865320496) (lf 1441222253865320496)) (node (lf 876611) (lf 17046683724) (lf 876611) (lf 876611))) (node (node (lf 7379454317793767399558) (lf 3490133) (lf 129755526299716) (lf 7379454317793767399558)) (node (lf 90673421184014633310388236) (lf 116559171977292) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128107132035271) (lf 7896107275837910876200) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621353597059530792) (lf 1130533258775068692) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 114910844559497) (lf 3506559) (lf 891809489148756016) (lf 114910844559497)) (node (lf 35737416605713) (lf 774698304369164304) (lf 35737416605713) (lf 35737416605713)) (node (lf 64327403610181) (lf 9371954890327439704108) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724936101522781667380) (lf 138001863671876) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 13745439023113) (lf 1008895937332641822) (lf 13745439023113) (lf 13745439023113)) (node (lf 516157) (lf 94568200896536) (lf 516157) (lf 516157)) (node (lf 680011) (lf 138550545711156) (lf 680011) (lf 680011)) (node (lf 70927023841345) (lf 891787498916200456) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1006706695) (lf 3408183) (lf 7305649325995941199894) (lf 1006706695)) (node (lf 57727649128485) (lf 1144021519816441908) (lf 57727649128485) (lf 57727649128485)) (node (lf 46734412128261) (lf 1134993975837900830) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990819) (lf 137999849668635) (lf 1990819) (lf 1990819))) (node (node (lf 9731940485) (lf 3375457) (lf 13959692368) (lf 9731940485)) (node (lf 6936768500368374268044) (lf 14227767363) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128656485138570) (lf 9372080988917983051816) (lf 128656485138570) (lf 128656485138570)) (node (lf 68726792478765) (lf 11812167728) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1220629) (lf 1008895936393117712) (lf 1062957271447437380) (lf 1220629)) (node (lf 864788446912544912) (lf 7084360451406527102992) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1098999269653364932) (lf 7379562416274619760686) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69826975260727) (lf 138004547862616) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12684796045) (lf 900827139132686376) (lf 12684796045) (lf 12684796045)) (node (lf 1564851) (lf 954846689523843096) (lf 1564851) (lf 1564851)) (node (lf 6241820749) (lf 1135023662652096566) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 96766418878476) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3473729) (lf 114360215797796) (lf 13355835527)) (node (lf 128104984289445) (lf 1335350) (lf 128104984289445) (lf 128104984289445)) (node (lf 127007083520135) (lf 9371900839435329765406) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638241445) (lf 1130481581190922252) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938911371) (lf 3309929) (lf 135256305746036) (lf 96217938911371)) (node (lf 91276186993368266130636814) (lf 15033172035) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7449665551) (lf 9297969755648862617644) (lf 7449665551) (lf 7449665551)) (node (lf 1957999) (lf 16509788278) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190661) (lf 864774695835664408) (lf 114357799944272) (lf 99516071190661)) (node (lf 11363716799950764785700) (lf 9298023783451228373008) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 118211661586583) (lf 116559910174766) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 138005084897396) (lf 2056315) (lf 2056315))) (node (node (lf 122056462221454) (lf 954857684640227372) (lf 122056462221454) (lf 122056462221454)) (node (lf 12953559213) (lf 963853888912982040) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 12885524544) (lf 6376054815) (lf 6376054815)) (node (lf 3358995) (lf 90169483231246) (lf 3358995) (lf 3358995)))))) (node (node (node (node (node (lf 286725) (lf 3375385) (lf 114358739402766) (lf 286725)) (node (lf 303139) (lf 11543273516) (lf 303139) (lf 303139)) (node (lf 16980091061) (lf 116558433779736) (lf 16980091061) (lf 16980091061)) (node (lf 17114603743) (lf 116561118134336) (lf 17114603743) (lf 17114603743))) (node (node (lf 1122313) (lf 3195205) (lf 134151425392676) (lf 1122313)) (node (lf 15637815465) (lf 139646432993334) (lf 15637815465) (lf 15637815465)) (node (lf 8486466154191170060422) (lf 123155906297886) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547813) (lf 1130512367516958732) (lf 16443547813) (lf 16443547813))) (node (node (lf 783713206245908618) (lf 3309933) (lf 792723700276658212) (lf 783713206245908618)) (node (lf 97318524510351) (lf 1144037459110920259) (lf 97318524510351) (lf 97318524510351)) (node (lf 12322920488879004368910) (lf 954857684640120876) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 140203773485231) (lf 1130500274633703462) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117110136283269) (lf 963853888912908312) (lf 1071986462277091436) (lf 117110136283269)) (node (lf 134702322573461) (lf 1134986279256686608) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108007568553951382) (lf 9371909855430677545006) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2072827) (lf 91268592222216) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1335435) (lf 3162407) (lf 82473304375316) (lf 1335435)) (node (lf 95119098552453) (lf 1135002774548742190) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575583) (lf 6420241643651337650206) (lf 12953575583) (lf 12953575583)) (node (lf 12987084341976316444752) (lf 138551887888456) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 110511187370119) (lf 3539277) (lf 11811881008) (lf 110511187370119)) (node (lf 59926672416811) (lf 1135012667535679552) (lf 59926672416811) (lf 59926672416811)) (node (lf 57730333745221) (lf 864783491727278120) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911047) (lf 1130534357884059662) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389090457605750792) (lf 3391869) (lf 792724802472640550) (lf 10035389090457605750792)) (node (lf 8781505959783715618958) (lf 6641539514444890226704) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839167571) (lf 1008900880974053420) (lf 5839167571) (lf 5839167571)) (node (lf 16577880243) (lf 1130537658700693552) (lf 16577880243) (lf 16577880243))) (node (node (lf 118208171548823) (lf 89620801306654) (lf 118208171548823) (lf 118208171548823)) (node (lf 11437512784544503480342) (lf 8264852997332330070040) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12691792317210438467608) (lf 963869282075770932) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 70927023792239) (lf 738665114269679624) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 9463472261) (lf 3522863) (lf 96767089967126) (lf 9463472261)) (node (lf 8486285992611741450374) (lf 1008905283517022260) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 565315) (lf 7822230222052832739358) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 123159530176596) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 3490135) (lf 114362497499206) (lf 9597722763)) (node (lf 97318390292621) (lf 1335372) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595131529) (lf 1008898681950797864) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638012073) (lf 1130494776001740822) (lf 15638012073) (lf 15638012073))) (node (node (lf 936845489248239752) (lf 774698305241579536) (lf 1071953475720118320) (lf 936845489248239752)) (node (lf 97318524526737) (lf 9297933711458680799248) (lf 97318524526737) (lf 97318524526737)) (node (lf 102762974726248130400632900) (lf 810743595539005486) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664576213) (lf 1130534361642156102) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1261056275853262868) (lf 13087522846) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 516147) (lf 7084333434206809341976) (lf 516147) (lf 516147)) (node (lf 2056413) (lf 12885426230) (lf 2056413) (lf 2056413)) (node (lf 3195139) (lf 1071931485487562760) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617368583) (lf 3359035) (lf 8707610882799672016918) (lf 2617368583)) (node (lf 11342766245) (lf 10939367478) (lf 11342766245) (lf 11342766245)) (node (lf 117111478853765) (lf 105563719991326) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 1130494775062216712) (lf 7047258181) (lf 7047258181))) (node (node (lf 1171471) (lf 3514795) (lf 1048664) (lf 1171471)) (node (lf 8707709976289488437388) (lf 1144030862041055299) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551661581) (lf 7895990184446622285868) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 13288128539) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 83418980840614172431630340) (lf 1134996725959720976) (lf 1062957272789778500) (lf 83418980840614172431630340)) (node (lf 7717953587) (lf 9371756716550672252944) (lf 7717953587) (lf 7717953587)) (node (lf 1098999269653250196) (lf 9298023799943902789678) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17114783987) (lf 1130533264412213352) (lf 17114783987) (lf 17114783987))) (node (node (lf 14765490316) (lf 13087604776) (lf 14765490316) (lf 14765490316)) (node (lf 2056363) (lf 1143997876691976216) (lf 2056363) (lf 2056363)) (node (lf 1843421) (lf 1144031961552699446) (lf 1843421) (lf 1843421)) (node (lf 3293449) (lf 9396289548) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155659) (lf 3359007) (lf 130851414065166) (lf 155659)) (node (lf 1351843) (lf 1144008874291871788) (lf 1351843) (lf 1351843)) (node (lf 1564735) (lf 9298122867041077215256) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 9298122889031309770816) (lf 17114587295) (lf 17114587295))) (node (node (lf 22541129293829) (lf 3342661) (lf 107763280150566) (lf 22541129293829)) (node (lf 1400875) (lf 954868679756505152) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 7895981175048344272936) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986815079) (lf 1130534357749841932) (lf 7986815079) (lf 7986815079))) (node (node (lf 9346855575561) (lf 3195253) (lf 7305793448880598712356) (lf 9346855575561)) (node (lf 131403519221927) (lf 17046986878) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436448785) (lf 1144008871808253996) (lf 5436448785) (lf 5436448785)) (node (lf 131407344877742) (lf 1130531060959739942) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 30238247673875) (lf 13087473688) (lf 30238247673875) (lf 30238247673875)) (node (lf 16443154597) (lf 9371900831738748370960) (lf 16443154597) (lf 16443154597)) (node (lf 53332287348821) (lf 138550143057966) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072701) (lf 114358336749576) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7158066364012550996100) (lf 3326247) (lf 107762072190996) (lf 7158066364012550996100)) (node (lf 8412490009117514285188) (lf 98966985687092) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325151) (lf 94568603549726) (lf 17114325151) (lf 17114325151)) (node (lf 15101313232) (lf 1135023662652096588) (lf 15101313232) (lf 15101313232))) (node (node (lf 110511187435657) (lf 3457359) (lf 134152230699056) (lf 110511187435657)) (node (lf 26941055082509) (lf 1144021520621748288) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933703852041) (lf 864783492532666408) (lf 48933703852041) (lf 48933703852041)) (node (lf 15503777959) (lf 9932333076) (lf 15503777959) (lf 15503777959))) (node (node (lf 114908697059469) (lf 3506557) (lf 91268055760934) (lf 114908697059469)) (node (lf 35737416622125) (lf 86871082516496) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916691) (lf 7896161321232462676012) (lf 14295916691) (lf 14295916691)) (node (lf 68727329415253) (lf 107758045659163) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 711652314142883974) (lf 900806791725080606) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1482921) (lf 92369177608216) (lf 1482921) (lf 1482921)) (node (lf 761931) (lf 116560312827956) (lf 761931) (lf 761931)) (node (lf 115457101795695841518534718) (lf 8707610875103090622472) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10000375941) (lf 3195187) (lf 10067050518) (lf 10000375941)) (node (lf 26940786663461) (lf 12080144436) (lf 26940786663461) (lf 26940786663461)) (node (lf 1614019) (lf 864777994169139230) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 123159664394326) (lf 1990887) (lf 1990887))) (node (node (lf 13624270987) (lf 3359067) (lf 130855172161606) (lf 13624270987)) (node (lf 130303739125901) (lf 138551552344140) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044945627757707400) (lf 8265105207707556298792) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040960235) (lf 1130531059885998102) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 864770297789153296) (lf 1098975074692530224) (lf 10134659219)) (node (lf 106114751766697) (lf 783705505100316688) (lf 106114751766697) (lf 106114751766697)) (node (lf 102762974726246480931749908) (lf 864786790262161454) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443547861) (lf 138002668650576) (lf 16443547861) (lf 16443547861))) (node (node (lf 10268893333) (lf 1144003926154002462) (lf 10268893333) (lf 10268893333)) (node (lf 417835) (lf 95667712540696) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 13422362678) (lf 2056403) (lf 2056403)) (node (lf 3293443) (lf 8781713103371979554824) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4765048839) (lf 3506491) (lf 82471962738710) (lf 4765048839)) (node (lf 97318121824393) (lf 116561319460918) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670170696942895236) (lf 109961766567966) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693605) (lf 137997836812296) (lf 7315693605) (lf 7315693605))) (node (node (lf 2080497675) (lf 3260771) (lf 130857722298476) (lf 2080497675)) (node (lf 61026184060971) (lf 14362001475) (lf 61026184060971) (lf 61026184060971)) (node (lf 100344827939109294114947084) (lf 9371729710346070769708) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590573) (lf 1007704) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516071190675) (lf 711652308504789016) (lf 1062958370959065158) (lf 99516071190675)) (node (lf 16308936883) (lf 9664118800) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254295) (lf 954858784151928878) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204310323415) (lf 138004279591016) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10551960965571011592206) (lf 810742501865848876) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575917) (lf 8265006119719660945432) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 17046683702) (lf 1826911) (lf 1826911)) (node (lf 3490059) (lf 891789697939456012) (lf 3490059) (lf 3490059))))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 6494001589552452780046) (lf 1204357)) (node (lf 1351717) (lf 810743601377476654) (lf 1351717) (lf 1351717)) (node (lf 8523358271) (lf 138548666662936) (lf 8523358271) (lf 8523358271)) (node (lf 70925010329689) (lf 139650862661696) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 79790579942186610048679940) (lf 3293511) (lf 127554489745446) (lf 79790579942186610048679940)) (node (lf 11745468587) (lf 963877535526600768) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874311) (lf 7379481348182792060968) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 1130494775464869902) (lf 7449927719) (lf 7449927719))) (node (node (lf 44533509398543) (lf 3342709) (lf 8707908128071660404772) (lf 44533509398543)) (node (lf 96218744414351) (lf 1144052852273938499) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395921) (lf 9371810775139363586092) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986913395) (lf 1130538757541249062) (lf 7986913395) (lf 7986913395))) (node (node (lf 47832447000599) (lf 1143997876692082712) (lf 47832447000599) (lf 47832447000599)) (node (lf 30239992635415) (lf 138548129792016) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348761) (lf 98961147215924) (lf 53332287348761) (lf 53332287348761)) (node (lf 114852675792889672121417788) (lf 130851011411976) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 2483101701) (lf 3440941) (lf 127553281785876) (lf 2483101701)) (node (lf 30239724216359) (lf 878307492533633076) (lf 30239724216359) (lf 30239724216359)) (node (lf 11806492703664705601584) (lf 8264925058224903012382) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 827459) (lf 15033172044) (lf 827459) (lf 827459))) (node (node (lf 7379382255801213173892) (lf 3391829) (lf 114362363281476) (lf 7379382255801213173892)) (node (lf 59926403915789) (lf 13422362691) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614661) (lf 9371810772940340330536) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621353597059760168) (lf 1130517865612050452) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 97316510998665) (lf 3408255) (lf 1071947979370119206) (lf 97316510998665)) (node (lf 35737416622097) (lf 9371702673355143708688) (lf 35737416622097) (lf 35737416622097)) (node (lf 1744981) (lf 9298122878036193493036) (lf 1744981) (lf 1744981)) (node (lf 68727329300533) (lf 1130534361507938372) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 963857191877664902) (lf 963859941058854942) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1581209) (lf 774702703892070424) (lf 1581209) (lf 1581209)) (node (lf 778315) (lf 9298122882434240004148) (lf 778315) (lf 778315)) (node (lf 1148555359906676926) (lf 792708309798223880) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 13221666949) (lf 3473717) (lf 135249997512726) (lf 13221666949)) (node (lf 57727649128487) (lf 1135014320561684532) (lf 57727649128487) (lf 57727649128487)) (node (lf 1613893) (lf 963857187447685150) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 138553498501216) (lf 1925315) (lf 1925315))) (node (node (lf 81000834017446539126980612) (lf 3490139) (lf 13959364688) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 1008922875703066708) (lf 103915728511117) (lf 103915728511117)) (node (lf 7181279307) (lf 9371954888128416448552) (lf 7181279307) (lf 7181279307)) (node (lf 16040943787) (lf 11006148635) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161207443) (lf 954842291477438480) (lf 8781541999571487998020) (lf 14161207443)) (node (lf 7084346957107568115856) (lf 9297942718657935556624) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 134705007206597) (lf 11677384750) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664330421) (lf 1130537660848177232) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 253979) (lf 864783491928686632) (lf 253979) (lf 253979)) (node (lf 1548467) (lf 9297969744653746339864) (lf 1548467) (lf 1548467)) (node (lf 6510321749) (lf 138546787221558) (lf 6510321749) (lf 6510321749)) (node (lf 3449251) (lf 639588121490604044) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 96768029491236) (lf 13355786375)) (node (lf 128104447402121) (lf 123156241842230) (lf 128104447402121) (lf 128104447402121)) (node (lf 98531217821732469624815622) (lf 1134993975838081054) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 1130537656016338952) (lf 15906709733) (lf 15906709733))) (node (node (lf 87420906365063) (lf 3211625) (lf 134156391448686) (lf 87420906365063)) (node (lf 25841409253391) (lf 1144031961552699459) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436399631) (lf 7822230229749414133804) (lf 5436399631) (lf 5436399631)) (node (lf 138554371817644) (lf 16375513115) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 10268876933) (lf 89620398653464) (lf 8781713137456840015942) (lf 10268876933)) (node (lf 64324987412517) (lf 864770298393133072) (lf 64324987412517) (lf 64324987412517)) (node (lf 103366625961301253300994070) (lf 1135002771931103278) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2023657) (lf 1130537662861443182) (lf 2023657) (lf 2023657))) (node (node (lf 105014031999119) (lf 864785690951942188) (lf 105014031999119) (lf 105014031999119)) (node (lf 8389107757) (lf 7822320290746845429784) (lf 8389107757) (lf 8389107757)) (node (lf 6510338079) (lf 954868679756578880) (lf 6510338079) (lf 6510338079)) (node (lf 3457297) (lf 6493929531958414721038) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 891790797451083790) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 1008901980485607470) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228243487) (lf 7379454321087469649950) (lf 4228243487) (lf 4228243487)) (node (lf 12986944728738600517712) (lf 116561655005256) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 79791760605869320014209030) (lf 3391821) (lf 11141120038) (lf 79791760605869320014209030)) (node (lf 15772016811) (lf 12886237248) (lf 15772016811) (lf 15772016811)) (node (lf 57729259986953) (lf 95668786282536) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 137998239465486) (lf 16577798375) (lf 16577798375))) (node (node (lf 44533509398537) (lf 3449251) (lf 1071946879858491428) (lf 44533509398537)) (node (lf 7010555477762724118670) (lf 9371630615761105649680) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027391120) (lf 109962706092076) (lf 14027391120) (lf 14027391120)) (node (lf 16577896691) (lf 138000521166896) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832447049751) (lf 774706001822973982) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437260579116744491030) (lf 6641539518842936737816) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 48933972287513) (lf 105565196386356) (lf 48933972287513) (lf 48933972287513)) (node (lf 1139548161054572732) (lf 6125057697579801018376) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4630618117) (lf 3359023) (lf 9933160468) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 954862087988478004) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441222253865304112) (lf 810734797969588254) (lf 1441222253865304112) (lf 1441222253865304112)) (node (lf 942147) (lf 1144052852273938508) (lf 942147) (lf 942147))) (node (node (lf 7379454317793767399556) (lf 3359063) (lf 130855037943876) (lf 7379454317793767399556)) (node (lf 90673421238059478307651596) (lf 116553870311491) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912455614601) (lf 109962437656616) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621353596925313064) (lf 1130534358286712852) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 792713258540826760) (lf 3539327) (lf 891809491833110576) (lf 792713258540826760)) (node (lf 35737416572945) (lf 7084324422609508073488) (lf 35737416572945) (lf 35737416572945)) (node (lf 48933972254741) (lf 138550008840236) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724904574675183108148) (lf 1130517868967493702) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 48929945346069) (lf 1008893184392585246) (lf 48929945346069) (lf 48929945346069)) (node (lf 499763) (lf 9297933715856727310360) (lf 499763) (lf 499763)) (node (lf 104576584825608356753915930) (lf 139650057355316) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70927023611969) (lf 8707754990291166740488) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1543577607) (lf 3424567) (lf 738672808166719510) (lf 1543577607)) (node (lf 57727112224777) (lf 105564055535670) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115943860034904130) (lf 1144001175226859550) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1597603) (lf 1130480481410842632) (lf 1597603) (lf 1597603))) (node (node (lf 95117487743109) (lf 3408225) (lf 15570108504) (lf 95117487743109)) (node (lf 8707709976289488486564) (lf 14228676692) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388921925) (lf 783720896786710572) (lf 44535388921925) (lf 44535388921925)) (node (lf 59930564993069) (lf 16845766704) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 46732801122323) (lf 1008885487811190800) (lf 1071964470836396100) (lf 46732801122323)) (node (lf 864788446912512144) (lf 810727102864588816) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 990909030104334484) (lf 864786791067549742) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 69826975162423) (lf 138004682096728) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 14832279693) (lf 107213658619944) (lf 14832279693) (lf 14832279693)) (node (lf 1564843) (lf 963853888912801816) (lf 1564843) (lf 1564843)) (node (lf 8389369941) (lf 1144030862041055286) (lf 8389369941) (lf 8389369941)) (node (lf 3383707) (lf 107761535320076) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208417415) (lf 3506497) (lf 11006574628) (lf 11208417415)) (node (lf 11342749833) (lf 1597494) (lf 11342749833) (lf 11342749833)) (node (lf 127008023044231) (lf 8265105202209998159902) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443613413) (lf 1130484879725854732) (lf 16443613413) (lf 16443613413))) (node (node (lf 96217938911367) (lf 3342697) (lf 16509829238) (lf 96217938911367)) (node (lf 91277957943850287122169894) (lf 15033983072) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322920488879407054918) (lf 9371756731943835041836) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 8523735147) (lf 16846340214) (lf 8523735147) (lf 8523735147))) (node (node (lf 117110136316053) (lf 878307490654584856) (lf 8707908152260916215888) (lf 117110136316053)) (node (lf 11363716799950764785684) (lf 9371810759746200797200) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 122609976533143) (lf 9298113871936450363438) (lf 122609976533143) (lf 122609976533143)) (node (lf 1024123) (lf 81372987424776) (lf 1024123) (lf 1024123))) (node (node (lf 122058542669974) (lf 1008900885470511148) (lf 122058542669974) (lf 122058542669974)) (node (lf 1581245) (lf 10201169944) (lf 1581245) (lf 1581245)) (node (lf 1040479) (lf 1135012667535753280) (lf 1040479) (lf 1040479)) (node (lf 3391763) (lf 91268994875406) (lf 3391763) (lf 3391763)))))) (node (node (node (node (node (lf 548869) (lf 3424537) (lf 9530179598) (lf 548869)) (node (lf 319523) (lf 13087637548) (lf 319523) (lf 319523)) (node (lf 1548461) (lf 9371900836136794882072) (lf 1548461) (lf 1548461)) (node (lf 15101321375) (lf 9371900858127027437632) (lf 15101321375) (lf 15101321375))) (node (node (lf 13745036271623) (lf 3227973) (lf 135250937036836) (lf 13745036271623)) (node (lf 128104984289417) (lf 139651063988278) (lf 128104984289417) (lf 128104984289417)) (node (lf 1035945575395639430) (lf 138549069316126) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369543845) (lf 137998105247756) (lf 15369543845) (lf 15369543845))) (node (node (lf 783713206245908614) (lf 3285391) (lf 8560081973902582349860) (lf 783713206245908614)) (node (lf 131403519221931) (lf 16912769148) (lf 131403519221931) (lf 131403519221931)) (node (lf 1712209) (lf 963864884029079596) (lf 1712209) (lf 1712209)) (node (lf 140203773452463) (lf 1130511269750145062) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7822230218758660702340) (lf 1008895936929988632) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12685058213) (lf 1143993478645645328) (lf 12685058213) (lf 12685058213)) (node (lf 1108003719927611542) (lf 123156980039726) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2089211) (lf 96766150443016) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597579) (lf 3211559) (lf 8707538824106122330132) (lf 1597579)) (node (lf 99517413499013) (lf 1135002771931029550) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114341567) (lf 6641602572536254922782) (lf 17114341567) (lf 17114341567)) (node (lf 123709958095056) (lf 139651399532616) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 84122371432581) (lf 3359055) (lf 127555160834096) (lf 84122371432581)) (node (lf 24741897609229) (lf 1135014321366990912) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166948361) (lf 963862685005824040) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911015) (lf 1130537656418992142) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389090457605734408) (lf 3416479) (lf 891803991590617126) (lf 10035389090457605734408)) (node (lf 8781505959233624260750) (lf 711647909585862672) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7718215763) (lf 11543347244) (lf 7718215763) (lf 7718215763)) (node (lf 16309182643) (lf 96765613572123) (lf 16309182643) (lf 16309182643))) (node (node (lf 118207768879239) (lf 86865915330590) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953493673) (lf 86871619387416) (lf 12953493673) (lf 12953493673)) (node (lf 12691792317210304249880) (lf 12080218164) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 115457138711704186634747998) (lf 6494001586253917896712) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 10000343173) (lf 3178801) (lf 107762206408726) (lf 10000343173)) (node (lf 1035920284480454790) (lf 1008905279020490804) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 581699) (lf 98966650126366) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 138552693194836) (lf 1876163) (lf 1876163))) (node (node (lf 11476770955) (lf 3539287) (lf 13288276038) (lf 11476770955)) (node (lf 130304007577771) (lf 622659) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035209) (lf 11274911784) (lf 128107132035209) (lf 128107132035209)) (node (lf 1049465172316979368) (lf 1130500273559961622) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1204243) (lf 810737552788455440) (lf 96765613899824) (lf 1204243)) (node (lf 106114751783081) (lf 9371720687753653223440) (lf 106114751783081) (lf 106114751783081)) (node (lf 102762089264516544363790356) (lf 98967723868206) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980549861) (lf 1130537660177088582) (lf 16980549861) (lf 16980549861))) (node (node (lf 1261056275853262856) (lf 1134996726899245086) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 516139) (lf 783709903146827800) (lf 516139) (lf 516139)) (node (lf 1827027) (lf 1135012667535654966) (lf 1827027) (lf 1827027)) (node (lf 3219847) (lf 74775381344264) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764852231) (lf 3391803) (lf 747680010105831446) (lf 4764852231)) (node (lf 92919941079177) (lf 5100822582) (lf 92919941079177) (lf 92919941079177)) (node (lf 1026937276696404162) (lf 9298023791147809767454) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047258149) (lf 1130500272620437512) (lf 7047258149) (lf 7047258149))) (node (node (lf 25840603766799) (lf 3539297) (lf 134155988795496) (lf 25840603766799)) (node (lf 1433647) (lf 1144030866671910996) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 8264925065921484406828) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429788191944845590604) (lf 16845946950) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10182981059645083369476) (lf 1134986279256612880) (lf 936857580050448454) (lf 10182981059645083369476)) (node (lf 7717969971) (lf 864770297587744784) (lf 7717969971) (lf 7717969971)) (node (lf 1761367) (lf 9371810776238875213870) (lf 1761367) (lf 1761367)) (node (lf 17114783975) (lf 1130534363923857512) (lf 17114783975) (lf 17114783975))) (node (node (lf 120958896734348) (lf 1144021519011135528) (lf 120958896734348) (lf 120958896734348)) (node (lf 1126004373065187498) (lf 864774696439644184) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 16980353237) (lf 15033172022) (lf 16980353237) (lf 16980353237)) (node (lf 3326217) (lf 738667310608580620) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408159) (lf 135249460641806) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 1144008871808360492) (lf 1368227) (lf 1368227)) (node (lf 4362592311) (lf 9371909843336049639448) (lf 4362592311) (lf 4362592311)) (node (lf 1144037465621446814) (lf 123158187999296) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 22541666230281) (lf 3162439) (lf 108862791794726) (lf 22541666230281)) (node (lf 3154485291) (lf 954870336271843392) (lf 3154485291) (lf 3154485291)) (node (lf 57729259987013) (lf 8264916056523206393896) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 1130537656284774412) (lf 7047274567) (lf 7047274567))) (node (node (lf 26939175854093) (lf 3228021) (lf 891802892078989348) (lf 26939175854093)) (node (lf 105015240155279) (lf 17046683715) (lf 105015240155279) (lf 105015240155279)) (node (lf 6510223433) (lf 7896071249239915102252) (lf 6510223433) (lf 6510223433)) (node (lf 139654017663150) (lf 1130533259983028262) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 17044108140551) (lf 1134996726496591896) (lf 17044108140551) (lf 17044108140551)) (node (lf 16443154581) (lf 117657408552976) (lf 16443154581) (lf 16443154581)) (node (lf 48934106603593) (lf 139649654702126) (lf 48934106603593) (lf 48934106603593)) (node (lf 70926889558125) (lf 9127526408) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1089541) (lf 3457321) (lf 108861583835156) (lf 1089541)) (node (lf 8412526037914533249156) (lf 98960543236148) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1144019871287591070) (lf 9371720695450234617886) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15101296848) (lf 1144030862041055308) (lf 15101296848) (lf 15101296848))) (node (node (lf 110512261177481) (lf 3539279) (lf 135251742343216) (lf 110512261177481)) (node (lf 59926672416805) (lf 109956263641155) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874249) (lf 7896071247040891846696) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 1130494775867523092) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 97316511015049) (lf 3539325) (lf 8707908129171172032550) (lf 97316511015049)) (node (lf 26941189365777) (lf 9371657637358869921808) (lf 26941189365777) (lf 26941189365777)) (node (lf 16309215443) (lf 116559775957036) (lf 16309215443) (lf 16309215443)) (node (lf 68727329415221) (lf 138001863344196) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7895918115861830975622) (lf 86866519416862) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1482905) (lf 6420241640352802766872) (lf 1482905) (lf 1482905)) (node (lf 1007709) (lf 9298113875234985246772) (lf 1007709) (lf 1007709)) (node (lf 1148555360443678942) (lf 747672313524437000) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 11074117765) (lf 3375413) (lf 127553416003606) (lf 11074117765)) (node (lf 22542605918217) (lf 13087703092) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630403) (lf 900806791724974110) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 138552827412566) (lf 1892547) (lf 1892547))) (node (node (lf 909820592747806859) (lf 3391835) (lf 134153707094086) (lf 909820592747806859)) (node (lf 103915728511141) (lf 139646433067075) (lf 103915728511141) (lf 103915728511141)) (node (lf 1044949476249747592) (lf 117659019165736) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726091) (lf 1130533258909286422) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 878307490117713936) (lf 1107982273947287600) (lf 12013707411)) (node (lf 97318390276241) (lf 7822203192758487072784) (lf 97318390276241) (lf 97318390276241)) (node (lf 102762974726248130400518164) (lf 95662612332590) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443416757) (lf 1130531063778312272) (lf 16443416757) (lf 16443416757))) (node (node (lf 10268893321) (lf 1144001175226966046) (lf 10268893321) (lf 10268893321)) (node (lf 417819) (lf 9297942723055982067736) (lf 417819) (lf 417819)) (node (lf 2056395) (lf 116553870311478) (lf 2056395) (lf 2056395)) (node (lf 3326211) (lf 1062924287440945160) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9597689991) (lf 3522875) (lf 8707908120375079010326) (lf 9597689991)) (node (lf 128104984289447) (lf 117658683621430) (lf 128104984289447) (lf 128104984289447)) (node (lf 1026937276495052932) (lf 954849988058906654) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852564549) (lf 1130531058946473992) (lf 7852564549) (lf 7852564549))) (node (node (lf 3154370575) (lf 3309923) (lf 134156257230956) (lf 3154370575)) (node (lf 26941189316623) (lf 14362894422) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939107644646129676) (lf 810742494550982700) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 138554371817700) (lf 2056280) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 117108257235091) (lf 774708756306296856) (lf 1071965570348023878) (lf 117108257235091)) (node (lf 1089970077883973778) (lf 1134986279256506384) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 65426781003799) (lf 963865983540887598) (lf 65426781003799) (lf 65426781003799)) (node (lf 1144050111280365782) (lf 1071986461069115419) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 10551960982613777399830) (lf 810742495423397932) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389140541) (lf 105563317338136) (lf 8389140541) (lf 8389140541)) (node (lf 6510338135) (lf 1144052852273938486) (lf 6510338135) (lf 6510338135)) (node (lf 3195149) (lf 8781587004781436207116) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335429) (lf 3522847) (lf 8707655914397899292686) (lf 1335429)) (node (lf 29140078370853) (lf 95668450803758) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228309039) (lf 139648178307096) (lf 4228309039) (lf 4228309039)) (node (lf 70925010313305) (lf 9372081002112122585152) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 79791760533807327459983364) (lf 3342663) (lf 129753513033766) (lf 79791760533807327459983364)) (node (lf 11611234443) (lf 1008911880586788928) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453641) (lf 7822203205952626606120) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 1130500273023090702) (lf 7986798663) (lf 7986798663))) (node (node (lf 26939175837705) (lf 3211639) (lf 1044925282094219300) (lf 26939175837705)) (node (lf 131403384971407) (lf 1144052856904466556) (lf 131403384971407) (lf 131403384971407)) (node (lf 12396644407632368042000) (lf 900814488574951468) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7852679219) (lf 91268055351323) (lf 7852679219) (lf 7852679219))) (node (node (lf 30238650327059) (lf 1144021517937393688) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424633258007) (lf 139647641436176) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106505241) (lf 12080037940) (lf 48934106505241) (lf 48934106505241)) (node (lf 114852565098911132447113276) (lf 134149546344456) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630585349) (lf 3457325) (lf 129752305074196) (lf 4630585349)) (node (lf 56628540203047) (lf 900818886352986164) (lf 56628540203047) (lf 56628540203047)) (node (lf 1441222253865320508) (lf 95668115193886) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 843843) (lf 1135030259721961548) (lf 843843) (lf 843843))) (node (node (lf 7379454313395251101828) (lf 3424597) (lf 13154058308) (lf 7379454313395251101828)) (node (lf 90671650296583557193433100) (lf 13423370312) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128106595147973) (lf 900812289551695912) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282128667113555558440) (lf 137998642118676) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 114908697043081) (lf 3441023) (lf 1098969577134391334) (lf 114908697043081)) (node (lf 35737416605737) (lf 6420241635954756255760) (lf 35737416605737) (lf 35737416605737)) (node (lf 64327135158341) (lf 123156845821996) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329169461) (lf 1130537660042870852) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 963857191810515078) (lf 963857187447791646) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1384601) (lf 7822194189957278826520) (lf 1384601) (lf 1384601)) (node (lf 1007711) (lf 9371909858729212428340) (lf 1007711) (lf 1007711)) (node (lf 9408965512754617893054) (lf 882780299661443080) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221798021) (lf 3506485) (lf 10067378198) (lf 13221798021)) (node (lf 57727112241161) (lf 1144013272338382900) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734412161093) (lf 1008893184392478750) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 139653010145376) (lf 1925283) (lf 1925283))) (node (node (lf 9731940491) (lf 3539291) (lf 129756331606096) (lf 9731940491)) (node (lf 130304007577741) (lf 1008922871206674499) (lf 130304007577741) (lf 130304007577741)) (node (lf 5167996939) (lf 138549740404776) (lf 5167996939) (lf 5167996939)) (node (lf 1941613) (lf 16845684774) (lf 1941613) (lf 1941613))) (node (node (lf 14161436819) (lf 963859940119330832) (lf 936856480538820676) (lf 14161436819)) (node (lf 864788446912544936) (lf 9371729694952907980816) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 121510330671253) (lf 1135002771930923054) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298262528114529304756) (lf 138004279394392) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 221203) (lf 900812295390167080) (lf 221203) (lf 221203)) (node (lf 1548459) (lf 864774695634255896) (lf 1548459) (lf 1548459)) (node (lf 6510321741) (lf 139646433067062) (lf 6510321741) (lf 6510321741)) (node (lf 3482023) (lf 9076473701182937939980) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10134610055) (lf 3408193) (lf 107763145932836) (lf 10134610055)) (node (lf 11879653541) (lf 123151745310774) (lf 11879653541) (lf 11879653541)) (node (lf 127008023060679) (lf 1144001175227039774) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 1130538755527983112) (lf 16443580645) (lf 16443580645))) (node (node (lf 96216999387271) (lf 3228009) (lf 135255903092846) (lf 96216999387271)) (node (lf 61027123585063) (lf 1144031966183538774) (lf 61027123585063) (lf 61027123585063)) (node (lf 7449747471) (lf 7896017206044386557996) (lf 7449747471) (lf 7449747471)) (node (lf 1135037413930598572) (lf 16846323828) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12147957909) (lf 83567380447256) (lf 9076870049835984470086) (lf 12147957909)) (node (lf 64324987297813) (lf 7822284257551779889168) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151126) (lf 1144009971320061998) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007273) (lf 1130538762373087342) (lf 2007273) (lf 2007273))) (node (node (lf 122606218043535) (lf 94563100811308) (lf 122606218043535) (lf 122606218043535)) (node (lf 11658900736126696718380) (lf 109961363914776) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 778327) (lf 963875879145537600) (lf 778327) (lf 778327)) (node (lf 3490065) (lf 7674521152677973508110) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1335431) (lf 3260709) (lf 8707800029585975410702) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 11677319203) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341871) (lf 756691603917439006) (lf 8523341871) (lf 8523341871)) (node (lf 12987084341976450695256) (lf 9298113886230101524552) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 79791760605869320014209028) (lf 3440973) (lf 107763951239216) (lf 79791760605869320014209028)) (node (lf 8633859947400709554314) (lf 12885450816) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852101) (lf 7379508369780556333096) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257863) (lf 1130531059349127182) (lf 15638257863) (lf 15638257863))) (node (node (lf 10035244958226898321416) (lf 3187075) (lf 1098968477622763556) (lf 10035244958226898321416)) (node (lf 8781505959783715651750) (lf 6198817656675055681552) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15034097808) (lf 9298059827641410191404) (lf 15034097808) (lf 15034097808)) (node (lf 16443662547) (lf 1130531061630828592) (lf 16443662547) (lf 16443662547))) (node (node (lf 87421443301523) (lf 783715955963707422) (lf 87421443301523) (lf 87421443301523)) (node (lf 11437512784544503578662) (lf 711652307632373784) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287234073) (lf 9298023803242437673012) (lf 53332287234073) (lf 53332287234073)) (node (lf 1139548160517701820) (lf 6493992579054663139336) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 2483200005) (lf 3408175) (lf 792714906867990548) (lf 2483200005)) (node (lf 96218610196615) (lf 954870335466537012) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953575601) (lf 7084360459103108497438) (lf 12953575601) (lf 12953575601)) (node (lf 106994141370981130044981282) (lf 117661971955796) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1138699) (lf 3408215) (lf 134153572876356) (lf 1138699)) (node (lf 90673421238057828838834188) (lf 116561319460940) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128106595147913) (lf 9298059825442386935848) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257865) (lf 1130537656821645332) (lf 15638257865) (lf 15638257865))) (node (node (lf 936828446616682632) (lf 3178881) (lf 936845485422542896) (lf 936828446616682632)) (node (lf 11215841098488869093392) (lf 774698305845559312) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 64327403610133) (lf 139649520484396) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724936101521842143284) (lf 138001997561926) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 48929945346057) (lf 1008913529518686238) (lf 48929945346057) (lf 48929945346057)) (node (lf 499755) (lf 9371720692151699734552) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 9372080995515052818484) (lf 1827037) (lf 1827037)) (node (lf 70926889394241) (lf 8707800026287440527368) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 2617319431) (lf 3473719) (lf 8707601875600417259542) (lf 2617319431)) (node (lf 57727649128457) (lf 105557613084726) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926681079912863791333380) (lf 864777994974527518) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 1130481580922486792) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11611021453) (lf 3440993) (lf 15838576728) (lf 11611021453)) (node (lf 8707655931444491223180) (lf 1135023665269669972) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928820162629) (lf 7084333445201925619756) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792429645) (lf 13153894427) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 29138736029701) (lf 10939924496) (lf 1107993268392230980) (lf 29138736029701)) (node (lf 864788446778294416) (lf 7822230214356251344912) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1098999269653364884) (lf 7822284274044454305838) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826975031351) (lf 138005084799064) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12617678988) (lf 954870334661230632) (lf 12617678988) (lf 12617678988)) (node (lf 2056383) (lf 1008889885857595416) (lf 2056383) (lf 2056383)) (node (lf 8389369933) (lf 1008923970718318646) (lf 8389369933) (lf 8389369933)) (node (lf 3178761) (lf 114358605185036) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355901063) (lf 3522881) (lf 127554355527716) (lf 13355901063)) (node (lf 15637749925) (lf 138549404860470) (lf 15637749925) (lf 15637749925)) (node (lf 1035945575462789314) (lf 117658348077086) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676933) (lf 1130494775330652172) (lf 15906676933) (lf 15906676933))) (node (node (lf 6420178585566483398790) (lf 3506539) (lf 6494001601647080685604) (lf 6420178585566483398790)) (node (lf 91277957943850287122169870) (lf 1135030262339436640) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12322848423588385046542) (lf 864785690750533676) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 69826438324271) (lf 1048603) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12147925125) (lf 89620398833688) (lf 8781713142954398154832) (lf 12147925125)) (node (lf 11363716799950764670996) (lf 109960827043856) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 135804116066455) (lf 9371900848231422787630) (lf 135804116066455) (lf 135804116066455)) (node (lf 1040507) (lf 82472499068936) (lf 1040507) (lf 1040507))) (node (node (lf 122058542669966) (lf 1008900880973979692) (lf 122058542669966) (lf 122058542669966)) (node (lf 16980123837) (lf 1134990677303197720) (lf 16980123837) (lf 16980123837)) (node (lf 778271) (lf 1144019866924712000) (lf 778271) (lf 778271)) (node (lf 3195157) (lf 96766553096206) (lf 3195157) (lf 3195157)))))))
set_option maxRecDepth 524288 in
private def p39425 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf44440886ea53b182c2c0529b874224dc42ec91d10b94a66226868308de17a42ac81e2a52f17a40f1529588461c2a949c6070c4d4a46448890d92422432947c0c502014a36108829700594a2e00f865ea513111c03684749223241c4885287841e1a9c32f52858e221f7a941c0991037206c940c9210fc149fe47b884b9232212a93ec6b724f708ec48fc71111e5211e48f8846a4f3223c48f87dea4ef00740118100a4eb0a5418e52738a8a49c649488b7923a22da937c04b08d91c8e32f87890e461742492c41108691f4e49287d324db237430f526b87de1e4222fc44508bd49a648f888ea4cf499c9349095049a41fa934c25b04aa41ca933d075214e09448455265840a08723c8c77d0f211c7e3c4871ea4c7111433284a108bd49863f8881ca4bf1c3414a83e68e3f1c7c2e8525d8cca129435c525b89a6175c27452598c1a10b43da52578a2a048a924d2490c3d49560ea8419032207ba929c1d5083a03bc0f8525188221f2a3a8c7510e8a197a927c3f50dca1e52926c3ef0bb217bc925c621249310e4923c8e311ca21f23cfc787084e18143d986a307fe178c3cf86cd2475490e302924289e30a541a1832289d713ac2d684f0a48b1e142f387490f41490e3c384270f6949062bb923f8faa204291ece0f1cae1eec72a523b8f0a1e743cf871d0cfa197a05ec20d00921a141c6827d045d02ee05e8011017548e603880ba8f8f015423447c5801e1f1c3e252378da6136a91ac0c901c5121e03f8486a46718843d592259262236a865c8df100f24744034487889e15fc3548486a11f10ac00550438cf2119a801c20f04e6091a800c66704391556107826b048d15462a885550ba109be10786a104de0912465c68b0d75208e02a81868f970fbc21c47b7923e23ca045c7cb1196168a043c14d0365002e3c387b68013045c02e805f00b60164004800b1fe6410c822830b23f5002608b80890116017c030805b00b2002400090032142423c185820f04920904320864b0d121a8413190c920f2199c35c88f50f8e206c10e82a1056a1bcc865400b822e046404480870116042c02f805b00b2113c91990911ffa422c41181030026002c84684b5243e1904235400b80b2424c9119095089e042c00590990d4a121c2bf92250d1a426a411d23300be0464848805b1ffa424c08b908b0112021c045810b062642640059001096a1472005c05924464254345844f0216489424386410c961aa484d800b09ca208c84b907305a61bca912c059244642543328567244948ce08b811900b601648fd923321460c2c802523380b247ec356811700be016c9199001096a487a919c059041e1ab412391fb0112022c02d9233061a0c2c1378263201a40244118ffaa4671ab422781170112021c045810b00b601647ff831b2446121c85590a70ace199434590a5244b489435c5231889a083402b802ca45f12dc910522da45a1ae23ffc9210ffd48b691388f4a4571a1c02b846aa453236444552279242206a912c8f90f96147c46586110b49488e25d92218d3e487a5fac53d17e947ce0298391030d208e3458665001200048f986b901a6200e47e821d0fa31f4441143098fa2200a181c30906060f9a462c90711952036462880c8903113c240521f889e120a909c44f242548763dc8d3ca40f481c406521b8df60c8a90cc4ff23431f5c40948ada34222b290bc6cd0e11002e346800aa003400484f830b211948563c382490d4e1aac3db52138d5a120a908c6ab048d483e1078248a41b05340d6520b8bca4622904c4070875481e49988daa40b06040b9802c887717a421d52038d5248062278486a3ff47ac31051fd889e1ab424351fb841e1ab412451f987fa110a8fbc8870fe324643f851f587fe110a8f9c68b0015229e49988a69003241c40049039232240a8f8c7850f3d47be4908884a3db1ab412348bd920624644434833926622f23ebc7d711591f7649388328a071f744538502a3d7466446e51e9917a231649989229183239446247d58faa23028f3c8c511ca21828f2c85d123a22aa8f1c3fd03c9478644588d91041477e36284d09193221449088c8a3b317ac8ec47b18f0e1ec2005c00b0002199422f91dd8d72476e442892111e9476620581e4a3af1b3437851d590a6247449451d38d461c228e8c295063d473e32686530e11473632086430e11472e4988922877b0ef41d051c987c20c9a8e3c21104260f9a8e2c29505c1470e20791a6a38346bc21b51bf8fae1fd409147f7a35e10d23ecc7d90fed46f6111840105b546ee07e81fe82ab05540fe51b986fa46de43b8851924e21428dac45108a617428d9c5250aed46c614a840107cd46be8cc8876a35b100c0bb81e2a35707940f08403030d46a617f83cd0741469e1b183a0a34b0a141ae51a38d0611b2474c8190e23247c412470f8e1e192c388410781ce3ffa082c1050036041a43fc4350fb71f6c43f48458fb621123e1c7c311d218fa8cfd19f0f5546864848938a33f24e4420c909108120f6499883ca33b0534016519b8a52157a8ccc9271249465e43a9195926620328c9c93b102b239440a4931926624c28c8c40105b9463e31f88f3123e23a28c6c439231724c44998874a313101c0f2443d8be2188221dc17903c50eee21e83bb087518960ea85f5082607ba311c6250b52188a8c3c40f0875) (ReplayFast.packedGroup 6 0x7c60ea81f08f2f1df43cb4221840a088210fc205043d1176222845c88c7111423141f383aa07ca0f7c1d503dd07b60ea81ec8473081c11c4475888e11d211dc2070475234621491ba8f5b1dfc3d647a98efe1ea23d3c77f0f4d1e4e3be87928f2b1df43ca47ab8efe1eaa440c4a526ad218e4408862902f220440b480b9102202a3fcc8810ff1219e47288668fd723943f548bb91ca238a451c8e5117521ce47288a29013239440447cf90e61f3a3f3c8730fcd1f3646c87cc912b236444a47c992121f22450c909114122664848898905f242441747f592121fd2429c91d10a52136493884c8fdb249c3f647e9924e1fa244ec927113921a64998868829724cc0a540c39266030a42cc93310b10fde48383f6919f241c48d48b1923222c21b4c92106d11fbe49087ee8e37242c38d46cb91fe1b2a31fc8f10c7d2336477863e90e323b431f45bd91ae16f2436c8d10b7921ae46985bc90d323342de486791aa16f2426c8cf0b790fde43883f687a321b41e847fd90d20f423fdc86b07a11fb643383d086d321341b4414b8ff6052a3f4c7fd0295030e3f480c28fd71fb406147c98fd6030a007c7c9001d1f363e6800e8f9f1f3c00753698d4a11fa9b3c5e525254bc603692f0a5ff126c97f52c9889e4b22124c20f04914ace10692b2843b19b410e523788a248da929c5ff24a51f1e22687c6a087113482147298f121ca214fc211053d1ebe3c387ae8f671e1c3d947b58f0e1ed2122c20f0489090e107824289b7114426d4231841a08c2117c20d045d08ae106822a845b08341164241841e0902234c44d08d111be226846e8f3b1e143ce479b8f0a1e6a3ccc7850f311216227848486df084c1b7453388a614ca114c20d04511e863c287a088d711342354467889a119a908c07d242115fe354857ea00701f480142c784220b1a137c07904dd49663c39258a3f702048fd522b889a48aa9b2c5350b4d4d8e10781b101f209029b0c5290b0148e6136812f24714d7e0cf802ca6bb03c40165341894a4d02973c14d25cd0b96039820f04da0c2c12242df85be0f5c172535b8972487a464d26f1192169a9acc283025e02ca96bc4a525ad4d5e02092d6a4fb095493e535580ea4d4e352921e911f1b3437747b78d1e223c3db92b6a6a319fc984534f84e201cc123c20f0d4e091a9a6c371030d4d2e46e861ca69301cc1389210905b21cc416527b8b821602447c447111e11d42b381b29197095410388cb05e249ea96fc2550d7549f610382f124f9222e96f888aa68f06cc0118102a68b198c35953438c12423a9a0c04124ba476c96b52338be648ca99fc91f0d714cf610786ab048548461079210a677237445ac92711694ce61b88164a5af111433292d6a66f09ac8f6533180be1ae49929332a3fb111c9984557810247f22a9c5570aa511862228460847b081c11e42c78da20b1a99ac10d013118be03e820f0c5d4cce01981c101354cc62b58474a5b7081c96d532f81921742996c66526571a2c35b5329822e0262993c663256d4aae3f392ab0d6d4c9695587e6a647221404d531983a24c622bfc44f00fe15fc24244838d3e113c03a8482a6431a6c363531f850e1b1a480c92112014c76158866b09ca4c1a412c825067d4c6e0118108a633011c05c53178c0a18aa432c93310ca0f4298ac53d00820592977c20704a64bba989c675013d4c46329870ca61f113c34f84bf090547b610791ec8acb072c05c45618ac217042b2446d889a11b2986c5e903c1211e321870c904b211c412530b87ae0c72984c44d00a211aa983c6c90dd109be185826ea60b0b9c0815303888e0e6c96a92f125cb4b9444a42c7860a0b1c065829ea6031d9432f52ff80c24bb297ec4b70d8d23ae49088eb0c7d4bee1078246a5f303140958102813f1b34379409d813a000404f52f7888a00dc23052f58d9a1c32043c1cd010d4a0614e83e6910b4a0444252f3806e49ba978c2070d3208f2801c6a120054bbe177823aa5db111c34b856908e94bae47986b6a5d310b447ec60d03f90b5647e882c858b0b5416283e6a5cf0e3c0c352e591b220aa971c89525bf4b7c35952e185ae038a96fc8d911f54b7693488f286ab0eb41aa52db85e208ea937c4450cde14ec2304589889e12e493745878b0e171c2c452138102484a96cc5290b094b5e29e8460a34711348d152cb87364b2a47ec87311fa1ad296ac6970ae211d2969d2b700c223ec04d87e591b21f92968c04502524a82965c20725954b3e00a801103594b3600881aea5971a44034823c88ff113c23f52c980f6120a8f6c08123d94b1e0d2860b0b094b160bc8cfb8bd2157a3b0c63f0ec223ac4908916836b0fbc1f583ed19f506c60da801d03614b0e7be8f9706ee3e0a960c20d009e08a295fc4130bea492237cc5e10c4d1bd637c86430de94af63be85df01a6493c37282bd257724ac41bc909106d4ae62868bfc9077220441d52b78d1e1ae295ac28f05fd4ace34382308aa7154c2e852b18c0e07fa124c42904914abe0a681aea55b1e1c387519f85fe1dfc8cf52ab90e623f28ebc67f23ad4aa62868e34843b081401d82b504394a9e0a6818690071ae410282b50076200a952c0c502054a8e06280fea5430314071415582aa174294fc173252d18be355824889e3108c278429782060a5c06282e28c5b18bc2df862c90df)) (q (ReplayFast.packedGroup 6 0x4cc21f834b256233a4a3e8c2d046a51eca498301108b211445748ab9a1233e4648836309a622ac61684250c0e07fc0fe80f901ca06246748417046a0e7442f87d72926490c3d986fb0a0217dc3b48d32a92734fca3e85fd0a0122ae6848cf919220d8c69e85df0efa134c0ea84190bfe47e4211842728fa51ec6748501046a22a4455884d10ba148c1ce839f031206743ac8d330c061612460c8c112755246439892ca91f1a14115548d89b61742a45c92b114213b2a44c0df03c9521e16d82990ddd52162af855b2907015492d548180a608a2a3fc70f1b7a351c67c8dbb01de1c0c3729020a8fb33a43818d3ea8f703bc67454798cf608aaa3bc5e523c551d611582290c82004412254738bca079292bc0d301ce0cbc0f8925728e31fd440952fd80be126c34c809b24f211d2978c67327ed169e29e85a7118a010444493de8ff719ec3e4c04904590e6633c92fc872b016c0888094855707742e84199840a111c3f087df244e1c44934926525e211d415582a307320e540cc87fb0f8a13643e4519d80ee4672a37c151005951b634c823aa8d74fdc08b9282a8d3053c1b754678fca23ec9be535d80f24d7298dc077263606daa32c667006a1f843ef92270e22235c10f93b307e20a3ca2f5463806a045c941943ca8c3182c0fe40098136002404e545f8d22017c9d9823d06c6105ca2ec2ff10821feaa2dc0990fca23ec95b54598c0a1ecaa2bc07b26a5515633d86c6a6474c8c93752d780664ccc44292d69b97150c6e5492780f2249aa29c6910d715146432883105794c463269310a89f00cc25393dea85b1a1ca16544d84b219c41bb80951036087aa0ec05328394d36339934ca897182c0ff47218e420dbaa24c07d25f5511e0298685072208baa22c50b1821510e45f8572a883014423452df8fca23ec96f543f8cce4ada2bec57d240150f633393f6a8771a1c02b846ea8734e0404e543781324e063f29380a86b1b5414f5433806e026a995c66726554cd6018805b266950c613291eca85f09dc1c6822ea85b015c236542b80621a2c08c9429a5560262a13c30b25f1509617c93b2a84712d498454218ce6499415092a0a83f19e42609308a34701548d153d389da2284435426984d24f4a9ffc67927fd4b6e34a92daa83b09fc33d941b871608baa0cc081245d505e339845ea8131a7ca04540f8d2a00c4086940ea6b319cc9ac541589821b1aa09c6950475504634a805f0226503e17c8099281b4a1411d540b82720d7aa04c4bb2591501e34f86c6a80b50042aa8641045e500e1c0830304815006167838704514ffe25b846aa7fb1ab412253fb85860f9a8d2c30f087e469224ac4950d6d47768ee845ea7f301bc09480c527514fde01d82ad24c94fd62a493f3916e21b29f8c685045d49fe19f927f0d754fbe320921ea7db06840ac53eb80e2073c05c53e980e64f4a9f3c67b04594f96356935aa7c715749f0c5c70c4d4f7e29e8460a7bb1d3c2b053db84b612949ea53d98d224eea9ebc56b092611d29eac67324ca4784230522da45a235a9e9c6a125f54f46343822ea79f0f7417053cd8d0e08b29e5c2d10459224e0de808ba3fa15ac0458892a79301c40e780b2a78f012411453c58cce48b29e1d22711ea1ad29e0d227043d4efe03a930ea77b012c26280b6a777010c33386b711ea489c93293b985424b429dbc31302054ed633386b8a69b010c230821f0a6a4d32981c69126054ece348825704754ec642d83a0a75f017c12b9332a75b4ea49d5c02303654ea634c806d0e224c1411d535d86361a9c9075061829a4d7495749278636249a82ed05d0ad641829d3c8f523de143493151fd80d647f29d2c3e727470b34888c6d122214e8630f884d11b94e7e14e865ea73b1564237539b8c961bba888c0c7053d416e888905aa733109422153978e9e156a9cac69b25e947de33580c1007a0ac406a91f708bd4e4e26f9262a107420c7fd5079a5da15a483c53918bc61e629c7c66125c54e361eb81e4a4fb19843595083a4fa3fec03a907b09ee48043529082a7171a949005303a6064b929c4d1ef11ea1aea9c3c42d270b18340ff538391e64ada9c0c8fb0d754dfe8f788f524b94df633186b8a57b00f495e4dcb8cde1182635d37d18d606446e5537d832a064c627537b832a11d29bcc2ef04754dde025867908d54dd61fe81e2a5bb10940fc5113a5ba1aea830c5712225417682e856920c141e644988c50b4941068209078a6e70dac0ac537184da01cc49951118ad615b488846bd902e16f235dc6bd0c621aea9b7c60703f549f693e907aa08341f42b59040a34715648d1536d80ea12029b5c60d04014d8e3e6882aa6b3138422f53578cea1b1a993d1db25bd4c0e48f92dea5df4b7c332804111ea47bc23052e580ca0bbc348823aa5bf199435b52d58d4a1212969d2e525e14af62709262a4fb13d483c525b8cfe11aa927c0d7005949362f2840303c94856270803d0cca477493151bb8bca0782800c5c70abd24ce18689278d4e0912007c801001d24863568484923b01f49b1491b893a4b4a48cc7bf2499242e348927c91971a4446549098d224b7a483c3f5257923fe107921491e301bc9ac48ef89324c9a476c69b263d239602f92ee91c701b498148d9888e4b5246bc205200123563be924e8f3f1e7c92148d38a16496a0f5c1d503d5) (q (ReplayFast.packedGroup 6 0x489c42442458d420912ac7c413086d48b612d922cab1b064c0f6558b830605e41dc5589871a08aaac3c67f0cfa156aac2c7bf0bb247043ca5583881e0e7421b958190ba21e2abfc78b0da617429eec5e9019a03142e883d903c906160c293dcaafb47640269114835706a40d5802caacf0e44ab3557b85360c8a8c7c5d72a051b8e19c808f024d1b7637186dd231d467e14780eb233d55e630581a503f555de27f95758fae230aab9c60b034a07f28cfc32f083e1c0c8cf557181d214440f892070c4555be3fc88e68583481c30f42bb85820efc15d556d8be617d4634556b8bd21d24aad54fda9fa227aab4c5dd0e6e1e5c938954aa31f463c35b555b88161e72aa5c5250b221522a86c5eb2a1944562f5954aa2030fb4196955a9f473e8c88a82572201559e3428230aa9b17acaa655658e561522ab1c51b0285558621583258ed218243d94321864a0f74190555f82f24c32a95c4032a5523562eb94ad11a95576195955b851e0af2aacc52510d1555e0bc855caaab1f6c2de555388561ed2aa8c5e52359553e49b87a8aa9b05dcaa5c40b03c555268c587a8aa8f0c8c1358326aa8b22844095543a3aa543aaa0c5e323e154fe06881deaa7b0cac41a553b851e0cbc48354c787fe178ca63879caa730ffc8f85537842e0de2a90c60108421d7ca9055358bca536aa99c079048154c6a7e8928aa5f108430087aaaa5b214c1bd552b82ee077aa94c6810459211617f88450a01549e09c862ca8a30a3ca28547d8bca51f498b552585460de2906c07d2419548e3929468aa4306743d6919303e5486e072921aaa3f01f4120483587e20d8c10b8379106a0b02a8ec6810455546e3f6885b0739210e40a8842a3ab47541bd55198bc2525aa8bc6850d021e82a8ac3470885544e41a837eaa230d8c10b837aaa1f1b942ef8796aa1b102c8f8550b8bbe2352a84c40b0875541e1f6950110ee10d41e383c5057a0df441ac853106954063ee88512a01541639b949aaa07134c2765501857a0f341be54ff8cfa027aa7ec8b70a9153ee3e688cca9f310543d454f7917653d6285861aa9e70fcc39b8792a9e323042bb54ef89a621a2a76c4710b01137626e8544a9d719fc23654e98fee1e4aa73c435235e1e52a72d1e70741538e20485e30f395386a4884e6a9bf134c27354dd82fa157aa6cc5e529b1536e3028628a9b3482c0f1804d01b205ac016549b87e6526c3c954d790ba2042a6ac68308d5534e3538242a99b101ca6654d192621eaaa67c52d02b1448e1279122a99b1794a4454cb81be077c17082db02ea5322a55c5ff29555326340822ea98f109c30287730f65531621383fb0886530e8ec85eb05ae47c2a60c3fb068651faa5fc5290b0552f606f91d8a97708d41cf54b981be077aa5bc2bf0c5952d62f19496a967134c28054b180f200b2a57c51d0c59217e420885ea95b24b445d861aa95703bc0f951a1a3421402a54d2bb057152561ff9498915310a4a4a456f81de17fc3bf87030a0222a445787d7109a205c49c81f30ade1eb2a53d4971bc152962fe84d322ed528e36b84ec857f179415f54a18e061eaa15fc2bf07f652228aad15509f9526e8ea837ca2ef1eac4568500a2bf14a42ad5155915a1eb28a2c18303c50afe1d582be98d721cc49d48ab8e961e72433c86712750afe28c82bf0bc60ffc3ce91f10cfa1bcc32a86570c961b343cf88ab293231ac6e68ded1aaa1c0c3a48dd908ce115ca4b847f1bc211cc8aa4c6b8a320afc2f183ff0f3a47c433e86f30caa195c3cf88ab0dae141c6358e2709a61d243958e490bb6115ca4b84e71ca2227c2c7852520d722dc2a24c6b857e0ffca4c85190bc61e748f8867d0de6194c32a86570f3e22ac366864b2942119ca4b847f0ede18a4303906b076a0ecc8a2875f18d545166998e211c7e36046058ccf0e061674195914498d731ac8af91771af5457e22b858f22bd31ae0d88c6aa0d704e4a3b4c6b9c3a526c5fb8c6b0b2241aaa50c2bf07fe178ca4fc7490f3945de381847322ed526e3818d6aa9330d2ca3fc423088522ae3958dd31b4e349c71d836328fe213c42c949b0c510afe28c88ab28fa0afc6e98da71c7238ec1b1949928fe213c42c949b293b1794314549b8836181c3018c731c621d7c0ce83a0a9331cac39b8e2b0bc2524c2e386030ab6157c02a846b0c8a190433c876f0ef151fe1f8837d02b640662f29374857f51f445586f5057e37ac6dd8e5906c60fc42f283fd03ca078c096813902b651fc42783f11cb2110c21184251b1a1c3c64383790e0603bc80c82af204151fe20d877f0886108c2128d8d190e0a3c0ea88649edf1d7c3d442bf915651f415f86f50bca0ff40f2812d0272110c211842528fe311a15fc4d30dea0afa750c5e12926171c2ad42bf87ea1b942ef877d0a0e17941fe81e503c60344096813902b613b444f88a5114221cc429883b12561e5c221840d08461c3c75083cd06ea0afa750c379042e526414783d1057a3dbc1798ea0a9330ecc64e54978c0618a2a4ac0f92561524e2f08628a8fb109c2f283fd03ca04e422148ab876622aaa3dc0f9064547968e693209157349c6848cf919220d8c283947d2486109c30287b30df61d644558d2709a63424283813306964ac46748c2d083a08d42ff947b073e4794280547d9a4e342464884d30a0e34fc20d88ab0652) (ReplayFast.packedGroup 6 0x10ca9fdc40107024feab45c05108dd4d1e306842d2c3a07f40ff876900ee4d1a130c2611c1d5a26474821ea287147c8a156878a3e436ab42c59120995a0e7c3908b120f01cc120426184c20eb441783af07de30446f38cd1081e10cc43a887b232a20f442c87f5120e361cb4186f4920f241c11a8c852c3a49643ac86fb073e0f3417e568388020eb4668808f0f0e10ac8d8838303be03449548126ad030d7c858567f81d217fc0f8567d867634dab3dd61d2ba649628a0c38107cd09861309140acf31834216800aacef060c0f35141875a0d7c4178d371c6a147c372850d228159d6383865e905f0cf4668426188020ebc1d683ef182233446f3833d011e103c219887510f6465441e87f5105e59d46c3835d046a241c1308c85042a496416e86fb051a0bf2b3ac3ad19a2023c3c3842b1c6a0b8e14a84010a1a049c06891b107020b8ab39c33524a10496075850d024958ee2f4963aace3034ca81c50d2a05596e372965aacdf103c8e0566d8fb610dab35c5fb03e159a61ae90b0920f039c0c881ea90ff0fbca858907125e0f1c43f5667902e586a9e5c04f279545162019144accb06742fd81eeacc703440f2566191a200b2b2fd3cd045a0124268565d8e5a23aab2dc0d3057959664398838acaf0bfc41e8874acab100c0f1565381a61b8a92bc41d24ad51ae12c946aa89b00fca26540584ca5012919c77f24650e9624783a482cb00fc0b256038962580a5fac4a717e9570e34895c2ab0b0fbcac255718be255c2ac9c03b2b25518e12d9462a5af129496b53db80864f6a24ac68f092948562509214aca31284981540f80ca503ab27c68308cd58ce2f49632ac471094b11561f8bde587ab26c68b24f9592e331959aabeb19c4afa55ab866a56aaab4c3f32ad156662949556a31f142c8c7519f8bfa467aac6c5fb2b19530e0199598a3ef043c8fb54158812530a004c03100114ebe25893aea7af19e4a0a406b80d64f5a9dbc133276d509602f9424a6b300ec9ac53d580864f529efc04127bd4de60a981b28f070144970478180ca4de20a5c1d702951b2e3c186ca8e371e0438d47e983ae1fa23f5c1d90fd5030e0ec80c286d3082c1b456398c0258e27b7c41b1edd58662029618a84f01e4a13560180ea5802a0bc043282d51b6036946cab131a14ac454f38bba53cab24c4a725e5372e0208dca8afb1a942be520d839a4832a87c3f52a1d52262039488a28b17a48a256478bc6536aa00c27728014b9612a92e491b301ac46c5645884a4ac2b05c3fd08755816340960a870b0e14b02539d8d064e729e6c057279955061ff9540aab717acaad47fb85021fea9bbc4c526ed24860408920a567015c9595641884246544989640ac871094ab956418c0258e40f7875903121612b1fc6070c5158f60f2957d01c558ee0f181e5018a4812b1cc4210f513dbe2fc8f6eac6f0fb419d8432ac6b1ef42f9861eac67060c3a7855ea9b3101ca6c563181be54aab17c5c503cd58b60c88624ac573a1c2e85241a48207bab14c1f128e20492007c0c10072003ab13c5fb032607bab12c5950c450ef61de8432ac470d4422156218c3e48943d4561f8b1a46cab0ec60d085a1ecab0dc4d30bb616f2a6ec74f29b958663a5879aac2f0f841ea822305b952c618f8323018a52c2b0ac5ff0f661ebc20686fb234207c2980c76726014dae216936aac27103c2195611881e583e1968432ac1b012413c9528ac17013c16c823088eb19f4ad043a5806e199448d868f0cca4adc01b88f511e647bc93484610b2211d21d1c3a5078a0e8ab04c5ff243207b2abbc5f70a4a55dc2ba5607806a199c48d41658a7e0ddc0b25605829e1c829d9c05f2765580e332888b25e5580625e95ccabff47bc913934ca73b01549ce55fd898a120aafdc0430ce61182afcc071029a072c0d955f78d4a1c22afac377043d57ce99f823aabe31994252890aabdf0edc05a51e18ce6010c8f055ed808619cc932528b80424a2a8f0c45f23c24992af5c4c124b557a6150931297eb07045fa55e782220262af2c66528a5247e48f88eeabc7199422f48e58d322392af0c4b5245547fe8ff8794abbf0ebc0d855d9809e5762aeec6a725e9576e0e580b2abb31a0416c822cabaf132405b54078cea501aaeac55f2875574e351870caa530b4ca9455d1910a4ccaa17c685285d573e44182e72b9d0e6634f8398ab9f1c4411d55cd826e011405b52838ce6010c9419264ab970c4c08255c9849e0262ae3c60103e157160088108ab87198412b86b6ab83494cadfd197086d4ff604093fca85712bc333825d285556f641b887a909350f4424833e904b0bc441292da801f003c0b255bb8d4a4bd2adcc7690b0156de0df856b25f956ce02186732b664bc2adac67f0096130c23555b3a3c2117a9e2d3c5287955a60b09568ab6312e4a2b47298e821ca2ad7c7410f3956b65a98b792b570cb45a15261a4c20352ad4c25925e1559e0299566ab4f159c23a55a58d361c22ad1c5810ad22bba04fc67f013d50f612d943c88eb018423a55a18d9a4a1aacfc44d089e1332acec64b0de5566e34686b8a8cf519c04c5593ab260872accc05d03760252401c66d04b61a3c24c8802ab2f123c95b545b80c2198412f849d28b5565627284a908bd564e41087e50011564622f8885013147de27291f6920b2414914845e9093)))) (q (q (ReplayFast.packedGroup 6 0xb361d582cc81fb10a407e57538626496207ed71301fa01c40fc435582d210ca166c35505ce0b341b8810b247a596c1af826b050a0a0c13b824b213a43ac7cd90892766199c01a9688a59f042c0c8808f208a4b3c7c35751886e465cb845729ae925ca2b2dd67d2cb55d3e73a878f1ce11b8e66886e31c695d363728e348dc7034cb38850d114a1fe4371574b81c6079aba4cc11011e3342b94cc850bfe03a49549728acfb59f47074c7d832a064463e57478df60394190574580fa0c82ba1d6f50f552c0e54b87bb16055cc6108820f063d002e304800aae4f535c1ce56b18d021bc2b4dc75f0f594a063c59280ad07091ca1ac07d0639362620c967e872f106c3009639072e07ba64dc7892d35304e66883391a6d091e191824706390d561aa8d8923b10d561d582cd02160d5416683ab286a0ebc3d18c9b06e20eb46094f859f223e141288f829b13042c1d582cd06aa0b3464d943502165a54306842d2da9304e0858c132d065ac46c44c1382165ac46095435ae76042c1668c9b07565c9a6b0c0cb2869304eb988c129937326c1d38d60ab7b56f4ba04fa78bd654347d386cd24b15b5e0c496d6ae830fb421c573f90225cf640381c4ae6b1d3c2f49734ad2b042cb4a572d80fe06cab53c41f01d61c0c2fe850d09a6211295dd2bb0f2d3586b53972d1ac15cee3a5955aae730714b9bc15b222949062fd859124815cd60c1919aae67204440381c2ae63023c669572f8b3a115c2a285bb09cd444688883e690e721cc276572d866a0cbc688572b882a1eec21c572786b6596e91e90b0a82f137ca0b5123884a07fa883c3f52a1e4aecb2d509f8ee2403a673c5cd0b8a157264dcc9b065e0ccc6474c9b99360ce467342cd875a0b327d9c18903892446a0a90b085c714340758122859b0b8c1668401222a0e3cb9542cd87560b8c3c6840106e217ac88a914523b20e3c40f87a1215a1bb4166481f905e383a166c2a1059a0b64b939075213e19c40218221103e244439f853b21493e7e7cf910722463eca87fc0e502453e7e7cf825704ba43fa8bbc5fd22ed5cae2f591d905ae1e82b94c4192c5123de48188f6adf301bc039831c9f6b147c8514fa78f0a587492c860d0d465be21c0cfb5224a093c88542cb88020e041654f9f9f3e09447d3572788de50ec02882daae4b1a9c385475388021d4c376879aae47006c12057218b920364067571f8e064032920c52524810b8e171971d8756383ab8dc51f20950b2e16583e6ae3303ac807571783fa01dc0ff5715880205fc07081deae2702ccb17804703bd42ae4988f6e9fff422c7ff82f9215558be02280b29f5f011405a4fa59f4a3eba9fdc40127f60b441c5962eadd717ec2108f6f033a5baa14bd2f5052d5c4603881b2874721741d15669a9a64cf43d84de980e64bea171c43105c639521b6c42b06d90b8e171810b06e21eecb5842e3875a59a46f483af105e10541f7843710f61fd443b919910ea46546688c111bce023cb848c851e0210a41715669875a0ebc6f4882f077621ec3fa887723320fbc6688c111cae023c3c3842b05c738d42ef87950dae0b8a6f4c3ad1bd21eecb5e9668ae1f023c11a8fb5120e4492967d2cf27915c3607082daa36716448d94301907a1c0c180570b83220e82b3bc5e92ced5c263009254ae0f00441204fcba67a47ec120807d0b0d3e967d282511f950c060758300ae0b103c21b4de986e2042cb5848ff8c1a10b447f4d899b1237a28d4c60d24b258740fe81ff0df61d640c480e523515c0e1f78792ae03101445556ff8eb258e2b7ec3bf0865423e383908e86db1c1c382836cadf71b5c15e55bdab7a4402b7cd1b52475362666982351b115bde37d87592cf159a60859668a94317f4a5056f5acda24f2b79d1ed0b0d5bc60d384790b0d5bbe19d843902d321d40b1d1952cfd000e0b4800302c55bb6209967eadd7464c0f756e990ee10e2b73c2132d655b9620a91c0a43754bc90d95c6adc71e2c14c83e6ad331804b4c535f83464d7a9c2c06f016d46fe21680e5270920e68df88128fb31f6441c54cf833e533ab70c1051ffd5b36b668432adbf14a496256dd883a07c2b6dc36b23615ae607e96b8a923542ca489670adb3039c20e966aadaf03949b552a3a546004495056d583fe0314b4756d383fe032cb4748bd917a1ba2b68c17102fe00b2b67c5ff24a95b368cb81eaace3177c3729670ad97205c292961a986b10442098c34ad9306ac0fe56c7836607f247fc8ff00f24e12b62c6c527cd5b0e92896c190ea5afe8ca9252ad7b0cd46c348478c82211a604c3e107ae4e7a5d2cc09033a2e92b5dc51f099d5ae607d802c9bbf05b40164c5783fa05540d94bdf97be377c0c98c56ad6f2bf457c865ead6b59f471a887f1a6d4d0e3b49342ad670dac016436d880246c48e3836d0cbd598602680d92cc15ac66dc82611cad5abe197828f07ea177c37280d32cb620e44399502ad5b03440f356ab847e03f419056a3863e5a8c191500985360c9a7fdcffd1ff6094480456a183c65a840f2539fa38e4e7c1f356a98826103c62b56a7866a0cec67356a5809e4f9ab51c07925f55a8602680e2ad3f07940f1804d25415a7619d887ead370db41f3569981ce07c2b4bc19d03d52076481881cad2b04147ff969381d603a461a5691ab7e4952b47c1fd03fe01dc081568da32e) (q (ReplayFast.packedGroup 6 0x4e6418b81fd2e2e042cbf881530772100cbb783e723625b4a18bc125085a18340fe93872fa20a5c9cc92592c3a1e1c48f97912cfa1c1418b8407238e0f9cbe681532e2a585cbe986470ddd247e1db8125085a18340fe83252e2e06cc01482972c3a1d9492c8afd270e4d74125970d05ce59d424386c321164284853877328da429448f90acae1b5e8c0924225844a5c32bedc5e90ab95f4621687870816471c7d34297824a042c14b97db076e5f42bfad7d32fe70384bf7c17503bd5f46092842d0c1a1e1cbe8971703fa5fbcbf8c42d064a06cabf7c40702a6053416281deafdb5e6c39257a99bce383c72a83ef2f515f4614b812502165f42bf5cde72f53383c6dc83a7881e560214bc1252c3a4964351842d0c1a042c1fe93872e2e5e14bf483a72f524fec14b57e9ac3a0ff4216860d03fa5c5c9c392590f0e5f341f38d61058a077c1928086afcf1dd493357e5839e07f2ae9d6e32ba55f8ebae9710afc3012405957df8046007407f52a98a3e4aa480257dda516009c07f57dbaf0a0d72becc0e919095f5e1b783e6afab1bb43a3879aafa75ae4ae957d1af0a0d6abe6c1530e4b1c941b757bb86c6535e20c94d6af535e141ac57a78bfa03acbdd577ba93e4442bacc34d06b15d262f3855aa937077c39b815b29355b268c68f6ead370fbca799699a35e2492b40c19d2ed954b630596c8824b049472b435587d6104c1aa412584c236e409297a6905f4a3c12346e3a82a4e62092c6e32a5a0494218882f247a5054bd44c1388365a6a39dc85106f10c0620f9698824b383c09283010dc60feca969399190a527c7228de7076a3044ba481612f250c06a0a86e2824b54b46688e5507e604949cc8c851bce10841b1873b101e2044428885d06020ed460897492f260644b85815b02c20e743af8e45049a39342f4977b06f50c0609286e307f654b46098cd0824b1b8c1a18d87065254b466883b51c6a379cba4823506021fcc0924301883e0c0239dc3b50e754b3e30592d89827379ca968443076a109460892cf19091b8e1308db90dc654b46099759021610c4b4057c9af923342bacc6e307d61054218952d182648f46688d37042e10cc43b87dd10a2556ca86872b0dae0dec1e69758af93085c69b551da91e54743cd57b581a24762371c2610dc636e2bc9c41b0c020644b99d73303dd5de610b90748dc754b46098cd11c1e34dc10b83f11bce0d8c3718e552ab6543439586d706f6215441b82bb01a638d2371cd372a5a0ed43718c10ad7b147c83d56b587fe527ab30c3eb06f954b672b952d2d7a5e4caad872b0816527c21882611b72379c72283eb2cc259f4b5a8c85076e0d8c608873b02c25ed2b5ac29508161e1421483e7070a4452b30c2611b720d8c1f5955b0e561054be6565b80a60b6aa96d7932d7a5ad4218923d04c236e46f383eb2e0a21d443b8931233254b4bbc8431247a09846dc8e5529e639142f483eb15fa2be4305965b080e38d42ef87950f261b5c39591c5233605ccb30565b8862596ab5ad7932d7a10c491e83412d6a3952b5ed7c92ab61cacb5e9792af9f0b5c1ad56bdad7a10541308db91bce0fac1b197cd886621dcbe5c8512e6e0df2be4d793086248f4b5e83bb10ea24c4218923d082a52846c357c787de1e52be2c2e907391c8e3548722af870584aa557c190222174b8557bf851e0cbcb5357bd851e0fc43f6539987fa4e62b85c3632e155eee381978eaf730fcc3cb57b78b6e4952bdac80f10a20df2bd9c0130046061abd8c60f0ba15ebe38786aea2234454abe8186869b5434aad840b0f0a10948ec911508860e141a3834d22215eb68cc879106eb1f743f6837505715eae37a90f32e9b3954ba68d36af53042c28f92a921455e9e085851f2552436aad7c4092b5d5de6b549778af4b10241f357a382164d1a76dcedb10c95e8616d86cd2f3f1a04377579d804a007c07f579b80460074081483f8ed24b622dcc2ff108a20fc2dc87ecaf334654bb45797884205a2bbcc4372ef221d2ba8c4212ea15d0e20a9742a537106cb4d875f032a4a6aac1c3632b05486e8ca893124355e5639b85dd02c2526ab4dc5f92d355e4e1d98e0e8197032c17051b786c646da581cb0315fd5e46b5e8e0ea93f179ca4f578f89a61434280578d9cae1c0c6c3578b832a5db2bb2d76510e95e263ac91c2a6c7111c9b1552d9cae3dbc72647fdaa5a1ff2bc3c0e92b195e1692c8313270d5e0e36b9538aa2b108ca8a56e186b65b82bc0c8772c6d5dfe34f865e8f331d243cc577d8df649621b9c8530ff90ade1b982b6a6c701b49b1946caef71cac8cd5779a32a5dde6428d891bcd5dd6154837aaee708cc072831caee3103cb1b576f8f0e10b4306938724b20c940fe97170366054c1f38d61862e3582bb6c41b0ebe4a6c7b7576b9012215abb4c4212cfd5d9e33d822eaecb465416657638cf60b7aac0d58123855d863a687432ce95606ac08432a437108490d5665883259929e8c05727a1535e0ce85fb0742535c0f751b7886646dc1bd575f90a62042baec015003a02cabadc74d0cbd4fc602793f08e7f114c226855a84c35cec130473b98225c2472b46338e7e18cc39d575987da0ae2b3ac7052ce95d5e1f682bcae535ca46f357558036004407155c78c0210840f742cd8842571a130ce5502160b341d58260aea74e1c21497530885) (ReplayFast.packedGroup 6 0x12ac795586f85e2354ac36d86d091e1264797586d9e7e1294794586b8d4a1c4ac34c6a30e25619e3c58789041a1134343865e8cd319a429d84df08b961961738712b0c73dc49968f32b0c31a3c3488f08b0bf3b5c76e92e51d25617633286631e6d23a634c824d0f0223a4af6585b87fe1e72c2cc2af24c90b5616a92e4b0af019412a82ef2be53f9e1578fe6b0ab1ef4a7c5853972a1b945c155978cca565ac28c3fd03bd613e33d827b05a608aa374c6c9056a1ba2c26c38b258157ce34895f2b0973e1412e825720e50bd620983eb06c610cc17a8874b0931ef4b1a9247a48e5c12c23c4130bea492a1b6c78706d9611607485112d2522ae20285e31155610e21387b2b083181c21281fcb07f0644b9f925490370abc12c881aa7e30e349f8583d8ac214a42b2855b0b7e52fa2b2c071008e1592c1dc10b0a3960e639e86390dd14ca6018825326515a9613d96a4ab9300d4ae45837837e15ac2d1583580be094c04c56a585a25a9298fc56725114c76263931ea5131a64944490589ca00f4482931cb067484c18e5831885a07f2aa4c4150bf25524b9554e98be653a4a7c582f8f7a36f2be4d7c91b7141f610b907cb05b04e486d582b87fa2802c14cd2f0dca38aa464c53b1191609e2ea85ef2a96609699d861caa5b1094a96582383221064bb7578b86c65e2abb2d765077560862f983ef082a1884b36d66d11cd607e214860d270e07f40cf96b8b0171d2cc05581d88561ec2c0dc21720f55f5634f847eae631afc2645531a9e61cdca98424580f209120f9c42103e55a5e114822b0022190497d5651922e1d8a7d3c40b1f4d555e2f49556ac0f0974b03562384aa5942afac4092fa9533e20c969682df05bca6754a1883e5282a80c5e12c7d534601f95f4a9970fecb11457d80fe15f20ccc06d0331517e12b945ea8cb095ca3247b780da1eda9d6c077275950860219420a9635cc4a58546f87e254022b7c4210add4e5e20394caa0c301dc8304cb588363532652c5f329a2187a0c2c74f0e7e06149cb946f0ac1306e65a8ca52dd6306a6acc4150822103c6ac512187ea1e4a1b5c5d70baa2aea0b6c16d06d53ec67d8824f224160662f985f50bde320ac03c4132c4d2d46c038b3496472d4459156dd81ce5b72c0bc42f07cd605646e8620b0275ddc31058118d5a197ac07c79523321054b74580d8be6492a242c6410909602e20287a0a9d353a449d54d1a9a2236ac04c335067633b2c03c337067a2d1ac02c4152495600e92383bab003008c00a80e29fbf13947ef4fa9849a09647d457f7841a5fdabffc41524655ff61f096a2acef100cb3b57fb8122071abfcc1ad0b055b46b6881e2afef084416e57f58bae17546fa57eb8bae17546b657e98bb21754571572b87de5caabeec8cf0ec50dae298836aafb3175c2ea8b80ac7b17ac8ec80c52c795f4e59f8b749c03166c6bf4be9afa62fa42ca8e00afa7166c2c68beaaf9b2d1c5ab832d16f92afe2eb85d5157d58862f99620af83100c0bf805103bd18be3178580af53103c92453ed8c92195c37b47c98d021f221b5c36b27d90b062fa82c103d92d465a4966516a1356e2ec85d7170932ae9e6855d0722156a07fc013002203fa5b9ccab16e60cf41998d5a96e72dcc1988b4a99572cc464a8335195515feb3c842d0afe07f2bd1c3311f3d5e4633f8466ad1719fcb454ddf808e377c05c578f80ea012405b5777a40e07babb7c5f5058207ba8a0c38722815d6e0d28582967f2d341968b3eae9717642eb8c74ae5317642eb8dfcae1b465492a56d388065ace8e396b307cd5a5617982ef213153a645d8620a20b0fbca744c25a332542a590d105184a0cd45905105865a0cec5914feb9fd60ad488256938bea104cb3ec621240e07c2b0bc0c5008a038aaccc25528d952ee20b94ba9c5b17642eb85d51c5956062e08158a9ff17bc2b953ab80364eaaa64c5e929110bd620e81d505e91d0e3a1975a8f33179c3cc52a987a61eca93bc42717bd207e195881ea14f42841004ff7aab653fca864c7d8cfa1bca5efc35123f1247e17080532991207e14782fc8e4b5fa49cc439f90ba0e7a17ad19510b221940f582f507390d562949640824b0984092429786c65ef2092c297024a1c9440f83548ecb06747fb43559c1e32141aa8db8824b049421383fd08860ca43928297076a5ca2392c261024a1d941d9979108560a5c64287250f661ec42f686fb2eee204c07487d72f1e38d2392c7872f2210acb3e8407052a0f9c0858c850e4a49dc074891e974b05e40f34317862e2f7a574c4192f812a6e2f495989037026c40d9264940317a40f249bfaf3a5f7432f4765876e2804092842b064a1d944df4a798d0a1d5a4dfc297137e379a500c765052e5a524dfc1b1062e41123b2cba5024a10ac3b287b106260c9414b8de72fb20a5c1db81b1062e3fca3b2c261024a2e94215832506820ecc14b878702161d643b28767137e28046f38c7d2f51280620585eb2ab61d1c9cf8725070a008c00a974a937f26fc5008a9b14f22ba45248413033a0fc4ac050a1af9a0f9a63ecc85033a39325d2c29702160414b49891f82164aa218bcc7d17490a5e48f83af024a1e1cb0e9259085a4e1c306829727320c5c57e891f03fa067cbe690a107d206243ac881f2fd542868e383e70daa5fd46b0491f824a10b43c3860d052e))) (q (ReplayFast.packedGroup 6 0x3a4a402c67b07c620140618049098e1fecbb3848b075e02ea245c3e507b2122a402c7771cea39a433d878b0f1217143c285cd041a201473b869d0cbe39e42ad8e6d2e9e14ec57148059cea39a433d847102fa1e2c3c485cb0b8a173410687590ab639b42c0853b0ad2386c56987e98d7e197a1f1c78b0f0a1bba0ebc0c328a905f60eb817d1dce398c24d8eee83af05f4061804903ae5d9c9e883e330da3d02245c13702760b821f1c17d0186075c9e880492ece0f8c2478ef087c761b479841d782fa075c244848a83af05f424480c307ca0f641d780bb026e04ec77381d7091e3b8c9e695b505c1075e0be81d700de01cc03883af0186122405d813702763b9c1f2802107b20f8c76687fb05c256d4764848d1d950f8e773878b0f1208341f18f0d1d2a19ec32f869b092713ec78843e39dce0f7c1f2831d0f161e242e585cd041a0f8c74f8e970cf6197c34e869b0b163aa4c378ea487c73b9c3c58789041a3bc433d865f0d3613ec77941d782fa122406181d7089a191c327986d0d8e3d5c7a0848d1e61075e24480c3009202dc1f285cf07c6075cae68131019d0f8e0618049091202e405b83e30b9a0834016849303ae57344398ddf039e056224fc20726c5075e24480c3009202e40be85c50b9a075c9e894dd2859124e0be84890276122e91581d783ae124c79f848b1e99124e24f848d1e79075e7948f2b09263cba0bec4890186075c402978f0fd205f409d922b30e105f624481d7100a030c024807501725e3c22783e50b9e08340be96010262033c016887302da4db2439c0c307ca0f64114822f0d020b820bec7e930e212240eb88050186012403a80b90b8a173434393d10b1205f405e855e8fd31dec77841d790e61dec3f481d71e6121ce3f48489096248ac79748259e6661d478c48058fd2075c73447e98fd212a44028489094a1284736820d0f121e2c227865f0d4a150406180492f1e08b4150810b1e9a3d74098813b1d3a3c74785880984aa019441248058fd21294254848927de01d473647eb889e030c1f285cf07b20834bc79601017204ec06782e1005a05b411447e98ef61224c398e6f00ea4fbc061877b30e639bc244807500925e3c227820d0a8208bc786800f1e9e127c7ab400f840e0dc405c81b9088a0f942e78131026e3a7c74480cf00ca00b46ef81471d72003c29e8f568ef7083433d977e8e5b1ab404086cb89a2487a31cc037272515063c58789089e604229bd1ef2c923d6a26bc9012cba1b9a26ac55b072314ec70e40c384ca030a1b3c3912c09052e785844f09521e2c2e785cb0b8a08340a58f150e461a1478993892c91052e2548665006e1e243c2868d2b364d0447a8eaf23de0e2c1fb926f0a6a29e478940c39dae09f473180c30e2223cc41391ef30fe09dc12582e906ce61740a543678f121e141c686850eae14d41fb83671e310fde33284a925ed0d9e79784b112110ba635d81d7891248aa0a5c6910d69030e02f987f04ee092c06184b10952127478e92db30ed030ec3f827704963b7406181d7029624220ebc03723b5030ec3f8f532462052c0618ef68297017c125827730fe3d4c76e88fb0fca4ca4479926925b64b949d982e71e6a3a6474180c502964b2c7648077031a3ca494493a90ace042c043809900663ac20c6c78b0f0e61aa0a5cf350f161e1cc348f388187017c125827730fe3d4c76e923111f61f9499488f523de23e4c2e93b305d24b94348823d082e081c3bd8445006e578c97b8dcb0a6e50cc937983503ae0cd419780c311d60d9c38a872d0e62052c26b87c5031a1fa49d8414b8fd60fdc1e840c3849609dcc3f8f531dba48c447d87e5006e60d408e88f523de49bc02f943330ba4bdc29b85411b96578c2229329121a4ecc17492db25ca1a4411e82070c72135436587eb0db2218439c836310124b2c0e288050186052c3e24809b0fe4ecc12582771dba1a4402f823d082e23ec3f29433006e60d41b1833507be1e14b8583a1031206541d98c6728c238323f5c8090fd607140c687c48d97135443986caa46361741259452a3b719943c48785071a1a143ab853508c2476ca294f5384ee3b7402f987f0d2209fc12592db28464ab47a9811d24620e341c58f751d7a198c01993258d6e4c94c1a523180be4b6c9728ea50d0e1134348823d0f16173c2e585c5041a5ebc7bb87231e8a4e04994809d1d1a58147b895c311e649a494481951da201dc91857af80be4b6c9728ea530ce1d6496586af1da201ec9188e8d27024ca2918c05f2c0a03147b892312b86053447d8ebd0fca00cc04c52ada55a61faa11c24b30fe1a44972805f25b65ebc47988fb0fca4ca4a1192ada7660b9c9565423a4d21a1c7528e8d284604b40628f5d1e8a4ea48fe80771da15ebe125805f25b6619c343844d30fe09fc3c585cf0b96171410697af0d461c8c7a28f5d11de1dcc7ba57afb0ce620435297aeb103619caf086aeaf5f619c9d982e70f0e5ebac3fc27f1de14b4e9699288aeff1e2c3c4844f2efd396e02782d103b304ac95041d783ae076472d82070f9900c6018811901314df6348937cab2b00c43309594b0fb139422f58758f161e14c3a587b8f1661e63c395f6b0ef3cfc7978f5d0d4a619ac3ac2d32d6150ce2549432b0e7129c7ab55498f765522c37c39b0ae261bac38d8711e5e12847a65871894a) (q (ReplayFast.packedGroup 6 0x9547338e7b80de04a4aeb4ce79d02095473f4cb99d3e3a5c12a8e9493bb01bc06185c519cd1fa6279849302fa1e2c3c4820d193e3dc426f89dd1ece19ec56487e91c31277624984f3030a327c7b884df08e205f4358882589923862249c78b0f0a32e4798867b13ba06147958825092632e4798867b030a3cac3c58789041a1a6c32f8e7b1d06138c5644e7b818632e4798867b041a1e243c5869b0cbe006411789271e0e4a2c0eb85c527963c641298e6919cf04a48d697e0892706142498f2a9973061479581d70186172c1ef84f309ea3cd474c89271e0e095c12a8e691e320124478812f2fca572a4efc7131e6927763778f3283af05f40618cbd03ae39ea249c4f51d31075e0eb818502fa030c106867b09263cac3c5878913b6197c34d882589e63cd2249c67b01861e2c3c4820d074b27943f441d782fa030c3c58789041a075c1d2867b0926137c4ee8cb689270e94249818501861ddc0ad85c50b9a158c7aa854319910e960c2847102fa030c2648cbc83af06143c5878503ae5e7c7a841d78926056c0c2847102fa030c3c58789041a339c412868503ae14f465c89df0749075e3c5878503ad3aae7ad95d92c552096249815b19ce0614238817d0186209475a85431972132464f8eaa904b056c1ec85c52d59124e06185c50b9a2094a23855b09253ad60618f732bb23a3a4eec9dd0fd1124e2498eb510493af606183d90b8a3ae409a81e49d6b061406194471eaa3d3429d8cc89d6300f4c3e4c9f8f161e14bcf449381862094a23878b0f0a327c26f84930cf61bbc755c67b01861e2c3c4820d1ee63aac32f869b09e63dc2755c9df0a763d6a29bc0990a6e1f82249c4df092539ee0c284710991387e27a8ea2998313d473d44938186511c0c2847102fa1e14731838b0d02124c7b94c9f818606144ee817d196e11c43c58789041a132433d87e8904b0614238817d01863ad44128cb719ce330475b84cb0a7602f475f48258186137c27086979d76576473e44938992327a1d2d7310cbd061606187890f0a39e40c243918e0633620c2c4930d1e0e4434b818508e205f406185c50f0a17342ad985d074a3cdc35c88f30e2249a48fe8ec9104a14fc7588eab099a0e2c64f48258b9a17142ad817d018632e4266804907ca0f7c76093c9026204ecc2f43a589260e4434b83a50d1e05f4412853b0a7a39d475f8eab24ba3b4c479926923f920962e685c50ab60e440618cc889270614778439181861e243c28e79030a0e4479884931cde1a5c23884cd02fa030c2e287850b9a156c7b4853b2c92387c441888924d2231497f98371ed63b349088f0d04a63c7cc3a8f6d0f1e3d921c8c68f09261a5c0be80c3072239a412b825f1e0e3c6441298751e6a3cccb2688f324d24bfc8fe8f3924223b221c8c0c30f121e141c88e798d0a511c1c68ce70ead0e4634b84930d1e19940be80c307221a04c3a8e631cf239d475e8e609cf3097cb018f2487231a5c2e685c50ab606142498471099a1a3c0be83911cf239d412f8f249cf30f8c3c2853b1c3e1e3cb018e7887c739c412f8f2087231a5c347849307223dccb018e7087231a5c2e685c50ab606142498471099a3b141c883e31ce90e460be83909d8b1a5c2e685c50ab6061423884cd02fa209476283911ce93b160be8ec51eea593447a91ef2b2a13ec74794271d4d3b163479602892702f40c284931de13aae03880c307b217140e597e1026e079265fc0c31cc60e2c75c868109165202249d85d0d1e1a5c0be849325c647f2249cecb1e2a17342e2855b00921a5c0be80c30f161e1c79d84931d8a095465f8ec702763ae4755888123de23d4b2691d31da1124e02480c307ca0f7c3c393c9026204ec18e870f1e7a124c74a4f3d84aa3b7279dcec91e0e4f2412a813b1e313c569a48ecb830a1de2760c073279204c409d8247120d32fe76398751d9d1a5e34b818508e23d5c7b0868f0ee63d7c2e685c50ab63cbc7ab866502fa3d8c65f8eb71d7b222c6e54cbf82fa030c3c28e63071652043408f5b0f1e3894266848b1d71327e65f8cb90e6e327a75cc04907160744752d75d030d3a7600a801103653a4e0be86b29cef23d4b264ddf89f221a234bc1851eae377c34b8f5c904b1e2c3c3830d2e491a5e34b817d0f161e1c387870905ce1a9c73b88f3104a3c1c33286b2904b1a5c0be89090d66199433088249cef05f493488d90e22030c7859599276639b40248ecb1e3a04ec9e44ddf88e206146ef4e6380a6506a6efc75902fa1e1c7b187a51c4e133405e8778900b04ec05d43e384ae3c4a0ebc6ef1eb506163c587890f0e083433d81d7100a14641f186bf0cbe1c240c28f5b1eba377c7b08f630f4a2c426efc7850ee23d8c7af878f1615061610687890f1619ec32f80272516171406180192ece06143c387851bbe398c5858b1115ba5adc29d87b91e75398e10687890f1619ec32f87850f0e398c3b88f7b16162c443dc96b69cc7030c7bc8f39288e3b0429e8adc9bbf11c42e585cd0eb2568a439cf75288e3af2402c1d7100a19ec061878b0f12083435f865f003221ccbb34a799d76511c7b9487392c6279404783af1319091679d8f6325e63dea0ebc51d018619ec9908ef307ca21cc09980c30cf64c841ef81d70d420c7c402817d1dba3b5c1788245192a094c76b4873818619ec9908ef309f6) (ReplayFast.packedGroup 6 0x22f67888f2304aa331a249cef3001e137c330844f0f161e2410686a50cbe1a1424986339e2617142e684d58ab6135478544938d2208343c4878b089e1a9432f8685001e05f4249888b24c5124e0be8041007a222c0be80c308ba14d4249853b1d1e3afc09a8eb889273af475b4245800a113c007817d01861e2c3c4820d1cde39cc73486a50cbe1a1473a824524fa23d48f786691cd90916737869119790016007817d000a39bc734868b048a399c2498e5d19564af2249c00f1cb613dc72f4245801e001473484df0df6030c1f283df065223646b99431063d0016007844f02fa030c1ec85c5041a012403a82450cc2001424984df120a18cc2d288bd1d0e1a1453c8e8e8c67331c19486fb07ca0f7c19193fd1ae60bcc65c44938652198403a86fb089e0f941ec83df0b8a124c2d283231d324ff4c2b8f068b4b04a406280b3005a05ac0f1449386521b5c1f283d905c23a0c27182b11a4d0016122868b0cc201d4024800f0d9205f406188f70c821a1431980051e5e3cdcb2688f511f2231424980b3037213dc74c82e51cb63c1c741820709c648042b385a30b4a135c2888950892704bc27b8e98800b05f400788f70d0a18cc122868b092605f4007800514f217342e2855b23de220475e8ebe94f329e43344005801e137c345866102fa3d7c002845d195747bc249400589be111434586610d9205f4b2688f523de135c00293928c6717142e68f191e4a137c3198f1c91ef0914024800f0df6030c1ef8787041a150411688bd05a23c648e884df1c761c0c6b948bd8092030c11682a10cc2003c0be88bd1d06138cb2688f7260d22f602480c3045a0a843458661001e05f426f93071202124e47a927c848b012400786c902fa030c798866b09be091478f88bd045a4f2c15084931d1122f63428f69001e3cc426f85c50b9a18cc7ab42459e6217142e68f57048a1a147b486338ab6135629d8e2a848b05f400785071c320ca437d80c307be08342a0965f1e1a47441788d72801f0914774800f030a05f43c587890b8a1e142e6820d09aa3ca47a084450cd619eca0e8cdb1d66158c7a38dcb0a86220c319865f15c61e3c7a546338d121a6c34e86a11e8a3d2478486c90e2a081c3e144d58ef63bc4122c185048a1354794987b1e6913561228ee909aa18ca3f5c0712bb518ce31987eb30f639ca3f5c4bd26aa3bca319c00f0cc206140be8e6b117a47bc47a86b30d1a61849a48f4889ab1ac40c2817d010a18cc66d8f470b8a173479f84cd09a918ce12280c319b661ec7ba91ed1e221a44b018f5c8917095c02f95f2848b3ba424588cb0c661a2c007866102fa030c3f588f511e647bc3888edd19b632fc1228e691cea3ac46e58e5d19563982122ccdb23de003c330817d01860914a128f071e263ac46e58e7f1d5e32ae168984c848b003c37d91ef1c3e336c330817d018632ac7328257048a4eca732cf071d2a3ac403d92f91cfd387e330817d07ca0f7c173832727663c1c7588e5b1cfd32ae3308f131956339e17393b299b7030c3c487851cf132ae79b8ea71d6201ec97c8e8e848b47bc3c287870e5609143c7870319b51fae00786611d2518ce0078661030a05f406185c50b9a1fac7948f1b1e7e593447a91ef121a3ac44408e851d660b44a2392c119563d1c1b8853b0c6611743728d2e94f347bc73b47eb81861c8c76e448b9dd2003c36b80c3119629e40248075097a5e3c098848b0fd612141164a799dd2232c345800f0cc205f453c8e6904be1adc4798711198232fc7834cc185e24eca65fc0c323d929e677488cb0d16003c330817d0186241453c8e5d27e239d4445817d018639b49378001121632f68f68e6494f305f4330890506521a2c36b80c304be4cb447a91ef14f24fc477b96031ddd29e60be80c307ca0f6417095891d1e372c73e838b2901236617382f127fa3992465c1851dcd22f60c28f2902fa17142e680bd1e8e372c759855b197d003e0c2800f193e3d0a1f1c8853069003e0be80c30f161e24106844f0ef60f8c7988f652bb21a04c3a8e890a82197c78f803d1e1a1a243528f6705e22094737804900ea12f4bc7800f045d2096129811700be5034c1a43e38f161e1cafb80c307c661d47998f710d161c8c7388037104a3ccc0be80c31eb621cc7b9944726823aea439d37f24dd2096c3a80c30e4639c412b91ed1e1d1c8e25e813b2f1d0f8e1068723104a15043409213097a0f8a412cedd04aa3b5a391c72302fa030c1f283df041a3ccc79a8f190d021504783831f05e2232c64a805f097a39a2391c44f02fa030c3c585cf0b961714106882530c64cb4aec86811d1a1504391803d1e223ddc8ed964b1ee9209647a91ef02fa030c4128f712bb23a3401e8f5d110249bc439482591ea47bc0be80c30d1632f425e8c9f01863d6c73888812c0629e23f4c78b0f0a5ac20ebc88b1d6106160eb81851dd1124e45e8eb083af1e2c3c387e92b4a124c061882509be13840eb8f652bb23a220ebc8d90fd2124c41284e10186339c0eb95d91981075e3f488d90926209427081d691b3124c41284df09c261d47458e5b1c3d20960c2847102fa20920ebc1d719ce13d4347817d01863a8c65c8e970d4e097c72f934928923aa4748938f11b1339e0eb818508e2030c4938ce7009e3b04782825f1cf63992760c04f03ae061423880c304ae))))) (q (q (q (ReplayFast.packedGroup 6 0xe94316851912c62b242638019004e02243818a232982399450380e301a63f82044c9db0c22206c227844d1f2a438485e90cd011a023c04488c920f243d43b890f69cdf45fc8ba84f5204139ae568950b1421276e4ed8e6b15422c2c00287bb2a6a2c42735ce6b13b62a844b18ac91cdb591c58885fd0efe10542f186290c06181c53c8aef138a2b740ea96cb2cfd39ae227844d19b614642644e69938a039c5114e6595921b9450349db93b618b266dc81b156d276e4ed881b156e0ed42278021003211342668519050602ca4edc44f0042006422689db099a14641da83b30165276e1d5881b0766276c32786470042006411792fb24cd32e6212944a93bf108c93a481b93be206c66d8cb893bf206c4ef844f051239a42468e649cd3113c22690b9093242ca733c607293939863369858997339842278cb91ccb12948644e61889a123424c90b89cbf0abcaf64e5d8c0e174270fc4292ae535a62df81e29037206c86e89df051235a240dce1f091e206a70fc44f218d35a622790c70912193c32386c7089a437424790b699b7122432786470d8d32fe55087bd162126e653e8191032a26e265ec7752c3932e6227844d216529e63a48a7899572c443dc8b0a94f31134229974891ef182447b49df889a277c53c849b193f12347c44a79889e3e2c4ef844d089e129c85949df889e11344eed0b7218e12447c749018bea1064c09488b885207fa002c0050c591fa627990f6800b00144808ab6800b2b243c686550c8e1bbc87985190a0e1fa4327844f089a13943728a0712c6101c2f2888b16221c244ee83e5000a3b9c77982dd09f61c0c1948a2302460d0c3fa8aa110f65caa4eec6550c9e222c3848519089e00842288453004e174486990f90c0e13ec08090109203113c86987e9091a439247cc5190c5923de22784532b71132e05684ca87f30fe422148d989c642ea465caef0b1a2b7245ec50b1591222e3c386052369206e22690b68fd3113486147898cda206a3bdd2bd0942222a396c1372c5d1b2e36686d106451a5e320959c8d0b23d4480890d307118e603993188c67016c08984af0131173e388926926f608f22e6d0a51f1e044480345a587fa58ea2a0c4e12b6514de16f8d1c89ab19ac75843e3a00e401430c9010848b0914824856d21a109162b5856920a906360c6902d0a7640e20c6c53f0a7a42fa0c2c4f5201d05f602184608297178cc2d40c3818600149e8838d018600143438e630b8a1734aea411b80da1c5497692910e79003e25c922a800b003c2838005010a232c3bd872d0236232c3bd8005001e05f40c282450cc2052c78c8f0700be122c48582e7031a3cd20a5c00f023605f400288cb0ef60614122863923de23d4ae18f0504be052a122cf311e3e3c3401b866b09be04741f1845e830b046c465877b000a0214007817d041a06147988f0d006e19ac26f820708be220c66d8f690a6e3d9c26a8695048914de227878b0f121e1c35291cd0cbd135674f84f71ecd0916798866b088a141c03d82451ece1b243e187151ed61aa43654245862606320c2c11b000a003c0be80c30f161e1c33081851e0e095cae1848b11e60b9c388824509c63a0c9e58e5b0c823a64a1289de848b232c3bd8005010a003c283817d0186134465b4185801e046c002817d09be18e48f788f52b86336c319411b91961dec2278005001e05f43c58789041a061464f8f331eca00dc27086651d1609147b886a50cbe1a147b9811b1e1e1a4412b805f09263c8472d8ea30226519a249c2570d220474992411b993e08343c4878b1196113c1228f710d4a197c3428f73000a3ccc01b800f02fa030c0408933124e046c7908ea3023a016c29b4245993e3ccc465877b1eca0014106868b048a3c3c2a086851ee6580c7ad4245993e003c0c28f3309c23a2c465877b1eca1994002803702fa095c02f941112163a8c72d8f20830b001404288cb0ef6003c28384d111961dec002817d018632dc08d98751eca095c9098f0e8237046c465877b000a083478f8f2104ae1a042a08f048237232c3bd800504be327c7b24005801e061406183e507b20834002867b0ef63ca473580490ff65d9c2498c9f1e860b8426f82451e8a277408d42458f161e241224493800a06143bd8e6b0ff60a84794867b001e05f4061820d30ea4f2c7a18e850cd6137c758888712061e2c3c493071e8a091634d8ac90cbd00160c280051dcd046e27b8e9a800b0014122811b193e39c208dc11b193e1e2cc3c8f708237003c0be80c3041a124c79995d90d0261d43f48e830a823c641508f0704aa046c178927e89271a2c007817d0186199435988f523de4af426a888109263ad4a23869689ab030c2e785cb0b8a1734755449382fa1a2c00786650d6623d48f792bd00ea012422780c3041a49bc00084932bb21a04c3a85411d0257c473f449387b2171474585a509ee3a8a122c005089e003c0be80c30f160f943c483df0b8a17341068f651e6239bcaec868130ea3a242a0865f1e3e138478686a502363d9c18f82f11ad22d3423b80ad1eae35bc5e3859119b6156c6b64005800a09147788ee32862003c26f844f02fa030c3c587890b8a17341068493117a1a9432f868511b2135478948d98d22236412a8f251e3a19a6655866891b31a4435286610f161e1c35b88f523de4e4c00098652be5) (q (ReplayFast.packedGroup 6 0x4654498862515b26152530c42928f528463ed958e93cf182c44546558caa3b9a4dfc6050f5d19564b189e70caa284474185bf137d284601086111d21195632a85bf1d06009c53046558042009c765865493cf008401389e70b7e17b43058abf132e2bdc2ca89bf1d962c5c56894890a1623545084abf8f7a19544dfca79005652244df91108cab522432a86470dee3b1a511cabf14f22b324f3c88b1cea00840138ecb1592236c46e88e7126246643ed8a2329422c5c73592511d260cc41d689e6959300840138ecb0be23adc66d49bf8caa191c74a4963804e2a8245ec4f321b1193e0728f04804f22f44b1800515fa27142fa8ac9137e32ac0138b112d6a0ed456e898d14fa166c74c9708804f009c93b864e937f2b240028afd137e39960108b109593193c01385d3291126fe4b189c50842001457e85f5117a009c4dc862111b6465449881f101ca13c4a508a2292c7193ca6580268c9f001457e8ac90caa193c323865914b639944df851f12c64012732c02706863992564c00515fa00847898027000a2bf456486e319553c5646e85f10c393c4e0028a5b15f92b26588800515fa17cc21280271372193c56485d70c42236c49894a114460d0c14a83b32d453c4636b918e9e1f426c87b82f9201d3c16b4a8ffe9def037c16d4e8b83222402732c02707f626e43278423052a5454b514ab78be62ada4f2c7b92a15009e32a8647004e17ac7454027800a3bdc4f2851f004e0ed477b802b003204e478249e5800a3bdc28d8e65000a2bf401383b51dee113c0158019089a147c4f284cd026e3c16c2883ab030d279665586550c8e1bc400c86c5098e5b144f2911b1f9e09648a54cab804232aa013cef7004e17a48f18137089a114c782855b0eee567a013c5e907fa009cb504f0d8842589a785cfa5049e09748984a6d95ce2b4c7b78a6c9e1317cc2f78af69e0f109c3d84f059dee001428d4ef78caa191c37988bd1dee399486b4ef78caa191c379950c920b19ac48248bd800a22f457e4ef3883e1c0c07591769de341ec7d48fb09ddf177429281612a613ba612c824d04b63eaa773c00515f93b8e26991a09dbb1ef4bff4ab18a16143c5584ed7ad1a601a769d10b222e09548814ed1883648ca766c2af23c1222e07c888a9d973b2c58b87bf15593b2e3de87b9154d3b2627084df1fc13b1e8798e659cca2c2a760c4192ae13afe85a8fdf21ad3ade75f8785159927462f985f513a139a641c81f09373195432789b90e11277e1a189de949f431486a856b20951cfe2f4873e937300140108afc92c739a44b148f781f24e1a010c8f7137210b4306865d00560084b6349b98042197401581ad1d8226e475b89c514c217c44c68a7d149e2bbc2ca983f02c2102ca4f8adc9d8b601c539d1972b1d26e632e8eb7131a2a84010865d005606b476089b91d8a5cec5394ec58042197401581ad20ad3b0622784530c121da42c54a738f7e2c2a530c5f1138a2634539919714c129ce5508a7d16161efc7394a61a4aa29cc2098a609d6f3adc21387870caa00ac32c802707fa47e4a4c835107560a7e14f97d694e74954b138a729d7f174c8da4ebd931a3aee2cd8adc9d6f009c01081011d6e271432e802b131a2a844b1842701d20c940d78aef0b2a064c7fc4eb78cba271401589631d6e2c2c2ec8eb98f7e611275bd73b08165dea265c5070996296a32ece7f140e23dc32e8aef15ba2c2c56485ef0baa16342928fa7138a075445e861d09a62374776884c9d6b103c48c4eb391422382758c5951d32601a757c7bf2e053aae28586209d5310b41924ea79d32494a751c24f20f52b362ec85d715993a7e0b0983e9d37447c8a6824d226d3a66903861c929f14444a749438a22250a74bd25309a603bc28591a09d2b1bccc054e7f82f239fa73bc44f08a639da3b8d3870ee24962749c02b0032101c06f94c9030e077a748c60f1ce93a3ea5e86f29d1b08d484b4e8b8de654e2744c0e920153a1e28f90d69d0b0634819437386e60de2741c44f0056008422997f89d0317fc0ea85252cce601a73fc44d08a65f6a73ec40b03cd39ee21695729cf312447c847f787e61fdca794e778c165d6a73ac7850bd646d2739c3ef2e0939c646e889d231d39b62f8850b11a93976372916495b306243ac8586940f281c1da8aa094b714444b14a07800a195432786470cb2281c3df96b6949323748cc94f2940f281c1f7970514f9281e1d78005089a114c43b9199140e2924aab94f315b1281e43e88bb10ee46641d78a0708a61764b81872b258a28c42f78ad329e6290a518c8cb0c3d281e1f788f714b6281c229844d2aae29b443b83af233253cc5184a5b91ee0fbc22684531cda3974aab8ae72e0a21dc8cc94f3075e296a736c3ef000a1134229955715b25c1443b919929e60ebc5244e5d8be617641f7970510fa22ec66dc8bd0c412ade28a8620940f5c1421b8415150d26465038ae30b360ebc4c84a0788a658ca4edc5f330a91dc607c870c88a3489430d4089850208ba002c62d0112258c00287710bc61e1422884531cb91dc65648021004e04044e280e9000a276c32a864f2c8e40443848b111cda403455087a5213e052a1d2c0e920190236269850d0add022628c8cda800b54d4585800516222c2c32a864f0e12191c3dd8aa10dde19744ed86550cb2191c40d8ab70d8a) (ReplayFast.packedGroup 6 0x37b453d87bf1bd63e9c62c950d0dae1ec42158dd31aaa494c407889d2f6a463a7a9c6d71bce175c2f8850b0c42237444e9199231e0344be38f51a3b237aa7a7c5d30bca17ac6f38deb1ba6142c2f887bf07de47fa40dc295063a471440d82da9e9b0c946f04f4b88e615d27a4c60530853d1e269880f102e2134b0d85df1bb23d16ab58dea9e8737b420a8de70f7a175c28a8f418e0648ca56ecadd10e9250e3dd89429e7f0cecb9546278bba189c28385191ba6373426986e508ae139a798cc5917c237840d881931e613cf630392b1000a07f263ec5eb2a1a556c75e8c7c9e7718b46e985db0dae141c2698f390bda181430386031bda31646f0877f03aa1494bda93d29e73178c3144f3788263cceb9f81ee9e63180421081ef1022201c7988f331bb216446f08f358c065272799c601084207bc8ca88752ad637ac3dd8b0a9e6341b43dd87bd1bd6379c4558d97038a0584ab58dd88f6310246e995f50f621baca864f2f8c0a178c3d98aad0f691ec63c38a7b1e3a0c9457787411bc21ecc3d885fb0c0a1bec5f68de71d2e3552795c4152c413ca62c6858f1bce23e46e64f2583264902791c8b710213c866598cd90f76335a78fc6050e1d256e092895a9e3b1e742df87b3238e2bba78dc25325b53c663478665091e1aca789c0370946017cac84f09818a01340024f0583fe3b9e1e981e49d97334465987bf19ad3b1e2f186070816078ca39957d256207f406280049d7b1024ad795f523e21bac32f4aad8d4647c43668aac9d771a6c9ab4eb780ca4b6a3a2c4750d9a1d1437b4e95807e1adc97788f502c24f020bec6730a7a05f2749c05b2bcd3a4603d8480872b4b9494283948e3f1b34352865e8aa31c7c2a887568227436480781131f313a0e2ea861e9cff14942f785749cef03a4269850d2c1139d630193609cd74004a4947318bea5ddc30e430d8cde1114af6821f0e621b72121c6a7061a090a732c12d25413826028968b08de1a0c3d04e038d9e032426d4005800a46722d2c0050b49377e002981e99b70014a964cbf800a5b42655c0052dcd327e00296b2984b0014b694743800a1d0a604c00526bd2fb6002967497d30014bb04b17800a5ae21b6c00506d92c46002939e95fb00146044af7800a58ea579c00529612bbe002930095cf0014ad04475800a11d2571c00529b106ae00281aa95a700149024acd800a4182559c00525192ac600292868ea300143a8479f800a1e7a556c0052475197e002865e805b00140164aa78946505a0ecc2d703b12a8602f946513a12a5630487690f5d2a3e0989384950f01d49ad426384c647b253ec11d28711c8e13c8722811301240444a79aba2513a536c699274e4ed2530ca61193e3e2a530c4a7093642ca52dc52514ab1774a984a43809611a251fc03500ba026a51acadd124528c60a681cb008e57fa511c7db2e09281e6dd8cf90dca369a442d359110a00c24e8c05f2b91272e09d89c5850602da4dcd7bd10ed265e6128876932319ac02182af245926366c087031ca125f609b8fae82ab043c424415182a205541e981e292c70014abe81aa929f144421e4943ace6465c180400b884e002a424c25b055a212215dc2170575232e00280db249d18965f486249037001434095a08cbb005496646558a1e3862312ce031c1216445f644cb9a62166c5df4021a176150c8774019866e0eea002c00515fa006432e8020889f52848c99252889b0cf41dd4021800a2bf451180190caa189446d800515fa258c58887bd00422744227844d0996188232ac62511b6206c0028afd12c62c443de802113a2006473f8ab30baa2ac43104625889e00644b1800515fa2c4449889db0eb2465432a86250312161c50388cb000a2bf44b18b110f7a113c579856d0ae245c2465c44f12c6001457e8b111262276c3ac91950caa18940c4858700423a423d3c2050ce6010ca7d465580422712013c33b2e81008632a8019004e113c0028afd004239dc4658ecb140e2bcc571858d0f4e431a465c00515fa00840138cbf0032001457e8e77089e250c46590c6928700640028afd004239dcaa68f0912c6250c5698af71486175420a83eb2cda28c24a1c019000a2bf40108e772a9a258c3d38ae7147e10541f5843710ea24c453647a78032008473b8f09137217542c6852521c23bb477584f927411cfe14a8a608cb322dc44f46559cfe0062323c5f90efe14942ea861b11b624c441987a90f4e15cc1e48dde88a71884015d79911b500660138019000a2bf40108cbe80333b9c53e80190e7e3af200cc0190e56253c53e865500421d2c3a78991132e5fa42f98eaf125a22ec75d89430c41006639586470056006432c8453030e44543ab445394f22634010894f14fa113c229859512fa295458b8af307d617cc20a843710ea24c455f985513961d6494e497d8042253c2ec8eaf125a24bc45d87db1ce625f42f98a8692fb195452d8620929f29f4013897d0b2a166c0108a95151e2ab4b9a8a790e7e17cc51a8aa70e560fcc2ec8793125a22ec3108655004e253a53ec027154239945778a7d15992c2e1f7843694fb239c3ed8a7d1ce62c2a577c5f30caa32ac46d9195126239d44c68a7d1ede4954577860b138932ae52d8622959b2b34b1a4add926252824cbc9970b362b9a56cc0f908522b4614a834506452b261f58436957f))) (q (ReplayFast.packedGroup 6 0x1efc6f68deb08560c94a4f955b1bc23764395850b1ead28d66e9802b1b8a34242e68a3511ba4664a858deb1ea6543251ac5cd1bce175c2fa8eaa927f1d9c383981c8f633554a448b6d1ba61c046f5893f1bda10ac3d8493f8b9a379c6e985d729122db40158dc50f7a6112380c5cd1bce175c0158eb91b8917360158dc50bca54d46f685cd0e01189e2148f3c8b9b00ac6e295351bda10543bf85cd16da17947338c5903aa180449f8627292e37646f085252cfe3d1c6e9493f8b9a2db40158dc51cce3164a9a8ded082a24fc20584071bd634240b48f3e927f10ec6ec893f1bd63ceca86493f88763764a9a8ded0b9a2db40158dc52aa2365c20a85dd0e6e441419e83b7195121ae2ed972e8f830fbc539479f865a24922e6c5e50b9a536c6f645cd8bca17340158dc50e0318a430386031e6117362e686271bb217940158dc50c5a18a4a9a85070bda181c3018ded1ba631646f0877f0f76176c26981d50a4a37ac43591d92a1a228406894a28c4f00ac6e2843b081654d46f587bb1bd91736a668d090bca17346ec843b2abe05e420580d11ba637ac2ef950b0dca134c49588a109da13bc283845527c517362e695351bd917362f294a714f6189c6f5957d23b2035c88a816b11961c0462c8dd30bb6056c29285cd1166556c79495648e03181c60480f503f5189eaa88d97299a34242f294f31256228438086270c0e3162380c5e5299a3424aa88d9729e624ac45087011bc2248c2ee85cd1ba51c0630186268b9b17fc0ea877f0a4a53ba17dca352a150b1626e886883875da4903894e80573d9401581c307fa0b146f385e528ee078c17d8b6d18b229ec0749011251e01e4784806f00f6427482b8f9b21a6064c048808f25a50bee01581c318b20ff4a3e94991bda113c6aa42c59ece070c62c85f500560ff47a288db232a494c6aa82c529322db2162c1c318b2494c6aa842301d25da4ac68f4d1bd907ce2ca861e833728d4a79402b9eba00ac6f388ab1eba556c2f583fd0056379c0f1838502b651dc068872b2a1a1b5c3c28d970336110c1f382c506520a349d18d09068e0fc465482bd042e544a0cdc02b1bce3d742f581c30846066cab59497076a0ecc6ec91111bc22f84a5b97df2eba16442e68b6c8337108c6aa8f5d2a1a00ac6f394771b2e034436b8329282a34241f8828f057a20c48ca883d1aaa3d740158de7282a342414783290386316453d879f1bda180421085eb0f1a10c4a4b87c11bc224fc3888f6916da0d64073824b03e60bfc17d819b0e0208f27b4cf7300573d74aad872b2a1a1b5c2f583fd222a47640ad80d100562db4a4c94bd1aaa3424b8083b31b2e32a41f882172a265572015cf65038631647ae91d901a244540ad85f52ab61caca8686d70bd60ff40158ded084e5314221973b1ef234241948d9728de203a015c1c318b217d41fe8f691bb2166c2ea8511005618727bcca7b2f0e5b746f08d550c12554c55687b29ebb37ac0e18c5907fa3d745b68f790bca078c0ad95351bda108430083b5292e0ecc5f08de11952064c04797329ef3374c7bc8b6d038631646f387b90a2a37b41da832517c237840d881932e353de65b681c318b2109c2118ded1aaa039c3878f75820a5c7a046c1d501193d766f58f5d084e37b43dc8f73a96e379a7aec3fd293235546e98deb0386316422183511a121bd43728f5d1bce51f4a398ded0e1e04ac38180ef20413d760e18c590f7237b41da832517c237840d8819320a1070e1fe8a7b084a258c6f381c316da374c2858f5d0886532c1a98f7519523424abe91d92e7604e46cb822930353d760e18b6d1ba629ec4b18de71ee6376421283fd1eba237444e91991eee37ac8ec80d11e233c44a864f7794f653cca858d971a12522406f97150b7e077c0ff81fd19b703c400241c394f6258c6f38f771eba23748cc81c302163dcc6ec8cdb1bd653cc1d58d969eef070c0858a7b12c6379c66d8f759bd61ee46f68f6187561c9266dc42507fa110c371975892c70ff42f294731ec2078a0e1c3fd14f6258cba98ded19b6070c6f38f6128e5336e88a81e31bd617943dc8de692c7258c7ba8de092c710941fe8a7b0c1632e40fe80fb19b6258c6f58dd3292234241a1829501c2596c0ef4f7587fa29ec7ba81c31bce1794c2094731e12078a0e1c3b3038632a27bacf731bb210941fe964503fe4b746f385bf03120ed47ae858d03c62f8446f815b2e793dce53d83fd253e17a40f18181084a3db43068ded0c0e379c7b48f5d11b624c4a508d55162e4b740c488df100e10ec5f0860b1bc216547b8c15b03893da63dc949f1bd53d761da8be1084a0ff453d8f691bb23db42f6860b1bc23d742ca8f670c353db60ff971715ed3da67b48dd29ed717bc7414f698be20ed45f0859b0baa53d27b3c50b1ba5070e0e18f65876a2f820e1cf6316da14442f8842307fa023c0e18f452ea653046f68d090f7237aca4f85eb2a725cec8ec8dd92c0a365c2cd907c9e8b188c310859b1e8a37620e1c3fd11c2237c3fa8807038606240fe81f90b7e03948f180d10241070e0e381c30b36056c94b8dd89ec70ff4a4c45858a6206a42c24f61b0823c24b224f5f87de539a7aec5d92d6a37aa7a2c5d91e891f4e2f985d50f721f4ca794f5b8f7a2b22791d54b1e46589a795c7bd1e553d5e2c685250c3a4cec2a44f558f7a) (q (ReplayFast.packedGroup 6 0x25ca7efd709076a25ba769ced307b2110a7e7c5190df13a6e107820d1d353ea658386e515893e861d989e09f2f09547d04f3f81f20c72769c3fd238d2bae107820d1da52aee25091dc93bb10941ff91c693af195c32886490cb65ada4abc35512ae1944324820f002e007c1068abb076623e405c85e5292e11ac90089dd0d8e3e144eb4abb86aa0ff455d80250bca5a8255dc355036e084410983fb299a3f7c2e583e7087e3ec21aaca9d12ae06dc32b8649002e00a432d820d1f9e179452583550eae061c0f184070dee28e4530897f0dca25bc0b089f892ff25fc0b08aba94c342041bb90ee947340dc81c87371e7e1b944fc43559f9e3ddc2f294db07de255c4c48b0d1f523b14ac78aeb10ea180c1aa402193da195c32480170052196c3ab8187147a28e423786f70dca008481b43c7925624bc41b87db2eae0f1c21a4543841a3e247be92c31f2e150c51e49dd94c227727efc5e5292e255c00b80290cb6524c0c391ab0a66078c1ec8407246a17427bdc6570ca23fe24abc1b712ae3dec7ef83b52002401c0e78f550c0a60c4085820f003e083401281011ff603a44e05007a0023dec107820d1f0940061da8fdf036e195c32887751eaa18147fcc7b31eca1eba7aaca9d1eaa2c1a7c2d84b1f0a4254127907e9fbf3dec31686510c92083c1069089213a0944126824f21d642c498e8f9a9f9f06dc5834fb18cae19242038faf8dde5fda7d5c33b1405255e4ab83b51539255e0db8b0712ae3ea673389c09ef70edc4f04f7987de10d443b91991ef1255e4ab83ef1eee563a4abcf7b12ad3e9e2f094da9ef721dc8cc8f771ef35334501950b15893ddea9a8f5492af21d48ca894b2cca3cd44ab4f738ebe535a7b4c75f234d3d9e20a87bb1eb93d96215870c9ebb53cc8d78ac89eab1eec5864f378bf6064c79b4e8faa1a195c3248e8e9ea307542ff8f50836f06dc2f1949715d506de2f194972c7e536c328865b0ede00a400f81b7240215c612290c721c615c48264f53a0ba416c8874f5189a64f4a7a7c749233520fe304883e9e9b1e1420591c6820f0cbc0834f459e86420415690a89e870ad415890749e7f28e439b8aba9d473a8c8484f3db0a62d0a798c51116352b9e308944517f90c8e1918ae706393ca6adf81ee94e71df42ee884c8e0313a42dd85468b9b10a4958402b805637142e68de71e623cf45b6870118b261142ec8a731bd51c063808f510b9a379c3808f4511ce1f6c0158dc51e7e37b420a8f5b1b2e59dc6ec85d511ba46647948d551e625f1cb9586d71e853d162e68de71e7a2db47988701129e17647a84f3f91ce1f6c46e91991e5235540158dc50b9a379c7988f3f1bd61764be386d707763d0e79e8b6d0e0200ac6e283290676342420391c49e7f29ec7d34f298b9a379c79e8b6d0a2200ac6e2870108220cd47948f509e7b3cc43808f3d17c254ac6cb955f1bb247646f594f3125a22ec2e68de70bb217c47b386209e7b3cc4380802b1b8a3cf46ec96771b2e3cfc20584071bd634247a18c591e8a2b247a3c415082237b447b8d549e8b3cc443b91992a16374a7a1c5cd1bce3cfc2058deb0e023cf46ec96771b2e00ac6e2930d080e34241f58f310826563cac28875232a3f9492982b12b1635541a490b09e7f1c0479e8a011bb13cf62e68de71e6217c42cd8e8311b623748ca8931233229cc6f594f31b2e100c79e9253294231646f6842d1e7d3cf679885cd1bce17c42cd8e8311ba46645398deb29e6365c2018d551e7a31642148f3f9eee374a79ecf31005637142e68de70be2166c7418a731bd63cee1f78a119422239a798c7010b9a379c0158dc50f7e3d42794c5cd1bce17640158dc507de3ca448c924b1bc217cc7548dec94e71c048ec487f8bae1454c2347cb83261654bb747b1885203e40fc47018e02316479485cd1bce00ac6e287b11aaa17c43e58a731a120fb443f88f71ba637b42eb850b300921fe53987cb0e0231643d88d5510fe374a794c5cd1bce00ac6e28a7b0f7a1efc6f68fa71bd521fe2e68de716da14442f8802b1b8a147c851887f0f7a5e146f6487f8b9a379c2eb8b6d0056371468483ed10fe492c6f584150bd6102c6f6969f270d29ce3e587b11aaa17346f3802b1b8a037c5b68dd30a3e14442eb90a31eaa253c1a088e719521f6c22647cb8b9a379c0158dc50f962db4288833b1a123d54b4347cb86521c0462c87b11aaa10a42e68de70056371453d80df11ee03e44458d091ba637b40fc85bf066e175c2858ca91dba1bec19196ab07ae232c0a681e28f6300ac6e287b1066a0cb45b680df1a111ec62e68de71ba6175c0158dc508221ec45b680df1a120fb43e58ded0f7a17cc285924a8f971c0462c85cd1bce4e1c096812b0a16428a3d8cdd300563714208870118b203442e68de714f614543d8860d085a4e1c0fe80e51e12048c88a87f51bd621ec3df87ca8f6317340158f431b891c0606885cd1bce00ac6e285f50e021ec45b6833501ce5b7440987f5024614546e947b18e0200ac6e285cd1bce034406f8d091ba60cb43d88deb2a1a1b5c88096bf10611ec62eb84130f7e1b947af4701805637143d885eb1bd6374c3808b6d01be34243728f4e8f631ec42038d09081637ac0158dc50b9a379c2098dd3146b1b94ac247b19aaa17346f385f5005637140f1815b0f62374c2eb8a350f7a) (ReplayFast.packedGroup 6 0x214c50642118422084c3c3842707cd28f622a88d294731e14bd24a2594060ca4512820d0422286a516c42b07cd289619484072fee195c32483e30ddd286e2038ef693f31c0c87c49d3841e24444e9909921f2286c7aa842b14f627e411a8a2093f343e44fc89e09437274c1079099084628847d0823514f528561f7871383221c4a4e9c9d30cae1944213929493a7274c48886570ca23d947aa49fd8cae19247d749f98cae1944324865b160e2a743df96b713e70eb44ab49d393f224441e986570c923ebc107909d041a4224858824d1222195c32486f1040643cc15789f30042274a4fcc6570ca20c4438649bb80764984932498786c65a02327c64f1ffe40341788ffc8e17083c575870b224a09448a4470b849a096c89841ad87fe1e14108821307ce0f8ca4a86570ca2109c38589bb004a007c01489c114422c3453d8987046a27841d88989035a0bb24c3c025041e1c0c89a402587c6195c328820f041a009454e94951442261c2138b0d0e1629ec1d989e1046a42643d2909b087e5f9a4c3c025153a0ffc3c291c6804b195c32886490cb600943b8c1b72d6d009621889e907c61dc44e0820f003e00944fc8a7b130e2884084925301de46547fe900d10ea08d417889e11ffe0d3c50183ed2c2127e632b86510e1a261e2158f4c8ee3195c328877092b7104cb46966492233a3c1f1c95f036e0f8c7a6891112b610b44fc495b821606dc8ec895b01a23d341f18a150856261c4fe4a1592220f8c0db89f89223244450a4a0d86c65982488ca0d1e9a1034107891106520cd4510842b0852261c5628b0d1382175cb4997472465285e20785f1249528561f18a9c941b06dc4eb43e39e9a108c1f18a209223195c324950d12221bca1f1c1b713763d344eb810b08465e7432b8651084e1c2c8ec80d1041e270437f80e710263ff480687f505e2048c28383e2941317d4c01862093fb2a744e08a21066a25fa4fcc12513d327a454e49ed882a1ef4c0649ddacfe27024ddc78513b9261e28a8ac492ff1bfc07388388c7f1cd4397863e92e71efc583496f8c063dea4b2d4a11441254e2ec894e928f264c21c47138bea3ca2010c3b70041150e7a289471fc100861d6802086ab17644c940218042080c38990b0804300842f48a8304060d544dd854312a628244c78a5115fe29fc4b283632e0a21d48ca962d138e2834512832d051e3b6476d49538efa254c1018355148a27f44dd8a75130e0d8c5068a2d14362594b828ed91371254e54180210bd2150c4a949479e86251a4b2c40f082228a45068a1692a7280c7d49585081e3d1c51449479fb20abc7ed45438cae192420586f30f410086541820306aa083c1068543051600a48888017030e19244a98947015e11b49f6802112ca263c56f8a151d09259600b8029030e083451c8a6112fe1b944b7894b13f100860149111004229424a9c9bb14d2254c4b989ed148a259451e4a6994122bfc4c78adf12cb0cec2cd90a492a7254c39b894b215a0cec4b749538efa083453489f915aa103cbb883630676561443a8ed920ea0aa4432494b9eba0f14bca4947928e254c4b2894b081e3d72589c3632f29150e14486c50c92005c2368029030e150c861903d17ea4392541c02915061d248884a838c92196c3ab8535002e083401287771626038c5414b13841e08341458649002e02bc5898137025211ac84e90eb2162430c86d962320212c4e324865b0eae14d41068a83a61a15648448fe521d642c487290c3055a4f6a532c5f524a9295e2ec8eae94970b34ba3952e945b27f41968a1a9453104c20789a4942b29440b08ade941b083c10884291e7d26ee1f583ed13d9261e5228a75130e5aa44dd83eb032217fc79449f18be61eaa4f4c7bd161927363df87bd162526862cd8e82933f1764882499b8f0e10b48e3499390fa22ec4a7486f8bd639f2389ca9d1f56257a101c3ab14f6264c38982031da6108c213840d161a28844ab81d51406292c1b183f30efa195c32886490cb60a3c437892f2d6e17643dc912093273b4c21289c08e273b4c21289c10e263b4c2138b0c92e3405480d839b1fe91c4e1018ed308461c4c4f48a25076a108c50b8a1512e206444c9880f2b8d264e2118a1706c60fc4be547138e261dfc0ea8ed3081a264c4cf83b51335267e504829714a1266e01496b52221264e0148a7f2d6a0ed488847139da61034300880f03e2108c21386570ca2083c389864e92831c0c077952084073fec58390011da6108c213840d0efa266c0ea85f50406295c5068a8314520fcc14783630fda203c1da925513251bfe2fa96dc8407266c8008ed30f72080c1da8423142e109400f8029035a25c4176c19120ad080e80087b9133617d42ec8ed3084a1034101801f0052267c3d4952f0e2a1a4c37f8a4b0e6a0ed40d682ed12ea250443887cb2fb90bb61f9820f06c60bb4892839b20d10bb60ea877d041e083417882ed2206419c4378191125e25bc1578794933f266c800893b102a267c7fc8a2c933f24d48cc877d133e27c44f28a64933f24ec40a893503aa3b4c20683632f7a3f7a4cdd0010bb21df47698423084e1094206820f041a266c4d089cd134a267c1fa85f30f720d8c1478f1712461e5438187ab126a5ef478182af1e4d3c5e49888650f563c9c1788f16a003255c4eb4ffb8e56556a7fcc3b52e12)))) (q (q (ReplayFast.packedGroup 6 0x489c38888d7043e0acc154945f09e6434403d92a48163039401d8ef91df602c47cc805f095e0464a158aa0816300ec857806f025e012c08782ad11e2438c12885070162073c2c3824521fa18b430c8ccc855b012c01d89c5215d04560e5903a821f012c01d90af025e01bc036c4b9138900ee01d90d100da3e6408790c12bfa43a408a900f2b6243dc17882ad021604a44248fe2855b043c860806d1f3200ec8688115201e56c487b82ad21b257f4874804b1fb60abe25590e2822b01b47cc803b21a2043c86095fd21d20ab486c84b9049a0bbc9728155022a20a47f1884b26a20cfc15790f0855b01b47cc803b21a2043c86095fd21d21a44333824d055a0b5480742ad80da3e6401d90d1021e430402584b900ea2a3c09895ee821f01b47cc810f201e128486c813105591286087900f00da3e6401d90d1049a128487b9457091212fc2a090e927b23f8a250c10f201e01b47cc803b21a2093434a84a10a823f8c0228129277643a425f8fe0894300ec868806d1f3201d424484a1244243a2156c10f201e010c0368f990076434412694091da643a487b82ad11ae489c47a932d0b9f129487142ad85420ab4b0b8fe2821f00ec868806d1f3201d4032810f022a436476990f7244643a4af890e2821f01b47cc803b21a201d408790d92c464c3c874410f80da3e640878fe305de039422a803b21a201d41948233097a3b4c4be813706422d2c5a68457169e2a6c9b6410f80ca19cc0368f990076434412682ad25e2043c060881913761c4427092db21b211b676990f680db01b486081990b9e43a403690c10ce600d402f803b21a20934236900f2812436408e8fd91e264a0c87b84df05424c4c878446d822211b22e7c06d218219cc02f803b21a21a4425489910b9e242c87882e72b7643da036c03500be00ec868824d00da43a433386910c624b6c97290f7201e515c24484b509264362318c035104e1c449138ebb287a39842448fe326a243c2036c03500be00ec868824d096e01b4336900f05de3a4c3f087df244e1c44730823b21e218c49a893f71fc519b601d90d12812515c86c8fd921ed14de25690e280db438c256806d21b111b6177824d08da3984af690f10542173c29b90e88b9f093434884a927661c4475d4537a62643dc0cc8fb088db20843f28e930333129c871406d80764344a0484bb0d3e0ca4afe8679283e04f491180110a4211fca8c846c807700ec0368f990177126c871406d807601b4860848d21c501b69bb8198807706640368f990076436426388e908e23f7c14481cf017501b60cc869900da00d42e790d90a6e3f8c5fa8117104a19b47d882e721e24e5487b45cf806a066434c806d049a13cc08e90f713a21a6c3f087df244e1c44730823b21e20b9c97a4537806a0664126941f218219cc29b87df10323a4c7309265201e43c41508fae8a6f1a64036871125b608ec3c090f705ce403c387812d018a04149d4807725d1066603690e90cce14dc2e78f99006a124c5fa819921b1173e87485370d3200ec86c8f3f0b9d14de29b90e88b9f43a40cc85378932438a0cccfe30cce1a64036824d1df23bec29b8f99006a3aec38888e52766403c173812d018a040c03b90550b9e066404d4ebb8cce4baa29bc667049a4e0c10ac71127f24b94807403b8d32093427a900f007643a433384951e7e23cc9fc8fe28077093427a900f00de00ec7f1804527f204a440c942121820a249de403b849a13cc87b869900da0ca410a80d10a820ab486084c500762064388823b05ce4e5429b403b8076398487882891d7523a634c824d026e04c47f1900f055a00ec3c088e9104e4304913937711ae43a27fac4f309f64364098900e9fc3120c7ef8071051202da7efc24d0512438c65dc587048a32ea7edc0752bfa12e487480b50cce242c0e7806920a93f6608e8fb193a24a1476d4faf9cca55f437a4fab8d16083c08e84af28521adc02e88fb20aa1f94784809d20763ea60e090e29d6f092c13c826705b242bc84d92d11d6e403a172d0e304961ac424490c105ca4344264813b1122426c9b890f709f6403c185890691231a3c1258251210e0124b0680bd279243c487d90550a7647f40458891037a47bc81d84d507163f8c16893c685cb122425e90d905ca426c3488251210e583405e90f10cd243ea172d3710d5a43dc1728fa189ee403a7bdc12f1ecb0a0c7a7c68f2b2e4d04479903b24d21fac8fe90549e8f01dc03d82449e8b07040df903b1e1241527a1c5df09a616f23cdc40b0f353b9e0fd81f90b7e3b9a40ec037094e4c8a374c4e30cda087440e86e89e7f096c9e24e8f87d63a3a742c32d1d093c9eb1893969e3724447d84e7f8b1a39fa78bc3eb1d89195628586549e07017c9944ef78bea495a76dc05f1e35179e2f38f4e8fd7011c3f545858c161612763cf4d1d8d18e6138863887cb0f741f240898cf60222769c4bd26a9066612681989d5f105c8d4437587e20dd262bd71718ad3a3e20791b69d0b1044ade456f83aa15ba65fc403197d39f61ed97fc874f0fac1d34cdb87d6560a165c0c305952fd601d946a95ff030ca02457f8c1a15fa57ec0c322810f961f28afc95d71d24b6f4ad58826009a541c875159129fe1f696ee94eb109c19248fd91fa336c9c3452d8a5a1572534c5d919ad2986b36861e94a35afc46d4a459252) (q (ReplayFast.packedGroup 6 0x7d616490f7027e421c041900f0d5a0acc0fa90d8859304fc8438083201e099449342b3896a4b22157c083201e0abc87b831b2bb90abe01890e904be04fc84382af0fca23ec17442af806243a412f813f210e40ec0fa90d92bc248ac868848921c6018499941f589e650c4868413f8106403c01890e9207600fc01d866704b6426c09f8f99059243c433f81f511ea489ca1e88d729a23f8c15090fb00a25a2c732874521b23eac87b41f59f3243a412d81f5055e43420fac03b213643a412d86ad056607d4356831b25e90b267cc803b213643a412d803f1cc2489c47a82af21a21ab415993b50d164d7487b42b389124b22157c49d287d04fe01d909b21d2096c09f922711ea0abc15990d0855f01e49f2413f84b650f446b93b91fc5020e09f80831f3212e426180ca810704fc2448083210e00ec84d803121d2096c81d803f00b63a4ca3182af0fc21f947f190f1244e23ec33f968b11ae534415090fb0e8a07d699590f6827f020c843803b213600c4874825b207600fc09f90f11cc2489c47a803121d207d4159c6670d1e1ad2157c03121d2020c843825b207600fc73088210fca3a4c0aac4b121c504fe04190870076426c01890e9207600fc09f82f321ee1a9c173867f08d60044907413f8076426c0aa8fe3027e07d690990d0827f1a3c12d866726a243c49e18e608107039481d8687010600e40198fe31f3204fc84d82ef03ea434427a90d909864c22041c0831f320abc09fc26700e647b409f92fa855f020c7cc80e521360bbc0fa90d109ea09ee86c84c3245507d601890e9213609541948a870d4a0c8413e8c9c810700c4874903b1f52020a09fd0d10d4e02ea041c25f24561224041810fa1a212d453e90d88107097c1ca909b0222021434380e50652516c27d84f521e243dc86c809f0d9a1a9c16c87090dde04f4b23851e806340ec018900f010642bc08790d1096e57f47cc80330222506484d803b04a6421c02b922f285a01fc29a905503760524a6187e104fe1ffc99c9766821f020c857903b021e4364a0f84c11fc64ddc9158f99210e0b54871410f80620612041c031201e19e40418f992bfa1314476810e8233403cafe90d10cf2131447680ba810700c40418285017f403c33c80bf09824c841cc810fa1ee13ec86840bfa01e436427a810e810700c4807808320aa01fc8688285017e19e42609321017713ec87b4083a076438c0e08031010a06240e98285010a438c05d90870212426c041824f0d3e12dc5d593d7095a4362084d00f0d4202049eb80cba1a202fe27a90d88177004404290e3201e5a947f1810d27fe020c2c382450d422c649eb813e806340ec018801100ee01bc03d807920aa3e64868909b037600cc1599087017642bc13d93e72ece438c7a3849b059249e494440bb8066094c1574031a1c63bf40189087245e4344134909b00ae40ec05d8f990066070424d80cb215e09eca9496a527ce5d9c8788fe305420b3c16182c90fc21f7c3f187ef24d223149448245067e436408c84f309c643dc06a8313017e04240fa8c9e867f04cc2608521285a18449b242c980be025c08591a527f5032e018908701763e64134909b04a640ec0e0803300be19e477e95b725fa126c82a856701361f7c3888edb21ee032c86c84c104fe4c82065c25300be026c3ef871128da0b9c98d81f703ea4e5419480570a0e09fc388946d05ce4f9cbb3840105924ea4b6a80ca859310040a280f10592327a05dc057050213149c295fd21a2131433c8ff5264243da018d03b0062426c13790af01764364a0f940909823f8c86890e305aa3e6413a804b151d0b5608b81c100c2513415640bba1c640ec018909b017609bc85782d5067e3e6413a804b016d0cfe12c811d095a09cc59842d5896e434427990f704e6249a05dc50704de42bc350820f007e19e408590e30176122426284b71f32051486881c100c213cc3c4944d21ee43c487d86cd2d161d4437740bb84de438c85780bb1f3209d4afe89270fd2434205dc10b0a0e00fc0428259095a07040a2809d26a21f8487892271cc100c601d90af01623e6412780bb21a212dca2b940921ee4364018812b1fc61ba48788285280d02ee01d90af01623e6401f821d21b204cca0f8fe31f5202ec127805f0136564c3ef90f12752004caf5421d807642bc0588f99049e00c424b810b025627442798fe30fc243dc9138313272a087487842b3807642bc0588f99049e00d403b807b20aa4344157d5b721c500c603690e9007642bc1428030821f48bc8684031807642bc03690e901623e64127805f0a6e043c25b90d1055e159c9448897105a1f9ca36803105ce4be47f142af807642bc03690e901623e641278035021e12dc86890e32b6e415429b82af2076053402f82b30fbe026c0dc81b2856700ec857806d21d202c47cc824f006a043c25b90d121c656dc82a85370e224ea49d6946d018a06e417384f31fc643dcac9939521e10abe01d90af00da43a40588f99049e438c02f93330fc2489ca6882ad8eee43ea087c06d21d200ec85780b11f32093c29b8679166204649848fe2816301bc0978287277901b60588fe3021e3e64157806f007642bc095805104a21a4433386b711e64fe403690d0821f02c47f1803b215e04ac062878321e2094433380e51df23bec01a84af2b86122c47a88f305ce) (ReplayFast.packedGroup 6 0x2c602e93e91f3209bcb52900f021a3f8a02ec09b27d23e6400790c100ae40ec020805d201e016c058888d0fce066404b405d80ba026c9f48f99001e430402b903b00825024868849100c2025c3f091ef01634fa40388f9880bb4fa486c805d21b23e6408e811304de42ba02ed3e91f32400c82a805d001e4304251809b00ae40ec02080970fc247bc6e582ac81374fa47cc8057207606ec801905480d74dc487b40578d42015c6f48f9880af02fc02b806b016212ec04d90e28163438c03585671242026e801824480d701ac04d8f99098e18e204dc00f2182400c82a8071111223143bb90e321f6129c0df853b0b4501c600790c10eee438cb2490fa80d743640358f990c7212fc86882b3030901aea0e908700af436400790c10946010c801905521fa1ddc871861921f606fc464400f801e01ac7cc805721d2131405b805721d201ac7cc8071215e02c408c4071801e015c874803b017d01b61438281215e00ec84340578176026c8688057210e01b444a88fb0cce122434786b280db01b402b908700d63e6405d84c321b2438c244809b21a21a3c00791fd09ea415480787eb025e04a4084406d80ae421c0358f990176130c86c90e30912026c868868f001e01c4479926923fa13d482a900f00da426c107826d1e1204268578f3f1fc501c61258057210e199c05d848901364adc8684057801e015c9ce90fa80af02ec244809b21a21a3c871805720aa47f444a88fb2689015e0358f990176130c86c809b21a201c402b909b04ce4bec35387e880af01ac7cc80bb001e05340e5810921f6198c0388489013643443db824b00ad04262ac91f2813701ac7cc95fd097202ec874406b801e01ac874809b017f5074843409b806a003c03590e921c619e402a93ff08d6434426090d90136426c12795b720aa13d480780770439026e007806b21d2438c02a93ff0cf211ac26090d908de14d42448273200641542c3824501360964857826f021202fa04dc1bf147e330c3f188c50a161682035c00f0176122404d909b00d64344347939d21f6438c087908704ba581c47781bf11e64154934807d2b4e021a087c09b02aa426a04dc09b0fca23ec12b80bb0912003c9ce937d21f5026e02f825701761224042800f021e421c333803513a2026c0dc81f5096a438c86881bf20aa05349ce90fb11de23cc3db871100ee5c649d941f5a1b201b4089410f8176122400786871cc609dc8578f031fc60834007838b2c0a43c433080bb09121a1c7318277215e615c8078f0920aa570c479926904ae1a448718f4523fa043a035c08100d505560078687028f099473140c189f6403a035c0bb091212d486c806b21ee1a2c06090af04c6421c12e8035276a23ec3f28633201e0c2c13593fc818302ec25a90d900d6438c35684890652097c53e820f001e01540df9055029a48340168249241e2c5cabd406b80d6092c12f8933215d01ae05d84b521b2438c3568489001e01ac8578a7d037e4154906857d04924d740ff40bb801e468c3588778816f18e484d40578d0e398a01cc68f01064342019c243017500c603a80ca801f00e4857803121d240ec871800f1f3212c401990d1010602dc8438057285e098c87d909b0cc6095c99840b7806243a401c90af0066434404190e3001e3e64258903b0cce097405b9331213502de01c90af00664cdc86840838d221a2c84d90f7010201ae1358932806700c4874868f2076438c0078f99038212c40198039215e01ac8438057285e43ec331853f1236224c12b9055213601f457f406b8382581a007d0e3001e421c04190d1006243a4347806b0cce00e4857828325c600c4874868f009600e485791fd20aa4fac9e484c3025e061486c4083807242bc14190e3001e421c81d803121d200e4857804b00d612e403a80b7026a3f8c097900f0182199c01f820527d641540a480630106094409fd2132135020e4ec87c523da23d4a29909a80d7012c01c90af006243a424484990956434486c80751395003e8718039215e00c4874800f093212ac868872321b1003e871806b001e4342035c039215e5834878868704f24f2c7f1806b009608bc1b8822d054200c4874866120761a3c05e90fb0a7e1a149a2406b89c609ea01cc03121d2020c807813f210e05540fa90d10072159c87182af098643640a3806b21360ace49387e880d7126412a806a828f12641258267213601ae8899288807307d40aa813f210e015c041900f00620abc26190d9007209f487490d121c61264347903b028e4154035889511f64d140b3c0bd21f5051e87493c921c602b405e891d21f6426c29f8255199100e601890e902aa0abc26190d903ea434487184990d1e020c807806f027e421c3438057207614d413e80bd045e43ec1b886630d6623d447987ff24d201ac82a93c9039e04a47f18039123a426c12a87b7028e059a157c13f2456421a0fac155027e003c8434155827e421c041900f006243a481d8f99006607d416490d102aa426c7cc90e905aa0acc15786a521ed0b567cc909b00be43a412f82d485930b247cc42d5a1b20474a1b42c9806243a424e803121d240ec0fa909b21c64ebc3f288fb12110abe348805f00ae0bc448588250cc23f8c87882d91cc907d601890e904be40ec15790f10cc20b2487b868b03ea434424e80610d6e23ec3f2933321c5))) (q (ReplayFast.packedGroup 6 0x43a4030959711f61f9404c810b274e00c2038c00f2182000c8748665256e1ae4868800321d21a4409f406d800643a4125825d2bb2421a032c05f00bb4cdc84d4039800600e4874400d801a426c13890e300ca000c874805d21a21a3c00790c1197615949a0903a80cb438c006909b000643a403290870c7240ec12d90af26e243dc02e90d10d1e003c8608881110649a48fe84fb20aa403c0e7923880cb092c02e800d2136003c02490e3017a4fac31c82450ac206342c38e1a80bb04fc006c00321d2003c8608691001a421c02e8255215e02f4b0690fb21e20194868872300d3436433490e280cb003c860800d210e000c874805d04aa42bcb0690f100ca3f8c26a888324d2092c02493eb20aa1a448fe90e280cb0034843800321d2017412a90af0496003c860806d026a434444890e280bb0034843800f2182000c874805d21e2583485780652606403a032c05d21e20034843960d215e0194868806921b204c428e4069800643a4348800f2182199424a88f3242a08547f14065801a421c02e90f12c1a42bc024800321d21a4400790c100ca403c034806d151e3f8c90a90d880cb003c860800321d21994b11806521b2242c236406980ea0034843805d21e258348578049000643a4348800f21821994a2b90f712164cb403488f511e641548f787111d6e3f8c90a90d921c604c49ef8115016901760069087000643a4348800f2182199435b88f523de13547f1805d21a209f4036c00321d2003c860978f2c0204d409490d9215e588c807405d801e430400190e90d22199435b88f523de13547f188f30e220034843946d27f2085480790af01d609e409a8b30801b000c8748251001a23d402e400d801a434403a803b215e003c8608043000643a412891ef244e235c150806d11e61c4404490f10d2e01c486c92bd1fc6011409a89c480e308cc76992c9201e01940384089800643a4128800f218219940219227043e235c8f795fb2bc600ec8578691040e021422293930dba139418690d90a4e0d9438d813b0ff2049c5bf406d800643a402ec00f2bca430202bc6530de5003601d90af05060032018c51d21b1003601d90af001a436409d851c801b00ec857800f2182010c00190e904a229b4598812f0309000e02b909b00063e6402e800d210e00ec857806d2076011c0e888f1201e022498c88050061022602b909b001a421c01d90af00063e64036903b008e0744478900f098e12fc065406d80ae426c0069087007642bc036805d00063e6400790c121c605f444192690112131c25f90d921a213d4944900f0ace091409781cf2fc50226036800f2182438c29e815b0eee158470e400da1c602dc00790c10a7a003434d90f700ae426c0018f99277e434434c806d112641540018f9900ba4efc868804927d6131c45e400d80063e6402e93bf21a202241b887fb0542012403680572136003c8608097098e4364a0e80bd207643ec0208dcb1106221c44492690fe222c4400928909ea091480793c90252042c7f184e101aa003498a85950a2d025e02e945480db000c7cc800f21821224871848d0906434202ec0031f32015c036909a8007003c860819900ae426c02f800f218200dc871805d016240ec0e080bb210e09fc05f8253215e1ddcb5290fb1fc619bc6e585a721fa2224446861910021f9c86c809700060434bb3900f002600449db40bf801e430402b909b21c602c481d81c100be207415640bb80be19cc1278a788163017487180572136003c860941d210e00ec12790af050a1ddc87d80b10a7643c4af493d4816300ec857824f001e4304339805f006e3bf487d853b2c9220749ea888d037206fc15082b50fce1f4482a8fe313a2087c0a6804d02160dc40c3835903b6077418883070ab60f9c295946880bb003c860805d21e219ac05d80b1215d02ee87180572136017c00790c104a600ec53c9087016f507481d40b1a1ee017487886c9001e4304335805721361a54871805f006e081c2228ef91df602c4a0e9087049e1ddc87d853b2c9220749ea8883111a06fc38887c30fa208ec11e8717043e0bdcbde885b234d02c602b909b21c6003c860805d21e219ac81d944f00be29e412790872d4a3f8c27288891002221c48190f7050a000ca3c82a1260d000e00790c121c6070429e83710005017687180572136003c860805d049e094c84390af283a613c81d8371071a14f40e090fb1b962224400800280bb43dc87180572136017c00790c100ba421ca0e903b14f24ccc33787df21f61c441c68edb309e42ba02ec057213643dc34a90e300be003c86080371dfa00ec33990af14f20a1481d805d21b202dc7f1940f201e5024163813321a256dc82a81cd01760a84932881924d202c205dc07706b20d7c173830f088208ec1f3882b26f2225498f40b785ae0134a05813906b23994211900901c5017687180572136017c00790c10ce629e481d803b215e0a1434a8037110a50447f1900f05ae04ac02e95cf06b102c694485672759026e00790c108be4f7c26f84e1207643c41b38fe280e3426c87b8f0f2825017600790c100ae426c01d90af00be00dc4428aa71fc643c4026931303b243dca08900e80af09cc02e908701364fa47cc80572076400c038877720aa222487190fb029220040b2405d80ba4fa47cc80b1215e0444807807904d1) (q (ReplayFast.packedGroup 6 0x26a69933d0f5d000e1138caa8003000c874800f2182173c001800f0002003426880010012003c00184cd0019002601990af000643a4041800f218200c400190e90cca4cfc871800321d200c400790c100023e6401b887321f600cc857803b201e04cc03d804100863f8c00481b9037e070482a903b071e4cdc0a6909b27660b9c0818105010e004c0fb857b27ba061a021c033215e00047cc800321d2509c97c8ce72135010600790c10062000c96f90e88077438c00190e90062003c86080011f3200dc43990fb0cca00ec1fb8535255600047cc8031000643a400790c100b64b5c81d933528663f8c0dc81bf009a4b9c82a403b8062000c874800f264e430201cd801222100ce000800f001a000c2688033213600c40008f99001e430401b803911f61f94749900f00f223d48f79227041e3bf401d84d51cbe3f8c84380c5025a4a3c027810308522c5c0718315080e0f9c0a9814f007b35a40fe403ba1e200cc84d803100023e6400790c1006e00e447d87e51d26403c03c800321d223d48f7820f0cca438cb2493df21f640ec33e803b0216045c28f8fe3018a4a3c0268627020500ee01c88f523de003c860800321d219949ef903b006200047cc803711f61f94749900f244e00cc84d820f013a3d147f181472b52421a01cc03100061aec8744033801e4304018800321d21994a2980011f32003c860800321d2438c01d9087041a017c01888f311f61c443f292e528663c0c8078f451fc50006018800d000643a401990af0072426c01d90870002436425e90e321a200f44778166807b003400090d9097a434400190e90072426c3488033215e00c400790c111e6010410a803d1fc5000600090f1006642bc01c909b0076421c00190e90d2200c400790c1242a588c7f1900f05b24b42000c00321d200e484d8691006642bc018800d001e430433286b730ae23d4479900f23de01bc26a8fe327f204a406290d1097a43649c98001260a57ca01cc033215e00c4006800321d2003c860807300721a2434790d1097a436402190f109be3b34843826725f5010e00190e9001a00e434790d1097a4364871868b21ee00c400790c10d9a1aec47a91ef244e4af47f18045210e010caf6926f054243ec33e804908e9011613395d88073003c8608031000643a401c86650d6e010486c92151fc623d48f79227001a438c264887327be43ec81d809b210e0744af682a1008a4d34c0080af23d901263a086f68083003c860800321d2199447a91ef08c214d447992690062003425e90e321a221cc9ef91fd21f640ec82a81cb146205348f99086807300c4006800321d2003c860803d00863f8c84382672bb243c401c84df21b212f409b90e31e9e434201cc031001e430400190e90cca010c84382670d6e23d48f780412076511c87d805d08b900ce018800f2182000c8748665006643c401c90d909be012435b8abb242a23d402080431fc647bc81d908705a21174ab390fb00bb14ec8714049800643a4348868b00d6426a01cc031001a000c874800f00724302019c031000643a400790c1009243dc02e90d902763b4c019405dac1a421c02490f726e2426c00190e90d22003c86080430062017487d887321c50176366867d0062003c860800321d248547f182d70de5012600790c12c1a421c018800321d21a2c02490d9242a3f8c9dd8fa0809300c4006800321d2003c86084bd21c643447bd80c0807304ec25e8033a1c63d948684031806243c401c80331f3100e601c909b0496000c8748efd04be09748578061210d00ce006800321d2003c019908704b60b948574033806243c401c909b00e600cc87b824b0d0201243e4822f25f61ab486882cb09f6241c18c900e8073000c874825704a209547cc90872c1a42ba019c00321d200cc85780392136095c1288f992c1a421a01cc033215e092c00190e91dfa01849b8908704ba3e62019c00321d2097c12a8f99269e426a018c24b000643a400790c1006242bc12f825504b63e6484d908700663f8c8fb8905201e249c87b4033817a43ec039800d000643a400790c1269e43dc345803321a212f40344033800643a4345800f218213cc86c872d21c606e40e7853b01164152018c00d001e000c87480312136095c0194031801a003c00190e90062421c12e803385ca3e62018c24b001e430400190e90cca00c449990f70d162bfc02781d71fc500c612580790102403c01990d0801b003c860800321d2199477e800d1f3200c4125825f04ae0974857909b210e00e402e90d900c243c435988f523de13547f1804f05a204e4baa8afe80c31a041699529045600441c3940280bb0174868800321d2097c8578039001e430401b86650ef63c647f188f500da47bc9c990f080bb000c874825f215e095c02e403180e200c4868800f218200347cc8037000643a433288f511f647bc3f280611fc6022486c93930c6643c4807945721ee1a2c03290af09263eac84d4065801e430400190e90cca019472d81d92866421c0268e95207502260308fe3011242bc09c851c811323ec3f288f30e2200c4868800f218200347cc8037000643a4749900f28ae4b2487b86ad1982426a030c00321d2003c860800d1f3200dc47a91ef11f61f9401890d1257a4cd486c900f25921ab484d805f30760262018c00f218200347cc80370006) (ReplayFast.packedGroup 6 0x84636b879a840b08441029647161d084631682110a322582108c10b0c02111c224821101d213fc45788170599083e4bd950915190816563862d0a32141c58485ff0bbe1df40ea844b08920814107421d8896111c3af8578842b075422584490b7a205c0f7421387de563a108cac70a1a2582107c77d03aa111422584490bbe21a444d84e901a251dc54f420d815a074a103c17915b508162de8413102e59fc4b042038bbe2b1a0fbd06b10d907d62258447032615d20eec5070c59076630594be83af023c0e441cb8a9616ac2a741b781d603a461b41ad8be221d443e88a7117614042d6861c835705942d68ef283331124225884c830b0fbcb37970280f302c49c680ce80e701cc03c417d82d602c20b3c5f30bea31ea0a8c1510ba1059620f85111e8105562eb8ab68293102cb1e41478dae543209fc3ed13d904a6012818701b2280208ec3632a09046e1ed91c8823352f434b950c822b03e419041138ebe3caa087c1292c5d005e33e86cf0051003600b800c821b005c47e4109802e3c2206ac0170e3d032e00b8aac8183005c75e40bf802e31f205ec0170c4d02ee00b8f2e816f005c7b640b5802e258a058c0171195001600b8004815f005c2d2409d802e377a04dc017197d026600b8742812f005c6044083802e2fb2038c01717d101b600b8b1680d7005c57b4061802e2bba021c017035500fe00b8ad28067005c571402d802e2b32014c0170cbd009600b802c8043077c0f083d3003f16fc0fe40179222009400b820307f627f200bc01700422a7419b8a24802f007c01f801700d601843b4896e802f007c01f8021049600943288649041e005c014820d00663d54385838100861ddc36384c5030e17a48af4033807e0ebc03589570065007e00f806d12ae0ebc0388983136a2bc45378a9107de17fc20c8433232e4952038c01f00da255caef803f075e056c0388a290306020c1f7843310ea21e48ca8807012e25ac4d289b1032a16440e24097acca601c4ba4083938e263c56f85911e6d01c60108025041e08344d48a5d12f217fc20c819d20b2418c127973280db00fc030806a803f00fc00f806b25d23d52035c02104960094107820d0702010c0e883b8803f00a400f803f039a5fc4010824b0772020c021c38f06e200841258025041e007c106910b224a1c2c1c087751d3619c498c84c5097e453c8a38489227244f429d811a807f010c010820d041e00947cf824b002e007c01f8957075e02cc47c80b8807f018401f4043807e1ddc3ba8213041a01847aa89570c0a4aa41c9403f8042092c012820f002e007c106903f22161c2c1c0803f0eee1dd474d914f228e0ddc29f86710e2a1cf448a8913061248a402180b927d606e4834814902c9010e24484c524de44e2020c7692cf1008602089e11222010c30880208083010454e4043922227844f98041152e008602080251e3601840104041804a3c6c101403b807644bc1278fc8807709741288fac804b0104021803b06a627841a58a210cae1944386802500d601c43818f0716190106021803b06a2192432b80410de2280c1a58a210ca21c34012820d027604bc09a806d012e026427b9185056a447204cd023056a404a04bc043026a04bc0128fd50cae1944021803b06961c3451083511406192402086f1027604bc09a806d004a13dc7f8406d841e083483d806d056a3f4c7f782f91fd101b68bf912905f2407a020c1ad0077195c32886490cb600ec3b885f100762a74012804306523d342058041138201b451083450856280c586802b07da5d444c497432eca542427b836b141101b6021803b1e9a102c02089c1081a17ac54e80250652494c8ca88752e8252245014041933610a44e98b0d0e06288201dc0970076278401280430cae1944324865b00da1b1c02096b70c0a179428c862a80832a740128041160e0fbc19485f10bb202649254097953a2c1c1f78329161a025c57c85d913da02662858ac4812f2a745868415153a2c1c012804306523de201dcb07153a00940218329069200ec5868965127a1f6cb95403b812e4ba432b865100860d243869679069e007c0148769007606ca04bc043069228845838a9d004a0ca4b6189c0811349548cb918680b708d4833403b808623dc1db8356804b022404180250076016a041c083036e3d52044c0250111022e1f5895a811302242208210811354d403040838cae1944324865b13d25ada03ccec91fb9016e02d89d680c3195c32886490cb60184b5b40739d7e3b2446c406d841e08340364071841a083c032c77500c901b684490eb04a24272035c20f041a44d488e824f1fa101a61fa950b0dca52a2032cf0b1f4a440c12b911680c325cc54e405d83225b32019c0331605016e58387b9161901262ec94ad29e5011628890da80870f8c583895f0652010c1df83ef07ea2a74501804506862c3451096a71589010e1f18b0712be0ca40218af90092016ca3980d1158a179454e8a7b081e10cc43a887b232a24c43fa8f7729b62c344ee89650a1a43fc2e6405b8806255a024c04300762be2021c3e3160e010c54e83fd008a2c343dc8f01087e471a022c3fd0421010e1f18b070bb2257c19487bf128e01062078a7a80770eac4ab40378bb21efc7af4033939a2aa43dc8aa280634f340298560801f42c47cd8253213900362f48ad32335)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17bc225844729fe098c3ea83c92a9d02be22584490c3e02bc46d83c3078221a2026c259043a07d40ca804d14be2b6c0c981890566270c974956b05a90ace2f78195060e0acc2eb8a66860f451451742f78f7e0bda17cc44b08920bde77593a085ab1efc3de8b1485670fac057c44b089229841e483cb274101360c48193009a17bc2228449015e26cc4d785e90bae478c06882b305ed02be0c4819525ba0b540578a6a85ef187c75984e885ab01ec22390c6809b111c4e18425273207e497481fd0b7e172c9ba91e3009a04ac12a82c7015e01ec86342c795c21ee45724255a73210941fe950d069a1b8c163835907ce053c036421d84b217bc0fa844b088e15d4463880b05aa0bdcb9c825513863d8458787b915c22a048a2821d14a50bde16a81f504b2095417b8447089617bc2ba88c710165ce217bc447089617bc2ba87d511be231c43182f705921ef457089c9162a4514b0e8a532f122a0217bc5ef154a1df42ec8eeb04890bce37284ee85ab07d412c8447089617bc2ba87d511be187c2eb85d905aa2b2c223844b0bde15d43ea88df0c3e175c55e96b5153d0b96306823a85ab0964223844b0bde15d43ea88df0c3e17642eb81f504aa0b54172956b15950b9657097d113650b560fa8adb04b217bc223844b0aea231c3ed8b0f082a2b248a28a4c859317643df861e84ab111c22585ef0aea231c405881703aa09540f783cb048a174c2eb8a8b1ee24dd2157c03f261908762fc841b0ebe065410e836329c908ee1fe8425016d07d610281f5055e0b244de82e505aa08ec4ae42d5840a2b0c1798b010bba0bdc2df85c505aa291cab4826f0dca1eec4ff94cb15310b5629a943b088a112c20197c125320b54459854702b60e4c0ef83db07c2035cb8b8c2485ef1774102844508961124a4489ff0dca55a452384032caa07940ad80d10a8e1964277423b840a0bcc58085dd040a11142258eeb04c208ec52388b302c2151a174c40b0bd60ba2179c40b0bd614d4174ce0923b10b9622290b685930abc1648eeb0baa17e43bf85350ace18f4222844b0c6e18d431d8447089208ec13182451166151c2a2816103764e843dc87a50e72243c486890311ea1b9c17282e909121acc17984b9096e3f02179cfbb098a45aa174c44705d245b47dd804b29d50ba61748fc51f864b5400894ea85d301d4242858885cb111422382e522ba45447db807525a90b9622286370c6a111c24486b322a23edc25f915885ab3bac11d42c9855e142c16442d3884a007c9ba42c98baa17e4222844905920b2e06884e9113a4d2a164c2c90baa17e4222844b088e187446d88dd11ce20cc11d88b50fb653fc1e483c10a8e1d7c0ad886f05962a94168c7bd086d0b2e2ea85f90f72298452f42c98baa17e416482cb0c361ee48ec8b08859717542fc84450896111c46d88dd106622d42ba85470312056c01042c98bf207d42ea844508964764c2889c902b61ee42a3933b0c350ace102850b13790abe0fa8b0f138609ee92c86fb2c3a1d642258447089217dc2b988c30fae46fc2824259840a2bea0fac205089611240ea85fb032607d446387d5102e07bc1e5886d0baa087e2ed8ac2840b0acc10282af03ba09ec10f82590bca51dc9ba80d102b62b3c156c445089611241564259840a077412c827a840b0abc10f82050566163ca9a8ab884b3490c12c8f48855f0b2415985f904f6087c10282cb155e163c2f280b5055d0b2e16482b304f6087c102844508960b440ea82cb113e22dc2f280b526ea26b40ad858f0a8d0b2e0ee827b088a112416542d185920acc0ee827b088a112411d889b059713a406894768593087c2ed8ac685673cd457642af84f6087c222844b088e4dd40ad8547116620cc11d857303aa1d7c4d342598df61d64134423b889611243bf85f910d1087e11d8259043e2aac7d38a8c84d3112c22384490bee13f4aba857284c7112c22382688477087c157823b2a6a2b9211dd60b07fa17941028447089254d4314862d0476265455c85ed0a0e165c0fa88c311321f5c13184ff12d203bca4c8a2a855f087c79a953515e9087e13d80b505660abc102844b088e087c4d689b3228a582c4d1896d134e165c0ca841b1ed2479c2ba421f8c5a141c210821f057e2582159cf35016a26dc31684210a0e087ca5b8958855f3cd42fc8601016a26da156c5db050f13a432c8546850713dc166428193862584210821e84ff2af4b05898084fb111422485df29c2542a13dc259153d09162258447048909e69c394570afd09de0ce9665247e15d2139c21504e315b4b1c4259958e54d412c426b88fe1204320801108d5096612c956b04d509661388b0f13862c243bf86010f760962138c607292609aa05ec407241603640f180e1017909be222844b29e61cdc939426b9cce09aa136d2c70b061dac964426b84d62b6c2f28205156a163ca4b8aec84d72c3c3bf8adb1386180422285db089611240ea88691166151c0ad85450bca595488a8a4d0e6e2c2210fc0e9043d09a60cc944284cb4ba462b93ab246d098e2228447012212ca12fd3f30a8d09660ea844b0892177caaa821284ab17ec0fa923f300d02ee21580ba840b399c10289c284930cd44924245833222fc2ba4243aa161b9411ec92b114213ba11dc0b5139d08b62f1963e844f102c05d421f888e11242ff921903e1) (q (ReplayFast.packedGroup 6 0x98c54f427b8a22252213bc4151eb509be02a91a329d61e6a131c4150f7a056c2f9877f088a112c224826f04c6175c30d88db11ba21a444e84e70dae1e6c9ce8f2c84c7098c3118abd11ce060c3ed8ac9147509be20a87bd02b617cc285898104c62af40c18a3b07d63d6cba1887510f24654498880713b607143ac818909ee0b3496789ae840f081c88a8b08840f09bc54f817902b6013487280af04b22bb42f987a30efe590c10382c704ee2722103c0af0efe09642f9815b07fa05d4222955b25323cb412f820684ef075412f426f815e09643de90e484c71114225826284d35a2c3cd42458a2a25a211dc60b197210948ec9115021207f20c1c5eb0a521d540c1855e83eb035c02140d5881e2982057c04d01aa2c3c0fa8b09040a2bec3df85d90be202ba10fd50b065a5a6210ec60b0475080e29881a902e24dca0fbc8bb12a503565878aed2ab65434205949f01aa5a2c8ec41f595da29d454f40d58e8219f42228447152a03548a8404d84b201340fa81f7043a445410185ef088a112c0ad8179043e0c3455e421d809a07d410185ef03ee111422485150bae0b2c8ec420383ee2544285911502b605e44aa97b5055907de0fb8203043a0ed412c85ef048a25344a887bf0a161114224861b11aa23741348944848b17bc1018445089209bc545851504ee0754122861b11aa23744fa8269913a101ca9f84e8848b26ac3dc824515561d6492c86fb04d109de2f7877d03324d2a137c5ef0f7e02ba11ec445089208f4be3421d83ee0ed40bb8179040a087456b8a4715320c1c3dd8b0504f626f40ea85fb062908760bc8177043a056c101877d089611242f7830b04de0bdc546426f8bde111422584470a8e22cc45a883311ba53fc3ac824504de186c28a8948848b1efc3dc89ab2c3a2aaa10ec20515862a2c55e8395147507de10284450896259c5658b010a2a17bc2eb81f702b605e457098250a8d07de1028b010bae17bc28a8445089207dc30e88dd113a13a40698a0b080e077a0fbc2051602175c2f78515088a112416541f5809a08140fa960b2a12482421d955f07aa0f4c06d80d702de07dc1018acb0bae2c020fbc0d1040a1114225844903ee2c0456189bd13fe1df40ea85fb0dca21a444d84ee83ef034422584490bde07dc0ea82770efa0874434889b048909de2f78277150107de1c689c882df05bc188809703f107d602681f705aa476488a957d01ae05ac10f82f3067e26ccbe88311012e2b9496e8a6b0efe2a343af87bd03e90cfe88a91d902b60344222844b088e151c45988b910662284a7f833f11a626ba19fd1d901a21114be8830f0ebe234c533430f888a234c56742f3a22a056c10284450896111c56b89bd0a8e5f444598b0514ee20cc2fc875f0ae5087e102834d043e2b5a16ac20505aa174c2d485b11c5a46b418a8b0085ab0814222844b088e0b540ad817502d60bcc4e48b0115c20c442a39387150222cc58a88330ebe53fa179c2d502d605d40ad8445089611243be833f0a8e22cc45c883311420c3c06880df06ce26bc179899c86cf037c06b80d1040a0c4404b92dd071a09141b38ac2861f05ac0ba8205061e26f40e68386861f05dc0b5817502b6111c73f8189070e0c3c3df83b513550e1e1888ee6867f081456b89b306224e1c53582c715ca1d7c0fa42d5840a112c22382d515ae2b844d98abd0bde0cfcc2881df00422a3420381890f7e27ec2ba91e92a150cfe06d80d7067e0e3216ac20505aa2c0456189bd070e036c06b8367067e2a621c3c205088a112ca9581df148e101c39b89ff0a8a49c4a874367840a111422480d101b6035c06f809713fe1ec43728a1d09de596488042d5888a0d9c1c989c915962a941cc80d101b6035c04b87b125d2289c58a82d5070d0e66223844903c2077c01085bf07a606240ff80e50a1655da1c9c5ef0896111c1c6952b03be101c1c988bf0aea062401089ab13460e563df83068727111422588b52332151439b8a3b146627bc3df950a871b1df406880db01ae037c12180970f624ba41c68a8b159e1efc0fa875f14cd0e36222838113ea27ac50787bf070f234c63594a08703111422486e509de2284495950b13ca1efc5554243888a11244d5899d135e1efc1214367888a112c223844926ea61442df80d101b6035c06f833f139226744d786e509de226c4508833125653fc4f287593086273a19fc09705a507de026833f03ee0d362ea85d7157907de026833f03ee17ec1a6889b1166236c1b38acb06d7142c30e4367888a112c22491d9222a03440ad8547157a051c277434d8bf6075422584491dda21a219fc1f70bf607541028445089611245808ad71586445417485db02b6151c4598ee110d107de2fd81d5040a111422584490efa07dc8d6952b2c62174c068886911360ea4122821d13fe0bcc5614245888a11244fa82f3151508763be821c83ef1e343be85fb03aa0c547168245033a29ac0fb8a2e862b081456b81f7148d0c4607a80f100490c3e22589b314aa268a185c1d50efa1764185821d8f7e0872186c5470a22609213bc44b088e09da185ca8d03ee28ca0b4c33b082605a4ba04309885201b40fc43078bba09ba159c33b011507de3be8445089611242ee873703ed097e222844b0892175412f42638baa151c45a926c809b01344c5421d889611240ea93a083eb) (ReplayFast.packedGroup 6 0x8062eb8eaa83b702c4bf741d98d524804243807b26d5066637687a082ef101c057c0df03cd01ae0ed818104c60424035807b03b1013630580430401001e1028afb009a02bc0bb804d015e0bcc00380af03322c2410782070216081422285110a4242d2107c007015e08740cc8b09041e14440858280841f44548ec957d2af205ac062802508f208520ccc007161202bc0268177015e01340cc827b0332083c1da894c841f17ac8d691d9222a06e4057804d088a111ca5e817d05d20edc1da89d52902083c51989f50b32085c54484792219066610e80af009a1ef412182450be61dfc4b0834d23b24454222817d05d211e476f81990caa6052122c5eb088a0a0ca5e91ad222a47640be82e900ea02041db94811f12423483b824f13c5090e0578214843b2c3c0268007015e2c2410a821d047b2a54a8686a5044108762f897d104fa07548ec950d2d161b5caad872b01a244540ad84450896112477090c30c2e186443493d31166087455e4221952a1b3405f421d888a112c2ea854c842b5434222844723b25a2c859420784de593c134886e831b02c48ec40af800e55ac5844007809a081c00380af02ef08744c540af8bb21e343be80af0f7e185454f898b089611242cf859502ee085453a89b7031a29c210ac44b0892273c542818d83aa1af492a40afa28a17a42ec878d0efa112c22480af23c603440c6859f0b2a05dc10a89cf03aa17d4434889b061d085653a89b71dfe17d40cc8a71101e49520c6c99514ea261477f87250bde06644b68977101e59920bbc2e502ed02be057898b0f1a167c2ca817715da183406487690a5209e42c041779572032457a40afa28a17643be844b089202bc4e78aab14b207542fa841310d22a0a057c0af0bb21df42258449031a07542fa8869033221d44078177130a59944bb418d92da16544db41778b2a084c54940af8bb21df441f81890be2270c10a8413153d001e0038ac715b64824b05955f01a22a7c2ec87bf047a1b945024007800e0ed454f40078bb21efc003815b02ee2934222844b0e6e53cc938854c800f013410380af158e1efc1f785990a6a17643be8445089618dc2248007124624ac49788a10fb606341218ef5217e0884434943b0c2642142748f3f0775090e3c682450d06090c237871d00a2077c0f083d30b7e1eca122c4452185090e341846f2f821d5a110c445088e433c85f824321cd06362cc85d90efa1114225844708921cac39b853f031a3ab481788690c2613a481880d1096a54ac51b40078a6a001c31b8635088e542c3c994f30e5614fc0c6902f287640a4110922711ea1acc81a8243896e410a057c7bf015e53cc1d78a58815f2b1c2ec84450896248c494892b116e22840578a0f080e090ca9581df058e2962121c4450892034406f824509d102be2c68af50b322ae43df8431158e17643be844b08920e04057969d01a2184c4b4952b10d20084056824c840f17643be804d088a17cc3dc820715da16542c682cb04e60bdc55e827f05aa451490481791516090c51d89f7082a3b7c756833b2566267c1bb8ed485ef176457682cb0f460bcc904960b2abe03441c08a0485e72bb42c68ada85ab2af44d7895102df10ecaaf83d507a6036c06b816e859716544c54273889611240ea886704e509ee1da827a858f056c39b854c84e71084139428392b216344aa427d936e16344d9427b9526163454642438f7217cc2ec877d0896112443488db12a5081e10387b90be617643be844b089209ecb05843b2412557cb6f83d307d2034439595730f26248c43481d5048509ee10387b90be6013456d827b034a55ccabc802107a6103421483af04fa01ec08180c503ca170496387590f5224d449d9199117653cc4a9894884fb1ee42f9844b088e11242c387590f5224d47728a7284f709f41d787b90be617643be828311b6248c31094f304f509f62cc87b90be6176416582c704f90a0e2258449050509f63dc85d9088a111c13e81d51dca3b7c12684b9135909f63dc85f30bb21df4225844910d209f2165c17702da54ac05881a70142074a126c44508960f241e081d5079e268c4d594f30e6e248c494885910a622dc2a6815b03a60edc0c487f706f6269c4cc824d07390b1e3be844b08920ea413e828390d207544e1427d924653cc5264021804255e40ba816b062109663819742840f01344c5859f0b36081c56d421d8b362b6a103c7b90be617643be844b089208740ea842110d2213446d8935101e081c310421d8f1a087420d89a70192298a10ec259043a270a12cc5290bd21ee42f985d90f1a1df4225844904b221d443b887d126221a48cc88bb0f520f043c987590e56157c0c0827d1d5626ba13ec5290c164b3c13193dd008509668a28259019228dc7ad8a888193182c8a285290bd209f48cd81e30aba07843a683d307b211942a881fd0192010a13ec60b0a5205cc0c0826327ba010c012847903b1098e30585290bd207ec0ff8f0500860f7c997425993463d6c4d5420785061eaa057c6e504f901360578259040e013212fc407297100860d295732af200841ed83d301ea078cac080b083eb182c18881fb03ea3c12103c7b90efe17642f982f8809b01345768207015e09641318b090476270cb5a81d50be61dfc4c58adb2e76097c0b08a4c855b3acc30d42639612081c0578259222a))) (q (ReplayFast.packedGroup 6 0x1e6c322805688970174048973b2d6a44442f591e33002124c048805d07fe06c42f591e32a725cecb0291152d6a12bc888955b171e530416b97df07661ddc3b99713089609047cf8c211932329c07389708967380cbd844af803a00440c344ad808e3a9211fc5eb047d12ae60784a18b36390a24bcc0b0b3638fa24ad0cb03ad124e04883b500ba024412ad57d0bd64dd43c296b52e760954888814d25b9083e35f820e8123382c02e8091171e38c4ab58e672a1a38fc63f86d70bb6104cb3f880f113a5ed4a81448b82c22832242c409293d0ef62148ec685ff10440c883bd03d6204c8ca8759108221d417f87ae8907054c18e4475abea0182237c5d70b32115c30e8eb309d511b6030981c888f17542eb8e2887bf39c431040918122393215bc7dd07d6104414782b72f790e8e070802481230e8c04882f788ea382a048cb8f07463944705841501220bdc699974110fa22ec0aa8e3081230f7c1d18091171e0f647058e51087e0ebc718815511ce1f6c7058ac91b650f7e5c7846f07472e3c288805d0bd62e3c1d1823f810608fa1d1d7d118fe0e8c6c097b512fd08fe215840b0f0a053eb9d955b2a1a1d043a3869716220e141b7980110dd020eafa80c12b5e020c3b3981c8123024402e911523b255f402e980108165ceca4f8186821305840e240919c9a2e3c23684470122382c728841508ea2e3c718815511ce1f6c7ad83ad1b6502465c7846d074610ac14a832900ba144451c80911c625f4463f911523b255f420985f5029e2bcc37d83df01d23b8a048c05d171e11b41d1842b052a28e428885eb088e092c194840917d644548ec957d029e03645798025019608fcb7c80010a3e0c748488f8d021201ec048904b11c6431223dc08f038d00a637686eb005111b67268b8f0a2211b47da446f9c1611bc23ac7bd1ca111be6c081ab1ca111b6a0a805c8783239c1f58a2285ef0f04699405d80ba0ed417b4461a39e0dba17bc2f700ba2e3c1db8447888e382a225cd810666333a1ecc429052a101c22e803d061201b404b972103fd00f60cf816b00790f0619d8e0a8747360419a8e0a86ab0e8c49b42f79c9e01741da835505ee54d470583cf171e0f6405e83c086db17742ef8e2885ef112c17b83cf1c150bde225835500ba2e3c1b682f71a650db65c78e0b06da21ec3fa83d90bca462406880332526068c28390ff26dd112ea9a835588960d540928b8e86ab382c1aa840f1bc10d561aa8b8e867f105419f445d880e5fca1aac7bf07de0d5421c43c19a665244718439987320f0222ac5d90c4247aca8542cf901a494a161c2c3059e0f9a229c3b51c15112e1da805d80ba393a224c3bd03d61d644099195137e210443a82ff8df60bfa1dec413032207ac408919510ba21d41de438d8a1a03a41c643018602204c3eb97a680bb017460543a588260fbcbcb843886ef1d8c39a83a480bb01741bb8b8f1c6234ccb388de1114a1f6cbb843d987de10fc1ec8438888f0cf466744458bfa5d0a1ecc3d910e90f8620a840f1bc90f668ca843f07bd017602e837702420f641f083cf06ee0f64090805d07c211120acc159004911161f78e5118fe5d446f0443f882a104c64143f58e2a0f8e3b183a5919e0e921f0cb8f0c0a554c7188c7f0df603a42ff84d30a1a104c8d0967e85cb104c17243dfacfe31fa1ecc12100ba02f62f280bc879f1eec7284007800e18fa1e5c0070f4d0f2600384d68787001c3e743c1800e23321d4c00711d50e9600388708733001c3e64397800e1d8202ec377171e048402e8e311b025abc699405d971e0e5c1f78c7f1b021074073833500ba00aa1cbc607171e179420381e52daa10b47188d811ca20e4e3dd816486ef0ddc605407380e63afa1bbc3771c16048480c815b2a6a0ff45c78393084631fc22183471ca2333c015808f2f250e560df9056872754d45c78c7f020a1c3c4c683a4871b20e41664381a8821f1c8dd4377824202d47054121824239321bad1990efa5f1c93585b106e90db6b39972b1b09048672781210f7e2e3c4a988e70fb60d321b3c41505a10d36739802a867f10446c241218242382a18ac0d108aa13a217fd6fd05fd0c3e19a8411051e595cb1b41b3adb606ca186c7bf1c150c2e4c99672860f3a7464f42f986c652ea090c1211c990596bd388ad29410486605812102ca2e3c1fe83b301fa14445c7851f1f1a023c667416582423d847278b8f05e617646c081651ca10bde6c0919f1ca10bce3dc8e50835714440d54121971e04945c78e4f0bb231fc75c81211c150b962078c5485ab176422942cbac5a378a140c7bf06aa59ca090ce4d050231fc6058e4f05962e3c1a385d907fa0482165c3fd28fd0b1e19c9778850331fc6058d810bea2e3c718851505020ecc66741218bea333c6f0808f0832064492a851101d21cc4b9988130b36056c3fa8e3f024217a4b56428383221cc2140c0e7083a023c199962884ff1ee4727427daa66090403e92dc84f724c4b7f4109a22a04248ec42798e06142ca524273901e20443f6885d2f8909be2f9850b09a6494c0778703234109a6574925482a7054c122424d882a0fb4a50832d2319081e2ec8206848b01f40d942438ea60db435192f52c31087628582158e063b72107c47b0999081ea8591eb1d550816210877f03aa4654498839710c900c6114948f0061) (q (ReplayFast.packedGroup 6 0x3522271cbcf17922f042718bc28a7f05442eb85f1043a3aac47387db159214fc21b410d818a52242e2840701be077c0a8842d25d24e1c08680410352014c02a857d0a76185432581330dde01ca344ce7319b919b620885d70be259b475544e9865a2eea197c3310775080e30e956f065d07d601c97291d5207d42748d5c83eb3aa434485f1007207d408b866d16f6115459e41f580723aa408b8ea900725ca45f7820303ea436a344c03917de0314a6481511d521a246ff8dfd1bea366c2cd87d28d135ca408b820382a217c4755820311b624c4a508d62865f034c19782e289d337fc2748687883e3d02342c36329350d061f6879e83eb182c29481f527ba03d409682ae843f0fbc10f4263ae0260040c342039b921a1470b41f58bd2182c13180db1e090546305820302a2036c06b8311008607ea0a8c60b040607d41c3804306220d0201cd1d9081617ac0a89701293e04a401c445188a25282342ce07162636820fac40302fe077a0a8c60b0f0a54342f591d92afa380c0a881f48cdf358c1978d128cdb19b40d58d6519be19bc6ae46738a162dd2337c5f108a90d060ff83dd06823c12336ce171ace3454a9d8dfe8cd756ac19d8ce8846308c4029804f10dd19a601c91d88ccf06d45304129818a5304094466596ae03bc597466188361992026d533009918c63818b488013182400441298252031453a8661098218c2330c0c514ea04a411d86608c6304a431842838b360a0a026d7230099199620f8b488c5f47ec3174663afb25ad46ad4661965a2d4c5cb826f1705197e3b586ae8cb73a8c7c646598be252ca16dcafd05b5195e33a976285334bd414c458b8b82162a026d70700990a6614c870c8ca300d43c44649975a166c66440eb81d203ac61d463f99b21ee466b463d8f7238e231dc1ab1af518e6320939a8c675124b794615a90e0b7a230c08f08c115462ec85d717fd13c62fa8e990dfd11867cf8ee91f2e3e72129d1471f8e094c8964129818a0eac06286110a22147ca608461020a5e6c30596430251118665c8550848f108c1fd84f113be091c8e791cd25022ac2123c423052a091c278801d08c103febef80ff030d16f6170868105b50e8e30885110c29033e01283a3019d15662ec85d71ae914ae2ec85d71c7113fe8ea97b889d337f43dc8dfe892b05842cd84950c39138620983350c71031602280c516f21ef45c18b970c123aa4ab08769165a2d4c2cf84db89a603bcb0a44c996f21efc5ca41178c761ef43df8e58818b045c2ac80c5008a1844242863b1d5255840ebc51f0c65045e02287bf0f7a031424285bd1cb1031608b86110a3e144402284e90c765cec02281170a22184428f84e90c7617acaad950d01821cac36b80c505d213846fd8c651c2a075c07497690a56204c2c387d708e213fa062c63b2a1a1bac2f584e10f0a182c06284da83af5fd42888e051bf636745f785f102c2166c30e88dd11be227445a880710d6075c6f984c9196513a675495610c65045e02287bf0f7a16f472c973b008a1efc3de85bd1cb2102471d84e9022e3224209967f101e22742f5950d0dae598ca814117808a1ef42de8dbd0f7e396471d8e4909d214441f585f109c2556ca8680c50e561b5c60b81610b36187446e88df11ce214444e88070fb65984a8181c9078a045c21945bd8c22147c2888ea92ac216f231dce150f72384a31cd68d0dfd18de4038fb28acb03bc2b246359c0a166c5f74633820a401407480eb1861011602286318c22147c2cf90da8c4f14a42c0807f25b1185e19a833d19391856082851f0aa1184e20a840f18b9173e308968689ff17c4269850b09fd173607796928b7b04142a845a9a85a0b7a136c1a50c1609b22d3cf3b0c4116962d285a7091e39e22d3d0c909523e2a2d2d0b3217212747c4419988121d1c0cc45a3974e16862cd8c788b3f142c5c1429985320b822c4c787052a28b22c1c50b170915fe2098f288afb1904322864306de497a2bdc40703c515962fa967c8a8b1da430485448aa306dc802453ba62214ec386454581c215142c0452b834e06842a844db8a564442066c6d3019a136a2b0c7b30f6a548cae945598a2a37ea2a8c3a323b113862f584e08a9f0dbc32692fa85a3105447387db05a1153620a85f314c1152eb1a88e70fb61054585454795365354b6f45458b824622264c4770d8213222a0c415083e32d2070c0d901c114fe1f78dbe8a770dbcb7140e181c2010a1a0c5c3019d089614a8341044914de909945723a114c66d38f5d1c5514ae01185312919089620382248a4f0facb8244df834e137a1d1c0d9074513a62ea84e88a43175c71d45178baa175c71545059bfa37d4a798d9a89f72b2462340458c22147c02244f79ce6353a27ac6110a2a5a1a279c60b085207fc0fe81a900d913be2ea85d718dd13ae3b9955a89d3175c71744e78e6e31ba271c73703090efe11a839c8017534c99e800a85fb0efc17e44e18ed6030226fc1a10049135e64484d58f72321a268c50b170d131e0cd8b96898b17c42858048847b1da411e858689832e5c3dc8b94897f29d45cb4279883e09e225ccc170f723052094c4252e2e101c08196d5002604a4c28406b880e17a48c4806b03c5031622e9579034a161c2c292c700f6170401280c523110ab6156918e8897112c1da809089270f9c02bc38528d2) (ReplayFast.packedGroup 6 0x17d492a8d548cdb1844336466f9776542c60a42f1a14a424c17890e08cdb146c86d4659982e166c72446558a2a1342323c50b0c32018c33686472d6a19642eb85f30c42236c49891950d0e19bc2cd86548cdf30ccb848d508cb3175c2f8862111b6465432c466d8476018a335c5d70d0d196632c8d8e8c8f191c46d86658be2080232cd2531911195632a92532942322232acc3730463552323c931232a2f3492994a11751186653a80628c2b145458d4613888604cc65c45cd87da0fbc69445c58a2219ca075c0eb0cc9033e55980ce8b5b1ef4a744255876a09520edc01503b5169e3be8f428a4317bc29045a18cde167e085866a8b17142c32c45818a22167a2bec58d1ed515962c88eee842b106c10a453b822e48f21fdc4130c25043e094844a80df01bc08742db852a108c1a183fb05b514c62168eae878f0fb41e345218baa3d5a27bc58d0c8d116e2f98abe88b31654c134215832a3da20e5c5e11cd503b62fd8eb0819310442078d4e80c7018c32a81cb01da0854064844f8f7e38e2064c215039603b40648d731c721f0492940c98192072c63942ff8bb2116210ac0ed089e018c0e580c90a221ef430c850715ce31cc2cf8d731c76494c0778609152a0c944098811232a1bec6e983d307ba210440388750322527c17f8215038e0ca41968cc7010a349c8ef943b1435113e0e580c900c617c45738c731ae6494c22791951c76236c19289a107a6527c715445987de2982064c1cb0192018c2888b82819300e40e580ed01921ef43df8ea91c7903266b98e390822054406485308793144426843998f7a38ea1b4c411082a35da17ecc673046371a0e5c50b00c503b603180c58a1637ea031c06301da072c3df8d8d00c6072c3de80ed1b1e03b4062832507a61034a4f97eb179a30dc6bd859b0731072e6b180ed80c6031407681cb022e072c3df8c870ed2182426d8e38842b1044198823505fa10ca0e5c7bd042a322460b8e3b2ad6175c2fa84111c92166c2f5955b2a1a1cc4278861d2e021cac36b818f11ba237c4738dbd10a2227445a88070fb60fac0b0886b0866072c1bf81c906620cb49414215842a0f241b443f58bea3a9a1e4c32507a6527c3b486090822145c1cc859b09b638aa1ccc731032200aa1b4c7690c12136c5fe4215974e0c941e9949f0b420c941e9949f09de0c941e9949f18b231e478a88512ab65cec395848b188d03b603180ed022e0314304876918ca136c6fd418381a228f2076cdfb030603b41378e1481db060c20e80c501da0c941e9949f2fea08546e082831be908563b4860909b5060e0628c6481db2e845f380ed04de2fca076c60917421da426d4063818a159c2be82150a76018c2ac80ed030617d4209862111b62374473919523321f6c92a8ac907323b74a74869306d235245098d452f8e5c0c1d4c6d90dbe0fd21b4c55929d23b7434985f50c42236c8ca925511ba46642b3973506d235d450c8d6d2f8e5c0c36487330e2a0f24b2843698ab253a476e86930efe104c2fa862111b646540f7818b11ce1f6c564925511ba46640ea85671b1a0fbcbe397030db21b7c38a8763122e0da41d4820910c90e662ac85f50c42239c3ed82131b21060e2ac8c3b304230e2076cbcf17a22e6c2f985a680c714ec10a857d0aca018c2eb8d7280c72f3420985f50c42239c3ed8ac91a8e104c2fa862111b646540f7818b2d26018c46e85eb0306602c36b8d8f1dba53a46b986930efe22740ea84d301da537c37e8a1f1af6213438c8398842b15f406282150a42113c2eb8c72842b13dc2be80c50b9a0854644439988b611641cc421d8bae08722bec53b0aca17d42be85810ab2188446d88e7232a1f6c5e6962d0426355a2c0c57d0aca14ec30487690b9a16b47168529107e06242c0847101de58222bec57d0aca0c941e9949f17fa374c71581910baa24022bec53b0aca104c2fa85d70c42236c47391950fb6162cb168ac90afa5cec6a1458b8afa14ec2b284130bea175c31088db232a07bc0c488e70fb6229c3048769152a2f0c37d852709a62f0427e970108e2162a2bec5650bae173429d4565818a31cc0628c370a7603142f885d70c42239c3ed8411065e2b2461183ad188d15166e3950b19fd14ee06284f71aba30c42fa8bc50bae188446d919524aa353227bc0c51bf617c42eb862111b646549298c6489c7175c20e8564849b2cdc5a684e316ad07d622a950b0dca16d4a45410d8bae17545fc40c5818a00e47548116818b00e40fa810d0a7603146bb8d750ab217cc27b40c58be203142a286210bb234a41268e3c8a8b236c47389310fb652841a08d2a818b17c420880c50a8a188446d88e712621f6ca508ac902a236aa2a2d4c91c5914ee086803903ea14ec6ba85590be213de31088e70fb613da29dc10d007207d429d85f10afa17641f785448afb17c4208860b1a520fb41968341249621d43b480410b5a38b445386fb0a5253b427e45458822492c1968d268a7710b4062840702a24ba402081a90a761a942a244e38be61152086c10d03ea00e427185d70be23aac47387db0afa1154344457d99d6355c29fc3ed2e09138e08681f50072175c2f8866d1d560fbc1f681b511ce05443ed8b45066a461c685410d83ea00e42eb80c5299205440868d590a7e138c2be887d1176188431185f31c0115f65648d431ce6)))) (q (q (ReplayFast.packedGroup 6 0x53c5d342cd864a12e2014c673029e305c16681290052053c00786110f7a12e430a8bbb17de0ffca8a83ab175a2f4ca8e82172d790b360a78c170052053c00787bd097252545f740298bea053c2eb836b005204a430a862111ce1f6c1668bf3163a2b545df42cd8bea188409482cc8053053c60b814f06320dac01482cd97762fbc0a0c3ed05a100a60a7831911b624c4b1c87592a5e1bec8ca82cd01ca571c0c4836b001e184414a834515a20f6c1e984bf0a5e037c34a91c5028200a428d84770b0d14be2978728897f0c6446d9195059a039400789312a5e1bec56883d3068a23748cc85d701be471436b838d982a5f1c5f7436b829e192430a86490b9d0c662fa85d715ce1882131c33b07da21fa0a0d1951262486c52583190282099c31a414f801e55840a786590cd6053c32c836b0bae003c26b96b507fe0eaca8a8b2d0a2a32242f984be829f003cab0865906d604a4308814f0a76102c2f591d92afa4454a4f8262840734fc3de8d12829f053c28a85f506d604a42eb800f071a5ad41ff951507561a6428a85f50bae0fd430e950d0b361b5c66482031b591ade24a8c928d3333e434c8c90871b053c28a865906d604a400786b5071a594c31f83fd2a290e362fa838d0fe51ad690e8d3e829f19641b5814f0d672de43de8b96829f0dac0948659001e13041ff87850846053a358cc2d0d531b9464346598cb219ceab0800e8cd35ad41d586688cb30dac33986590a2a2cb232cc67319120dac09485d70be6188447387db165a1aa4632865918591aa6007836b02522cb42eb85f30c4223843fa88dd23321a2c616840b2ca65454611467386d616043394699892a34ba339c5d70bea0fd43104659882a009a31ac931232a571c52581892de5132e6f784551a190dae0079561099619242eb86110ce619ac29d85f50816527c31a87bd0cb20daa339c4cb0c92236c8ca866b0cab17d433944cb8cca1954265800f2ac21a622dec40701be0d148e285bd0ddd1a6647387db11ba466401597050d320fb4616469987f62b2462385d7080e037c1a291c50d2a1b5cbe38c87071621ba2dec407052a037c2de4695852a286a347c18102e603de07980f7004919b60628e1308aa344a335cc650f7a322231ac5d70c6a0daa32ac4cb0c923192265c5f509960802324cf63001d191e1a591f88c330d2c30c462f985a39b46434619852a07d2295c3fd30564a7c05842db81be0b6a278c5f506b1132e2fa83f591b60e368ca867286fb105c11a881e85e30d8c1be806390aa0136450918e801f018c53a804d00c6003c6c78bcd2d6a35ec2cd85f304765cec61b8d471d3e3552007c04d001e363c3dc8d8c84df0ca41c6420381a60ce4b2987d90575013602685d50bae018c10196b51c55080e295804d80c629d402682f1040630045c3826f00c65ad41e48e2f0b3613c411d8c768407013460b83f500c60134178826f09963bdcb5a820289975ad40948655099613c411d8c2e87eb01341788b96840708ec63d859b0a2a17c4101426f809a38ec1788129009a003c03184c107ea09bc64444e38dca39621facef71a7d0bc630c82f1009a38ea1e8c1911e650bc60318a7505e2013403183d1047632221e8c06305e2013428583f52d6a1962178c04d00c60bc4026800f00c629d41e88c89084a182ca65971707661bd4120863f1cb234fc6f686e51d190f460318a75001e12e402683d10dea138c1a9863f1cb234fc3728ded032208d4828951f212d138e72c8d3f0dca0ecc854832b19b10f4620e8a75097239642fa81d51bda495440a83ab06a237b43be8dbd07e60d8c1e8828d09c5184e19597788b730f74271c3b303e913562fa8e9686b3166c74f404d809a003c2f987b900c62ff471c96b51c56166c6e98359047631ca1acd6b51c563a7cb9d8da685070eac6d3404d80c60ecc031800f009a0d6411d804d0252018c0078359083e17cc2c0828316362e9c77b8bba85075ad4b9d802b05062cb425fcc2318f21254623428385062e2477b8d2e86b304a43dc87a3098234f477b84d504df0ecc1ac9398809b018c1d98063097e5ad41ff826f084a532c309844319720eac026812f2a3a142c86a865b0c9109be3d1870f2d6a3f2c1378c230b4631643818235225512fe20f800f0f721e8c3bf80630c7e09bc26a94cb19720eac6f58d3d01ca36ec269850b0e060a3c19583f106c616e20fac3fd01be286c48f9850801f07d4007806305e329d471d41f5801e35cc0d4c7030f461c3c87c400f8a16191c0d482f1001e034c6c680738bae07d2007c1a9001e04a4323806314ea01ca178c1a9001e04a467441a9801e191c031866b035229d4178953b1cb10bc653a824d825234fa0d4c66b097d02a65ca950b168501ce1268b5480874a9c0ef400f8cda018c1fe82f109c6191c61b84250c1632e407881fd02a202dc02181a90152036c0f298510b82208c31780730766003c64e407386a204cc37a807285e3138c031868f05e11a4646e91990d151a3e53a868f197204cc86d46878e063222178c06314ea138c2eb868f0e1e0bc434886870cb11a46336806309c629d434784250c1607f465c80f1008602a4294862f0bae0ecc007868719b10bc621282f107660132347c5d70d0e3222345cc872a1630b2344c8db114e162a339d2550055138e27185d70bea188446d9195179a) (q (ReplayFast.packedGroup 6 0x49a197c26708620d9c0488b570bde165430f88e70fb60cbc1d68b3486cf101c06f80290bde16543e5861f11be201c644971503be056c0b88fb3070d00a606f9677080e379472180290b3652f4729971503be39cc0ad817110f218dc1c3427784ee099e206840f1ab20fec5b88295068a03e406f8127063a1a54133813c84ef175c13b85ef0b2a29841f783eb1b7e52f45b24277971e36dca5e94c91ca6252c721403980fa10c401c810b001a02442eb85150a9a16b201cc07d0072175c30c4039807209dc03e800d06ce21f445d91450a950d9e1b38d3287330e64672403984ee01f400683a90bae125c2ca8f2b0ebe2db42eb85951e561d7c20a8ca50df600e43118c5915b23552311c5d70b2a3cac3af963511ce1f6c19783ad1951125ea5e8b8e868f125c1a3454b8bae152a1d4c27700fa10c42eb800d075202442ca8f2b0ebe2db21d4c5d7075218662ca8f2b0a9b1d7c01543a98bae037cb3b83a910fa22ec2a5c4972c690ea61a68e4e84ef01f41d4815511ce1f6c13b85d70a2a0034218810b012216b43af8d96875301f400683a90a9618645b08595297a15341f68cf88a9b175c2a646199b66152e2f9827709e721f445d8200875301f42eb800d07521654b1a88e70fb609dc6dd85d70a950ea628585f30bae16b43108edd0d26237447391990fb609dc5208db507de39cc3ca83a90f2501f603e84f31c2901f603e84f30c31125628a85d72ca612546984619801a112c5cb85d70bde165430f88df100e182c1d98cd88c17023c27b808f0bce31740c981c68bcf065423d44f380fa13ca2c3c16108b116161938697242d154e46d88dd126246647b78b3b2a162dba297c75f29e114aea508b5289ef07240e3815b03120b4a279c00d0896175c2f985950c3e132e46d8931097f3dbc015407d80fa385400684bf07f239442ca85ef0bae34fc2858e6d0c36396446e85eb23b222740689783231d12fe2eb800d1bda39446448595304501f600685f300fa00ac7058f6f0ebe5e2c0ca89371b3a1f548a291b31c0912866318e8b1b850fe621280df291261442df9717010e07f21ccd50b1b0501f600683990bae00ac20d83f90056175c2858ed10df626341a5888b0f620eac08a85bf1d3a01f49ba852b254d11de674950b1b190e66006839885b70b6c1d98618873317cc2eb802b08360e641fcc5950ebe58821ccc5d718fe608c92a84970732203ca648e4f23320f6ea858d32878350d40d94399ad6a125a1a3cc7f30463782192c1fb2bf204f2153c50b08a1070e285875f09ed049e07c96830f6103f6abe92a7222901ce61f97c318c100e621087ca805312846f298231905003e20e87ca801b00340148bfc801b00a400781c3001e558401c812901fa00a4039800d024e0c941f682a71c750c960948d26854f17cc1ed4127881617ac3c285292e6a1d242f3924505aa156cac386f30d9e154c30583f90731003601480fd00e600e409485cd001a38b41e085f31c75003601480fd007204a41a3800d00e710542078dd6801b00a407e80390252173421b887d1176003471e8953170d003607e80292e6a00e409485cd086e21f445d887b0fea21dc8cc885110ea24c4039800f0efe17cc4ed87ab0eb21bec006872b14ae37545c28d291b520d8c506833b0a22253c1bd86230b6207043f682a7024d00e60079561064a003c4f380fd005200e469583ed073100e6007802901fa0c944f385f308ee0fb416a8c2b2e6a00e44d08d2088ef00a407e800f13ce0fe6015975118e50d1e1a385cd086e21d48ca865518e50f6e28b83c194c2166c7154399868e31dc3898dd6868f10542098c76864b003c4f3800f01fa00a4a5e829501be101c1a282e10dae0604ac28e3885ab0fb41f58cf28303103c2098c50801b182c21485e92e6a466c2c2862703020034036829b2a8e0ee2126d729304637020e1d561073203f601480731bf500e601c88da80e700a45fe800f00e6279c014861117060ff42c0851f076603f4663808f1f1901ce00784230052192412685f303861ee40398e3917060d1cb5a83ab198e38ac28b8da70b021252126ca75005238ea0e1c649005231cc5c185f30b020b540e18e392d6a145a039c5f30f720fe471c8c731b4e5ad471583591ba500e68ca92551ba500a601c80290c16003c4458580807301cc0148039049a3aa4166cc170f7a2fba126c0730072003c014842904760b3201cc611005201cc126803906333aa429d424d805208ec53a8611001e00a4305888b0a3e04a403986f509821ad41e086e521ad01ce01480730632003c12684f316365244abe8c14849b04a45dd407380e6003c01493430df64e1c07285f10d120802039c50b00e60c642eb8325049a0fb45cb833b142e37b2192c0730bae17cc31088e70fb60c941b3c3ed06cd0c9603985d70be6188447387db04ee0c640948325089a32441d68cf886d7148c434407386321604014807304763854014831900e60dac1ed80d302aa237444e8f1087b708ec5bc436b847604a4689432582522d0a039c3190052003c308832506d6034c0398e1307830ff41d9851f01fa3e340478cd686d70c6419281291a2604a4014800f0c220ff41d9851f01fa3e340478c90864b04a437a86111e7a3a1a18cc0290c16222c00742d18be2080492384ca829f17c41e0820080c7018c50640298052) (ReplayFast.packedGroup 6 0x36b410a802a85e7556c39582f32e765ad41e8cc4718f25f0c4598859042a3162100c5eb05b6606417b844b18fe5cecb5a9375292a056c6c08de10402107c1e8432383ea17ac006800f05b660642eb83db06461454226948909a11256b80880f1c0a367445a97c2889b556c39585eb29122cb4b9d848508422d845c481611e450c8eaad872b0bd6113419184852e02381c2c38da086471134aad872b0c3a236c46e9195116a0c8cb9d84850907312cbe18c7a86475434aad867d0e56589cac6840d083a0394b9d84850e8211dc1a18295064511de6bf97c31a951136aad872b05e65cec24283e1988e161c63c43dba912112a1e0d6b51c910bce0c984210e610b6e2ca859b05ee5ad471f41f5801a606400784d704fe16540c981f50a16184429d83fd0bae187439888e1081a107421087f51b1e545431f82db0c8e130216dd6530d6907d600786110a760b6c28a84c106a247e41d983dd075607d216dc00f0c2214ec1fe84d7001a09fc0c985953032175c30e873111be107421088071b1e0b6ca8a84c10c1618fa13fc27f05e6394a1dfc74f03cd0ea62858ea686b306543af91b2869b479c8d9434796ca594c65142fd9b622e3424a8cca859733f45a386b71a61013602688b8848b1d7c7924201b032320c7218de506b236da039c8070bcd00a640a893b1825003e168800d0052003c03982cb2fa208042eb81f311ba4664be8860d048a222c1a68d3d00565dc40544245afa20d342eb81f311ba466423b83411a79080630684310122222c12285f1040247ac1ed42cb801a003c03985d7059616540f988db11ba465445a98070c5e102cb9d949f2ab61cac27d840f187a5f0c62942cb8bae199446e919907b6393c205949f068d091669a83411b0501ce00780290bae0034039824510fa22ec0f982ca848b0034014800f00e6101c2eb82cb0bde165430f88db114e00b417e82950b120eec194824501ca5df42c542fdafa20bf41a68d8c85fb5f441a683bb066a2e52165c431005a0242039c00f001a0b4403980df23b20b2a039c00f0862003430880910a3e160403942cb8596175c2f785950c3e236c8ca9807069a321a165c0df080e175c2f8820111b623748ca919905fa36041a291c50dae5f1c16542fd8be2080446d919505f907ce2f781f286cf04ac8ec42cb85963202197c5a12b590bf69298c7e805b101c06f802c85a317c42794253925a22ec3324245885a120c9b54211885a1e1c14a96db068a03e49b58245063906ce3958211231d01ce2ca90d4801f003c08584f480b72354643400f80b600a40068073001e06cc2ca85d7036617bc30f88db114e4e1c269850b01ca5df4280400f84a65cec007425380e6016c2eb800d1c1617bc2ca861f11ba46642eb82d080e70eac007c05b00520034007807303665f4412941b39a1e5f4470685f1040d01ce2eb805b001e06cc2f785950c3e237445a82fd08160034a4f955b0e5606c40398595032641b217ec1b300b6003c12942d185fa1514a8598231851094e2f7866c8367003402d800f1c1504262fa8206801f00a47b0800e80db60a4723400f801a18440078b8f0b2a147c2c0917a801f0ff4014807d00da526403e85d70bde165430f88dd23321a2c007850b1b1a1154674407d87fa109c3c3950d222a4764a4a811925ea4e8c783952307cd01b600683fd0be20804a4c88db11ba46548cc839924a61a2a016d2e9270e3a7401681de80cb105c1df405b80b60eac01487870bae0034032809116ce1654c118b29085a18349749717275606ccb4740658052175c006806d1c1617bc2ca861f11be201c6e2819525d201f41a2834f11fe32cc0e38085085a4fec032961c80fb10b43c3807d052a03e41e0407d875a01f205bc4010f0e1d2cb0c95f50dd63c7203ec8ff0bae382c2f785950c3e237c403807d1966071c042825280fb06546e2406d801a06c4036807d032a415a03ecc4d0326415a02dc0290bae003402d840700fa17bc2ca861f11be201c1688b6716b60654c11810916522ddc216860d016d0b462eb859500863714c118c6480fb2e3c036804381be101c97494c91d3a010a036c5d70a16128202dd4c10052003403692770bae3d842ca85ef0c3e236c8ca842703622c8c00783b3164e2c7cb34819500b501b693b8b8e807317d45288200805301f401c8029001a10c408580910a2a589447387db00da0eec112c33b1a7d01b603e8029001a10c408580910a2a589447387db089a175c076803905a20cbc644834d080e0a542148c9b0776336472c8329044a088c3c291912db61bb40368322865f1454b1288e70fb636f418ac52700550b46218810b01221454b1288e70fb60eec19a8d8e83cf17a40f383150ac500a601c807d0bae003401482d11ca217bc2ca861f11b6237c4739195100e1f6cc03832f06ce0ea45a3853f16e10ea6214859501f207e40ff81890b7e3dc4b2a4367985e14fc62e432f9ab217bc2ca861f11be201c53083ed07de34346a081952e710b4621885d704ce0b440488b710bde165406a42d1865e099c2eb83670bde1654530861f07f6237c40387b10312142cb9c82d086cf0f846f2843710ea21f48ca88bb2c5a320c44585ed04010cbe13385d71ab239442f782778b2a2982133c3ed07d633f2014c5d704ce09dc1978b97052a037c01483450f9646f464481278852))) (q (ReplayFast.packedGroup 6 0x399c5d394cd163610242f191f10dd606645fe860500c24ae426d41c7a99a059420480bb0bc62fbc60b8b1b0efe22aca71874917a647c43958c050dae02f45d3860117c207545fe85db2572134cb76880f10a222744268a0d0a72537a0e2ce910d4a484c190416598222ff40b281c50dea30545dd86e5038e2c6c05a8ba70bca0ff4b4f8e88838f2eec37282bf21ae23e42848bf6838b2ff4a5b8b1b016a54d4a608ba7182e0c045e6416582ca54d460840eda4b23aa42f280ec8303101c2c44165982e07145fe8bef182a304401581c716365a745dd840703022e9c05e81651799060660a8bef2d3a2eec1f785df2dca250c1c68bcd074a1b5c14a8329067a0b745d68223030236220e3cc1507de1054a6691c10cdd071660b8bef0f7630520c0d19510ea149c5e9406580e6079c007800d015e374c14180af1ec231cc532919511b6204442e8807032217d4213836300ca112c2c085950c3a071c1d98663011e29a2032c0af23f23d8c1a98d7300ca331a076c60d085a1e1c13240af889e37ea03ec85f06f901ce021973b001e38e40078611001a02bc0908073005617640f988e70fb601f2057c04303ce003c0068073080602bc06ac787085a183401692e92e2e4e1c9d58e9d184a358492c40af81aa17bc2ca824d030203b417f8c7530465a4479b85d30b9a056c05740ed9baa31442ec87ca81ab38cc6e88df718e20b9450a407d9ce637ea039c3ab0087079c007800d0086112c03997d103620f02039c00d0086112c2ca85ef001e01cc03e8d951b52366c2ec83ef01a901f62258dd3032a01f4293887d117603b203ec44b0b2a17bc3088dfd2e520d1c5ba83f303e617a446d88dd11be20cc8cc88070f2611ec0e397fb038a1cac65680851be2056c362855f0a4615d423896ba80e7079c7b0800d0086112c2ca800f077e01f41d980732e963b0433140738b2a608c0f98b2b183e01cc46f407d9baa31445b485d901d20b02021c1e700865f4402181e7001e00340d8807d046e16541df906c846f37446388da51bee06442fa83eb0afd010e0f3800d05da183402192e9111606240f387a3001e00347b082370bde16546fd81b50192199c21b85af0b6217642ac88771b52375414b8d28846f2b047198dd11b4a37dc6918d6f0bb2105cac2818519b60cb437086db0e5e08dc1cb83a685db00340d8800f05da0f0682b83bf832a064c628424d849a317a176cdd105da31c21a3cdf71bfa366c2b28df481db03b40f94323b0025d540d741e7801e38ec00781e70646003c0068e311ba616542f9841b0ebe02642d5962086471ef46fd41e783ce0c8c212911523b255f4b5a86e32e7647d433492a7025607e2191c1e7001e003471896b518e6374c715824588420912186c93b1176160430d42f3801e31ca0f3c00f01da00340078e310c7a07cc46d89311ede374a076c5d91c7102667b781950a5d003e00685d7001e02643df82f301da5874be887591c9e17bc2ca802b032a142c30e88db11ba237c42c8833113a201c8e191b30aee07146dd8e470b76148c0ad8403077d03b6006800f01321efc2eb830d03ce102caad973b293e1cac28580ed07c1079e0078099001a1efc0f3830d9c9e31fc205973b293e36cc71f84f11bc1079e2eb81e7190d0bce3de84310c220bdc29d85eb0816556cb80949f0e5636f472481610a16116216dc3eb08650b2e072884484ff465c0fac3ed0822583a0f3c50b01d90266007800d03ea09fc04c97d108165434aad82db05ee527c36b872b222a47640ad80d1019b175c7028525009b01342a44099801e07d413f80c5001a080404c8d131c261b94308853b00560654b0e87590b2a17bc92c860d0f0e175c30e88db11ba20cc44e91b30aee38142dd85230bd213b42e880d1019a3c1204cc00d001e09fc10086110a7607d4015819524b2587435187590b2a17bc30685d7005a101c26485150c3a236c46e88df1066227440391b30aee38142dd85230bd255fc04c8f7103cd09fe0fa842504fe1e141ff86e32a1a556c88a867d0de61b441c283e684ff07d4007800d1ec24e6421285d704fe142c1d985ef0b2a187401582cb11be065440381c502b64dd4c2885bf025607fa165c5d70a16130431f861d011e237c40384f683eb07d4179830d18ca07d4179830d001a0b2c705430d85fa531433442fdae7601f2179c00f03ea0bf4632800d05e50bf600682fd18fe321c18686f5061a30b4372800d036200ac0ca9050861b16542f784270bae2f7c1d98b2d1846145430e88df100e179c62c42fd8a16003418686f505fa0ff4213844b1c9e34cca4c83b30dca36046679669212e08d46f0430d884e175c006861117be04842c081930b2a1cc420c802a85fb16542fa85d707ea1872179c2010597064c2ca85d7018a1cc420c8dc484030c3470641f586460bcc70a800d001e07d4100955b0e5617ac2eb82cb0a2a13446449375292a056c6c7841d1e460f02165c00d001e07d4100950d2ab619f4379872b08160b6cc0c85d70c3a236c46e88e1232a22d43fa973b2d6a120c2eb96272b1a103420e80e508ee1b2ca8a834b05fa0b2cbe1834685e7003400781f50402556c395840b0bd6175c179866b1e1a527c24a42f3801e00340fa82012ab61cac16d98190bae0bccb9d96b507a21dfc0ea8f0d101e22d41ed852509ba21321edc81110ba) (q (ReplayFast.packedGroup 6 0x1844739827710fa048445d828500821bec14f894f16a50a7e3df8e7310ea20f413b810f075a0a7c5a1837d16650a161d68285053e2d4a142c43104ee043c197835b0f7e39cc43a8931050a2e5cb878cd884ef17bc20783ef0f7e176413b429f8f7e17644c98e72850b1efca5042578f7e176412b8b590616350a12bc40f07de1efc2ec8d4716c20cd44a341eb83aa064413981eb05de0baca8d425183464b72125c6f5221108a62098ed683531074a55416586c6105c1b94159814e07440ac413ba5760ae2097c3f30efa5eb2034c19d2e4e533a01dc363046a59940ce9726801700ec005835319a1002e6dc800b044214ec01d832900d20d141a4974d191e334c6588cc519aa0fc40974069801600ec1948cd1069e0884ba6853b00d2349471b8df90b9a35c41b48387051e0dd443b406984425d3429d81651ca900ee034803b06a234da01dcdb900d200ec0058329044204ec1a2974d1a72349469d8d1107e604ba09dc24b06ae00ec0058329027505961f985df0f2a24bc3ed83871c1d04ee70783eb070e21dc8cc813b0442395209dd4f329923912034c03b027636e41a582210652085c72a8e3500d20a3c6c3413b84960f42097c5df301d00ee125800b044214ec1a8834b0dea5d34387978d00765f2488c403b849651e49e3947523063f3412b91328017002c1a883fe801700ec00581a900264ba409d812f050a05920d4c133270d0596b0e82212e9a121c1dc413ba5d210b43c38441270e587492c8d61214104be005860d11160d5a01dc22107821bd41a883d0802704bc9c3400b844205941a8974d0dea0d4cbe4800b28f24202005c22102ca0d441a583532f923344220974d0dea004c9e3812f0276420c00583b514ea06c418b908320ca09448374013884e1e1cb34803b1f4608ac11486450c86004c00a829e82cb0f441a7834902ca06a2226d0df1f26070481b43ff869e0f421fad033204a06fc7be43e180aa11aa1dcc4cf07c2388a0d7c349077101fe03f81ae82cb383c0b28c8487c30f842848e3487c33efc8be84b122f10f6e00995c487a306a40dc83b887830d3c37a435986b2230460943bf9c1e361c1988cd082db55e40b68310844352f411043598bf20d621c2c385274903ce079957a869b17e410a875f032a0d321d2c3f110a254943f64221874a0884b8e43a58442383c1da82211c1e5ad47228d371b720fc41d28e57182205841d98cd12f92379c1b18379109e20f4a4a8d870e060df21d2c22105fa383a1cbc235213108861108e34871b0394a2e4387886a249420a8d8a815702ac0e9436b90864ad21a3c64b0e0e11b2110cd3707da10c40d481b90bd6102c1108c85222a4764abe815b01a2379caad9701293e1cac6dc92a7141a1ec40a38d868443102c2f584310352104c1108e571bce5c24407955b2e02527c428872b1b72122c722422188165ceca4f950d2ab636e4722869704421cac2ed81611e463932170d1952d9d0b6e2db970c84ff46e416d41659a6e361c13f81d500565edc0b24231881617aca8b823084db09b4abc42bd941a051e147832d10aa20dc0a382bc84170fbc1ba96e8835306a471a40cf81be0c441c381a3019d06a610587a305c214ec03081a92f560bfe14a8345076e3c9a172c17503c106a610587a305c214ec0d442e19c1e018417294bd05c10bb620a96c885c3334469b833723b24454aa680d102b636e46f38147106906a60d48d8685771c3c4fc41659b0e34dc6dc81651bcd09ee13d86348417383c030820b05760d1c72b82ed1caa1b5c17f878f1bce361c72a83ef05c23344203963101be077c6dc815b141a214443b822285ff379c72a85df05fd0b861a79489080e58c406f85bf05c2077c1ee8560868f39542ef8de707de5324203963101be39146dc81df0e6e056c522879685ff5324203963101be39143428db885db101cb1885bd0302037c329946903bd0aee72b820b2e9a018469b8e5507da0bb447b8c8503aa379c1728cd1066e17fc1d78db92f920d8caa1872b0e6e3914aaf80d1258a0aec291883b0b4d0bb669b8d87065a082cba686f505ca0d5c85442e5876e018216ec5df1ebd0b5e0508024841752f410540838856020a105c0611cae082c05fc42b017d082e69b8d87065a17acbe891d9222a46b408c950d2ab63214068815b1b72379c11086d70e5603bc726946f101e533a05fc5eb222a46b420581192ab602fc0b587212501020e04185bf2aa61ecc3828474841308241058864858303a4a6742978bee5562141c329028909962748bee849b2f0c3af8bca848718040ea877f06d6590211bc33d086500a6014966484471044198843283eb0f5c14d96a083e70aec3ee9780838b071423f41998ebe5eea0b2c41106c626e40fa414badea53e207fd2590486587205dc73b10ed0186608816500c2550405d947705ae5cec05a9019299a5304b5a83b301fe12bca4e82411e3e193c5e640bba98e305c05d8bcd17762ff4bdf94b7163502eeaa0814b0cfa1bcc36886cd0d2e0ffc2f194770846526422197552d3e1554193406182ca01845f7819917c222ac5e98bbb0816399ca8680bb174e1a5c1108bcd1816071e196808a8333305c3bf8bfd1cce2e9c3008e67174e0754ab58c050bc6525c60585252c3600ac40b966480c3071c0b28bfd179a53347338b1b174e01841808c1680c3) (ReplayFast.packedGroup 6 0x2b74729447b804a00846c041a3804a00dc2f8858d03460b94241819b8baa066c2858e6d08f5066e6eb819b1ba9120e196858d0baa0fac176969b068238f4a7b887c88f711446f742e5804a00dc88a91d902b603440158147851e0cb41f581470682283443b872b0fba5bec3cd41a3804a00ac6c781c31ae5009644587b101f216fc2e481a3033e02c403c82e5004911d605b8cf888e33dbc8c58526880b17bc1f28b7488030ed470243e58b1a142c269861b11b6229c41985012dee587a1c3c32d05d90d560248b948617144402443098b1a296a183c3551edd03ee46d88dd126246647b780fa853f048430f429d804e2cb211cc8dd23321a2c63942118bea393c1038e3083ff104c238413f88260fb42fa8a60824331e42c68c7e80ef01dcba24113a5f60c8205bc371075e019e23b813f024202dc0ff813f06e211dc06e8345052a019c06f85bd030246f432587051cf9019e0908067022507fe09f837108ee048403380830227028c2438ba681bb037408940b7a9820b34185842b016d044e09f810f0bde04840338f31022615440ff411382423cc4033837108ee04fc1d5810f0bde020c8a2810d08ea18842c688db232a122c23d8ba902262e7a0ffcba70c4207e624188da82a70034606800d0be22fec1038bb88087010c255413f80ce5cec03283ab0616028c5fe8ba70cde248c8ca96650055049e0328c1481ff06242bf40fb97b22ec4a858be280bf017c12796890471019e03380ddae760eac06ac0650615019e8a28066814701cc0068c0a80cf019c194807306e211dc2f880fb06962b9c06e806706e211dc07d834501f2028c00684290f0a10143a583e703f203543cd81530b0903ee0398f31001a17c4033832906e211dc09384010756043c07f85510c42236c47389310fb604fc3c380fa81ff0eac03380730be20ca407f8c050b1a3a0c46d88e712621f6c09fc3bb060d049e0398f310be2019c1948127027e03762a88bef0c42037447383ef0fb610e42078be0813701cc04d413f80e600342f88f31024e0244033832906e211dc11f8c050baa163474188db11ce24c43ed8307070e04fc1f29740824f01cc798800d0be25cec2a8805d0c42236c4988f61070e0a7c7b78be0814701cc033837108ee0f5c0518ae7111616fcc1681e481470eb405140dd80e63052051c37108ee019c14a849481370a7c5df406786e211dc250806708520a542008c9b01f21cfc40d80dd001a084418e86a70e121e2cb7196db02a60c22033c3ad06e211dc250812706e211dc25088f7094212e40398ae7001a0dc423b829b01f210a430881ff053a1bd444590db21e6404486990b10b7e146c033809b2caa1224051838b1f361944844429d885203e40ff829d03f21e6c17491152bf21bcc33a84cd2ac512e61b88477071e222c2df9654853f01cc6008455053d12860398f310b9d125e8e589da892b0eac1af43e5881e2f921c3cbb11ede2efa183c38717e50c162c0968683ff155c1f2832081f7183421481ff11a24ba407d8305060d0f9618e91cf239a1a941f2447588ea2e8a23bc3ab089e0ee401b973b00ca2fbc208830b228a2e9c71684771809122e5d0966517ad121e60b96eb17c10c2e1858bee8907465423dd66517c111de2c6847088eb2f6cb758c0688e35dbc237c19d0055113e1d5844e85af029c16b445980e62fea227c459089e382c3df973b1c9d11b60578a950df6135222ecc650f7e321a22cc44f075e01cc605444f875e0032220cc65065a30b21dcc3b91a8d0ffe2cc963487a306742bf43c18a2611ba1dcc3af1a8e0eac1758d632e7606aa175c073179900de01b82eb1a8d09f6b0f95750b1500de13e8f61006d0e5e5e9800f1b4d0df667c8da72a1636ea13ec2eb1b7a1c0c01b82eb0e1e0ecc13e8ca1072e365a1b7c72706dd00de17580371b390c5e239916685d70ebc1758317268e0bae1d783b906fa0eac17543b9806e01cc1d58bee870f3dbc5eb437d8756045a10ec1e7097105ee2ca858d1809010e2ca858d180d00de0bd8d47006e05ec021821d270e369c1be80cf19f10df6269850b0be20394208832d051e5df4422421d82f60872142ccf72a12163467a40cf84be522422e816b0b86033a021c17b00861efc1be828517a50df66d4800f17a9010e0218bd286eb1efc6dd417b82f600dc1d7837501aa079c5e6437582da00321b9c5f11d5638c20bdc03702f60ebc18bc00d01a90c2e3df8c1485730cb469e417b806e0ae40bd42eb850a0b3215cd4bd075e10c415c82bb83ce0b3215cc2b900e6305a15cc74b00e600343cd91d90dae03445dd9101181600ac855883082f710c408b817a853f019460c417b875e0aec0328c1682db05b40bd816d034a029c0e94285afa2079a12bc75f1ede2304b0f404186620bb201bc0370082095c1d797d1043b36f410e8da68503163430e4037808200dc12bc3af1a8d06ae3df8d8c806f00dc08781ab16c2104419a8dbb123214546d3403784ae1044218832f172a3cf401b4277971a3dbc5b54257866a06ac6dd85d90f7e264c92841ab875e010602081ab182a10c45fe800d0c2a175c04897d1182e16b43af8be0835701040d58b952e762d820d5c1211b2e351c0d587bd268e36f20d5c335077621d441e8859035614c46de4121ae760192020c04116360a045e6404180561efc12b85d90f1a))))) (q (q (q (ReplayFast.packedGroup 6 0x29e0138021222a4764068950d0dae17ac205879d0e8e1cac0ad85ef09de1e1c05b850b0de61b4402b83e70856029c156858d2a0e3112013c02118e5006600c802102d2322420a802710fa22ec0aa8c72803300640488251172e5bac5b6425180422cb2055c5332f61006600c950900420fec05581419c6228d472740ab8156542405b86f521e6281c0a086e50056066472c41419c7604feb758dd2815705e4a848021016e02ac37a86a921e500660a0813f088e0dcc47387db00320edc667413f827e175c12883ed1c92163495f8337076e336209fc517027e15f4715413f91b638ec0a2813e8283008427798191912050414f40ab87da310c6388c7718a20d8c176976d066e06240558c1e84e3542c52b84e71885099e2c68a6084af29242be4251add600aa0edc58d027d070e45a819fae6e15220cdc7f718f506360108c2c82bb143c18b4145a32a24c413895c68193199463940a7888230da022c021016e311a010c021008902760bc85e9258a15743a6930880931b94709402182de0082017c3eb05d900860108e7b00925f44017844b0bde3d842c08e47013a1154697409d970234846e78df506763ad2024c09d00425f4401792e9033e4e1c1888175085a1834b8b80b130a201247238e05043e34ba04ec02f1c550126010842d0c1a5c5c974819f270e0c440ed83e902ea02c4c2880252fa238b40178ce31ada35f46a88d5f0dca103ca738337076e325a017c02f00424ba40c4938701ca39ecbe88f61013a112c0538037009216342f785d50a220f9406440498b1a17bc01b85d50a220f940248d74814f008473d809d08963d84974802f03124e1c07297d10b1a17bc01b85d5080a029c1f28b85167e5a6a053cb55166e39b45a6409d80425f4473d802f006e3d8404e80a7085a1834b8b92e9033e4e1c18881db07d2393ca798737125224bc42987db076e05146878dc32a2232ba0a2c92506820cc464640a78baa354c6b78d8319ca04741cc84d30a161b94262853d29c1027604e858d0bde0084974819f270e0c44053842d0c1a5c5c0588f61005e00dc2ea818901ca5f441f280c90a0e05141948e392d360312064c5d50c3601244738d291bfa1f6c1a0409d8bde0084974819f270e0c44053842d0c1a5c5c0588f61005e00dc2ea818901ca5f441f2858d0bde35740648d7500921fdc2838282805f008473d88f7089616342f7809d02ea00bc17385d50c224ba40c493872fa23d8428f85810c36236c419961f0eb259e418d8313031a4ba40c485d50b1a17bc30d88db1066587c3ac96790df639fc46e9199114e1bd49c380e5016e0f94280850509b2435c81890912146281c0ae833d093d06362c0858d0bde0d540e140218042066c0c6863b1c9100860cd818d00422e345a794a1127a1f6c5a083b506822dda0cdc2570a2206340108e1f089602dc0718e2d0336099c12883f3087a236c46e893123323dbc3ca8dcf0dca3412133c021031a02dc0718e4684af00840c680b701c6066c70f844b16822e045c589e5124624c413b425196be33d46d194911b5d066e5c68e4b1a625244717418d8042063412b82670336112cabc957307a65a7c2e080e52c86150401b85f30baa4b1c3ac87a9126a24ec8cc88bb29e6253c5aa82791709066e12885110b1a00dc2f985d50c36012446d89311ede355c0cd8d0a84cf099c01081492af2112c88a815b23b2095c0c683b50a2214942c685f30baa184430d88dd116a1524395879b2f9e147c197913e84cf00840a495790896095c0c6858d0be6175418686611ede18c44f84257831a008470f844b0b1a17cc2ea85810996186a128c58d038609442c194f3124624c47b7850b16d109462c681c30be6175430d80490aa62e120e1c0b716722d747368b6283671c0c5a941a3876a2de20c6c1c3004202dc133818d089655e4ab98e1f01ca052420680370346602421c887710f646643fa83c9024653cc6a080d31c79068e21881b317310636010818d0b1a17bc2ea803704a2068a0d9cb572f9a5a6a0d1c58d0bde17541e481a3009210440d98b9884a300dc88a91d902b603446ac81b304a106362c685ef016e0634071c4290f0a4454abe91d90816038c14d849284a32d1c5ab814716e1070e1da8e14836702dc13398092491068e5ab830b1b2106362ea81a3016e099c0c68d40834717540d180490a222dc420783b716a21fda0c6cb99031a37ba0d1c0b704ce2d9467e8d99031b0cecbd4403d884a0ff401e957d031a0c441284021834610040d181b30042114a0d9c5d5034617c42c681b303860ed46e482a71b81070e2c685d50be20ed470a8f6f127622ec062861a8367068c01281b3076a35320d9c1a3004a06cc1fe8425007a363c12b818905a64b740ba83108367359c0e18d5c8347009401b802107d635640d181b31a62338c6968d211a0a52843af827906c60bb449b82ef073d06ce0128021036635e471482e5043e39020d9c025006e35ec17281b31bba373c17d8dda83670cb41f582ed1c96087c71741a38042068c69985d5004a00dc2f8858d08f606cc2ea84832942114449a850b233253cc69444839a82131469541b38be2120c0128037222a47640ad80d10365120e68682a71a0506ce693850b0c362374428889d0366283223dcced19c2070c66e41a3804a00dc01081a308f60b94196969b0682) (q (ReplayFast.packedGroup 6 0x2fba0fbcbcd03e309940178be083cf2ef45f18bf107da0e1a0edc00d00e62f145e78baf049a125ca854185801a01cc5e58beb177230340c2833f051e1b94196820a838f053c01b8b9c83871a1c61b41a79c0a163470541a58e06358a064c1a503a501a611a836300d100861a883b123f20f747934019876a006406f9631080e52f40ef920902b600847028d9d034e384a010c019241252f417f96310192070c0e380391b1a00846bd41c79ae638e471582cf29e5070e1dc80391b4d032600c94890ba64824a5e9631019e311c64380c918f106362fa83eb0319069e016802a82bb164c0ae405f8ebe0c1a01ac03500bd01a620c8068823b104c21940998bf20262016c5dd0239008e067802c8037006c011415587d605520c2c00d08b1030e06182c282d33cc4030416795ce0182086c10d00c101960dc806482af1544030414f86e211da033c37100cd04260ab836e81ff06e40f34073837201ca063c343048d02ee20b827280f30cb415b4023804601e2022cfeb05623f9a00cc3b50031008612994f28033008400c8d12804302ec0228019004231940848e12817702dc0108019008a02ec07f8c652ada102c2f585d716f2145431088db11ba21440a786d70f42367470a80c70e560fc41b197750409053e0108019017603fcab680450bae5ed45bc851507bd03fe308823f06b60cbc2e29142818f00646e240bb808a0064a84911523b2056c068817d0176016c6f981671c0902ee0108019017617d48ec80d10bae0314a8686210dae39c205dd50918c2318c2c690e4812b463caa281a880b30fc4a8840459bf6006604a80ff00b201142fa8019018e239c3ed85270175031e2eb86210a2a2d0a05dc0191a11025600c8d2680b3006405d80c7012a03fc0b48059030a053c68241858bae032469e416981fe02542eb80c70176011400c819702d2347c68c8737030a34020b4c5d7016e06d42fa8513031903fe05b801919f1025606380bb003202dc6798d290bb2025402c8d210e6e06146814095816e006467980450bea065c68b80951a41031e05b80bb036a01142fa8019018e03fc0b48d3281ff02b40bc80ff03a505a605b80bb036a01142fa801908ea0f440b440c78032011406384750bae17d40d38d1b0a26188447387db0a4e341a0d3c019008a02ec06385d7016e06d420985f507a229842c98d0082d3342c12b8dd8818f02dc05d81b5008a17d400c8d2307a2340a05dc045003202dca84911523b2056c0be80d1018e069c11e805b02d2070c1f580ba838702dc67a816719e105a616a8d211a0634ac68b85d50b326122063c0c70a1600640228413018e05a41f585d70bea0636508862082d3175c05b828519ee5dbc0ce8cee818f542405b8045082617d400c82d51a42348c2ea826680b305e454d81c3261a119406b84de808b063400cc0450032016405b826316c20b4418a4045803201640108045018e0b442938c5b2d3a2c9a063c0210032016405b840b0bd61e14b50911523b2031c02b83e7081a0b4414e401980b205a400c41c382f214a421d930d03a60f5406b80a102b1006602c80190cca0084348419782f214a404e930c8033016400c816987da02ee168958e803344548ec817d0032035ca848059004202dc05d41678bae144c22b859902ce237430d85b50b660a1a0b3c89d116a1c0205dd57d09be44540ad82e90bae0fb411e83b707f6016c21b887710fa214445d8169032e144c05d81670c41065e6278c1d06c654da0b4cc4b188a0ffc62040bb8a26184422b85990a36455a02dc4eb2de1016600c805b2dbe1cac0b480b70042016405d8413032e1764882818506762da20cbc41314fe2e120b4c01900a2016e02c8e2d00b638ac71c80c98e6e06140154095a9e6166404a892c81775d2c63a80bb16560324b6f872b030a3142064c27103ee24b205dc0bb00a305e454d930d00a2035c2a384df041902ee63a8c4318de09c4494885301760edc60f40bb8e6e0fb419b821706f60f143fb405980322bac05b8019046202ec02c80c882833fdc54a40c98a2e61145c140598bea0fb4a8491152afa476417480d702fa137c11e83b70afe563c43a887710a20164015911502b60fb41b18379042e331a02cc93100b20fb46d58d9513b6116c102839b0eba1d6c0cb847924260a4414990730796423205dc021016e310c88a815b07da0edc60f8c51066e085c1b180bb02a9025645d82c880330064ab58095082603240a041219b1a00ac0e38dba81930fb404a85f5014f0f44015409580420064ab582390191009e0be91148033009c00c80b7012a048410880a723b2543406886d71d0a3602090c12102d217d41038e4682d3175c2c681fe824302dc05381212a1a1b5c8ec80d11d0a35ea090c5eb08161e7439585d70a4a16342be81c311b9029e2f5840b0f3a1d1c3a0878708560d1c58880572229025601380191c62025471681db1c55025620985f507da02dc174823100b6025411f80a7087221d48ca812103e25f6407397ea8243160492540a786765f4a04ad55b0e5606e4085911523b2430c844815b02fa086c10c821700b202847cd80950fc247bc231845f0946148202dc0b71b4d009e013802118fd009e00c80210242029c37a80270bde008427780b700b6321c63c868b188e1df439b86e50a4a248c49488b71eb20b120aac40f0869) (ReplayFast.packedGroup 6 0x674bdd87310ad239da05dc6ff01ce10741b540ad824651c40f6400f801a0ed458d800f170501f603e82f880cf0e9cb6b85ef00ce0142055c3eb09c1019e1d3887500ce06b2051c3eb046d019e2b5850280a30facb094017a58252040f0400d802e0144006405b87e2085c1bf4017802e01440568e3080a30ed405d80ab0576019c3de8e3b014617c4028950d23b2445472486d701a205f41e0805b1c4d02ee05d8017089e367205dc0ab1bf6028c2f5955b2a1a52248ec91150e561b5c10180d102b60fc41788dc48157019c05185eb29120502033c01700ce113c6d94067802e0bdc05180ab1c62019c056c00f1815019e05f85eb2ab652246c0872b1a66019c6f040ab802e382a051c6110a76005c0519561015a1efc0558d8c815b184429d8017014655846b180ab863211b422e40a384021efc727409dad82088a04dc42f07090256c178d9c81070dd46ce407b9b8a1efc6f54077876e3b2a039cd130f7e34f2031c77d2f7900ee20e803a80af59940ce81d507d6022c1b180ba807b0764b0e4037af7a203c0d44025a6da120400dc07b0279005e00d80250bd6543436b801705fa52f48f1937501fe03440ad803707662f840a7839717762eb4a9e8bcc806f0094a86955b0cfa005ca5e86f30ca617ac9ba91e305fa1e142b386112a1200f40b585330965005e00b82bb004a55ac00d8017029e52f402b4017804a52f400d95092a9a046402b955b2a1a1d0400b911502d647643c285670a660aac0ad80d10dae1cac308860f006e01cc3de8ded00c638ea039cdfb1c0a16340664057a22a056ca8691d901a21b5caad872b2fa201cc0158077033a015c6d38095077101de61b8c2d00ce311a039d7f518ca37ec039846f0129018e88a815b23b2034403140739abe463c2c6852529f9019e1f591d9222a03440ad82bc80af2834baf9664804b009410e802501aa006c0a784270e4a47e45ef832906a6049c3be8057072e00fc2f483f303aa4dd40ad806517762f345d6828f042e05945f040579c5a053c1cb805700ca2ff202bc3f3001e2eec5e68bad180a0a3c37282170e6e04ea01fc2f3174d009601283b5022d00961da83af015e006c3088025241205bc37a845d076e0d5c7658031007e1efc0908d3c807f36746898049042e44241958d62804b02bc00d85ef007e1efc6c68e470b1a10443df850b09a6009422e80cf1a7a0ae41479259270e1bec165403f815e3674702805708ba0754292858d0bae17bc269803f01be101c0ef815b1c261df439b93f480af4ba4b0e9259270e06243ac86fb01ca09f201fc1d50bae015a012c5d70751006e012801b2a1a556c33e840b08561e1cb9d893f01061d045888ff7303a548c88a401b9ec6035401f87bf05fe34f47b1801b08ba18441d78dbb1bd60edc04583371d9500fe7b1803f01a9010e2dd84fc807f0bfc0128f63127e006c6328611018a010c1a48ecb007e02b41d780671c0a05e4aaf803103a604e4a24865a80cf019c6ce403f818a1bd405785670c22146c23f803e808700947b180c505fe24fc00d8c650856184402180ad075e36740338e05087605e4aaf83d7076e074c0188ecb2d0651240968ef080cf5ca405781d500af384c269877d0e6e0a5c68989232a1d010e06286f5015e159c308851b038a00fe01f84731be500fe8b480491a2500e604e955e804b3d8c08b950d2ab6102c2f5878501fe006c7b185670c220b3421d87410232445400b816b0155006e7b1802511ee0aea00cc07300322ff401f8f630036006401c403f80e600645f7801900ce01cc5e9801900e62ff400c807302ce175c0c6801a807300e4175401b8032076c00d8f6300363d8400c801b00e6059c2f88067007e055c5e6862111b624c4a508c16807f109408691f4803700640398ba70086222c2df94890bda23dc00c806700e6059c00d815702a6026c07d8620803703e444585bf0b92006ca4487b111ee10a4205911501fa015c0d7803e808701cc00c8bef003201cc0e3800d07d6010cbe881570be2059c5e684112496008c1324043803201cc0e381470086028c00c807302ae0fac2f78bcd082209948589249030a05ea021c01900e6071c0fb804300ed051e00c8073038e53240a3807683b701cc5d3410d86ce4b74b5a80fc808700640a381ff07d601cc0868329001a17c40b38bcd03b6186c0218c0a83b7239c3ed8924828f00640a78329001a01cc12f94bd01be056c103820b028e03947738e9d254d061600c94c903fe0ca403981f7030a076c0f88205043e079a105cbeb181a300c19f87f6840f2fe45ff8be706d21fda102cbbf176600bc5d841f198022f9c0178bd883b701cc0ed8bd080ef006403981c7003200340398c0b003201cc03b8bfd03e20064006807304be037ca44815b0b7e051c072832483cf079c60c4147828e0c2460382791791051e5e78279183101de00c800d00e6476488a94bd01a2056c605807300ee07fc0b385f1021a010c0a3861b0dae23743cd88510e5628345f0414780e617c40868043055901de5e38be717b2051c5da4043801a01cc30886250b1a010c1f58bc9176e0e1c5ed403f807e4a0403b91cd0de649120f8c18503fe01cc60b807303e2076e03981db178d07de00c94c903fe003403991d9222a03440ad81f717962ee40a38bdc83ef0064a6481ff00e607dc60b41ff80e6))) (q (ReplayFast.packedGroup 6 0x554401f80bf1892026c6cf40bf883e55448ec862d01a2141c1978c47036e39a205dc07b015e54d4aa8803f1896026c6d0407b815e54d4aa8803f16c62d94a84822d23b21dfc5af8b252a1a18b406885250dae01ec5ae408d815e482c0688335082217ec073808c816f003472a40af801a00fc05382610129029e0068db8809b0034130403f807e399c033804c80f30034668404d812a1794b1f803f80f2013401f80a7014648245909535015632240178c58814f01e4026803f014654d405580a7186d02ae3dd8c88814f0134053803f00f20fcc1248877233253cc63c40a780f22cb2051c00d190901e603c80a3009a10c401f83f3014e54d4904832f06b6429405b8413087221d48ca814501d659aa053c00d1b0e01e601f804d00e6026ca9a80af014600fc0268073241210c41ad832f02f246ec06883f3013654d43be841303aa4294815843910ea21dc0a28079168d028e01f804d014602ac04d9535014e02de3dd8d8e814f00fc1f9804d0bf6029a04dc4130bf610c407383350136034490596e08157019c051c04d007e028c05780ab16a502be3dd8b968157028c5c484c7007d028e00695351721026e0738335011b0774734404d809a30dc02681a3013600fc0ea85fb011a582ca9a8d8f1af614940db802b2a4206743af94cf101e204453987d509f215e2046cd63009b0ed463283b50346039c04d803f0f1a54d4046832f06b6028caaf8d130dea01346fd40a3865e344c702828f0e6e441c6fd408da41238547028dfb0bba023204dc3b500b502560068b9081070cd4208968d2db100fe01f8d8d007e020c04a809b190e039ca4e8f1f1ee9026e01f80832a6a396204ac03f1729020e0068067172501ee28385db1ea101de0068d86807f00fc0399115081651cc3c284312ab65434a9a809a80e700345c88067801a049201fc3b5007d01960068e44807f00fc70991d9222a54349d1955b08161e143d183710e82018ea349816807f0ed401f405d801a395a01fc00d007e016cb238e1480b70034707404d80924a8c80b403f9c2254d470b403d8ebe374a00cc33b1859003e134802a801b003400c8611060a0036007803f001a045cb9d8094801b0034007803d2fa25cec623403d807e003c05b8082801b003c006803d00b60134c17405b801e00fc02d8d9c807b016c01e81e9007e003c0068083047e01ca01ec00d009a00f202dc00d009b0ebc06e403f8756003c1da8396807b003c0068b60801f00f4007800d00ba080c09482f70bde045c242803f0a2e016c2c68525009a1ef471d85150c3a2374aad88b50e56067a026c03d001e003402e820302520bdc08b848500b614942c685171bf6556ca86872b0dae44548ec815b01a2013202ec00f007a0aec1db800f007a017433582a1022e0dc4006835f2a1a038c11891150dae0cbc8ec815b01a2018c3de8cb3106a3712031ccd90c26363a02ec3b7001e00f408b950d0dae0dc41508231007e00341af805d0f7a0b1c659405d9c2a336419d84132f6a07ca02dc03d001e38143de8e48807f00f4007800d0d6500f600780ff00b6018c1da800f001a01dc5dd85d502521b8c605803d02d200fc2c681f90c39016e1d9800d076a018c02e825500b60fc4aad872b2d6a019461185a318f2085c047816103925dac1bf406580c60174b5a8065199213c4015406580ba018caad872b00562994baf805880bb0ecc00683b500c609545d3800f076a305c5d6805b00c6556c395842117c201640b1884e80b7019c1da806500c65ad402e81610baa556c395800d00b6215c45197c3171e08ec59684f116d901de03196b5076a3012033c3b3001a2cca032c00d1635018e00783b5043901760068b88807b17bc2f98c0e801f00f4006823f001a003c03b8ea90122496437d961d0eb200f4216860d00c601743c383712cf61b542c080650b3e019c015407780c601ce00683a280c700f4be8800d165a17d4006805d16a600f40079253232a236c031810f090a2e2428b85810501018e5a99253232a21d420883eb065e10ca02ec03d001e0174be8806280cb102451c97ed214d018e288800d0c22075a02ec00f001a2de201ec00f01aa018cb0e8775001a0174094803d001e1834216810f0c2201943df97e50a3e05742678df280cb018c007807b2c3a496402e86fb0eb2003408784c90c22384c2888067067a01da031c00f0c220034264806308ba104cb3f919510ea028c03b406380c6003c22e800d00ba043c09484c906e2384c28885d9080e06040158109083259940ce880f0e6222740d380652aae060c05740658bd22e92031c00f08ba003402e810f0c22018c3df8d63005600ec03b4063801e117400684c91c2602ac6c6405d801e184402e800d00e613240318065067201da032c00d0992144430897851f69018e02e800f00f60d8c92c86fb2c3a1d6403983f1001a13241ad832f00c61df43df8d63082e0a3c9c38ed90719018e7098d8d074e5b5c187405d801e1174039800d099200ac02e956101225994407889d0566384cb3880ae80bb003c039800d09920cbc031805d152a1bec05d806480c710641b181d5001e5994045880f1c26018c6b140658356358a007cf6114ea003422583b5001e18440d8802b00ca08fc0db81050b02147c3b2803e80cb00ac53a83b5001a112c00780650b0200fc0ab8bfd0832) (q (ReplayFast.packedGroup 6 0x245968095025602f42958b96818f02bc5bc83ef2e0a2db2057c009010e2cb202bc5e50032048a004c009005e2c6a004c009012a050c5ca877d02062e3c0578b791e2e1eec5cb8b6d2f76015c3ac80c516a502be0818b8f0bf6002404a80af172e3d243ac826916d902be3d18103171e00241b880950bca4064a3b83fd16da0d8c1a6821525362e244308173292620542e594cf036603942119515018e02ba0a1c0950bc6525c5b6819100120d8cb9b814316f2104c1f581b903aa07a45c781b1300e08a40a28ec3101e10241d28b42828b050c5bc8009024a527c5c4414382062e3c00496b5012a531c5cb8b89069a2db2081cf350129002605383af03d22db400481b1020500261d68b1b02862e5cab08b5307562de4599835d066208d4004908a828702544558b9507562de41f781432ea1040e58d8b8f03260eac5bc809511562e5482b87bb172e1814a498b890b22040c79b4143812a1eec4558b9480871d7c0214141af2216a209dc6071f9d04b6455956b030d04aeaa880ec824f00a46168e6700f500e67b78a23127900a669985fb00f654d401c8d3f17763424093875f1a5e09a48a28028824b1644092403980f634cc00c94b71a261794a6d8d3f0c5a18a428c85c71a4e00e468e8d2f0702163c239845722a2458423f87bb023234f2094d4b71a25049e03d95351a7e091468440998a4a1eec04c802a80a3064402882f505b621d2092c1611e6d00b60ad802c8247525c5c7412199d21b946b940db9a7e138c71d40b58d6231ca04bc193032a3162043c087016a025c0a8800b2731021e0438097816a01ca00fc1e5003e16fcb8b4087810e048496e4087810e035c06d83f9016a025c0909123270e16fc9ba814d2bf25cb409181392731048e086814306961c3c08980ff0dea39ba090c08702564e62043c42507fa077c0f285bf224607f4078800502ea3a7200fc1df03ca021c00f40dd88560a5406f840701ba5a8a08ec1cf02b1046e9298076822f43742b590c88207056c05d40d9880e02f490581e301c20364257810326dd029e05380291cce311a006c00d1869044e006978c821f00341df400b801a002a086c00d04410186006806082130034be440ff801a5d3207ec00d1c9903ee0068c1081d3003471a409b801a379a014c00d1b721794a4b81091b7a03ec5e98db30326026c0148d9d0f7636ec205949f1b5a164407e904c8053003407d8bd3021236f46d9819301fe2d846dc85e503d20ff46cb81b1005203a43818ff31a8e5304b4f409b8212026c6de40ff801a36e407f8d9d057e17940848dbd1ec618ac6a3860301de1c0c6d995211b2d03fe0848dbd0efe03ec5e980ff1b6604343dd8dbb0816527c6d38e811b5904360068db90bca522467c83ed01f63b145e940e78322104c19a80e70891042600695351b7103ee0068db901f600346dc81d50efe180407f8db3021254248ec950d1b4e36b406886d709a6176c292862d0a0e4f4a084c00d1b72179400c94891b7652dc6ce86f5140e1eec87940ff801a3cd46dc40fbaa6a36f207cce050f76391a075ce251be61eec71340e39f360e5487240dd852a5e848e240438bee1eb449b89390faa1f5c021857281ab1db484740d38cea223a066c3ef06620472062c42b28b103061e993ce817f17dc292858f1e9502ee2f29654811b06748ca885901190296196945080c71d24a428798807f06646e9403382d606840e9402f8032112c79a807280330ebc1da80190066018c01f80730bca54d40528dbb017636f43dd963f005d02ee05d87bb1b7902ee50386f51b7a437c0a2892306f9029600c8b60807f01cc01f80bd0032311ca9a8dbd1b761eec04dd6eb1b2d00ce03980dd2a1200cca5780a50135018e00c8d9c805f31246139491188500661da80730bca58fc01f806303ea038c039806301ba03042f2963f2a6a0edc01780cd003100be062802f01562e5c01580bf1e41018e06080730bca52bcb1f9535080e00cc90481e3014a0edc0ad809b00c602ec066c7bb019902ee05d806380c63c8472c80ab00562e5c05fc33d0115018e1fd80bf1cb200ac06a8062818301cc2f2963f007e03040fa80d301c710ecaaf83b707a65d541af882e81a701cc06080dd2a6a1794b1f862d0a0e38543bf8b791c2638146fd8c651a2614942ee804901a63d4206ec03f23b254347fb8149076e5d5434b835f0225030603985e5293a17b4b1f9535241238543bf802b1c0a37ec63283630ebe106c29281d5033a0e84431961a8137179406082e9041d00be01783fb018a2e5c015822500c7022c0cd402f807e372470b8e0716fa026c03194f28033033400c802e81ab0cf466c40bb819a00ac0cc802d18f100be05d84be803300ac0cc8019005d03165cc8d4106760312066c02b0332321a062cdef0116322a05fcb71173200b45c640bb926a4664a798b88815f07d4baa969f07ce51a42a791cf0235026e5be8c6907b23454a488dfe811b533cbb9839c80f7003469b406392464654160403f815e554401f8d47076a02bc2f2963f00f6018c0579551007e023404d8c3f0726310a04dc9431282364a046c0af2aa200fc5b0407b815e54d4aa8803f1b79018e1da80af0bca58fc03d80af2a6a1794aa8803f0136101c90581e300c631240468d9e80c7101c2f287852b5e54349d18062813702ec2fc807b015e) (ReplayFast.packedGroup 6 0x2a40394005801601ec04d802101f6007c051819108320754006800506c61df403380091ec600dc03b400b801a00141b880670012002c2dc91f8803f021c006c005004203ec04d800d00ee019c0048023005a017400f978b13ce03f2016c00d00ee019c00488f70047019c00480a90efa00141b8800b021a003403b805b07d6026c207802101f60d8c05181d50322008c21585ff04d207bc3ac9561101e2044c0e87b301fa06c43f6885d0b8e16fc0458125051a0e74032823300e20c7434781770ac601ec8eb92b305460a9482f4023800a016c1f5802101f6026c02e801f2ea10036002805b07d60b9c01180a3001a017400f81130889008e00283eb0136103c01080fb06c6014419a81eb00121df4054400d801a001401180670012043418c802c8047008c039401f80e6043429d400d80b601ec196800506e2019c004810d01fe1bd40064005814e0eac053804d001202a402d83ef0136043401080fb000a03f400f805d0a765d440a880a2803f016c026800902a2028c1d680790062007c43a403181520334ab08076803f026c01080fb05c2028a002c0a7009a0024054805b07de008407d810d0ace00c41d68079000a028c1148329021e0cdc49f80dd00f500161d68403021a4ba4011842d0dea4e1c74e93ab000a03fc226806f003d00c604d805b00ba14ec01c402180e602dc018803b01521df4086809b06e20d8c1f9800b00420194b05816f299210ecaaf805b014601ec1e983d701fe034420781d5063e029403b402180b20084020405980b201dc018810d00d2033c01680a30a7603bc54a805f01f901a602d809b01521cdc1b8807b065a0edc0848e8e80b302a439b82ff00820edc04d803b00620dc40058115014610640ea82ff01520fcc1b1877d021a042403487fd0a760a34215893f2d45010605487370bba0fcc04d836306e204341d8810901fe13fa018c04101521df4086809b076a0ebc1db805b014e002c03c840f07de01f429d956111ee10ac07e80a305fe01ec084833700b21cdc018806480b307541b187fd00b20a34046884e8063002c086803101fe092a03ec04100d30edc03c83af014e0ed402d809b05fe01ec19b811d235e0552020c70f00821a8c3ac80770df6026c1d783b7014e002c03c807d00f6101c06f8298808301dcb0e80a30082182407e80ef00bf026c1d783b7014e01a403c4041ac3a028c03b80a90f66109c02d83ef076e027403c403b876e017c01d8fcb01f900ee02f8079008223fc051807701360ebc01d80a680bf010402f860901aa0edc3b4863280bf03f40958041021a0ed41d783b7127e016c005807901ba512403d969702120cdc82c40418466043404d805d024603f4020812b0236017a095c09b031206743d880a28083017409180fd013602a40868077076a016c29d83ef008204aa091c123076e3f2a091c3b500ba043429d812300b504ae1db8078824702a41f78e1f0146026c20d843710ea0ebc1db800b04f500b6054809b01be532420381df005a019208ec0a92a16018a08dc3b50a750286050811c81eb085c39d40f1805232443728cd681db3fb48b684e522a103a693d862880270fb43dd8997086d003600590a880070d141a894cd021a000c08980e880070034a66800b069e0d149c3842d01e203d4001807925d2004ca8f8cbd1f0903a6387853b21f10036a66834506a20ca402d80a9001a0fbc2198875232a046c05140e787223272063c1a51c29030e8708f95037e414a05fc5c127c102667c28f2101c5020e1f782288007000c061403f87ea00fc0dd81c1209900fe7c781bd1efd00f60558c86805300f4074803f00c2020c0148dfb0312610463981911ba5020e0918e3b017e31cc05380e90106571c408885d018e048c71d803f00c208546e940838bca03a201ec029075637ea014c03d014e03a44558e39005238ec04191451c5500a60148d73007e0184031800901d203b40738c72810700fc030812b1c62164404c403d80c600240148d73025638c4074803f07d6020c63980ed1c7617e40a28258805300a471d8063001203a409f8c73077a38e40958e31017a349c19d803c827f00a471d8145025604fc7184145825638c401f806101d21eec05f8e3918e622acab580a7024a38aa014c12b1c6200fc0308063001203a43c3842b044e38e41f780c50eb203b46e98c7329ae5eec1148361014e0cec8d8802881cf039c6e9412b9e6a03a201ec03d2a9102fe73380e880c7048c71d80e900c631cc4548d730e061c3c09585191c3200fc03090e10b3a165c05f8e2a80c7048c71d80e9025614640318f351c6102fea8c8e3080c738642fe803f00c203a40c9980708e6165c40881450faa38e405f85750bc638ac2918062828b46540a1c8750f76084a095c62d01d1048ea9a80e8820722ac05340b7875e029a01fc0e9016e38e42f194971c6203a405b8e39045a31cc1d780a72c8e00fc71d40b7876a03a4a9a8dfb1c761eec1d780a7082a0fcc21b8877233253cc7158dd3075e029c1b180b718e603a42f094db1c763dcc063d4971c6102dea8080e8815f554403040a9821a02da04ac4150295002604a80a9172a178c004963f165902a604a80af16f202a43dd9535172d02a604a80c710ee466405480a729e62e240049501165902a6063887723321e3408180a91705040e06388751262)))) (q (q (ReplayFast.packedGroup 6 0x2caaf816f2c1600a40688e0b00f61b94a8583c7066e0edc083400b9816001c7278e3f0bca52246999535076a01ec2f2948911f200a437a838100a23972003cc0b23b24454abe80d702d60b5c47c950d02321b5c23f808d076e4d5a001c077002e000c69980ab006a01dc00b804d013a00d401d8035228a029c03b80a90112005c21f800b000e31fa005c077002e3942003c1d5065202241dd887710a221d44989195000600d48a280ab036a005c02b877f0c02002c04a95c72a5e08240c5818f0d2602d406e86c90dc2001c432836507c5001e1e6829105520dec003837881bb4664097879105261c541bb40b580ee005c727409d807601ea044c017009a020e03b8e0a806b001447c8005002e01dc2f294db1c7e015c039803506921c3c4c690e0806b005c03b8e3f00ae01cc01a8f8f00b6333a03bcf35000901b6a8c8004806b015c0dc8005026a00740234017802e001401a8135249900d602b80b50b22020c00b973b013a02a40268003006a45140364035ae761bd41b881930bf6159c19495df1f023b3c0e09027075a0e2c1c78389070601dc82f907106060b9c3389065006a093c7908089183502d600b8057013a064c2b380a92bbe4132041c017000a17949268139262d005e1948057013a000c02680ab016a020c07a80fd000a54d402680170652015c04e8003015602d4041804d018e1c3c87640178652015c04e80050006013405580b501060d242f2801701ba00ec05380fd021203d48798f21042e04a2084d08101eb000c37a40dd814e000c194804d00ae027405580b501ba015c07e956881bb013470240b59c2606d4114409d813a02a464380ab800a549c8ec409d8f1a02a40018329013a02d405584150f760b7401440ab800602a43c680ab016a015c0538c892ad200ec63c40ab81520134632856701ea4514b9d80570152000c00283290bca536c05a83fb0156037207ac0a92e76321a04ec0a9009a3192046c05924b600c202bc00500c202bc00f8519027204cc1db8005237605d4a39940107ae0fa41e9800323b21bd4aaf87c7039a056c02b85e50152013419480772a6a03d43ba94972faa023401580fd016a03c450380db013a01ec3af8f53033a049c15a8fd6813b0d8c2078987013a10d207ac0050bca01649098327292e4da204ecd3301ea21da018c109006202740528fc280633ef4045916c804700c401141099f9246040519172817b04247e18fb9017a3f22084c10922b6022c8b14109819a00b48c0408d8f8e04247de8fc3011a3ee2084c10922b6028c8a94109805a026c8b641078056029c6118ccf130e3362081c3b700c103fe6e280c71c0a382c1ac8e1481530014054936681fb013400180499a26012401440fb9f1e02747c540ef9f2203bc7c740f787a64c2a003c00702be0f0a05dc0bb000903be05e8f8881d73e2c0468f888033006422540698216185c03440e98a86049a072c77701c3072c00240df8a32001206ec3ef1ebe17741b6822918f102a600285e50c0e04e40998f04808702a402e804280f701ec70540938126432486e808d2171036602e90c68127024c04e80bd2165024e8638093216d035686e856d209d02fe2e09496807b00f463240a1800a00bc02bc1d10bca078c1ea91bb026e035c05f80a0806f00dc02b4069996601a400440cf822e413a016c4a700590336254802c817b129401640b98a1200b205bc597005902a62c7802c814b127401640a3893600b204ec4990059026e248802c8127123c016408d891a00b2045c4b10059020609c92e080fb51040a040478bca46ec02391aa80f70f3c727407986c6075492a8161101e0e9413f407786ae000c1ae40738b3a00b2038c60301d101be00286ad0102180c900406b85b21bca034c33d0666358a032c0f7064100e60e98038803b005400e80b880c7070c0c9898c80bf178c002405d88e600b202dc093005901662d2802c80a3115c016c02d1be60134043800507fa17946368b7f00a20164150969f020e51fc6b540599a3a0164a608d6a80b300140268b7f010e31b470c95350602389a028c04d16fe021c6368e19000a54d4713947701a209ba026d4b7000900b60168041aa6a001201dcfa7000900b6713803b001200b468e80510f765a7470c402d80b21e8c21880eb00b238940268005086200b403083ef008200ec02d887510f624c43fa8dcd2ea23dbc0488c6d000a10c40168061017a482c5b980d101c24dbc072811f011e32dc1718c9480b739cc6e6404d809a0eb4053404d809a00ec017405180b23892026c059009a10c4028404d809a31b420a8ac910ea4654bb4804080a31e8c075404d80b21e8c21880eb007610c4026809108e23732026c3710076001403585e501b10106004803b800a010401d8c6d000a018c26980510c061e8c712804d0bbe090c0a1405180a231b401dc005008200144548d6b00c61e8c712804d043e00ea028ce210f46014402cc0410009014602696eb1b99013621880ea8083178c0268061292e0102026c031020608b470e94b518da049471040418f465434aad802d0d2e1d046e6876f00021d7c710403ba99a3472011c4672f22008a01cc03f00c100de085802e80631d243cc81cb29063a82016d4cd005d008e3a393908027105400940218c06001200fc62d000900364548004801718040444005800a) (q (ReplayFast.packedGroup 6 0x15c43ac801300c2019403385ed0b7e171c00187730ab633ec26180152ad600f400780a6802b15c43ba973b075a0e2c00a8f208053008403281b0804f001401080650645009603480050011008e001801d897a007a00dc3b500c1005682080cf04ba3dfc7c5856b1f1d004e87290d30ad6415a003c0070895004607c8e48801b01ec03081930079002e04b8f7e8007007c001851c800b007c001c0130016037c001804b148611ac01d91cc80070014005800d0022037c0188033000604f4009805300c248ac16f8023002a01340784015a6ba0a2a002c0130016037c00293770cf20edc02d4013802a006c01280df001600140198003002604c413a80f70119006e00580410e1d0056006800a8023002c06f800300864bd490b842b015a004498986f5013e017c06583d7004a515cc19401181be002c02192f5242e10ac00194bd01a6223c33f8025242600d2006c03301be00ba005c029010a0044269800d18ca007400580150036014c03080df245600cc28380030216008c70985df005a01b401d8e0b1c2a02dc02e856f004e44ea016c0df000601f45219791009200c2008c01d0016005400d805300c2037c9158011010a00cc0018023005a01b4020807d14865e44018854301b61eec69e402d804648ac016807d2f2203a2016c03b00f602dc06c4027a21e45ac4248fec8023006c019801100aa01e2008c0330006006c06f922b08d2496c03582df0a86004404e8c2c8023000c06f801b245600cc92d82df0a8602146898469003a002c00a8011011a0abc1e983e901e60144674401181be0044019800324b648ac87290d321d642c47f29089100643ca00dc00b002a007401240158066037c00d400b80161aac06f92130c8200740138015004a119c1f0846b0136012c027402581be024a00ac0df0016484c00e86ab0c8200542338092802b037c90980270136005402b83e1005a11aa00ac06b00ca037c09881fb2bf25c4400a846b0a59002e0018045001604c4327400b803a0114173800b0c82037c012805b00ad00b674e8038804b00cc001864101be009400e80df005a01b4233400b8c8200cc06f8003004e0284012847d027a002c0b683db08d600b2022c01d008a00cc00180df004e009423e83af00150116021801d0066037c00180450262020c915828b05be3e142a18c90808b000c030803301be011403b8024808b000c190801d01be011405b865f1b01011600e86af00060c8402180290066037c085876b1b0201748b580ed22da40748b79127227648ac0228808803b007402186a10d3a1a7c014803301be000c023813126ee0c8405080610c9e0164076805d00e2360202cc073016e35ec04d8d80808f007434f864101be004c23383e101c9007604380030066037c3638679003a04f4a048012803b037c04386c70cee000c01986570cf619e49df80df00b200cc00180a1003a011cc1e80e8810f0a2408181b90066000c09e94090d86037c009805b88ce0f84235803900da3a72019c05b010e0224019813701be5f540094089806604dc041c0df005900ce06f8083026e00cc09b80df283e020c7c890dd01464322041d44100da09aa029c0df004d013e32e8038805b03bc016808b019a42da016d0dd005a42e2019c0fb01160294863402b80521434004400b804e02849098003009e4d4c90f8083001600cc0cb828b008602c4055808900f202f4024817501e200acbd181211b19013e01380a10006484c90f864100860edc117822b009e014c09e80c1019200d41ed40278142015c055955f02f24c2434180e08017009c8ec400580160012003c0070009008e0118004808f011c002407180e20012056c0c5000902ae1c0800481535274002409dac7e001204dce750009025680c8004811b51cc0024089a8ee0012043d4970009021615f8004810753340024079a3760012035c5e10009019e302800480cb181c002405b8bca001202cd35700871a5ca5e8638801b0104002800d2a320164006c00511f2010c002800d00c202fc136400d810600342b380fe80b3382c002813b1c2a17e40068d63083e181c37c8dc50052141c3af80c700ba134c8aa40439c1600346b18e15083e38146e28029018e02e40214057899a016201bc68d01a900be352801ba43e000c03a801a802f00140858017006e018200bcf350c5a06e404381b1021654d404283fd002e110ca4e84231e3e041406180631fe6044482240178372021c0d88017011e02141fe802f2a2a530407886f521be06fc828402f83720ca42838087036251dc06895350e1e527406185ed0386018c0db80ac802f00140858037002e4454abe91d9300204b200bd50d0bd60ff43ce810b010e019c3759477203254d401780612982505400b973b0e1e3ce430181b12ad60ecc3bb84af095a0904061846101cd014620895c0809b016c7c18f9104b63e1a01ac2950a6e0c72015c00300c9005e340806a80171a6c36391e50eea002a009c0131f1e42dc04d90c6802703ac01680a32165002e4df80c5108d001e0038e6718fd001e2f294891a6654d472894b71c16001cb9d80290026393a003c007296e382c2f294891a660fb4a9a8e510c0210840058e3f0efe029c7b38e4f2ab61cac03c802a80171794a448d332a6a3944ab58e4f296e382c0098028800f54d42f29489015e302c69980071c9e) (ReplayFast.packedGroup 3 0x5cec007806f00c200840328067017605fc0b8807f002a000c1d6838b003e12ec04c4015800a01d41d680b2802701842df80150af607840098027007d004e0078021002500560028015001e01bc030802100ca019c25797b3255e48049c584810202193432086bf0eae5434abe91d9003e0204b0284bd05160c840618063004a411200ac00f0042005425792012406120435f8778802b003c03080210b7e15ec0f08027007e004e00e936c801f003caad80050042024401480118ee615c2007c005005200840488013001e0184032806700220034b42400f800a00a40108091001e00140158a4e801f001401080910052))) (q (ReplayFast.packedGroup 2 0x442ad400d80ca000404b801a800300140108019004201940d8800f0026008c00180610b7e171c00f84b50ab6038c002800f0006004c00a8023003e12d429a80610042024403280670e921dcc00080370012003406a904d1efe411c047937f07ed0056009800f004216fc2e397d5096e1ddc2ad40138026) (q (ReplayFast.packedGroup 1 0x12b404a400b80ca00041da80210362006c00b800a801b019400083b5004206c400f800d001e005c7bf400f80ca00041da8021036216fc2e384c3097a) (ReplayFast.packedGroup 0 0x152008400380050012000c0028001076a0ecc1d5800d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39425 : (runProg 6 (evenMask 217) (s39425,get4 s39425 0) p39425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [12] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h39 h56 h78 h80 h91 h92 h102 h103 h108 h120 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s39425 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3417,(R (R Z7072 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z776 u77 77),Z4352,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1531 93),(R Z5028 u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2398 45),Z5732,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3620,(R (R Z7406 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1031,(R Z4507 u91 91),Z1031,Z1031⟩,⟨(R Z1813 u103 103),Z5301,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2555 113),Z6056,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3811,Z7496,(R Z348 u103 103)⟩,⟨Z1173,Z4703,Z1173,Z1173⟩,⟨(R u39 Z2001 39),(R Z5444 u91 91),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2805,(R (R (R Z6348 u16 16) u80 80) u128 128),Z2805,Z2805⟩⟩,⟨⟨(R u78 Z503 78),(R Z4087 u102 102),(R Z7818 u108 108),(R u78 Z503 78)⟩,⟨(R u92 Z1335 92),(R Z4869 u102 102),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R Z2236 u108 108),(R (R Z5573 u56 56) u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6774,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3495,Z7163,(R u65 Z27 65)⟩,⟨Z908,(R (R Z4406 u56 56) u120 120),Z908,Z908⟩,⟨(R u29 Z1569 29),Z5202,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2459 u16 16),(R (R Z5775 u56 56) u120 120),(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z172,Z3675,(R (R Z7425 u16 16) u80 80),Z172⟩,⟨Z1095,(R (R Z4540 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1830,(R (R Z5348 u56 56) u120 120),Z1830,Z1830⟩,⟨(R u113 Z2605 113),Z6149,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3868,Z7570,(R Z375 u16 16)⟩,⟨Z1197,Z4769,Z1197,Z1197⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z5474 u102 102),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u113 Z2928 113),Z6476,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z542,Z4202,Z542,Z542⟩,⟨(R Z1383 u28 28),Z4926,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2264,Z5607,Z2264,Z2264⟩,⟨Z3209,Z6800,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3540,(R (R Z7293 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z983 u91 91),Z4445,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u92 Z1643 92),Z5237,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R u113 Z2506 113),Z5841,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3719,(R (R Z7451 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1121,(R Z4597 u102 102),Z1121,Z1121⟩,⟨Z1856,(R Z5383 u102 102),Z1856,Z1856⟩,⟨Z2664,Z6228,Z2664,Z2664⟩⟩,⟨⟨Z402,(R Z3927 u91 91),Z7662,Z402⟩,⟨Z1228,Z4806,Z1228,Z1228⟩,⟨Z2153,Z5508,Z2153,Z2153⟩,⟨(R u124 Z2973 124),Z6580,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z580,(R (R Z4238 u56 56) u120 120),Z580,Z580⟩,⟨(R u29 Z1471 29),Z4966,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2314 109),(R (R Z5654 u91 91) u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3290 u56 56) u60 60),(R Z6863 u108 108),(R (R Z3290 u56 56) u60 60),(R (R Z3290 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3578,Z7318,(R u1 Z92 1)⟩,⟨(R Z1010 u28 28),(R Z4472 u91 91),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1736,Z5261,Z1736,Z1736⟩,⟨(R u49 Z2523 49),Z5964,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u78 Z290 78),Z3761,(R (R (R Z7470 u16 16) u80 80) u108 108),(R u78 Z290 78)⟩,⟨Z1145,Z4667,Z1145,Z1145⟩,⟨Z1937,(R Z5422 u102 102),Z1937,Z1937⟩,⟨Z2752,(R (R Z6311 u16 16) u80 80),Z2752,Z2752⟩⟩,⟨⟨Z475,(R (R Z4035 u56 56) u120 120),(R (R Z7753 u108 108) u128 128),Z475⟩,⟨Z1254,(R (R Z4834 u56 56) u120 120),Z1254,Z1254⟩,⟨(R Z2186 u108 108),Z5537,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3020 u60 60),(R Z6648 u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R Z4298 u56 56) u120 120),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u93 Z1493 93),(R (R (R Z4998 u56 56) u91 91) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),(R (R (R Z5694 u56 56) u91 91) u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3352,(R (R Z6941 u16 16) u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3437,(R (R Z7076 u16 16) u80 80),(R u1 Z10 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4362,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1535 93),Z5042,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2420 109),Z5738,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z147,Z3637,(R (R (R Z7410 u16 16) u80 80) u128 128),Z147⟩,⟨(R u92 Z1035 92),Z4515,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1818,(R (R Z5309 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2575,Z6080,Z2575,Z2575⟩⟩,⟨⟨(R Z352 u103 103),Z3830,Z7507,(R Z352 u103 103)⟩,⟨Z1179,(R (R Z4715 u56 56) u120 120),Z1179,Z1179⟩,⟨(R u39 Z2031 39),(R (R (R Z5450 u56 56) u91 91) u120 120),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6416,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z512,(R (R Z4106 u56 56) u120 120),Z512,Z512⟩,⟨(R u92 Z1345 92),(R (R Z4885 u56 56) u120 120),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R Z2240 u108 108),Z5579,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6783 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3501,(R (R Z7188 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z930,Z4418,Z930,Z930⟩,⟨(R u93 Z1593 93),Z5211,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R Z5796 u102 102),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z180,Z3682,(R (R Z7429 u16 16) u80 80),Z180⟩,⟨Z1102,Z4550,Z1102,Z1102⟩,⟨Z1834,(R (R (R Z5359 u56 56) u91 91) u120 120),Z1834,Z1834⟩,⟨(R u113 Z2615 113),Z6164,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z380,Z3876,Z7607,Z380⟩,⟨Z1201,Z4773,Z1201,Z1201⟩,⟨(R u109 Z2110 109),(R Z5479 u102 102),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2942,Z6536,Z2942,Z2942⟩⟩,⟨⟨Z551,Z4210,Z551,Z551⟩,⟨(R u92 Z1451 92),Z4936,(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u45 Z2297 45),(R Z5623 u102 102),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3234,Z6810,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3546,(R (R Z7298 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R Z988 u91 91),Z4452,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5245,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2510 113),(R (R Z5849 u56 56) u120 120),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3726,(R (R Z7455 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1127,(R (R (R Z4608 u56 56) u102 102) u120 120),Z1127,Z1127⟩,⟨(R Z1865 u108 108),(R (R Z5399 u56 56) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2682 49),Z6256,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3999,(R Z7677 u128 128),(R u1 Z408 1)⟩,⟨Z1233,(R Z4814 u91 91),Z1233,Z1233⟩,⟨Z2159,Z5519,Z2159,Z2159⟩,⟨(R u124 Z2984 124),Z6596,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4247,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u29 Z1475 29),Z4972,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2319 109),(R Z5662 u91 91),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3323,Z6869,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3593,(R Z7342 u128 128),(R u1 Z102 1)⟩,⟨Z1019,(R Z4486 u91 91),Z1019,Z1019⟩,⟨(R Z1760 u102 102),Z5267,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2527 49),Z5992,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u39 Z309 39),Z3765,(R (R Z7477 u16 16) u80 80),(R u39 Z309 39)⟩,⟨Z1149,Z4676,Z1149,Z1149⟩,⟨Z1946,(R (R Z5427 u56 56) u120 120),Z1946,Z1946⟩,⟨(R Z2757 u56 56),(R (R Z6320 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z485 u14 14),Z4047,Z7771,(R Z485 u14 14)⟩,⟨Z1278,(R (R Z4840 u91 91) u102 102),Z1278,Z1278⟩,⟨Z2197,(R Z5542 u102 102),Z2197,Z2197⟩,⟨(R u124 Z3031 124),Z6664,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z724,Z4314,Z724,Z724⟩,⟨Z1500,Z5005,Z1500,Z1500⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5700 u91 91),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3361,Z6963,Z3361,Z3361⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3463,(R (R (R Z7081 u16 16) u80 80) u128 128),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4368,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1555 29),(R (R Z5047 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,Z5745,Z2435,Z2435⟩⟩,⟨⟨Z159,Z3644,(R (R Z7415 u16 16) u80 80),Z159⟩,⟨(R u29 Z1050 29),Z4530,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1822,(R (R Z5323 u56 56) u120 120),Z1822,Z1822⟩,⟨(R u49 Z2579 49),Z6108,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z359,Z3847,Z7537,Z359⟩,⟨Z1183,(R (R Z4720 u56 56) u120 120),Z1183,Z1183⟩,⟨(R u39 Z2039 39),Z5459,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6436,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z518,Z4116,Z518,Z518⟩,⟨Z1353,(R (R Z4894 u56 56) u120 120),Z1353,Z1353⟩,⟨Z2246,Z5586,Z2246,Z2246⟩,⟨Z3180,(R (R Z6787 u16 16) u80 80),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3527,(R (R Z7194 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z934,(R Z4424 u91 91),Z934,Z934⟩,⟨Z1606,Z5224,Z1606,Z1606⟩,⟨(R u49 Z2490 49),(R (R (R Z5803 u56 56) u102 102) u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z187,Z3691,(R (R (R Z7433 u16 16) u80 80) u128 128),Z187⟩,⟨Z1111,(R Z4556 u102 102),Z1111,Z1111⟩,⟨Z1838,Z5368,Z1838,Z1838⟩,⟨Z2628,Z6196,Z2628,Z2628⟩⟩,⟨⟨Z386,Z3880,(R Z7622 u128 128),Z386⟩,⟨Z1206,Z4789,Z1206,Z1206⟩,⟨(R u109 Z2122 109),Z5493,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2956,Z6548,Z2956,Z2956⟩⟩,⟨⟨(R Z561 u91 91),Z4226,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u92 Z1456 92),(R Z4954 u91 91),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u45 Z2301 45),Z5637,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3259 u128 128),Z6821,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3564,(R (R Z7302 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z993,Z4462,Z993,Z993⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5249 u91 91) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2514 113),(R (R Z5859 u56 56) u120 120),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z247,Z3737,(R (R Z7459 u16 16) u80 80),Z247⟩,⟨Z1133,(R Z4620 u102 102),Z1133,Z1133⟩,⟨(R Z1870 u108 108),(R (R Z5408 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2714 113),Z6280,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4015 u102 102),(R Z7734 u108 108),(R u65 Z441 65)⟩,⟨Z1241,Z4820,Z1241,Z1241⟩,⟨Z2170,(R Z5525 u91 91),Z2170,Z2170⟩,⟨Z2989,Z6612,Z2989,Z2989⟩⟩,⟨⟨(R u92 Z605 92),Z4252,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u29 Z1483 29),Z4978,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R Z5674 u91 91) u102 102),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3328,(R Z6880 u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3602,Z7389,(R u65 Z116 65)⟩,⟨(R u92 Z1023 92),(R Z4491 u91 91),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1765,(R Z5279 u102 102),Z1765,Z1765⟩,⟨(R u49 Z2531 49),Z6012,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z328,Z3774,(R (R Z7481 u16 16) u80 80),Z328⟩,⟨Z1155,Z4686,Z1155,Z1155⟩,⟨Z1950,Z5433,Z1950,Z1950⟩,⟨(R Z2782 u120 120),(R (R Z6328 u16 16) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u78 Z491 78),Z4066,(R (R Z7781 u108 108) u128 128),(R u78 Z491 78)⟩,⟨Z1307,(R Z4848 u91 91),Z1307,Z1307⟩,⟨Z2209,(R Z5554 u102 102),Z2209,Z2209⟩,⟨(R u124 Z3080 124),Z6676,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4322 u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1505 29),Z5010,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z5708 u102 102),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3375,(R Z7033 u128 128),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,Z7114,(R u65 Z23 65)⟩,⟨Z900,(R Z4385 u102 102),Z900,Z900⟩,⟨(R u29 Z1565 29),Z5056,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2452,(R (R (R Z5757 u56 56) u102 102) u120 120),Z2452,Z2452⟩⟩,⟨⟨Z164,Z3656,(R (R Z7419 u16 16) u80 80),Z164⟩,⟨(R u93 Z1077 93),Z4535,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1826,Z5334,Z1826,Z1826⟩,⟨(R u49 Z2591 49),Z6132,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z366,Z3854,Z7557,Z366⟩,⟨Z1191,Z4745,Z1191,Z1191⟩,⟨Z2074,Z5466,Z2074,Z2074⟩,⟨(R u49 Z2907 49),Z6456,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z528,Z4191,Z528,Z528⟩,⟨Z1377,Z4903,Z1377,Z1377⟩,⟨Z2253,(R Z5597 u91 91),Z2253,Z2253⟩,⟨(R Z3205 u128 128),(R (R Z6791 u16 16) u80 80),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3533,(R (R Z7199 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z957,(R Z4434 u102 102),Z957,Z957⟩,⟨(R Z1630 u16 16),Z5233,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2499 49),(R (R (R Z5812 u56 56) u102 102) u120 120),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z191,Z3712,(R (R Z7447 u16 16) u80 80),Z191⟩,⟨Z1117,Z4587,Z1117,Z1117⟩,⟨Z1848,Z5375,Z1848,Z1848⟩,⟨(R Z2652 u60 60),Z6212,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z395,Z3884,(R Z7651 u128 128),Z395⟩,⟨Z1213,Z4800,Z1213,Z1213⟩,⟨Z2145,Z5501,Z2145,Z2145⟩,⟨(R Z2968 u60 60),Z6564,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z565,Z4232,Z565,Z565⟩,⟨(R u92 (R Z1460 u91 91) 92),Z4960,(R u92 (R Z1460 u91 91) 92),(R u92 (R Z1460 u91 91) 92)⟩,⟨(R u45 Z2305 45),(R (R Z5643 u56 56) u120 120),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3267,Z6843,Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z88,Z3572,Z7308,Z88⟩,⟨Z1001,Z4467,Z1001,Z1001⟩,⟨Z1729,(R (R (R Z5254 u56 56) u91 91) u120 120),Z1729,Z1729⟩,⟨(R u113 Z2518 113),(R (R Z5871 u56 56) u120 120),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3756,(R (R Z7466 u16 16) u80 80),(R u78 Z281 78)⟩,⟨Z1140,Z4656,Z1140,Z1140⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z5414 u56 56) u120 120),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2742,(R (R Z6301 u16 16) u80 80),Z2742,Z2742⟩⟩,⟨⟨(R Z455 u77 77),Z4027,(R Z7748 u108 108),(R Z455 u77 77)⟩,⟨(R Z1250 u120 120),(R Z4826 u91 91),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2182,(R Z5531 u91 91),Z2182,Z2182⟩,⟨Z2999,(R Z6633 u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4275,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1488 93),(R (R Z4993 u91 91) u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2332 45),(R (R (R Z5689 u56 56) u91 91) u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3337,(R (R Z6932 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R (R Z7402 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1027,(R Z4496 u91 91),Z1027,Z1027⟩,⟨Z1800,(R (R Z5294 u56 56) u120 120),Z1800,Z1800⟩,⟨(R u113 Z2551 113),(R Z6028 u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z334,Z3797,(R (R (R Z7485 u16 16) u80 80) u128 128),Z334⟩,⟨Z1167,(R (R Z4694 u56 56) u120 120),Z1167,Z1167⟩,⟨(R u39 Z1989 39),(R (R Z5439 u56 56) u120 120),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R (R Z2786 u102 102) u120 120),(R (R Z6341 u16 16) u80 80),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨(R u78 Z498 78),Z4078,(R Z7798 u108 108),(R u78 Z498 78)⟩,⟨(R Z1328 u28 28),(R (R Z4855 u56 56) u120 120),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2215,Z5566,Z2215,Z2215⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z6704,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4342,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1527 93),(R Z5022 u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2394 45),(R Z5720 u102 102),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3399,(R Z7061 u108 108),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3420,(R (R Z7073 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z830,(R (R Z4354 u56 56) u120 120),Z830,Z830⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5036,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 Z2409 109),Z5733,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z139,Z3632,(R (R Z7407 u16 16) u80 80),Z139⟩,⟨(R u92 Z1032 92),(R Z4510 u91 91),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R Z1814 u103 103),Z5302,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2556 113),Z6064,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3813,(R Z7500 u128 128),(R Z349 u103 103)⟩,⟨Z1175,Z4706,Z1175,Z1175⟩,⟨(R u39 Z2002 39),(R (R Z5445 u91 91) u102 102),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u39 Z2807 39),(R Z6397 u128 128),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u78 Z504 78),Z4098,Z7833,(R u78 Z504 78)⟩,⟨(R u92 Z1336 92),(R (R (R Z4872 u56 56) u102 102) u120 120),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R Z2237 u108 108),Z5575,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z6779 u16 16) u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3496,(R Z7166 u128 128),(R u65 Z28 65)⟩,⟨Z920,(R (R Z4408 u56 56) u120 120),Z920,Z920⟩,⟨(R u93 Z1581 93),(R (R Z5204 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2460 u16 16),(R (R Z5779 u56 56) u120 120),(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨Z174,Z3677,(R (R Z7426 u16 16) u80 80),Z174⟩,⟨Z1096,Z4546,Z1096,Z1096⟩,⟨Z1831,Z5351,Z1831,Z1831⟩,⟨(R u113 Z2612 113),Z6152,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3873,Z7572,(R Z377 u16 16)⟩,⟨Z1198,Z4770,Z1198,Z1198⟩,⟨Z2083,(R Z5475 u102 102),Z2083,Z2083⟩,⟨(R u113 Z2933 113),Z6480,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z543,Z4203,Z543,Z543⟩,⟨(R Z1384 u28 28),Z4930,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R Z2266 u60 60),(R Z5618 u102 102),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3211,Z6801,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3542,(R (R Z7294 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z984 u91 91),Z4448,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5238 u102 102),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2507 113),Z5842,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z218,Z3721,(R (R (R Z7452 u16 16) u80 80) u128 128),Z218⟩,⟨Z1122,(R Z4603 u102 102),Z1122,Z1122⟩,⟨Z1857,(R Z5384 u102 102),Z1857,Z1857⟩,⟨(R u124 Z2669 124),(R (R Z6235 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z404 u80 80),Z3976,(R Z7666 u128 128),(R Z404 u80 80)⟩,⟨Z1229,(R (R Z4809 u56 56) u120 120),Z1229,Z1229⟩,⟨Z2156,(R Z5509 u91 91),Z2156,Z2156⟩,⟨(R u124 Z2975 124),Z6584,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4239 u56 56) u120 120),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u29 Z1472 29),(R Z4967 u91 91),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2315 109),(R Z5657 u91 91),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3318,(R Z6864 u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3579,Z7320,(R u1 Z99 1)⟩,⟨Z1016,(R Z4475 u91 91),Z1016,Z1016⟩,⟨Z1737,Z5262,Z1737,Z1737⟩,⟨(R u49 Z2524 49),(R (R Z5972 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3762,(R (R (R Z7472 u16 16) u80 80) u108 108),(R Z296 u102 102)⟩,⟨Z1146,Z4668,Z1146,Z1146⟩,⟨Z1940,Z5424,Z1940,Z1940⟩,⟨Z2753,(R (R Z6312 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨(R Z482 u14 14),(R (R Z4036 u56 56) u120 120),Z7754,(R Z482 u14 14)⟩,⟨(R u29 Z1255 29),Z4836,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2187,(R (R Z5538 u56 56) u120 120),Z2187,Z2187⟩,⟨(R Z3023 u60 60),(R (R Z6652 u108 108) u128 128),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R Z4299 u56 56) u120 120),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u93 Z1495 93),(R Z5000 u91 91),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2358 109),(R Z5696 u91 91),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3355,(R (R Z6944 u16 16) u80 80),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3439,(R (R Z7077 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4363,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z5043 u56 56) u120 120),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 Z2421 109),(R (R Z5739 u56 56) u120 120),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z148,Z3639,(R (R Z7411 u16 16) u80 80),Z148⟩,⟨Z1038,(R Z4519 u102 102),Z1038,Z1038⟩,⟨Z1819,Z5312,Z1819,Z1819⟩,⟨(R u49 Z2576 49),Z6084,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z353,Z3841,(R Z7511 u128 128),Z353⟩,⟨Z1180,(R (R Z4716 u56 56) u120 120),Z1180,Z1180⟩,⟨(R u39 Z2032 39),(R Z5452 u91 91),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2835 u120 120),(R Z6424 u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z513,(R (R Z4107 u56 56) u120 120),Z513,Z513⟩,⟨(R u92 Z1347 92),Z4887,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2241,Z5580,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6784 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3505,(R (R Z7190 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z931,Z4419,Z931,Z931⟩,⟨(R u93 Z1594 93),(R Z5213 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R (R Z5798 u56 56) u102 102) u120 120),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z184,Z3683,(R (R Z7430 u16 16) u80 80),Z184⟩,⟨Z1106,Z4551,Z1106,Z1106⟩,⟨Z1835,Z5363,Z1835,Z1835⟩,⟨(R u113 Z2616 113),Z6172,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z382,Z3877,(R Z7614 u108 108),Z382⟩,⟨Z1202,(R Z4775 u102 102),Z1202,Z1202⟩,⟨(R u109 Z2115 109),(R Z5480 u102 102),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2946,Z6540,Z2946,Z2946⟩⟩,⟨⟨Z556,Z4211,Z556,Z556⟩,⟨(R u124 (R u92 Z1452 92) 124),Z4942,(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u45 Z2298 45),(R Z5624 u102 102),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3235,Z6812,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3547,(R (R Z7299 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z989,(R (R Z4454 u56 56) u120 120),Z989,Z989⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5246,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2511 113),Z5852,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3729,(R (R Z7456 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1128,(R Z4615 u102 102),Z1128,Z1128⟩,⟨(R Z1866 u108 108),Z5402,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2705,(R Z6268 u108 108),Z2705,Z2705⟩⟩,⟨⟨Z429,(R Z4002 u91 91),(R Z7681 u128 128),Z429⟩,⟨Z1235,Z4816,Z1235,Z1235⟩,⟨Z2160,Z5520,Z2160,Z2160⟩,⟨(R u124 Z2985 124),(R Z6600 u128 128),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z593,Z4248,Z593,Z593⟩,⟨(R u29 Z1476 29),Z4973,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2320 109),(R Z5666 u91 91),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3324,(R Z6873 u128 128),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3594,(R Z7379 u108 108),(R u1 Z103 1)⟩,⟨(R u92 Z1020 92),(R Z4487 u91 91),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R Z1761 u102 102),Z5271,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2528 49),Z5996,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u39 Z310 39),Z3767,(R (R (R Z7478 u16 16) u80 80) u128 128),(R u39 Z310 39)⟩,⟨Z1151,(R (R Z4678 u56 56) u120 120),Z1151,Z1151⟩,⟨Z1947,Z5429,Z1947,Z1947⟩,⟨Z2769,(R (R (R Z6321 u16 16) u80 80) u108 108),Z2769,Z2769⟩⟩,⟨⟨(R u78 Z486 78),Z4054,(R Z7776 u108 108),(R u78 Z486 78)⟩,⟨(R u93 Z1286 93),(R Z4842 u91 91),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2198,(R (R Z5547 u56 56) u120 120),Z2198,Z2198⟩,⟨(R u124 Z3033 124),Z6668,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z745 u16 16),Z4315,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1501 29),Z5006,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R (R Z5703 u56 56) u91 91) u120 120),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3366,(R Z6975 u108 108),Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3464,(R Z7094 u128 128),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4369,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1556 29),Z5049,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2440,(R (R Z5748 u56 56) u120 120),Z2440,Z2440⟩⟩,⟨⟨Z161,Z3647,(R (R (R Z7416 u16 16) u80 80) u108 108),Z161⟩,⟨(R u29 Z1051 29),Z4531,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1823,Z5326,Z1823,Z1823⟩,⟨(R u49 Z2586 49),(R (R Z6112 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z360,Z3848,(R Z7550 u108 108),Z360⟩,⟨Z1184,Z4730,Z1184,Z1184⟩,⟨Z2041,(R (R Z5460 u56 56) u120 120),Z2041,Z2041⟩,⟨(R Z2839 u103 103),Z6440,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z519,Z4118,Z519,Z519⟩,⟨Z1358,Z4896,Z1358,Z1358⟩,⟨Z2247,(R Z5587 u91 91),Z2247,Z2247⟩,⟨Z3181,(R (R Z6788 u16 16) u80 80),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3528,(R (R (R Z7195 u16 16) u80 80) u108 108),(R u1 Z37 1)⟩,⟨Z936,Z4427,Z936,Z936⟩,⟨(R (R Z1627 u16 16) u28 28),Z5228,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2492 49),(R Z5805 u102 102),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z188,Z3707,(R (R Z7444 u16 16) u80 80),Z188⟩,⟨Z1113,Z4564,Z1113,Z1113⟩,⟨Z1840,(R (R Z5369 u56 56) u120 120),Z1840,Z1840⟩,⟨(R (R Z2649 u56 56) u60 60),Z6200,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z389,Z3881,Z7623,Z389⟩,⟨Z1207,(R (R Z4795 u56 56) u120 120),Z1207,Z1207⟩,⟨Z2133,(R (R Z5495 u56 56) u120 120),Z2133,Z2133⟩,⟨Z2963,Z6552,Z2963,Z2963⟩⟩,⟨⟨(R Z562 u91 91),Z4227,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u124 (R u92 Z1457 92) 124),Z4955,(R u124 (R u92 Z1457 92) 124),(R u124 (R u92 Z1457 92) 124)⟩,⟨(R u45 Z2302 45),(R (R Z5639 u56 56) u120 120),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3260 u128 128),Z6823,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,(R (R Z7303 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z995,Z4463,Z995,Z995⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5251 u91 91),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),Z5862,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z263,Z3738,(R (R (R Z7460 u16 16) u80 80) u128 128),Z263⟩,⟨Z1134,Z4652,Z1134,Z1134⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5410,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2719 113),Z6284,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4022,Z7736,(R u65 Z446 65)⟩,⟨Z1244,(R (R Z4822 u56 56) u120 120),Z1244,Z1244⟩,⟨Z2171,(R Z5526 u91 91),Z2171,Z2171⟩,⟨Z2990,Z6616,Z2990,Z2990⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4254,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1484 93),(R (R Z4987 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,(R (R (R (R Z5676 u56 56) u91 91) u102 102) u120 120),Z2329,Z2329⟩,⟨Z3331,Z6893,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R (R Z7398 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u92 Z1024 92),(R Z4492 u91 91),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u39 Z1770 39),(R (R (R Z5281 u56 56) u102 102) u120 120),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2532 49),Z6016,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z329,Z3793,(R (R (R Z7482 u16 16) u80 80) u128 128),Z329⟩,⟨Z1158,Z4688,Z1158,Z1158⟩,⟨(R u39 Z1983 39),(R Z5434 u102 102),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R Z6336 u16 16) u80 80),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u78 Z492 78),Z4070,Z7782,(R u78 Z492 78)⟩,⟨Z1315,Z4849,Z1315,Z1315⟩,⟨Z2210,(R (R (R Z5555 u56 56) u102 102) u120 120),Z2210,Z2210⟩,⟨(R u124 (R u92 Z3082 92) 124),Z6680,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨Z750,Z4326,Z750,Z750⟩,⟨(R u29 Z1507 29),Z5011,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2385 45),(R (R Z5713 u56 56) u120 120),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3392,(R (R Z7053 u16 16) u80 80),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,Z7116,(R u65 Z24 65)⟩,⟨Z901,Z4402,Z901,Z901⟩,⟨(R u29 Z1566 29),Z5197,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2456,Z5768,Z2456,Z2456⟩⟩,⟨⟨Z165,Z3671,(R (R Z7421 u16 16) u80 80),Z165⟩,⟨(R u93 Z1082 93),Z4536,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1827,Z5335,Z1827,Z1827⟩,⟨(R u113 Z2602 113),Z6136,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z369,Z3855,(R Z7560 u128 128),Z369⟩,⟨Z1193,(R (R Z4747 u56 56) u120 120),Z1193,Z1193⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),Z5467,(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨Z2916,Z6460,Z2916,Z2916⟩⟩,⟨⟨Z530,Z4194,Z530,Z530⟩,⟨Z1380,Z4923,Z1380,Z1380⟩,⟨Z2255,(R Z5599 u102 102),Z2255,Z2255⟩,⟨(R Z3206 u128 128),(R (R (R Z6792 u16 16) u80 80) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3534,(R (R Z7200 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z959,(R Z4435 u102 102),Z959,Z959⟩,⟨(R (R Z1631 u16 16) u28 28),Z5234,(R (R Z1631 u16 16) u28 28),(R (R Z1631 u16 16) u28 28)⟩,⟨(R u49 Z2500 49),(R (R (R Z5813 u56 56) u102 102) u120 120),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z192,Z3713,(R (R Z7448 u16 16) u80 80),Z192⟩,⟨Z1118,(R Z4594 u102 102),Z1118,Z1118⟩,⟨Z1850,Z5376,Z1850,Z1850⟩,⟨(R (R Z2653 u56 56) u60 60),Z6216,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z398,Z3885,(R Z7653 u108 108),Z398⟩,⟨Z1215,(R Z4801 u91 91),Z1215,Z1215⟩,⟨Z2150,Z5502,Z2150,Z2150⟩,⟨(R Z2969 u60 60),(R Z6568 u128 128),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z567,Z4234,Z567,Z567⟩,⟨(R u29 Z1468 29),(R (R Z4962 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2306 45),(R (R Z5648 u56 56) u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3268,(R Z6849 u108 108),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3574,Z7311,(R u1 Z89 1)⟩,⟨Z1002,Z4468,Z1002,Z1002⟩,⟨Z1730,(R Z5256 u91 91),Z1730,Z1730⟩,⟨(R u113 Z2519 113),Z5902,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u78 Z284 78),Z3758,(R (R (R Z7467 u16 16) u80 80) u128 128),(R u78 Z284 78)⟩,⟨Z1142,(R (R Z4659 u56 56) u120 120),Z1142,Z1142⟩,⟨(R (R Z1920 u102 102) u103 103),Z5417,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2743,(R (R Z6303 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨Z459,Z4030,(R Z7749 u108 108),Z459⟩,⟨(R Z1251 u120 120),Z4827,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z2183 u108 108),Z5532,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3012,(R Z6636 u108 108),Z3012,Z3012⟩⟩,⟨⟨(R u78 Z714 78),Z4276,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 Z1489 93),(R Z4995 u91 91),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2334 45),(R Z5691 u91 91),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3339,(R (R Z6934 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,(R (R Z7403 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1028,(R (R (R Z4498 u56 56) u91 91) u120 120),Z1028,Z1028⟩,⟨Z1801,Z5297,Z1801,Z1801⟩,⟨(R u113 Z2552 113),Z6032,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z340,Z3799,(R (R Z7486 u16 16) u80 80),Z340⟩,⟨Z1169,(R (R Z4695 u56 56) u120 120),Z1169,Z1169⟩,⟨(R u39 Z1996 39),Z5441,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2787,(R (R Z6343 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z499,Z4079,(R (R Z7802 u108 108) u128 128),Z499⟩,⟨(R Z1329 u28 28),Z4857,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2230,(R (R Z5568 u56 56) u120 120),Z2230,Z2230⟩,⟨Z3105,(R Z6708 u128 128),Z3105,Z3105⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4343,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1528 93),(R Z5023 u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),(R (R (R Z5721 u56 56) u102 102) u120 120),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3401,(R (R Z7068 u16 16) u80 80),Z3401,Z3401⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3432,(R (R Z7074 u16 16) u80 80),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4355 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1533 93),(R (R Z5038 u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2411 109),(R (R Z5734 u56 56) u120 120),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z141,Z3633,(R (R Z7408 u16 16) u80 80),Z141⟩,⟨(R u92 Z1033 92),(R Z4511 u91 91),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1815,(R (R Z5303 u56 56) u120 120),Z1815,Z1815⟩,⟨(R u113 Z2557 113),Z6068,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3816,(R Z7505 u108 108),(R Z350 u103 103)⟩,⟨Z1177,Z4707,Z1177,Z1177⟩,⟨(R u39 Z2003 39),(R Z5447 u91 91),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2828,Z6404,Z2828,Z2828⟩⟩,⟨⟨Z505,Z4099,(R Z7845 u128 128),Z505⟩,⟨Z1343,(R Z4874 u102 102),Z1343,Z1343⟩,⟨(R Z2238 u108 108),Z5576,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6780 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3498,(R (R Z7173 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z921,Z4414,Z921,Z921⟩,⟨(R u93 Z1582 93),Z5208,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2461 u16 16),(R (R Z5784 u56 56) u120 120),(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨Z176,Z3679,(R (R (R Z7427 u16 16) u80 80) u108 108),Z176⟩,⟨Z1099,Z4547,Z1099,Z1099⟩,⟨Z1832,(R Z5352 u91 91),Z1832,Z1832⟩,⟨(R u113 Z2613 113),Z6156,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3874,(R Z7577 u128 128),(R Z378 u16 16)⟩,⟨Z1199,Z4771,Z1199,Z1199⟩,⟨(R u45 Z2084 45),(R Z5476 u102 102),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2934 113),Z6484,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z545,(R Z4206 u91 91),Z545,Z545⟩,⟨(R Z1385 u28 28),Z4932,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R Z2267 u60 60),(R Z5619 u102 102),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3216,(R Z6805 u128 128),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3543,(R (R Z7295 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z985,Z4450,Z985,Z985⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5240,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2508 113),(R (R Z5843 u56 56) u120 120),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3722,(R (R Z7453 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1124,(R (R (R Z4606 u56 56) u102 102) u120 120),Z1124,Z1124⟩,⟨Z1860,(R Z5385 u102 102),Z1860,Z1860⟩,⟨(R u124 Z2674 124),Z6244,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z405 u80 80),Z3991,(R Z7669 u108 108),(R Z405 u80 80)⟩,⟨Z1230,Z4811,Z1230,Z1230⟩,⟨Z2157,(R Z5512 u102 102),Z2157,Z2157⟩,⟨Z2978,Z6588,Z2978,Z2978⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4240 u56 56) u120 120),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u29 Z1473 29),Z4968,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2316 109),(R (R (R Z5659 u56 56) u91 91) u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3319,(R Z6865 u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3589,Z7327,(R u1 Z100 1)⟩,⟨(R u92 Z1017 92),(R (R Z4478 u91 91) u102 102),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1753,(R (R Z5264 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u49 Z2525 49),Z5980,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z300,Z3763,(R (R (R (R Z7473 u16 16) u80 80) u108 108) u128 128),Z300⟩,⟨Z1147,Z4671,Z1147,Z1147⟩,⟨Z1943,Z5425,Z1943,Z1943⟩,⟨Z2754,(R (R Z6313 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z483,Z4042,(R Z7762 u128 128),Z483⟩,⟨(R u29 Z1261 29),Z4837,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2188 u108 108),Z5540,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3026 124),Z6656,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R Z4300 u56 56) u120 120),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u93 Z1497 93),(R Z5001 u91 91),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z5697 u91 91),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3357,(R (R (R Z6945 u16 16) u80 80) u128 128),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3460,(R (R Z7078 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4366,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1553,Z5045,Z1553,Z1553⟩,⟨(R u109 Z2424 109),Z5741,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z153,Z3641,(R (R Z7413 u16 16) u80 80),Z153⟩,⟨Z1042,Z4527,Z1042,Z1042⟩,⟨Z1820,Z5321,Z1820,Z1820⟩,⟨(R u49 Z2577 49),Z6088,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z354,Z3843,Z7522,Z354⟩,⟨Z1181,(R (R Z4718 u56 56) u120 120),Z1181,Z1181⟩,⟨(R u39 Z2034 39),(R Z5453 u91 91),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6428,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z515,(R (R Z4108 u56 56) u120 120),Z515,Z515⟩,⟨(R u92 Z1348 92),Z4888,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2243,(R (R Z5582 u56 56) u120 120),Z2243,Z2243⟩,⟨Z3158,(R (R Z6785 u16 16) u80 80),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3506,(R (R Z7192 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z932,(R Z4422 u91 91),Z932,Z932⟩,⟨(R u93 Z1595 93),(R (R Z5218 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),(R Z5800 u102 102),(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z185,Z3684,(R (R Z7431 u16 16) u80 80),Z185⟩,⟨Z1107,Z4552,Z1107,Z1107⟩,⟨Z1836,(R Z5364 u102 102),Z1836,Z1836⟩,⟨(R u113 Z2617 113),(R (R Z6173 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z383,Z3878,(R (R Z7617 u108 108) u128 128),Z383⟩,⟨Z1203,(R (R Z4780 u56 56) u120 120),Z1203,Z1203⟩,⟨(R u109 Z2116 109),Z5488,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2952,(R Z6541 u108 108),Z2952,Z2952⟩⟩,⟨⟨(R Z559 u91 91),Z4215,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u124 (R u92 Z1454 92) 124),(R (R Z4948 u56 56) u120 120),(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R u45 Z2299 45),(R (R Z5634 u56 56) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3237,Z6813,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3555,(R (R (R Z7300 u16 16) u80 80) u108 108),(R u65 Z66 65)⟩,⟨Z990,(R (R Z4455 u56 56) u120 120),Z990,Z990⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5247 u91 91),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2512 113),(R (R Z5853 u56 56) u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3733,(R (R Z7457 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1131,(R Z4616 u102 102),Z1131,Z1131⟩,⟨(R Z1868 u108 108),Z5403,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2708 113),Z6272,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4007,(R Z7686 u128 128),(R u65 Z434 65)⟩,⟨Z1238,(R Z4817 u102 102),Z1238,Z1238⟩,⟨Z2161,(R Z5521 u91 91),Z2161,Z2161⟩,⟨(R u124 Z2986 124),(R Z6604 u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u92 Z594 92),Z4250,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u29 Z1477 29),(R (R Z4975 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),(R (R (R Z5668 u56 56) u91 91) u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3325,Z6874,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3595,(R (R Z7382 u108 108) u128 128),(R u1 Z104 1)⟩,⟨Z1021,(R Z4488 u91 91),Z1021,Z1021⟩,⟨Z1762,(R (R Z5273 u56 56) u120 120),Z1762,Z1762⟩,⟨(R u49 Z2529 49),(R Z6004 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u39 Z315 39),Z3771,(R (R Z7479 u16 16) u80 80),(R u39 Z315 39)⟩,⟨Z1152,(R (R Z4679 u56 56) u120 120),Z1152,Z1152⟩,⟨Z1948,Z5430,Z1948,Z1948⟩,⟨Z2778,(R (R (R Z6323 u16 16) u80 80) u108 108),Z2778,Z2778⟩⟩,⟨⟨Z488,Z4055,(R Z7777 u108 108),Z488⟩,⟨(R u93 Z1287 93),(R (R (R Z4845 u56 56) u91 91) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2199,(R Z5552 u102 102),Z2199,Z2199⟩,⟨Z3042,(R Z6672 u128 128),Z3042,Z3042⟩⟩,⟨⟨(R Z746 u16 16),Z4318,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1502 29),Z5007,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2382,(R (R (R Z5704 u56 56) u91 91) u120 120),Z2382,Z2382⟩,⟨Z3368,(R Z7002 u108 108),Z3368,Z3368⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,Z7095,(R u65 Z21 65)⟩,⟨Z883,Z4370,Z883,Z883⟩,⟨(R u29 Z1557 29),(R (R Z5052 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2441,(R (R Z5749 u56 56) u120 120),Z2441,Z2441⟩⟩,⟨⟨Z162,Z3649,(R (R Z7417 u16 16) u80 80),Z162⟩,⟨(R u93 Z1070 93),Z4532,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1824,Z5330,Z1824,Z1824⟩,⟨(R u49 Z2588 49),Z6120,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z363,Z3849,Z7552,Z363⟩,⟨Z1186,Z4731,Z1186,Z1186⟩,⟨Z2045,Z5463,Z2045,Z2045⟩,⟨(R u49 Z2895 49),Z6444,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z522,Z4119,Z522,Z522⟩,⟨Z1374,(R (R Z4899 u56 56) u120 120),Z1374,Z1374⟩,⟨Z2249,(R (R Z5589 u91 91) u102 102),Z2249,Z2249⟩,⟨Z3182,(R (R Z6789 u16 16) u80 80),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3530,(R (R Z7196 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z941,Z4428,Z941,Z941⟩,⟨(R Z1628 u28 28),Z5230,(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R u49 Z2493 49),(R (R (R Z5807 u56 56) u102 102) u120 120),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z189,Z3708,(R (R Z7445 u16 16) u80 80),Z189⟩,⟨Z1114,(R (R Z4575 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1845,Z5372,Z1845,Z1845⟩,⟨(R (R Z2650 u56 56) u60 60),Z6204,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z391,Z3882,(R Z7629 u128 128),Z391⟩,⟨Z1209,Z4798,Z1209,Z1209⟩,⟨Z2136,Z5497,Z2136,Z2136⟩,⟨Z2964,Z6556,Z2964,Z2964⟩⟩,⟨⟨(R Z563 u91 91),Z4230,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u124 (R u92 Z1458 92) 124),(R Z4957 u102 102),(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R u45 Z2303 45),Z5641,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3261 u128 128),(R Z6828 u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3568,(R (R Z7305 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z996,Z4464,Z996,Z996⟩,⟨Z1712,(R Z5252 u91 91),Z1712,Z1712⟩,⟨(R u113 Z2516 113),(R (R Z5864 u56 56) u120 120),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z270,Z3739,(R (R (R Z7461 u16 16) u80 80) u108 108),Z270⟩,⟨Z1135,Z4654,Z1135,Z1135⟩,⟨(R u45 Z1879 45),Z5411,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2720 113),(R (R Z6293 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4023,Z7737,(R u65 Z447 65)⟩,⟨Z1248,Z4824,Z1248,Z1248⟩,⟨Z2179,(R (R (R Z5528 u56 56) u91 91) u120 120),Z2179,Z2179⟩,⟨Z2991,Z6620,Z2991,Z2991⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4271,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1485 93),Z4989,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2330 45),(R (R Z5678 u91 91) u102 102),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3333,(R Z6900 u128 128),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,(R (R Z7399 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1025,(R Z4494 u91 91),Z1025,Z1025⟩,⟨Z1789,(R Z5283 u102 102),Z1789,Z1789⟩,⟨(R u113 Z2549 113),Z6020,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z331,Z3794,(R (R Z7483 u16 16) u80 80),Z331⟩,⟨Z1160,Z4691,Z1160,Z1160⟩,⟨(R u39 Z1984 39),Z5436,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R Z2784 u102 102) u120 120),(R (R Z6337 u16 16) u80 80),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4074 u91 91),Z7787,(R u78 Z496 78)⟩,⟨Z1316,(R Z4850 u102 102),Z1316,Z1316⟩,⟨Z2211,(R Z5557 u102 102),Z2211,Z2211⟩,⟨(R u124 (R u92 Z3087 92) 124),Z6692,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨Z767,Z4327,Z767,Z767⟩,⟨(R u29 Z1509 29),Z5014,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2386 45),(R Z5718 u102 102),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3395,Z7056,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R Z7138 u108 108),(R u65 Z25 65)⟩,⟨Z906,Z4403,Z906,Z906⟩,⟨(R u29 Z1567 29),Z5198,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2457 u16 16),(R (R Z5770 u56 56) u120 120),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z166,Z3672,(R (R (R Z7422 u16 16) u80 80) u128 128),Z166⟩,⟨(R u93 Z1083 93),(R (R Z4538 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1828,(R (R Z5336 u56 56) u120 120),Z1828,Z1828⟩,⟨(R u113 Z2603 113),(R Z6144 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z372,Z3861,(R Z7563 u128 128),Z372⟩,⟨Z1195,Z4750,Z1195,Z1195⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R Z5469 u56 56) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R u113 Z2921 113),(R Z6468 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z531,Z4195,Z531,Z531⟩,⟨(R Z1381 u28 28),Z4924,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2257,(R (R Z5604 u56 56) u120 120),Z2257,Z2257⟩,⟨(R Z3207 u128 128),Z6793,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3536,(R (R (R Z7201 u16 16) u80 80) u128 128),(R u1 Z42 1)⟩,⟨Z960,Z4442,Z960,Z960⟩,⟨(R (R Z1632 u16 16) u28 28),(R Z5235 u91 91),(R (R Z1632 u16 16) u28 28),(R (R Z1632 u16 16) u28 28)⟩,⟨(R u49 Z2502 49),(R Z5816 u102 102),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z193,Z3716,(R (R Z7449 u16 16) u80 80),Z193⟩,⟨Z1119,(R Z4595 u102 102),Z1119,Z1119⟩,⟨Z1851,(R (R Z5378 u56 56) u120 120),Z1851,Z1851⟩,⟨(R (R Z2654 u56 56) u60 60),Z6220,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R Z400 u80 80),Z3886,(R Z7659 u128 128),(R Z400 u80 80)⟩,⟨Z1218,Z4802,Z1218,Z1218⟩,⟨Z2151,(R (R Z5504 u56 56) u120 120),Z2151,Z2151⟩,⟨(R Z2970 u60 60),Z6572,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z569,Z4235,Z569,Z569⟩,⟨(R u29 Z1469 29),Z4964,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2312 45),(R (R Z5649 u56 56) u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3274,Z6851,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3575,(R Z7313 u108 108),(R u1 Z90 1)⟩,⟨Z1005,(R Z4470 u91 91),Z1005,Z1005⟩,⟨Z1733,(R Z5257 u91 91),Z1733,Z1733⟩,⟨(R u113 Z2520 113),Z5956,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z285,Z3759,(R (R (R Z7468 u16 16) u80 80) u108 108),Z285⟩,⟨Z1143,(R (R Z4660 u56 56) u120 120),Z1143,Z1143⟩,⟨Z1925,(R Z5419 u91 91),Z1925,Z1925⟩,⟨Z2744,(R (R Z6304 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨Z469,Z4031,(R Z7750 u108 108),Z469⟩,⟨(R Z1252 u120 120),(R Z4829 u102 102),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R Z2184 u108 108),(R Z5533 u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3017,(R Z6640 u108 108),Z3017,Z3017⟩⟩,⟨⟨(R u78 Z715 78),(R Z4280 u102 102),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u93 Z1490 93),(R Z4996 u91 91),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2335 45),(R Z5692 u91 91),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3341,(R (R Z6936 u16 16) u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,(R (R (R Z7404 u16 16) u80 80) u108 108),(R u65 Z128 65)⟩,⟨(R u92 Z1029 92),(R (R (R Z4500 u56 56) u91 91) u120 120),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1811,Z5298,Z1811,Z1811⟩,⟨(R u113 Z2553 113),Z6036,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z343,Z3800,(R (R (R Z7488 u16 16) u80 80) u128 128),Z343⟩,⟨Z1170,(R (R Z4696 u56 56) u120 120),Z1170,Z1170⟩,⟨(R u39 Z1998 39),Z5442,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u39 Z2801 39),(R (R Z6344 u16 16) u80 80),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z501,Z4080,Z7803,Z501⟩,⟨(R Z1330 u28 28),Z4858,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2233,Z5570,Z2233,Z2233⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6749 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4350,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R (R (R Z5025 u56 56) u102 102) u120 120),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z5723 u102 102),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3403,(R (R Z7069 u16 16) u80 80),Z3403,Z3403⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3434,(R (R (R Z7075 u16 16) u80 80) u108 108),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4356 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5041,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2412 109),Z5737,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z146,Z3635,(R (R Z7409 u16 16) u80 80),Z146⟩,⟨Z1034,(R Z4512 u91 91),Z1034,Z1034⟩,⟨(R Z1817 u103 103),(R (R Z5308 u56 56) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2558 113),(R Z6076 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3823,Z7506,(R Z351 u103 103)⟩,⟨Z1178,(R (R Z4714 u56 56) u120 120),Z1178,Z1178⟩,⟨Z2030,(R Z5448 u91 91),Z2030,Z2030⟩,⟨Z2831,Z6412,Z2831,Z2831⟩⟩,⟨⟨Z509,Z4102,Z509,Z509⟩,⟨(R u92 Z1344 92),(R Z4875 u102 102),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R Z2239 u108 108),(R (R Z5577 u56 56) u120 120),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6781 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3500,Z7183,(R u65 Z30 65)⟩,⟨Z926,Z4415,Z926,Z926⟩,⟨(R u93 Z1583 93),Z5209,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z5785 u56 56) u120 120),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z178,Z3680,(R (R Z7428 u16 16) u80 80),Z178⟩,⟨Z1101,Z4548,Z1101,Z1101⟩,⟨Z1833,(R Z5357 u91 91),Z1833,Z1833⟩,⟨(R u113 Z2614 113),Z6160,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3875,(R Z7598 u108 108),(R Z379 u16 16)⟩,⟨Z1200,(R Z4772 u91 91),Z1200,Z1200⟩,⟨(R u45 Z2089 45),(R (R (R Z5477 u56 56) u102 102) u120 120),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2939 113),(R Z6489 u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z547,(R Z4207 u91 91),Z547,Z547⟩,⟨(R u92 Z1450 92),(R (R Z4933 u56 56) u120 120),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R Z2268 u60 60),(R (R (R Z5621 u56 56) u102 102) u120 120),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3232,Z6806,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3545,(R (R Z7297 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z986 u91 91),Z4451,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5243 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2509 113),(R (R Z5848 u56 56) u120 120),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3724,(R (R (R Z7454 u16 16) u80 80) u108 108),(R u65 Z226 65)⟩,⟨Z1125,(R (R (R Z4607 u56 56) u102 102) u120 120),Z1125,Z1125⟩,⟨Z1863,(R (R (R Z5386 u56 56) u102 102) u120 120),Z1863,Z1863⟩,⟨(R Z2677 u120 120),Z6248,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z406,Z3998,(R (R Z7672 u108 108) u128 128),Z406⟩,⟨Z1232,Z4812,Z1232,Z1232⟩,⟨Z2158,(R (R Z5517 u56 56) u120 120),Z2158,Z2158⟩,⟨(R u124 Z2983 124),Z6592,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4246,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u29 Z1474 29),(R Z4970 u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2318 109),(R Z5661 u91 91),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3320,(R (R Z6868 u108 108) u128 128),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3591,(R Z7331 u128 128),(R u1 Z101 1)⟩,⟨Z1018,(R (R Z4479 u91 91) u102 102),Z1018,Z1018⟩,⟨(R Z1759 u102 102),Z5266,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2526 49),Z5984,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z308,Z3764,(R (R Z7476 u16 16) u80 80),Z308⟩,⟨Z1148,Z4672,Z1148,Z1148⟩,⟨Z1945,Z5426,Z1945,Z1945⟩,⟨(R Z2755 u56 56),(R (R Z6316 u16 16) u80 80),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z484 u14 14),Z4043,(R Z7769 u108 108),(R Z484 u14 14)⟩,⟨(R u29 Z1267 29),(R Z4838 u91 91),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2189,Z5541,Z2189,Z2189⟩,⟨(R u124 Z3030 124),Z6660,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4312,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5003 u102 102),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2361 109),(R (R (R Z5698 u56 56) u91 91) u120 120),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3359,(R Z6952 u108 108),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3462,(R (R Z7080 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4367,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1554 29),Z5046,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2433 u103 103),(R (R Z5743 u56 56) u120 120),(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨Z158,Z3642,(R (R Z7414 u16 16) u80 80),Z158⟩,⟨(R u29 Z1044 29),Z4528,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1821,Z5322,Z1821,Z1821⟩,⟨(R u49 Z2578 49),Z6092,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z356,Z3845,(R Z7532 u108 108),Z356⟩,⟨Z1182,(R (R Z4719 u56 56) u120 120),Z1182,Z1182⟩,⟨(R u39 Z2035 39),Z5458,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6432,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z517,Z4114,Z517,Z517⟩,⟨(R u92 Z1349 92),(R (R Z4890 u56 56) u120 120),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2244,(R (R Z5583 u56 56) u120 120),Z2244,Z2244⟩,⟨Z3169,(R (R (R Z6786 u16 16) u80 80) u108 108),Z3169,Z3169⟩⟩⟩,⟨⟨⟨Z35,Z3512,(R (R Z7193 u16 16) u80 80),Z35⟩,⟨Z933,(R Z4423 u91 91),Z933,Z933⟩,⟨(R Z1604 u91 91),Z5221,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R Z5801 u102 102),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z186,Z3688,(R (R Z7432 u16 16) u80 80),Z186⟩,⟨Z1108,(R Z4555 u102 102),Z1108,Z1108⟩,⟨Z1837,Z5367,Z1837,Z1837⟩,⟨Z2626,Z6184,Z2626,Z2626⟩⟩,⟨⟨Z385,Z3879,Z7618,Z385⟩,⟨Z1204,Z4783,Z1204,Z1204⟩,⟨(R u109 Z2121 109),(R (R Z5490 u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2953,(R Z6544 u108 108),Z2953,Z2953⟩⟩,⟨⟨Z560,(R Z4219 u102 102),Z560,Z560⟩,⟨(R u124 (R u92 Z1455 92) 124),Z4952,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u45 Z2300 45),Z5636,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3258 u128 128),(R Z6817 u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3563,(R (R Z7301 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z992,(R (R Z4456 u56 56) u120 120),Z992,Z992⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5248 u91 91),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z5858 u56 56) u120 120),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3735,(R (R Z7458 u16 16) u80 80),(R Z244 u77 77)⟩,⟨Z1132,(R Z4619 u102 102),Z1132,Z1132⟩,⟨(R Z1869 u108 108),(R (R Z5404 u56 56) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2713 113),Z6276,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4008,(R Z7687 u128 128),(R u65 Z440 65)⟩,⟨Z1239,Z4819,Z1239,Z1239⟩,⟨Z2162,(R (R Z5523 u91 91) u102 102),Z2162,Z2162⟩,⟨(R u124 Z2988 124),Z6608,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u92 Z599 92),Z4251,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u29 Z1478 29),Z4977,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2325 109),(R (R Z5673 u91 91) u102 102),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3327,(R Z6877 u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3596,Z7383,(R u65 Z115 65)⟩,⟨Z1022,(R Z4490 u91 91),Z1022,Z1022⟩,⟨(R Z1763 u102 102),(R Z5278 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2530 49),Z6008,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u39 Z320 39),Z3773,(R (R Z7480 u16 16) u80 80),(R u39 Z320 39)⟩,⟨Z1154,(R (R Z4680 u56 56) u120 120),Z1154,Z1154⟩,⟨Z1949,(R Z5431 u91 91),Z1949,Z1949⟩,⟨(R (R Z2781 u102 102) u120 120),(R (R (R Z6324 u16 16) u80 80) u108 108),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨Z489,Z4062,(R Z7778 u108 108),Z489⟩,⟨(R Z1304 u91 91),(R Z4847 u91 91),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2205,(R Z5553 u102 102),Z2205,Z2205⟩,⟨(R Z3051 u91 91),Z6673,(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨(R Z747 u16 16),Z4319,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1504 29),(R (R Z5008 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2383 45),(R Z5707 u91 91),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3373,Z7012,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3467,Z7113,(R u65 Z22 65)⟩,⟨Z894,(R Z4374 u91 91),Z894,Z894⟩,⟨(R u29 Z1564 29),(R (R Z5053 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2447,Z5752,Z2447,Z2447⟩⟩,⟨⟨Z163,Z3651,(R (R Z7418 u16 16) u80 80),Z163⟩,⟨(R u93 Z1076 93),Z4534,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1825,Z5333,Z1825,Z1825⟩,⟨(R u49 Z2589 49),Z6124,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z365,Z3852,(R Z7556 u128 128),Z365⟩,⟨Z1190,Z4732,Z1190,Z1190⟩,⟨(R Z2056 u56 56),(R Z5464 u102 102),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u49 Z2902 49),(R Z6445 u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z524,Z4120,Z524,Z524⟩,⟨Z1376,(R (R Z4900 u56 56) u120 120),Z1376,Z1376⟩,⟨Z2251,(R (R (R Z5594 u56 56) u91 91) u120 120),Z2251,Z2251⟩,⟨Z3183,(R (R Z6790 u16 16) u80 80),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3531,(R (R Z7197 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z954,Z4431,Z954,Z954⟩,⟨(R (R Z1629 u16 16) u28 28),(R (R Z5231 u56 56) u120 120),(R (R Z1629 u16 16) u28 28),(R (R Z1629 u16 16) u28 28)⟩,⟨(R u49 Z2497 49),(R Z5809 u102 102),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z190,Z3710,(R (R (R Z7446 u16 16) u80 80) u108 108),Z190⟩,⟨Z1116,(R (R Z4576 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1847,(R Z5373 u102 102),Z1847,Z1847⟩,⟨(R Z2651 u56 56),(R Z6208 u108 108),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z392,Z3883,(R Z7631 u128 128),Z392⟩,⟨Z1212,Z4799,Z1212,Z1212⟩,⟨Z2144,(R (R Z5499 u56 56) u120 120),Z2144,Z2144⟩,⟨Z2965,Z6560,Z2965,Z2965⟩⟩,⟨⟨(R Z564 u91 91),Z4231,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u124 (R u92 Z1459 92) 124),Z4959,(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨(R u45 Z2304 45),Z5642,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3263,(R Z6841 u108 108),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3569,(R (R (R Z7306 u16 16) u80 80) u128 128),(R u65 Z71 65)⟩,⟨Z999,Z4466,Z999,Z999⟩,⟨Z1723,(R Z5253 u91 91),Z1723,Z1723⟩,⟨(R u113 Z2517 113),(R (R Z5865 u56 56) u120 120),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u78 Z275 78),Z3741,(R (R Z7463 u16 16) u80 80),(R u78 Z275 78)⟩,⟨Z1137,Z4655,Z1137,Z1137⟩,⟨(R u45 Z1880 45),(R (R Z5413 u56 56) u120 120),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2734,(R (R Z6300 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z452 65),Z4026,(R Z7741 u108 108),(R u65 Z452 65)⟩,⟨(R Z1249 u120 120),Z4825,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2180,(R Z5530 u91 91),Z2180,Z2180⟩,⟨Z2997,(R Z6632 u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4274,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1486 93),(R Z4991 u91 91),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2331 45),(R (R Z5679 u91 91) u102 102),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3335,Z6930,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3615,(R (R Z7401 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u92 Z1026 92),(R Z4495 u91 91),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1799,(R Z5284 u102 102),Z1799,Z1799⟩,⟨(R u113 Z2550 113),Z6024,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z332,Z3795,(R (R Z7484 u16 16) u80 80),Z332⟩,⟨Z1166,Z4692,Z1166,Z1166⟩,⟨(R u39 Z1987 39),Z5437,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2785 u102 102),(R (R Z6340 u16 16) u80 80),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u78 Z497 78),(R Z4075 u91 91),Z7792,(R u78 Z497 78)⟩,⟨Z1327,Z4852,Z1327,Z1327⟩,⟨Z2212,(R Z5558 u102 102),Z2212,Z2212⟩,⟨(R u124 (R u92 Z3093 92) 124),Z6696,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨Z768,(R Z4335 u102 102),Z768,Z768⟩,⟨(R Z1526 u14 14),(R (R Z5017 u56 56) u120 120),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z5719 u102 102),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3397,Z7060,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3493,Z7147,(R u65 Z26 65)⟩,⟨Z907,(R (R Z4405 u56 56) u120 120),Z907,Z907⟩,⟨(R u29 Z1568 29),(R Z5199 u102 102),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2458 u16 16),Z5772,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z167,Z3674,(R (R Z7424 u16 16) u80 80),Z167⟩,⟨Z1091,(R (R Z4539 u56 56) u120 120),Z1091,Z1091⟩,⟨Z1829,Z5342,Z1829,Z1829⟩,⟨(R u113 Z2604 113),Z6148,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3866,(R Z7565 u128 128),(R Z374 u16 16)⟩,⟨Z1196,Z4768,Z1196,Z1196⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),Z5471,(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R u113 Z2927 113),Z6472,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z539,Z4198,Z539,Z539⟩,⟨(R Z1382 u28 28),(R Z4925 u91 91),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2260,Z5606,Z2260,Z2260⟩,⟨(R Z3208 u128 128),Z6794,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3538,(R Z7237 u128 128),(R u1 Z43 1)⟩,⟨Z968,Z4444,Z968,Z968⟩,⟨(R u92 Z1637 92),Z5236,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u49 Z2505 49),(R (R Z5839 u56 56) u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z194,Z3718,(R (R Z7450 u16 16) u80 80),Z194⟩,⟨Z1120,(R Z4596 u102 102),Z1120,Z1120⟩,⟨Z1854,Z5380,Z1854,Z1854⟩,⟨(R u124 Z2662 124),Z6224,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z401 u80 80),Z3887,(R Z7660 u108 108),(R Z401 u80 80)⟩,⟨(R Z1224 u56 56),(R Z4804 u102 102),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2152,(R (R Z5505 u56 56) u120 120),Z2152,Z2152⟩,⟨(R Z2972 u60 60),(R Z6576 u108 108),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z574,Z4236,Z574,Z574⟩,⟨(R u29 Z1470 29),Z4965,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),Z5652,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3280,Z6858,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3577,Z7315,(R u1 Z91 1)⟩,⟨Z1008,(R Z4471 u91 91),Z1008,Z1008⟩,⟨Z1735,(R Z5259 u102 102),Z1735,Z1735⟩,⟨(R u113 Z2521 113),Z5960,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u78 Z287 78),Z3760,(R (R (R Z7469 u16 16) u80 80) u108 108),(R u78 Z287 78)⟩,⟨Z1144,Z4666,Z1144,Z1144⟩,⟨Z1936,Z5420,Z1936,Z1936⟩,⟨Z2751,(R (R Z6309 u16 16) u80 80),Z2751,Z2751⟩⟩,⟨⟨Z473,(R (R Z4034 u56 56) u120 120),(R Z7752 u108 108),Z473⟩,⟨(R Z1253 u120 120),Z4831,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z2185 u108 108),Z5535,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3018,(R Z6644 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4288,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 Z1492 93),(R Z4997 u91 91),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2337 45),(R Z5693 u91 91),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3351,(R (R Z6938 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,(R (R Z7405 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u92 Z1030 92),(R Z4506 u91 91),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R Z1812 u103 103),(R (R Z5299 u56 56) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2554 113),Z6052,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z347,Z3808,Z7489,Z347⟩,⟨Z1172,Z4702,Z1172,Z1172⟩,⟨(R u39 Z1999 39),(R Z5443 u91 91),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2802,(R (R (R Z6345 u16 16) u80 80) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R u78 Z502 78),(R Z4086 u102 102),Z7808,(R u78 Z502 78)⟩,⟨(R Z1333 u28 28),(R (R Z4864 u56 56) u120 120),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2235,Z5571,Z2235,Z2235⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6764 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4351,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1530 93),(R Z5027 u102 102),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z5724 u102 102),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3413,(R (R Z7070 u16 16) u80 80),Z3413,Z3413⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39425 ok39425)
