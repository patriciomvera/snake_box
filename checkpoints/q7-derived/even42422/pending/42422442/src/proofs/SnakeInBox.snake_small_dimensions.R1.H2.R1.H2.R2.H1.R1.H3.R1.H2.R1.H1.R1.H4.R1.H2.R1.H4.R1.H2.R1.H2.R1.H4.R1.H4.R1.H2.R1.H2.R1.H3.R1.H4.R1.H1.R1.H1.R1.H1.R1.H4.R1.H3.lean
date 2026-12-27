import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s31340 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228009) (lf 57349) (lf 57349)) (node (lf 15637880997) (lf 10603839518) (lf 15637880997) (lf 15637880997)) (node (lf 128107668906183) (lf 1107970729880502284) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908841) (lf 6789077440436839301140) (lf 1908841) (lf 1908841))) (node (node (lf 1122437) (lf 810743601377476654) (lf 1122437) (lf 1122437)) (node (lf 12148170899) (lf 954858784151945262) (lf 12148170899) (lf 12148170899)) (node (lf 51132995510293) (lf 90170355908644) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192107241) (lf 8560262117887677497380) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46732801187861) (lf 131955087138892) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639157) (lf 117659958689846) (lf 12416639157) (lf 12416639157)) (node (lf 761939) (lf 1098987171132375110) (lf 761939) (lf 761939)) (lf 1139548161054703836)) (node (node (lf 8117414155484147122316) (lf 7379508363183486566428) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292319) (lf 123159530176596) (lf 12819292319) (lf 12819292319)) (node (lf 794713) (lf 8560181037701221892104) (lf 794713) (lf 794713)) (lf 3162407))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 8633859947400709554314) (lf 7084360466799689891884) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5167996997) (lf 1062934733740933134) (lf 5167996997) (lf 5167996997)) (node (lf 16040960235) (lf 7969885233938512265236) (lf 16040960235) (lf 16040960235))) (node (node (lf 42333143932933) (lf 864790095440904244) (lf 42333143932933) (lf 42333143932933)) (node (lf 134702322573461) (lf 139649654702126) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098997070630109332) (lf 972868789379727398) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 68727329169461) (lf 1062950674377506872) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3691175955) (lf 139646433083459) (lf 3691175955) (lf 3691175955)) (node (lf 1564843) (lf 8265096213702441074752) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 1071986464089030764) (lf 2056403) (lf 2056403)) (lf 8523620417)) (node (node (lf 15101075613) (lf 7527172387765978988572) (lf 15101075613) (lf 15101075613)) (node (lf 614467) (lf 16913399932) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 6125057699778824273932) (lf 1990887) (lf 1990887)) (lf 3391797))) (node (node (node (lf 11074084997) (lf 774708756574732316) (lf 11074084997) (lf 11074084997)) (node (lf 1062952877763674252) (lf 8265060173910305767468) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7449731143) (lf 972862741596012564) (lf 7449731143) (lf 7449731143)) (node (lf 139104127639725) (lf 7305739397988488773654) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 25840603750411) (lf 900827140743299136) (lf 25840603750411) (lf 25840603750411)) (node (lf 1499191) (lf 112162266251316) (lf 1499191) (lf 1499191)) (node (lf 135804250415315) (lf 972878684984377400) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135041811574325428) (lf 1044953867785797700) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 963870386419851398) (lf 15033172035) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4094074909) (lf 112163608428616) (lf 4094074909) (lf 4094074909)) (node (lf 15101305045) (lf 7305577260705321746440) (lf 15101305045) (lf 15101305045)) (lf 3293449)) (node (node (lf 11611185285) (lf 9371909845535072895004) (lf 11611185285) (lf 11611185285)) (node (lf 98531217785703672605851654) (lf 828747552714588168) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693605) (lf 8560262104693537964044) (lf 7315693605) (lf 7315693605)) (lf 3293509))) (node (node (node (lf 9597689991) (lf 1144000075715338268) (lf 9597689991) (lf 9597689991)) (node (lf 131403384938639) (lf 7896026214343152943150) (lf 131403384938639) (lf 131403384938639)) (node (lf 7718232147) (lf 891797948437413910) (lf 7718232147) (lf 7718232147)) (node (lf 1957999) (lf 747687702660694052) (lf 1957999) (lf 1957999))) (node (node (lf 1171593) (lf 109962102161480) (lf 1171593) (lf 1171593)) (node (lf 135801968418967) (lf 139650057355316) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348821) (lf 129752774836292) (lf 53332287348821) (lf 53332287348821)) (node (lf 1144050111280234678) (lf 9076861052532334362712) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1261056277933621256) (lf 7895918118056491204636) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1564735) (lf 9298167931624653324364) (lf 1564735) (lf 1564735)) (node (lf 6376054863) (lf 7969741112153366380552) (lf 6376054863) (lf 6376054863)) (lf 3440925)) (node (node (lf 11745419399) (lf 7084369466302363254814) (lf 11745419399) (lf 11745419399)) (node (lf 5973286983) (lf 1107970729612066824) (lf 5973286983) (lf 5973286983)) (node (lf 7449927751) (lf 8781388847497343172622) (lf 7449927751) (lf 7449927751)) (lf 3424597)))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 1106053) (lf 1106053)) (node (lf 127555698213028) (lf 1080981568916996126) (lf 127555698213028) (lf 127555698213028)) (node (lf 127557845983430) (lf 738675560569667598) (lf 127557845983430) (lf 127557845983430)) (node (lf 1621353597059760200) (lf 7305649324896429572116) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1138699) (lf 918829992434565166) (lf 1138699) (lf 1138699)) (node (lf 16308920467) (lf 8265096203806836424750) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400632852) (lf 1044925280483049499) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175186152) (lf 7969822193439333613606) (lf 16175186152) (lf 16175186152))) (node (node (lf 99516339626117) (lf 1135019264605519939) (lf 99516339626117) (lf 99516339626117)) (node (lf 516157) (lf 1135039059707527222) (lf 516157) (lf 516157)) (node (lf 1007699) (lf 1130531064315183192) (lf 1007699) (lf 1007699)) (lf 9335178535360133824700)) (node (node (lf 10551960982613777399830) (lf 8264952078723155656732) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325151) (lf 138552693194836) (lf 17114325151) (lf 17114325151)) (node (lf 843877) (lf 9076689871766028861448) (lf 843877) (lf 843877)) (lf 3309863))) (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 7315234853) (lf 8264952087519248678956) (lf 7315234853) (lf 7315234853)) (node (lf 7315628109) (lf 1130538755930636302) (lf 7315628109) (lf 7315628109)) (node (lf 16040943787) (lf 9002983966861419020308) (lf 16040943787) (lf 16040943787))) (node (node (lf 11610988683) (lf 12080144436) (lf 11610988683) (lf 11610988683)) (node (lf 101716973625493) (lf 7822284277342989189172) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254343) (lf 1062940781927301158) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664576213) (lf 8560262128882793775160) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 47832447049751) (lf 14228414548) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466523) (lf 9371900858127027437632) (lf 1466523) (lf 1466523)) (node (lf 9224371956932425629850) (lf 1108015258960576620) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3219847)) (node (node (lf 319523) (lf 7822338307344378200092) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 137998641618964) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 8560027917512914272268) (lf 1925315) (lf 1925315)) (lf 3408183))) (node (node (node (lf 738671712145571973) (lf 878307490923020316) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 3154468903) (lf 117659287601196) (lf 3154468903) (lf 3154468903)) (node (lf 100949364644899552838074382) (lf 1062934734143586324) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091597) (lf 972859988790247446) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9961448981879698046982) (lf 963875879145463872) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 65424767508503) (lf 12080234548) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441649815) (lf 1062950675384467512) (lf 119311441649815) (lf 119311441649815)) (node (lf 69826975031351) (lf 1062977062656868420) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5972877333) (lf 1966147) (lf 5972877333) (lf 5972877333)) (node (lf 8389107741) (lf 116561655005256) (lf 8389107741) (lf 8389107741)) (node (lf 14832804045) (lf 6124994647185017716744) (lf 14832804045) (lf 14832804045)) (lf 3244301)) (node (node (lf 15369281669) (lf 1135039057962696732) (lf 15369281669) (lf 15369281669)) (node (lf 118210990497927) (lf 891797947497889800) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906709733) (lf 6051198666989325418510) (lf 15906709733) (lf 15906709733)) (lf 3227975))) (node (node (node (lf 10134610055) (lf 10603749406) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664260750) (lf 8265006131814288850990) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14295916691) (lf 1130522263792844822) (lf 14295916691) (lf 14295916691)) (node (lf 132507192090799) (lf 828752495953510436) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10134659219) (lf 963880277192015907) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 1080969475899523126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288981) (lf 134150821412932) (lf 6510288981) (lf 6510288981)) (lf 2056315)) (node (node (lf 1286299) (lf 9371657643955939688476) (lf 1286299) (lf 1286299)) (node (lf 8523358271) (lf 139651667968076) (lf 8523358271) (lf 8523358271)) (node (lf 6375989279) (lf 7969822176946659196936) (lf 6375989279) (lf 6375989279)) (lf 3359007)) (node (node (lf 15503515783) (lf 100066161770526) (lf 15503515783) (lf 15503515783)) (node (lf 48933166964745) (lf 698140415009931276) (lf 48933166964745) (lf 48933166964745)) (node (lf 6912794663) (lf 8781478919489890746382) (lf 6912794663) (lf 6912794663)) (lf 3424599)))) (node (node (node (node (lf 1597573) (lf 3244399) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 9371954882630858309662) (lf 1400875) (lf 1400875)) (node (lf 127557845983368) (lf 1130504671069667342) (lf 127557845983368) (lf 127557845983368)) (node (lf 16175145191) (lf 828743699860488212) (lf 16175145191) (lf 16175145191))) (node (node (lf 11476770955) (lf 963865983540813870) (lf 11476770955) (lf 11476770955)) (node (lf 64324987297813) (lf 8265105211006091182126) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530389) (lf 1071946881670430756) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577896691) (lf 1044926379994939430) (lf 16577896691) (lf 16577896691))) (node (node (lf 810733704834072708) (lf 117653516173379) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 417835) (lf 1080973874617188416) (lf 417835) (lf 417835)) (node (lf 1810635) (lf 1062977065811017832) (lf 1810635) (lf 1810635)) (lf 140204310388927)) (node (node (lf 14966579351) (lf 100066027552796) (lf 14966579351) (lf 14966579351)) (node (lf 4362575929) (lf 1135039061855010902) (lf 4362575929) (lf 4362575929)) (node (lf 843843) (lf 8707908112678497615880) (lf 843843) (lf 843843)) (lf 3178801))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125925) (lf 7379562415175108132908) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871693) (lf 747682760227078164) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792478765) (lf 7305649325995941199894) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11611119757) (lf 878307492667850806) (lf 11611119757) (lf 11611119757)) (node (lf 134702859460773) (lf 105565196386356) (lf 134702859460773) (lf 134702859460773)) (node (lf 65427317907527) (lf 1098969578946330662) (lf 65427317907527) (lf 65427317907527)) (node (lf 139104664461493) (lf 9076861034940148318264) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 100615985488007) (lf 1144030862041055299) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056347) (lf 9371909865326282195008) (lf 2056347) (lf 2056347)) (node (lf 8389402717) (lf 630578719186059272) (lf 8389402717) (lf 8389402717)) (lf 3350935)) (node (node (lf 1400995) (lf 131951864954908) (lf 1400995) (lf 1400995)) (node (lf 97926681115943860034904130) (lf 698136016694919176) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8929278100447367282850) (lf 8707691942095406694412) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359035))) (node (node (node (lf 2617319431) (lf 954852741669879836) (lf 2617319431) (lf 2617319431)) (node (lf 4228243471) (lf 138550008840236) (lf 4228243471) (lf 4228243471)) (node (lf 6510190665) (lf 1098963531162615828) (lf 6510190665) (lf 6510190665)) (node (lf 139104127590573) (lf 8560181045397803286550) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671480971) (lf 12885450816) (lf 10671480971) (lf 10671480971)) (node (lf 93696104703966975552176150) (lf 9371900851529957670964) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116066455) (lf 1130538758749208632) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421687) (lf 1108015258624950340) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 3825377289) (lf 16912449603) (lf 3825377289) (lf 3825377289)) (node (lf 16980123837) (lf 138551887888456) (lf 16980123837) (lf 16980123837)) (node (lf 14832738461) (lf 7969669054559328321544) (lf 14832738461) (lf 14832738461)) (lf 3211535)) (node (node (lf 1368103) (lf 94568603549726) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 1044920334828765192) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676901) (lf 8781325797102559870990) (lf 15906676901) (lf 15906676901)) (lf 3457357))) (node (node (node (lf 13355901063) (lf 810742501865848876) (lf 13355901063) (lf 13355901063)) (node (lf 20401471532) (lf 7527172397661583638574) (lf 20401471532) (lf 20401471532)) (node (lf 8929188018558074372242) (lf 1130533258909286422) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140203773485231) (lf 8707691955289546227748) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7748434236364146507923) (lf 13423108168) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 7896125297933001785398) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441764553) (lf 972886381565771846) (lf 119311441764553) (lf 119311441764553)) (lf 2089211)) (node (node (lf 1286173) (lf 9297933718055750565916) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 14362001486) (lf 4228243487) (lf 4228243487)) (node (lf 15101321375) (lf 891787497708224520) (lf 15101321375) (lf 15101321375)) (lf 3490079)) (node (node (lf 8486322024707295297670) (lf 1080969474288910366) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4899512329) (lf 85221546950668) (lf 4899512329) (lf 4899512329)) (node (lf 15638257831) (lf 1044913185855406094) (lf 15638257831) (lf 15638257831)) (lf 3440987)))) (node (node (node (node (lf 1597575) (lf 3277173) (lf 1597575) (lf 1597575)) (node (lf 15772000427) (lf 138549069316126) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 1130512367651176462) (lf 13758980235) (lf 13758980235)) (node (lf 15638241481) (lf 9002839851673342902292) (lf 15638241481) (lf 15638241481))) (node (node (lf 13624500363) (lf 13087653934) (lf 13624500363) (lf 13624500363)) (node (lf 93091568025198314593222676) (lf 123156980039726) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704738771093) (lf 91269867536422) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880243) (lf 9076861025044543668262) (lf 16577880243) (lf 16577880243))) (node (node (lf 7822230220957683957892) (lf 639043) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548459) (lf 9371864829330008408128) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 1099005862830047336) (lf 1827019) (lf 1827019)) (lf 1148555359906676926)) (node (node (lf 1843359) (lf 1080969474154692636) (lf 1843359) (lf 1843359)) (node (lf 12953559225) (lf 9372081014206750490710) (lf 12953559225) (lf 12953559225)) (node (lf 1990885) (lf 666609715228344332) (lf 1990885) (lf 1990885)) (lf 3195187))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 7527172396562072010796) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097464460) (lf 85222083821588) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091627) (lf 7969741119849947774998) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 112711552835717) (lf 12215148598) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424759956) (lf 109963242962996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 101165472186424) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041812513980596) (lf 1062958370958917700) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 819742003734659206) (lf 14362894422) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575917) (lf 138551351017536) (lf 4362575917) (lf 4362575917)) (node (lf 6241820701) (lf 8707502788712033533960) (lf 6241820701) (lf 6241820701)) (lf 3383707)) (node (node (lf 10773348927599370608674) (lf 1080980469271134236) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 97926681115943859833552900) (lf 1130485978969063432) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 7969885229540465754124) (lf 7047258181) (lf 7047258181)) (lf 3547567))) (node (node (node (lf 4764852231) (lf 10940022812) (lf 4764852231) (lf 4764852231)) (node (lf 131403384971431) (lf 7084369475098456277038) (lf 131403384971431) (lf 131403384971431)) (node (lf 184724396539976) (lf 828744803063103510) (lf 184724396539976) (lf 184724396539976)) (node (lf 8855504637150434525356) (lf 9002983967960930648086) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11745353871) (lf 1144019866924638272) (lf 11745353871) (lf 11745353871)) (node (lf 101717107859607) (lf 123157382692916) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076770979996205891734) (lf 118755510911044) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310192311) (lf 8707908146763358076998) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1261038683465875464) (lf 17047249022) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12684992669) (lf 8265096220299510841420) (lf 12684992669) (lf 12684992669)) (node (lf 6510338135) (lf 738665110243147784) (lf 6510338135) (lf 6510338135)) (lf 3408153)) (node (node (lf 10847144907794593103878) (lf 95668115193886) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4899528773) (lf 1071941932593037320) (lf 4899528773) (lf 4899528773)) (node (lf 7449944167) (lf 7305649321597894688782) (lf 7449944167) (lf 7449944167)) (lf 3244369))) (node (node (node (lf 4899020805) (lf 954857684640227372) (lf 4899020805) (lf 4899020805)) (node (lf 1466419) (lf 918829986730311726) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 1130537656955863062) (lf 46734814781461) (lf 46734814781461)) (node (lf 1080995317913796782) (lf 7969885242734605287460) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1946329093) (lf 1144024264971190339) (lf 1946329093) (lf 1946329093)) (node (lf 4362543159) (lf 12214452278) (lf 4362543159) (lf 4362543159)) (node (lf 123159866687700) (lf 1062958374113345606) (lf 123159866687700) (lf 123159866687700)) (lf 8389566573)) (node (node (lf 10478164998020038606868) (lf 7895990175650529263644) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575599) (lf 138554572243022) (lf 12953575599) (lf 12953575599)) (node (lf 1144037465621446814) (lf 1071931485487398920) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3227941)) (node (node (lf 12416508041) (lf 7896125284738862252062) (lf 12416508041) (lf 12416508041)) (node (lf 7047159881) (lf 972862741059141644) (lf 7047159881) (lf 7047159881)) (node (lf 16577781959) (lf 8560181040999756775438) (lf 16577781959) (lf 16577781959)) (lf 3195235))))) (node (node (node (node (node (lf 90119) (lf 3309929) (lf 90119) (lf 90119)) (node (lf 15637717129) (lf 1144001175227056158) (lf 15637717129) (lf 15637717129)) (node (lf 119310502125705) (lf 698139315632504846) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621353597059760200) (lf 7969669061156398088212) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 13490004101) (lf 819750800632234030) (lf 13490004101) (lf 13490004101)) (node (lf 16308936883) (lf 963865983540903982) (lf 16308936883) (lf 16308936883)) (node (lf 64327135043605) (lf 891802896575283236) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507124990184) (lf 8707836070477622345764) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 99516339626131) (lf 13691543628) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526455) (lf 123157516910646) (lf 12953526455) (lf 12953526455)) (node (lf 761931) (lf 1130537660177088582) (lf 761931) (lf 761931)) (lf 1139548161054703804)) (node (node (lf 1302559) (lf 7527082315773431414812) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 16107864148) (lf 17114325175) (lf 17114325175)) (node (lf 15101321433) (lf 8707754990291166740488) (lf 15101321433) (lf 15101321433)) (lf 3211559))) (node (node (node (lf 1597587) (lf 3277175) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 7527082324569524437036) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 1071941932995690510) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 8560181044298291658772) (lf 15906726091) (lf 15906726091))) (node (node (lf 42334217805837) (lf 954862087988478004) (lf 42334217805837) (lf 42334217805837)) (node (lf 103916265447589) (lf 819754093462863924) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098999269653364884) (lf 1130522264866586662) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13724936101522781798452) (lf 7969885253729721565240) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3691241495) (lf 139651063988302) (lf 3691241495) (lf 3691241495)) (node (lf 1564827) (lf 1080980471687053376) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 1099008061853302892) (lf 1728667) (lf 1728667)) (lf 8389402689)) (node (node (lf 1843393) (lf 900805692616146972) (lf 1843393) (lf 1843393)) (node (lf 680003) (lf 17047617662) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 6789140486433576091660) (lf 1892547) (lf 1892547)) (lf 3424565))) (node (node (node (lf 10000375941) (lf 783715955829489692) (lf 10000375941) (lf 10000375941)) (node (lf 8707709974640019669132) (lf 112161729380396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302181903) (lf 972858891627593748) (lf 5302181903) (lf 5302181903)) (node (lf 139104396091621) (lf 7969822184643240591382) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 43432789794827) (lf 107215269249088) (lf 43432789794827) (lf 43432789794827)) (node (lf 31339772796967) (lf 9298077846437966217268) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748119) (lf 1044936279022436408) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 1062968266563715140) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551422750854) (lf 15033983072) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389107765) (lf 963880277192065096) (lf 8389107765) (lf 8389107765)) (node (lf 15101305037) (lf 7969660047360073564168) (lf 15101305037) (lf 15101305037)) (lf 3326217)) (node (node (lf 15369347237) (lf 123155772080156) (lf 15369347237) (lf 15369347237)) (node (lf 98531217821732469624815622) (lf 1130504670667014152) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 8707836057283482812428) (lf 7852564549) (lf 7852564549)) (lf 3342661))) (node (node (node (lf 10134560903) (lf 900806791725080606) (lf 10134560903) (lf 10134560903)) (node (lf 855780147877691534) (lf 8264961095818015064110) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5839151123) (lf 1130512368188047382) (lf 5839151123) (lf 5839151123)) (node (lf 69826438094895) (lf 7305658340891777351716) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1155209) (lf 109956397858883) (lf 1155209) (lf 1155209)) (node (lf 135802505322663) (lf 7822284278442500816950) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401685) (lf 138004547862596) (lf 5973401685) (lf 5973401685)) (node (lf 1112522164304265398) (lf 9076861061328427384936) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1269787) (lf 8264852999531353325596) (lf 1269787) (lf 1269787)) (node (lf 4362592311) (lf 9371954907919625748556) (lf 4362592311) (lf 4362592311)) (node (lf 8523604055) (lf 8707610875103090622472) (lf 8523604055) (lf 8523604055)) (lf 3473693)) (node (node (lf 15503581351) (lf 7527091324072197799966) (lf 15503581351) (lf 15503581351)) (node (lf 7047028807) (lf 1130538755527983112) (lf 7047028807) (lf 7047028807)) (node (lf 7449927719) (lf 9076536752677232869390) (lf 7449927719) (lf 7449927719)) (lf 3539285)))) (node (node (node (node (lf 1138821) (lf 3309933) (lf 1138821) (lf 1138821)) (node (lf 127554490237064) (lf 117658348077086) (lf 127554490237064) (lf 127554490237064)) (node (lf 118760746303624) (lf 747682759824424974) (lf 118760746303624) (lf 118760746303624)) (node (lf 197919140266056) (lf 8560027921910960783380) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 1006739467) (lf 918841538044854318) (lf 1006739467) (lf 1006739467)) (node (lf 1482805) (lf 1080980470479093806) (lf 1482805) (lf 1482805)) (node (lf 102762974708232082422267924) (lf 1044925283906158628) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16175169768) (lf 9002839861568947552294) (lf 16175169768) (lf 16175169768))) (node (node (lf 117108525670533) (lf 1144026463994478659) (lf 117108525670533) (lf 117108525670533)) (node (lf 1007677) (lf 138550679928886) (lf 1007677) (lf 1007677)) (node (lf 104576584825608356753915930) (lf 1062968269717995608) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2089087)) (node (node (lf 10551960982613777399822) (lf 98966515908636) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9371810785588483047582) (lf 139652204838996) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 876645) (lf 8560262102494514708488) (lf 876645) (lf 876645)) (lf 3326247))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (node (lf 7315234829) (lf 98967589650476) (lf 7315234829) (lf 7315234829)) (node (lf 7315496973) (lf 698140415546802196) (lf 7315496973) (lf 7315496973)) (node (lf 9224444023324234301610) (lf 9076861015148939018260) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13758472331) (lf 1144013272338382900) (lf 13758472331) (lf 13758472331)) (node (lf 134702591025317) (lf 7896071253637961613364) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106488855) (lf 1130533259983028262) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664576181) (lf 8707836081472738623544) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100615985488019) (lf 14227767363) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056371) (lf 8265105220901695832128) (lf 2056371) (lf 2056371)) (node (lf 1810525) (lf 1099009161364930670) (lf 1810525) (lf 1810525)) (lf 3293443)) (node (node (lf 417827) (lf 8265060165114212745244) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 138005084799003) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 6789149493632830849036) (lf 1925283) (lf 1925283)) (lf 3424567))) (node (node (node (lf 1105927) (lf 900805692213190684) (lf 1105927) (lf 1105927)) (node (lf 3154468879) (lf 9298122878036193493036) (lf 3154468879) (lf 3154468879)) (node (lf 5302231113) (lf 1130533258775068692) (lf 5302231113) (lf 5302231113)) (node (lf 139104396091565) (lf 1044917583901917206) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9961593097067773902854) (lf 1008911880586788928) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 65424633159703) (lf 7896161325630509187124) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415255) (lf 1130533261190987832) (lf 135804250415255) (lf 135804250415255)) (node (lf 13798732086116386390070) (lf 1071984262045827140) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 3825393673) (lf 1966275) (lf 3825393673) (lf 3825393673)) (node (lf 12953559221) (lf 117661166649416) (lf 12953559221) (lf 12953559221)) (node (lf 16980353237) (lf 6789077433839769534472) (lf 16980353237) (lf 16980353237)) (lf 3293453)) (node (node (lf 99517413499013) (lf 138548935098396) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044231) (lf 1130512367248523272) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443580645) (lf 6051207674188580175886) (lf 16443580645) (lf 16443580645)) (lf 3293511))) (node (node (node (lf 11208351879) (lf 13087522846) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664227982) (lf 1080969475362652206) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309215443) (lf 1044920335768289302) (lf 16309215443) (lf 16309215443)) (node (lf 140203907735783) (lf 7305739405685070168100) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013707411) (lf 963880277192015939) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 105565330604086) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385289) (lf 138005084799044) (lf 5973385289) (lf 5973385289)) (lf 1024123)) (node (node (lf 1302683) (lf 7527046286976412385308) (lf 1302683) (lf 1302683)) (node (lf 4228309039) (lf 14227767374) (lf 4228309039) (lf 4228309039)) (node (lf 8523603999) (lf 8560117987306438590472) (lf 8523603999) (lf 8523603999)) (lf 3408159)) (node (node (lf 100617059360903) (lf 9371765731446508404766) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259986953) (lf 738675560435449868) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 9002839848374808018958) (lf 16040927463) (lf 16040927463)) (lf 3539287)))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 16107421726) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 85221681168398) (lf 1663051) (lf 1663051)) (node (lf 15638257865) (lf 7305739396888977145876) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624254603) (lf 131954482987054) (lf 13624254603) (lf 13624254603)) (node (lf 93089501971846011145191444) (lf 1080981569990737966) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470319253) (lf 1098968479434702884) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443662547) (lf 7969885243834116915238) (lf 16443662547) (lf 16443662547))) (node (node (lf 954848892909928580) (lf 16106766371) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124558540946620442) (lf 109964048269376) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056413) (lf 1130533264412213352) (lf 2056413) (lf 2056413)) (lf 1148555360443678942)) (node (node (lf 8191210140077751713934) (lf 864776895597117468) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 532541) (lf 1144046261109768278) (lf 532541) (lf 532541)) (node (lf 106994141370981130044981282) (lf 9076861008551869251592) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211569))) (node (node (node (lf 2483134469) (lf 3506557) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125901) (lf 1080969475228434476) (lf 130303739125901) (lf 130303739125901)) (node (lf 129757137707210) (lf 1130494775867523092) (lf 129757137707210) (lf 129757137707210)) (node (lf 68726792233005) (lf 7969732112650693017622) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13758603405) (lf 900827140072210486) (lf 13758603405) (lf 13758603405)) (node (lf 134702322458773) (lf 9371810779537410097204) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 1130537658029604902) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664330421) (lf 9003083065844430651448) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118208171532423) (lf 131955757334595) (lf 118208171532423) (lf 118208171532423)) (node (lf 9224227824150015983770) (lf 123158187999296) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321693) (lf 7305541231908302716936) (lf 6510321693) (lf 6510321693)) (lf 3449251)) (node (node (lf 1466531) (lf 10469621788) (lf 1466531) (lf 1466531)) (node (lf 97926090784102505085681668) (lf 1130481580922486792) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 891789696731480076) (lf 1876069) (lf 1876069)) (lf 3391803))) (node (node (node (lf 4764803079) (lf 954848888547205148) (lf 4764803079) (lf 4764803079)) (node (lf 7449468943) (lf 139649520484396) (lf 7449468943) (lf 7449468943)) (node (lf 184723188580424) (lf 738675561106538518) (lf 184723188580424) (lf 184723188580424)) (node (lf 139104127393965) (lf 9002902903167637831702) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11745222795) (lf 13087801408) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407757334) (lf 8265105214304626065460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571270) (lf 108862053597252) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805995245751) (lf 8560262136579375169606) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 5972860937) (lf 16913031292) (lf 5972860937) (lf 5972860937)) (node (lf 12685058221) (lf 139651399532616) (lf 12685058221) (lf 12685058221)) (node (lf 16980353181) (lf 8559964864919107715080) (lf 16980353181) (lf 16980353181)) (lf 3244303)) (node (node (lf 30239724199943) (lf 6715398556030482104350) (lf 30239724199943) (lf 30239724199943)) (node (lf 8486466154191170060422) (lf 1130531058946473992) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547813) (lf 6125057700878335901710) (lf 16443547813) (lf 16443547813)) (lf 3457359))) (node (node (node (lf 13356032135) (lf 864785690951942188) (lf 13356032135) (lf 13356032135)) (node (lf 167130062766124) (lf 900815588220796974) (lf 167130062766124) (lf 167130062766124)) (node (lf 1744981) (lf 1071941933532561430) (lf 1744981) (lf 1744981)) (node (lf 140203773452463) (lf 891802890871013412) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1220629) (lf 13422362691) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 112162400469046) (lf 1515577) (lf 1515577)) (node (lf 123709622509769) (lf 1130522267014070342) (lf 123709622509769) (lf 123709622509769)) (lf 2056435)) (node (node (lf 33537050976269) (lf 6715398554930970476572) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523341871) (lf 15033172046) (lf 8523341871) (lf 8523341871)) (node (lf 17114587351) (lf 972852292208853000) (lf 17114587351) (lf 17114587351)) (lf 3522847)) (node (node (lf 12416508069) (lf 105563719991326) (lf 12416508069) (lf 12416508069)) (node (lf 57730333745221) (lf 137998105083916) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 1062927584633323534) (lf 16577847527) (lf 16577847527)) (lf 3539291)))) (node (node (node (node (lf 1204363) (lf 3309941) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 139648580960286) (lf 11745452171) (lf 11745452171)) (node (lf 15772246155) (lf 972862741193359374) (lf 15772246155) (lf 15772246155)) (node (lf 16175145161) (lf 891794094777991188) (lf 16175145161) (lf 16175145161))) (node (node (lf 7453250302387237781643) (lf 1135002771931029550) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973740197) (lf 16107552814) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269854716114) (lf 137999849914406) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16309182643) (lf 891813885987291192) (lf 16309182643) (lf 16309182643))) (node (node (lf 954862087519248516) (lf 1597518) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1548443) (lf 1008911876090347584) (lf 1548443) (lf 1548443)) (node (lf 2056415) (lf 1130537662458789992) (lf 2056415) (lf 2056415)) (lf 9408965512754617893054)) (node (node (lf 15101075615) (lf 105563585773596) (lf 15101075615) (lf 15101075615)) (node (lf 106115624304824) (lf 16107962464) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876163) (lf 7969660049559096819724) (lf 1876163) (lf 1876163)) (lf 3309875))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (node (lf 846771849111306380) (lf 109962706092076) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062970472097464460) (lf 137998641954836) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057873101) (lf 8781397859094644441110) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112711552966797) (lf 13087719478) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002839869819446395028) (lf 7822338320538517733428) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511405016791359471638) (lf 138001057873976) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1135041812513849524) (lf 1071965570347876420) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 963857191810515078) (lf 1135024762163740739) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362575901) (lf 139650862661696) (lf 4362575901) (lf 4362575901)) (node (lf 8389369933) (lf 5534689829625983565832) (lf 8389369933) (lf 8389369933)) (lf 3178761)) (node (node (lf 10773348923200854310916) (lf 116558702215196) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630279) (lf 738675560167014408) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 8560181039900245147660) (lf 7047258149) (lf 7047258149)) (lf 3178821))) (node (node (node (lf 2617434119) (lf 10469531676) (lf 2617434119) (lf 2617434119)) (node (lf 131403384971407) (lf 7379517380278345973806) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728595) (lf 1130504671606538262) (lf 1728595) (lf 1728595)) (node (lf 9298240007368015970476) (lf 9076770944255903072278) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 783713206178758790) (lf 1144021520621748288) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669479) (lf 9371954894725486215220) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061472918) (lf 138003205521476) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805189939383) (lf 9003056051943247773766) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1261056275651919880) (lf 1144052852273938499) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 16980091053) (lf 116561923440716) (lf 16980091053) (lf 16980091053)) (node (lf 6510338127) (lf 7305649318299359805448) (lf 6510338127) (lf 6510338127)) (lf 3424537)) (node (node (lf 10847144912192639614982) (lf 7084360459103108497438) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166964805) (lf 1130534357481406472) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986815079) (lf 7969732108252646506510) (lf 7986815079) (lf 7986815079)) (lf 3342673))) (node (node (node (lf 1188989884648439812) (lf 963864884029186092) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 3691421747) (lf 7896125293534955274286) (lf 3691421747) (lf 3691421747)) (node (lf 64327135158293) (lf 1130538756467507222) (lf 64327135158293) (lf 64327135158293)) (node (lf 1144046262788374702) (lf 8560181053094384680996) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 3557007381) (lf 1144024269602144328) (lf 3557007381) (lf 3557007381)) (node (lf 4362543157) (lf 116560447045686) (lf 4362543157) (lf 4362543157)) (node (lf 119311374647496) (lf 1130533262130511942) (lf 119311374647496) (lf 119311374647496)) (lf 8389501021)) (node (node (lf 10478164998020038606860) (lf 95667980976156) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575583) (lf 16912449614) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 1098953083654275080) (lf 1843297) (lf 1843297)) (lf 3260709)) (node (node (lf 15637880999) (lf 8265060166213724373022) (lf 15637880999) (lf 15637880999)) (node (lf 5973286921) (lf 1044920335097200652) (lf 5973286921) (lf 5973286921)) (node (lf 16577781927) (lf 8560262105793049591822) (lf 16577781927) (lf 16577781927)) (lf 3342691))))) (node (node (node (node (node (lf 548871) (lf 3342697) (lf 548871) (lf 548871)) (node (lf 15637880969) (lf 116558836432926) (lf 15637880969) (lf 15637880969)) (node (lf 128106595147913) (lf 698140415144149006) (lf 128106595147913) (lf 128106595147913)) (node (lf 197919140266084) (lf 6125057704176870785044) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 13490004101) (lf 900815587818102830) (lf 13490004101) (lf 13490004101)) (node (lf 12282388627) (lf 11677581358) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632900) (lf 1130512369127571492) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507124990184) (lf 9076843009546522525732) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 117108525670547) (lf 13690830915) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526453) (lf 9371954895824997842998) (lf 12953526453) (lf 12953526453)) (node (lf 778323) (lf 1107994370387132486) (lf 778323) (lf 778323)) (lf 1139548161054572732)) (node (node (lf 10551816850382935736334) (lf 810733700068573212) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819226783) (lf 1135039061720793172) (lf 12819226783) (lf 12819226783)) (node (lf 15101305049) (lf 8781541966586139164680) (lf 15101305049) (lf 15101305049)) (lf 3227943))) (node (node (node (lf 7158066364012550996100) (lf 3342711) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3020251173) (lf 810742496161595436) (lf 3020251173) (lf 3020251173)) (node (lf 7315497029) (lf 1130534357884059662) (lf 7315497029) (lf 7315497029)) (node (lf 15906726059) (lf 8707836061681529323540) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887652997285959254020) (lf 963869282075697204) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 103916265447573) (lf 8264961099116549947444) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269854716052) (lf 1044926383417786406) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 13724936101522781667380) (lf 8560181064089500958776) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 5838725143) (lf 963886874261880899) (lf 5838725143) (lf 5838725143)) (node (lf 2056383) (lf 116561118134336) (lf 2056383) (lf 2056383)) (node (lf 2056395) (lf 1130537662727225452) (lf 2056395) (lf 2056395)) (lf 211114554818624)) (node (node (lf 123158188507292) (lf 7822320292945868685340) (lf 123158188507292) (lf 123158188507292)) (node (lf 1630403) (lf 139654889193596) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 7305649320498383061004) (lf 1892515) (lf 1892515)) (lf 3506485))) (node (node (node (lf 11074117765) (lf 810737553593761820) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877763625100) (lf 11543363628) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449731087) (lf 1044920335634071572) (lf 7449731087) (lf 7449731087)) (node (lf 132507057823949) (lf 9002839852772854530070) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 25840603750407) (lf 954868679756505152) (lf 25840603750407) (lf 25840603750407)) (node (lf 31339772698647) (lf 954862082686828596) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881991) (lf 1130531062167699512) (lf 122610110881991) (lf 122610110881991)) (node (lf 69826975260759) (lf 1071975465952673860) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1543675913) (lf 1135030259721961539) (lf 1543675913) (lf 1543675913)) (node (lf 4094009373) (lf 1008916274136858696) (lf 4094009373) (lf 4094009373)) (node (lf 16980386013) (lf 8559955857719852957704) (lf 16980386013) (lf 16980386013)) (lf 3178765)) (node (node (lf 12148056197) (lf 9371954881531346681884) (lf 12148056197) (lf 12148056197)) (node (lf 98531217821735768159698950) (lf 85221278515208) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564517) (lf 8781623033578455236620) (lf 7852564517) (lf 7852564517)) (lf 3162439))) (node (node (node (lf 11208302727) (lf 954849988058832926) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664260774) (lf 100067235512366) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430150867) (lf 972862741730230294) (lf 14430150867) (lf 14430150867)) (node (lf 13503516619794991923246) (lf 7969741127546529169444) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9530605704) (lf 109964249645128) (lf 9530605704) (lf 9530605704)) (node (lf 135801968320663) (lf 7896071254737473241142) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288983) (lf 130852286480452) (lf 6510288983) (lf 6510288983)) (node (lf 1144050110474928310) (lf 9076870070726705397868) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 237595) (lf 86871887822876) (lf 237595) (lf 237595)) (node (lf 4362592303) (lf 16107798604) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 828737102790721544) (lf 6376054815) (lf 6376054815)) (lf 3490077)) (node (node (lf 12282290311) (lf 8264961087021922041886) (lf 12282290311) (lf 12282290311)) (node (lf 4899528713) (lf 698136016963354636) (lf 4899528713) (lf 4899528713)) (node (lf 7986798663) (lf 7305739393590442262542) (lf 7986798663) (lf 7986798663)) (lf 3359063)))) (node (node (node (node (lf 1204357) (lf 3342701) (lf 1204357) (lf 1204357)) (node (lf 127555698213000) (lf 9371909846634584522782) (lf 127555698213000) (lf 127555698213000)) (node (lf 127556839325832) (lf 1130494775464869902) (lf 127556839325832) (lf 127556839325832)) (node (lf 197919140249672) (lf 6789149498030877360148) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 5033271307) (lf 95668451000366) (lf 5033271307) (lf 5033271307)) (node (lf 31339638464533) (lf 116559910174766) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400518164) (lf 1044925281758674980) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1990771) (lf 891803990382641190) (lf 1990771) (lf 1990771))) (node (node (lf 117110136348821) (lf 116553870327875) (lf 117110136348821) (lf 117110136348821)) (node (lf 516147) (lf 139650191573046) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 1130533263338471512) (lf 1827037) (lf 1827037)) (lf 8523800687)) (node (node (lf 10671546511) (lf 9371756723147742019612) (lf 10671546511) (lf 10671546511)) (node (lf 1581121) (lf 123159664394326) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 8707836055084459556872) (lf 942181) (lf 942181)) (lf 3457325))) (node (node (node (lf 2483101701) (lf 3375485) (lf 2483101701) (lf 2483101701)) (node (lf 59926403915789) (lf 7822239236948668891180) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 675621316220600340) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 6125057705276382412822) (lf 1941613) (lf 1941613))) (node (node (lf 11610988677) (lf 1144013269854871604) (lf 11610988677) (lf 11610988677)) (node (lf 134702591025301) (lf 8265006135112823734324) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254295) (lf 1071947981182058534) (lf 65426915254295) (lf 65426915254295)) (node (lf 134706483601589) (lf 8781623057767711047736) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118208171532435) (lf 14228676692) (lf 118208171532435) (lf 118208171532435)) (node (lf 1400987) (lf 1080981571198697536) (lf 1400987) (lf 1400987)) (node (lf 6510321749) (lf 1108016360619688046) (lf 6510321749) (lf 6510321749)) (lf 3318163)) (node (node (lf 1351843) (lf 112160655638556) (lf 1351843) (lf 1351843)) (node (lf 46734143692805) (lf 698134917183275016) (lf 46734143692805) (lf 46734143692805)) (node (lf 1990851) (lf 828739301813977100) (lf 1990851) (lf 1990851)) (lf 3211577))) (node (node (node (lf 1006706695) (lf 900805692213452828) (lf 1006706695) (lf 1006706695)) (node (lf 3154436111) (lf 123156845821996) (lf 3154436111) (lf 3154436111)) (node (lf 6510207053) (lf 1071941933398343700) (lf 6510207053) (lf 6510207053)) (node (lf 132507057627309) (lf 1062931982679834646) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9961593105863866925062) (lf 131954483134528) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 93694038668630720082395158) (lf 8265096207105371308084) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 118211661586583) (lf 1071957876786708536) (lf 118211661586583) (lf 118211661586583)) (node (lf 13798700558169410289718) (lf 1099005860212703300) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 5972877321) (lf 139654084190334) (lf 5972877321) (lf 5972877321)) (node (lf 12953559213) (lf 123158724870216) (lf 12953559213) (lf 12953559213)) (node (lf 14832803997) (lf 675614715459846152) (lf 14832803997) (lf 14832803997)) (lf 3326221)) (node (node (lf 125906229502117) (lf 139648446742556) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575462789314) (lf 972862740790706184) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638241445) (lf 6124994650483552600078) (lf 15638241445) (lf 15638241445)) (lf 3342663))) (node (node (node (lf 13355835527) (lf 1134993975838007326) (lf 13355835527) (lf 13355835527)) (node (lf 4362461229) (lf 105564793733166) (lf 4362461229) (lf 4362461229)) (node (lf 14430134419) (lf 1130531059885998102) (lf 14430134419) (lf 14430134419)) (node (lf 132507192058031) (lf 7969822192339821985828) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161191059) (lf 963880284506996808) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 900819986267308086) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288969) (lf 135250333057092) (lf 6510288969) (lf 6510288969)) (lf 1040507)) (node (node (lf 1269907) (lf 7895981168451274506268) (lf 1269907) (lf 1269907)) (node (lf 4228309023) (lf 1008923970718318670) (lf 4228309023) (lf 4228309023)) (node (lf 15101321431) (lf 8707691939896383438856) (lf 15101321431) (lf 15101321431)) (lf 3440927)) (node (node (lf 127005875364007) (lf 7896071241543333707806) (lf 127005875364007) (lf 127005875364007)) (node (lf 5973286981) (lf 747682759690207244) (lf 5973286981) (lf 5973286981)) (node (lf 16577798375) (lf 891790796243107854) (lf 16577798375) (lf 16577798375)) (lf 3359067)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 1135039058096914462) (lf 11745468587) (lf 11745468587)) (node (lf 5302231115) (lf 137998239301646) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388489) (lf 7969822183543728963604) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476787339) (lf 11678277678) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593337380) (lf 117659421818926) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007239381) (lf 828753601303609382) (lf 134705007239381) (lf 134705007239381)) (node (lf 16443662515) (lf 8560181054193896308774) (lf 16443662515) (lf 16443662515))) (node (node (lf 954862087519248530) (lf 16107724878) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564861) (lf 7896125303430559924288) (lf 1564861) (lf 1564861)) (node (lf 1810587) (lf 1071984265065775208) (lf 1810587) (lf 1810587)) (lf 1148555360443678910)) (node (node (lf 1302685) (lf 7822284264148849655836) (lf 1302685) (lf 1302685)) (node (lf 532537) (lf 138552827412566) (lf 532537) (lf 532537)) (node (lf 1892581) (lf 6051171644292049518604) (lf 1892581) (lf 1892581)) (lf 3244337))) (node (node (node (lf 4630618117) (lf 3539325) (lf 4630618117) (lf 4630618117)) (node (lf 103915460010125) (lf 105564659515436) (lf 103915460010125) (lf 103915460010125)) (node (lf 120960038027404) (lf 828747553519894548) (lf 120960038027404) (lf 120960038027404)) (node (lf 13429788191944845590604) (lf 8560027923010472411158) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13758734477) (lf 963870381587324982) (lf 13758734477) (lf 13758734477)) (node (lf 6936804533563976614036) (lf 7527172400960118521908) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151174) (lf 1107976778201088038) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 134705544077493) (lf 972886377069330500) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118209782210711) (lf 14362632278) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548349) (lf 16107700288) (lf 1548349) (lf 1548349)) (node (lf 6241820749) (lf 639585918440816648) (lf 6241820749) (lf 6241820749)) (lf 3482023)) (node (node (lf 1351717) (lf 7896161312436369653788) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 698139315229851656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 972854491232108556) (lf 7315726437) (lf 7315726437)) (lf 3506491))) (node (node (node (lf 1543626759) (lf 963856087936163868) (lf 1543626759) (lf 1543626759)) (node (lf 61026049777679) (lf 8264952088618760306734) (lf 61026049777679) (lf 61026049777679)) (node (lf 184724396556364) (lf 747682760361295894) (lf 184724396556364) (lf 184724396556364)) (node (lf 9298240007368016167116) (lf 8707836062781040951318) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10671480967) (lf 1135012667535679552) (lf 10671480967) (lf 10671480967)) (node (lf 101717107957911) (lf 117659824472116) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191327264458147414166) (lf 138001997414468) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310323415) (lf 8707836089169320017990) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 5973155861) (lf 17046986878) (lf 5973155861) (lf 5973155861)) (node (lf 12685058205) (lf 963882476215320652) (lf 12685058205) (lf 12685058205)) (node (lf 9298167940976408625308) (lf 8707538817509052563464) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3326223)) (node (node (lf 10846928735012479320070) (lf 783713201815928862) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1035945575395639430) (lf 1062934733338279944) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1099008067021611172) (lf 6789140487533087719438) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3178833))) (node (node (node (lf 7305658333200028598407) (lf 918828892922937388) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 20401618990) (lf 1080973873409228846) (lf 20401618990) (lf 20401618990)) (node (lf 48933972369477) (lf 1130534358420930582) (lf 48933972369477) (lf 48933972369477)) (node (lf 1144046262788374758) (lf 972867685371641892) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1946329107) (lf 13423370312) (lf 1946329107) (lf 1946329107)) (node (lf 35737953558581) (lf 1008906378532208694) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622493385) (lf 1044943975603830854) (lf 123709622493385) (lf 123709622493385)) (lf 2056427)) (node (node (lf 10478020865789331144716) (lf 7084333436405832597532) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8523341855) (lf 1144037459110920270) (lf 8523341855) (lf 8523341855)) (node (lf 14967038111) (lf 1044909887320522760) (lf 14967038111) (lf 14967038111)) (lf 3178789)) (node (node (lf 11208532105) (lf 9371810767442782191646) (lf 11208532105) (lf 11208532105)) (node (lf 48933166948361) (lf 891797947766325260) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 1071934784022282254) (lf 16040911047) (lf 16040911047)) (lf 3318163)))) (node (node (node (node (lf 1335435) (lf 3162487) (lf 1335435) (lf 1335435)) (node (lf 15772016811) (lf 7527055302971760164908) (lf 15772016811) (lf 15772016811)) (node (lf 1053954476615417994) (lf 1044920335231418382) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1080992019110461640) (lf 1044916484390289428) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1155085) (lf 1144009973803499566) (lf 1155085) (lf 1155085)) (node (lf 134702591025331) (lf 1135039059170656302) (lf 134702591025331) (lf 134702591025331)) (node (lf 990910679573217428) (lf 891803996086911014) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 9224480056519836713138) (lf 972878680487919672) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 138546787237955) (lf 1237015) (lf 1237015)) (node (lf 2056381) (lf 131954280874048) (lf 2056381) (lf 2056381)) (node (lf 1826971) (lf 1108013062084804712) (lf 1826971) (lf 1826971)) (lf 8523849825)) (node (node (lf 1581213) (lf 9298023790048298139676) (lf 1581213) (lf 1581213)) (node (lf 565315) (lf 138553498501216) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 6789077436038792790028) (lf 1876131) (lf 1876131)) (lf 3326259))) (node (node (node (lf 9463472261) (lf 3211649) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877763674276) (lf 918828887218683948) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 129757137707148) (lf 891797948303196180) (lf 129757137707148) (lf 129757137707148)) (node (lf 132507057873069) (lf 9076545764274534137878) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7527046286980775231620) (lf 1135007169977540662) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002857884217955877012) (lf 7896125296833490157620) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215052822) (lf 891813891691561016) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1103514964915290292) (lf 1098987168514752580) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 963870386419851410) (lf 1144031961552699459) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8389140541) (lf 7822338331533634011208) (lf 8389140541) (lf 8389140541)) (node (lf 6241755165) (lf 6789068426640514777096) (lf 6241755165) (lf 6241755165)) (lf 3211529)) (node (node (lf 10773348927598900822020) (lf 9371900838335818137628) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 47834058006599) (lf 747682759421771784) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852630117) (lf 8707754992490189996044) (lf 7852630117) (lf 7852630117)) (lf 3195205))) (node (node (node (lf 4764917767) (lf 13087506460) (lf 4764917767) (lf 4764917767)) (node (lf 105015105872015) (lf 819750794927980590) (lf 105015105872015) (lf 105015105872015)) (node (lf 5839167571) (lf 85222218039318) (lf 5839167571) (lf 5839167571)) (node (lf 9298226494919463764140) (lf 9076861016248450646038) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9597722761) (lf 918844280247222307) (lf 9597722761) (lf 9597722761)) (node (lf 135802102669463) (lf 16107601972) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798001593970114710) (lf 127553751547972) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144050111280365782) (lf 9076861042636729712710) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1261056277933637652) (lf 1144052856904466556) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 16980091037) (lf 117661435084876) (lf 16980091037) (lf 16980091037)) (node (lf 8523620447) (lf 747672309497905160) (lf 8523620447) (lf 8523620447)) (lf 3375389)) (node (node (lf 88859811120685952352403462) (lf 8264952079822667284510) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 1098963530357309448) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 8560027918612425900046) (lf 7047274567) (lf 7047274567)) (lf 3375445))) (node (node (node (lf 1122439) (lf 11544059948) (lf 1122439) (lf 1122439)) (node (lf 92487031301390908245950482) (lf 1080976072432517166) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610181) (lf 747687708499165220) (lf 64327403610181) (lf 64327403610181)) (node (lf 1144046262788341934) (lf 8707755005684329529380) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 5704491029) (lf 112161125417036) (lf 5704491029) (lf 5704491029)) (node (lf 1405158271937331252) (lf 8265105215404137693238) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 123159866687688) (lf 1071965573368102982) (lf 123159866687688) (lf 123159866687688)) (lf 114852565098911132447113276)) (node (node (lf 85837127663780156267462668) (lf 9371729701549977747484) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17114341567) (lf 17046683726) (lf 17114341567) (lf 17114341567)) (node (lf 794719) (lf 1107960283043233800) (lf 794719) (lf 794719)) (lf 3309861)) (node (node (lf 15637733513) (lf 112160789856286) (lf 15637733513) (lf 15637733513)) (node (lf 7047028745) (lf 1062934733606715404) (lf 7047028745) (lf 7047028745)) (node (lf 15503777959) (lf 8781623034677966864398) (lf 15503777959) (lf 15503777959)) (lf 3178857))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195245) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101166211170440) (lf 8265105202209998159902) (lf 101166211170440) (lf 101166211170440)) (node (lf 128107668906121) (lf 1130485979371716622) (lf 128107668906121) (lf 128107668906121)) (node (lf 1621353597059760200) (lf 738671707312914452) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1646729) (lf 900827139535339566) (lf 1646729) (lf 1646729)) (node (lf 16308953267) (lf 1135002771931119662) (lf 16308953267) (lf 16308953267)) (node (lf 102762089264516544363790356) (lf 972867689868099620) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175186156) (lf 9076861023945032040484) (lf 16175186156) (lf 16175186156))) (node (node (lf 117110136283283) (lf 13691805772) (lf 117110136283283) (lf 117110136283283)) (node (lf 105565532897460) (lf 16107618358) (lf 105565532897460) (lf 105565532897460)) (node (lf 680011) (lf 1130538759688732742) (lf 680011) (lf 680011)) (lf 1139548160517701820)) (node (node (lf 10551960965571011592206) (lf 7896017197248293535772) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325167) (lf 1144046260975550548) (lf 17114325167) (lf 17114325167)) (node (lf 123709958095064) (lf 9002902895471056437256) (lf 123709958095064) (lf 123709958095064)) (lf 3260711))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 3020201997) (lf 7822230229749414133804) (lf 3020201997) (lf 3020201997)) (node (lf 5167947789) (lf 1107970730014720014) (lf 5167947789) (lf 5167947789)) (node (lf 16040943819) (lf 8781623037976501747732) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887797121270128132100) (lf 12080930868) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702859493557) (lf 100067638165556) (lf 134702859493557) (lf 134702859493557)) (node (lf 1761367) (lf 1130531060959739942) (lf 1761367) (lf 1761367)) (node (lf 13724936101521842143284) (lf 8781541992974418231352) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 5838921751) (lf 131955623100483) (lf 5838921751) (lf 5838921751)) (node (lf 1466539) (lf 9298113881832055013440) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 1108015258624950299) (lf 1663131) (lf 1663131)) (lf 3195139)) (node (node (lf 303139) (lf 109961632350236) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 85221278965768) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 7969732107153134878732) (lf 1990891) (lf 1990891)) (lf 3359031))) (node (node (node (lf 11074183301) (lf 864776894858919964) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 116559775957036) (lf 1433647) (lf 1433647)) (node (lf 61028197523471) (lf 1130531059751780372) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057823917) (lf 891795194289618966) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 43433863667727) (lf 954870336271843392) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424767508519) (lf 1008905279020580916) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415303) (lf 1062950677531951160) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826975162455) (lf 1098997064119550020) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 3825393685) (lf 1966243) (lf 3825393685) (lf 3825393685)) (node (lf 8389107757) (lf 13422411848) (lf 8389107757) (lf 8389107757)) (node (lf 15101304989) (lf 8707529810309797806088) (lf 15101304989) (lf 15101304989)) (lf 3195149)) (node (node (lf 15369412773) (lf 16107405340) (lf 15369412773) (lf 15369412773)) (node (lf 127008023060679) (lf 137997836648456) (lf 127008023060679) (lf 127008023060679)) (node (lf 6778560549) (lf 9076861010750892507148) (lf 6778560549) (lf 6778560549)) (lf 3211591))) (node (node (node (lf 13355786375) (lf 10940039198) (lf 13355786375) (lf 13355786375)) (node (lf 1071952929991475342) (lf 7527136368864564609070) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309199059) (lf 972859991139221526) (lf 16309199059) (lf 16309199059)) (node (lf 140203907735787) (lf 8560036937906308562980) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1204243) (lf 954873077803057219) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 8265006136212335362102) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401673) (lf 138004682096708) (lf 5973401673) (lf 5973401673)) (node (lf 9372058511608756486326) (lf 9076897092324469669996) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 253979) (lf 9297870667660967264284) (lf 253979) (lf 253979)) (node (lf 4362592287) (lf 138552156323916) (lf 4362592287) (lf 4362592287)) (node (lf 8523604047) (lf 7305739390291907379208) (lf 8523604047) (lf 8523604047)) (lf 3522845)) (node (node (lf 15503646887) (lf 1080963976730689566) (lf 15503646887) (lf 15503646887)) (node (lf 57730333745223) (lf 698139315498287116) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798631) (lf 7969822180245194080270) (lf 7986798631) (lf 7986798631)) (lf 3408215)))) (node (node (node (node (lf 1335429) (lf 3162479) (lf 1335429) (lf 1335429)) (node (lf 127555698196616) (lf 123155906297886) (lf 127555698196616) (lf 127555698196616)) (node (lf 1044953874296258696) (lf 828747553117241358) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132506789404873) (lf 747678906567671828) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9597722763) (lf 107214061289518) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864357) (lf 9371900848231422787630) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771155) (lf 1062939682415673380) (lf 134704738771155) (lf 134704738771155)) (node (lf 7986913395) (lf 972868784883269670) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136283269) (lf 116561319460942) (lf 117110136283269) (lf 117110136283269)) (node (lf 1007679) (lf 900825483825446976) (lf 1007679) (lf 1007679)) (node (lf 1810643) (lf 1071975468972752984) (lf 1810643) (lf 1810643)) (lf 115457101795695841518534718)) (node (node (lf 12819095703) (lf 7084369465202851627036) (lf 12819095703) (lf 12819095703)) (node (lf 4362592313) (lf 16107880534) (lf 4362592313) (lf 4362592313)) (node (lf 876647) (lf 9002983960264349253640) (lf 876647) (lf 876647)) (lf 3457327))) (node (node (node (lf 4630585349) (lf 3391869) (lf 4630585349) (lf 4630585349)) (node (lf 90673421238057828838834188) (lf 100067101294636) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939107644646129676) (lf 738675560972320788) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792478797) (lf 6789140491931134230550) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13758472325) (lf 864791194952532022) (lf 13758472325) (lf 13758472325)) (node (lf 103915996881045) (lf 1080969475765305396) (lf 103915996881045) (lf 103915996881045)) (node (lf 47834326425623) (lf 1130534359494672422) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664461525) (lf 9002983986652628320312) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118209782145171) (lf 1135023662652096579) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056363) (lf 117660629778496) (lf 2056363) (lf 2056363)) (node (lf 6510321741) (lf 1130538762373087342) (lf 6510321741) (lf 6510321741)) (lf 3326211)) (node (node (lf 1368227) (lf 9298077833243826683932) (lf 1368227) (lf 1368227)) (node (lf 46734412128261) (lf 1130480481410842632) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990819) (lf 7969822179145682452492) (lf 1990819) (lf 1990819)) (lf 3277113))) (node (node (node (lf 1543577607) (lf 107212853329948) (lf 1543577607) (lf 1543577607)) (node (lf 7449468967) (lf 16107536428) (lf 7449468967) (lf 7449468967)) (node (lf 6510207049) (lf 1130534358286712852) (lf 6510207049) (lf 6510207049)) (node (lf 139104127590605) (lf 7969885235038023893014) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9961593105864873598982) (lf 12886237248) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 93696104730989123407855638) (lf 116560312827956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 1130534360702631992) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310421719) (lf 1108013059601662020) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 5973155863) (lf 16912769148) (lf 5973155863) (lf 5973155863)) (node (lf 12953559197) (lf 16107765832) (lf 12953559197) (lf 12953559197)) (node (lf 16980353229) (lf 7305586267904576503816) (lf 16980353229) (lf 16980353229)) (lf 3162383)) (node (node (lf 8412526040113556504708) (lf 7527046288075924013086) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 963880284776317062) (lf 1130522262853320712) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443613413) (lf 6789077437138304417806) (lf 16443613413) (lf 16443613413)) (lf 3391821))) (node (node (node (lf 11208417415) (lf 783720904101576748) (lf 11208417415) (lf 11208417415)) (node (lf 167130062766124) (lf 9371810776238875213870) (lf 167130062766124) (lf 167130062766124)) (node (lf 16309182611) (lf 1062934734277804054) (lf 16309182611) (lf 16309182611)) (node (lf 140203907735727) (lf 8560118002699601379364) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161207443) (lf 131954817695811) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 109963377180726) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509781) (lf 138005219033156) (lf 123709622509781) (lf 123709622509781)) (lf 2072827)) (node (node (lf 1269899) (lf 94568469331996) (lf 1269899) (lf 1269899)) (node (lf 8523341879) (lf 131955757334606) (lf 8523341879) (lf 8523341879)) (node (lf 17114603743) (lf 9002839845076273135624) (lf 17114603743) (lf 17114603743)) (lf 3473695)) (node (node (lf 127005338427527) (lf 8265006123018195828766) (lf 127005338427527) (lf 127005338427527)) (node (lf 7047028805) (lf 828747552983023628) (lf 7047028805) (lf 7047028805)) (node (lf 15638257863) (lf 972855590743736334) (lf 15638257863) (lf 15638257863)) (lf 3391835)))) (node (node (node (node (lf 1335431) (lf 3195253) (lf 1335431) (lf 1335431)) (node (lf 11611234443) (lf 1144046257351671838) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 891797947900542990) (lf 15772262603) (lf 15772262603)) (node (lf 16175145189) (lf 8707691946493453205524) (lf 16175145189) (lf 16175145189))) (node (node (lf 13624270987) (lf 11677491246) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337364) (lf 9298122879135705120814) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510599237781) (lf 1130504672680280102) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577880275) (lf 8560262118987189125158) (lf 16577880275) (lf 16577880275))) (node (node (lf 954862087049461892) (lf 1335374) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548467) (lf 112163071557696) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 1130534363923857512) (lf 1827027) (lf 1827027)) (lf 1148555360443547838)) (node (node (lf 1581215) (lf 7896071240443822080028) (lf 1581215) (lf 1581215)) (node (lf 12953575609) (lf 139652339056726) (lf 12953575609) (lf 12953575609)) (node (lf 1925349) (lf 5534689831825006821388) (lf 1925349) (lf 1925349)) (lf 3309873))) (node (node (node (lf 2483200005) (lf 3359103) (lf 2483200005) (lf 2483200005)) (node (lf 130304812884133) (lf 9298023798844391161900) (lf 130304812884133) (lf 130304812884133)) (node (lf 129756131049612) (lf 828743703551475732) (lf 129756131049612) (lf 129756131049612)) (node (lf 13429720636300764741676) (lf 7305658333195195957270) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 95118293049477) (lf 131954483052598) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857885867424759972) (lf 7822320306140008218676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103366625961301253300994070) (lf 1130538757541249062) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1135041812513980628) (lf 1044943972181000260) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 118209782145159) (lf 14362001475) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575925) (lf 1135039060378615872) (lf 4362575925) (lf 4362575925)) (node (lf 8389369941) (lf 7305550239107557474312) (lf 8389369941) (lf 8389369941)) (lf 3514795)) (node (node (lf 10773132750418740527108) (lf 8265096193911231774748) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97926681115941660810297348) (lf 698140414741495816) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 1044912086343778316) (lf 7852597349) (lf 7852597349)) (lf 3350935))) (node (node (node (lf 2617368583) (lf 131951864864796) (lf 2617368583) (lf 2617368583)) (node (lf 91277957943849737030778894) (lf 98967723868206) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 184724396556360) (lf 1130494776001740822) (lf 184724396556360) (lf 184724396556360)) (node (lf 9298240007368016167084) (lf 8781623039076013375510) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11745222791) (lf 1135014321366990912) (lf 11745222791) (lf 11745222791)) (node (lf 105015777091735) (lf 9371909858729212428340) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571222) (lf 118757658394692) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310323383) (lf 8781623065464292442182) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 5973155849) (lf 17046683715) (lf 5973155849) (lf 5973155849)) (node (lf 16980091061) (lf 13690847308) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 6789140484234552836104) (lf 1826911) (lf 1826911)) (lf 3375385)) (node (node (lf 10847144912193109418018) (lf 8264925058224903012382) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1646665) (lf 1130533257969762312) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 738668408778031118) (lf 1892455) (lf 1892455)) (lf 3211601))) (node (node (node (lf 1122313) (lf 918841537910636588) (lf 1122313) (lf 1122313)) (node (lf 20401618988) (lf 109962840309806) (lf 20401618988) (lf 20401618988)) (node (lf 64327403610195) (lf 1098963531296833558) (lf 64327403610195) (lf 64327403610195)) (node (lf 9372026984762366017710) (lf 1044925280483311652) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 46731190509587) (lf 1135017065582231619) (lf 46731190509587) (lf 46731190509587)) (node (lf 3825655861) (lf 131953609785398) (lf 3825655861) (lf 3825655861)) (node (lf 1008925627905638600) (lf 1130531063107223622) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 2072701)) (node (node (lf 10478164980977407000588) (lf 783712102304301084) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575607) (lf 1966158) (lf 12953575607) (lf 12953575607)) (node (lf 17114587295) (lf 1062924286098440200) (lf 17114587295) (lf 17114587295)) (lf 3195173)) (node (node (lf 15637733541) (lf 109961766567966) (lf 15637733541) (lf 15637733541)) (node (lf 57729259970569) (lf 1130512367516958732) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 7969885230639977381902) (lf 16040911015) (lf 16040911015)) (lf 3514795)))) (node (node (node (node (lf 1597579) (lf 3211639) (lf 1597579) (lf 1597579)) (node (lf 15771984011) (lf 783720898397323308) (lf 15771984011) (lf 15771984011)) (node (lf 1679437) (lf 1130531059349127182) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 1062930883168206868) (lf 7449976939) (lf 7449976939))) (node (node (lf 24740957888523) (lf 819754099167117364) (lf 24740957888523) (lf 24740957888523)) (node (lf 134702322573477) (lf 138550143057966) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406036) (lf 1130512369261789222) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007157) (lf 1044936275599589432) (lf 2007157) (lf 2007157))) (node (node (lf 2080563219) (lf 138551552344142) (lf 2080563219) (lf 2080563219)) (node (lf 1564851) (lf 12885540928) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 1130538761970434152) (lf 1728715) (lf 1728715)) (lf 8523849793)) (node (node (lf 1843357) (lf 9371810766343270563868) (lf 1843357) (lf 1843357)) (node (lf 581699) (lf 139653010145376) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 7969669056758351577100) (lf 1925351) (lf 1925351)) (lf 3375413))) (node (node (node (lf 10000343173) (lf 711654507528044572) (lf 10000343173) (lf 10000343173)) (node (lf 1062944631225090188) (lf 7822338316140471222316) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302214727) (lf 1130512368053829652) (lf 5302214727) (lf 5302214727)) (node (lf 139104127639757) (lf 828744799372115990) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1171471) (lf 1144014371850010678) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424645268) (lf 8265060178308352278580) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748167) (lf 1130512370469748792) (lf 119311441748167) (lf 119311441748167)) (node (lf 9298262528114529304756) (lf 1107994367903711300) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 963870385950048390) (lf 15033720928) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094074925) (lf 1080976074177347656) (lf 4094074925) (lf 4094074925)) (node (lf 8389369885) (lf 666607516205088776) (lf 8389369885) (lf 8389369885)) (lf 3227913)) (node (node (lf 12148121765) (lf 117658213859356) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821735768226848834) (lf 1130494775062216712) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315693637) (lf 8781541968785162420236) (lf 7315693637) (lf 7315693637)) (lf 3227973))) (node (node (node (lf 4765048839) (lf 1134992876326379548) (lf 4765048839) (lf 4765048839)) (node (lf 131404458746023) (lf 7822239238048180518958) (lf 131404458746023) (lf 131404458746023)) (node (lf 7718215763) (lf 137998776172566) (lf 7718215763) (lf 7718215763)) (node (lf 9298240007367613317292) (lf 6789149506826970382372) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1171597) (lf 918844288233209928) (lf 1171597) (lf 1171597)) (node (lf 135801968418983) (lf 138550545711156) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777753) (lf 138004279394372) (lf 1777753) (lf 1777753)) (node (lf 1144050111280365750) (lf 8781695132953935151192) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1261056277933637640) (lf 7084261378811794538524) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 9298023808193998979228) (lf 123158993305676) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510338079) (lf 7305658325498614562824) (lf 6510338079) (lf 6510338079)) (lf 3391773)) (node (node (lf 12282355879) (lf 98966650126366) (lf 12282355879) (lf 12282355879)) (node (lf 40136939708425) (lf 1130537656016338952) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 8707601871202370748430) (lf 7047274535) (lf 7047274535)) (lf 3391829))) (node (node (node (lf 13490004103) (lf 13087637548) (lf 13490004103) (lf 13490004103)) (node (lf 12282405043) (lf 112161863598126) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 828752501791981604) (lf 48933972254741) (lf 48933972254741)) (node (lf 1144045712696983726) (lf 9076689887159191650340) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5704687637) (lf 963882476215304259) (lf 5704687637) (lf 5704687637)) (node (lf 106115288719541) (lf 1080981570527608886) (lf 106115288719541) (lf 106115288719541)) (node (lf 123159866671304) (lf 1130534361642156102) (lf 123159866671304) (lf 123159866671304)) (lf 139104664527037)) (node (node (lf 10537312397) (lf 7084360458003596869660) (lf 10537312397) (lf 10537312397)) (node (lf 12819292335) (lf 117661971955796) (lf 12819292335) (lf 12819292335)) (node (lf 794717) (lf 7969885227341442498568) (lf 794717) (lf 794717)) (lf 3326245)) (node (node (lf 12416491657) (lf 131951999172638) (lf 12416491657) (lf 12416491657)) (node (lf 57730333745161) (lf 1071941932861472780) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870068535266164902) (lf 9076861011850404134926) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211625))))))
set_option maxRecDepth 524288 in
private def p31340 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fa441387f0a0d3177c804506780da3ca2832c5b90bb2181a831c5b71f9941861198332a0bf13f40cc813c9e4f200c3a0c7f50e8201ea3fdc0731e4d0a863a182a10c0d164e3c585930f6e1fea7ebc0711fad41762488528a0b717bc1e8c3a507a141661d2807109a20f4a1e8c3d707a1201e41588068e9f20a43a7481190422042819c22b0b7e10b481950579f4a09c282ac01b01b540ee0d4903aa0a7063409d47b190721ec4189505186a60af2804c1a92011413e03d85e9073e1d0c3a087b70fea1f343c483c3024e4032826c6910db9412e2e486210d021962824c5e1088e3eca823c5a70cf14116162900ca0870e942f7840507a1129624c84fe8943128428784a4a06b017c81a5041869a08ea81fcfb3207b03343a987c8a077076413a8fa59f4a1e0281cc31904c540de26582dd027940d68008fff1f7306a47dc50338c3e18da818c2ad022940be25386e09faf17bc1d284011fad40b62d185a5004940ae1cf82cb1fc640347ffcfff0f953d961d285ed08023d92814c69506650b7e16f82e30665409e340901c8ff30e5412382748f8320ac3fc85928e5b1cb43e0481d90522072812c01b0179408e0d480511f73179c7dc50218c42196280fc39d005e0eda80ec6210cf1406e34085eb0cf1406625382c1027d405e3408678a02b1d7c3b55013843a0cca808c02f1fd9403e2f783a508020f42806c1a90bd2076a805c39504e9402612681d8a00f077c33d5005848e036a801c17f00863e1a800c39f0bca12a41e147c78fca1f1a7ffc7f50f113ff628c84329ff717cc3738ff98b4e19fa7fbc6091feb3ecc7f9cf9b0ff93fc612781d89fdf169c35b4fed873a170c23e83b689b7063409e44d989b2145c26d4feb80e63cd27f4c46509ad3f9e23f83b69fcb0b2c7e84fe38bca12cc1e1419183223f127f0c7f50e810bbe2fc806707a50bb6176831f05dd00de0d380369fa306a47e84fdf9f4e182a7eec1a9049a07647edc0c91fb31e143a9c8210ea53f5e26483d29fab003400481389fa7002409d4fd18bbe016c0ed43cd874a0f327e7c06d07a10afe0e2810f05770afc18b82ba8d83131c1e641418a2614341c18716827b050400a813c8d7703a4088465f8d82166435d465b8cbe165c32d478d902a1e327e6c5dd0c113f2e17282dd04113f2634886b89f8f0dfc1734fc581d204ea150c7b7100908b615081108377069c019822d03753f0e07481168dcb188432e46e18dc216843724fc1835e07c62fd81f08f57209c3d54fbf85ba13527dec4670d39205e41588169f7706c410b80249f47014c7d14fb9858e076a7dbc0170b613ed62f48fb3873e0f027d5c02d1f553ec61cf805f0785206640988189f5f06bc2fb85b09f5b19f439d40ef81de130c2384fab834e0f9402881bb0eef01ec3bb882b0e793ea6400879590421e527d3c67d0ff93e9641487909f470e7c1e0807b0f8a20a439d4fa187fa0f8c5e547e1904e1f827cfc5b10de61a5c2944f9d873a0ed21dfc39f077d3e6e41487c49f33145429384349f2f069c0dd4f9584c619e27c9c5eb0c393e363798f8c9f230e742dc83ef07693e3e3a487789f1b1a4c2944037851a16ec01b81bc9f1716e41f986089f131acc3824f8781d2044a38cc57707121c627c2c54908693e0e37885730db21c5a7c0c71505b609aa7bfc16706da048c0c44f7d82ce0dc4063818a9ef71abc35485b08e0f1bc41be856f0e2e17cc1a885450e0e188408d4f798ade3dde378837d0e313dd625c8f738e661db2394c54f0e0d046e37787050e0e1a442e785b0822b0454006811a8e4f001c39487269ee3189c20e43d580e20f523adc8270eb50f561d284d10bf20f527b7c3870e353db62ec860a9ed716ec0dd4f6987061c527b3c49909f13d9626383d29ec71b342c686089ec30a1c1994f5f8a9210e27aec27f05d13d6e00d813a9eb30d5c1ad81ce9eaf20a43fe4f5581d204fa38dc6f10e351ebe40987ae9ea71194294481b842a08ea407c829101d1cb6396881a9ea3309461185289e9f1fd43e04f4d90561dda7a5c6910dc53d2614583069e8f17bc7a14f4581d21dfe02382b3022d1cc6398877e813705bc04d43cf874a0f3a7a1c3a507a13d062fa85fd04c93cd61d28f349e7f0de41cd4f3d8e6a1dba79dc6f10e313ce631086749e6f1bc40f885f70bf61c6a79ac5fd07a13cce0d781f09e6303a409c4f2f821604140124f2d842a09a2795c54909393ca61d283d49e4f0e942fe83d49e4b06bc2fe81f09e471efc3a4c8210e91202641088089e431a4435b4f1f8a8610d278ec5451e370d5c78cc6ef0e0d1f9641587bc800b001400085bf0c6e0ed440488210f7d1f4e41c87e48e6b1cd43e94f178c361042399c7330fd13c563e087f50ef93c4e3d188270ec11c5637887149e231ef441587fe9e1f08541324f0d8bda1872785c5a10b4e19d2784c5f30dbd3c1e0d881b306653c1610a82409e0710642944f01863209923afc8310ebd3bfe0df8efd86a608ea3d0c8310f413bee1d383a90a513be622e84b89def09fc77ac21506a60cca779c1650a7e05e239cc7390fca12e233ec8290f0119ee33d859f0cf91e3e40a878e9de303a4012482f88ca127a3fbc831105d1da641c87688ee31fdc3b84837907220da3b2c35304791cde39b87649ddf059c2af836703113bb620b84329dd72d94774c44d16ed) (ReplayFast.packedGroup 6 0x1f24402cf9d0b123eca397cdd907b2375a067c05920e21f243a9824d019d00c604080308b2336842138e6089733c4458844a99f4e2c42073c72f097100c60318031079e039c0fe82051cbe375473585e900ae09342218e0481cf018c1e780310b22038c07381f91baa39bc73584431ef1039e0738e09088637746e985dd0952376c27e8199027a0b047ef900c8953374c6ee9019041216045a68199027a0b0416e8de309522012704ce7b1bb220e673185df1fbe37223e6cb110b7200e43ff87e51ec5164603183cf00621f3441c81f901c6164422184b89c0b07643c28753019a36a604580e31b45039e0738da91ef237726d4d01904a23de473345918f9a039c1f190191cce16446d44ddf8bba3eca6e4c05720d12d162ef81d888af1f6422b4b118b72181a518c5f507a520e673783e31cd51f366ee83e31bb10efe6ee83ef1bad00c603183cf00620efc0fe80e3168a1f34702844310720e546e48d9516221a0411f8ddf045628c2702c395161e37260d184fc99133ed47ff900c968b018c1e781fd0f9a0f6480c8dd703fa3984576c5e9049a212e1ca903a8f9b37647318057049a13f40cc813d072a0b042f2c2751f4a07521dfc03100c60f3c07181fd10560efc2f284431bb6374c0aa8e0501d23f1409f819505821aec806828b0f0e1ebc1ca82fc8bcb2d0c25884e502aa2d1470281991f890efe1e78dd91cc6369402b824d01160efc4254591849a022c2f48830877f03a47e2813f03060b040648fd903a9039e6ec8da50116398c12680570b2203340748753027e1e1416081d48063018c1df87cd077e322403183cf0bca0efc57680e301ce110c6ee8d951b921774018860b0ffe1f946eb8c8d884e3e42073c0e70b0a13f2576c0e31c1236947b5803115da32267e5905e95db39ec73f85db0c161ffc3f28f911ce50efe2f28063079e0bcc10483bf15da3f141e081991912110c6ed8de309522d2a644ce79169a13945a54aed9096110c6ed8ddd1b9217741db8dd6877f0f3c5a18aed05ca32247e28199168a139474083bf1cf1322679b884a95db04f4576819705f22c3a425ce7902aa38223e6cfc5033213f22f2c5e50e5f0f8c1ec8e768bcb018c1e784b99cf60fbc73944b1a032376c73282518bd209340b9c4b91f69039e7bc839f023a37746448c8d1d0a36a470580590bca022c0188fb30f921f343a980cd0196092c12881830276039c39781ab11d212c40c4876b0f360cd40b9818110953de62ee860b0ffa20047cd87d91f66114c02c8d95084e375a7b5c4271ce53cde1df8e8102aa382a1dfc5dd0c161ff47cd8fb3077e01646ed84a91bc516466ec8e631c1236940d4824d00ae00c404580cd0ea21d4c3c281d503b20b042c8813f01ce1c9a702d0191b92381473ad0710bd2093425c4de19e161b7241cc44308823782418c0cd1fb2076225cc7cd09720762415c82b1cf20f6473a482b87da0f8473948278bfa0f4a411c5ef07a5208602b8fdc902b0e0c7c048138b6a181a3fac1af1e6d0f0603783c08fe7013483447f180a240223f7c05f20551fa61cf8fe2845b017c82240eb81d608b20d3c1a71ed51ee63778f888e0f1c1c7bc417982ca05e20c2c1670309062e0b3818a8dfb1bac37e41b9834e06e20dbc1a7036d06f60d381bc82f705940bd417d82ca05f20bac16502e905de0b2817687630e741d843b3873a0eca1dcc39d077106260b38188830f059c0c341dd835207720eac1a903a90f0e1cf83c283b306a40ec41d78352075a387c6ed0e1d0f161cf83c48f6f0fcc3f447738f721dca3b3c7b90ecd1cae3db872a8e5f1edc39747558f6e1d523a6c7b70e991d0e3db8742800f1fd400347cb8fea1f2a3a5c7f50e951f4640a87d08f47209c3d1479d90621e723cdc8310f351f3e41887ce8f6720e43d947a790721e9a3f6c81310451f6641087d88f3320ac3cc474790561d1a285c7f30a151ed63f8850a8f671fb4285479d8fde142a189c7b506251e6e3d9831284fb1e6c13e47998f3209f2395c79d04f9001e39580068e5f1cbc00350718bd2017c2218fb2a0df17d41e6504980b24122806c05f20193f3e1d28fce9f7b1bcc7de41bb8b8206ea077c3a901dd3ed602f8fb49ee30e9c7b847298dde1ca27bec5691ef93d660d68f5881e305b4078469d8de61a72110c1b104411c4e37887128e2f1bc438b441d874e10720c0c1690301073e0d681ce8c571bd431547058dde1c12381c6ef0e051c06377870087a70e941e94471875211c20c9c16b03251c263778708a0b317e482c4f8387063e0a38cc6f10e313c960398f24a033016402f8dd29fcf0c9c19082e89f17098433d4f5788ca134a1dbc3f3076d3bde2c58664848b034401241db8bbe06a483781da847f08fc18c82449053019c7a147e980723f9a3e2c0670f7b17d47a142ef88060e9426382ee8f17188432a44818bba12047ab8fcc8f030dfc77b43c181d20f0225cc7b70f1512060d4839f0f021f140ed901907850f06172813e876f00e47c58f111fcd0ed601c839f0ffe1ff441588290f7a1f141da83b707860f0424084790ac2105428587e9097141be7d38608a0db10447a146c18bf21b023efc8310fbd3f9e1ce85b91fcd41ae2fd82db1e953d8e1ce83b6904b06a40ed41f180de06bc17281f0900b177c0d481db0f161edc40288251ec53fc60d48ff08fd3)) (q (ReplayFast.packedGroup 6 0x41de021817f20061aec239828b1e223d8a6ead07303b6364c06f8dff009a01ec06f8dff1dca1e0c77185d90e763f8440788030c0e162c2228dd4a0e7076c8348d92a0bb0aa40884ff78bb211047fb478383b6364c82e8edd07ca3b44772905d1dba17840ed8d93005e1e0a82ec1db1b26417402780511cba10f474c505f83f63ac282ec1db1b263eb48348ee503b6364c03d873d0e761f9433e8ff11d32417c82e8dc6a0bf3b443a981f71d0d3fc62f18ff0a0bb037c77281db1b2637fc82e8eb120e619f482f81fb1d3141d62538f28a0e74174758907303b6364c026873b1f5a01ea839c1db1b2600b41008e86a0bb076c6c9905d20d300bc768505f8bc61fc2815c28f20554176772825303b6364c026904d0e7e1e54805504d83b6364c03d815702963b8472e8fd707ca3b72822c0711e8d410e20f903d8b8e3e72815c5c503791d4e2e387529fe7178401487829fc7105c3154fdd8f861d0c03d4fad83b6364c1f88ed09ef301b47a34d9580f63eb40ec478388823e8a240c1db1b2605140a98e5d1fae3b8221ec1db1b2607ec7eb8eb102ae3b820edc0e3010e076c75881f91d3210f472e805b040a3b8c2ef81ff1d0e371c0198227034e1dd433e90091bfe01840ec824f1dca3d343ff84810f7a3b743aac3e30c0d10f66e381db1d6236540ff820503f23a1c7718e990b76089c2ef8e670ef23d343ca87ff0c0e09c41eb83e3049e3b7477284c920dd0a3602b875483b736547bc8e9903b63b8c203828d0bd210f2146c7830519399e01982271f2d1e0e3c18e871a53171c768478383b6080c771428d83b63b8c7bc8e991a5239741da87831e9a3f747688d9500760a340de8f971c560a2c14782271dce371c24c80ce9a53076c7718f791d3236547eb8edd00be03846ff90090f063d3476882031d0e0a3401d8e2b037a00fc074828b051e045c24c8ee6851b00e414681bc876b016c162882483b73de474c8d950bbe076c76e80670806120430287fd0cfa0ed402d8e5d1a4f132473f44818b723b421dac5df03b2093c73341db9da23de474c805f0bbe365426f8d271a5216e41ee8fcd03b60b1472e83b500c612040748e2a8f6b1f843da4f799da207f477183ef0c1a1ffc3f2819b1ef13ea61388fa90c193f7e28684d69fb302d421b4d959b2a3a1c77082031dc60fe46ca8e8704063b8c0fa8e990c1a1ff433e8dc91fb13f761018e869fb303846ff4fb59e9a1ffc3034d959da200ec2e38ee101c2038c6ff8dc707da089c213808b1b293de60718dc69e4700ec2e38e7b051a3c463e1873103793a0602f85e91fe139ee23f8f629ceb0c841204e6f80ce410a733c7bd1dc910f676e80671e8d039e2ef80e6886f10dc288843c82e717a402f824f088205ca410c0391041398e1308e618bee3cca122c0e9048a3f1225cc4b90335125e24b905c9c6b060c0d24e318ffe1832048c2330c4a0242716c3770735201601a842708a61f5c3ea87e51f3620126f0c0592092094c81e4ddd84fe0ad26edc2871f79376610e85b09baf3c44306422d9f3608b26eac2530cc9374e2ee85b91fed372e2cf86549b5318a4048c091044136862f98de09b2b029c7918f9c991b13945c74b4b83062bb62bd81a491d3126c08b4839884a3e42410c47f076515c62b885868fb7150c2c347c987060cca3e3c5450e0117962fa8f288b230ab424d4031810e00c2258c541093912a602b8e74845b1ff458840e789523722067c17f0229032e401860c8063039c065803103fa377430687ff0fca038c6ca819b1bad00c606581fd0062039c06580cf00ca209c0fc822d0886038c25884fd03322d2c09289f6896312c47bc8e6e8963053c7bc8e808957041c07843bf8b6e1822116ce7b01c6369430687ff0fca39cc0cdc0351919033e03288271c6201642218e348197039c01880cf019639946ec8dd30bd2372c02d82051baa08b43c487cb078612ac6ed84fd072a04944fb819b162509462e18f62819700c407380cf077e0e7c22180591fb209440718da1011639842c880350196114c08f81250fae23a4393425180b209421dfc2051cca38c473185e51cd5033e0678dd30062372c0738ddd1cfe37642ef805b01c636541df8ddb09fa06644fb8123024a115e4128fff07850efe25587c71bad033e73f80e70062033c22188391cf5033e1df805501c61f6c22b80cf1cce36843e38e60819f322409180ce88af015425584b11042399c2ee8fb309fa1f242bd84569043322409480ce8fb739ec7318da50bbe1d5604587548e5f022c41043bf9c62110c7da40e781ce0efc732872e81cf1f6c0fe87db00ca209c0734455862a0bc2066c45501991f6e73f87db1cc60f6473047db806239fc3ed820515da01547168e6b088617a46d487549c5b00c473f87db040a2bb42f2c055058a09341ca85e495db38c47178e2d00b22bb23edce7f01cd1d56126883088ab11543aa87da9fb301641288e2c9c6b38d42ee8fb31fe618327dace2d00ae09447184a83950604a452e4fa78a2e161a7c4c5ed20993e062c48f9c8f8f00d42ee8c8d0f8e0f0a7b5c49d1e6f147c21a4b4389562d0a742c7d90f7d183630685890c1539fe03383ce9ccb019c4114e0b8aee064a704c56f0b0d32166418c850a51381619382f09bc7001c3c44753884e3e72065c0590886368473085910116032c3a887530fca) (ReplayFast.packedGroup 6 0x32a41d28cf919c216e487a8f4f033543d62f488030ea943c6293816d0a2a05bc0d78025074a10ec8788bfd19c233e401a90f5191e07d40fb8bd51a220fdc844c0530bba422287acce1044e109c43b50f18a2a149c21d90f10a2a149c21d822910ee43ce215842517e143c61d290f1045610ac43b50f182da05a45f88bf517d616fc0f981f503ee2fbc5d68bfb005e0fdc2ee86070ffe1f947b1847302a2044c5f350ef84522faa876c041008e2eb45f3815103e62fba875c125030d1ee62a583570f7143a6051817aa1cf18ec32285b0a1cb1bd4871c6270a5143862998e98826704b40998024a1bf157437681650a661e7286ec2b32189436e10d8268a1b30e9c21950d78c8618e42d850d58d561ac42d850d38b42165435e50d18822102c2f78f28a19f0f641f88d66a19b077c13350cb8c461072864c35d0e09431e22e84e309110c462a983109f5b0c6418a81e11f5943162e981ce8a0f078410344218a0e1084243426b8ae61c5a133c26b0642099a861c6490865430622e87b2a17f077c17650bd8cde42e285dc5cd039d42e61c38f3aa16f151478c50b588da03c2859c3511e3142c628784d6a15f15cc7bb4ef181e63bc2856c69708e142ae1128292a1530b640378f308f531e6c3d482cca14f077c13250a58ba61744384431186ba3c6214ac311044a0a52810c5cf2041428e36886d7213b191c31e85b0a0570d6c815508f815a423a84dc1bf056942562f8861ca11f02a40125079837e081a839c27f057141a628c8438a0ab1514382504d8f561db2815c5451dcd3eb606b82628fc71d9c3f14f0b837e0ada778c69f05713b9e3258f189dc7193405a82409dc30ab432f4edd80e23cc2768c5f907993ac67c686bc9d3303ec0bc4e87857a0c9c11e4e7b864208f2732c48f0a5105f619f8535014604040be4e3781b209a26c9c5f91051352620e85289a531d7c3ac4783808e4272305c1df04c5120603883ce887b10f4240805f00ba3522240c43d1abe016c6a7443d809e01440298e36880b171c73341db880a3992047c48103b6364c21e8fad20e6182c826808e8c1734a404743d18cf2165c30e408f9d0e1e0c240808f1bfe3b741e881f71d3217a41008eb120e610f40ed8d931da20f7c83c860b0e7539760348ef09b8f17a40ec408f83b6364c21e83d71da200bc0478e870b8e38ac8478dc69c571ddc733408f9da2023c76e81db1b2600bc1e883d7087a12040fb820120f23a64758873b0bd2182e33e8f9b076a076441283c31cba091c16084a720a9023e0ed8d93005e0f441eb843d0f0617ac24083a500da100483c8f290e7a1f947a6808f1d0e0804305408f83b6364c0178ee107ae3fb477383d10c36186424087830b8e1d4c0de8e7b1ec6371c1458e2b08e6023c35e80430b5e1a4c78580250ae603a426b443d87a2076c6c9804f00a2014c72e8e99087a3b721e8c1db1b2640ac74383d100a2014c74c8edd03e6182e84a8eb087a3182c76e8ee30f0617d4240806d07a2076c6c990691c5600ac0659078a0d3076c6c9860b1dba41a46e380291dc61e0c2fa848100da0f4484250699da240ac7438047035a0e94240806d011e00940748e5d0f0617d41e881db1b2600bc84d8fe110063b8c3c185f5090201b41e8860c8c17076c6c990690c15428683f8332a13f01ac731477f89321dfa82ac18d00d241540a1460b83b6364c77183eb20f23f844018ee303b6364c1f585dd0c1542760768110a12f00b43bb9086a057076c6c9902b1dba014c8408ee2a057120484b902aa137076c6c99099809e01ea84bcee30f0617d4240806d07a2076c6c9802d036a421c107820b0efa398c7f082d900f6013c72e5095890201b43c185f51e52076c6c9815702963b842648e5ca127177c2dd8606a1230e242bb8716a11f037c240504d80f61cf47a68e672057037c6e350038ade1c5a6ffc06d0f790946241825088af129c16084568e831d043c444819f5a076c6c98dff009a3b44017807b0e7619f48158e992012400c7d681db1b2637fc0268ed1005e01ec39e8f4d0fca12048158e990b12177c7b18ee308e6080474381bd05160454733817f1b8d400e7d681db1b2637fc0268ed1005e01ec39e87e50902413484785891ec63e742399003084e371a847cfad03b6364c6ff804d1da200bc03d873b0cfa40ac8048e98a09b3ac40ed904d1b25411e2d09046a0bf00ac1fa8e7a890338ac240905f1dc542362648f28a0bf40ac74c81db1b2600ac6ff804d1b921e247f083fd00f512060ed8d93005640ac74c8dff009a120476e85e920121e247f083e500f540ae8468ee320be076c6c9902b209b052c72e502b83b6364c8478e87005a42347718dff009a413439e8f4d20563b9c0ab81511dc238ac24c8ed12006171c7338dc6a11f42340fb8ee2a11b076c6c98dff0f0617dc026908d1dba01cc1e88ed1005e421225ac7e70969423676885dd03b6364c1f58dff009a422e017908980f63f844018b10a10f16ec7334f7181263dc2842c07b01973f8406550838f2a09c2840c5dd07d600b42dd82a0a0ff18a4110507d8b4e165c35e4ee58b7617647da8e669bab00a4026807a8f0741f46ea8dc71dca1e0c77185d909723b42150c2a100f541f63c18ee303b60ff46c944c5898a12fc2944dd58f063b8c0ed8d9307fa375283dc41f1f3941e60ed807b1b25))) (q (q (ReplayFast.packedGroup 6 0x236340861c800b21dc18d832d0482149c28a800517fa10ec670816317aa0104877808d010633e421383d914710236002887702c62f540208c8f19c22ff40138273011a0fbc688408d800a21dc0b18bd50082323c6708bfd004e0232139c4050efa3d3c3a94163800a21dc6708bfd004e058c647804704e634441fb85b5147e25ac6904a3fa1f6098487f8ca892d7176425c45b5800a21dc670802717fa058c647804704e634441fb8c211baa1cf4216c7e5033509ce670827307ae0f7c7a38cf884e733840b18c8f189209cc39e873b0fca19f42da896b19f210b40b7816b0bd21fc4802496b92d63d9404781f7040232a47dc8cc692d731246708d0b084e20822dac051085b07dc654427382a6051403d8d0b18de014c7eb8cf882c710143be8fe102c634440468cf900a60f7c03d4163880a1df47f083f71baa01ec7728c2100a2348487d826119510236202877d1e9e416c3a9400590ee0c6c1968241000a16d404681630106148c28a803f093a149c21d8c53045629042168a3f12d6310413987bd187925ae0b480fd12d529062918515007e12741158cd721e628e42758a3e82c7023418d832d048221dc2da816318a5273e04580a684e7149c28a83db087628e20b1cbcd04560c6c19682410a4e147428a84390856161c2c08a40811b0c6c196824110ee00142da8c53004e149c28a8081087203945e2822b085605ac4e7816912d62e9c0b1816f0b7e31fc1eb8f9d0f7e1d243ca80db048e02341398a3f071a13d40d24c7f947237fc1ec8bc898a7149c28a8bad008210ec8778c7e9803172c30e45b5800a21dc013908318a62fd42fa910f17f616d4600910d1e9a3d0c3ff83d70c1930062fa8027008e2f9c5f883f70b6a20e43f287ff0c0e054c2ed8f2917f2131c600510f800a420c6298bf50bea21dc0138bf121e616fc1f88f9d0f7e1f6422c8f43080216045fc4c53a10621dc1f2802700a601ec39e87e5004e314a886d0ef1f2e2faa885c05302de05ac06d826117da44262f48d94a20f337464c90ff80a2177c6ca508384560c6c19682410a4e145421d8c7fa1e6290a405cfdd1f3911e60b7816b0543098406d41bb80ee0392046c539017e091c0538273147a02341b3833b0ad2062c3b5875f0f3a11e40bc40058542091c43b8005004e202c0dd8bad00822fc48778beb0b7e31fa819cf4d0f2506ee11582710f26201c7a6903303762f140208c80901702045ec40058542091c43b8027000a43bc40585c118ff3e5c50ed0830ef100161968323054209941348877008e091c013816b000a287487f8c7f045609c43c98807206630e40a28151220b317465c910385b23f5263fcbf107be31fa87fc07b0e7a1cfc3f2879521fd28761238bff19ca08ac0fb8d1507ee3ea2002ca1d000943fe138822b18a72fc42df90f31f390016027805302da05ac6298005027604e487f82d9220330f40a88cbca1ff013c00281f321fe13240a881571881001630f8be9000a317287fc61f17de32e4002c22b085a0012629cc4d02a207cc6664a1d80a60f5c63f8c53143a33f263fc3d7143a2fd2629c22b04e21e4c403903319a628762fe8fce901743bc5f58c9104e21e4c4039033190120260b6816b02a2051463f8c5305b204e2150c87706360cb4120880b21de2874881880917760a847d28c7c8543202c881880917760c6c196824110ee2874877802702de05ac1508f33220a07ec63f91070e7e1e5487f9100a20f009c293851d0a2a148c883807b00a6013c0ab8c8518a63f5c643510782ae052c6438c531fae32041ef8c82a20b009c5dd82a1041e322c16c8c53009e441403d83f7190144162ec85b50a4e147428a85230e7e3f843ca880321fe181c60483d707d63f3c64242a18bae17f42f88c831916014c2da83eb0541440606d8c089013440418d832d048221dc4058a1d0c3e43bc2e081bb0ef220242158636a2030c6c196824110ee202c50e90ef17d6170430f802722023e5a881c08110ed44063bc880921e618da87fc25304e128768778c9117fe009c293851503761de43a484390856149c28e85150a4605bc0b58a1d139e029c06090ed81b63d42405c31b065a090429385150876202c6728bff085a20461158a4290171454293843b10ee0c6c1968241008e010401381c5102208ac4058bc5187243b464c8fa5849e178c02882711f4a0762876c1f302a232e2405c22b02d210b42df9033143a25ac511880b049e3d3c7ce83b9020230c45da81f707ee3112408c61f00822eb440890ed17d920460b7816b049e178c02881d90f0a204433280db088a2f92877d0ff21de2ff287fc2270456323a87ed0fd04a6093465650fd8a4e147428a85231816093c7a850fb82de05ac06d50f1993209346094877a1e2149c0b6851502de21dc114822b17d606b4012843b17e20e945fa90f307b2240446f90f9810e43de30d840c9b2b05bc0b580db048e365243bc31b065a090487885150a4e10ec879887582da05bc43a8877004943c60b6816f21e20094670831b065a09040d68c8f17fa089c29385150876109c43a50f5810e082a878c31b065a09048788ca917fa05bc0b583a519c233e401a85e900be43d464782270b8e3e5c87b8774a1eb32a41d28cf900be17a4670803502de05ac87a8d1104062f541ef807b0e7643de33e9009200b07648028c20a1eb) (ReplayFast.packedGroup 6 0x334c53ed04b13433fcc67243b380921fc407b80050a4e0cb418d851d0a2a148c1d9823b190a3fcc55a43b3876600a400280490fe203dc2938515086a29f40fb8c9d00a201ec39e873b0e8e19f44e78ff1134129f602985270a2a10d41d9802900921fc407b800500f63fcc39e8747139e26860fb81ad02da05bc4d0904b0382241c01249a18a4e0cb428e83230a2a148c0b7816b04ca43b246ec44108a50ece1d9873b0cfa1cf41138223000a01243f880f711ba26847f98a7d156b10ec6484a7d9fe61f9411180290a4e147428a8523086a412c6728f9d0b123e8c2218f511b2a07dc65649a1844e088c2938515190610d48258cfd1fe207dc64e48dd80921fc446e80f68767089c02487f101ee0ecc46ec05300a232740fb8c82876700a403d40f78a4e05b40b4851502de2fec5e88cf500520f941cf805314fa2ad41138c8b035a10d42068cdd1342237446f809f004a011c62280f70e7a01ea07bc7e50e4e03dc1d94ab597f62f4467a8a7d07ca149c0b681690a2a05bc68a8c8b035a10d420689a11472237c01280470396311407d8ab49a2b29f402983e5005205bc0b58ff300f638ac68a873d0b121d1c4e78c1d1b2a036c1308ca494fb109c66e47f180923d945e88bfb02de05b41d287f1035e009401385270a2a10d466e842704e6322c18d832303e629f4661427387e209ca7b2c7f103f63d927b6c3fb07e2335a7b2cf4708020c6c191839b0a2a14742c3816902d6069253ec39b14e30e5458b48219882055c61a47f18fe2416c3f883a50a4e145441084351ed920864108bbd0fe20cb4191826517b2093c5d685270a2a10d45e2842714e2186c53e48218fe200142e483a50a4e0cb40b6831b0a2a05bc4108bed00a240b421a8d0b00f61cec33e8ff11eca2ffa816c82107e22fc2410c7f120b62082802c39519713ea61f88c989f1f0fc46724f6d800a1724196816d063605bc7b248218fe200142e483a50a4e0cb40b6831b0a2a05bc21a88211ecb18843408659047606b4772c1c10049208601483a502da05bc20281ad004a011c772805100f61cf439d87e50cfa3fc46728c4d084e20848078d0e9dcb10140b7816d074a06b4012804718a730c40a2815318aa3f5c65044058052101464c827318f91016014805100f61cf439d8f4d0cfa3fc4648840519c91fc60248bfb17a2329466e80510052109c1f8807b0e7a1cec3f2867d1f3a16243f881d918a63072731d10318d537565f68cad193a31dc6054d2184ca43ea685c029005e2fc25fccf8f014d21de18d851510ed180e016802917d510b633e87f118390b665e483dd1789012602482a187fa0fbc5e240cb9a1e419466b40498c0601245fc860305b20a84293851502de05b416c8435000a17440d680cb074a0094216862103821962629c24721f510b62938515086a032c0248601085a335c2088427167d10b630182d902de05b40d683a5004a011c2168c3919ca314c7b64c1b9482317216cc6030092342c16c8dd51a42306a6eacdd51922176425c8c809bab012464386031a160b646ea873d0fca066c6404d0b805205bc0b585dd00a63e8c84b8ff31cc5032e301804902de05ac5fc802901960a8416c85dd00a6342c7d184411cc7110c6488c091b2a036c1308c7c85b31804293851d0a2a148c64290971dca0144026804f19fa327460b8c611cc60b641074b3d99a6342c64042a180521804293851502de05ac21a840d167a334c2ee8fa31fe6110c6728c130542441a59ec1ad02da05a40b784270972237c4d085dd004a07140238ab501f630f2065c60300922fe4300852702da05a428a852302de0e940658c1b190e06b40128cd7086a10440238427093a31044d080fd1679306e84b8ee500a201346878ca108f2306a065c0490c062fe430080cb0d1137862d3865c98a71ffc3f2814514823782216cc53085a1ffa629d0651622175c2ed8c531a59032e0658dd49bc3066c62e4dd58052375403d8051009e290462a8479180934861139087212e1de4026804f0f2a09c41238a4121f630125fccbf91a423d945f5802d019601ec0278de09ecb34841d2816d02de06b4012804717ce05146f0ca4117d134865fa85dd00a6422c5f84d0b80a6420263bc08b088e3782301cbad178a01245e685b903361f943ff86030bae176c2ee8be11792314e2638f289803131c835404980922f145f8860d00521ffc4018f4d1fc2421c03d8c8102ae014465c81f31931182602983c28093032c3048c531bae00bc2dc87b71ec63fb4239804903362fba024c07b009201440b48cb1206230c2024c07b00a605340b6816f035e07cc63b8c3d0092300263bc16902d642a408a82ad18ed31fe02381128c13314c5d68bc10c12175c2ed85df17c22ef416d8f3303e6091c5dd82271f51182601a85b902da05a430483b70ffe2ed43f28f4d1ec63fb4202847317ba2eec15680470231314e2dc816d02d2314c30483b70ffe1f947a68157175a2ed401a84051ec63fb45dd847317ba011c159811898a738c42ef85dd02da05bc3f28f4d0f6e055c5d68bc9177a2ed420281af1776011c600c3a500492e9e3108fae8b2305b40b485150a46044c2c88110948305b40b584c9027528fe2ed860892d7072c11d487798021c123a9c16d02de40b22dac59f0cb910ee2e485270a2a1a0431084350cb1058e56f871f15c1)) (q (ReplayFast.packedGroup 6 0x78433c49779812412464848fd888e3e8a418c04900ee1f523f8cca5195a419464c47d580da03923bbc07f08711d4e54189d48cb70c6c28a865b0cb2173c382443b82da05bc2d485ab004910e60718048833717cc33c40dd82da05bc0d780730049001606e8c8f19c2171c01d85150a4e10cc0cd8c21000a2ff418d816902de10e45ea83f1009a01ec139873d04461f947a680bd1ec606f40218473051631241288d231e32197a21cc32d063605a40b7803d047a02f2139c5c700761ddc7cb40dd800a2ff40b6816f035a01141398ca9087210ec0128ce1074a33e402f85e90ea603745ea802f1b291d4e0028bfd02de01140b6843b035a00941d28cf904e632a419683231842098c3f8443b88761f54637443b887633e421c8273195204740cd875318411f5621d8cf9087209cc6548069095230823a9c32d064602fc221824d00ea098c03f8a728877012c21c82731952019c036807117aa30846378ce1005e0934073807b1a221cec33e81d5058a0804663443992ee10e40338752887300145fe8045035a05b40b787d5004909ce139843917aa019421d87d5874a1d4e67083d919f110e6418827384e601940378bd518de07cc3a94273800a2ff402281ad02da05bc01283a519f2066c610844311ca07d40fb840c8337001406f8bfc800b027421c8c211342287c13988fd17aa10e4610809d03363444002806904021f520cdc8fd17aa00a4028807b0e7a1f940cd8ce0943f32a4035804884e7323c1398ce0934323f44bbc83117a909ce47e8bd5005209ca47ec4391842027447e443b82da05bc21d4439813a26845ea8439088633e40338004887328e465480bf0a4e145404e8439065a0c6c0b483230482098c126897714f2028c50f4a3993422f5404e80650009268605f809d037520c61f88ce084ab09542f18445106124562b5818a91fb018400248dd80da43ea460ce851f39223628e888b86463cea43ac875088a110c67e48758a4e147428a85231ea2110460b47d598de1d4e0a58cc68e8f0c6c196874704822eb45ea822b0a4e145421c842b14851d1e3a980490e8e2ec40368bc900d62ef42f48bad00961f541138bbb04022f0443a884b977a2f64127884a8fab1d4c0248747176201ac5de804b11122f642f587d490eb1d4c04683d710e9222612790571fe102362e485eb011921d63a980490e8e2ec40348bb700d62ef40368bc90fde05cc5f08bd90bda1f56340862101ae19e23a9c0490e8e2ec40368bc900d62ef42f48bad17a20f8c25c8bc48e8f02fc072460382da05a4015860320ba2f9a08cc395118101260248747035e05b40b7811903fa07d43a983a511b91d4e3a98cdd191633d42138035044e171c7cb83d91e2a3e723a9c5270a3a145429187530faa066c25c87c30bba1cc48438c848fab334c64085dd210e16ec7da475387c60fbc669411980921d1c0d78bf103fa07e40fa8bfb17de2fac040803b0b720fbc0b6816902de00941d28bf50bba1d543ff87e51e9a3d8c0de803708e60a2c08c8be68007109c00147478faa0cb448a80050646098c3a9874721fa210c43a8889210e1df47a7819b21e1222660e824d194921d663e824d1811210e310901a8e8f1d4c191832d04c60c6c48a823b02d21d1c437884301463e64444474790ea0124293816d0a2a05bc21a874711b91d4e43a804917ea02043a980871e8521d6024832d02da0c8c0b7888b0faa098c43a8bed17ca110c126888d11bb0204012487586460cb43ea82630a4e222c18d89150476012428a89a1086a2374213887511fa089c0418a3891fb31f480c8c090bd2110c045824d207d21d60b6816f004a21d447e8227088630224d0c3d911bb32046098c99044e110c1268a1e911f0cb41918d2091171f5418d832d122a08ec00285270a2a10d4191826311ba222c87e904b111d245602480050a4e0cb40b683230a2a05bc0d68041086a1d4c01287470faa098c46e888b21fa4074340888f911e32946058c9907c6110c02c8804911f17a41268c1307b212e460e488b9116223c21389018886304a46ecbed17ca1fc6221824d111d1f5607080488e8f0e940248bf519a6109c07083a5193a0cb41918263182e0934445443b835a010401243b381c2098a07bc5e91f45012621d8d0b076601243f880f7000a1d1c22587d7084e2fd455a87d48faf334c02984410886339460986210d0217ac33c8261221232623eacf6517e91d1e21d87f10e8e2fd41f28fa30bc22ffc88580e48e8f10ec1d9841f00921fc407b8005084e334c1f28a7d00921fc407b83b3084e10ec66983e5000a1d1c34089a08e8f0c6c196823b035a05b40b789151dc910ee1d98bad084e2f121d9c00500921fc407b85270a2a0ecc5d6843b177610d45e288dd0fa9000e1ec803508a620143eb80030e8e029a46ed04b0d0206b40b6816f12023b923eacbc907b200d40b7816b17b211042f08c7711ba2ec43eb87d501b61f9440782471dee3e7221dc31b065a06d411d83b3175a089c00280490fe203dc21d8bc917b211047cc8a3c90ef172443b43b38fe20ecc68ac3e507e2334a43bc6210d0217ac43b865687671fc41d98d1517e93d962208bfe9a2b014c6858bf100f61cf439f87e50fb23e7446e858917fe3e8c55ac44322162f921d9c0490fe203dc0028527065a0c6c28a8029076606d4139823b086a) (ReplayFast.packedGroup 6 0x98c30180bd03ee107c3db903d1f3a30242c487308f6f014c03d873f0fb200142e486210bd610b41dd87d708a5180e029807b0e7e1e541118270885b00647db41a78bd61a0431085ad0b5e10b207bc005006e012400c801701ee188434085eb085a069a293c62114f1069e0248005006e03dc0d3806b0b9217ac310868100a601ec39f87950e7619f4196831b0cae088c11d8679048e09bc6e38201072a32520d3c5eb0c421a0419683231f2a17ac34086211342012207bc05300f61cec7cd867d006e03dc0d384050b1217845ff8e2b03ee25da202c5270a3a14542918fa30882110c7a840f7809201ac07b844100a601ec39d804900d606ec034867d195a2ffc63983b5199a080420241bb8bc217a465641a78776375487e8dc681ef03dc7d185e1195902e600480490086009c01b81a7037602e468a860303f644043f88151001201240218027189a1edc60147f1999a303c3dbc5e111f919de39e873b1e9a3e6c7d985890bc23e5c6484603801216ee06f8048817300dc0dd85f10012012400285c90c421a0405c41bb8376069c0048049000a00dc2e485bb0012326464e83df004e32b444785e111fa302a0ddc1a70012012400280370b9234540dd85bb8c421a042f580b9817218840078011085b0c6c28a8a390ce906ee0e880270012223c0dd8c1702e6308a0ddc05100f61cec33e8f9b1fe241c467e41a78012012401b81bb201e01442f780450086009c00480051eda069c2168c2f00f609cc39e873b04461f9433e903d1fe2107c8258c4c885b3db40288045004e001403d873d0e761f9433e8ff1085a417c7ce8c871a1e107c1398223209510b602280050b12171c0ec8c91048e003c00885c90636145431086810cee28e405cc6550172195a0d3c1a7187106ee01b81bb085a16ec0fd815302a233022ddc037001201240dd8043085a31040ab81fb186911e60048f46885b002480741bb806e0024024804318a5069e0a981bb19ad00de03b80370542069a0ddc1451835069e01b83f119b900de01b8cdd005e11e465285bb19ea069c2f4805100f6180c216873a834f00dc23c8ca500a206ec66e802f00ee00140d3807b19161cf42e88239039e1f9410682a9055631141288d188b7700dc23c8ca500a206ec66e802f000a05a40b785bb001201b40d38c1d00f6322c39e873b04721f9433e80bd2012107c7c045bb874a00dc0dd816d02de16ec6458743835a011401245bb88f201dc0da820a88f300dc0dd816b08f20e9406e8043188a05442dd8cc3009e398a2ddc0370376337423c83a501ba011464585c700863114039802f00f61cf43f28f4d0b763d8a23cccdd005e00140b4816f19ea014c23c8c8b0472011405e841f00f61cf43f28f9d01be162460e873188863e8a23cc05319ba069c0218c450b8e014c017800502d601ec0a8873d0e76330c3f28f4d1f363d8c12881bd08e6346414585cf0d7a1a4468e87e91cc5069e66e80cb8b8e00bc0b4816f00f609cc39e82230fca41ec05e4037920206ec54181a70012010c02287f10e8611e401b85b9101241945888c91189a176c0a88d2d199a0b6c7e0824701961efc3e187950e6209d40de838d1e91032e83282510f6e34ac60080ca901300240b587ff10061f947a68fe11ec601ec02785bb1856440c52088208b7729f4404403782d6320461c85bb19ca176430387ff1e9a00dc0a291048e87011402183a5000a1d0c6408c39182616ec026807b0e7a3f847a68803037a181c14885db0bb233a46768b3d19c91d0e0228043175a05ac3e187e50e861ffc03d8b11009a013c2ed8c05184e0b947ea4bad9c6216e47b18f4d0c1a200c7f0807b009a302453e8c02967b188434885cf1f5d1fc60dd81a70086002454189010fe201ec028804f18623154520815319411fc60dd81a7008a010c0078a8312023f844018b3d175a3f84401873d0fca0e940028c990fe230c431085f504a22c4465885db0b9e32d434885b0975b3f844019092967b320463e85b90fe7177c30341a7950624041d2816d02de03740d3841f167a2eb403d873d0e761f9433e8f91190232640d687f3004a01b46094bad82da05bc0258051004a06b463e4b3d83762a0c0d38901074a03745d6841f0e7a3f843f288031f22424c64c41a792020e9406e8a83037605a40b780bd04462cf40d3877d1fc22eb603d8051009a037c6054b3d800a05bc0b480bd04720e9406e8c7d00a2177c03d873b1fc219f440187f3168a2c4459e4a8392020e940dd8077000a009c017802d005603745414b3d9826091c46e4a83990230e42e88239039e0aa41064901837600144808001004e00bc0158cd30bba2cf461c823921ba33a406f8c13077e110c7fa49019506240439e807b00a62ad602680df182d2406002852702d2147428a852302de1f947a689011f22107c05e82230472069c8448c849203334c2ee8fa301be2402541c045008605ac541873d00f6014c028804f187a32746308151220632f2541cb3d1e9a1f942dc8f63211230f46418a7d81fe06f2418c5dd0b721d52301c0510012009c6ca41bb809206ec0348009106200a45f4814b0c062fba418c049009620c40dd806b00d229f454183e5194a413c6354a838092012c1f5908494fb33d45fa802907fa421253cc31b0a2a28e608d851d06461c5a50fc5b91f9927562dc8f9c9343)))) (q (q (q (ReplayFast.packedGroup 6 0x10162b2812503110ca6780839a85b3138477c42d386fe182a168c4150a6a142a150c327062e09ce0df823c845b14fc0bd41bd8ca61ca20ddc3870cde1c520d3c3891c1505ce0228239039d039e2ee85b91f9a00bc3ff87fd0fca3e6c7b184e30c110376169830d05a1032e0288b44811b018c7aa4055824a049c4f4404d82da05bc3a14037898e1b82014c06901b5009e002832d064600a401381bb179a00dc5d8804d00aa2f242f78bc507da02345de8263049a03740658a7281bb11148138bd8819700a40dd8037176202345de824d06460cb4131805517920e94026802702da0ca40b7816b01ba032c0d68201004a01c41e48bb705ce1d4a065c029004e06ec1918037065a02341318bb1177a093406e80cb0b22081a065cbc5179a145429180ca81bb2ec45de824d06460cb41318747178a2f3428a85230086032e5da849d08fe2a02046c027005206ec5e6804d0e8e01545e48bc507da0e9406e81f700862eec5da8f2303f62f0202ac04d037600a401b8bb1004e2f343a3844307c212a45de81f717762f145e683e10776147429185c70076102c0fd8bc11e462ed483b8bb709aa2d0a026c1bb005200dc5d88027179a2f441fc804d1792110c02c85dd1f6608b45e2404d804e00a40dd8bcd17a20fe401b8bb1074a013406e8bbd01ce2f12026cbcd17a20fe40048bc50822039c79a8bbc806f00a40dd8172805b00b467883ed19a500b61ec83e119ad009e013803700ce10e2013c005005200b41eb8037178a10045e885b9074a013406e80270e8e010c5da80451776032c5ee85cf00e606bc0b6908f015e01545ec85d920ca1f343ff84731e9a06f414586bd0b4e1a2432d405580521d1c01b83a5005a013406e800507ae2f142008bd10b72009c0218bb5008a2eec0658bdd0b9e18847d7869117c2176c58887cd0ffe3d3453e404d978a10045e883d7177a177c0738b1117621ff4036867d009a17d446e8f29048e13240ec805b176d0136036888e805b00a43a38037074a00140b6816f009a2f440168bbb035a01140fb8239040200945de88771782012c5ec85e3109500b6014874701be00a40028037009a2f447eb8bb70e8e0e94196832306522ec402a887717b209a422282531e8e1b040398be105e200b45de40559fae2edc02a8005178a00ec2e383a5044602b47cb80dd0eea2ef433e8ff1011a2f62026c2a100521d1c01b8005009a2f4406f847917620e94196832301ba2ef4131824d011a2f642228a72809b00a43a38bc5006e0e9402680dd177a037c0738bb0809b16e400482730ffe41943038bd90bb628c42638be0806f06ec01481a7006e1d1c16c8bc50b722f242ee87550ffe1ff47cd804d04e73d343f285b9004e010c0228f63176a29f45dd404d80521d1c139804b009a3eca139c273009b110c026427382da05bc47088e5004900de01b802917a206ee03e8438834f1ddc01b840c819709441488f10809b037c5d84037806e186c0148037080e0014065804d0c4217ac0d38029080e05ce06f8746819700dc0fd840700522f0418d8323073602e61ca8b34806f00142e48037212a00dc00285c91f2602e403e80ca81ef080c11d40cb8052013205cc029017100de0028681005200dc06580b981720122065c1fd06360c8c5e48bd9178a11041ec81fb17820e6c1ca8b0e806f00143408029065a0c8c01b80b900ca01ac5e48bd9178a2ec4134887507b2094c53940b981c601365e48bd9178a2ef41ec8172806f00a403e8746805300a468a8077006e1f54024403781be00141d280b901ba00dc196832304c606ec01483d7006e41141d280b901ba43f4191832d04c600a41eb83291f523db47c786c105e20fc46098c5d19da1114016c2cb14b900a602680f7006e00a401681f7190602e46698ab5019500b607b804d005202e400280370b920c6c0b4832302de3274028802d035a08e46698201017a00bc65e841f00f61cf439d87e50cfa3e747f88fb90b8633f46828d010c421a042f58691072a16c41cd88cc805b013407b8c9d00a200a40028037190600b403d873b0cfa3fc467e86210d0217ac06f81a7865a0c8c7ca404d8052037c1d280b901ba069c028804d1815069e19183a501720374196826302de05b41398025035a10ec0148037000a17bc80b81a684e700a401b8005074a02e406e832d02d20c8c0b7804b00e201b413181bb21fa069c11c8201017a107c139802f00f61cf439d87e50cfa203c7ce858903b2302c656858b088a1992139cc5d029632e20ddc5ef204d069e0d3816902de3244672802d04e601ec111873d017a1f9482141a782d205bc0d38223017a107c0dd8ff10f0a1e243ec8fe108a601ec222802f182506ee63e8c99005a3f7481e41a7911231f41398c98805301dc02487d501ee01247cc804b002e006400280370b9201dc5fa802900f61cec33e80e500d632747f88cfd0c421a042f581ba81ef03dc68580f7005a00bc0d38c80837719d42938654834f00dc07b802f03ee326425480df182503de0d380f700a60eec05c8037037607dc06f807b0e763e6c4bb887500a601ec39e87e502d205bc7d186770bc2088c05e841f207a33920ddc0df037610120d3c0f7000a00dc2e486210d02069c32a80b50cad069e01b85eb000a1a0431080f700a602e41968169064605bc0d3807b0e7a1f9433c824701be) (ReplayFast.packedGroup 6 0xa5e19b82968b2706a42c981d69f831dac0798fc0859b11ac29441e383c639ea124c24905993e7e2fc8f9e9feb03fc8634ff38eda1eac6134b0586da0dd45824fe784260cfc3cd4c2784f60bdc6134fdd8b2a174465c4fcd8b423fe27e0c7a1052d3ede17b82969f6b0d6c1994fa9838608fa629c61718a5195611d86210ba219527a4c3411e9237627ccc0970839322e1c486f102d63c1c6458f189f2b40543ba4f9385ee0b3a645c64119153e3e2a484a29bab0d0407d8dd50ee93c8e5998f2316053e0614382e89eeb077c1bf8f0e9edb11bc0784d2b9a562c0a7b2c6f305120cca7a9c5630ace2db267cc56319f13d3e316869f0df926de07f89b6837b0d6c0de4f4d835a06bc1044f49820234b279ac6490e013c8e17a8ad89bc70e7c6f14f15824a0572788c61b0d1539ee1048e7b04193c2e17d8b329e030d443824ef986ee3bde181839a9de717bc2d84135870204d26f1c05f1bc61cc2777c3750ad60de40ef83031dde1dc441d839b062e0c641748c0104c93bbe18183750ad624540c480bf023a333666682d29dcb0db43d38769059a06140e88e99817e098a666c3270b15096e6668760812b096c04a4e858eba1d843d887a3215539ee02090c49cc7077c7f390bf031a0b4a730c225062538c614283329c5718b43454e0b8b9a08fa6ecc3410a7204040bc482186da20826eac7610f460a4a6e9c0150221371e0948565059e41340c44d958f461db2108c2110f6134b6789829698bb14fc1a48c5d045934ae3648b8c8d4f308c352d0150bb11636353858d0d4925de33889769a53186c10741318262069a691c009022534862b58375031134761ab86b30a961c2248ac375122915362a68b4c97a32f445994d1997be1be45eb4d1184060aea503c1270246281a687c5a70b3e1b8a685c4f108ca3caa32bc5cf0cad34162fd86e29a03174432b4cfd83c6099a67cc6c90e1d33d637a901299e3152424d4ced826204ac0124ce986963cfa587c6f3161d33962a48f52812b025483f4cc399862e72670cf070aa605a41888c8b0c421c6266ec54f0e5218fc6454cc399862e7a5e4c46d0a5104261aa81091791316662c879a99af1db4666c75b02b9331e15a85d30571330e38f8b3290ef09fc43b44538aca138c2294cc18cc21a2265ec83b0e1d32e6104820f00ca3cca65ac03f022532c630d820c995b01a409c4ca98aea064a615c27f18551ce63ae81270e7104d62ba8135032532962fc86de99430dac1b98b0498bb1d9c62e4c9d86fa0e6a602c667180932662bb8efa989317ac6244c959a520582647c539191d324629c833b191f03f40bc4c8b8dde424438c85770be62fd2643ce7b0735321637783530aa6182c18882ad053a41840c04c8381fa431a0e5c5a30b5219d201ec353039600f2640c0110046044a63ec3530d6219443814c6198c21db263bc3491de531ce2f8820e88a711742294c6f8ae642e2635c305073531863ad815e98bb20d437e4c5580c604e2629c6110b6131262f6871a988b1e9c3ae4c4180c604fa01ec03d047530d6107820900ca3f02618c0651cc130be2718ef8985704d41754c2782460b3a05dc0bb17fd15362758b80821b15340864c238ad63dfa605c0f31815308610c823c80d715dc1c4806a983b0a0407482b498370c9c15e4c178b1604740c44c0f86ae2fc2605c09d02e9302632582a0980b18ec7f14c018d8619843874bff837e08fa5fec64d047d2fee325831097eb3bec08d4bc9838a0ad2035c06b179226825f8c6490e512fbe0d98bb497db07b47874beb863e0ad25f4c6f504320cca5f2c4e317012f8635b82b897bb040c084802497b31adc15d4bd58ad23dfa5e8c2f916052f362a4843293af0d941b389d683e3188411e406b83e21fd403581a69793427c3fa806f03252d161938319065a2d125e0c32706320ada5decafd024a27925ddc5370df92ede141869c935714ec29f89aa976b0a040124bb18fee1bf2480c6d712012eb61c386f10dae1b445a2cf071bb20cca5a1c36706c6279259ec61b0d052c460df820a961f0a0c1994ab5825206122eac6b50ba92a0e2cc85950dc52a0614182bc94fb0ccc78382190b6129e60e6823e94e7006c09f46978d2e16c2520c4110812019c7944a39812a0882518c29b066526862bb83890e350436086818092ef19cc2d849018da216c247ec4670935238634f84a091bb0d9c0c548cd82460612447c6711fc521de1c08332909706fc15082b4904f1dcc1684821825215940c4480f86a606fc74348098a3e10ca402c1c7041d1fc610d82d28fd308543b247d7842a08f23eac6690cda16c2281c3d910090ca61bc832881cf0f74073425580ae0952210c50308410a5619f82948f9b0f8c7fb47558bba1d5225cc3ef09711ede1ee8dd285b3156416c47998b6e28fa3bbc56521d51dd61a08e988ea70d4c785474780d2414a3a1c057201109f60d5827c8e5706ac395473d83561e622ecc3450bb108b61a4822c807700ec81e473180be371a360c3f52021094601c82508cef018c7e24665874a1b0232dc05d0fd105ce2e881728ca70d4485b460b8aa64322301c073104d176629e90e88b2314dc07e834902f1162e0ef8fc68a4f10cc21b851f013a128c07981748a4715bc1c187168953078c3368f0e88ff048c77744798cde1c62229cf75031110e619083150479)) (q (ReplayFast.packedGroup 6 0x333c668824720e901760fa832b064a07fc0e982e70b263e6c37986f118ae0ecc8898c9f00ba196c1e18fb3196e129c37385f3088232ba1d9c1d303ea315c0ff8c9706560c941738593103a0cbc25685f90bea32dc1328caf05920ecc2018a5b04a63222256c74f00ce0e9437a86f3035a16c42e98cb3100232dc164868f0d9a129c25683d30806328a400c2ef07651d3e37986f10bae176c36f8cb68767053c65141d383ea18343ff87e503a6175c2ef88e92225074e2c9867d0de61bc40e983b31b92209416084f70e9e17e43ddc4d10dcd1d3e7cd867d1fe220941608dc90a4a1bcc28d85130de214843a786e70be603847a8474f894e0f0c0708c1889ef07fc27b80e1182113de2c9867d1f72038461443b383a607d40ff85931f360c94195874f193e0f0c25387bb07660ba427b43b38dea0cbc19286f10be60ecc33f47bba092322227bc1f5011a30cc64f85930c1a1ffc3f28f9b196e4004651813d010e326c2dc80391ec611cc0cc84f68e9f07d40ff81d30b2618343ff87e50e9e0104192832b035a200417488e9181a30cc64d83b70f76328a606c5f5195e0e94031808d1e6204cc0c1808901a2303412980c891d30cac19281f503fe200417483a500821bd437985130a4206b42d88c9b0ba6071c65982511866023407484c911d120061d286f50a4a0cc428d8513035a0bbc7cf8ca30ba2174c64d8cab0c3e32ca0e9c1d31002021c82c48018b2619f488a80e1100144560fa8c9f00b232260708c0c83a707d42c9867d03a603844008c9f00b23032400cdc900be30620e9c0e103a509d60438dfe83a732240fa81ff0b26183440087950cfa0cbc192826303a609d46e48c29058e304213acc9705f209d20e9c1d30dea1bc46068253195e402e2fa867e9913021c0fa81ff06560c941748aee8f77100c69345938ffa1eec0ff81f504060c94195860d198a329c2c98cf700be402c36187ef058e3ee41748c6d19121e243e58fb1094e04f40c68443183d402e10181ff0ffa183488a8cc50f22402a88ac2031a3e07d465386f50de2091c1278d1720eb17cc33f461f8b7a187a2c9c2030dea1494198851b0a2606b41d28cdf0b26347c7cf82ef0b6617442e98d091a26346c30fc47d084a0ec22c9c20303ea07fc66f839d074a329c66286f50de60c94378832b035a1b0c2f382c705d2311c2d885b30ba2174c6898d1b0d1e164c68b861f0fdb091c33f461f994e0b1c2f3806703ae1e1c3f690750d99164e127861f0b25311e65382c7065e0c942fa82651a2e093c52d83c70806298468484ad02aa31b40468c469027204c1df8d24a22717742ef8c9ea0933e6c33e8dc9195e412464f511199ee337c1ef8bd2918316e42db8cea8b7f10942df88c108b1443e1148f969b4f08a46d3510d8bd617dc105510b87b210942df8fb300023e7279bc5491e6e128a1b9c56b06e63df433187711979442607e825b191d441e3268686939f048c7bf82f719ad1e160198227139e1d243a585890efa399a3a4c743139e1d243c25105816610da881c05100f53ec62f48fb0a20315047d3849a9a4700546914c87869a321a87fc0b5047d43ee1be90faa1fb067408950fb86960e6a879cd8d0df2363a878c34b20ee0e6a877c5431ffa161a876c3510e0520be2a084ef105d43ae63b9015031143a63ba9015080943861a88bf0a1bb0e1c38a50c98bde0f327f1c63f1fc542fe1a08178a1731c845cd4a37867628da55ac36d15693d4e2ae8f52911f087444749ab8a6226aa85bc34121c142a619680270c5a0c6c120424580d209127b2c16d1ec9420e2649082a12f425c05e4d8b9ae60fbc6c550a19d8e0fc46c750978036044a849c34502f528de1a28a36a113004c00480bc941b15742af8559141942161b38404a10701c41e950818bfa16c210fc21f0c550f768308d7307ba362a83fc34502f141ee1ab8708a0ef0c7c18a82b681db03b40895065835a419251bc349146d3996792820c821b0d5408644ab88d212aa141c2831cc921de0b58876a0e3192c68e503b849e40ea835c33b02f541868308ec107be3b4a832c1b104790f761ee8d7ea0c30fac1fb8eb49fdf173c7f7865ca077178c81d4b278a6214b4593505f8d922cba82ec5330a5e14b44d4505b972e13845c5505786ae43543844de18b323782821c1ad2085414e057802489570a04255504f8b3a16ac32e45b58b2a16d24d7c5310a6614bc4d74e658d5a3ef224ac4951cc929f61a98a7ca09b2c5c51a85d91335410e0d782069d0f0d4c743503f863e0c5415e4a3187061b447c0497186760ce419e897085470a8c51847c98de209fc3e45027a04e2cba81ec5a108e113b627484ed16912ed67838bb5066540c62748b24a05b3a241278eaca04f13845924be185721a446638be0a04313942748b7e94e7004c5394c1d837e307266ec38919b928461b4836714213a160b281011d0a376280dc60b20420c4280cc54b1ef61c1280bc75d0ee9404e13d8fe69def05a4809434f869e3bda5deca071779404e2a98bf49fe70db47f950118ba61ae235fc5d30d7d403e2e881cea013006c14290a099c30e240b486f106ba338234bcefb0d2e14a266ec16b0de23c1c66e4ff9959a138c5694dc784f60db46e3496382ca059c4b14ee582463b9267cc36f19f126de07d89b69fef15d47f44f4984f63d22785cf0b15b1) (ReplayFast.packedGroup 6 0xb745e5805f04ea129c7d083c285bb01a426485e503af0cbc19286f104ca2f6c1278aa10d922a520e9c1d7201a091c1278bcb03a62f6a01bc03705820b747e88bb8806f1bcc37880371e122f2c7408bda895b00ac02d805d0396177c30285b708ae2f7a240c5f9098e1b72163c5b907ee407a015c05d08ae00ac33e87fd039623041fe87f28197107c2e8807b84721972015c1cb07fa017437986ef058e072c24088031fc2076402881cb10063f843fe8f9b1fe237242ef88250582032c1238ce7182a12b47f28c5f00d2074c66a8fb1094e3d5403d802b187512b667386f50de241d4677448191821fca22bc6f30dde0b1e155901083b300bc88141cb83960174100805b17a6329c02881d91a2e3fc43c48fe100f600bc66f41d980ba08040e58ca70dea1bcc37881ad03b20e942fa85b10cea174434541d98402016c67b82c708ae0762163c20100b617cc0ecc1d91a3d09d616084da83b333dc2f48bd300a21bc466f840d005e440c39d8b530cfa3e6c41286c91f61072e02e820100b62f4c1f88cde80bb016c02e820c80c3016c888807a80bb072c02d805d0c2217b43098b4f035a1734256832b064a0ba418e85930d9a0e6c398405d835a173425681d90396017402d86f50de60c9419585b104ea335464f802f058e018424082e90c3e341a240c6f30de21d3a163c6f30de20b1c36e84cb02ae33ca163cc9f00a2341c3a0902284eb09d41ef8481129509d637986f1193617a413a8cef0dba1b7c25384cb058201848068fff0c1109d61638c9a83b307640e5805d00b606b45e985cd09662efc1978325065617b42f582e917c6099413a8bda896712b45e58bbf0dea1bcc37885b109662f8c22b80610e9f132c36e44578bd2017c37986f10dba115c36f411987360462259cbbf058f0c9419586c3058e0ba445d44ad8dea1bcc1d28ef2859317bc10641cb9976016c106805b17860b2465f83df192e0cbc19281ad0b9a072c30886130bd60994667824f14e9072e64b86f5065e1bcc19285b103960994667824f110e186c44941cb8396120630d88f483971bc40e542c98dea1bcc0d683a503b233142e68ef283b3016c300820c80bb0cac19282e700b60cbc28d8521041a017424086110bd617bc13284dd0592334465b8c7b1a5e0b140ec42c9864a0cac17384ad05920cbc1928265193e09d467f42c9865e0c94132874f18ae0b242598afe8e9f0b1c3a781d918e91d3e16384b3160112b6197832504ca0cac1738c9718b632fc66782cb096612b2398c2c70dde1bc432dcaeb161613de38f8b0c890306b4195832505ce016c10685cd00ba1bd437985b1041a0e94195832505ce13dc24085930cb61b365f18d0707be33ba32dc8bb058e0b2c62d4593977e327c1ef8c9a89ef0e94195832505ce0c741eb861b09ee0e6c2c98c57196e0e5416488b08b27164c30fc2c71175164e63d82c5116d13de64b8c5b197e1fbc66844818a3614841d284dd06560c9417386f1116623b447d86c919a232dc1628c7a80c301845e78cf307be336a030c061178e0fa466a406187b60fd45e5405d8de61bc42f686de80b7017402d848100c112b61278a608903017402d81f50dea0cbc19286f101c6038413183ef2016326c5f98c1519ce022c12a43b585f22cd21d9c4c909010bbe5278a9b04da2cd213ac2c703b3093c532406187c60fbc66a405d80b607fc0fa82030de23314653805d19ee017c2f4806103b20b041638d1f04ea17cc68b8ff10f121f2c37084a708820f1213ac6f30de209d437341d983b2329c67b832f064a0cac17482ef0be6099468b824f08822a12177c6f30de21b7413accdf09960f6c68441d999ee329c197832501c2098c60f824d08862972030c20303fe33141ca820303ea329c0ff8cc518da0b14192832f06560b9c0708263183e093418e839b14b1017610181f5194e016c1eb81ff00ba0184127824d1a2e37fc60f406181c2329c6628c6d058a0cac19282e7065e098c03081d38dea1bc4805405d840607d465381ff198a016c1eb86f5065e0c94378832b20b2347c17482c700ba0384131900b00c3307c68b844514b9017610181f5194e093c1268d1704ea307a02dc1ff03ea080c192832b0b2619f402e8cc5194e016c63681d319ee018417784031a3e0ba4623908283a7017410185930cfa07d46538f9b0de2017c2f48731201a3ec47f88743048e0b0427b84a71ff6345a030c05d0406164c33e81ff198a07d4653805b18da1bcc3788061183e093402b874303aa3ee42eb82c10f76347a030c20303ea07fc02e83a50b2619f46628ca70dea0cbc29283310a360c9428981ad04ea099468b85e3049e075c03082c71f3e347a030ccdf1a12144c29085d10ba6346c24d847d0d0a2a2a02dc6f50de2016c1da82c51fe2175c0ea87ed1a2d01762c98f9b0cfa07fc0fa86f5064a1bc4195860d0ffe1f940e982e700ba177c6e483b303b21bcc28d86f10a42316c6038c6900c212b463d861f18c6135402f86e71fe217cc63a461f8dea1494198851b0a2606b41d28f9f0ba2174c62f8c710c3e31e2256cc690a36148436182c7206a135c0eb8c63049e179463a43b39b92177c1d98c5b180e12b463d82c7201a075c631824f080637fc63a44ad8de20bbc631805f0e623ec47f88247094e3fec63a43b38bbe1bd437881d980b60ed47f281d91fe2))) (q (q (ReplayFast.packedGroup 6 0xe941f5826103fa3a3410183c701c2038c6f68db3051a112c3c2426f874a0fac13081fd1d1a080c1e382c70b120e9407080e31bda36cc126822704de399a1f5c3e1051d0ea61d484b087b7170488742c7851e0fb41478261078208141ca82c687830e941f083f91d6d0b1e1d283e11d350a3e13082c7078208141ed8395051e234a1a7c545058b15b42c3428f84c20b1c1e081fd040a0f6c1f58e8f04060f1c1478261058e0f040fe83eb1d1e08141ed802300320b041628e49032e04e2147d00d11761e1c1bb8ef90f5e0d3c1a6835105fa217443f8953051e08a41138c5c87d70f6416343db87b23a72163c261074a0b1c74981fd07b63b4a1f3c0e31b710b1e1d28eb507ce39e413080e3058e109c6dc426fa06609ba1f3c3a51d6a098410183ef1da50f6e1f78eb4878f0e9441543c3844e370a1e0c3e307b23b021dfd06107d20ffc1fa8eb6877315cc29443b787b60f9c6ba43b1869a3cfa172c30521f5098613082e48663153c382432587e63602172c3a505ca35cc1ec8d7e85cb0e941f283f11d690b762a190d884c30fec1d28260858f038c0708db90f0a37da13ac0e31b6909861f683e11ae109461a981bf18363bfa11cc27f06a6426a0f9c0bf0eed075e1d290f883a71d843f08486839716140e4c6f10ade3bea08cc56f0fb5039e24183b8819716542cf865880f71d0c2c7863680df3c641888545034901865a9871d16a101760b881a480b7110c2208c2480b3111460c404f80b2110c28140378de61bbc35b402b8352378a000c02b006e0f5c7f58037000200ac0fb805b17960ff467b4037800200ac0d680370ba601bc66a81ad005600dc2e9806f0002013c67d81f719ee01740f98cbf00b61bd4377840d00c2107c213865d04722fda030c5b9005e3e743df87d908b215ec0ab815119e6129461f404f805607dc00081ad006e174c037805b0dea149437985130c5a10cc2068cd5084a237c59f8faf0d0900de02e802b03e607dc02d81ad006e0184065806f0b66039c02786070ffe1f9403d8cbb0296317a027ccdf18da00bc212804f1015039e03985fd211a17f4039906c81970184316803700ba000401581f719ee204c3ff87e519aa01ee017883880c3018401b805d005607cc03d85d10392071c6658ce31a4a204c3ff87e5058e09440a5847318963f0c638407b80c200dc02e800100561bd437781ad00de340c66a83bf005e12e43ff8bf70fca3e4420f807b19f501be37a86f3074a4202030c001005607dc37a86f3035a33dc68983a50bfa01ba01bc05d000200ac0f981f70dea1bcc0d685d700c200dc67b8d13074a01be2e885b0806f00ac0fb81f3000201742eb805b035a018403786f50de60c7419285db006e17442d883a5197e103408c40379996023c692860d0ffe1f94360814b1a1a00dc638406180c201be65d8cdf19aa176c677814b18be134403740618bae162401784251f3a1f943ff860d198a33dc0398157029634248468c6c80bb000401581f700b61bd429286f30a2606b45e98bcb074a17f42d88bc70b6617442e981c3038e2f5c5ef860d0ffe201c3f28433084a0ec402e8d190c6901763778b670d4218c45114053872a2c4a000c05b00a62f1c01581f700b6014c5e985b900ba17743aa84b90ffe1ff45d787e51f36032c5ed8061221600042e88bd680c317dc37a86f1088619fc1308bb28003177437a86ef1bbe442c0008bd700c22752065c02b03ee016c0298bd30b721d543fe8f9b0ffe1f942ee84b9175e017437a86ef08821f34885800117ae032c4ea40618472039a02ec02b03ee016c0298bd307763e82029c3e5005607dc02e81f3198a014c1dd8cdf005e018439d873f1f361e540e58d170bc211047d94061805607dc03041cb8dea1bc42fb87f90cfd039e20f865c80bb0fac2ee8053005607cc02e908b1975017602e83eb0bba014c37481cb005e039c0e98bab02a2075a01bc4cb006d074e0e982b301ce00bc1f585dd00a61ba40a88ba903af20c43db87ff0ffa1f947cd82c713aa182429a845d091210542b087b483a71bcc377901083970174675815702a2052c66d8c3b18be12647a2406f8de61bc42fd82e50dcd01761f585dd00a600ac0f9805d077e1ff47cd86091f66129c65d86f50de205440a58c3b18be0f0403780e91f8a04fc3a38e6303ce305433f844719cd01761f58053005e3c9c83140378de61bc42fd86dc8057016c02e81cb00562efc64d83f703a6327c50f87ff0fca00ac0e5805b177e326c1fb805d08ae32cc163847310063f8401b41d387ee074c65184571966075c65b87990ffe200c3f28fe1058e11cc01b41d78de61bc424041d3874a0fdc37a85250662146c28981ad03a632dc7cf85d31966375c36041d387ee16e401786f30dde176c51f83b70ffe30cc3f282a9058e3fb423986bf196500de01782511866011c154811701d2426462b402b80b6072c2ef802b00ba12b43fe867d03a60b047cd87ff08ae2f7c2db8037179e09d45e583f917be0b0416e8be30d1e0e945e787e503521bd437985130dde14840d681d70b622f1c24d85d1073a11f45eb87c1171218bc1d841d785820b745f1832f064a17d41328bdb03ae093c1e38a7685bb1bcc3788ca484eb1bc402f83e720023ec48178be2806f072c02d802b00ba177c25687fd0cfa37245d981d31f3600dc5f18fe51772) (ReplayFast.packedGroup 6 0xd444388333004e0124316872901790e661cc88c70b3a06c42d781b306660e6c18286b911a61be44a748d3804205a40078111035a31446498229108122ee4a788bb114d231e01383991e0d230e06c8262918339c41138db091771a8449443998732068c49f808711e2113c48b4399835e06b41cc820690a303ec42848b79e5605fc7c248b38d92213a458c4e30b2522862a082c4908b03f407f884491330bec259489391260f941f88e1a912735041ec8d3e911715143ed864920d1221e17b82f9114121c60b486ef06ba3c1a36ec5a5035e16bc0d982e705da0e0c36e484190e203ec420487f8ade42f243ac55f0ad615a45ba486b919e2176391894e909f09ec7c9484985ea371a288c6390a223cec28685191e320c643154511862a0c8478c85110c5520e63a08f6890631b543fe482785ea3d2238dc66f0e3520960ef8f5c903b0edc6b8481384b631da407c6eb0a6e1e72405c76b0ebe32423f6c7ed0eb9200e10e8fe29003172c79044d78f9a1c5a096c46d025a135a3ffc6d50d9e144a3ecd0c70fb210120e5c2151e5a098c78281cb04751ff62b987128ff30d9c3f9ccd703111fbe1ab87048fdb1da47be47e38ade151438b87cd1e7512e629c81010971114e09284528fb31f843b64231846208dc19947d58ade19ea053c22b014d1f362f98f190c42046a3e5c06d079d1f0622e8559096d0ac62b68f56846b011411a82b121891efe37187c90db91eee3118093083900460088e5c8f6f004453e47b58022415a3d7c01117dd1e660088bb48f0f004480c478580222f723aac01119d91d3e00889768e8700445a247418022240239fc01121451cee0088bac8e0f00445d346c180224272342c0110fa904ce00881328c63004486b45bb8022439a2dbc01121a916c60088f2e8b5300448474245802209122d1c0111f75166e0088fae8af300447bd452180221c1a08dc0110235144e00885b0804b004401243f5869614821f5c3eb1bfa110c76b43eb888211146fb43c78022410c62943a7844e3e921d2c46509de126a137c0fd02ed098619383190569075e00880ab20a5072e00885d1174d0136008804d009107260068fd280b32da43908b1680471a447c0401f802228c44bb4019803210ac2128db48033370c2138ec2802300440cc86c080230044318894304c216142c181c8802300440eb8019003e13bc3428942803f0984360401983ae008c00f81d7003216142c183eb0dde3bec2dd85a31235008e0eb8261003f250c0d28579003d00464a580110b6d007e1fa826e8023252c0e585a90b360e9c13085850b06004477d86ef1236007c06f86870a2610d432e401f83960162008c2610b0a160c0e480230022067c089894b074a006400f873b0b76168c491884f0e7e243c07e83c72056300c61e8c39017a013c5f3473f8e3e247a39dc0230022044c0eb83a5118e212446180fd0e76110461e41c98396222c0e4473b839631346278efa8e630e1471b46e98ade1c4a373c3831e7518161be86048d9b02c411d46c18c62250a35fc64b0d0d187e1a28c8e8c1b0dd4202460986fa1c522dbc5b7128516b6197860c80b70f8c1fe8d7080b3016c0e583a500b233fa2d1c1cb074a21d216ec65d0d0d072e3188943033e075c4a581cb0c62250c16e83c70a8618b401381c907d70fac46941cb8396075e318861e8397234c0e581d707d5144e130858501be00640248efb063a0cbc000823a83af18c44a182610b0616144a580190022007c377902b1df602f402441cb83ae182435f894b0c62250c815866f04c2168c2cd80190b5a144c64086b709f63e0c799890703961b04183880f037e1a04071820a83970984212802703951b0613090050395144e35f894b0c62250c33783a50032007c2a085130392241c06d80e3004e10945e28c1319a6345422188e483af075c4a546098c62250c008801f017a182235fc6311286182630482608d1f045c0c043f786960fda342c8d30e42256231ac1cf041d18c62db894a84df09bc4ae872311b509be390826e8c5f3d2c38b461f8346250a304c56f0de2006402486088c1b000411e46098b0a3bea303c345045605ea302c351073505460a88e028bf70cec88445f7991e03f464a447d870e11f2289c16b0a2517861828c9c8bbb0c6464e45dba1223f2c0d343298cde077c19445b986e243a22dbc91b089e075c47a45b38c9a3f622c9c1272211149617f90fa82bb03ec0ae452197d60e6a289c6f11931140e324831089b7044425144d586b6192c38144d186b63b9a1e3c54f078d12e66ec87e3091112ce842812519ad12b60598434894b02cc08644838a96120632590b288fb19bc13444598c961f5a22bc56902ce11744139084888f1544059818087ff0d740c043f785fe38b21fac6ef02d2154c77d42a185421d4a1d4c0bf030d09860cf82610346234a130c261075215bc16385870a8242f444c895312362174496833d191e1d743b48f7d033221aa1d4c26107d6151481583c70752161c2ab856d10ba05944ac86ed123624e443f8907125a11742ec83f38ece0b421f5c9590e3e254a1d4c02300220ea21e3c3a721850f0629e90e884c309842d1859b074a0f0430e43a987521ee408843c1810e102a130c3a50812098447a42c78a8a3822147c56d09a909be38e88d684c30a3c13083ed0781098614783ed04de)) (q (ReplayFast.packedGroup 6 0x2b645c086a1173921161c38f0e908303641334839907203ec07f89a49073260407e8ab683ab093402b81d48397173c31181b0801f003c0e54803801e225226bc00f09ad1ffe00788408fc7003c42247cd801e200a3dac00f10711e1e00787fe8f0b003c3e64755801e1f8a0ebc00f03ad007e007801e8023003c008474f801e1ed234bc00f0d2d1d0600787868e7f003c3c246c1801e21f235cc00f0ea91a16007874e8c63003c3a045bb801e1cfa2dbc00f110116c600786c08b53003c3424133801e04ca2bcc00f0c61148600785ba8a27003c2db43a5801e16c21cbc00f0b510916007824486e7003c2bc41b3801e148208dc00f023506c60078512804b003c01241afa0521c120d6c3170dfe1a720a1c5470b0d00762b68f28801f003c0d1801d069a419431680270d72050c0d781b1036606b446980e30b5e0e5c103400f803a003c1b98946801f0e9400788ce901b186c87a4143836206b482081428e9b1d34406489d86ae1af2007c19f001d0e06045838090d7150444e43a590d60e9446547d783861f5a457c047094122ae34486210d15229e10680410411228e14290b487b70f6c1148a1c9143146428b8f8518163caa44fc5cb0b921c0244ec4f50b0d04fe0068009027d22560b685a92151072e1bf821504c607ac377835b039616a40b68e3083970d6c377837f042a42a47b081ca8f8338540a28d6887d313843e04231800208c2137c53904dd039e01c80e6876f0fa41db405180a23fc2158c4ef056104b62ba812c8e370e1c38d488b8b963f22197c321065d1eee21887ba8b5b0c742d64887868a3a12440c6ef17e9149e2a4852690fb1bbc77b487182da4022433c5c91fb921660b48c8485470004151485186da309a3a1c35b19150cbe1978742900715cc7b788030ffd21162b987ff0e2d21062b984d786a20df426b4825850e1a7226bc4d71eed1b7e1aa844686e70d6c1b946cd816a2ff235cc1b103661bc41be83328b5f1bbc7da459d870e0cca22cc3590d990e060198bf91f2d0dee17a827b052d0dce3259064852b0d6c22c4021855a0c1a00bc33b0a7a05e2007c6df002e0a541bd859d001e00842d781ad02262f6214ac0170dbe0e341b982951f060e021b9c59d001e00842d786b9022220bc45d837286f70dec1c04659a162161a00bc6df071a0e047c183070dbe003c010882510ba044c32c8016904b16742d7885d0d6d1b7e42c8381129e06644a3887f0a7e06c40d6893510ce225484285b90ed6229c3af822d013a09b477e887c86e70dcc70c4659836606b482845ab88ba12e22d2c30110490e064aa871f129d0dee2a084ef1c11063e3618452803b005c0cf893f0286005c00e88410b3a16bc35c818f060e21c41c185a5119d00760a188cf002e067c00e83a4854f157c7bf401d90fa06bc0d6818f10820a9c00b82ad0aa60604071820b01be065422381430b561674188865907020dea00bc841031e050c00780170042007442888cf10fa21644228301055a0a9c35988b9125203f41368947112a2fc436f80bd1206219c09c80a30246365a422c8cf05e60c1c4408859114e03ec46781b110ce06941b38845126a09b487484b3128e225429e84df12060b4c06f888a90a3050c467887d129e1c8c428893e9107048c88448458b3a16bc42e86bc90832114420887d11031b7c1bd486f8a9e3cd2422c841031e050c43e884510a2253c2a281af036206b43808705062a0d5c183826d128e2254169826501c21a04105485d89de2282428c9470e3e255443f837a908b24fc0d2860b10b921060a188ce8dbf06bc0d8838511851b76070820a8b4b1c844aa43ff8816081420443a590ba24fa1b9c84510a2228a0c7c14310fa410c07081af03620dcc46783a5031e098c1bd43a5a086005c07081b1004204e4169837b84da22521b9d04301c2038c1b9837b119d0e662a983fe870306bc0d8826704c61a0418a806e86f706bc17681b1035a22e417c826d06f622540918263070a219a1b9d04301c2038c0d781b103661b0c1cc82d305ce1b7436c838112aa219c44a8373122d0e662d285af0dbe069c46781ad10ce22e417c812306f738bc1138d9c852b221c44f82fb115d050e0a1830507320df414a81a311a50a560a181ad07320c540d982b5056e1acc007802121f9050e1cc837b10ce0a541cc837d028625341d283970b5616bc7a680e1078d0e961be8379113a25344558377117e0bdc0918021002e0dec09c8397033a0e946e7429582860e641bc884110de0ddc1bc888311021bb40b38123052a1dac690429586ee0de444182f704f60cfc1b087a1052a1e6a420c39906ee210445c8361114e1bb40b3827b1fce21f2420c3990ed60ddc61188b8874b008400781110b3a06bc2d781ad003a09347068e8b10821ae487080bd1cbe089c6d5414390fa050c1cc837d06ee0de41bd8361114e255443388b9112a0cfc376816704f6084c3d8875d033a21642ec890321c2251a0a1c39910fa235c827894f06fa0ddc1bc837b10ce059c45c86eb117616bc2d286df0d3e0d840d780170042229c4aa889504f63f9c3b588c7127e0e940a1893502521b2455a824d1c790e962a483a491af251c1be83790b56169433f868691a724fc463894e8733068c1cc86f111a6231c49f48d387321bbc4a748c78e3a25521ccc00f0362005c0d9801d0732) (q (ReplayFast.packedGroup 6 0x218e2c081d290c33ca41ea806d034d214e7be80c710a51236246876285ff0bfc674485f8a961c1438083170c9e18fc31887b51f7a1a1242dc46b176d16de3788f3b111a0c542db85290c463c62288c6670a211c6e36c871a90af03640d3485586b202c40c048539e7a1122426c5750266064a423c219042e352241fc7870fc61ff41c385f50cf11fae3dd84c4896b050c42d84b512a20d7429bc5370fcf241422689188fbb19ac41847d18ae611941c481331342064c7fb84dd09e237fa25ac1430e4612d23c0c3890db230aa0a1c143128115c606a80d1004914de5f8894889af152c26b44b5833a2342242c66f1ee90e760cb886c83a70e8c1cf84b48287068c0a188d08367052469f41a1989218720a1c537028606cc479819910d2074c2b681a083a724dc3ee87e683431f6c4824143833e12140a181b311de249c27581d2828706640cf839d0ade42f40a1885d034215c427587ea8ae3112c48641a18366239c43188e3110a21343f68c90828706cc2428199028606842b888e709c623aa0d0c537073a0b1c38587810342215a0a1c39d0a6e15bc0a1457189d6139c492451b879a3b444304485873a15bc29b85410b0d0e764ab839d090a14dc28d8868873b0e742a085370ae112160d9848503661f44225871f12391f7627389368fa31c7c47b439d83321f443768369073a1f74432856b02ce0e8c1d0819f10a614f43d9885f0eba052400b47dd833e06cc41f856b0fba13ac426483f89d6218a3eec33b02ca14d437683a307421ecc3ae8c8e873b0e740cf81d2873b1f441ce886510aa15ac0b386ed07460e8429e87b30eba176443c902b0e3e24ba1cec5350fa214dc43487eb073a1c7c4a847d18366121647c844b12410e760b3839d07460e84305869f090a33643ee88470f6514de29b84df126e1f9c3e844b5917e12d23c0c781107d218633586e890af24ec3f3886c8a6f14dc0cf885a8a6f13bc26f853690ab067c42947eb8a6e216a0e9c85703a6249a3f3c56511a63dcc8424755870e1d520d9c1b30fa30664434478183a6219229bc92b03a70e741d1853901fa074c648448d8fa210ba0d9c7810a6e12340d982c70fd51e0624681b3058e0d9c29b848d0a8a06cc3c08405058a24f23c0c537033e218419d848d0a8a06cc3b5875f192224c42c387b9114222b448580fb002d14de0d9848d0a8a161c2b6856b06ea067c3f385370a72215420284e3118914de0d9848d0a8a161c2b685190a6e0dd4439875d0ed21e04202892b179a192449948738366067c24685450b0e146429b8905125621cc5e6864910ad21ce0d9848d0a8a161c0d181bd1256228419d834510e51f9e0d9819f034612342a285870ada14dc2b583750dda059c1d183a10f66142c3ae87730f0206f43f384051192215443d8925067222823f3c6ed02ce0e8c1d0856b0a161dcc3d9875d06ea15142c3856d080a232464888548f03101447f45378366123428dc5450b0e15b42b583750dda067c42d853d10be049449b448d891a06cc46a851b034215042c385170a3215bc29b853f0a76218445b890a8a6f235428d81b3091a06842a085870ade24f409285570dd6217c1b387ea83431bac0b383a3074206843c0892510aa14dc2c8875d0f6615a44884781925615940b383a30742138c40787e683431bac2a381a10b0e155c2b78931127a236429b812506ce217a28dc8d5091a1bac0b383a3074215ac46f81250a36249429b87b30eba16443c0451b91aa237c0918125116a15ac0d9848d02ce15042c38911119e224428d8781833e215228dc51d0a361bac1d183a10a7e0d243d9875d0eea228445288ff0f02176443d48df891a1bac2b5837510be14fc42d848d03421c7c46848d5836615b42c385470a56217424688d50ad2246246ac16712561bac1d183a10f661d742c8885a90bf059c1d183a10a161dcc0c4448d8366059c1d1848d127615b42c3885d0a86151c497890910be03f40d188d5002e1d743b38769123a15a41688f7f0dda22f47c1895a91b715ac387448d891a256c2b781b30346161c46a819f0a82421442f880b125d12362b281b302ce15ec3768375080a1dac3b6875f117e1ccc29588d309c624bc2468587033e217c19d853d11422422462c76d0e66234a3f3c7e711a5211e2b4856b12411fae0d188d8861f0e8c1cf8129096e1fac3b98820836713cc26f839d0746236c3ef89370aca234c3f58773210a0c3c46288df12ae06cc47488470a7203f424348e98aca234c3f5877306ba1d54472c3610809237e2b288d30fd61dcc30648c5861e13cc27a893709be159446987eb0ee6421409288c503663484498430f89e613d446d893709be159446987eb0ee6421418788df125e231429f81a110a5237e0b383a30742203c29c88d50342217a187c56511a61fac3b98167117e0c3c20248db89e6236c2b485651221236e3f384df11a624da46bc3830ea9234e1d1839f024a12da467c3a102ce233c2b483a30dd61e7429d853f0a56203c063839f0b0e145c28c856f1efa1dbc39a84490cc6242c43088b71261233e3b58f7c891b25140d188d48917122c280848c918f330c46387230e422e92463ccc3118e2ce2465c6ad0361231e38e8b3a91870c04839484f8eea311442748bf87420e8c3ce48bb8c7e06c245cc2f705f22ac244ac06d104522062a2870890fb) (ReplayFast.packedGroup 6 0x15f61a285f6896b15f45b2824314ea065c1a8857d13fa160453c8b5b096a290c77c8af318461dac3af861f14b112d65ad82430aba12d426a864b135a1a1c34580fd0bd629f45798c230ed61d7c4e7826f158202745ff4a7d8e16090c1fb907d0cfd29e6121819713fa1ee4560819d135a42dc3ae87691efa2d5a53ac71d16ce15f62be8ee894c34054611457d8afa0674121457d8486065c2be8a5b889a28022bec71d048611345bd89b306a211445a3857d148a17643ae876918463be457c4a59833a26b24d1c19d134528fe7c18b0894632df45008f7f1f062be2501c55b0aba280a511c9eb128d287e3238a7893d7191c30b868a93ab039403a8396934b183c344484da112039233cc26b0cf206fc83e441b909a106a492c9d5163d175632385d4920713244814703868224921b7c36f0e0524464918b9a86870cdc1a148f386ce2442474c35b11d122ce10a82d28b4b0dfc2d240e78b86039a381c12711651b061ae86c08c530d941b389d88ba7037c4a542438486174c5a0844f16ad174e121895b13d6256c1218eeb14fe09b4521857d8c3623ca23fc5110c51090e4ad844d13aa1134121895b0afa16043908eeb14022a145be8f8315f20be4091847f0ff21dac3af870313662fec2e947038676442407d85d9134a2daa314c35712ee144c28787030c8615e43c38bb68487090c3148a1d92b627ae3918b66848718a44ad8059048629fc1368a428c5318a4226895b13ab1c8c5bd4629889a256c314872116f926965229071159118a6226862912b526762e98a848303037c0c0498181f643aa4bbc3570a261c124aec44d163d256e58f844d162d25663b48f7d16f9255e13689d0821b02c40864955842e086420e474384da2942314ca850486174e1368a448487424436786d50e320e240b5835b109a174c3a188bf0e0609ac2a5862920fa2fa414f82428ba721341c48511083613542e987e2909b0e2405680a901be21324a9c2190fc525461ab86b10e05253e07e8aa8929b0d5c289870291e7192c345441b91e608fa10fc41b043d252e39f8398808b073c02380450731010633f8b3c807b010401f8261007925263698f808cf307c433c4905836222fc48249478cce25024a2caa10e3a2a7a4a1c61703610f162f483c492830df43f1493f8e3a2d9a347cb7d0e3a2dea0f8c21903e109ae33d819b04d5136626c84d31faa1194347493d9e321c0c2a590d285470a8c11d493b9002044c74343b98de20ee249cc5c91c1524de2868ffc904b40744124935812e432a499c1bf04c23bfa412c9050cf1100e23588248803100420142c99fd60b22201c4031cc9228e09788a285930b2448448258da62092484c20d1212081a498d04509a524be2ca8dca925b1a24455867e9257143c36d8edd09a524a612085d10475249e52b8a8d020225ea1a1c34306822672492c27b01f63eda491cb3512431c8c5d0491f8ae642f2404c50f101124767ea8f868bab073430a85d490970d4c425491b8f0e1ff248cc6b519e1245e23284d300e23fa2488c36906c627aa3a7c54f0e9d243e34287cc8e3715cc38d490d8a6214cc4ce490b8a6614b44ca49098b9a1872481c4c71205241e0b68bc8920b0864120459d8de208542ce4903934237fc0d34289851242d2480c1230ff123de3138f98917323dc45c8aea91ff066c79d48f7917223da47dc137025e00923b2c1bf0ec923e64f98b1f1efa29b247bc2fb154d23d617c8b0a8d432ac459c86a1164923ce1c4863d0c8e1f8a478c35902d20ccc5f482150cfd1b6e2878fde885b1b6c369842c8d1f143c236868e8d3b11ac34e48ef803611b46a448ed8016045c1cc48eb8ca21af2474c64b1e09239e14285ae91c7286c38e8a1891bf107475848d9a16e2b5246ac7bb0a51234e31881ba91a300540048116919f40845c648c989ea102a462c285004922fe3288641036122f61bf90a6916f19ac2d842df85be1a6468245378a6e2e6245ac71f172d22b63798f60828718c484840078286001a393c1430e4d22a638f8b92914b15a4442489b952a3df45b8489781f603f4565488586da048c436c0fd21d5102620485f9148121a629f87748f7f2c3c3df48658e3a2e5a431d015216d21862b48b6c90a71b0c42847e782462c0229bc71d172912d62a9848084931dac3b6879b0f5609221d1cff31efd0e862a481d71ed50e7e2fc8860873b216c0d8430f8ae60c5418d8f3b21ca1f8a0e9c57308ca152c37787011e321abc18a831b0fc6438c79d41439292074c29b814321c21f9a0e9c8a50286252448c855b0a6e12d4299816503a6199c7bb86090ae61b0c4a886eb10c624da0e9c8850a6e22941be87e30286252448c855b096a14cc0b283a30742160418786eb0a1624dc3b9886503a621a43618f7d0376225a187c949123214dc452830f0cc219bc44d839d0286156c1cf83a110a50c3e4428537114a0df43f1893b0286160448c855b0e321ed4436830f117922964a881430e3a255a442c885123122462e5868a910b050c226844f1292241432288f310f7185434548798c8643b229bc8d10286160429b48738a960dcc3804537828614dc4a4872112ae24643918951096a0e8c226890517e221bc324831906ae1a7c60288a9097224ac5e683730a3219ac79d453782860c5446887230a6e2542432c4b502ca050c29990910d86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb7e1218bc905be24ec33781bb1a1e2a0c16e493b89ca1564297844d1366280456480fb0b72273c52e447d8612090c2bd847d07ee0692469c5110cde42f4469850d0c86227c341483b81f6176451248158a22120432584d50fe30504448863088fb25742978bc9089a26cc5008ac90eea03ec2dc875d0ec21da43ad8777176602fc1798c9d150a0c6423e45dd88fa20542ee42df8a5e0d3416f8c9d05e60e94272844d136628040928ac901f616e44098a86874b282c1d29015113515fe09386c9185d0c26184836f833a2572184c309032e29d2184c57b034a090c184883b12b20dbc506883b139a24ec50d436f8486139441d857b06de1ee41fb84f90fe20154370857f1cb618343648bb90ed50dbe22689b306a214bc53c875d0ed21e9c30689df06de3be44f44959965e2e5c1a88a49141626fc2ec875d0ed2308c77c8b009077178441d486593961c744e6483b909e14dc5e288e30af6231c41d886507ee2562432c71d0c1a1a944e5483b8a5e296438e8375139643a456f453790ca14da184c3090cf3065c4ae45e18af60dde0cb88c6861319e43258311048615ec5e481a509a2152c121857b09f2408441d8a1b0c96090c506852f024a0c2409e8e55084a3922184c12509a2152c325831106b628c41bb83f707360bcc18489bd12fa26341b880ff0fe50c2609285e106120dc48848a8e8bc3049487485e09077296c26a869f09a2152c32583110c1a1dac3b8883b0d0e198467c8bb507ee2efa5dac60d0ed61f7c2978bb513763fd44c54bb58c1a1dac1ba852f21d22ed45674bc9889a2dc25e2c57b14e7067446349b585f203724d0c51111a6190c78c49879a1e437246cc38d15d91efe3df80950442225e53981a6816f002c00480b712951fc61a58ef902791ede44b898701fe26d239fc1bf0e7d167626a851121221c642f9851285bf08541a6837d0de219bc422888d0e2a0b7c2ce473f8de20d4c43b8217070609fc0b58be90e7e0af435686b50f6e18c433589a08e7f043c08386b90ae2069a1d2c8d9137d08761ae82d30cda08743a04105820a1fc41d241e581620c040df8eff04c2085c39f807d03ca41e25e1c5a512f52efe8388bb993222bec5dac7df0ebe1394297845d01fa09bc86f84238846121a5d9c4e51e29174e82f8aea8aff286c02a89e90d92396a14ac26701ae174a121c2950d82090c02c8573217a2d9214ac2950d822d9214ac19d0d820a54121891f16d10a560cb855d04861b045d9857f0b021c744fe89ad16ce2bcc1a882951efe048c79f8a430ed60bcc1a2875f22122ebc3dc8b5a9767090c3608eef13f92ebe4d6877515811b0677482430d82247c53a46c1832e1b025d6c66910e52eae0e2820e9753021c07243a5874a182a5bac3051e7d19b63368cfc95a3294c3908a348aab15545d1484f94a61c7452843a9823a0ea2360c2430af6213c5688b750ae60e1c48f8c6f0e2e244433886730d812e9e3a08b998cda26925bac84f14e92d163908a5883df07bc1334b3f842a116259ec2f913d1042e1bf816906b208540588f05125222b42d885a917d904160858105161f034c06b80249613077c462ce0505a5230e2a98311019625da0f6c0d301ae23120f5c6ef02d20d741bf827f0666086c67a81ed03d6144c39f88c295ef02c447443a5874a1abc35480d703d616a41334ad1909e2bb2565c5d9149d2ade2bd8ab5966a42e45d14aa98c3638aa53aca590e422572427c19d14b6213c22689b2909f213c1218eeb0abe247c53a8aa9052a24ee1a88ef912752aa648f8ba494eb157c53a82951dde113452285d90eba1da453ecf7f15f129e63ba85d914550a561a88f3f052a192c100868a94eb11345bd4a31801e037c474484f9dd6090c48f86f70cf3113434745558e3a2e82121c24314fe090c2268a84896b14bc29989ac8487090c0ce8555096a14bc53c905c8aab12d4121819d135d135e3759012896b090c2aa84d7096a21e45b244b5896a2da426bc4d70486213c4d144d7848628c42aa87ff0aa6213c22689b1048628c4226855f109e15547c184d7149e17643ae87691efe2bda26bc57306fa1c5c36a86cf1eee135c1a888bf0cf243b2518c84f096a2e8a427c5550486213c43cc5731eee251c321889110f124ee586893b14a526161a88ef8909f12d452c45e195a203f43f945558aaa12d41218b690ae60df40ce8f830e2e065c36189ad15e627f41b58123109e26145604555848615542f089a3832e284a2f0c243096a15545d1857306fa1c5c3618f830bc226161a58c6a8bc3157c58383a315b915561218555032e296a2eac0810415155612184b50aaa29d42ea819d069617844acc55f161a273449dc6a51efd175653a89590abe15cc1be819d0e2e1b0c2ea876b0ebe17644c883a3089a26122eac55f030628c22aac243096a29d453e89a30baa06742bd855515521bc42b9837d1eee251c38b8647039a287c0568f710d16241c49d4aa98abe27345868f7f0ed61d7c5d28591171517560ce85d493470d2c2f08a528bab2aa44e685731eee251c2ea8451089a268a554c55f030629642b98f77128e191c0e686b5143e3a1c04e80f302ee1d743b48a319efa28c253eca7512b2157c2b9837d0e2e288c3618a2f074628aa511c57314463dda53acf8307ee25660ce89cd12b22b8252cc44d16f925663ba89590eb9) (ReplayFast.packedGroup 6 0xcfc3d090ab0f35078e4e285d916c501165268ad9173604141838195008a0a6430583110d5e1aa431c81b10c22078a14cca8f0c161a7c5cf8b33141e2e0458180ff184636541bd4045808a2ab41368a54808b2e6c0828307008a182c18886af0d5218e40d88611168a39ec6188688808b2e6c022810517a20c1c305831121a632e430d86810a9a13fc7368ead044e36bc0bf80df1c2a379c07f8253151104164c28104843b144448087dc820b0414599418186ea0a62082c10517362d640ef821d0dda060406c88410cda0b4c09a866906323d4c5268bf10e822b644e18b7316be2e3423a8b8085331da441b89151a4202fc08e90cd18022bb210ec9a916b1060608281a482372eb4343410596b23c2c5cd88d3032a28444d481050a06293456c83390dda0d742a9837f03be283c5b98b5f1702059c2b5841501fe14d43058311064e1a7c83e90d30c5a1dac2bc811b0f421f3c3ce828705e20a6408e8227085e1fca082c35d0aa604140c0821c935326a45cd43278316062405f811d064d2ee60eb8436976b18e43a04b5996662a641368a4c921f0bdc581488f8c3e17645ac485f833a270a3e6c7cd10be18fc32786a90d0a1ed242dc4e716991e161ab8cdc8e0f0d5c3c28f190e0e3d723e6c88f10be21cc35786730f691d3e3a7863f0c9e243c3c386ab10b51d3e2a7907b111e1d3c35886730f9921862b28860975f2c0c4108b8c974f18fc327863084b30ccc12c82f08527059419c80fb05252d56271910895fb101457e4b45860e01141074b098f0a1c5a57ecafd17aa2db2576c37f161101161ae8553214a01122cec59d12a22772562cb03104e2e0255ec7ed15e91fc6268854b0516135483e864b0fe12aee23c8b9e951f0d7430590d30a2206ec85e850d023526a64698b9e8fbb144443983730c862a3c2bc447f8fba11fa4a8c5111352050436b8950852714f405190930ec21e8c39b82f504f639841494aa38f0e216a547c6311bb52a1e2b090c094f70c0415b419b9e761c5c82385f303361b8c26090e48d0717b4341447582ca05f41f9c45d07e510be23a842e893f150424f4a79872e08fa53ac3830a463cec2dd86d10dae199c4a1868a94b7199c3184a3d8c62148a518c6ab0af124fe49f83cc864f19b41bf81df219a0b4c33483270632046c1784a1d913e1a2a4f1c7ed0bb1268629e906a84bf08540f0825f1eca0e5a4c1c7bb01c91c261ad86510b961c223ebc35b0ca21f5a473c21506fe239a40ec3dd077e207249fc5f50c06099c06b83ce8e7710442f7840a8a5f002406d42e185c21cea23ec1f3000612bc288855308fa25dc285c66b127511f6184800303e612bc23e8ce104862d744de852e88fb0c443218bfb0aa614441ae81690de20e0c4d489a108f912be1848a1d05b306740f9c30916ca0c244d680030612090c4f187190cd607cc16c84af06ae0882257c53316ba13945798127134a2b0216cc1f30486278c0019091073e1b0c38c86670cd614cc0b283090af6260c3688b5d175e16742bc855909ca1d743b388730fa613e408a893f1c42389425782d916b512be621811d095e069c28580df087e366c1158a3c83e707cc506c3091439278e0f98aec935f13942eec12504b5088684882210dc507ce1848b65061226b400181f30c0a26141828533000618141798243032e0c244ae85dd09ca26f412d8ac08bbb27e453d8b55157a3e547be41f3832e07cc172800283e7090c1848b5d0bba07ca4d2c2f704b517764d789ad13fa0db44d241f384860c2400181f316b9096e12d877483e727f457989ad135e2b045d785b916ca1d7453f876903e617724dec127024a278a4d4c51112ee24062ca89009307144438c90910cd6254636886310af225424bec93f130603fc4d4493f81f603f455d49018cd61ed22eec66f0bb9000e0018309033a01623b9c97d0eb9000e0018309032e0162001c003120112d618c82d28007090c5068309096a24fc4d689fd137a1ee45b4812502ca1394376860d0ed61db43b98b5b0ebe1f7c399845d01fa09bc1f4861f0a16121c21f8002937b2da41ba89a5a1d22b0249fc93f16d124061218b5d06130c2477548d9824e30ba228c0fd05f22402184c24305be0c244de88d90c16144451885130cd6114422689a5168d28c65e484e50ab20d746708bfb0a2211442268b4714022b245228367024a0bec3f980ff04da2dac5d38a84933b2c043b488d3113523664de830905be236423c859d089a2672512c26d150927860219096937b2d1416f430985be0e34184498da02a42120aec2fb02b925f63e98c2e91db07247e148978af60674488483b8f72291a33cc863054d0b7e16f8eea84b703ec12d42df8cf20b7a2cec7190cd6199c848864b09aa1674439869111221af2110c7190cce11e4848838902d61bc4348869909aa08841994497892e044a110c2211472225a1b7c34d19390b7e1b782de8a5f04f4272857b06ba14440ce88b9060e390c27c84fd0e8219ac4d2447d8f6a19ac43887410af222b46d488ed04410c26226892485bf0c242bd82df05ca069216fc47d061215ec16f81a4874b049c09289e085bf090c16f860512ba0e94272855905e614bc2268a01136604944be836d1efe43a43f9876b01fa1d7c5628483107525f655185b914b925761a889598a2242f433781bb0a1a046c49dc6110d11)) (q (ReplayFast.packedGroup 6 0x43844ec855f12f614cc54f8a650692048c153836d21d61dac07980fd0ebe1fdc546822d0413027421b8f4f1e6d072e54d847d181e04d63028a6c8257065c095824b156104ce570871d15bd04c610488a7201d04ae22c824b032a07cc095859d032a04b62d981f2825706540f981970af604b40998131032a07cc09a812b03ae0e1209ac135032e120c2bd84f9124a1c6484886670cd618c42278b130c2a2902096c19503e6065c2bd812d02671e14488412d80d606540f981970aee1bc40b58135124a2bac38c90910cce19ac0e58549025a18bc54186e30d2e1a4409982af054a041c08786631882081a0e5d0910d861c64333855b032a065c0f983892062072c3f18b250a3a2cbc22e87388397065c322844f10f62c4a099c51f1f1d04b62bb83890de205ac672812d0832105c27889030266003400480af021e2ee479b86450d5a072c3c38c490cd617fa099c1330cc519b63b98c8e8cc7069c2b8c4ab0ae118be2f9838902d61efa28ecb25167216444cd44598bc20d5c0cb8459000511d61ab81bd17e2293a125c24b0a3a1c8c23a83091585147628e824b0c5e2b74325d0910a9e21bc1bd86490d22287435e462f8496120228ec24b0e422b82098c0d50261092e125819503e5092e28e862f0c961e14125464b8c5e04d4302462f8e422a82302c723153d167605a835321221c642f988248b3706fc3664593a20e3b8c34582190bd619fa28ec19503e614741c6857f86ae116228ec51d124114be1c689108a3b14542d984ae8a2b1c8c3a145138c8a1a2a095c12b0955120e1808780825b15dc378816b19ca106420b846512321e1c3e88917025a043c1d044818e462b7a23ac1f319c2000a22cccdd17e22ada22ac5330a5a26ea21cc7231395092e3918a9c8177193405d418582ce048c1248185049a092c3d4442f8ad61bb41b88213067e17643ae8769106e1ec4690891504f2047417586c304a61c3a1cbc479118d0e1684883278dae1b44168c521086d09961978264853309ec3768c2305321daa14ac2111b15088618b845484230fb41fc83fb1ae9020e0348f5b005101fe005852e808b020c03f8024801f01140de800e83d3216c5c640218b823eaa007c045001e06fc010816b06b631f45cd864b09aa30245ff84390d562fa40d8861101c644343444021801e0084022835b037e0c141cd90f1190e0c843558eff117e038c639907882070c844a940b78be606c2010c045001e08440d281bf01620e6405b83110c16040c22c86410042144c2d1807d03d241e2108c00f07ee069400781e50089010628a851d16122232007c041032e2b64007890f008208441bc8045042a06744e18b0304f62d7c507853d1dca405a007c211008a003c06b80d31006239c012821506b60e5c0e0823a842301041108b9b15b2011414a890f1532217c6508045032e2e7c37684810a56192c1ad82d104f60842168c52b13ca2af43ba4295890214341ad864b127a1354511837d0c5d0886022804106b608845cd864b0906135449e907d0cfe1afa12fc009022108860228041102a2e6a020c04500822e6c57b81a511d208541ad873101b20e14334826304be1f5c2cd421181f60d040b28dd502f206d43ae8211047901065998ad9008201145cd8bfb09aa134434f854b158a270a0f5cbe5119d0256043820c80832e6c04a81eb15b22a6438580450c960d6c26a84d1127a270c2a580fb022a41f40208b730cfe13fc2a686631c4d07ae0f58b9b008a08842ce8ada84432e6c5cf87f1008907ae5cd8e35012b2fec022cb9b008a0d5c5f880951499078e2b1857e823721d47bf4095808a02543dc819707ee06740f18a0f02362c0a0f1c0451736078c23f8b9e83c7011404a819d07ee065c3dc8a0f1386223c80a8bae812b0254599413592a2088204ac1e3008a2e6c19c87b903d602545e88b81032a270c44780fd0eba1d8413687d30eb62a6406c8385026a32a408e910902b2137c2a680771e2d04d65818d2b171a158c46c409583d6078c022835717361bbc0ca887716be270c2ec8295026a036451c80950c721a1a14ac767008a1ee45c081650dda2e342b1845d05a22dca0f5c04503c62e6c0f58b9f04430d5c38c847f0cd608820f5c045173625445cf41e3966601145cd81e303d60a5458187b9064d046e08d89c2852b2d0c3dc8a0f173e11fc4e18afd202a223a0f5c26d008a2e6c54c860b0d621aac2d48311127615e20f1c1a504da01145cd860b0d621aac54c837f03d616a40f1829486f719242888bf110e60c5433586830e290a4e2a587010d0e1abc35485a883c7034c86d4045808a293208dca61111d041680a8d20808b0a4c5cd804521c20d440cb8105033a046c2a587050d3e0dec0f1898913ba2afc3538ada83c7078c4e187030f3e1e943b48737184617644fd41e3938a078c789870286f7152c859863906a21c14285837282370674870819702362e7c193c9c3111e1d743b48c23141d046e0ce8115032e258c870860512ba0bcc43c89c3140e04f41a2888f02361cdc13d8a99136e084c1b58c2d06250a4e0828b02808b29340228ad882372b345698ff90b2501165998327008a04145cd830706f62c0c1b1842f01b2270c23a86ed05262d7c324866d023511d655d842f84da2a621bdc2fb022a26dc61b8b0306c609ec4e1888717010c9e02281a48533) (ReplayFast.packedGroup 6 0x2aba19fceeb04d70644281847c8323225c2bd8a73008206740c880b3032a04d401d85b30a2a16741b884050ed61f7c09284a7156228d4109833f04d63e1428c84ad07060c9c38b44ad956216740b3813d15d622e4183827b18b109ae55886a1164e3fd4592425996261c8c5a84191833a2832020c4a7032a164c256835d0b32064412c81bd088e01045098c8d01e6226456e42598b323baa0c8c593095a1664188860b0b9e0d741c386f1032a06740b484a70af609ac0de84470c7e010450984e51ece04942db87cd0c621ed435e88d10e2e1a540c882588b6f04f445c83071c8509ae2cc826b16c916661ae8958895b06744918593217a143428c84ad08f9164e0ce857b118e000c0ce857b0a062ad21c2c385139915fe63786710fc515762ad855d16f90e5e1cb8910887310e44cd4551894e174a006c0090019153629c8c828a6f191443d4531981e192a0f5d02103d514b62cc8aa289db13b42a643dd86ce0f72062c0ad018914762af88608a13167c480416d82da239a274c1cb14a900ee145803a81830a2c0604309883e0c22124c36b04911386286892a874305b4477400d801a0e82244c5b70e2506be37981ae87870f0c1158da687870f0c7414475964a0eac589445f8c662cda21fc4e117050fa61f88d8687bb0dd41b88a6e877f2a7c7be8b7a876f0e0c17843ad8bf2419a1ccc32f0c550e163648990864b19bc34342df8abe280a16cc2ab115d0a8e51b817883df14c429989ca812307bc0488353051600ec10a857b043606f47718910843711f477541ef81220a2c01d837919d207bc257885903e507be1a9821506f233a405a90a905450246020847d012215440208c0f051600ec2bd819d118e42f428c84ac808307bc25781ef051600ec1ab8003043609fc1c3804119ea230c0f9421b83de000c121828b007607cc461901b130d07be145803b0af607bc0d5891083df0a2c01d83570e52153c31f8977043602440ce80b3156e252c33980d703dd02462bd8091051600ec0d581a48437086c06984190156026a161ceed0ce90abe1ee881d077e0edc192429d9e82419a12bc0811755092e07184348123024423e828b0076024423c8c0f0bc10246145803b035602420f1c6130c3206c20d5c34b16e902462bd8091122105467ed81dc818b08541a9896a812306542bf81f280c305446a8403b84ae0fdc06081cb0256095c1578371080a1dac3af812509ca129c09e803b095e0b94370822f0122067443284ab094e15ec06284fd00c2396c22786c916f9031629985550b66213c1a2909302f202740798f85086e3cdc20c84170c8a1ab402281b101ca183c06d806d081902461b884050eda1ccc3b5812502ce13942ac84a70af613e40628c670a5a11741f481e30f3a10fc5be403b825603040e58257055e1ee412580910006107c06084e50396067401d4091894e15ec3dc84f9027a0abc16c86ef0696153c39481bd1e0218fc1be84e5024a31941b884050eda1d6c1a58c9d05e60a740af833300ee02440d542af855e0b0c8708a1285870c244fe427d849a38e212bc2570182072c09582c30af6069413e847d09ca1b7c079839509650b0e161838508f90b0e13e837108fa0b0c5928125080a1db4399876b02ce156422e83e9101e10fc58f42c3981e2ce213ec60508f9095e4918257037a3baa12bc923156e04ac2bd81a506ae03040e5812b02d2154c509860b06221ac4355825707061f24048862507321ed4156870684af129c3dc860b06ae04f41b88eeb088e02cc07982b3094e15ec27c90210ab204943f98d9f1c660e541138a34835728e407240c18356030412b824b05ca14da135c41f05bd06ae5c780c18182107c36040c184ae0b0c0ce81cb01820fdc17281aa845f2c3438e8b0a8357090c870859303562194427862f0a660d143b5875f02f203cc6858061089e1a3a0d5c24321c22194427862f0ed61d7c30f80c597121c745c540c18396090c0ce834b04d6031406084e91705031601d80c18f72155201dc3710abe059c1a58555138e153c23a90b30e0a14cc10983450c5a1a7c5c180fd0c3e00ec3ae87610ed21f847be818b03123dfc24584890182031408f83ad0a12117c3d8827d1226001a01dc34504260dc40b380fd0c3e1d743b187610ed21e343f0818b03123dfc24584890182031408f850908be1ec4395827d03561f0c003803b006a08ba135c243033a0df42b98f83215e1c5c13586d5082e1884317876b0ebe271c299851d17063d7c04e80b52126293a317c55f1efa29f228ec61f04de293c04e88248587095c095824314264384157c2e511c5095e12b8309055e095c5ae42af8486095e12b82af05861c8c6078b9485872cbc12bc62f055e072c12b8c0f0af6231c28e8515181e24947be876b0ebe0b0a28ec3531dc602d450f81028587303c4cd890d146e05e4079851d1a16113c5894257981e15ec46385b31f061294492851515d628d48188f7d0ede1e3c3b880c704260d5460783710abe059c227844701e62ce4375834706262c4c09187f30586095c30d8cc08b270d4c32685928c5f0abc0958605981e16764f98723143113c6298853312cd0e162bd8384890719fc2f5868a88b33df43b5875f0c0d0e1625281a4855f2e3c121857b12220a960de82ee8397072c52b424ba1c20b620e5c12b03962a6c1fb819d03e6))) (q (q (ReplayFast.packedGroup 6 0x65c16f88e3054e08bc77c830303be0c5c18c82e70752098a0dac03b0082067443290b70eba1da44a2819711c63df434741ad8dda1bac5d2403b808200ec0cdd0af0486251c060c6170a2500ee020819d007626fc85b875d0ed203042ad819b1602065c18180b30652226a0cdcf7f032e282a099c13321c2090c0c5c03b15a905ae2aa8f83020104d601d8b00825b00ec4df410180762e3a060c03b16e102ce01d8a0a808b038401840418af6010455a88c7008a1c8410d8c0f037a140c5f8886f15c22b444e683190d3e157417d90b701f61d743b087690f461c0c14b826d161a0c3455082d3017e03640c58a1a808b15ec02088c7156a256c607850310de2ac44cd869f216e1d843d187030166011457540b3808215ec55a88c70842256a022c0410af62ad4463895b0a06266c6078ab100762cbc58f886f0d3e153c3248b25022a40c483e844f114612e4589845b126e10cc21b8419015e075c02288fb0792137420686150859010601d857b008224445c781010166030456e40b3816601042bd8911020206f4527833900762e3c7c18b0706c615cc145827b05ea04d44e381650a660c1c0f790b71baa0e1c39b8229044a1c5c189812d199104d602080b300762e3c7c18b0705ea09ec2bd8911020206f45278339032a0d743058a13088e1a7c2af8fc11efd02ce2bd8041122200ec59680b302022ac4060c74f018102ce01d8041165a3e0c05981351426157c575899b10c63dfa09ac0b30af6010448881010a9e0a2c01d8b2d1f0615cc0b5909107120c1c45c812d03a6045481882491c2a066c2658856825b193c31f8786816704042bd804112220a2c01d8b2d1f0615cc0ca835d062202cc50984470c9e18fc2af80f3107e1e1c26c84df095904067758041807601043918101025a11f460781bd15aa28ac48f826d039504b6135812d17290406020803b0202144423e837b17e221bc29881bd0a06192422a83150d3e10dc04e81f316fe282c52489bf2126209c4ce875c8203010401d8723172a247c09a84af0b661d0a020c03b020206b4020847f156101065558c0f0081040601d81b50a222cbc0808bf110de192418a81f391221f8a0dac28b00762cbc48f8f83026a2bac13d836b12b607cc48683430872059445c8dd5216e06d439b86cd146a084c18986eb167107ce4ad803b165e3e0c5758573032a16742af83a30d861c5c18a84470b0203cc4e741ad84d62cbc096c91f01810406121804080b31fb4647404186122c5201dc57b0082016401d8101156a271c2aa83790a660d441cd819705e6024450989af15b90406080805901222b72080c03b0202065c1c3812d0076016402081f3142642dc3ae87691df2077c3bb83191d3104b602c8041138d040601d8059008215ec4888eeb138e04b458387cd16ee15ec4888387087e11345b2854f170616ac34f87010e0a193c5d38f690e2e1a1428b81ac8077040401d80590082271c54d8add0a6616e44d141f3960e271c096c53302590406080805903df0a94775412d89ca1452095c46921c9040649180598082016408090e103e504060808059008204ac1a682151dc607ca095c10100b20104272812b10ca14cc04881330eea03ec28a875d0ec208bc3b4875b032e238c3bb8bb3017e0bcc25a8f3e825707cc23c81bb0cde1b0c3448687012217b429086d10256262c4ef8091154e0824153412b8ab204ac1d18af9089e186c5774101808204b402c803b008207cc870819706e2016401d84d7024a01040f990e109ca04042ac81ef09aa25ec3ba80fb04b61d743b082f30ed21d6c0c3815b150a02fc03b844f01ca29dc05785370c3618d226ac059008207cc87081ef094e16e44d9844f09aa269a26bc0590202065c500844f094e27dc26ac303073f021c30d840d0ff60832080c059008200ec0f990e102020e7c1b8c98b0396277c1b8840504131dac3fb875f0a6628ac56f834520fe187c84980f304122b3a1cfc12b024a13940f7839f12f62694532439f83de059c1b885b9080a26444e5896f09ae1daa095c4e509e2259428a89e88203065c02cc041073e016460781f280b30e7c095804102021c8402c854b09a22b440f9864904da0a4c5504059820201040958721139a2b841cf84a71716416c2d5869f10de1c8452c805882030e7c020810103e610862a586490e0210845898eed06e6183c34544818492253a210c44f163d05f62a88b3a82030e7c02084a70202153c32487010d3e409c592899b08ba05f2080c39f025601042539027164a11744cd810115a2135434f817d89722ac2080c0410256266c0b28b2508ba129c81380591216156459d86ed156204040be875d0ec21ecc3f08420873f15ec09588c6849303ec07f8994825320840948167066e0bd413d824884d7120455842598a421a1a095c12b00822d2a095c041025615ec0f98531034904ae1358723008210e42ce81ef09ca07cc23c87190256199c4928515089e0964585426b80820e7c13581f2873f01041cf853309ca16740f984790e3204ac33389250a2a113c575825984b214dc0a14515824e26921cfc95f03e614c421c433f95f23df4532426b8a6227ca0c8c39f212101060ce826b0af62ad40c88ce1008200ec13583110c160d742a984a70af60cfc059844714263d9c27281250b6e0e0c5d387170a3210d2256cb07139e) (ReplayFast.packedGroup 6 0x1a14132409181223df2181c20f212a081a17fc515137a2bc2169c30303be15d417f837907360ec418b8319032e162c16990a707aa03842f9820d040e17340e781c91292132c2d4840b121112a600784a88af715140074575860615d2298c19d061907860f080d70a6115d61bf839b062e077c174453186fe2312240c6ef0a610926240824912fd0cae56e80fb0655157e0298b128abb18444a1415782ae393c751814b1afd055e0ab8e41029a359a0abc14f02ae353a0d7c7051e3206bc475455b89fe13b4757434d81fa0d322acc64f117508e618082388aab05ac0cf899a8aa72e5442e8b888aa321745b7454f824a2cba29bc1bd031514ce31882e88a631bc40c544cf818e25d202dc4cf07de016a297c125132d145e75084271b6114564de812313f113a64cd84e5165d04b60968a14899f133c1f883d91b01133e6ba83e51d6d12b6332906f0dd1040608081b0890b0cb4423441b875e26621e3c80b210908662b78321042a086447f9002875f0e8c007852e8747067c4e3439d8dda42143b687330eb61dac3ef81250aca11742718457185e14d424384b702b61b1c1d583af1f450cae56e80ff13710bd617a827b110d0b862a287ee858703cc40942a389c60a8a154c56907450a9e2b5837518c20622151c2fb01fe12ca14dc69f1761018614d806102ae055469d429b9a96390c0a98e00846f3ce416141e5824a049c4f340018656000415a41c7846e0d8c06384e8838b068c0e282f7087d07161798c9d0696068c09a4169895a0bcc0b582fb026a0a9c00784a90dd605a41a981bf03ca3774366830d118e03cc23e89ab090a05947c18095082a1d741bd8a870ed24214216873f033505a600788c705e612b40b582fb026a0a9c19781690336424438c8a5b0c2e071c1078fcb01c2069a0b4c16b095a0bcc17d8135054e38d40b5827f02d204241aa81d302b2064e13681b482b309fc33781df0b16169438d82e104ce091466340d181a2424206ac1c70739034638c83890aea03440c984cf099604740cb84ad032a003c337866700d61e1c06a83070c2e071c20d820b00ee021c34585cf038a126c250852b01e605643ac875f05460c320e2c077023a003c276815f0eb21d7c06cc4a9061a164421640d58cce1e1c337861710ce1a2a068c0e101aa424436780d10e32199c1e340d5a1220e242ba80d901aa1fd4070820d01a30364035818d032e038406880d5060e1454105829b0552071485a80248a2b185c3c386670e31121663b84848a271d743b484f08a2315a40c44485802e1212278c1b51efa0252153c00f12210a5614a8f7d054d13561f884d489cb1594092886c8007000c4eb44d9800626da0f4c00303d1003e001800e89af000c43e44d5800616fa25cc003177912d60018b04895f000c79144ad80062f42066c003019912a60018b9c890b000c5b0447d80062d7a23cc0030e4911560018a62889f000c552444d80062b9a21fc003160510e60018b20885b000c5c0442180062db21d4c00316550dee0018b8c86e3000c4f24363800627721aec00313dd0d660018a2886a3000c55f434d80062b321a1c00315a50d060018aac865f000c526432980062622186c00313850c260018af4854f000c58d429d80062a4214ac00314d109ae0018b9a846f000c563409580062dca042c0031699008e4b490851381007e45980d9046e021c00f81df1eea0a9c0118237010a09ac1ac834d042a3bfc459837f052a080458781a5081a0a74451885d022902160e080850529007e11b81df003e07040428206803f0dfc0ef82a71eea008c135831705d23f1c11b88b3012a24e400f80d311f6368204ac1df012908de1538f75004608dc2f589390c3908de15380231eea09ac45981df061208dc36e4309854e08fc0e180231eea09ac1ac834d116603640d2818b0ce228f2173c5830a510a5614a823e83b30a944cd40e78e3e2732011c1df06fe0a9c85482151eea0b7c2d488ad004608dc340820b01c222ca011c8b301a6008a029cb510e3e2d4a011c2a7047e07041bf90a9042a3dd416f85a9115a0d34254821b090a0a1c47886691dfe22cc47b81df0446091c34582010c36080c7c0802312923f1c6ff86b90022069402985850b061a5a029c4a104e21e4c3cb87e51fc2014c44987b709ce428400c86a101ce0e5474e40539072014c69e8e1103b2383216fc6471f510a9e06f88b2854b273414bc71f13950a563c585c9041509ae10a86551e0909a60058009018a036a121c5a9065e09a2117c7710ad632f2112c5c90f15086e37986f5036108460928b5484130e1c80141f3862a39d20f7c8c1045208ac6d141d38006003c46341cb852a08441fe83f11d8106d60018a988337000c507418b97422cd438f8ba282d7000c599413580062b62099c71f171504b638f8a1682030dcc6ed40b392f209b44b64091a02a21a2020c69f18b900ee031813a8007024401d8add00760104059855500060d440ce854f1df2271c3828b07068242dc07d869f04f60bdc69640b38082040405987ff0a9e090a059c0410202065c1a88ef9033a02cc096867902690406020837d033a00ec080816b138e15cc58390b70e2e1d7436187a710a2268a01dc041012200ec099803b008202440cd818a8077010401d81b521c2000a0dac03b0082067443290b70eba1da40da804106f2)) (q (ReplayFast.packedGroup 6 0x18d459a8ba314260e745c7406d88362d945c186350a7a034c2f0402d81fa2c92008c00f0af60044036802d01ad02b603087c10292053469e402d8af6004403680ef001e072c2398199033e0d6c11186f701b60314076820103f6104402990c9105600b4234849313aa0fa431585c502220a2c0dc877b10321632016c06d0af6004424d86b30396003c07682010332067c1ad802d01ca070440d8631022100b62bd801100da126c007819f06b602b40758f1900da1acc00881cb0af6003c81580ed01de104406290c900a600b40cc81bd033e08cc0d185af16ca2b7420d8361089614f42a890e913fd03be35488fc81db003c00880db01da0314036857b03961c240cf902b06b603bc07885a70b3e187448290d1015a374a078c1cb01e2126c354837303c617bc0ab805281e3119c3c181e3060503be007902b0af6347435981bf0ea6190424d83030d36083a076c06d001e15ec008902b05e6184c2f28d1d0d66126c23388bf012e41e206dc0c500da003c0cc819f06b6072409e86bb0d6609fc0df8a7a81af160424e406d8af600440e58709001e067c815806d0bde187406290d10ff6348c06b835b037e41e420886ab1501035e062857b001e40ac0de819f0c260d6c382869f16ca0cac5c185e10a6a034e3b087e1218e2e3a062c011015315ec162800e80db0d6c2bd87050022072c2bd8709001e40ac205861d012e014c0cf90d320f20ab418286351125004600780110af60d6c78c80e50e0a18b401385830dde1eec24a85290ca23e3435e8641036203bc03680978bfa17c402d406d962203c42f784fb120e2752008c01101b6025c03680d71006034c10a81bd0af60d6c05680c512523c1432088df0e090046008809700da035c40180d3001e068c10a8397004a05b40768307117202a409e84f3099206be2078052815315ec1ad80df12521c140548f6d0d7903b603680d701a6009406d809710060d6c10a81bd0af61bbc3cc825d01da0e8420e84fb0a5211bc078c1e3162103b6036821506b61904139401181b6025c03680d71006034c10a8397037a003c0cf857b06b61bbc08a82690f5e009400880ed0a521074311888101e208f206dc583001d02a61ad831f050206ba04bc06d01ae034c00781bd205615ec27784f5127e016c384861d0b3e10742c188030af60d6c37780a880db003c03684ef09ea1f2c2bd800f00da0d6c14f880303321bbc06d80970b0602a214fc57b00b61c24007806d09ea40ac30e859f037a0d6c3778013083a037c2c190a901531254382406d8af60d6c38284d905ce02a406d806d0c6201fc2bd80a9001e06f40cf902b06b61bbc06f8583022642a478c8641083a14a47c6847109e6014c4498b65042f085c07e8b82842f112c4d840a98af60d6c0b780a9042e08ec2d78705053e06ba173c00f0af60d6c190832305ce02a404b89290b061c147c68eff0d790b9e26c863100fe003c06d806d034606f4191805b0c4a0b9c1c546258af61c24007835b0dde15bc78c86411086107438985290f0e42b2173c62506460b9c007819f022608e231acb8301fa106a173c00f0af6016c38481bd0dde1af483e8693083a0b9a318c01b002a036a078c51f083a03c4159907c8c5f35b470b81531d55083e0f1820e8c5702b431541c1838218ae40d807e8c4b15ec1ad87048c27068c007441186b608040f186411841072e0e5841100a5183e07e8b288c170cac28a43c193ea2cc45598b1907ba0f02302c9f1024a2cb22fcc147029e052c6a145e595ba0bec59a45e196ca106c00b8b34891b11a425141778a7a12340bb455f8622157a1dec3bd00a5174e07d836d024616fe43a90ea8b6f03ec07e8a26859b1914290821b059916ae2d58da5045236f22d5c227045639f22cecd5b044e34ca1f4c3e907b20f946bd43e987d23af2282c77501f6325227fc4ed09fe197c08a84d7065238a2207d0cf1aca0f9474d42af881e0abc02943978332003c0cb8396897b145c2128dac80b7103402d805287570eac02944bb897a141425d459984f60d9c17d83370309055e0ab83e107ca35a2193c3270a45157e78d81148a0703ec56e44d18c7a199c343447b8ade29d222dc64d0d1502160cf800e80a7116c5a9808500a62c4a042c1a30109116e2818599134e02140d18b130676157c5a0853d13ee059c2688b4f16a221fc3758a77168e10542b48f7d0ed61d7c3fb879d002e268422d80f308561bf434f847b169215042514599833e0212268c0850a8a166451d84d1169d16664fb855f168202145a7887f033e29dc4d389e3168d157e04281a31626157c51d808504da29dc43f8b4e8abf16cc5a744238676220a029c053084629da029c0850e162d3c029902b04da28ea281c1990109108e0428423033227da211c0850e162d3c029902b14760e342cc875d0a062d042ec84228a07157c28186491572269c1498dd9169116663b4856b03023dfc57741818ad606022c9c12705f22d522afcc0f0abd16062878fa68aeb15b432c45718af21f1a26cc199001d0d36815800e865313641a683288a2b145471183d91c3914561f183ef1c35108e0cf89a687ab1f1c00743b1833209ac36c80d0831b06342b843099efa0c220e6c647039a1ad4743430b8a7a1f7c3af8c8f01fa138c22e830b08461e721bcc06d0bc90cce0998b88813302641994265870e) (q (ReplayFast.packedGroup 6 0x5140708d6e876342440cb819507620c3400184a9069205a42938439089a22c41d4452786f610fc2c9842c87a317ac1e845179cde145c09b82731d71145e76182691da9145628a82a904d23b6228acec905023ae2287cd3d1c2609c470843c59aae09c4735405f80be0f12286c5c90b960f52202cfeb1ac10e8e30b826b0b92172c3e385cd0c3210140d1826b031615bc5bb82cf16ca06643ed843709be027488289c7045a1d743b487d30316284c135850d163a15a47be8f7f14d62ba41048f830d8618141d18b2c8a1b4214015850d171d101613587c716f20b3c5b2910521fe06640d189c9146e285459b818b06ce143c3ae8769080a2f5451f8b908a1f10dc04e826f0a4e2e12286cf83160d140e2818269052a35da281ceb9058a360a275c9ed02462b92273c68906f2016a26ac0871a51134e59c8a350c662c5a267c993099e257a25ecd450502350224ec49d058a0aa46b5449d9aca097c74f449b858a392a1a2c1250aca0d14336861f0d861d74801876911c912162428d8c8927393c14a8d50890b0a5476a4471a02a323a237c83b1455117e1628d90813302642944455858a0a7c761444b8b42165406580ec83c7078c16781c087c70f8c75e82951af50f8e16283e2885f092408a86a11c31104628b842b0979103e17c8a2e880f28cc22f8b6487fb0cec19c896e853b16dc4b741c388ea050a097c1c3034604bc2a18b17059e2c7a097c29d0602070c2c283951d3a0aa41628ea9025e35a214ec1c30af6129c04f8553053a070c04f8f830a8204ca14ec1c30a82068c181428f8b8e089c1c0414383c62c5a097c1c30a820a742bd850d0a1e0a3c737812f09a6050c65a88011a210b7e6ee831503fa3d720a1c50d0a1e050a0e1cf8307ee070a14ecf830a8e06740e1c57b118d050e7df84d281d714247b486d104b1036630b88048007000c1cb81a4800712a40a1830d01b203ac001853f1f0604d4434875d0ed2066c87484211efa0a72075c35d068203ac434414382d609ac0da826d065e1c640a182df0c2e037c0e140d984d603641f9c16b0327064c19740d9895238d4375800f061a05947c1819b012a0dec0df873f0ac21b3406c842d07e611f21fdc3bd053212ea184c30908a90fe632f8329022a38a21f8c31520710fbe22084431bd1070e2ca85970386176c33f41438cce050a1f6d067055d0fa61f4825d04e637e21f4cdf7050237ea1f2cd7d04d236221f1c2691b0d0f86518821887bf28f433386e687b328d48158b3487af41bc02d43b7802224ba0bfc17f1a450e8e1de84ba873b0e74129824d1c750e766e6824f1ba106e60dc8b2c85d70e0c1db81f905d50e2e2128d3086d715ac442435b826e35a21a7c4f3069d0c761a4834712dd02de34880b68607027c59242e7938e2cd456e8b8f01f612ca170c8a116ad0a3e28786db1b260a3a03cc3d71f39014e03c8052859f112c02942c587e2014a154c3ef00a50a7e1fd80528533139c029429587ca014a140c3e300a509ce1f0805284e30f7c029426987b2014a12fc3fd00a509761fc8052848f0e0c29940d18332034211ec36721d500be01784d48477021c65840ef8a9603ba112c681044908ce2d3852c80030c74000421985c2003a10bc57b20f508560b2842e830b0dac0c2420f84361a5a0f1cb690e3e2d9a0f0caa10e3e2a7a0e0cb7d0e3e2dea0dec71f0e8506e64548b9082db005412f414d83921aea09bc3ed00a5044e09b81e081f301fc318811281e33fa42328930813f13ac029402b966a00ac54d809f04da293a04fcb3501e22e840b6802b153606e44e386eb029a2b7404f875f0ed63df45bb409f974214fc135906b013a086477f402b81e22e840dc89c70a7e2cd4375816d029a2b74135856f0de20be4091836d048e0e1c1048b770d8615a47bf888521d61dac3b68b8301e603e407a875f0fee1eac399906b059e26d404e8279005642a477a402b966a14fc835826b0a820cf45278607013e1bf4015869f105e161c5c784df097506e60cf826a829b16640a68a9a82db062c078cb3501e205b45d181b90022293a0dccc230ed61d7c13583390f722e0c64783a282db03c41ab826b0eaa055a078cadd01e22e8c0a6815780220bba0a6c26b04121b0c1548b7681e32b7459a82f904d60db40b38011033e293c4e380fb053103b678c889d0e0101ee11485c1049a09c43c98791100e19f403d40eba02a0a52056cb11060d018603080ac803b17f4039801c80c317e403040db80b637fc34440d78bd6151444f858309ea1874340870110e6123c87240c5810201f4012406d80360442032c4f50932014c73f85148023004403b800f033e40ac0d180c509be06f403287b90836140c06b4065801e03140de902b0dde0d6c2bd801101c6160c3828f190c82036c0cf80650476021c02984fb07421dfc03e81bf0c16434c7a140658dde0d6c2bd800f2056004407180c50b0606f43828f190c82036c34f90a90346067c4aa82191f1a22fc03284f300d9019624282150cf625545b2805309f60e8426284c10bfe01942d1803f042e145206dd0a9080e080c040807d0476168c4aa83a1092a13ea069c60f133d031600782c70332068c0cf902b0af606f42c3856d018a1ee406940d788362d9456e85e50a7a325485f40d388362d9459a8ba314262e3c56e853d06d243a2062cb651706) (ReplayFast.packedGroup 6 0x360da811b01ca05cc006411b810e30c473f81e904fa0fa203fc68b0006003c06880bb012a19bc84f807f201e1b72068c09505ca023204ac00f03a6034404a819d061a10fc001819b0952048c25a88751efe1dac3af90eb045a03cc04e83051265025600784a903a603440ce830d0a7e0d2c182839b063e06ac0da832f087e000c0cd8123096a025443a845921d63bc400784a903a60674186853f068e10fc001819b0dfa20b43b4811a81a3003c001819b087e12a409a80d10ba60c3205dc00f0952000c34386890c5a02ec0e9819b087e12d409481350ba614c2094c123033a0c3409480f30b7d04a629f834906960c141cd831f07ea0ae4101869f18ba1bf404e882d01ca1da405f8184817701ac05d816a822f33c425184df058502ee34490af001e000c0e284b9027a02ec30d810f83d213f472140bb800642bc007813d09721a24102861b017604360f484fd092503ae001830906e103460ce81d28107120c343400f81a2003c07582d3036a04d40ce830d095221a43ae80950ed2020a075c1d301a302347c184a9033a0c3429f852505a606d406880030335034604885b9026902461a1809108410236035816a801f003c1fb88c68107000c08b406b895201ac0da800303360cf4375838d03a601740c9850b01063e0c21f809509e2056c09185690ed604d43af810d061a08f411680f3013a07340818efe8107000c0cd837b024a01ac0da808d012a031c068868b0c360a6427e83cd077a37dc0418e4e81a3000c0cd90850ed61fdc035838d032606d419e86eb03a60174316864d0b6211f4141853b026a1bf4094869f1bb610fa046c00303360dec842876d0e661eac092838d036a064c0e986c3011a1c4404a83fb0c36021c788862d0b7616c4013843f0d3226d411881d101590236361837b071a074c00186870d1216ec30d843f027a0a6427e89b5049e395a035c003071a06941c681d3037619bc34485ed0d0e17243618c6f06f6000c0cd805d011a01ac25280eb026a212421f408d908a07dc59f406b801e378413281df0dc500361058f25055d000e0cb81d3048209ac0018397032e0ec42bb806b071209ec0b480d1001a023462490910dc61ab411d82bf03d206347448de7049a06d2046c26b030608ec12b820d03d206340718e891d52379c6d785df0e5d0036001826b01a209040cb816904f612a41d88195061a14fc1a4800d031a069c08e810f00ee023404381e902be1d643fb813f0c5a238437e413f84d6043c102868a821f090413583b1001a06340d3811d0006065c068816904f6065418684a9027e186c08781e9058504fe0c882ae821f0e242bb8c4921223d2c250400d8006090413580d1001e09ec1d88389072e01ac2bb810f027e003416c85d5034e2034624909101be07a43718f4b04a237841e1832e84f709ac00180d109fa186c0438191081909060cb8003095e0e5c00781b504d612a418381d300d608ec06884fd03d23a24816824d20de09046f38ea32122222c34080e1052a43ca138c2691a9d08c630d8f11046230d2023c207041a011c85d426f84ba04dc73b4019878600645214253853e09cc09b8d7084833aa41408ea283d70e8c78641b7853e04dc6bd41a183420e8c1c38f0d07a21c4a0d0c3a3034106161b688cc82b709ec17b818482b30be457c4141853212ca08bcf7d0335042e2b4812318c23dfa084cf73097502ee8578ed10c11000e0cb80bb032a000a07fc4fd03d2121205dc00f06ed01e629081e7026100d6271853901fa11742b18165024a0dd430690e908a61f643b5876d0d8a1d7c3ef875b0e6609bc243815b096e0c2c2e1803504e201e439686a281630dd427240a78c6e1d34053405d81760c9405880ff21f601741f940bb81620174316802701fe042c13f85250176000c18c810902b20fca085c0ff022e0ec425c813d09f207ac72181c502d103fe07f82f3016201742548117076214940ce81eb09720c3418e9109085903fe17980ff022e0ec4254819b0a3a02c40f584b9034a0d540b587f9028203cc223847c81ff0c0405840bb8f920d5400140b1895202c40ce811707621bdc26b865f09f207ac05d835d08720ea41a0812501fe39644768e28817710b40cd837b054604d2058c4a90dee045c26b84f9048101761d8810b022e12e425481eb00ba06740e2830d10260b94194405d822e0ec408584b909f207ac09e81691c860c1c0df8e33051612a4111805d061a02c46cf80bb08fa00cc0db87790f2a050413b405d87620172085c4a90dee045c27c810b0006149426b824183d60fe2085c10b02e206742aa41418dd6066c04a837b08ae10b2085c38d000602c408585b3022e13e423e81eb09a21424520801912721a043da410b89a2045c27c8509071a000c058810b076216cc27683cd08fa006432385bb0b621ed40a0828710862154157867705d5045e25483b1022e1134186891f04a6064c19e80b1143e0904316863d0c9a1e1c23e853b09fe1bf434f87fd046622da27fc82d0ed213c40cd42418162287c1aa824084a7094c0b5444d8ae60ec4216819b217a144c2c8425385ca045e37b8117033a15cc1be871709fe186c043805b098e072a120c1030481045e2b990bd07621bdc26b865f02d23e0c183855b022e37ac0da824d04a63a2c7598c311e4a43da08bc07f0c62045c6568e191c8a))))) (q (q (q (ReplayFast.packedGroup 6 0x3874046815520b23a7c76780e303fe179c6db826f044e00cc14682cf0e91015e007801903a202fc02b85ef0bd617b4133824d033d015e00780408033003c00c8057026e09741398e91068e3a3202bc05703fa3fac13d4057801e072c04b80408033006402b82a9014e3fac74b40a78032015c1628e6f080901c62e3822705b1015e00c8feb1d1d006613d8253038e094c13d826903fa3a4a007c071036606dc00780e30386028400c8057025e18040538eb5057e109c0fa828f1cf1029e03881b3036e003c07181c3014200640978269038d02866f782691bed0066038800f01c6070c02b80190116029a02bcdb504d236e200cc00f01c6070c126805703a204bc0d981b700e2024406880eb0406081400c81170d020e54133903b099e299c0508dc4814f003c07181c300e204bc064858f0b1217a42f18eb51b723b5c21386810a2e08ac05340c9801e038c0e1824d00ae06cc0db8071025e032475a8db9084e03341f586810a2e08ac3a440c984d2110c1468db4800f001c08f812102a1001e0d480070e4e1e243a881dd024603220e3c1fd1d1d003e0d9812f04a6003c86441b3838e0b4a038c12f01a204dc139807105a6070c16381d30532027c12981b31c8e053e0a78205022d06ce33b823116fd01c614f813701c6094c1198071039a06cc6a642339e8e04ba0e6c12f01c6094c1a5817e838f0a1c0718253219204ba0e1c12f05a606dc072800f03b506de09780e104a6003c44a412f84f6072c0338326801f03440e680a9094e0d2c2f78617025e0d447c1800f036e027c5028a8d15f6071c375826d0b32291c56784d1046606c20dbc3511f060d2c097839501a2073404881b716b62bcc4fe8423135906de7c180eb012202a42f781b703860c1a1a8c12f0152078a13ec133038d06de74e827d084e038c6d7412f81d6073404880a9069617bc0978f83036e22e40e1c1c3060506de2f7834b039a04bc07580a90122070c18181b7040a10ba181c1830466157433381bb1e760c7c18a903f04022f820e1cd231e8504be05480eb06062ce40688183026a02440e18ec70d42266c0978aeb13e62cec1b58b24839b02a41a58801208a07321a7c34922122c921a5c0f121910d1e2f78040868b3fac414820a86871ee40c5419f813e0a64545819f15250d060e48060834306840c54127824e048c4b0432f972228542598b38865303c41e74325839603c403587cb00b505be008857b00b605bc07280db064905be0488011211205bc02d83278f7a1a220b7c57b2112016c2258f4280d7004404880e5211205ac0354093821a024400886ef064e039402180bd003605bc0498496864f016c008857b01b61f2c0b5832588963f3a186c57b0abd0c2e23484fa86130c2415482691db50c2675e82811d990c161408e4a85ef35341548d5285d740fc18342e581c6038404d80c4807b0d4c01e8c1d00490b662138380857336d41548dc084f70ae413d42d3823610d428c8134858f3ad404f80f116b60b3c5b5425384a60b1c6b982691afd0b1e14a82c51d690b0e0d885a907310afe74b8e6f1d25006611f80188573097413981371d6d087e872821e8563046c0b78f02850f060c0ca427d84fa0b141ad427d9aca0a7c74e41b78cbe1a840db8d8f058a3b1a08bc27d04e6045a13ecea304d23a7213dc27b1d6a0a04760427b84d20aa4769426b84d239e2001c571000509961a2800284af3c74001424f864e000a120c3d9000508f61ef800284770d3c00142318962000a00ec01d0005035e06b80028413127c00141f3a0aa000a0f6ca3d00050196032800283d311ec00141d38b02000a0e6c5750005071e2a98002838b12b400141c18412000a0ddc6e9000506d628d80028357235c00141a790d6000a0d2d0030005068e43f800282330464001419f8562000a0cec7d50005066e1638002833344040014197a1de000a0cac7db0005064e29180028323194c001418d9e3e000a0c1c56d000505ae277800282d313d4001415b89e6000a0a4c541000504fe2b78002826b161c001412d8b0a000a094c5470005046e2a18002822f04dc74d40cb876e032a087c0030dce188451e410d8b06000a07fc5eb008103c642e800281d7068c00140d18332000a05dc41112f902560e08b1e8123067c001408d9c3a392c0a48ec080ff04b44f8406b879e016a02ec8c9000501061d1861c8007000c135400f870e15fa006c58b03da3332001c003001e02ec04a805d008201ac046836f00fe12e409e800d0c5a1a2c78890c9040a0432006c003011a003c05d809500ba0104035807f027a12e40e284a9033a26ac186866f01a219ac0488681001a137c12d8134801b003407083ec8123023405d809500ba0104035807f06de1a2c78890c9040a03fa03fc6671282191c2b986670de21a2c30b861b0aba1f8c3c3831f064607cc7de80f11ee21252035c06b02d6010405d80950cde03440da800f0952000c1be819d061a26ac03f819b0b7221a4048875d0ae61da43d3871710a603aa03fc30d00060d442278363038e0d643528184808302ec04a800f00d6000c0b581c50182251c25c813d0082186c86481e909fa043c10284928083025402e80bb0cce19ac06081b108ce01ac00784a90cde03440b58947000604f425c819d061a07142d985490d1618b403f800d09fa2ea408b809d0081) (ReplayFast.packedGroup 6 0x34401782030b9a07dc0e78047068100be0488011209617ac020804b027602f403481150c5e0cac69e802f02a502f6008904b01c601b2034c011209617ac020804b017a021c068801100c2072409e806902320392034c57b0dde23dc06f80690e8e012423482070a52077c0ce40bd8022412c09d804300db07bc0674043808601b405e413b83221792095c1c9027610ec09541298af606a478c4119817a42247ad40d98c36036206ec4451bc9036606c80eb023203740c983070499037606e80d901d63c4409f830705b608f42e8880c81bb04640ad80d91e22021c26a81730251036606880dd01d6068c30d808701b2093412380ad1e4a016a123c0dd010e036412682f3048d0936043861b0346100402d40d9827e08f418080d8848f04fc04880dd02b6137c07581a7034601541268247146a2c94129c99b04ca27ca123c3fd048e2d54119c23312dd093659789bf0bf62dfa11bca4b04da2a5a11aca0501fa259a094c4e701c9037678880dd0c8e18f409487870c36102202ac0550fce282a094cf1103761a0408cc0870395037609f81350336046478881a71fde16d406e81bb0326069484886810dca0c7c18a8a410ba2138415e40dd827e04d4094852b033603ac0d381a30d86034411b825301ba08d44b740dd834628dc0bc875d0ed21e9c47c81a30c52097406e818592ae276206ec1a309ca226c7c1833f030a2f5417c812301ba0934542425d877e286211bc23704ab068c129cb25048f291c1368a8c846f068c07e896f01fa08d64cd823384da25ea118c2570095054e74e8d6502a63842027ce3f1b3a39040278dce845f103c51a422b85f62c5a0f8cb390a7e0d2437e882d10661da439b8869155618344ed41e586ea08bc30641dd914206520e8c5a706e63ef418b8740839b15e416141c79432070e38f8a1a836f10ac1c541b39f120b7a0d4c3150349067e1f0825683330c2414880a0829706bc089814b028e35041348d3e82ff079457f8123141101fe03f81b882f70e540d7415182a20c1472341599c2209a47094155872a2ce203fc12500fd044e0898295058a391a0a8c2a904d239420a7c6f90b7a11e43518817107905160b48198826f060c0ad8134825f046c2fa8236824312f409082951c45048612f84bc823f047c5e982a9178d047e12f82c519bd045e17b825f0935044e1388d4c820741bc34440e988562042067c41114850336311865c81930f5c34440ab815609a41548ea48187357414a8e8c81573a7c1408e9a814f01cc025808f000a024408a80ab0096024408a8073011e029c4be8e1b052a34fa053c04b000a10ac21482cf09f6029c0c18073011e137c075812d01861a7c32f90d30b96004478c80ed00820cd418d86930da63e3434384dd11ee04740728235019225bc1148e73052a3562064c17b0ec21f8406483950492122c59240c984b6442456740c39f060f5404a40a7809601cc05380eb060d02ae13482c5084a25f46a040a781d622e40d7408f8096001488284371fb202ac05780cf01d642ec27d808f11f622e4183850f014e08a414e40a7878a39a2047c04b126e046c27d8fd9086e02bc85d80eb019e3bb440484dd03d6023c05382890d9e075c2838082814f15740f5408f860e1b4c2ae4073809617bc7eb80410d0e37fc07280eb025a13ec26380731fb23bb40578feb2176081c1838aed1f06020a039c04b0bde01043438dff09f6131c072812d012203ac7eb808f1e8e012c27d84c700e642241768f71002216b445c84c50cbe10bc19181a503c5023e2f780410d0e0c1c10081fb04423c6432f84030aba07c48448f428097056c26f8f1101d6034404885e505ce284a01cc96501fa2812002c503000a029c154845e8013098c04140078eca06fc3f481030cfd0016002812d001d001600383471e8e004c8648183014e00140648135098a10743138686800f0d1c7a380092192060c2f78fcf208a3fac0538195086e3bb433282c5000e227c78c819104ae3d641108307040d001e04780f102fe012c69c8d631aaa351c2f382cb007203348488f830382093452e80070186274a066c08f1ac60b2c2f38d39009603ac0688083012a09340898007018627a2064c2c517ad029e0538d771d92032470f9045028a3932064c0a71d923d1c86480c91aee10dc22a816b02fd03260538ce31aee3b242f790c91e8e004c22a80c9083a189c34380408193001409684c4814f097c6bb4015879e0f3400a903c8143028414082a91c35028671182691c39025e1f282c5052a3afa046cb3b0c1a27ca044c159163d01c609e84ab060d019e142824680c72cbc54a826d1491015e06880eb13e500960758019972e2cbc38f8b94801f015c0128019001e038473780a080af009400c8137053e015c1298f791a69015e1398137004a00640708e6f1bd9009600c81cb004a04dc12e80e11be100960e5801901c237ec1548dee8033003c02b827b00ce009400c80630572022c12a87bd1dbe0aa4762406381c6003a02bc00f1cde003c012801900ae3ad422185e9051a09d202bc00f04060094134826b00e20f9a012c025001f003c0e5834704a500fe7c380f10ced00960078019026e09cc02b803f011a39bc0a78e4700c603a4012808904aa03fc75d408d84ba04dc00c827b00ce038c6db808b04aa1ef4765405784ba04dc00c805704f6)) (q (ReplayFast.packedGroup 6 0x27a44ec827906fe077c03082f10ace1b0c387866104ce1a1c34488bd0b92192431c89350c220cb41074105a09a2cec08289f282832e0c20d85fb166904ee22082691af104e61a48b3682572e242fb89ca8233046c09b4111874a13aa07bc31d12e22ce205ec0eb031502ee1158b1716ba0cdc84282a3024a1dac3b6801316b61d7c3ad80111486024413689ad16ca29fc07d815d0526190c0a0817509be069c5cc80870c36027428c81cd055e2ea41d681d0816f3df4030401381d62d940a180d90026003c06880b7017a0e8c03487fd111a02ec3434069874603640788f83027e024400786810cce15743f1878708d60c7c19083230d3a197c3b280cf09ba04b40348f8d11ee0392067cdff109a1ef205ec14316ca036405b80f101220344009800f017a1a1c3338e6f1f0604fc1d18205040615743f1878708d60c7c18a84dd0d3a247415a865e817b18b411285c9004e1ff405dc91b0982188c09683b8816f050c09f8b6501a2004c06c81a3001a00241d18f3b0dce06ec3438315064204f417f8d0f0cba02dc08980e301ed02de3018895073a29fa009cb65028602dc0d186f101b2003c048868901a2004c0d28665017a02ec0f48a7101560c041af887102862d9406c800f017a04fc05b868b01a202ec11e80c90102174402286891156004c0d2809b0cca02440888199158102f60a18b6501b2003c00981a50cca04fc04888ab0d161bc407887870c8e016c0968255074232d405080fd1359004e09f80b701a21a2c31680270d1222ac06c800f06420e0c38880bb017a0c9c25f8013025a10741dc40bd801e137402d851f003e0b9205dc1c505fe054205bc13f0de20364007868b1156027c06883b3027a016c62a812d0741027e09f823d032617447e5409b8b9e02da042c1eb01fe06ea039c0d9027e1bc407180c505a20094158401b8a7a1412005c06d01e20024308800b176a1a1a005c31b00da1ee4377810d02d2052406b86110d0e15e437f80250a52432c005801b09b501b65f8864906361a1c06b868a80c301840758b1e80c301840688a0080c301b45be81a3150a0d9406c838d00e62dac04f808515f2022409185fb00c102167c18193031e2dc2039c09101e22dc4842876d0eb61dac3af8565024a01b45be813f029204d426f81a3150a0d944d9815d1592142c3dc8b7b21d608b4079809d00e62d5c2ec8a4509a227ac465825080e701b45be850b03462a1416886ad04da0944522406d86d21c7c5bd834d148a0ce426c8a010ad601b45b580f10f7202145b88ac91366049484282fb21d203ec3fc876b028214f426f875f05c2069a036c71f16f61364500834d148a02444d98c910eba1da46118af903022892030c0911365011e0238295058a37b2023cd3704d234d2012c46b08ce13ea010ca19038627ca00fc46d0615003627d800e801303440398169003e0024102800d0602432402a8112801b01cc1d1810d01d60024183823d040a007c0b480d1005e00340898025024a071c02b400d80e605a4864400980e605a48648009003e01cc086802f044a198401083a30102080c0fe80e3001a00c611f806c801b03ac04880d11172003411e82ed004a029c361805703ca011a004c01f00e60e8c086816901d600bc11284ab00c2076c03e820301c60384018800914f208f404d81ef0b5608a40448269088637ca04dca43045e1042030c073003e05a4048802f044a00843018dff104641e44264009821a01f40fe820301c6038406280490012098415d809b0d5a189c2ae40098292124424c821f20ee2f04004402182d203ac00281af02aa052c37c849907c5007e03983a3021a05a404880d1005e08947eb81c9027a08f4010801f029a091433b8fc509320a84426401f805e089403981691fae0e8c08680d1027a08f401080eb003e212c030800502f6134a030c2030366344200fc02f044a01cc0b48fd707460434068813d047a008408e8149003e01f410181fd01c600ec095823f050a123405b82e90d3e0dfc075809101a2050c20880a700c2011c0f8899a814f0bec0b1401f81d60244002817b035e0554012805700c2266c2b2801f07ba2604558402181a204f40488301040a08040fd814d000a00840f1806181d6134a010c02501d6050c0488223003e00840268b3900ae266c29d83dd21d22ac2026c16301f60a92010c4251c0e34fc70780211c3500be2bd8011209600bc78c831b009a035c039404d809a0044825802f0bd6067c03080738c36003a030c04b09f501360268011209615ec0178f19062a0c5c18883d50bd6067c2868191026e02a4078830d01da1a4403087c500e5018605381fd01c60ba445c80bb02b10136008904b0af600bc78c831b0bd6067c30d8205001e035c053402f8022412c2f58041046217ac020857b026e00ba023c3c1133d00be008802f0bd6081402083ff21a20de407280912111010e5658b64805f17ac02080870bd60104017815b0336060c048857b0dde010c20586750792189c026890721ca11942668c7f00c1010e02385eb008200bc0ad80d10336004410380431f160392021c15b0122010c030900700d342247ea90250271011e2bd85eb008200bc0ad80d10336060c048801120961bbc10b894d06ae1acc3138207120e3e2c072908913c2377409c8060805f004482582570bd60104008904b0096) (ReplayFast.packedGroup 6 0x18a01dc03d00760034179839e807b00ec01e80eb03162e0c04889c7171e03445098059878e04942b28b3909d20d241b0866d0d86069201ec03b01d61bdc008805906ae02440688065035608bc0338b25007a2cba033cb3d05f22c044c8826515f501960758a13171e2cd41d78ba3006a2e0a02cc0eb0bc900f60088a3501220344129403b81d602e401e805900ca056c033803b012203ac030807904ae18b41ca899b164a2c5c12080fd082a11d4051817680f300f402c806502b6019c01d834d01a2024417980eb022a01e41ca811513362c9458b824104920eac0518d9880f303ac84480e302de3d1c0bd814b023a041201dcc0f10de2fc4324907d0075019e02c80d1007a024425382f300ce029c1c7827d04fe071c03080790ed61d7c64882a480f33df42b48c1703c1019e07580d101222cec4cd8b2513e62ce42c8875d0ed2060405b802280cb018c007405980b2056c031c0871e2d016606880eb1172018c0c1809100b21bbc2bd819f0b3e1844344816f074217d465a8c550192028202cc03d012203ac02c406381d622e401e809101a2303c02cc0491676266c5758b2513e60dac59c404991ea0be427b403d9f0603ac048803d001e066c06c8b0701a2016201ec0eb007a0704848804902ae3e0c0758091160e016617c80450111012684881c11f0603ac45c809108fe01840228391167a0be4532899100b22bea022c99b15d62c944f988a5167100f60ad8f8305e603ac45c818301221b5436784c70996034402281a308fe01241d1855d100200f433384d10606278479d80f901ca080c83b404983463e0c455868b10ce1e1a022c0d101d602140a8839515d6048c4f9403d8d9e1e1c3338258807710dc04181df01be0fc2019c0d9033613ec3dc821d1171008e0f08a6c8037188404d400180b609ec00084fb01c6063420c80c5082e10dc07580d101c201f400d80ab072a008c05986890b66030403081630066041c79b86ad0b5227cc0638a6c806722e4098807903be07b47e64023804607d42e88033117204c4033853680671ee40df8d00804717943dc84ab007a041c32b82ba8037016c13d800109f6038c0c68419018a03ac04880d101c2137c03b82f303f201c4180801b08362b7428280fb0a7e0cbc032801106620fc4177401b84f613ec06880eb00b60004071818d08320314038830103fe011404880b3049e16cc036816102ca089c032896f01f60134510400180b6038c075809101a203840008395015607e40ff80450046054400d841b024e02cc0b181610116089c01980a50e8a1d2c33e877d03aa421c74a401b80b609ec27d80e100020e5405581f90046054406884df00ee0154180801b00761a2200dcb6500362b7201dc68b01260494031402384f600041ca80ab01d6024406884df00b601dc08e8677027a40dc0af80a10602064c3ab8769004603ec4ef815f0eae1da484282a715ad008e20d80231a42024a000c0eb01a2000401d8308800309ec27d80eb0122034424c80a100920544000899a8093051c0b880ab01f6012418081108093276c0928aaa800309ec27d80d101d600ec1848499014203ec09e8ab104f6123c24c805b00fa038c02480eb021a05243dc823906021ad40008529019a14543458406807709ec27d814900b61a7c0ac81510cee123401d41718a5e257a0b2c05b04f613ec071809101a23cdc0368677003205440928965009e27ca0b1cdf9055237b20b0cdbb055236ca064c14702a102ce05983bb0192016a0acc54f13e5032614a80b3019202cc00683bb0286018406f8443008d054e14a80c982760182059c06101661a2407080c8816703841de800d001e0eec07580d101921a2c0a980ab03f203ac03b84df02c2018c3dc8301003201c4285807302b1018e04880eb060e018c00c81a303d208dc059853f0a0a2b52031c34d0c86018c2d483f10d5207ca0b0c09101d6137c4cb89ed02162b941808aab0a0a14f429f8b1500da2ce20a9c395165d032600680e30286032403041438d0210dc00440c984d211042218df48127013c0488964809f0e340908093027e0364006850b019203040e2823d027a2cf402a814301c2038c0398071009d050e04980d9019204fc09080c1047a015409e81c50225032604980d906760e34090814302a61a0483781590192057618388b9015503260908093071a0cec0a9815901b2050c340800d09be087400980c90a7a01dc1ca850513bd056603080d9001a1ee40aac2cf0025054e0a1862d004e0364285812d001a04fc0b884df0d1206ec3738f3b0746343c371820f063e0c541908741004a378434884130026128c29e80f302f21d843ad81531dfe1d4c04e82f302ee0b140b0415381e60c1c45c816d02c20f4c03b81ae82870364006868700121a2a049ca1b0386024c50c4121801e036407589f314361c7c50c809112ca024e04880d1069a050c4e88a0501e21ee44ef82fb01f6054c26f816900da27f429e826d0a0a276403b800b127e024c090415381e20d344e8800f04da27640a6c61b173229020a1c0d102ca1bb429c80fd19221d743b087e1028602a45058061150e431c20a869f10de27f20a1c0d119221d843f080fd09be04340a189df181e08644fe869f0a9a122c505823b0755050e648875d106e14e41a689d10af60da437682fb04b60bd41368887023a))) (q (q (ReplayFast.packedGroup 6 0x14c0d180d11f06199c3c387e3060e0184003855d06c203dc01284dd023a01a4158843700520274023805500cb019426f91090465019650280c71519015659c84cf045a1d743b4851122122812029c00f02d6000c0028023009202441d1805316721be41f186b71002009426e811d1336137c1a740538006008c0d7820103f6003c0b584a7000a09f4010805501be011c0f1841f00c2031c221803d00f60f6c0298d5e80ab001421b823f002603a40db83ab052a36ca024c10d001d00de13e847111b9007e0018023035e1a1c2e480f10036005405f8061003e0634324863b0a3e246c0108037001e08042ae8403060e2edc265843d007300fc01e803901860b146af403f852a04ea01ecd5b058a39ca01cc15300720b146c2859d111100e66d98ebb074e35c201bc5690a3e104c0d7800f021a137c32f82ab1002137408e81870ede1db439a875b02be0a5416284491b663a341d38e72803f0184343862d004e003c086812d002a24d40aa86ef0c7214a4012855c8037037c00ac00f0006043406880e50046005437381bb0cca006c00f800d027a01d40d7807103ad007e00781bb0cca000c086812d10621304367848904b2068402d401b801e06ec0018665111a1bc4086812d00361304294805b13061a1c042401b801e06ec00180910cca0434373800d1a1e2a0c02d808500160b7200ac01500c22dda00ac2670036062c00180d1142600f4240800f021a04b407280390c5a1eec31f864f004e14a4012801f0362075c01b83cb068e005410587b902e500de13380368073000c0728267007a02bc12b83d5218a00e4105403d800600c401cc347006f011c0638a9a8063003c035816e8037003c001810d025a039434486870c5a17243dd80270c22086c29480250a4215e40aa40038002008c00180e3040a080c21b80308007038402480010d02008c1028e6f00c20fbc06e8ea68003012434580870006173c039800101e200dc043803d000601cc01180ab00921a24345862d004e00fc37f864900220004078810d025a0244068801b0b9e22ac07583a1196a028402a815109ba00942d486bd0072048c180806501fa2b8c52f826d145901964b7898f04da25ca02ac4c318aa031416b82d5013100fe043803d000601cc00080f1021a024406880230156012434586890036173c34f862d01d6137c03b865f0d6e3b8401280a109ba04740af83010eae1d643b487f7007e116c03080f700aa06941b08511140a2eec11a40558046057c3ab87690122034401082a70ad2034c4798188807f008c01e800300e6021c000810d00921a2c344801b01e2173c35b802509ba034432f80ab0602315409688ab0741000e024868b01d6021c01e8003023a349c040805503f2034404880e1206e00fc03c80650022192410c81f3020a0fc400080a101e20a74136892680f301540ff80490d1603ac04f82eb034901960118077007a137c08e815f0eb21d7c3ab876901d6024401082a7167627345d29085192222d4078813280ab00f40438d27004602aa001c0490d1203ac043802300e6015410c81f302ba0004055840303f2000c2f9822080ab01cc024808700f2024402a806480f3021c03c407d8042049400c40558092116c07580f70d16191408d88ab0d12021c01e84df004601dc27d84a70306092c030851f09ba17cc3c3852100aa0084201810b0bee09f4571407380fa012434480870f7901564cd80e702550126043803d09be008c03b80eb009202140c5801100aa0244039405581d6021c01e8049010a062c0688a1309be008c07887b901220b9a024c07d009203ac01e84df004601dc0488055002201ce0398b8280ab137c4e38b8300aa17da039c07307fa17dc4e34073933215f45194055867604e2024c08701e20ca4000402181d60344010403d810e003a01dc3b5160d00ce0b481d31e55008e179803b029203c40118033027e04d40b480850002180c106807d065100ce011803b01d6062c3dc85e4804700ec06880f101d600f4059800f09be00cc01180730032012402a817d02120232039c50b00760bcc075802311720344078813d09560a2c01e800f016606d403c80890cce0024340855d00e6001434686ad00aa394c1ca814e81130344078813d001e043407581bb1e761b8c18f83150d5a0adc101817b0222044a03cc0f10001008e01d803d001e04340788023047a07141d1800080470b04019803b007a003c26f80f10166024406880eb003206b403c8089014e0e441c782fb038e166c0b38565024a42143b5876d0ee21d7c39984bb096e1b0c280846108c616941418023037a294c4e690930426027418982d10e7a175c40f86ca811306b41608b39167627cc4cd808d0a7e158c0b3812506ea0d243b6877121d643a439980f301ea2ac417e84bb04721eb436186c5146a1cf42d283130426008a03cc03b006600f4032406793e6049408240658026018e167806080670bcc01d803d001e024406880f108e603ac1a687b9006622e4036806300ce07cc1ea806506320c6c09880d71179019e01e800f0f720d34048800b1cf5019617981f3062a0192031c2f3007a003c03680f101d600cc3dc834d0122034423981e703be018c34486870a1a18e408082e300cb019417d846f04da295a032cb3b048227cc58b899b14da0854558406381e20024496403d82d2) (ReplayFast.packedGroup 6 0x90c30a81ca800b000400680d9001203ac00a8023000a056c05481371672018400d8c77001e1d744098769106e047436d86c316760dd448a844511b5006e075800501e200b400a400f800e0034000800502b602a40098061082a00242b4801501d62ce41a486eb026e14ac0b38c770eba1d9c3d98835001e2aa437e400f800a03c4075847716490016075800516722cbc0088001001a036400380eb01220344033400580460054000800d01b2002400380eb0dee14fc1a48013003200142b28b55001e0dd430690eb164a1dac07981690ebe1fdc0e9822d04121a7c21586fc801f000400680d901d62cea006c01b01d62cd40048367000e2d9429e800f001a2b748748b8e801f0024075800f1f0600ac583400f800204dc2bd80bc801b008c006833b001203ac0078b93024a2d541a18b86801f04fc01381a7000100363858009000e03ac000818b0af6004409b8b8f131a010a004c00d00ae002406880010242056c027400d81a2284a004c09101a22592003c02101d603444f980090052008407580071672003400f800f0e1606e40588b22803f046c0008169000600cc00f8145026a017415982ad003a081a007c00d001200a401080eb000e2ce41a480d1004600940078009000e00a401080eb012201645974025804203ac592400d804203ac00080d91676000406c800900520084075800716720d2429f800d0c5a02440688375165e13a40468b250ed60a6c01740078002046401286f70052008407580d1000e2c9459789f3006a2cea014c09101d6266c010c02900020244006864901b20084152402f828a0002014c01b004300840068649004a000408c8026800f003432480250c9e03ac04880d1000204fc0cd84df02b6043c00340218052046c000813700460cec0758021003200148428b550ed61d7c199816903b900a608d8001026e04fc06c819502d2009a012c00d000205a40778559010e1cea00fc00102d2046c0488003026e00cc0b690d0801b00040cb8169001a056c00f8025004f0cec0688a131706323c3ae8769210a2e3a012c1970002012c12b80eb003e05a40ad800d01a23f640c58a13171e2c941328a34803f003400dc091138d00560758554801f2cc403f8b54801b3c44000400982320002003c03b02fe0502002c0eb00f9000600180910002003c0688005000e00341a380150012131c03487fc802b0014003801301d60b3c04a400d800a003c09680eb000200340c5802101b61a2434580e50bea18b48418027022e049400c811f0fd500360078023093a001c07580010012131c3fe8f8303823c9405680ce8013003c0e28000800f001400780eb0002001c00681c500110036864800080130004081818a800f0014007812d01d600040248023000e1274004818b01b61a2434580e50bea18b42188027059900260078001098e12fc09680eb009206ec0c981a50bea0c1c191834521ca0aac06a4007801e00040b58005025a03ac06883470bde16cc7e780611fd6005433086811dda10cc209800703463e0c07b802300020eec0078045030a0024517826d14c900262b48f7f02461dbc39a80650891001e030800f00021324263816b094e03ac068808300422bb42b4804504fa001c5d280e7110a2c32003c4df0e3e002c22889ca800b003c0968001000a001c4378c0f0c9203045f8880900da1af434586871e8e43241878fad1f99001e00286ef001e04b402480070c2200bc343862d0c7215e401380250a523e640078005000e1844072802f0d0e18b401386ef009204b42bc802511a9001e06d8030800b00140078001068e03ac1d98feb0cca0b24105800702e60c1c00682210f963f3c0f9816b21a5001e1558218800b003c0008347002203ac00284fb02de131c21b81291fd604bc00d4005801e00041a3801101d605ac1928603086e41bc00d40018092003c00280010746010407f85a10b3e17c400380cb00121bbc2bd80110322034403780ed07aa005418d8f99092900260028001010a02f2003c009001a001400080ff03d6012407580e1010a025c01181a1035e0044100800716ee00fc5278ba3044e1c346df400d80060392004c0b50002001402085f101fe03ac00d4005800a0006000805a800f00f414a82691ab100160758009001e001c0b584a7000a1a040018023035e07ec04883a309be007c11185b30c7a004c48d800d023a00a413e839322120a92014c27708ea1e4433e8f9b059e030c02f8ebb00a235c2006c00f000a18440018023035e07ec0038681003e16c401283a30c7a246c004804902261374369865b02460082005c71f1615002600380050d02000c01181af03f60044309801e800f0244007800d0016003c07580050d02000c01181af0092024426f8007060e1b9c010801903b200a459c853f0bba2ac2003c0d10006008c0d781fb060204f4089843d000e018c17f400781d600143408003004606bc0fd82010b66018400d8038800b000c01181af03f60e8c0078687000a001c006800901a2050c0a480eb00da3bb404e80df0aba011c1808071027a01d45dc4047801e03ac011809109be0c1c0f6802100323f340ec802916721bec11685dd0eba0604559402989be013425940078d0e003c0b5802901d6001a014c003001e095c047802e800f003c0b586870006008c0d78049012218441d1821b09be)) (q (ReplayFast.packedGroup 3 0x155c002800d01b200243b490851efe2e5c44d81811601003e078800b801200141b38001001a0364048800f001626ec4e58011047625bc4df8453054609b436183851786262a005c005001e002406880150ad600645c48c910eba1da47bf825d0302002a00cc009002a15ac0028001002208ec00c875d0ed242147bf8a49160209b40c08a94803300140038c91148e17645ad4015800a0cec00780230002003406c8009174a2e2c11d8211172d003e0018009000a0d9c000800d01b203ac04886f7067a039c38f81331922139400c875d02b604dc3b4806117aa3df42888569161a078408e803706fe2e6436d80bf0da6) (q (ReplayFast.packedGroup 2 0x1400680d9000e024400a875d0012004c00b85d9009a000c528871f14a5000e0058149000205a409a8003001a000430d8b11003a016a004c0150eba002c2398009000a0d9c00887b90032006c29e85d921d211ba00dc009000e03ac05d8ac0803300543ae800716ba17645244015801605240008169026a) (ReplayFast.packedGroup 1 0x800b02d2001400680d90122003c00189cd052e00444b7826d029a25ea001c00f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31340 : (runProg 6 (evenMask 217) (s31340,get4 s31340 0) p31340).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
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
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h40 h60 h64 h72 h76 h80 h84 h88 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u64 (R u40 (R u24 Z2860 24) 40) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31340 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3795,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1030 84),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1852,Z6094,Z1852,Z1852⟩,⟨Z2628,Z7177,Z2628,Z2628⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z4370,(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨(R u93 Z1286 93),(R Z5559 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2154,(R Z6362 u98 98),Z2154,Z2154⟩,⟨Z2867,Z7546,Z2867,Z2867⟩⟩,⟨⟨Z478,(R Z4608 u56 56),Z478,Z478⟩,⟨(R u84 Z1441 84),(R (R Z5695 u60 60) u124 124),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2298 45),Z6590,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3205 u128 128)⟩,⟨⟨Z722,Z5117,Z722,Z722⟩,⟨(R u93 Z1591 93),(R (R Z5844 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u64 (R u40 Z2452 40) 64),Z6850,(R u64 (R u40 Z2452 40) 64),(R u64 (R u40 Z2452 40) 64)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1091,Z5432,Z1091,Z1091⟩,⟨(R u40 Z1925 40),Z6150,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2708 113),Z7258,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z265,Z4426,Z265,Z265⟩,⟨Z1343,(R (R Z5585 u60 60) u124 124),Z1343,Z1343⟩,⟨(R Z2186 u98 98),Z6422,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2965,(R Z7692 u98 98),Z2965,Z2965⟩⟩,⟨⟨(R u12 Z515 12),(R Z4647 u103 103),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1490 93),Z5733,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),Z6674,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u64 Z3274 64)⟩,⟨⟨(R u80 Z819 80),Z5148,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5869 u56 56) u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),Z6946,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4130,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1145 u88 88),Z5476,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u40 Z1983 40),Z6206,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2769,Z7344,Z2769,Z2769⟩⟩,⟨⟨Z314,Z4516,Z314,Z314⟩,⟨Z1360,(R (R Z5622 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2218,Z6506,Z2218,Z2218⟩,⟨(R Z2998 u124 124),(R Z7748 u98 98),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4699 u60 60) u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1506 29),(R (R Z5758 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2356 109),Z6755,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3357⟩,⟨⟨(R u84 Z921 84),Z5182,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1788,Z5986,Z1788,Z1788⟩,⟨(R u49 Z2529 49),Z7016,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4187,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1193,Z5526,Z1193,Z1193⟩,⟨(R u45 Z2095 45),Z6258,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2787,(R Z7491 u98 98),Z2787,Z2787⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4558 u103 103),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1402,(R (R Z5651 u60 60) u124 124),Z1402,Z1402⟩,⟨Z2243,(R Z6550 u98 98),Z2243,Z2243⟩,⟨(R Z3048 u124 124),Z7825,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z5067,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1553,Z5809,Z1553,Z1553⟩,⟨(R u45 Z2393 45),Z6811,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3454⟩,⟨⟨(R u84 Z968 84),Z5247,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u40 Z1823 40),Z6022,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2587 49),Z7091,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z5299 u56 56),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R (R Z1865 u98 98) u104 104),Z6114,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7206,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z194,Z4386,Z194,Z194⟩,⟨(R u93 Z1299 93),Z5567,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2159,Z6377,Z2159,Z2159⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z7581,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z502,Z4615,Z502,Z502⟩,⟨(R u29 Z1468 29),(R Z5703 u56 56),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2307 45),Z6632,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3209⟩,⟨⟨(R Z747 u16 16),Z5122,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1595 93),(R (R Z5850 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2490 49),Z6854,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1108 24),Z5438,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u40 Z1938 40),Z6164,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u113 Z2720 113),Z7275,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4459 u60 60) u124 124),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1347,Z5601,Z1347,Z1347⟩,⟨Z2197,Z6430,Z2197,Z2197⟩,⟨Z2978,Z7712,Z2978,Z2978⟩⟩,⟨⟨Z531,(R (R Z4662 u60 60) u124 124),Z531,Z531⟩,⟨(R u93 Z1494 93),Z5737,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2328 109),Z6683,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3320⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5158,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5886,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),Z6953,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3574⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4148,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u24 Z1149 24),(R (R Z5496 u60 60) u124 124),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2003,Z6214,Z2003,Z2003⟩,⟨Z2774,(R Z7355 u98 98),Z2774,Z2774⟩⟩,⟨⟨(R Z321 u8 8),Z4531,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1370,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1370,Z1370⟩,⟨Z2224,Z6515,Z2224,Z2224⟩,⟨Z3018,(R Z7754 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z569 12),(R (R (R Z4711 u56 56) u60 60) u124 124),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1510 29),(R (R Z5771 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2360 109),Z6766,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3375⟩,⟨⟨(R u84 Z925 84),(R Z5188 u56 56),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1800,Z5994,Z1800,Z1800⟩,⟨(R u113 Z2549 113),Z7039,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4243 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1198 u88 88),Z5537,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2116 109),Z6268,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2817,(R Z7512 u98 98),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z434 65),Z4565,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1408,(R Z5659 u56 56),Z1408,Z1408⟩,⟨(R u12 Z2255 12),(R Z6558 u98 98),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3105⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5072,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1557 29),(R (R Z5815 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2397 45),Z6832,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3460⟩,⟨⟨(R u84 Z972 84),(R (R Z5255 u60 60) u124 124),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1827,Z6038,Z1827,Z1827⟩,⟨(R u49 Z2591 49),Z7124,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3821,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1042,Z5306,Z1042,Z1042⟩,⟨(R (R Z1870 u98 98) u104 104),Z6128,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u84 Z2661 84),(R Z7238 u98 98),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u65 Z226 65),Z4399,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1327,Z5572,Z1327,Z1327⟩,⟨Z2166,Z6386,Z2166,Z2166⟩,⟨(R u113 Z2921 113),(R Z7591 u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4627 u103 103),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1477 29),(R Z5713 u56 56),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2315 109),Z6654,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3255⟩,⟨⟨(R u80 Z757 80),(R (R Z5135 u60 60) u124 124),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u64 Z1619 64),(R Z5858 u56 56),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u49 Z2497 49),Z6869,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1128,Z5454,Z1128,Z1128⟩,⟨Z1960,Z6182,Z1960,Z1960⟩,⟨Z2743,Z7311,Z2743,Z2743⟩⟩,⟨⟨(R u72 Z287 72),Z4472,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1351,(R (R Z5605 u60 60) u124 124),Z1351,Z1351⟩,⟨Z2206,Z6438,Z2206,Z2206⟩,⟨Z2990,Z7725,Z2990,Z2990⟩⟩,⟨⟨Z555,Z4671,Z555,Z555⟩,⟨(R u93 Z1498 93),Z5742,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2332 45),(R Z6721 u98 98),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3328⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5168 u56 56) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1733,Z5958,Z1733,Z1733⟩,⟨(R u113 Z2521 113),Z6987,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4162,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1156 24),(R (R Z5506 u60 60) u124 124),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u40 Z2041 40),Z6222,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2778,Z7364,Z2778,Z2778⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4543 u60 60) u124 124),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1384,Z5637,Z1384,Z1384⟩,⟨Z2235,Z6528,Z2235,Z2235⟩,⟨Z3038,(R Z7761 u98 98),Z3038,Z3038⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4723 u60 60) u124 124),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1530 93),(R (R Z5786 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2364 109),Z6772,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3384⟩,⟨⟨Z936,(R (R Z5219 u60 60) u124 124),Z936,Z936⟩,⟨(R Z1814 u103 103),Z6006,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2555 113),Z7064,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4318,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),Z5542,(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨Z2133,Z6276,Z2133,Z2133⟩,⟨Z2828,Z7517,Z2828,Z2828⟩⟩,⟨⟨Z455,(R (R Z4578 u60 60) u124 124),Z455,Z455⟩,⟨Z1412,Z5674,Z1412,Z1412⟩,⟨Z2270,Z6574,Z2270,Z2270⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z671,Z5100,Z671,Z671⟩,⟨(R u29 Z1567 29),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2412 109),(R Z6839 u98 98),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3465⟩,⟨⟨Z988,(R Z5264 u56 56),Z988,Z988⟩,⟨(R u40 Z1831 40),(R Z6062 u98 98),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2605 113),(R Z7131 u98 98),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3847,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1077 93),(R (R Z5310 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),Z6136,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u84 Z2670 84),Z7245,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4412 u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1333,(R (R Z5578 u60 60) u124 124),Z1333,Z1333⟩,⟨Z2178,(R Z6410 u98 98),Z2178,Z2178⟩,⟨(R u113 Z2934 113),Z7625,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z510,(R (R (R Z4639 u60 60) u103 103) u124 124),Z510,Z510⟩,⟨(R u93 Z1486 93),Z5724,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),Z6662,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z5144 u56 56),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u80 Z1644 80),Z5862,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2508 113),(R Z6907 u98 98),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1140,Z5464,Z1140,Z1140⟩,⟨(R Z1974 u104 104),(R Z6194 u98 98),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2762,Z7325,Z2762,Z2762⟩⟩,⟨⟨Z292,(R (R Z4502 u60 60) u124 124),Z292,Z292⟩,⟨Z1356,(R (R Z5614 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2212,(R Z6494 u98 98),Z2212,Z2212⟩,⟨(R Z2994 u124 124),(R Z7736 u98 98),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4684 u60 60) u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1502 29),(R (R Z5750 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2336 45),Z6743,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3341⟩,⟨⟨(R Z905 u20 20),(R Z5174 u56 56),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1737,Z5968,Z1737,Z1737⟩,⟨(R u49 Z2525 49),Z7002,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4178 u60 60) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1187,Z5521,Z1187,Z1187⟩,⟨(R (R u40 (R Z2056 u8 8) 40) u56 56),Z6251,(R (R u40 (R Z2056 u8 8) 40) u56 56),(R (R u40 (R Z2056 u8 8) 40) u56 56)⟩,⟨Z2783,Z7380,Z2783,Z2783⟩⟩,⟨⟨(R u72 Z334 72),Z4551,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1394,(R (R Z5644 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2239,(R Z6543 u98 98),Z2239,Z2239⟩,⟨Z3044,Z7782,Z3044,Z3044⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4728 u60 60) u124 124),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1534 93),Z5797,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2383 45),(R Z6796 u98 98),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3433⟩,⟨⟨(R Z959 u20 20),(R (R Z5232 u60 60) u124 124),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u40 Z1819 40),Z6014,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2576 49),Z7086,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4343,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1254,(R Z5551 u103 103),Z1254,Z1254⟩,⟨Z2145,Z6284,Z2145,Z2145⟩,⟨(R Z2836 u103 103),Z7532,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u12 Z470 12),Z4587,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u12 Z1419 12),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6582,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R u64 Z3169 64)⟩,⟨⟨(R Z694 u16 16),Z5109,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z5833 u56 56) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2433 u103 103),(R Z6844 u98 98),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3491⟩,⟨⟨(R u84 Z1023 84),Z5279,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u40 Z1835 40),Z6074,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2615 113),Z7139,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3799,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1031 84),(R Z5291 u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1853,Z6102,Z1853,Z1853⟩,⟨(R (R Z2649 u56 56) u60 60),Z7181,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u72 Z180 72),Z4374,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u93 Z1287 93),(R Z5560 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2156,Z6366,Z2156,Z2156⟩,⟨(R (R Z2888 u88 88) u128 128),Z7547,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z491,(R (R Z4610 u60 60) u124 124),Z491,Z491⟩,⟨(R u84 Z1444 84),(R (R Z5699 u60 60) u124 124),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2299 45),Z6592,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3206 u128 128)⟩,⟨⟨Z724,Z5118,Z724,Z724⟩,⟨(R u93 Z1592 93),(R (R (R Z5847 u56 56) u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2468 80),Z6851,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3855,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,Z5434,Z1095,Z1095⟩,⟨Z1931,Z6154,Z1931,Z1931⟩,⟨(R u113 Z2713 113),Z7259,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z267,Z4442,Z267,Z267⟩,⟨Z1344,(R Z5590 u103 103),Z1344,Z1344⟩,⟨(R Z2187 u98 98),Z6424,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z2968 u60 60),Z7698,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4648 u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1491 93),(R Z5734 u56 56),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),Z6678,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u64 Z3280 64)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5149 u103 103),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5870 u56 56) u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),Z6948,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4134,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1146,(R (R Z5478 u60 60) u124 124),Z1146,Z1146⟩,⟨(R u40 Z1984 40),Z6207,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2771,Z7346,Z2771,Z2771⟩⟩,⟨⟨Z315,(R Z4524 u103 103),Z315,Z315⟩,⟨Z1362,Z5623,Z1362,Z1362⟩,⟨Z2219,Z6510,Z2219,Z2219⟩,⟨Z2999,(R Z7749 u98 98),Z2999,Z2999⟩⟩,⟨⟨Z564,(R (R Z4700 u60 60) u124 124),Z564,Z564⟩,⟨(R u29 Z1507 29),(R Z5762 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2357 109),Z6757,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3359⟩,⟨⟨(R u84 Z922 84),(R (R Z5184 u60 60) u124 124),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1789,Z5988,Z1789,Z1789⟩,⟨(R u49 Z2530 49),Z7017,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4215,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1195 u88 88),Z5527,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2096 45),Z6260,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2807,Z7492,Z2807,Z2807⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4559 u103 103),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1404,Z5656,Z1404,Z1404⟩,⟨(R u12 Z2246 12),(R Z6552 u98 98),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3049 u124 124),Z7835,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z618,Z5068,Z618,Z618⟩,⟨(R u29 Z1554 29),Z5810,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2394 45),Z6813,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3455⟩,⟨⟨(R u84 Z969 84),Z5249,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u40 Z1824 40),Z6024,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2588 49),Z7093,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3816,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z5300 u60 60) u124 124),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R (R Z1866 u98 98) u104 104),Z6118,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z7209,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z195 1),Z4388,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1307,(R Z5568 u56 56),Z1307,Z1307⟩,⟨Z2160,Z6378,Z2160,Z2160⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z7585,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z503,Z4619,Z503,Z503⟩,⟨(R u29 Z1472 29),(R (R Z5705 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2312 45),Z6634,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3211⟩,⟨⟨(R Z748 u16 16),(R (R Z5124 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1604,(R (R Z5851 u60 60) u124 124),Z1604,Z1604⟩,⟨(R u49 Z2491 49),Z6863,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1111 24),(R (R Z5440 u60 60) u124 124),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u40 Z1940 40),Z6170,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2731,Z7285,Z2731,Z2731⟩⟩,⟨⟨(R u72 Z277 72),Z4466,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1348,Z5602,Z1348,Z1348⟩,⟨Z2198,Z6432,Z2198,Z2198⟩,⟨Z2979,Z7713,Z2979,Z2979⟩⟩,⟨⟨Z550,(R (R Z4663 u60 60) u124 124),Z550,Z550⟩,⟨(R u93 Z1495 93),Z5738,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2329,Z6690,Z2329,Z2329⟩,Z3325⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5160,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1723,Z5942,Z1723,Z1723⟩,⟨(R u113 Z2517 113),Z6960,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3575⟩⟩,⟨⟨⟨Z88,Z4149,Z88,Z88⟩,⟨(R u24 Z1151 24),Z5497,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u40 Z2031 40),Z6216,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2775,(R Z7356 u98 98),Z2775,Z2775⟩⟩,⟨⟨(R Z322 u8 8),Z4534,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1380,Z5632,Z1380,Z1380⟩,⟨Z2225,Z6516,Z2225,Z2225⟩,⟨(R Z3021 u60 60),(R Z7755 u98 98),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u12 Z573 12),(R (R (R Z4712 u56 56) u60 60) u124 124),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1527 93),(R (R Z5776 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2361 109),Z6768,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3378⟩,⟨⟨Z926,(R (R Z5190 u60 60) u124 124),Z926,Z926⟩,⟨Z1811,Z5996,Z1811,Z1811⟩,⟨(R u113 Z2550 113),Z7054,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4244 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1199 u88 88),(R Z5538 u56 56),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2121 109),Z6270,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2818,Z7513,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z440 65),Z4567,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1409,(R (R Z5660 u60 60) u124 124),Z1409,Z1409⟩,⟨(R u12 Z2257 12),(R Z6560 u98 98),(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5093,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1564 29),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2398 45),Z6833,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3462⟩,⟨⟨Z979,Z5257,Z979,Z979⟩,⟨Z1828,Z6046,Z1828,Z1828⟩,⟨(R u113 Z2602 113),Z7125,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z5307 u56 56) u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1871,(R Z6130 u98 98),Z1871,Z1871⟩,⟨(R u84 Z2664 84),Z7239,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4408 u56 56),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1328,(R Z5573 u56 56),Z1328,Z1328⟩,⟨Z2172,Z6390,Z2172,Z2172⟩,⟨(R u113 Z2927 113),Z7598,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4633 u56 56) u103 103),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1483 29),(R (R Z5714 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2316 109),Z6656,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3258 u128 128)⟩,⟨⟨Z776,(R Z5140 u103 103),Z776,Z776⟩,⟨(R u64 (R u24 Z1621 24) 64),(R Z5859 u56 56),(R u64 (R u24 Z1621 24) 64),(R u64 (R u24 Z1621 24) 64)⟩,⟨(R u49 Z2505 49),Z6876,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1131,(R Z5460 u56 56),Z1131,Z1131⟩,⟨(R (R Z1971 u98 98) u104 104),Z6184,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2754,Z7313,Z2754,Z2754⟩⟩,⟨⟨(R u72 Z288 72),Z4476,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1353,Z5607,Z1353,Z1353⟩,⟨Z2209,Z6440,Z2209,Z2209⟩,⟨Z2991,Z7727,Z2991,Z2991⟩⟩,⟨⟨Z556,(R Z4679 u56 56),Z556,Z556⟩,⟨(R u93 Z1499 93),(R (R Z5744 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2333 45),Z6722,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3333⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1734,Z5960,Z1734,Z1734⟩,⟨Z2522,(R Z6992 u98 98),Z2522,Z2522⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4163,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1158 24),(R (R Z5507 u60 60) u124 124),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R u40 (R Z2053 u8 8) 40) u56 56),Z6238,(R (R u40 (R Z2053 u8 8) 40) u56 56),(R (R u40 (R Z2053 u8 8) 40) u56 56)⟩,⟨Z2780,Z7367,Z2780,Z2780⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4544 u60 60) u124 124),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1385,Z5638,Z1385,Z1385⟩,⟨Z2236,(R Z6534 u98 98),Z2236,Z2236⟩,⟨Z3041,Z7776,Z3041,Z3041⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4724 u60 60) u124 124),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1531 93),(R (R Z5787 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2365 109),Z6773,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3385⟩,⟨⟨Z953,Z5223,Z953,Z953⟩,⟨Z1815,Z6008,Z1815,Z1815⟩,⟨(R u113 Z2557 113),Z7082,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4327,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R Z5543 u103 103),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨Z2136,Z6278,Z2136,Z2136⟩,⟨Z2831,(R Z7522 u98 98),Z2831,Z2831⟩⟩,⟨⟨Z459,(R (R Z4579 u60 60) u124 124),Z459,Z459⟩,⟨Z1413,(R (R Z5677 u60 60) u124 124),Z1413,Z1413⟩,⟨Z2273,Z6576,Z2273,Z2273⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z688,Z5103,Z688,Z688⟩,⟨(R u29 Z1568 29),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2420 109),(R Z6841 u98 98),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3467⟩,⟨⟨(R u84 Z1017 84),(R (R Z5265 u60 60) u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1832,(R Z6064 u98 98),Z1832,Z1832⟩,⟨(R u113 Z2612 113),(R Z7132 u98 98),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3848,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1082 93),(R (R Z5311 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1917 109),Z6142,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u84 Z2673 84),(R Z7248 u98 98),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z244,Z4415,Z244,Z244⟩,⟨Z1335,(R (R (R Z5581 u56 56) u60 60) u124 124),Z1335,Z1335⟩,⟨(R Z2183 u98 98),(R Z6412 u98 98),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u113 Z2939 113),(R Z7688 u98 98),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z511 u76 76),(R (R (R Z4640 u60 60) u103 103) u124 124),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1487 93),(R Z5727 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2320 109),Z6664,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3263⟩,⟨⟨(R u80 Z813 80),(R (R Z5145 u60 60) u124 124),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R (R Z5863 u56 56) u60 60) u124 124),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2509 113),Z6910,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1142 u88 88),(R (R Z5470 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1975 u98 98),(R Z6196 u98 98),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2763,Z7328,Z2763,Z2763⟩⟩,⟨⟨Z293,(R (R Z4504 u60 60) u124 124),Z293,Z293⟩,⟨Z1357,Z5618,Z1357,Z1357⟩,⟨Z2213,(R Z6496 u98 98),Z2213,Z2213⟩,⟨(R Z2995 u124 124),(R Z7737 u98 98),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z560 u76 76),Z4687,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1503 29),(R (R Z5751 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2337 45),Z6748,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3351⟩,⟨⟨(R Z906 u20 20),(R (R Z5175 u60 60) u124 124),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1765,Z5974,Z1765,Z1765⟩,⟨(R u49 Z2526 49),Z7003,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4179 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1190,Z5522,Z1190,Z1190⟩,⟨Z2083,Z6252,Z2083,Z2083⟩,⟨Z2784,Z7381,Z2784,Z2784⟩⟩,⟨⟨(R Z352 u103 103),Z4552,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1395,Z5646,Z1395,Z1395⟩,⟨Z2240,(R Z6544 u98 98),Z2240,Z2240⟩,⟨Z3045,Z7784,Z3045,Z3045⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4731,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1535 93),(R (R Z5799 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2384 45),Z6797,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3434⟩,⟨⟨(R Z960 u20 20),Z5236,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1820,Z6016,Z1820,Z1820⟩,⟨(R u49 Z2577 49),Z7088,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3696⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4347,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u29 Z1255 29),Z5553,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2146,Z6288,Z2146,Z2146⟩,⟨(R Z2837 u103 103),Z7533,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u12 Z471 12),Z4588,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u12 Z1425 12),(R (R Z5690 u60 60) u124 124),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6584,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,(R u64 Z3172 64)⟩,⟨⟨(R Z695 u16 16),(R (R Z5112 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1582 93),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2435,(R Z6845 u98 98),Z2435,Z2435⟩,Z3493⟩,⟨⟨(R u84 Z1024 84),Z5280,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u40 Z1836 40),Z6078,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2616 113),Z7152,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3800,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1035 84),(R (R Z5295 u60 60) u124 124),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1854,Z6106,Z1854,Z1854⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z7202,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u84 Z183 84),Z4383,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 Z1292 93),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2157,Z6368,Z2157,Z2157⟩,⟨(R (R Z2889 u88 88) u104 104),Z7555,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z492,(R (R Z4611 u60 60) u124 124),Z492,Z492⟩,⟨(R u84 Z1450 84),Z5701,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2302 45),Z6594,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z745 u16 16),(R Z5119 u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1593 93),(R Z5848 u56 56),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u80 Z2474 80),Z6852,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3857,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1096 24),(R Z5435 u103 103),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u40 Z1936 40),Z6156,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u113 Z2714 113),Z7273,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z268 u8 8),Z4447,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1345,Z5593,Z1345,Z1345⟩,⟨(R Z2188 u98 98),Z6426,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R Z2969 u60 60),Z7699,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u12 Z519 12),Z4651,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1492 93),(R (R Z5735 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2325 109),Z6680,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u64 (R (R Z3290 u56 56) u60 60) 64)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5150,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5872 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),Z6950,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4138,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1147 u88 88),(R (R (R Z5485 u60 60) u103 103) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u40 Z1987 40),Z6210,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2772,Z7350,Z2772,Z2772⟩⟩,⟨⟨Z317,Z4527,Z317,Z317⟩,⟨Z1368,(R Z5625 u103 103),Z1368,Z1368⟩,⟨Z2220,Z6512,Z2220,Z2220⟩,⟨Z3011,(R Z7750 u98 98),Z3011,Z3011⟩⟩,⟨⟨(R u12 Z567 12),Z4703,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1508 29),(R Z5763 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2358 109),Z6758,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3372⟩,⟨⟨(R u84 Z923 84),Z5186,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1791,(R Z5990 u98 98),Z1791,Z1791⟩,⟨(R u49 Z2531 49),Z7018,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4227,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1196 u88 88),(R (R Z5529 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2110 109),Z6266,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2810 u56 56),Z7494,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z4560 u103 103),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1406,Z5657,Z1406,Z1406⟩,⟨(R u12 Z2249 12),(R Z6554 u98 98),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3050 u124 124),Z7844,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5070 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1555 29),(R (R (R Z5811 u56 56) u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2395 45),(R Z6829 u98 98),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3456⟩,⟨⟨(R u84 Z970 84),Z5253,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u40 Z1825 40),Z6030,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2589 49),Z7119,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3817,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z5302,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R (R Z1867 u98 98) u104 104),Z6120,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z7216,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4390 u103 103),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1321,(R (R Z5569 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2162,Z6379,Z2162,Z2162⟩,⟨Z2893,(R Z7588 u98 98),Z2893,Z2893⟩⟩,⟨⟨Z504,(R Z4623 u103 103),Z504,Z504⟩,⟨(R u29 Z1473 29),(R (R Z5706 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),Z6636,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u64 Z3216 64)⟩,⟨⟨(R u80 Z755 80),Z5126,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1606,(R (R Z5854 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u49 Z2492 49),Z6864,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,Z5447,Z1114,Z1114⟩,⟨Z1943,Z6171,Z1943,Z1943⟩,⟨Z2734,Z7307,Z2734,Z2734⟩⟩,⟨⟨(R u72 Z285 72),Z4467,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1349,Z5603,Z1349,Z1349⟩,⟨Z2199,Z6434,Z2199,Z2199⟩,⟨Z2982,Z7714,Z2982,Z2982⟩⟩,⟨⟨Z551,(R (R Z4664 u60 60) u124 124),Z551,Z551⟩,⟨(R u93 Z1496 93),(R Z5739 u56 56),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2330 45),Z6694,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3326⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5162 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1727,Z5954,Z1727,Z1727⟩,⟨(R u113 Z2518 113),(R Z6982 u98 98),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4151,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1154 24),(R (R Z5500 u60 60) u124 124),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u40 Z2032 40),Z6218,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2776,(R Z7357 u98 98),Z2776,Z2776⟩⟩,⟨⟨(R Z323 u8 8),(R Z4540 u56 56),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1381,Z5633,Z1381,Z1381⟩,⟨Z2230,Z6518,Z2230,Z2230⟩,⟨(R Z3023 u60 60),(R Z7756 u98 98),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4718 u56 56),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1528 93),(R (R Z5780 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2362 109),(R Z6769 u98 98),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3380⟩,⟨⟨Z927,(R (R Z5191 u60 60) u124 124),Z927,Z927⟩,⟨(R Z1812 u103 103),Z6002,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2552 113),Z7055,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4247,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1203 24),(R (R Z5539 u60 60) u124 124),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2122 109),Z6272,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2820,Z7515,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z441 65),Z4568,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1410,(R Z5664 u103 103),Z1410,Z1410⟩,⟨(R u12 Z2260 12),(R Z6562 u98 98),(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5096,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1565 29),(R Z5823 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2409 109),Z6834,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3463⟩,⟨⟨Z980,Z5262,Z980,Z980⟩,⟨(R u40 Z1829 40),Z6050,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2603 113),(R Z7128 u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1070 93),(R Z5308 u56 56),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z1873 45),(R Z6132 u98 98),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2666,Z7241,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4410 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1329,(R (R Z5574 u60 60) u124 124),Z1329,Z1329⟩,⟨Z2174,Z6406,Z2174,Z2174⟩,⟨(R u113 Z2928 113),Z7599,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4636 u56 56) u103 103),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1484 93),Z5719,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2317 109),Z6658,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5141,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u64 (R u24 Z1624 24) 64),(R (R Z5860 u60 60) u124 124),(R u64 (R u24 Z1624 24) 64),(R u64 (R u24 Z1624 24) 64)⟩,⟨(R u113 Z2506 113),Z6887,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1138,(R (R Z5461 u60 60) u124 124),Z1138,Z1138⟩,⟨(R (R Z1972 u98 98) u104 104),Z6190,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R Z2755 u56 56),Z7314,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u72 Z289 72),Z4491,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1354,Z5608,Z1354,Z1354⟩,⟨Z2210,Z6442,Z2210,Z2210⟩,⟨Z2992,(R Z7734 u98 98),Z2992,Z2992⟩⟩,⟨⟨Z557,(R (R Z4682 u60 60) u124 124),Z557,Z557⟩,⟨Z1500,(R (R (R Z5747 u56 56) u60 60) u124 124),Z1500,Z1500⟩,⟨(R u45 Z2334 45),(R Z6738 u98 98),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3335⟩,⟨⟨Z883,Z5172,Z883,Z883⟩,⟨Z1735,Z5962,Z1735,Z1735⟩,⟨(R u49 Z2523 49),(R Z6994 u98 98),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4167,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1167,Z5516,Z1167,Z1167⟩,⟨(R (R u40 (R Z2054 u8 8) 40) u56 56),Z6242,(R (R u40 (R Z2054 u8 8) 40) u56 56),(R (R u40 (R Z2054 u8 8) 40) u56 56)⟩,⟨Z2781,Z7378,Z2781,Z2781⟩⟩,⟨⟨(R u72 Z331 72),Z4547,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1389,(R (R Z5640 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2237,(R Z6536 u98 98),Z2237,Z2237⟩,⟨Z3042,Z7777,Z3042,Z3042⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4726 u60 60) u124 124),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1532 93),(R Z5790 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2381,Z6774,Z2381,Z2381⟩,Z3390⟩,⟨⟨(R Z957 u20 20),(R Z5227 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1817 u103 103),Z6010,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2574 u98 98),Z7084,(R Z2574 u98 98),(R Z2574 u98 98)⟩,Z3689⟩⟩,⟨⟨⟨Z139,Z4334,Z139,Z139⟩,⟨(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R Z5547 u56 56),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56)⟩,⟨Z2138,Z6280,Z2138,Z2138⟩,⟨(R Z2834 u103 103),(R Z7524 u98 98),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4580 u60 60) u124 124),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1414,(R Z5682 u103 103),Z1414,Z1414⟩,⟨Z2279,Z6578,Z2279,Z2279⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z692 u16 16),Z5104,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1569 29),(R Z5831 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2421 109),(R Z6842 u98 98),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3488⟩,⟨⟨(R u84 Z1018 84),Z5267,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1833,Z6066,Z1833,Z1833⟩,⟨(R u113 Z2613 113),(R Z7133 u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3850,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1083 93),Z5422,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1920 u103 103),Z6146,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2675 u124 124),(R Z7251 u98 98),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z247,Z4418,Z247,Z247⟩,⟨Z1337,(R Z5582 u56 56),Z1337,Z1337⟩,⟨(R Z2184 u98 98),Z6414,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2942,(R Z7690 u98 98),Z2942,Z2942⟩⟩,⟨⟨Z512,(R Z4643 u103 103),Z512,Z512⟩,⟨(R u93 Z1488 93),(R (R Z5728 u56 56) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2321 109),Z6666,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5146,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5866 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),Z6921,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3888,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1143 u88 88),(R Z5473 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z1976 u98 98) u104 104),Z6198,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2764,Z7330,Z2764,Z2764⟩⟩,⟨⟨Z298,Z4507,Z298,Z298⟩,⟨Z1358,Z5619,Z1358,Z1358⟩,⟨Z2214,Z6498,Z2214,Z2214⟩,⟨(R Z2996 u124 124),(R Z7738 u98 98),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z561 u76 76),Z4691,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1504 29),Z5754,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2338 45),Z6753,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3352⟩,⟨⟨(R Z907 u20 20),Z5177,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1770,Z5978,Z1770,Z1770⟩,⟨(R u49 Z2527 49),Z7004,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4180 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1191,(R Z5524 u103 103),Z1191,Z1191⟩,⟨(R u45 Z2084 45),(R Z6254 u98 98),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2785,Z7390,Z2785,Z2785⟩⟩,⟨⟨(R u72 Z380 72),Z4553,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1396,(R (R (R Z5647 u56 56) u60 60) u124 124),Z1396,Z1396⟩,⟨Z2241,(R Z6546 u98 98),Z2241,Z2241⟩,⟨(R Z3046 u124 124),Z7789,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4732,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1536 93),(R (R Z5804 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2385 45),(R Z6808 u98 98),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3451⟩,⟨⟨Z962,Z5242,Z962,Z962⟩,⟨Z1821,Z6018,Z1821,Z1821⟩,⟨(R u49 Z2578 49),Z7089,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u84 (R u72 Z173 72) 84),(R (R Z4358 u60 60) u124 124),(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1278,(R Z5555 u56 56),Z1278,Z1278⟩,⟨Z2150,Z6350,Z2150,Z2150⟩,⟨(R Z2838 u103 103),Z7534,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4590 u103 103),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5693,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6586,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3183⟩,⟨⟨Z696,Z5114,Z696,Z696⟩,⟨(R u93 Z1583 93),(R (R (R Z5836 u60 60) u103 103) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u64 (R u40 Z2443 40) 64),(R Z6846 u98 98),(R u64 (R u40 Z2443 40) 64),(R u64 (R u40 Z2443 40) 64)⟩,Z3495⟩,⟨⟨(R u84 Z1025 84),(R (R Z5282 u60 60) u124 124),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u40 Z1837 40),Z6082,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2617 113),Z7154,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3811,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1036 84) u88 88),Z5298,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1864,Z6108,Z1864,Z1864⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z7205 u98 98),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z4384,(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨(R u93 Z1293 93),(R Z5564 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2158,Z6374,Z2158,Z2158⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z7559,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z495,(R (R Z4612 u60 60) u124 124),Z495,Z495⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R (R Z5702 u56 56) u60 60) u124 124),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2306 45),Z6596,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z746 u16 16),Z5121,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1594 93),(R Z5849 u56 56),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6853,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3503⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨(R u24 Z1107 24),Z5436,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u40 Z1937 40),Z6162,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2719 113),Z7274,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4458 u60 60) u124 124),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1346,(R (R Z5595 u60 60) u124 124),Z1346,Z1346⟩,⟨Z2189,Z6428,Z2189,Z2189⟩,⟨(R Z2972 u60 60),Z7701,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4659 u56 56),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1493 93),Z5736,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),Z6681,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3319⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5154 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5875,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),Z6952,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4147,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1148,(R (R Z5491 u60 60) u124 124),Z1148,Z1148⟩,⟨Z1996,Z6212,Z1996,Z1996⟩,⟨Z2773,(R Z7353 u98 98),Z2773,Z2773⟩⟩,⟨⟨Z320,Z4528,Z320,Z320⟩,⟨Z1369,(R Z5627 u103 103),Z1369,Z1369⟩,⟨Z2223,Z6514,Z2223,Z2223⟩,⟨Z3016,(R Z7751 u98 98),Z3016,Z3016⟩⟩,⟨⟨(R u12 Z568 12),(R (R (R Z4710 u56 56) u60 60) u124 124),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1509 29),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2359 109),Z6759,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3373⟩,⟨⟨(R u84 Z924 84),(R (R (R Z5187 u56 56) u60 60) u124 124),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1799,(R Z5992 u98 98),Z1799,Z1799⟩,⟨(R u49 Z2532 49),Z7029,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4242 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1197 u88 88),Z5533,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2115 109),Z6267,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2815,Z7495,Z2815,Z2815⟩⟩,⟨⟨Z406,Z4563,Z406,Z406⟩,⟨Z1407,Z5658,Z1407,Z1407⟩,⟨(R u12 Z2251 12),(R Z6556 u98 98),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3051,Z7846,Z3051,Z3051⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5071,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),(R (R Z5814 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2396 45),Z6830,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3458⟩,⟨⟨(R u84 Z971 84),(R Z5254 u56 56),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1826,Z6034,Z1826,Z1826⟩,⟨(R u49 Z2590 49),Z7121,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3818,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z5304 u60 60) u124 124),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R Z1869 u104 104),Z6126,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2660,(R Z7217 u98 98),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z221 65),(R Z4392 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1322,Z5571,Z1322,Z1322⟩,⟨Z2165,Z6382,Z2165,Z2165⟩,⟨(R u49 Z2895 49),(R Z7590 u98 98),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z505,(R Z4624 u103 103),Z505,Z505⟩,⟨(R u29 Z1476 29),(R Z5709 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2314 109),Z6638,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3237⟩,⟨⟨(R u80 Z756 80),Z5127,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u64 Z1613 64),(R (R (R Z5857 u56 56) u60 60) u124 124),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u49 Z2495 49),Z6866,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1120,(R (R Z5451 u60 60) u124 124),Z1120,Z1120⟩,⟨Z1949,Z6178,Z1949,Z1949⟩,⟨Z2742,Z7309,Z2742,Z2742⟩⟩,⟨⟨(R u72 Z286 72),Z4470,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1350,(R Z5604 u56 56),Z1350,Z1350⟩,⟨Z2204,Z6436,Z2204,Z2204⟩,⟨Z2989,Z7715,Z2989,Z2989⟩⟩,⟨⟨Z554,Z4667,Z554,Z554⟩,⟨(R u93 Z1497 93),(R (R Z5740 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2331 45),Z6696,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3327⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5163,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1730,Z5956,Z1730,Z1730⟩,⟨(R u113 Z2519 113),Z6985,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4160 u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1155 24),(R (R (R Z5503 u56 56) u60 60) u124 124),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u40 Z2035 40),Z6220,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2777,Z7363,Z2777,Z2777⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4542 u60 60) u124 124),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1383,(R (R Z5635 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2231,Z6520,Z2231,Z2231⟩,⟨Z3037,(R Z7757 u98 98),Z3037,Z3037⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4722 u60 60) u124 124),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1529 93),(R (R (R Z5783 u56 56) u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2363 109),Z6770,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3382⟩,⟨⟨Z934,Z5213,Z934,Z934⟩,⟨(R Z1813 u103 103),Z6004,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2553 113),Z7057,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4314,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),Z5541,(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨(R u109 Z2128 109),Z6274,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2822,Z7516,Z2822,Z2822⟩⟩,⟨⟨(R u65 Z447 65),(R Z4575 u56 56),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1411,(R (R Z5669 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2269,(R Z6564 u98 98),Z2269,Z2269⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5099 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1566 29),(R (R Z5824 u56 56) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2411 109),Z6836,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3464⟩,⟨⟨Z981,Z5263,Z981,Z981⟩,⟨(R u40 Z1830 40),Z6058,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2604 113),(R Z7130 u98 98),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3843,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1076 93),(R Z5309 u56 56),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),Z6134,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u84 Z2667 84),Z7243,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4411 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1330,Z5575,Z1330,Z1330⟩,⟨Z2175,Z6408,Z2175,Z2175⟩,⟨(R u113 Z2933 113),Z7612,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z509 u76 76),(R (R (R Z4638 u60 60) u103 103) u124 124),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1485 93),(R (R Z5722 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),Z6660,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5142,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u80 Z1638 80),(R (R Z5861 u60 60) u124 124),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2507 113),Z6901,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1139,Z5462,Z1139,Z1139⟩,⟨(R (R Z1973 u98 98) u104 104),Z6191,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R Z2757 u56 56),Z7323,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z290,(R Z4500 u56 56),Z290,Z290⟩,⟨Z1355,Z5610,Z1355,Z1355⟩,⟨Z2211,Z6444,Z2211,Z2211⟩,⟨(R Z2993 u124 124),(R Z7735 u98 98),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z558,(R (R Z4683 u60 60) u124 124),Z558,Z558⟩,⟨(R u29 Z1501 29),(R Z5748 u56 56),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2335 45),Z6739,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3337⟩,⟨⟨(R Z904 u20 20),Z5173,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1736,Z5966,Z1736,Z1736⟩,⟨(R u49 Z2524 49),(R Z6995 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4175 u56 56),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1174,(R (R Z5518 u60 60) u124 124),Z1174,Z1174⟩,⟨(R (R u40 (R Z2055 u8 8) 40) u56 56),Z6244,(R (R u40 (R Z2055 u8 8) 40) u56 56),(R (R u40 (R Z2055 u8 8) 40) u56 56)⟩,⟨Z2782,Z7379,Z2782,Z2782⟩⟩,⟨⟨(R u72 Z332 72),Z4548,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1392,Z5642,Z1392,Z1392⟩,⟨Z2238,(R Z6542 u98 98),Z2238,Z2238⟩,⟨Z3043,Z7778,Z3043,Z3043⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4727 u60 60) u124 124),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1533 93),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2382,Z6795,Z2382,Z2382⟩,Z3432⟩,⟨⟨(R Z958 u20 20),Z5230,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1818,Z6012,Z1818,Z1818⟩,⟨Z2575,(R Z7085 u98 98),Z2575,Z2575⟩,Z3690⟩⟩,⟨⟨⟨Z141,Z4336,Z141,Z141⟩,⟨(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R Z5548 u60 60) u124 124),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56)⟩,⟨Z2139,Z6282,Z2139,Z2139⟩,⟨Z2835,(R Z7525 u98 98),Z2835,Z2835⟩⟩,⟨⟨Z466,Z4583,Z466,Z466⟩,⟨(R u12 Z1416 12),(R (R Z5683 u56 56) u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2290 u76 76),Z6580,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3158⟩,⟨⟨(R Z693 u16 16),(R Z5107 u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1580 93),(R (R (R (R Z5832 u56 56) u60 60) u103 103) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2424 109),(R Z6843 u98 98),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3489⟩,⟨⟨(R u84 Z1019 84),(R (R Z5274 u60 60) u124 124),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1834,Z6068,Z1834,Z1834⟩,⟨(R u113 Z2614 113),Z7138,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3852,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1088 93),(R Z5423 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1924,Z6148,Z1924,Z1924⟩,⟨(R u49 Z2682 49),(R Z7252 u98 98),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z255,Z4422,Z255,Z255⟩,⟨Z1342,(R (R Z5584 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2185,Z6416,Z2185,Z2185⟩,⟨Z2946,(R Z7691 u98 98),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z513 12),(R Z4644 u103 103),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1489 93),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),Z6668,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u64 Z3268 64)⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5147,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5867 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),Z6925,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4123,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1144 u88 88),Z5474,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u40 Z1978 40),Z6200,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2768,(R Z7343 u98 98),Z2768,Z2768⟩⟩,⟨⟨Z300,Z4510,Z300,Z300⟩,⟨Z1359,Z5620,Z1359,Z1359⟩,⟨Z2217,Z6500,Z2217,Z2217⟩,⟨Z2997,(R Z7739 u98 98),Z2997,Z2997⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4698 u60 60) u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1505 29),(R Z5757 u56 56),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2339 45),(R Z6754 u98 98),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3353⟩,⟨⟨(R u84 Z920 84),(R (R Z5180 u60 60) u124 124),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1786,Z5980,Z1786,Z1786⟩,⟨(R u49 Z2528 49),Z7005,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4183,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1192,Z5525,Z1192,Z1192⟩,⟨(R u45 Z2089 45),(R Z6256 u98 98),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2786,Z7490,Z2786,Z2786⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4556,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1401,(R (R Z5650 u60 60) u124 124),Z1401,Z1401⟩,⟨Z2242,(R Z6548 u98 98),Z2242,Z2242⟩,⟨(R Z3047 u124 124),Z7819,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z5062,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1552,(R (R Z5808 u60 60) u124 124),Z1552,Z1552⟩,⟨(R u45 Z2386 45),Z6809,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3452⟩,⟨⟨(R u84 Z967 84),(R (R Z5244 u60 60) u124 124),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1822,Z6020,Z1822,Z1822⟩,⟨(R u49 Z2579 49),Z7090,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z4360 u60 60) u124 124),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u93 Z1281 93),(R (R Z5556 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2151,Z6358,Z2151,Z2151⟩,⟨(R Z2839 u103 103),Z7537,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u12 Z475 12),Z4599,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1440,(R Z5694 u56 56),Z1440,Z1440⟩,⟨(R (R Z2294 u76 76) u124 124),Z6588,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3202⟩,⟨⟨(R u80 Z708 80),Z5116,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1590 93),(R (R Z5840 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u64 (R u40 Z2449 40) 64),Z6849,(R u64 (R u40 Z2449 40) 64),(R u64 (R u40 Z2449 40) 64)⟩,Z3496⟩,⟨⟨(R u84 Z1029 84),(R (R Z5288 u56 56) u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1838,Z6086,Z1838,Z1838⟩,⟨Z2626,Z7165,Z2626,Z2626⟩,Z3794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31340 ok31340)
