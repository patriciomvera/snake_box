import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s38134 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 7674638245168773726220) (lf 57349)) (node (lf 1466531) (lf 11677319203) (lf 1466531) (lf 1466531)) (node (lf 8389107757) (lf 1008918477992099916) (lf 8389107757) (lf 8389107757)) (node (lf 1040479) (lf 1098963530759962638) (lf 1040479) (lf 1040479))) (node (node (lf 1155085) (lf 3473723) (lf 8560172037099036901396) (lf 1155085)) (node (lf 1417261) (lf 9297870661063897497616) (lf 1417261) (lf 1417261)) (node (lf 1026937276696404162) (lf 9371864819434403758126) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 909415) (lf 1130534359360454692) (lf 909415) (lf 909415))) (node (node (lf 79724190736521) (lf 3277173) (lf 6789194543922755797030) (lf 79724190736521)) (node (lf 35737416605713) (lf 819747501627588636) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707854107422429315212) (lf 9371954901322555981888) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986913395) (lf 1130538759554515012) (lf 7986913395) (lf 7986913395))) (node (node (lf 188425) (lf 1008913529384468508) (lf 9076734940747651481668) (lf 188425)) (node (lf 93696104730989123407855638) (lf 100066161770526) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104422856248672278) (lf 1130517864806744072) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1024123) (lf 8781316786604770230280) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2483101701) (lf 3277077) (lf 6051207674188580175886) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 1008911880586788928) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362592287) (lf 7084360466799689891884) (lf 4362592287) (lf 4362592287)) (node (lf 17248821457) (lf 1130517865612050452) (lf 17248821457) (lf 17248821457))) (node (node (lf 112710479126669) (lf 3342663) (lf 8781397859094644441110) (lf 112710479126669)) (node (lf 97318390292621) (lf 7084333429808762830864) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874249) (lf 105565196386356) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621353597059760200) (lf 1071947981182058534) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1204243) (lf 3506557) (lf 8560118009296671146032) (lf 1204243)) (node (lf 864788446912544936) (lf 7084369465202851627036) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6510223433) (lf 138552156323916) (lf 6510223433) (lf 6510223433)) (node (lf 13724904574675183108148) (lf 1071984265065775208) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1946329101) (lf 954852741804097566) (lf 8781713142954398154832) (lf 1946329101)) (node (lf 9076626847213796245654) (lf 117658348077086) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159665344712) (lf 1130484879725854732) (lf 123159665344712) (lf 123159665344712)) (node (lf 114852565098911132447113276) (lf 7674638242969750470664) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 188423) (lf 3211559) (lf 7674638246268285353998) (lf 188423)) (node (lf 92919941079177) (lf 1008918479804039244) (lf 92919941079177) (lf 92919941079177)) (node (lf 17114325167) (lf 8265060173910305767468) (lf 17114325167) (lf 17114325167)) (node (lf 1990891) (lf 828747553654112278) (lf 1990891) (lf 1990891))) (node (node (lf 87420906365063) (lf 3359063) (lf 8560226081394077073430) (lf 87420906365063)) (node (lf 8707709974640019669132) (lf 7822284257551779889168) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 105565330604086) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 1130531061630828592) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516339626131) (lf 107213659176976) (lf 9445669811227397324848) (lf 99516339626131)) (node (lf 64324987412517) (lf 7822338307344378200092) (lf 64324987412517) (lf 64324987412517)) (node (lf 7718232147) (lf 85221547401228) (lf 7718232147) (lf 7718232147)) (node (lf 69826975031351) (lf 1153051255569743899) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 855771350710796430) (lf 105564391891008) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12416622761) (lf 11678318638) (lf 12416622761) (lf 12416622761)) (node (lf 2056403) (lf 1130531059214909452) (lf 2056403) (lf 2056403)) (node (lf 9445881521099734106334) (lf 9445615746041636225032) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 110512261177481) (lf 3244337) (lf 6789077440436839301140) (lf 110512261177481)) (node (lf 128104984289417) (lf 756690508969115664) (lf 128104984289417) (lf 128104984289417)) (node (lf 1614019) (lf 7896026214343152943150) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 1153059503383511062) (lf 15906709733) (lf 15906709733))) (node (node (lf 1140973577) (lf 3195235) (lf 7674638258362913259556) (lf 1140973577)) (node (lf 97318524477583) (lf 138548129792016) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082885) (lf 109964048269376) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413930401964) (lf 1071957876786708536) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 47832447049751) (lf 1144021517400522768) (lf 9002947957855609290808) (lf 47832447049751)) (node (lf 103915996881045) (lf 918826693564137502) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916693) (lf 1130481580922486792) (lf 14295916693) (lf 14295916693)) (node (lf 17249001705) (lf 8707493781512778776584) (lf 17249001705) (lf 17249001705))) (node (node (lf 532509) (lf 878297596391964716) (lf 532509) (lf 532509)) (node (lf 1466539) (lf 12215189558) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 747682759824424974) (lf 15101305037) (lf 15101305037)) (node (lf 17249067201) (lf 9445804897225986129928) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1138823) (lf 3211529) (lf 7674728317161321299980) (lf 1138823)) (node (lf 10773348923200854310916) (lf 12080930868) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953559197) (lf 1008922876038611028) (lf 12953559197) (lf 12953559197)) (node (lf 17114603743) (lf 698140415546802196) (lf 17114603743) (lf 17114603743))) (node (node (lf 42333143965709) (lf 3375425) (lf 8781587009179482718228) (lf 42333143965709)) (node (lf 26941055082509) (lf 810740301567524880) (lf 26941055082509) (lf 26941055082509)) (node (lf 712711) (lf 9371909855430677545006) (lf 712711) (lf 712711)) (node (lf 843815) (lf 1153059504323035172) (lf 843815) (lf 843815))) (node (node (lf 114908697059465) (lf 3252619) (lf 7674728331454972461094) (lf 114908697059465)) (node (lf 1369129474381414416) (lf 954855490448949276) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 909393) (lf 112163608428616) (lf 909393) (lf 909393)) (node (lf 16443662515) (lf 1130531063778312272) (lf 16443662515) (lf 16443662515))) (node (node (lf 466965) (lf 1135014318951071772) (lf 9003056050843736145988) (lf 466965)) (node (lf 105015777091751) (lf 7822284265248361283614) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577650839) (lf 1130533257969762312) (lf 16577650839) (lf 16577650839)) (node (lf 2072827) (lf 7231799291609604079624) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4630618117) (lf 3522845) (lf 6125057700878335901710) (lf 4630618117)) (node (lf 100616656707719) (lf 1135012670153392192) (lf 100616656707719) (lf 100616656707719)) (node (lf 8523341879) (lf 9297969755648862617644) (lf 8523341879) (lf 8523341879)) (node (lf 827427) (lf 1130533258775068692) (lf 827427) (lf 827427))) (node (node (lf 918820095555379338) (lf 3457357) (lf 8781442895090918227990) (lf 918820095555379338)) (node (lf 103915728511141) (lf 95667175669776) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455598217) (lf 109963242962996) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257833) (lf 1107976778201088038) (lf 15638257833) (lf 15638257833))) (node (node (lf 12013707411) (lf 3408255) (lf 9076626843361478115376) (lf 12013707411)) (node (lf 864788446778294416) (lf 100066027552796) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 44535388905489) (lf 9371954912317672259668) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104664576181) (lf 1108013062084804712) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 121508719730837) (lf 1008913529518686238) (lf 9076897076931306881104) (lf 121508719730837)) (node (lf 35737953558581) (lf 783720904437121068) (lf 35737953558581) (lf 35737953558581)) (node (lf 680011) (lf 1130493675819008012) (lf 680011) (lf 680011)) (node (lf 9445872513900345000124) (lf 7231952413996934955016) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11208302727) (lf 3326247) (lf 8560172033800502018062) (lf 11208302727)) (node (lf 128104984289447) (lf 14228676692) (lf 128104984289447) (lf 128104984289447)) (node (lf 70922862534705) (lf 117659287601196) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990819) (lf 936833944711200790) (lf 1990819) (lf 1990819))) (node (node (lf 96217938911367) (lf 3391835) (lf 9076734915458884042774) (lf 96217938911367)) (node (lf 26941189316623) (lf 9298023783451228373008) (lf 26941189316623) (lf 26941189316623)) (node (lf 42336231399437) (lf 8265060179407863906358) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792478797) (lf 1130534360165761072) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 98966516703378) (lf 878297594512916496) (lf 9445795912016963928112) (lf 98966516703378)) (node (lf 64324987297813) (lf 7896161312436369653788) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309182611) (lf 96767426125872) (lf 16309182611) (lf 16309182611)) (node (lf 16577880247) (lf 1130537662861443182) (lf 16577880247) (lf 16577880247))) (node (node (lf 8191210140077751713934) (lf 109964250382408) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 516147) (lf 864790095776448564) (lf 516147) (lf 516147)) (node (lf 9224371956932425629850) (lf 1130534357749841932) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9408965512754617893054) (lf 9002947931467330224136) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 109962438189190) (lf 3424565) (lf 8707538824106122330132) (lf 109962438189190)) (node (lf 8560081976655523119240) (lf 7379400270195359711248) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 46734412161093) (lf 7527136368864564609070) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 1130504672546062372) (lf 16443613413) (lf 16443613413))) (node (node (lf 5435957263) (lf 3260777) (lf 7674728330355460833316) (lf 5435957263)) (node (lf 131403384971407) (lf 6420178592157042720796) (lf 131403384971407) (lf 131403384971407)) (node (lf 112713566560397) (lf 8265060184905422045248) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735147) (lf 1153022670079524920) (lf 8523735147) (lf 8523735147))) (node (node (lf 100615985488007) (lf 107213659275292) (lf 9076843020541638803512) (lf 100615985488007)) (node (lf 9002857885867424759956) (lf 7527046288075924013086) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832803989) (lf 1130485978969063432) (lf 14832803989) (lf 14832803989)) (node (lf 16577798329) (lf 7674485120582419595272) (lf 16577798329) (lf 16577798329))) (node (node (lf 6510092317) (lf 900827139401121836) (lf 6510092317) (lf 6510092317)) (node (lf 2056363) (lf 1008911880922333248) (lf 2056363) (lf 2056363)) (node (lf 16980353237) (lf 1130504671069667342) (lf 16980353237) (lf 16980353237)) (node (lf 141304224555201) (lf 6493893502061884063756) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1204363) (lf 3457291) (lf 8781587004781436207116) (lf 1204363)) (node (lf 125906229469349) (lf 12215148598) (lf 125906229469349) (lf 125906229469349)) (node (lf 16980091061) (lf 15033761888) (lf 16980091061) (lf 16980091061)) (node (lf 17114587295) (lf 747682760227078164) (lf 17114587295) (lf 17114587295))) (node (node (lf 81000833945388945089052676) (lf 3178821) (lf 8781695095570539806740) (lf 81000833945388945089052676)) (node (lf 33538124849165) (lf 918826692624613392) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047028805) (lf 138550143057966) (lf 7047028805) (lf 7047028805)) (node (lf 16577847527) (lf 882796796832153638) (lf 16577847527) (lf 16577847527))) (node (node (lf 114910844559501) (lf 3449251) (lf 8781587019075087368230) (lf 114910844559501)) (node (lf 106114751783081) (lf 7895981168451274506268) (lf 106114751783081) (lf 106114751783081)) (node (lf 909407) (lf 138551887888456) (lf 909407) (lf 909407)) (node (lf 2007157) (lf 1130534362313244752) (lf 2007157) (lf 2007157))) (node (node (lf 237595) (lf 774708756708950046) (lf 9076861041537218084932) (lf 237595)) (node (lf 135802102669463) (lf 9298023791147809767454) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430150857) (lf 1130537656016338952) (lf 14430150857) (lf 14430150857)) (node (lf 2072701) (lf 8781325793804024987656) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1105927) (lf 3490079) (lf 7674584203072756809742) (lf 1105927)) (node (lf 127005875364007) (lf 918844288233209928) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575607) (lf 100067101294636) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 1130538756333289492) (lf 1925349) (lf 1925349))) (node (node (lf 25840603766799) (lf 3408207) (lf 8707691947592964833302) (lf 25840603766799)) (node (lf 130304007577741) (lf 7527082309176361648144) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638077641) (lf 116560312827956) (lf 15638077641) (lf 15638077641)) (node (lf 1049465172316979368) (lf 828759098861748272) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 8707746005082144538672) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 7896071240443822080028) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556881) (lf 138552827412566) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443547829) (lf 1071986464089030764) (lf 16443547829) (lf 16443547829))) (node (node (lf 990895282651873420) (lf 1135014319085289502) (lf 9076897090125446414440) (lf 990895282651873420)) (node (lf 1405158271937331252) (lf 918828893258481708) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1827037) (lf 1130500272888872972) (lf 1827037) (lf 1827037)) (node (lf 70927023792239) (lf 8781478916191355863048) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 747680011046158471) (lf 3506477) (lf 8781587005880947834894) (lf 747680011046158471)) (node (lf 101716705222821) (lf 15033983072) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115691389105) (lf 139649520484396) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852597349) (lf 1062934734277804054) (lf 7852597349) (lf 7852597349))) (node (node (lf 783713206245908618) (lf 3539291) (lf 9076843001849941131286) (lf 783713206245908618)) (node (lf 34637770711055) (lf 112159850332176) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928820162573) (lf 117659958689846) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639725) (lf 1130538758212337712) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 116560313417877) (lf 900827137522073616) (lf 8560172056890246201400) (lf 116560313417877)) (node (lf 101716973740181) (lf 123155772080156) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135158293) (lf 129752774959212) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 1130538762775740532) (lf 16577781943) (lf 16577781943))) (node (node (lf 6509813789) (lf 117660831776854) (lf 6509813789) (lf 6509813789)) (node (lf 1548467) (lf 1008905283852566580) (lf 1548467) (lf 1548467)) (node (lf 8389402717) (lf 1130538755796418572) (lf 8389402717) (lf 8389402717)) (node (lf 70927023611969) (lf 8781695088973470040072) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1006739467) (lf 3408183) (lf 6789194534027151147028) (lf 1006739467)) (node (lf 1400875) (lf 756691608480759824) (lf 1400875) (lf 1400875)) (node (lf 11953940561512800755716) (lf 105564793733166) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16443547813) (lf 936838892849070116) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361882121) (lf 3195245) (lf 8781587017975575740452) (lf 44531361882121)) (node (lf 8781505959783715651750) (lf 7526983236581629083676) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724033677) (lf 7896161332227578953792) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773485231) (lf 1044942876092203076) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 963857191810515078) (lf 810737553593761820) (lf 9076861034940148318264) (lf 963857191810515078)) (node (lf 1499191) (lf 95668115193886) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 1130494775062216712) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248985273) (lf 5534689829625983565832) (lf 17248985273) (lf 17248985273))) (node (node (lf 6510092305) (lf 11544059948) (lf 6510092305) (lf 6510092305)) (node (lf 4362575925) (lf 918844286421270600) (lf 4362575925) (lf 4362575925)) (node (lf 16980353181) (lf 1130517865209397262) (lf 16980353181) (lf 16980353181)) (node (lf 3187075) (lf 5534689831825006821388) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597587) (lf 3293453) (lf 9076861010750892507148) (lf 1597587)) (node (lf 1026919682631049378) (lf 918839888039215168) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 9298023808193998979228) (lf 17047027838) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101321425) (lf 1130504671472320532) (lf 15101321425) (lf 15101321425))) (node (node (lf 112709673787531) (lf 3342661) (lf 9445804903823055896596) (lf 112709673787531)) (node (lf 90673421238059478307651596) (lf 7084324422609508073488) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047028745) (lf 100067638165556) (lf 7047028745) (lf 7047028745)) (node (lf 1908841) (lf 1044926383417786406) (lf 1908841) (lf 1908841))) (node (node (lf 7674638247921714299016) (lf 3391869) (lf 9076861025044543668262) (lf 7674638247921714299016)) (node (lf 97318390276241) (lf 7527055294175667142684) (lf 97318390276241) (lf 97318390276241)) (node (lf 1712209) (lf 117661435084876) (lf 1712209) (lf 1712209)) (node (lf 68727329169461) (lf 1130538760359821392) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1302683) (lf 864780749256523806) (lf 8707908152260916215888) (lf 1302683)) (node (lf 135801968320663) (lf 112160789856286) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101239497) (lf 1153059502443986952) (lf 15101239497) (lf 15101239497)) (node (lf 68727329366077) (lf 7674584199774221926408) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1543626759) (lf 3260709) (lf 9076536752677232869390) (lf 1543626759)) (node (lf 8486322021408760414342) (lf 13423370312) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819292335) (lf 105564659515436) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 747682760361295894) (lf 1925351) (lf 1925351))) (node (node (lf 3154370575) (lf 3375445) (lf 8707745990788493377558) (lf 3154370575)) (node (lf 6936768500368374268044) (lf 8264961079325340647440) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044949476249731208) (lf 138550545711156) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 109412288176133265261412394) (lf 1130511270421233712) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5704491029) (lf 878287698908119056) (lf 8560226095687728234544) (lf 5704491029)) (node (lf 8929043885775664726162) (lf 7527172387765978988572) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123159329734800) (lf 9372081019704308629600) (lf 123159329734800) (lf 123159329734800)) (node (lf 9298262528114529304756) (lf 1108015258624950299) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 86441664369572064459407374) (lf 95668787241006) (lf 9076897092324469669996) (lf 86441664369572064459407374)) (node (lf 12953526455) (lf 864786797241565230) (lf 12953526455) (lf 12953526455)) (node (lf 1827027) (lf 1130511268005314572) (lf 1827027) (lf 1827027)) (node (lf 115457138711704186634616894) (lf 8707745983091911983112) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 9740205138888510980100) (lf 3506479) (lf 9076842997451894620174) (lf 9740205138888510980100)) (node (lf 128105521160357) (lf 17046683683) (lf 128105521160357) (lf 128105521160357)) (node (lf 1153027620231151800) (lf 8264952088618760306734) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693605) (lf 1098963531296833558) (lf 7315693605) (lf 7315693605))) (node (node (lf 9346855575561) (lf 3473761) (lf 9076870023447705403414) (lf 9346855575561)) (node (lf 91277957943850287122169870) (lf 117657408552976) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827885064449117683724) (lf 138550679928886) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127393965) (lf 1130517868027969592) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5838921751) (lf 9663963152) (lf 9445615772429915291704) (lf 5838921751)) (node (lf 103916265447573) (lf 783718704742776862) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544200348022960848916) (lf 135250333098102) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17249001717) (lf 5460866824533992112136) (lf 17249001717) (lf 17249001717))) (node (node (lf 4362330129) (lf 1597608) (lf 4362330129) (lf 4362330129)) (node (lf 1564851) (lf 918834390816620598) (lf 1564851) (lf 1564851)) (node (lf 8389369933) (lf 1130485979371716622) (lf 8389369933) (lf 8389369933)) (node (lf 17249067261) (lf 9003074032256896827400) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 13624254603) (lf 3178809) (lf 8560117993903508357140) (lf 13624254603)) (node (lf 15772000427) (lf 7379409277394614468624) (lf 15772000427) (lf 15772000427)) (node (lf 125908377247941) (lf 7822338317239982850094) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 1130531060825522212) (lf 7449944167) (lf 7449944167))) (node (node (lf 3288473609) (lf 3482023) (lf 8707908128071660404772) (lf 3288473609)) (node (lf 1450033) (lf 9297870667660967264284) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132676) (lf 9298122889031309770816) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407344877742) (lf 1071964473856475204) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7896026205551422750854) (lf 900827138327379996) (lf 8560226106682844512324) (lf 7896026205551422750854)) (node (lf 65424767508519) (lf 98966650126366) (lf 65424767508519) (lf 65424767508519)) (node (lf 7986667603) (lf 1130504670667014152) (lf 7986667603) (lf 7986667603)) (node (lf 2105529) (lf 7231790284410349322248) (lf 2105529) (lf 2105529))) (node (node (lf 417827) (lf 878307492130979886) (lf 417827) (lf 417827)) (node (lf 4094074925) (lf 13423149128) (lf 4094074925) (lf 4094074925)) (node (lf 8523620447) (lf 1062934733740933134) (lf 8523620447) (lf 8523620447)) (node (lf 3293443) (lf 7674584201973245181964) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 8560081960708442816524) (lf 90117)) (node (lf 1351717) (lf 11678277678) (lf 1351717) (lf 1351717)) (node (lf 8389107741) (lf 13691584588) (lf 8389107741) (lf 8389107741)) (node (lf 778271) (lf 1107970730014720014) (lf 778271) (lf 778271))) (node (node (lf 24740957888523) (lf 3506491) (lf 8781532965983954173972) (lf 24740957888523)) (node (lf 26941055131661) (lf 9371657637358869921808) (lf 26941055131661) (lf 26941055131661)) (node (lf 1026937276964839618) (lf 8265096203806836424750) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7449927719) (lf 1098968479434702884) (lf 7449927719) (lf 7449927719))) (node (node (lf 97316511015053) (lf 3309941) (lf 9076590809066900946982) (lf 97316511015053)) (node (lf 11215908654132681342992) (lf 864783497901375516) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8707854109071898083468) (lf 138551351017536) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 111830139851395719213236274) (lf 1153029267149291588) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 466967) (lf 10469269532) (lf 9445669822222513602628) (lf 466967)) (node (lf 101717107957927) (lf 9297978755151535980574) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577650899) (lf 1044920334828765192) (lf 16577650899) (lf 16577650899)) (node (lf 1040507) (lf 9002677715489687502856) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630585349) (lf 3391773) (lf 6124994650483552600078) (lf 4630585349)) (node (lf 100617059377319) (lf 1008913531800387648) (lf 100617059377319) (lf 100617059377319)) (node (lf 8523358271) (lf 7527082324569524437036) (lf 8523358271) (lf 8523358271)) (node (lf 1153045214564942032) (lf 1044920335634071572) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 112711552868493) (lf 3457353) (lf 6789194535126662774806) (lf 112711552868493)) (node (lf 130304007577771) (lf 7379481334988652527632) (lf 130304007577771) (lf 130304007577771)) (node (lf 12101532530700077006856) (lf 9298023803242437673012) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 197919140266056) (lf 1130534359494672422) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 1543675923) (lf 3539325) (lf 8707691961886615994416) (lf 1543675923)) (node (lf 797232803100295312) (lf 7527091322972686172188) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5436416017) (lf 139651667968076) (lf 5436416017) (lf 5436416017)) (node (lf 13724936101521842143284) (lf 1130534363923857512) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 85837127663780156267462668) (lf 954870333990141982) (lf 9003074071839315427408) (lf 85837127663780156267462668)) (node (lf 9076653869361651826838) (lf 123155906297886) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761931) (lf 698140415009931276) (lf 761931) (lf 761931)) (node (lf 141304224719085) (lf 8560081958509419560968) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 319495) (lf 3227943) (lf 8781442890692871716878) (lf 319495)) (node (lf 128104447402149) (lf 13691543628) (lf 128104447402149) (lf 128104447402149)) (node (lf 17114325151) (lf 112161729380396) (lf 17114325151) (lf 17114325151)) (node (lf 1925315) (lf 1130504671606538262) (lf 1925315) (lf 1925315))) (node (node (lf 96216999387271) (lf 3424599) (lf 8707800033984021921814) (lf 96216999387271)) (node (lf 8707709976289488437388) (lf 7896071233846752313360) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980235) (lf 9371810780636921724982) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 1062946279485440048) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108525670547) (lf 774708755769425936) (lf 8707908134668730171440) (lf 117108525670547)) (node (lf 31339638464533) (lf 7896125283639350624284) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150867) (lf 137998641618964) (lf 14430150867) (lf 14430150867)) (node (lf 13798732086116386390070) (lf 1153051255569866860) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 999886538786652302) (lf 107215269986368) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953526441) (lf 1135002774884286510) (lf 12953526441) (lf 12953526441)) (node (lf 1728667) (lf 1062934733606715404) (lf 1728667) (lf 1728667)) (node (lf 9445881521099734106302) (lf 8560226073697495678984) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 92368641532038) (lf 3309873) (lf 7231799298206673846292) (lf 92368641532038)) (node (lf 128105521160329) (lf 6420169578360718196752) (lf 128105521160329) (lf 128105521160329)) (node (lf 1663171) (lf 8264961095818015064110) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 747687708499165220) (lf 16443580645) (lf 16443580645))) (node (node (lf 26939175854089) (lf 3178857) (lf 9445525689442251440164) (lf 26939175854089)) (node (lf 131403519221927) (lf 139647641436176) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306155323595) (lf 9371846814931498893376) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298226494919463764140) (lf 1130534360702631992) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 100615985488019) (lf 734173611149213724) (lf 9076734934150581715000) (lf 100615985488019)) (node (lf 134702322458773) (lf 1008898686111711262) (lf 134702322458773) (lf 134702322458773)) (node (lf 117112149942421) (lf 698139315229851656) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105591) (lf 9076428662987640897544) (lf 2105591) (lf 2105591))) (node (node (lf 794653) (lf 810742501865848876) (lf 794653) (lf 794653)) (node (lf 1466523) (lf 1135007172930797622) (lf 1466523) (lf 1466523)) (node (lf 16980386013) (lf 1130494775464869902) (lf 16980386013) (lf 16980386013)) (node (lf 141304358772929) (lf 9076897037348888281096) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1204359) (lf 3227913) (lf 8707745985290935238668) (lf 1204359)) (node (lf 10773348927598900822020) (lf 878307492667850806) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16980123837) (lf 14228455508) (lf 16980123837) (lf 16980123837)) (node (lf 15101321375) (lf 1130485979774369812) (lf 15101321375) (lf 15101321375))) (node (node (lf 42334217707533) (lf 3408193) (lf 9002947938064399990804) (lf 42334217707533)) (node (lf 59926672416805) (lf 819747500822282256) (lf 59926672416805) (lf 59926672416805)) (node (lf 1468229559387750406) (lf 123156980039726) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 16040927463) (lf 792724804284579878) (lf 16040927463) (lf 16040927463))) (node (node (lf 114910844559503) (lf 3277175) (lf 8707745999584586399782) (lf 114910844559503)) (node (lf 97318524526761) (lf 11275567132) (lf 97318524526761) (lf 97318524526761)) (node (lf 663567) (lf 116561655005256) (lf 663567) (lf 663567)) (node (lf 16577880275) (lf 1062963871671484496) (lf 16577880275) (lf 16577880275))) (node (node (lf 3825377289) (lf 1144021518205829148) (lf 9076843027138708570180) (lf 3825377289)) (node (lf 135802505339063) (lf 7896071241543333707806) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116164759) (lf 1071941932593037320) (lf 135804116164759) (lf 135804116164759)) (node (lf 2089211) (lf 7674521149379438624776) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2483200005) (lf 3359007) (lf 6493992582353198022670) (lf 2483200005)) (node (lf 127005875314855) (lf 1135014321366990912) (lf 127005875314855) (lf 127005875314855)) (node (lf 4228243487) (lf 7084369473998944649260) (lf 4228243487) (lf 4228243487)) (node (lf 876647) (lf 1071941933398343700) (lf 876647) (lf 876647))) (node (node (lf 918828891648401546) (lf 3490125) (lf 9076590800270807924758) (lf 918828891648401546)) (node (lf 97318390243469) (lf 9371729694952907980816) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012101) (lf 9371846808334429126708) (lf 15638012101) (lf 15638012101)) (node (lf 128108608430249) (lf 1130538757541249062) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14161191059) (lf 3441023) (lf 9445561724836340236336) (lf 14161191059)) (node (lf 1466419) (lf 7379562406379015110684) (lf 1466419) (lf 1466419)) (node (lf 12396644407632368042000) (lf 138552693194836) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16980549861) (lf 1130538761970434152) (lf 16980549861) (lf 16980549861))) (node (node (lf 846763051944411276) (lf 10940039198) (lf 8781713156148537688168) (lf 846763051944411276)) (node (lf 3825655861) (lf 810742502201393196) (lf 3825655861) (lf 3825655861)) (node (lf 679963) (lf 747682759690207244) (lf 679963) (lf 679963)) (node (lf 9445872513899808129212) (lf 7674674271766769500168) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 10134610055) (lf 3375405) (lf 8707745986390446866446) (lf 10134610055)) (node (lf 101716168335497) (lf 1135023667417153620) (lf 101716168335497) (lf 101716168335497)) (node (lf 8657575993) (lf 123156845821996) (lf 8657575993) (lf 8657575993)) (node (lf 8929278100447367282850) (lf 1130517865746268182) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 6420178585566483398790) (lf 3440987) (lf 9445669796933746163734) (lf 6420178585566483398790)) (node (lf 61026184060967) (lf 9371810759746200797200) (lf 61026184060967) (lf 61026184060967)) (node (lf 51132727140421) (lf 112162400469046) (lf 51132727140421) (lf 51132727140421)) (node (lf 68726792233005) (lf 1098975076504469552) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 116558702747794) (lf 810737552788455440) (lf 9445804919216218685488) (lf 116558702747794)) (node (lf 93089501971846011145191444) (lf 116558702215196) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8929188018558074372242) (lf 114359612170320) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114783975) (lf 1108016360619688046) (lf 17114783975) (lf 17114783975))) (node (node (lf 253981) (lf 112161461657676) (lf 253981) (lf 253981)) (node (lf 417835) (lf 900818892795478068) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 1098963530625744908) (lf 1810525) (lf 1810525)) (node (lf 2105473) (lf 9076734907762302648328) (lf 2105473) (lf 2105473)))) (node (node (node (lf 900812294115631238) (lf 3473717) (lf 6493992585651732906004) (lf 900812294115631238)) (node (lf 8560118005452542083208) (lf 7526974222785304559632) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 46734412128261) (lf 7822284274044454305838) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676933) (lf 882795697320525860) (lf 15906676933) (lf 15906676933))) (node (node (lf 44533509398543) (lf 3309929) (lf 8707745998485074772004) (lf 44533509398543)) (node (lf 131404458746023) (lf 6641539521041959993372) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886871693) (lf 112163071557696) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960495) (lf 1153059505665212472) (lf 7449960495) (lf 7449960495))) (node (node (lf 118208171532423) (lf 774708756574732316) (lf 9445777902016500924472) (lf 118208171532423)) (node (lf 9002839869819446395028) (lf 94568603549726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443416773) (lf 738675560167014408) (lf 16443416773) (lf 16443416773)) (node (lf 2023609) (lf 8559928836122088685576) (lf 2023609) (lf 2023609))) (node (node (lf 532497) (lf 918828892922937388) (lf 532497) (lf 532497)) (node (lf 2056347) (lf 12886278208) (lf 2056347) (lf 2056347)) (node (lf 14832803997) (lf 882790748645785614) (lf 14832803997) (lf 14832803997)) (node (lf 17248821441) (lf 7674485122781442850828) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1335435) (lf 3178765) (lf 9076734909961325903884) (lf 1335435)) (node (lf 810742502202319010) (lf 13087719478) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 12684992669) (lf 1135030262674980960) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 1130494775867523092) (lf 1843297) (lf 1843297))) (node (node (lf 81000834017446539126980612) (lf 3195205) (lf 9076843000750429503508) (lf 81000834017446539126980612)) (node (lf 59926403915789) (lf 1008898685172187152) (lf 59926403915789) (lf 59926403915789)) (node (lf 4899512329) (lf 139649654702126) (lf 4899512329) (lf 4899512329)) (node (lf 16040911015) (lf 1130511269750145062) (lf 16040911015) (lf 16040911015))) (node (node (lf 114910844559497) (lf 3187075) (lf 9076734924254977064998) (lf 114910844559497)) (node (lf 97318524493969) (lf 94568469331996) (lf 97318524493969) (lf 97318524493969)) (node (lf 778255) (lf 139651399532616) (lf 778255) (lf 778255)) (node (lf 68727329415253) (lf 1098992668690514000) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 253979) (lf 878296495940796446) (lf 9445795923012080205892) (lf 253979)) (node (lf 100617327796375) (lf 9371810767442782191646) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761493) (lf 1107970729612066824) (lf 1761493) (lf 1761493)) (node (lf 70926889558125) (lf 9002686722688942260232) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1006706695) (lf 3178789) (lf 8560027918612425900046) (lf 1006706695)) (node (lf 6715398561535624495238) (lf 954873083104755784) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953575599) (lf 7527136367765052981292) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 1153059503249293332) (lf 1990885) (lf 1990885))) (node (node (lf 2080514063) (lf 3457359) (lf 8781478923887937257494) (lf 2080514063)) (node (lf 103915460010125) (lf 8264952072126085890064) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399305) (lf 117659824472116) (lf 14027399305) (lf 14027399305)) (node (lf 1925227) (lf 828759096714264624) (lf 1925227) (lf 1925227))) (node (node (lf 1220629) (lf 3178881) (lf 8781532981377116962864) (lf 1220629)) (node (lf 16308936883) (lf 8265006121918684200988) (lf 16308936883) (lf 16308936883)) (node (lf 123709085524113) (lf 139652339056726) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443416757) (lf 1130534364192292972) (lf 16443416757) (lf 16443416757))) (node (node (lf 8117414155484147122316) (lf 1144021518340046878) (lf 9445840978799563292776) (lf 8117414155484147122316)) (node (lf 106115288719541) (lf 1008900885806055468) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810635) (lf 828747552983023628) (lf 1810635) (lf 1810635)) (node (lf 69826975227999) (lf 9445561702846107680776) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1122313) (lf 3522861) (lf 9076734911060837531662) (lf 1122313)) (node (lf 97318121808009) (lf 16912449571) (lf 97318121808009) (lf 97318121808009)) (node (lf 141300197695665) (lf 7084360467899201519662) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047258181) (lf 1130533258909286422) (lf 7047258181) (lf 7047258181))) (node (node (lf 783713206245908614) (lf 3318163) (lf 8781713111068560949270) (lf 783713206245908614)) (node (lf 61026049777679) (lf 9298077826646756917264) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 9298122883533751631926) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 1153059505128341552) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1237015) (lf 918841536031588368) (lf 8707746009480191049784) (lf 1237015)) (node (lf 99517816152213) (lf 138548935098396) (lf 99517816152213) (lf 99517816152213)) (node (lf 51132995510293) (lf 130852286586990) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577650871) (lf 1153059509691744372) (lf 16577650871) (lf 16577650871))) (node (node (lf 253969) (lf 123156577935456) (lf 253969) (lf 253969)) (node (lf 1548459) (lf 12080971828) (lf 1548459) (lf 1548459)) (node (lf 6510321693) (lf 1153059502712422412) (lf 6510321693) (lf 6510321693)) (node (lf 70926889394241) (lf 9076842994153359736840) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 80396297311661228071944203) (lf 3424567) (lf 8707655917696434176020) (lf 80396297311661228071944203)) (node (lf 3154485291) (lf 6420178585559972954128) (lf 3154485291) (lf 3154485291)) (node (lf 11953940565910847266820) (lf 9298023799943902789678) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15369543845) (lf 936838890701586468) (lf 15369543845) (lf 15369543845))) (node (node (lf 3288473613) (lf 3244397) (lf 9002947946860493013028) (lf 3288473613)) (node (lf 8781442908838841073806) (lf 7895918118056491204636) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323533) (lf 116561118134336) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773452463) (lf 1130531062973005892) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 963870386419851410) (lf 864780749122306076) (lf 9445795916415010439224) (lf 963870386419851410)) (node (lf 31339772796967) (lf 9371729702649489375262) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470204565) (lf 792718755695558664) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007273) (lf 6051198663690790535176) (lf 2007273) (lf 2007273))) (node (node (lf 303139) (lf 13087637548) (lf 303139) (lf 303139)) (node (lf 4362575917) (lf 954873083440300104) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 1044920335231418382) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 6493920523659648335884) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 873787397950750854) (lf 3162383) (lf 9445804899425009385484) (lf 873787397950750854)) (node (lf 1368103) (lf 918841539252813888) (lf 1368103) (lf 1368103)) (node (lf 1564735) (lf 1144052855092527228) (lf 1564735) (lf 1564735)) (node (lf 17248821471) (lf 882790749048438804) (lf 17248821471) (lf 17248821471))) (node (node (lf 95118293049483) (lf 3162439) (lf 9445831925420820168724) (lf 95118293049483)) (node (lf 90673421238057828838834188) (lf 8264916043329066860560) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729796874309) (lf 7527136372163099492404) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621353597059760200) (lf 1130531060959739942) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 936845489248256140) (lf 3416479) (lf 9445804913718660546598) (lf 936845489248256140)) (node (lf 106114751766673) (lf 95667980976156) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436448841) (lf 123158993305676) (lf 5436448841) (lf 5436448841)) (node (lf 13724936101522781798484) (lf 1153059507275825232) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1269907) (lf 878307491057238046) (lf 8781695128555888640080) (lf 1269907)) (node (lf 7010591510958326464662) (lf 9298077834343338311710) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843413) (lf 698136016963354636) (lf 1843413) (lf 1843413)) (node (lf 114852675792889672658419772) (lf 9076536749378697986056) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2617368583) (lf 3309861) (lf 9445471634152094990350) (lf 2617368583)) (node (lf 8486322024707295297670) (lf 1135017070347386952) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819292319) (lf 9371810775139363586092) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 1130494776001740822) (lf 1990887) (lf 1990887))) (node (node (lf 81604190059559036492267526) (lf 3424597) (lf 8781532967083465801750) (lf 81604190059559036492267526)) (node (lf 8707709976289488486564) (lf 100065222246416) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 630859) (lf 139650057355316) (lf 630859) (lf 630859)) (node (lf 16040960235) (lf 936845489918836784) (lf 16040960235) (lf 16040960235))) (node (node (lf 5704687637) (lf 734173610343907344) (lf 8707800048277673082928) (lf 5704687637)) (node (lf 1482805) (lf 8265042150715703230492) (lf 1482805) (lf 1482805)) (node (lf 123159329702032) (lf 139654889193596) (lf 123159329702032) (lf 123159329702032)) (node (lf 2023543) (lf 1108015261108060268) (lf 2023543) (lf 2023543))) (node (node (lf 105014031999119) (lf 107214062026798) (lf 9445840980998586548332) (lf 105014031999119)) (node (lf 12416639145) (lf 900815594260594734) (lf 12416639145) (lf 12416639145)) (node (lf 1827019) (lf 936833944040112140) (lf 1827019) (lf 1827019)) (node (lf 115457138711704186097745982) (lf 8781532959386884407304) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 92918464454791) (lf 3522863) (lf 8781713106670514438158) (lf 92918464454791)) (node (lf 128104447385737) (lf 17046986878) (lf 128104447385737) (lf 128104447385737)) (node (lf 1153027620231151792) (lf 98967723868206) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7852564549) (lf 1130537656955863062) (lf 7852564549) (lf 7852564549))) (node (node (lf 1140973581) (lf 3490145) (lf 9445804904922567524374) (lf 1140973581)) (node (lf 97318524510375) (lf 123154966773776) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114947084) (lf 139650191573046) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930598604) (lf 1130531062167699512) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 47830836371475) (lf 10939924496) (lf 8560226100085774745656) (lf 47830836371475)) (node (lf 101716973625493) (lf 819747501761806366) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308438262509879316) (lf 698134917183275016) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577896681) (lf 6493884492663606050824) (lf 16577896681) (lf 16577896681))) (node (node (lf 6509813777) (lf 138551552704636) (lf 6509813777) (lf 6509813777)) (node (lf 1564843) (lf 954863187835650102) (lf 1564843) (lf 1564843)) (node (lf 6241755165) (lf 738668406630473742) (lf 6241755165) (lf 6241755165)) (node (lf 141304359002337) (lf 9076861008551869251592) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 11476787339) (lf 3277113) (lf 8707691946493453205524) (lf 11476787339)) (node (lf 11745452171) (lf 7526983229984559317008) (lf 11745452171) (lf 11745452171)) (node (lf 8412670172896167502018) (lf 8265060175009817395246) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986815079) (lf 1062939682415673380) (lf 7986815079) (lf 7986815079))) (node (node (lf 5435957257) (lf 3424627) (lf 9076843009546522525732) (lf 5435957257)) (node (lf 35737416622125) (lf 9371657643955939688476) (lf 35737416622125) (lf 35737416622125)) (node (lf 8117504253868195217548) (lf 9371909865326282195008) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139654017663150) (lf 1130534361507938372) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 188437) (lf 918841536836894748) (lf 8707800059272789360708) (lf 188437)) (node (lf 65424767508503) (lf 7084369466302363254814) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839151127) (lf 882790748243132424) (lf 5839151127) (lf 5839151127)) (node (lf 1908921) (lf 7674512142180183867400) (lf 1908921) (lf 1908921))) (node (node (lf 1351843) (lf 900827139535339566) (lf 1351843) (lf 1351843)) (node (lf 4094074909) (lf 1135017068535447624) (lf 4094074909) (lf 4094074909)) (node (lf 778327) (lf 1130533258372415502) (lf 778327) (lf 778327)) (node (lf 3318163) (lf 8707601870102859120652) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 7674674273965792755724) (lf 286725)) (node (lf 10773132750418740527108) (lf 13087653934) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953559221) (lf 1135019267558703180) (lf 12953559221) (lf 12953559221)) (node (lf 8523603999) (lf 1130538755930636302) (lf 8523603999) (lf 8523603999))) (node (node (lf 42333143932939) (lf 3522875) (lf 9076680871163843870740) (lf 42333143932939)) (node (lf 24741897609229) (lf 774711504548495376) (lf 24741897609229) (lf 24741897609229)) (node (lf 712777) (lf 116559910174766) (lf 712777) (lf 712777)) (node (lf 974951) (lf 1130537657895387172) (lf 974951) (lf 974951))) (node (node (lf 114908697059469) (lf 3342709) (lf 9445525690541763067942) (lf 114908697059469)) (node (lf 1369121227842879504) (lf 900812294920405020) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 663627) (lf 139650862661696) (lf 663627) (lf 663627)) (node (lf 16577896691) (lf 1153059506470518852) (lf 16577896691) (lf 16577896691))) (node (node (lf 3825393673) (lf 10940022812) (lf 8707908145663846449220) (lf 3825393673)) (node (lf 101717107957911) (lf 9371765731446508404766) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134423) (lf 1130531058946473992) (lf 14430134423) (lf 14430134423)) (node (lf 1007731) (lf 6124994647185017716744) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1409392645) (lf 3473693) (lf 6493929531958414721038) (lf 1409392645)) (node (lf 96218610196615) (lf 12886237248) (lf 96218610196615) (lf 96218610196615)) (node (lf 4228309039) (lf 8264952087519248678956) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 1130531059751780372) (lf 843877) (lf 843877))) (node (node (lf 112711552966797) (lf 3375437) (lf 7231916392896497319958) (lf 112711552966797)) (node (lf 130303739125925) (lf 7527055287578597376016) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027399365) (lf 9371810779537410097204) (lf 14027399365) (lf 14027399365)) (node (lf 197919140249672) (lf 1098969578946330662) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 82814444134824463330082835) (lf 3359103) (lf 8781478938181588418608) (lf 82814444134824463330082835)) (node (lf 864788446912544912) (lf 7822239228152575868956) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510223377) (lf 117661971955796) (lf 6510223377) (lf 6510223377)) (node (lf 16980549875) (lf 1099005862830047336) (lf 16980549875) (lf 16980549875))) (node (node (lf 103914386137229) (lf 963859941058854942) (lf 9076861048134287851600) (lf 103914386137229)) (node (lf 9076653868811560468630) (lf 138549069316126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761883) (lf 1130485979237498892) (lf 761883) (lf 761883)) (node (lf 9445872513900345131228) (lf 8707655911099364409352) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 9597689991) (lf 3260711) (lf 9445525677347623534606) (lf 9597689991)) (node (lf 101716705222823) (lf 13691805772) (lf 101716705222823) (lf 101716705222823)) (node (lf 1581121) (lf 9298077842039919706156) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 882790749182656534) (lf 1925283) (lf 1925283))) (node (node (lf 96217938927759) (lf 3490135) (lf 8781587010278994346006) (lf 96217938927759)) (node (lf 1433647) (lf 8265006115321614434320) (lf 1433647) (lf 1433647)) (node (lf 1053954476615417994) (lf 109963377180726) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9224444023324234301610) (lf 1130533260654116912) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136283283) (lf 878296495001272336) (lf 9076843016143592292400) (lf 117110136283283)) (node (lf 64325255864357) (lf 112160655638556) (lf 64325255864357) (lf 64325255864357)) (node (lf 14295916691) (lf 137998775836694) (lf 14295916691) (lf 14295916691)) (node (lf 13798700558169410289718) (lf 1153059509154873452) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 999903581552459926) (lf 109962437656611) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 864792845495992488) (lf 1144009974139043886) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 2056395) (lf 1130533258238197772) (lf 2056395) (lf 2056395)) (node (lf 9445881521099733975230) (lf 8707800026287440527368) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 109960827576454) (lf 3375413) (lf 7674521155976508391444) (lf 109960827576454)) (node (lf 6789194545579406164104) (lf 6641530507245635469328) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1728707) (lf 100067235512366) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 792723704772952100) (lf 15638241477) (lf 15638241477))) (node (node (lf 44531361898505) (lf 3211625) (lf 7674674287159932289060) (lf 44531361898505)) (node (lf 131403519221903) (lf 9372080975723843518480) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082829) (lf 7822338327135587500096) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135037413527748780) (lf 1130537659237564472) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 118208171532435) (lf 878288799225069596) (lf 9445669815625443835960) (lf 118208171532435)) (node (lf 6936804533563976614036) (lf 11275583518) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832804037) (lf 1130484879457419272) (lf 14832804037) (lf 14832804037)) (node (lf 17249001657) (lf 6493893499862860808200) (lf 17249001657) (lf 17249001657))) (node (node (lf 4362313745) (lf 864785697394393132) (lf 4362313745) (lf 4362313745)) (node (lf 2056371) (lf 900825489865244736) (lf 2056371) (lf 2056371)) (node (lf 15101304989) (lf 792718756098211854) (lf 15101304989) (lf 15101304989)) (node (lf 17249050849) (lf 9445840926023005159432) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1335431) (lf 3293449) (lf 8560226075896518934540) (lf 1335431)) (node (lf 99517413531813) (lf 900827140072210486) (lf 99517413531813) (lf 99517413531813)) (node (lf 12685058221) (lf 1008923975550238806) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 738675560972320788) (lf 17114587351) (lf 17114587351))) (node (node (lf 42334217805837) (lf 3522881) (lf 9076734914359372414996) (lf 42334217805837)) (node (lf 33538393350157) (lf 864783497096069136) (lf 33538393350157) (lf 33538393350157)) (node (lf 1646665) (lf 9298167915131978907694) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 1130500274633703462) (lf 16577798375) (lf 16577798375))) (node (node (lf 97316510998665) (lf 3309943) (lf 9076680881059448520742) (lf 97316510998665)) (node (lf 106114751783085) (lf 1134999475544096796) (lf 106114751783085) (lf 106114751783085)) (node (lf 909387) (lf 117661166649416) (lf 909387) (lf 909387)) (node (lf 16577880243) (lf 1130533262801600592) (lf 16577880243) (lf 16577880243))) (node (node (lf 466953) (lf 92369916772382) (lf 9445777908613570691140) (lf 466953)) (node (lf 101717107859607) (lf 8265006123018195828766) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951382) (lf 1130534357481406472) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056435) (lf 8559964864919107715080) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630683653) (lf 3408159) (lf 6789140487533087719438) (lf 4630683653)) (node (lf 127004935774343) (lf 1144019866924613667) (lf 127004935774343) (lf 127004935774343)) (node (lf 8523341871) (lf 7896026213243641315372) (lf 8523341871) (lf 8523341871)) (node (lf 13060808272824844976162) (lf 1130534358286712852) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 918828892453707914) (lf 3539277) (lf 7231952421693516349462) (lf 918828892453707914)) (node (lf 130304007577765) (lf 6715425569931664982032) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490495625) (lf 8265060178308352278580) (lf 13490495625) (lf 13490495625)) (node (lf 15638241449) (lf 1153059504457252902) (lf 15638241449) (lf 15638241449))) (node (node (lf 12013723795) (lf 3473791) (lf 7674728336952530599984) (lf 12013723795)) (node (lf 3691421747) (lf 7527136358968959959068) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556937) (lf 139652204838996) (lf 123709085556937) (lf 123709085556937)) (node (lf 16980549845) (lf 1153059508886437992) (lf 16980549845) (lf 16980549845))) (node (node (lf 990878240020267148) (lf 13087522846) (lf 9076861061328427384936) (lf 990878240020267148)) (node (lf 4362543159) (lf 864785697729937452) (lf 4362543159) (lf 4362543159)) (node (lf 614427) (lf 1130494775330652172) (lf 614427) (lf 614427)) (node (lf 9335178535360133824700) (lf 8560117987306438590472) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11208351879) (lf 3391789) (lf 9076680867865308987406) (lf 11208351879)) (node (lf 128105521160359) (lf 15033172003) (lf 128105521160359) (lf 128105521160359)) (node (lf 8657575985) (lf 9371954890327439704108) (lf 8657575985) (lf 8657575985)) (node (lf 1876069) (lf 1044920335768289302) (lf 1876069) (lf 1876069))) (node (node (lf 711647915559436422) (lf 3473755) (lf 8707908120375079010326) (lf 711647915559436422)) (node (lf 61026184060943) (lf 109960827043856) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162629) (lf 7896161326730020814902) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429720636300764741676) (lf 1130537658700693552) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 116560313360530) (lf 878307490117713936) (lf 9445840948013237714992) (lf 116560313360530)) (node (lf 93091568025198314593337364) (lf 117658213859356) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 138004279394331) (lf 1744981) (lf 1744981)) (node (lf 17114783959) (lf 1130538762373087342) (lf 17114783959) (lf 17114783959))) (node (node (lf 2080612369) (lf 112163273637964) (lf 2080612369) (lf 2080612369)) (node (lf 94905178124558540946620442) (lf 918833291304992820) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321749) (lf 1130537656284774412) (lf 6510321749) (lf 6510321749)) (node (lf 70927023841377) (lf 9445669789237164769288) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 109962438246537) (lf 3506485) (lf 6789140490831622602772) (lf 109962438246537)) (node (lf 8560118009301034123400) (lf 8264843985735028801552) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 11953940565911115726917) (lf 7896071250339426730030) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 15906676901) (lf 1130511269615927332) (lf 15906676901) (lf 15906676901))) (node (node (lf 1140957193) (lf 3342697) (lf 8560226089090658467876) (lf 1140957193)) (node (lf 131403384938639) (lf 6715326497336932417564) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510062301381) (lf 9298077853035035983936) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826438291503) (lf 936856485035114564) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 118209782210711) (lf 878296495806578716) (lf 8781713129760258621496) (lf 118209782210711)) (node (lf 9002857884217955877012) (lf 6715398556030482104350) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295802005) (lf 1130493675550572552) (lf 14295802005) (lf 14295802005)) (node (lf 17248985321) (lf 8707502788712033533960) (lf 17248985321) (lf 17248985321))) (node (node (lf 794641) (lf 918841537910636588) (lf 794641) (lf 794641)) (node (lf 9224227824150015983770) (lf 1135012670488936512) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353229) (lf 1130511268139532302) (lf 16980353229) (lf 16980353229)) (node (lf 1157564759124213952) (lf 8707502790911056789516) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 1597579) (lf 3195149) (lf 8707908114877520871436) (lf 1597579)) (node (lf 1026915284316102818) (lf 900825489529700416) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 16980091053) (lf 1144037461929738336) (lf 16980091053) (lf 16980091053)) (node (lf 8657838161) (lf 792718756500865044) (lf 8657838161) (lf 8657838161))) (node (node (lf 86321394720907) (lf 3227973) (lf 9076861015148939018260) (lf 86321394720907)) (node (lf 90673421238059478307651620) (lf 11275468816) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047094345) (lf 7084369478396991160372) (lf 7047094345) (lf 7047094345)) (node (lf 16577781927) (lf 936839992360697894) (lf 16577781927) (lf 16577781927))) (node (node (lf 792713258540826760) (lf 3219847) (lf 8707908129171172032550) (lf 792713258540826760)) (node (lf 106114751783057) (lf 9297933718055750565916) (lf 106114751783057) (lf 106114751783057)) (node (lf 909327) (lf 9372081006510169096264) (lf 909327) (lf 909327)) (node (lf 68727329415221) (lf 1130537660848177232) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 221203) (lf 878297595452440606) (lf 9445804930211334963268) (lf 221203)) (node (lf 135801968418967) (lf 109961766567966) (lf 135801968418967) (lf 135801968418967)) (node (lf 1843415) (lf 1130538755527983112) (lf 1843415) (lf 1843415)) (node (lf 70926889558109) (lf 9076473698983914684424) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 2617319431) (lf 3195173) (lf 8781388847497343172622) (lf 2617319431)) (node (lf 8486322024707362447522) (lf 963880284506996808) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953575583) (lf 7896071249239915102252) (lf 12953575583) (lf 12953575583)) (node (lf 1876163) (lf 738675561106538518) (lf 1876163) (lf 1876163))) (node (node (lf 3154255887) (lf 3539279) (lf 7674728322658879438870) (lf 3154255887)) (node (lf 130304812884133) (lf 98965710602256) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035209) (lf 123157382692916) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 1130504673351368752) (lf 7449976939) (lf 7449976939))) (node (node (lf 46731190509587) (lf 3244417) (lf 9076680886557006659632) (lf 46731190509587)) (node (lf 12282388627) (lf 105563585773596) (lf 12282388627) (lf 12282388627)) (node (lf 123159329734856) (lf 138553498501216) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104664461493) (lf 1099008061853302892) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1302559) (lf 94569275613228) (lf 9076870070726705397868) (lf 1302559)) (node (lf 12416639157) (lf 11544100908) (lf 12416639157) (lf 12416639157)) (node (lf 2056413) (lf 1130504670935449612) (lf 2056413) (lf 2056413)) (node (lf 69826975227967) (lf 7674728314962298044424) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 4899020805) (lf 3359023) (lf 9445669792535699652622) (lf 4899020805)) (node (lf 128104984289445) (lf 16912769148) (lf 128104984289445) (lf 128104984289445)) (node (lf 869299194305118384) (lf 7379508373079091216430) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047258149) (lf 1071941933532561430) (lf 7047258149) (lf 7047258149))) (node (node (lf 783713206178758790) (lf 3375457) (lf 9076861016248450646038) (lf 783713206178758790)) (node (lf 91276186993368266130636814) (lf 8265096187314162008080) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939109294114947140) (lf 123157516910646) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590573) (lf 882806692436803640) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3691241495) (lf 1008895936393117712) (lf 8781532985775163473976) (lf 3691241495)) (node (lf 134702322573461) (lf 139648446742556) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135043605) (lf 138005084799003) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310421687) (lf 1153059509825962102) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 532511) (lf 1376291) (lf 532511) (lf 532511)) (node (lf 1548443) (lf 864791195288076342) (lf 1548443) (lf 1548443)) (node (lf 6241820749) (lf 1130484879860072462) (lf 6241820749) (lf 6241820749)) (node (lf 1729453183866765376) (lf 9445777875628221857800) (lf 1729453183866765376) (lf 1729453183866765376)))) (node (node (node (lf 9597722763) (lf 3473719) (lf 7231952420594004721684) (lf 9597722763)) (node (lf 11745468587) (lf 6641539514444890226704) (lf 11745468587) (lf 11745468587)) (node (lf 117111747322053) (lf 9371810776238875213870) (lf 117111747322053) (lf 117111747322053)) (node (lf 9003074085041038983332) (lf 1130517866685792292) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5435957261) (lf 3309933) (lf 9076734923155465437220) (lf 5435957261)) (node (lf 8781505959783715651726) (lf 8264852999531353325596) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121509793800333) (lf 9371900858127027437632) (lf 121509793800333) (lf 121509793800333)) (node (lf 139654017663206) (lf 1062957274601717828) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 963870385950048390) (lf 878307490923020316) (lf 9003083065844430651448) (lf 963870385950048390)) (node (lf 34638441930791) (lf 6715425577628246376478) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002017000365523092) (lf 1130500272620437512) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007225) (lf 6493920521460625080328) (lf 2007225) (lf 2007225))) (node (node (lf 319523) (lf 819750800632234030) (lf 319523) (lf 319523)) (node (lf 4362575901) (lf 963880282695057480) (lf 4362575901) (lf 4362575901)) (node (lf 6510338135) (lf 1130531059349127182) (lf 6510338135) (lf 6510338135)) (node (lf 3219847) (lf 7674512144379207122956) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 872488965) (lf 3244303) (lf 5534689832924518449166) (lf 872488965)) (node (lf 10846928735012479320070) (lf 954870336271843392) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4362592311) (lf 8264925065921484406828) (lf 4362592311) (lf 4362592311)) (node (lf 15101305041) (lf 1130511268542185492) (lf 15101305041) (lf 15101305041))) (node (node (lf 112710479093899) (lf 3211591) (lf 7674584207470803320854) (lf 112710479093899)) (node (lf 90673421238059478307602444) (lf 94567664025616) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535120437257) (lf 7822284277342989189172) (lf 44535120437257) (lf 44535120437257)) (node (lf 197919140266084) (lf 1062940781927301158) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 936845489248256136) (lf 3441021) (lf 7231952435987167510576) (lf 936845489248256136)) (node (lf 106114751733905) (lf 7084360458003596869660) (lf 106114751733905) (lf 106114751733905)) (node (lf 6510223437) (lf 9298167931624653324364) (lf 6510223437) (lf 6510223437)) (node (lf 13724936101522781798452) (lf 1062977065811017832) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1269899) (lf 918823944785068062) (lf 9003056057440805912656) (lf 1269899)) (node (lf 9076653869361651925158) (lf 9371864810638310735902) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1745097) (lf 1130481581190922252) (lf 1745097) (lf 1745097)) (node (lf 114852675792889672658288700) (lf 6789194527430081380360) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 122887) (lf 3326245) (lf 9445480641351349747726) (lf 122887)) (node (lf 97318121824421) (lf 1144024269602144328) (lf 97318121824421) (lf 97318121824421)) (node (lf 17114325175) (lf 7527172396562072010796) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 792718756635082774) (lf 1892547) (lf 1892547))) (node (node (lf 87420906365067) (lf 3473749) (lf 9076680872263355498518) (lf 87420906365067)) (node (lf 8707655931444491223180) (lf 7379562399781945344016) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5167996939) (lf 7527136373262611120182) (lf 5167996939) (lf 5167996939)) (node (lf 15906726091) (lf 1130517867491098672) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801187861) (lf 878288798419763216) (lf 8781587024572645507120) (lf 46732801187861)) (node (lf 31339638579237) (lf 109961632350236) (lf 31339638579237) (lf 31339638579237)) (node (lf 1008921229187940496) (lf 137997836312584) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 69826975260759) (lf 1108015258960576620) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 122606218043535) (lf 100066832859171) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115288703145) (lf 963865989043896366) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056415) (lf 1130517865075179532) (lf 2056415) (lf 2056415)) (node (lf 115457101795695841518534718) (lf 9002893888271801679880) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 110510650499207) (lf 3178801) (lf 9076861011850404134926) (lf 110510650499207)) (node (lf 101716705222793) (lf 17047249022) (lf 101716705222793) (lf 101716705222793)) (node (lf 1153027620231119024) (lf 7084369475098456277038) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852564517) (lf 1107970730551590934) (lf 7852564517) (lf 7852564517))) (node (node (lf 26939175854093) (lf 3514795) (lf 7674593222366639472676) (lf 26939175854093)) (node (lf 97318524510351) (lf 9298167898639304491024) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939107644646129676) (lf 7896107289032050409536) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1135037413930598572) (lf 1062950677531951160) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 47832446984211) (lf 13087408144) (lf 8707800052675719594040) (lf 47832446984211)) (node (lf 134702591025317) (lf 864783498035593246) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916741) (lf 1130480481410842632) (lf 14295916741) (lf 14295916741)) (node (lf 2023669) (lf 6789032397843495747592) (lf 2023669) (lf 2023669))) (node (node (lf 6510092319) (lf 139651064332414) (lf 6510092319) (lf 6510092319)) (node (lf 1564827) (lf 963870387090407478) (lf 1564827) (lf 1564827)) (node (lf 8389369885) (lf 738675560569667598) (lf 8389369885) (lf 8389369885)) (node (lf 141304359002305) (lf 9445795890026731372552) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13624270987) (lf 3359035) (lf 8781478922788425629716) (lf 13624270987)) (node (lf 15772016811) (lf 8264852992934283558928) (lf 15772016811) (lf 15772016811)) (node (lf 954875284611965122) (lf 112161863598126) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 860263) (lf 1130533259848810532) (lf 860263) (lf 860263))) (node (node (lf 44533509398537) (lf 3178869) (lf 9076861023945032040484) (lf 44533509398537)) (node (lf 26941189365777) (lf 783718704608559132) (lf 26941189365777) (lf 26941189365777)) (node (lf 8707800064226900869260) (lf 123158187999296) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139654017630382) (lf 1130537660042870852) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1543675913) (lf 963877533110681628) (lf 8781587035567761784900) (lf 1543675913)) (node (lf 65424633258023) (lf 7379517371482252951582) (lf 65424633258023) (lf 65424633258023)) (node (lf 7986733143) (lf 1130511267736879112) (lf 7986733143) (lf 7986733143)) (node (lf 1153056760913526968) (lf 8559955857719852957704) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1368227) (lf 918841538044854318) (lf 1368227) (lf 1368227)) (node (lf 8389107765) (lf 1144024267790205000) (lf 8389107765) (lf 8389107765)) (node (lf 8523604055) (lf 1071941932995690510) (lf 8523604055) (lf 8523604055)) (node (lf 3350935) (lf 7674593209172499939340) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 3178761) (lf 8707691942095406694412) (lf 9518673074317735018500)) (node (lf 10773348927599370608674) (lf 819754099167117364) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953559213) (lf 1144026466813460556) (lf 12953559213) (lf 12953559213)) (node (lf 15101321431) (lf 1153059502846640142) (lf 15101321431) (lf 15101321431))) (node (node (lf 24740957921293) (lf 3350935) (lf 8560226080294565445652) (lf 24740957921293)) (node (lf 59926403964965) (lf 783718703803252752) (lf 59926403964965) (lf 59926403964965)) (node (lf 598023) (lf 117659421818926) (lf 598023) (lf 598023)) (node (lf 7986798631) (lf 1130538757407031332) (lf 7986798631) (lf 7986798631))) (node (node (lf 97316511015049) (lf 3162487) (lf 8707691956389057855526) (lf 97316511015049)) (node (lf 1369129474381430800) (lf 918826693429919772) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 778321) (lf 9372081002112122585152) (lf 778321) (lf 778321)) (node (lf 16443662547) (lf 1044949473161969744) (lf 16443662547) (lf 16443662547))) (node (node (lf 172041) (lf 13087506460) (lf 8781695121958818873412) (lf 172041)) (node (lf 135802102669491) (lf 7527136360068471586846) (lf 135802102669491) (lf 135802102669491)) (node (lf 14967038103) (lf 1062934733338279944) (lf 14967038103) (lf 14967038103)) (node (lf 1007723) (lf 6789077433839769534472) (lf 1007723) (lf 1007723)))) (node (node (node (lf 2483134469) (lf 3490077) (lf 8781325797102559870990) (lf 2483134469)) (node (lf 127005338443943) (lf 13087801408) (lf 127005338443943) (lf 127005338443943)) (node (lf 4228309023) (lf 98967589650476) (lf 4228309023) (lf 4228309023)) (node (lf 942181) (lf 1062934734143586324) (lf 942181) (lf 942181))) (node (node (lf 774704907479523466) (lf 3391821) (lf 7674638250666331865110) (lf 774704907479523466)) (node (lf 130303739125901) (lf 8264925050528321617936) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035269) (lf 8265042163909842763828) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257865) (lf 1130537658029604902) (lf 15638257865) (lf 15638257865))) (node (node (lf 10134659219) (lf 3383707) (lf 9002839867066505691184) (lf 10134659219)) (node (lf 864788446912512144) (lf 7896026204447548293148) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 53331750395977) (lf 123159530176596) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662517) (lf 1130537662458789992) (lf 16443662517) (lf 16443662517))) (node (node (lf 121506572181645) (lf 1008895937332641822) (lf 9445795929609149972560) (lf 121506572181645)) (node (lf 1515577) (lf 139648580960286) (lf 1515577) (lf 1515577)) (node (lf 778267) (lf 738675560435449868) (lf 778267) (lf 778267)) (node (lf 9445872513900345131196) (lf 9445525674049088651272) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 10134560903) (lf 3309863) (lf 8707691943194918322190) (lf 10134560903)) (node (lf 97318121824393) (lf 963886879429279828) (lf 97318121824393) (lf 97318121824393)) (node (lf 4362543153) (lf 8265096202707324796972) (lf 4362543153) (lf 4362543153)) (node (lf 1990851) (lf 1130511268676403222) (lf 1990851) (lf 1990851))) (node (node (lf 96217938911371) (lf 3359067) (lf 9002947939163911618582) (lf 96217938911371)) (node (lf 26941189349415) (lf 105562780467216) (lf 26941189349415) (lf 26941189349415)) (node (lf 1679437) (lf 7896125297933001785398) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1071953478740197424) (lf 1941613) (lf 1941613))) (node (node (lf 117110136348821) (lf 783715955024183312) (lf 9076861030542101807152) (lf 117110136348821)) (node (lf 64325255864341) (lf 9371864809538799108124) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 90170356359204) (lf 14430134419) (lf 14430134419)) (node (lf 17114783987) (lf 1099009161364930670) (lf 17114783987) (lf 17114783987))) (node (node (lf 999903581552459918) (lf 109962438402120) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 499755) (lf 819754099502661684) (lf 499755) (lf 499755)) (node (lf 1663131) (lf 1071941932861472780) (lf 1663131) (lf 1663131)) (node (lf 9445881521099197104318) (lf 8781587002582412951560) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 900812294115631238) (lf 3391797) (lf 8559964871516177481748) (lf 900812294115631238)) (node (lf 8560118009301034123428) (lf 7084252365015470014480) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1613893) (lf 7379562416274619760686) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 1130500274499485732) (lf 15638241445) (lf 15638241445))) (node (node (lf 3288473615) (lf 3228009) (lf 8707691955289546227748) (lf 3288473615)) (node (lf 131403384971431) (lf 756691609286066204) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886871749) (lf 7896125303430559924288) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 1130538758749208632) (lf 1957999) (lf 1957999))) (node (node (lf 118209782145171) (lf 92369916755996) (lf 8707908139066776682552) (lf 118209782145171)) (node (lf 9002857885867424759972) (lf 7084324430306089467934) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443482325) (lf 698140414741495816) (lf 16443482325) (lf 16443482325)) (node (lf 2023657) (lf 7231763262812585050120) (lf 2023657) (lf 2023657))) (node (node (lf 6509797393) (lf 878307491996762156) (lf 6509797393) (lf 6509797393)) (node (lf 1400987) (lf 918839888374759488) (lf 1400987) (lf 1400987)) (node (lf 14832804045) (lf 1130500273023090702) (lf 14832804045) (lf 14832804045)) (node (lf 17249050817) (lf 6051171644292049518604) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1597575) (lf 3326217) (lf 8707800028486463782924) (lf 1597575)) (node (lf 125905692598437) (lf 963877534855512118) (lf 125905692598437) (lf 125905692598437)) (node (lf 12685058205) (lf 14362673238) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 1130493676355878932) (lf 14967038111) (lf 14967038111))) (node (node (lf 80999653353768227677749252) (lf 3547567) (lf 8707908119275567382548) (lf 80999653353768227677749252)) (node (lf 59926672416781) (lf 900812294115098640) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436416069) (lf 9371954891426951331886) (lf 5436416069) (lf 5436416069)) (node (lf 15638257831) (lf 1130504672680280102) (lf 15638257831) (lf 15638257831))) (node (node (lf 114908697043081) (lf 3342711) (lf 8707800042780114944038) (lf 114908697043081)) (node (lf 97318524526737) (lf 7084324429206577840156) (lf 97318524526737) (lf 97318524526737)) (node (lf 614415) (lf 123158724870216) (lf 614415) (lf 614415)) (node (lf 9224480056519836713138) (lf 1071971070926241872) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269787) (lf 107213659291678) (lf 8781713136357328388164) (lf 1269787)) (node (lf 135802102669479) (lf 105563719991326) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101255893) (lf 1098963530357309448) (lf 15101255893) (lf 15101255893)) (node (lf 2056427) (lf 8707538817509052563464) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630814725) (lf 3473695) (lf 7231862345302922264590) (lf 4630814725)) (node (lf 100617059360903) (lf 1144021520621748288) (lf 100617059360903) (lf 100617059360903)) (node (lf 8523341855) (lf 8264961094718503436332) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 1130537656821645332) (lf 1892581) (lf 1892581))) (node (node (lf 1171471) (lf 3359055) (lf 7674674279463350894614) (lf 1171471)) (node (lf 103915728511117) (lf 7084360451406527102992) (lf 103915728511117) (lf 103915728511117)) (node (lf 128106595131529) (lf 112162266251316) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638012073) (lf 828759092217905179) (lf 15638012073) (lf 15638012073))) (node (node (lf 14161207443) (lf 3506559) (lf 8560172052492199690288) (lf 14161207443)) (node (lf 12282405043) (lf 7822284264148849655836) (lf 12282405043) (lf 12282405043)) (node (lf 114912724066449) (lf 123159664394326) (lf 114912724066449) (lf 114912724066449)) (node (lf 16980549813) (lf 1071986461069115419) (lf 16980549813) (lf 16980549813))) (node (node (lf 990895282651873428) (lf 1134996726899245086) (lf 9445795942803289505896) (lf 990895282651873428)) (node (lf 4362543157) (lf 900814494748966956) (lf 4362543157) (lf 4362543157)) (node (lf 104576584825608356753915930) (lf 792718755963994124) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2089087) (lf 8707691939896383438856) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208417415) (lf 3457325) (lf 8707800029585975410702) (lf 11208417415)) (node (lf 128104447402121) (lf 15033720928) (lf 128104447402121) (lf 128104447402121)) (node (lf 96718788228421268288241712) (lf 138550008840236) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315726437) (lf 1130531059885998102) (lf 7315726437) (lf 7315726437))) (node (node (lf 783705509597364358) (lf 3490139) (lf 8781695096670051434518) (lf 783705509597364358)) (node (lf 25841409253391) (lf 7822338300747308433424) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388872717) (lf 116560447045686) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639757) (lf 1107982275759226928) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 954862087519248530) (lf 900809545336029200) (lf 7674728341350577111096) (lf 954862087519248530)) (node (lf 101716973740197) (lf 9298122869240100470812) (lf 101716973740197) (lf 101716973740197)) (node (lf 46734814781461) (lf 138004547862555) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114783927) (lf 1153059509289091182) (lf 17114783927) (lf 17114783927))) (node (node (lf 4362330141) (lf 116561320149076) (lf 4362330141) (lf 4362330141)) (node (lf 1564861) (lf 954862088324022324) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 1107970729880502284) (lf 6510321741) (lf 6510321741)) (node (lf 70927023841345) (lf 8707908112678497615880) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1138699) (lf 3359031) (lf 7674584206371291693076) (lf 1138699)) (node (lf 8560118009301034107016) (lf 85771570872336) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 11953868503918762827780) (lf 8265006131814288850990) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 16443547845) (lf 936838887815544859) (lf 16443547845) (lf 16443547845))) (node (node (lf 26939175837705) (lf 3457387) (lf 8707800041680603316260) (lf 26939175837705)) (node (lf 7010555477762724118670) (lf 7084261378811794538524) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323589) (lf 9371864829330008408128) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735087) (lf 1130517868833275972) (lf 8523735087) (lf 8523735087))) (node (node (lf 819742003734659206) (lf 878297595318222876) (lf 9003074058645175894072) (lf 819742003734659206)) (node (lf 9002857885867424645268) (lf 7527055295275178770462) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443416725) (lf 747682759421771784) (lf 16443416725) (lf 16443416725)) (node (lf 2105589) (lf 9445372551661757775880) (lf 2105589) (lf 2105589))) (node (node (lf 794689) (lf 11543085091) (lf 794689) (lf 794689)) (node (lf 1548349) (lf 1144019869743693888) (lf 1548349) (lf 1548349)) (node (lf 14832738461) (lf 936833944174329870) (lf 14832738461) (lf 14832738461)) (node (lf 3162371) (lf 8781289767206029213708) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335443) (lf 3244301) (lf 8781713105571002810380) (lf 1335443)) (node (lf 1026919682362613922) (lf 900827140743299136) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 16980091037) (lf 16912810108) (lf 16980091037) (lf 16980091037)) (node (lf 12987084341976450695248) (lf 1130500273425743892) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 95117487743115) (lf 3293509) (lf 9445795896623801139220) (lf 95117487743115)) (node (lf 90673421184014633310388236) (lf 6420241635954756255760) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5436416009) (lf 7896026217641687826484) (lf 5436416009) (lf 5436416009)) (node (lf 1108016365787996326) (lf 1130517866820010022) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 936828446616682632) (lf 3375485) (lf 9076843010646034153510) (lf 936828446616682632)) (node (lf 106114751766697) (lf 7084333436405832597532) (lf 106114751766697) (lf 106114751766697)) (node (lf 12322920488879407054862) (lf 116561923440716) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 64329148440629) (lf 1107999867945271376) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1286299) (lf 819744752982736926) (lf 9445840959008353992772) (lf 1286299)) (node (lf 105015642742935) (lf 7896125284738862252062) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761481) (lf 1153006725885853704) (lf 1761481) (lf 1761481)) (node (lf 68727329366109) (lf 9445408580458776805384) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 73735) (lf 3227941) (lf 9002749776382260445198) (lf 73735)) (node (lf 8486285992611741450374) (lf 13422362659) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114341567) (lf 8265006130714777223212) (lf 17114341567) (lf 17114341567)) (node (lf 1876131) (lf 1130493676490096662) (lf 1876131) (lf 1876131))) (node (node (lf 3154239499) (lf 3244369) (lf 8560172038198548529174) (lf 3154239499)) (node (lf 130303739076749) (lf 7084369458605781860368) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638012041) (lf 9371954894725486215220) (lf 15638012041) (lf 15638012041)) (node (lf 7449960523) (lf 882802294390292528) (lf 7449960523) (lf 7449960523))) (node (node (lf 3557007381) (lf 734172510832263184) (lf 9445615768031868780592) (lf 3557007381)) (node (lf 16308953267) (lf 9298023790048298139676) (lf 16308953267) (lf 16308953267)) (node (lf 114912656949392) (lf 139653010145376) (lf 114912656949392) (lf 114912656949392)) (node (lf 139104664330421) (lf 1130537662727225452) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 2080563215) (lf 107213927809068) (lf 9445804952201567518828) (lf 2080563215)) (node (lf 106115288719529) (lf 819750800967778350) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810587) (lf 882790748511567884) (lf 1810587) (lf 1810587)) (node (lf 115457138711704186634747966) (lf 8560172030501967134728) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 4899086345) (lf 3457327) (lf 8707908115977032499214) (lf 4899086345)) (node (lf 101716168319113) (lf 16913031292) (lf 101716168319113) (lf 101716168319113)) (node (lf 9445602264933595545776) (lf 7527082325669036064814) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7315693637) (lf 1130534358420930582) (lf 7315693637) (lf 7315693637))) (node (node (lf 1187857) (lf 3408225) (lf 9445795897723312766998) (lf 1187857)) (node (lf 91277957943850287122169894) (lf 116557896908816) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344237589254090412032012) (lf 9371954895824997842998) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307497500845) (lf 1130511270958104632) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5838725143) (lf 1008913528579162128) (lf 9076680890955053170744) (lf 5838725143)) (node (lf 103916265447589) (lf 774711505488019486) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308438262509879364) (lf 138005219033115) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9372058511608756486326) (lf 5239505895649074839560) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 794655) (lf 1376419) (lf 794655) (lf 794655)) (node (lf 2056381) (lf 900819992307105846) (lf 2056381) (lf 2056381)) (node (lf 8389369941) (lf 698140415144149006) (lf 8389369941) (lf 8389369941)) (node (lf 1729453183732547648) (lf 8781713103371979554824) (lf 1729453183732547648) (lf 1729453183732547648)))) (node (node (node (lf 11476770955) (lf 3506487) (lf 7674674278363839266836) (lf 11476770955)) (node (lf 11611234443) (lf 7084261372214724771856) (lf 11611234443) (lf 11611234443)) (node (lf 125907840344261) (lf 109962840309806) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 1044925283906158628) (lf 1892455) (lf 1892455))) (node (node (lf 44533509398541) (lf 3285391) (lf 9445669804630327558180) (lf 44533509398541)) (node (lf 8781505959783715618958) (lf 86871887822876) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886822541) (lf 117660629778496) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712696983726) (lf 1130533261996294212) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 963870386419851398) (lf 900809546141335580) (lf 9076870042139403075640) (lf 963870386419851398)) (node (lf 31339772698647) (lf 7084360459103108497438) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 828747552714588168) (lf 1761367) (lf 1761367)) (node (lf 2105577) (lf 6789068426640514777096) (lf 2105577) (lf 2105577))) (node (node (lf 352291) (lf 864786796906020910) (lf 352291) (lf 352291)) (node (lf 8389140541) (lf 1008916278968844360) (lf 8389140541) (lf 8389140541)) (node (lf 794719) (lf 1062927584632987662) (lf 794719) (lf 794719)) (node (lf 3285391) (lf 6789140486433576091660) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1409359877) (lf 3522835) (lf 6051198666989325418510) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 963877535526600768) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4362592303) (lf 95669054717996) (lf 4362592303) (lf 4362592303)) (node (lf 17248821469) (lf 936833944576983060) (lf 17248821469) (lf 17248821469))) (node (node (lf 95118293082253) (lf 3293511) (lf 6494001593950499291158) (lf 95118293082253)) (node (lf 97318390292645) (lf 9371720687753653223440) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259970569) (lf 7896071253637961613364) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621353597059760200) (lf 1130533259983028262) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 936845489248239752) (lf 3473789) (lf 7674674293757002055728) (lf 936845489248239752)) (node (lf 7084346957107568115856) (lf 98966515908636) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 5436448785) (lf 9371954907919625748556) (lf 5436448785) (lf 5436448785)) (node (lf 13724936101522781667380) (lf 1130533264412213352) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1286173) (lf 918841536971112478) (lf 9076843033735778336848) (lf 1286173)) (node (lf 9076653869361651925142) (lf 116558836432926) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843401) (lf 698139315498287116) (lf 1843401) (lf 1843401)) (node (lf 114852675792889672121417788) (lf 7231916385199915925512) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 2617434119) (lf 3162407) (lf 7231916388498450808846) (lf 2617434119)) (node (lf 101716168335525) (lf 963882481382768716) (lf 101716168335525) (lf 101716168335525)) (node (lf 12819226783) (lf 109962706092076) (lf 12819226783) (lf 12819226783)) (node (lf 1892515) (lf 1130500273559961622) (lf 1892515) (lf 1892515))) (node (node (lf 96216999387275) (lf 3490133) (lf 9445615753738217619478) (lf 96216999387275)) (node (lf 8707709976289488486540) (lf 7527136352371890192400) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 614411) (lf 7896071254737473241142) (lf 614411) (lf 614411)) (node (lf 15906726059) (lf 1044931880975925296) (lf 15906726059) (lf 15906726059))) (node (node (lf 83418980840616371454885892) (lf 92369916657680) (lf 9076734929752535203888) (lf 83418980840616371454885892)) (node (lf 64325255864371) (lf 9371846795140289593372) (lf 64325255864371) (lf 64325255864371)) (node (lf 5839167571) (lf 85221278965768) (lf 5839167571) (lf 5839167571)) (node (lf 65428660084791) (lf 1130538762238869612) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 122608365592727) (lf 107214598897718) (lf 122608365592727) (lf 122608365592727)) (node (lf 12953526453) (lf 1008901985317683246) (lf 12953526453) (lf 12953526453)) (node (lf 1826971) (lf 1044920335097200652) (lf 1826971) (lf 1826971)) (node (lf 141304358953199) (lf 9076680864566774104072) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 110512261111943) (lf 3211569) (lf 9445804900524521013262) (lf 110512261111943)) (node (lf 128105521225897) (lf 5829873768000938803216) (lf 128105521225897) (lf 128105521225897)) (node (lf 1153027620096901296) (lf 7527091332868290822190) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6778560549) (lf 1130538756467507222) (lf 6778560549) (lf 6778560549))) (node (node (lf 44531361898509) (lf 3162467) (lf 6789194542823244169252) (lf 44531361898509)) (node (lf 105015240155303) (lf 9371954874934276915216) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827939109294114897932) (lf 8265042170506912530496) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1067481769849749676) (lf 1130533261190987832) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 47830836371463) (lf 1134996725959720976) (lf 8781587028970692018232) (lf 47830836371463)) (node (lf 134702591025301) (lf 900812295054622750) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443416787) (lf 698136016694919176) (lf 16443416787) (lf 16443416787)) (node (lf 16577896633) (lf 7674476113383164837896) (lf 16577896633) (lf 16577896633))) (node (node (lf 237585) (lf 783720904101576748) (lf 237585) (lf 237585)) (node (lf 2056383) (lf 1008906383364194358) (lf 2056383) (lf 2056383)) (node (lf 15101305045) (lf 738668412469018638) (lf 15101305045) (lf 15101305045)) (node (lf 17249067233) (lf 9003083039456151584776) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 7453250302387237781643) (lf 3391803) (lf 7674728321559367811092) (lf 7453250302387237781643)) (node (lf 8633859947400709554314) (lf 86871082516496) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1026932878649893058) (lf 9298077843139431333934) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047274535) (lf 1071946881670430756) (lf 7047274535) (lf 7047274535))) (node (node (lf 5436219409) (lf 3195253) (lf 9445804912619148918820) (lf 5436219409)) (node (lf 35737416622097) (lf 810740302372831260) (lf 35737416622097) (lf 35737416622097)) (node (lf 8707854109071898132620) (lf 9298167925027583557696) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144045712696983726) (lf 1107993270875504708) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3825393685) (lf 1008895937198424092) (lf 9002947964452679057476) (lf 3825393685)) (node (lf 65424633159703) (lf 7527091324072197799966) (lf 65424633159703) (lf 65424633159703)) (node (lf 7986667543) (lf 936833943771676680) (lf 7986667543) (lf 7986667543)) (node (lf 2056315) (lf 8707529810309797806088) (lf 2056315) (lf 2056315))) (node (node (lf 1400995) (lf 1008913530592428078) (lf 1400995) (lf 1400995)) (node (lf 4094009373) (lf 954875282463555660) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 1130534357884059662) (lf 6376054815) (lf 6376054815)) (node (lf 3449251) (lf 6789194529629104635916) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p38134 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x184405584f70ef20f041df87a521ee4c7454653378596087a95ad2b5060d4cd6382866f0c954cce337856b2541474e23091d2a6630dfc98f532f910e23b434e532d804200747fc532b8d0a15fc245532991a620321d1c04700d10e861d083d907454c9e08092eca4f307cc93c531f83ea4c7a992c2c501a54c8e0fa837904424ab4351532183ea0b2440ec21f0176210c484881ca63f19fc01f822086df098c25b806c86d70dbc1e8836a994730a46518401184130a61fb83f107e630a298ed31d0fa61f4460d531d98261f3c60a531b80c605de00480aa82e705dc0058172a4af1d3c92b53198cf61944380869b11c6244c4838742842707ec1095317824e0522372c011013a4762370c6e50c621b8298ac3d7079e1f6c3e353138f02176404592730d964c4614c930f923e213e47c884ea61b06b409391d890a7223c429530b8cfa1a82984c27305b14c1e3398218a60b158c2e4438b87aa0f3c30581c6870f0e2c1c383eca607022c8075301887610fc11d52ff88720e6a97ec64900354bee0938170a5f320fc05a821ea5ef1e2c06951cd85b21e0c8e652f5910e23b2104c1f3004e0a4c10441c5833210d48e281c525e7049c0a652f1828e0da2977c075019d4bb603a80aaa53b0f3494e8916a3d306648f485c8a5bf050c96f52eb83a607b45d152e983fa4b9e34a823a89bf10cc26f52e583d6074c5c752e187861172498c1ed25c1221649883cd111e2212971c381125621ce4888872a5c3074c0ef8af4a5bf17ac0d752dd83a607b40f58b8ca5b713142e452d983be07ac59a41b1832e06c2934c1ed24d14b5e03a80a8a5ab06740cb80a8a5a7239447fc91511fd4b4603a80cca59f1efc37a427783fe09dc00d52cd86f20882965c43308a94b2616286f8a58f0b8c37c52c58086122a480c83911ee2402961c32f07d94b061ea83e705714afe0fe86930c954af637d8806a57704bc2c2854aa5731574950483580b220d495bc91510114ad647392b392122182958c69f255f087c956c6fb11c54aae489885ca553002c00880cca54f09d417752a59dca0d0c71752a3923a22ee48888baa54311842568480a53f2b1c53781cf14fd4a36946926d83be49b294ec92710f94a6e20f844ea5330fdc3cd52979226226a94ac5b70b8e13ea949c37917ad4a4667081d517294a3e0f982088f371e043cd528d958e4a2e0f08a6ea51303b407d80f920014a1e0c38181031a4182942c1b714e14a0e17786f8a503089437c4e099c12359c93fc17b1ac538260c381811c111c1e3c68706a4fb194c24d8470a4f7205c41b47078e0e172293cc3430caa00ac1055277824e052a93ac61108861f1a939c4010d961e7a938c19903891eae3c584370c121f8c3e286910816178c3d586bb08bd168e304927089bf09d418682f489b313642d184dea4e31e2c3f1926f886e1f1a936c1d315ed49ae67e8d370f9e34d2934c1df03d62cca933c5ed0f55117e3c487a90f561c14334864a88bb117c1e7845ca4cb011c03547f5800e1fd43f952638d821312930c92511a947de18691f6a4bf199423d525d8cce090c358525b83fa0e341268238a4b319541045257887a1f0a92ac1fd0d1e092411b47f78cf21a8a3f8c87910f61fc43fb890711d21d1431386a0a477000491d5253865e0e72928c5730299493e0088170a49b244c471524b824e05d23e4c78b0f91492647b887aa48f11840fd801a9207490c35047fb8ff6240a922cdff1bfa1722921d23d11c94906339847ea47f234c44b523d922a20d241ec12907d91ff6093836302990b7e3fe883c80ff067403f42db85be0b6c1f6523b8ca648e63509237a41211ca91ac66d0dbd47468e888b2a4671aec37a52318f1608ec34986950f9148be34a8238a45b07f411d522b824e05ba413c5e5104d48a60a1801aa44f17bc0d85215832e4852912c40908b5488e44a88179212205a909c197242522be49388ae904323dc41048f3921223ca910c5e109f524d64848934a43f178c90ec41124371e243d55219922a224a460c9271181200640088b2909b246c42648c591ba23123ffc7ff1185485e46288dd10ed48160cb9204a42b17bc909c4090361484644b88d31075483e2f68500a37f17bc8df52058be248123e1c78b0f854836238920b8d424826449891511c9481e0cc819d0199481620b81b0a4071aec36e486990d2244448e52018d221bd28ffc27505e147f631d86410de947ee31786310de947e64928916a3ef101c22a51f583fe08041f651f384ea0afa8f8c83f122622428eac78123a9475e20e91d69047246c41151efa3ba113a8f6c20d081a0ae28f5c0c9038d47a609781c490cf246c43351e788c611942e451e592a2253c00d51e38a7e156a8f0c53f0b01477e1978275081a0fb28eec919111529e605c8a78a3b707840f58a68a3b306c40d6840f0299475e1968380a3ab17743ce51d38cde120237ec8330df7244c41f40d38df618e437e40d181a20024069488d9262113c402c8051119216e402885a91bf1fc446f862ca39b47343dd51d191f224b28e7c2d9239b24b442bc8f910ad21564938854a397049c00d51c98332071a48cc91b123120ae493882aa38f24bc418c8dd106124964938924a38b0ef48e1c40508a9470631688e31226237a8dfc197014a209e20981b09007200c41341af832e06ba8dec4c109f1) (ReplayFast.packedGroup 6 0xec419d814d0ade4e6487980050e0218b43a186b30dd21ebc87893e18d261bd29efd39d27a3049c9e853dd87624f6e19d814ca6ab4374035867d27b208e444f88d311d601ac9eb869a84733e641c790f5049601240fe806b0cfa122c9958577213a0e3411c82330d264d5487853d9831243929ebcf9900d6194432990f3266643a21c7c04904960e3a424c88710914f560fa883f1136088424593d386e215dc0ba53d1873205d29e7c04700ca4f360939277003602842f793cb898613fa9e4c3a30b2e167492583b502994dc69cf8f9900d619f435088e3122620fc406909d008e049c9b85357a1c2091c031810726ad4e7e7cc806b0c9a194c9cf52af83ea1fdc16592aea78f041c06652b183ea0b2c95853b7895a0e8a91cc6510cfa00b42aa9238a5f3207497c53878ca21a6a9aacf9902e6018c062935491874c2c2a7c02d11ca238c48a89131126226c23884730916154c2a785fb097616bc4618580a70b4b34956d2ad0d414d5e9ab9030a45f07f41cc922ea6af07f49ab8515046e1a4c878536f8ec611721c1c1fd047208dc1c182da8dcb17bc372438f83fa0e3a7cccf9900d6126405b532d8e0e1724097854aa60b0b8497745718ae24c1297cc76b21e923b60fa8220901b07d433f9386816f3e64035867d006e02dc2bb848b113e226c469891311d6201c98586510ca643cc874856b270a2032151c6bf054502de9b78f99006e01ac9e4909d279643749e680b706e24d4c3ba884921e6221c47693ba901b3fe499681bf81da016205bd36f02e607d47cc803700d619f440690e1276e40c49e393cf11c6244c41f92f9043e016405b8023003e43a483781bf24954f3e03593bb261643cc32990e90ad64e129e6d36f00d6203c44388ed27761dd487953cba6de4f2484e880d21c207f4122838d009e4d5c11953c983023e629dbc04b276d4f1e7fc932d278b036402c52e7809e07f41cc92e6a6af0b841719356a70b1184035867d26161614326938521dd4cde0fa9336a78716bc461c8c31222232a9e0c67f26914efe03c85c8a773194c9b2c6790d3d20367cc936f26ca00dc3b590f500d612643ba90f32776238c489889b2656427433e848b0aee20fc093880d029a0ed49dc817521ba012c9a49030a6df3e640c690e4901b00dc03584990ada4dbc874880d26154ef60778058a7771944985438f8d2a0e3a967c6bb259d4ee6035867b093200dc245932b0aee427402793b782ea049c9b2480d804623ac469880d276b03e402c53b3a4124c2a9b4c7a30db54bd640792f50d3d43b697a880e90c7203418288d310c51a1e2b085c8851b00d4343936880d743b4035828ca7631a2c358538184c21ac2035c06b27023e6402490dd008e42741bb8689006243b43b3877321ea43cc2bf87010e8a242c47b8845121d23c648a88f0a75f093c03453ad8cb61554390481b9226206a9d5c28f0cae134c9bf53a5a74a06f42e453a9a5560c129d3c0d5058a0c129d2c68903ea4d4c10f8371058a05bc00880d4a71b07d49c653a390921c844438904a6e3010c9b853a18c12188a43ec92710fa0f329cfd36f254243a29a4c1f526914e760c1909ca73719849af5399a6de4d429cbc6410df1243e1bb935280d74e047cc90ed121e035c03580d727071abc032406b896e01aa9b4d2cd0e021d149b48848921f4e047cc90ed0ef612dc87287770ece1dcc87b90f521e61a143808069049e098486e90e100860de49668849107e221c489890f10ba4e0c3a190f10f5e034c162934ea72b11842405393831241ba9b8d353259a0dc49b890f4a72317ac0d6538f8c621be29c4cbd727122f929c6c21f060e4aae955883ea7170f4c177538988620e6c1e88454a7034e04876538786ee08829c2c4f709054dce2309372921b189c312857f26560dec44f890d0e894dbe2b6856f26de43a21a8c35906a20fb29c1c7770ece1dcc87b90f521e61ec43808742a703063414652cd83ea4b329bfc6b50d994df61709254a6f718f431f801aa6f30e141f65377858a033a9bad24f019920761bf932b26a6207444f537389ee11fa27ac4f509d217229b8c58902e90a8e16e82a300f609fa9b7c65b21e54db635d86f526d71d1c3255369910e243a9b3c91511c218b2486c8d31219225e0fe82388ff71fec44b5365830e41ba9b1c0750206033a9b0c1f5006a4b3634392cca6bf1aec36f438f871e08e29aec02308e54d6e35d86f8851b1dec8724283851a0a0c1e6535984fa0fb295bd2b711254d5e87893558a2a40c29a9c1f50d12088292dc68f24b54d462a6856d08e643a29a7c449060d4d362b684610cca12ac240534b8ada49da9a4c2c9043d4d1e16280d4a68b0b8c92a534384ba01b29a0c443267f184493852f983ea4be2997d32f10914cf6007866f0ad6120299dc56d02950abe15782a107d94b6e2b7835f0299207646988468b0f16ec27c45858c9e1a82228c6910eae190437f41c78b0e16142e441bf824e15b40a6835124ee06940d3804f21ba1a240259031001a00242308e751ce206d40e380a1013e120c3198631257606fc1f6827f058a20720dfc0091cea39c40df92da863f4ce435041c7824e15b40a6835f06a249dc0d281a7009600242308e751ce2071c22881bf087e0c7c05284830c6618c495d92daa6734a5c471431f87820c7a0e3ce751ce20fb40e382a10c16)) (q (ReplayFast.packedGroup 6 0x48be30591c8a3b31fac22e4cdf808e01ac8ec887b06260c7481a850b01a648e459d8609245e329e0c4901e9677168466f818903c20ebc80f8b3b028e329a91cc1ef19c148c62f2840f036148be09392fb02ea489e21d91c8a3ef133c0148653241649f28f5c3710ead477e2f281aca06b142c2849034a3b309848ebc06b092a47562859032a1ef0b8c87ac693046d43ce329930aa1e3193c34e50e38896111c3bb90e2a1df1db422e50e981d203fc8154927a3ce4cb21c1c2450705246e01d9320922b19fc9914913832e4c32488c19723b1243e33f92b0921b19fc351490b8cfe4e12484c041121923ee200931291f307f4918423988c208e247bc04f27a123be01993c091bb1a2c9c0428d86f20a3246dc0352691234e2309334903b010c40e48d18086243a467c1f324b123363c092728f571eac2d147a18f021e82103c1f3040d08160f98204841707cc10541a38322068a465c3a923ad06e60c981b8843b07d410e421f83ea087a447c43f23d51ede3c187b68f7b1e0c3de47b98f061ee23cec7810f391e7e3c0879e8f771e0c3dd4125911e0492414c88f105121fe46e887e917f237446d48ab91ba22fa443c8dd1155203e443880e8ff3234c3fc489f91a6227a40cc8d310311ae647c86b880e723e403948a991f222a2451c8f911451c0e4888702903f246c40f47ef92361fba453c91b114d2206493888090df249c43748c991ee242a45bc909116d205648a8814800f244c003470391f61c0a35cc8ef0d7116be46885ae918f232c2d74883919a16ba440c8c70b5d21fe46785ae903f23242d743cd91060f32408c88107991fbe43f83cc824b207c0924073902201ca003c7ef000d1fe63fc8006a1cb190436e50e1832e4e4286ec04326a542760fe9300a0df07ec98342098cb20822818c46525753fe630493149f33118c9314e758f12499a739c43323ed39c63c5926e9cdf118492f49078d1e4972413c197104d04c60cd81308e1f1e34387427f83fe09fa3e0c78b0f811f163c587c48f8f1e2c3e3423783fa08da11ac1fd0469131623184c48357065c0d541ad832e06b20d9c197036508660fd8218842f07ec10b421583f60852119c1fd046511f6230847c8907118424146c58f1e1b123d4c7890f511e9e3c487a68f4b1e243d2433984020ce22a5c4650a95070e0cc81c2839306640e441c1833207023d6c7890f59238620191d488ff118423f447b88c211ea44dc04f245d224e027925a854707fc15147f1809a4df2316c78b24e9121e2309240847700f40219028847313c423f416787c20f6c1ce406b82ce165c11c803d20623e6411d806b008643740fe862d008e121c1c690e5031241bc09392fb017a031400d863d046d121e0fe8173018a08ca11dc06b11c1059e0358f99074618b2035c4870b2e3e6411c804321ba07f401e90310c5a011c449806b02ce049c91580bd018a006c31e823a82cf3e6411c804321ba092c44d406b9f3208e402190dd0496224c483824721c2439401e9031088e121c2bb862d00d619f40238e711cea0dc41cc816702da088c87a80d50fe2062403e83b120de071c19d85690299241e11c8f99008643740fe862d008e01ac24890e9113611842b6847d254219ac9e648939f3218b443dc04700c9121e7cc82390086437412590e50c5a011c2438175024e4e4a243c2391f32010c86e824721c2092c872862d088e0004035837127ae121c985818911ca23a4837891511ee049c449887b26a24f72243c487047123867cc862d1167011c031489ba7b241ba430c247020e499241fc10d00c51fce05e801a844319fc0fa92ad04410b0e02481fd048e0b8411b42bd857a0f4c161462d8472010484e4565820e4d0a273c0e72509120600880a686b31aec36d42838cfa4f54926930a84733e640358e710c5a0a0c246849121d2118411c90e104ba4d0c9db8069021a4274005817b20de15b40a6847d02960d6491342398c5a1dac87a877921ee3e640358283092243a4230848d27ae08e40fa867d1cea39c434e88e311ce244c484883f10c24cc410f909d0592011c81880650202035c7fc844d06120a3c877866b2572120423f856509ce4e92359c66b26e50a0e316806b1f321acc83788e1213a0a0c870825d276e43a43ba923921e50a0e7cc88e1213a011c359906f0c5a4f5c11c81f500d619f47398e6f255e4c2c47288e311ce245448989090fe620fc44d93d510c2088410f848b0022048421282c5059217ec81880cf01ae04047fc8025000e12fc28b88b311f222043bc876b21ee43d4226837d05060c22359c62d1f321acc870825d11c2427402381272791238631692f904711d0e21c91de8d674f5c11c81f500d619f47cc930b11c6244c41f889b26a6087c2458371059215dc0ac9031213a0114925462d80d64394316848d092243a49c98f9908c243942b6848108fa18dc33593cf273918b611c90e526e24e4a11cc06b1f3243740fe80490472123424890e900d2092c87293931f320194230856d090211f433593cd273908e686e935520de18b411c889f11a623ac035867d273e1a6a316d0e51f3201249ab906f273e3e64024806b0cfa4c2c47189131136122c2bb862d27be43d2316c06b0cfa4e7c98588e31226226c245857711d223dc43d890711ca245444988e1265642747cc8049024e05d41b8939f088e) (q (ReplayFast.packedGroup 6 0x4ad625991a505864966285905ca1eb044c819c50b234911de91e820a858711dc12990fd04c246b432a82c304ba45c41239119020e011487a848d2066010c11088e306ee23dc86a8011050543d6022810700c911de083804508ee4644256806688ef041c0228067091a11da874c4af00cd40b61d383a106ee2f72161c6770cfe0b0c88c4477820e01140318261048e46b488c84770cfe0044816903288ef041c23b9019048e094c87e80270caa4464022804321d2407c14190d4a0530ddc92c4477820e01d423b824704a6446487e80452052123403250298caa19fc022902d0d3d11de083804500ce11dc256919088ef11dc87e8045020e019c24690f5234a40a48eb91190cee0b0a23bc045020e019c24690f5234a01d415580ab042a18bc23b82c3232240a488c50f5820e011487a8064a3af00bc32a869f11ca486491e8471251e131c1409326a1eb01d40838045091a12a48c890e911ee4c1488c50e98ca64c1a81cc4f10a7940ce12990fd205f195435050298cfe40a403a810124b640b647b88e2a0570b949b15029a3ee4062438c02f08e6082c2a693da8a0721c41c044fd89fa16cc28150218df623dc86e801123ad407e344804303ea1bec94b88f721ba122c037815d000d23de34480430df64ddc10f489b8ca64ecc92647f3824e1fcc97d47d585da43d2343c8e52432147c93e45698ad21a1a039c7d500e601ac81a86a521d11f563ea807311ee226c8108041091a12dc2569033205e19f4329901f205a0e3c97c501f91ee226c0c19020913723dc03980490faa123480f889b20721a1425b84ad206640bc32990290d261a9411b889720560b141c6902d088e4ad434d501f91ee01cc02487d5091a093c1258247206640b481584470d46239c47492b324920c1c16290290d2648b41b883b103120cec80f8127207716740a65029a06a01aa153c2a704771afc11d4ddf865e0d926edc695046d09f613e864a907f15cc24145538c721b6a11dc07704fd01ce035883f21d223dc814806b0faa154c41f823b091a40ac25b9033095a40bc344925b11c64a5c28385050df6087c16388ed0916239490c924d11ce22dc81d852b099601ca604c43508b501ce25b9033095a40bc32981f51bb6377c246859f0b3a2a4c604805d02b211ac29f902111060a0c0398ca6a077185481d87790ec640b448a9038a65b1a2c9ad52238cae01c4014828f0126488c23852bb899a49f241fc7d5096e154c3ea806b11ee40a48198689047612b4817848d107d3f9e21e83ec907f194c905924d1fce1a6c47186fb252e122c41f8047204220342bf92bb20594c8e2f187a4a6030f4c0d851d5870a05d281bc03f1019154e3ea86af00d6154c8ea48c3877605ca2a9c8c304ce1f540358553091a142c98090288aa7230c3ea806b00be12342858ddf1bb64084814902b03ea19fc11d86a311ca238c90c86fb252e437410f848b06e20b1c2828507249605d480f8121095a40bc926802d126a1fd42a9853f00e6220a461c06b23aa230c12e87d5091a23dc814902d007e0ddc11086510ca640dc999902e918709743ea805f091a23dc6ef8ddb204240a4819902d0cfe08ec256902f0ca6242c110837102ea049c461901ea6432394351531988864c5630891c8a627178427c530791c64c2a94ec6bb11a549ce47586a2a4b3194c11051d786e205d23eac7d523ae012447b902100d2092c9394145828a04c2926c0292499475e8eb87d524b223dc98393130ef64a72989c26324e64082983c7d524b2475c035826100da40d434588dd0c6247ec37c8441062a070494852b98cb611ca5bec15902ae2df292cd1d70faa23dc810925911ee40a495c930704cd4c36904846ca60f1f548eb90212603207495d52b991ee1f5481091d72572496297cc69b2072238c94b932aa5771dac81c52b9a0420974939c1832059496692c927317ea055c5af525997ea05645eb51d791ee01ac92c877b11ee01ac3ea902124b2475c9a6901f02fe40b2958c66508fd4abe2dd8622a53b40b48158447204240a41bb9388a50b10240d75275886a0702939c43b038143de19881308d4b091c02490f68d471a9431286a2a4df182c0e140258246009403887f4a4cf15cc8e95265898601fa931c4cf08e148de33086b0a3af123c81748f78a1601aa3eac04700d623dc3ea806904c6498a3eac04700d201ac47b91d724ca1f5412592628fab01ac133850b047640ac81990290cfa499c3ea4cdd80f213a47cc4935a4b6194c01692368fab1dac3ba83c30ef21a8c81c90372076239c328844d126a088466e87410fa9499e30a87792075499612e92638a1640b292fc03b2781497633f821ea4b7194c34f5259892a40ca926c4cf24f948e6335847e99bf1ab43b387730e1e192a653c1210fe923de47b83a296771a2c35887df23f523de023806b1676091c1278cdf194e43a41d385a10a9a142c6ef8ddb205640cc223867d0d46062447288e711d2407c90c88ff2566492409388f70ada15bc183830902ea1df481c902f206e09cc1b887cb0e02194c236931907621c6c26588cd085a0fe419f929ca1c7025400d4cdf9676093c8eb4b3b874e011c0358cdf04ce438c65383a70eee117428592391675438e1d38cdf04ce01ac02390e3194f49342858ca6a1c714841d3877708ba438c67e524d824e4bec0ba92418876) (ReplayFast.packedGroup 6 0x4ffe00e867901e24ff697a8058a7f70d3c86a53f98e8646b49fbc2c309323f6a1c4c743235a0b0c7ed849907114fd61709362a7e7131c23853f181f2451a9f5c0fb23494d9699488eb0fed482e070805887130b0c7ed8389234a4fac1618fdb24164b6e0c39094a41746d43a191ad0cf20b0c7ed803725b6122c288850d071246940408f391e7a4d949f891910ca6482c9f753f1894a499a9f7c65327b94d968da82c31fb600dc3a191ad0cf24b6c288850d09160e243a191ad237219448d280811e723cf49b288e524324f748c884f1094a4fb62b6847ca6cb1d0c8d691b90ca24d948da52db85863f6c8da8743235a19e444f88eb031a06040c3917121aa425409392db270e46e29f5c021004643f48c893e98ce6129411c53e784a220329f2c665094e08e29f1d09527bf0b0c0c38fdaa7bb11cc23885d50a7e4f6626d93d79152220a99bc18b22e11a0e3419336a7ab096433393d186b6085a9e7c023003e46449a69094a7670d149d953c9830a43529e0c65f08e14ece32e820aa71306348b852638cbe498a9bec18b21291b1626086c4a6e70cbc1cf47438e860d5a92cc25f101b45c43a1c2c3031a3f6a25ec665232111de02c92bd043d0e2628491b48707060486a43578ef645c21a7c2c303023f6a16dc35705560854109862f0c620d3c1c182db001208d413f838907d90d5e1ab9372858711dc8b882c30cfa1a248d69119096e098c9c942c38e8611dc8b882c3235a4df41b742c38e8611dc8b882c3228e203425e80090092011488c905d24be210437d923d11c646ec8d284b3021e01b412b90fd24b212448c884f108fa02ac2b68281212a00ac46752598586451c40684bd00924464022905d255a497a25ec743097a4df403244bd901a1d0c25984ad234a46448dd84bd11c6446437d80430a16087c82e82c5203f0404977474388ee45c4161914720321d0c86a925904ae098c12590fd235a446414480270cfe00fc46788330df64d2482e804527121234030901ea713496423b91710496446416191470e86435401f8263235a19fc12b90fd2032009c14488cf10661bec9a4905d008a48f4472880d237646940848064a4b31d0c86a90190586451c92c91a5096601b406b810920ba01c40db9389009244649cfc68912354e763bd91aca71349648d29307896601a292cd01924b201a424684ad096e4e248c85259808a49623a1d0190e864edc8c89307091a12cc25b91a52713226c8d65307a0320e8c3a1c47722e20b0c8a3825704c6092c87e91ad2232195433f854f106648f437d88e524be41743a191a52377125434f47438966042443d44bd893647dc25e44ed808a0404032447788ee446434484ed0e85153e0138289251d13b632684ed21fa197432f854e89db13b48d682c3228e11dc88c825b274a085c86a833b06ee4e04422877727111d0e27691ad0586451c23b9119260e43541bb93811082211491e9249273a43f412d8667042e1ddc19d874323754e7627691ad273e4644999934d237242541a3939ca73f13b48d6802f04160d143b991b8a60f13b48d682c3228e11dc88c8043260e41749a48841247a4e7c8c893a521fa4ecc01790950416049c19d8345029a15bc8dc53b3805a0d0c10553a5896e096c1d1539f89da46b4999934d276e46e484a825b068e43f49cec02b04154c1e27691ad096e21ec9ce934d260d4e768c884b70202042480c84fd234a133c2478d08a70300fc1bb88ec901b194c328854fa3224ccc8dc44ed88ee446433f804309da464499984ad237219442a78495234a4e04997880ca7030b0c8a380d72701153e2769191266646e432884772232010c110837721aa011c1418127260d13b623b9119008619fc79c8f3d0ca61244985822106ee43542a780470506049c84a4477a72246b423b848d096612b48d29191113612f680c867d0092142428591b520ba475c3ea824121f911de9c891ad09da3ce479e9393048243f40f9865508ee0d141a191b9212a4ccc2b79191029a00bc090812721aa19f424880412616239447192190fea4a5c2388473097a122c2ea853f0bf6156c9ccc8bb118d11de9c891ad2726090487e8655273211dc84a5399a726090487e9391235a195493c923d11ca19f434e5393809201a29c8c049096e4eba9c4d1bb24921d0e22483b089db13b43a1877323591d0e276933323220cec024808f21fa09049c8408f8ca6023a276c33b074e46e43a190fd06d6197423bc04921fa4e2412791ad08ee019479f8f3b011e46442b6847d272612548d2853109c213b42d081c725f14e4e98588e5247a082c013937d2031023e0178491011e082a23bc48d095a4644985802f08ee23929c4c06900c612dc9c491ac8e87012479f8f3b04821d0c8d6939180c601a49c4c48d096612b48d29191113640640809258a70b028c27e5381821241742239376a6fb0404087903320b91d0e12d80490e85204e3338214811f48f4472930a807301c41448027007207cc09181a1011e001c409537780760b2433f938ca6e70acc109537189e246929abc65f251e484423947438d1e199c44b8237042e1d0c10a53558ce6085a9a9c40708aa0f6c15f53518ce6085299ac2ab04294c1e0c49094a56b0984036480d80ca203402390d4a1eb48f4472869c85870b0c82e90f5256a01949a18047260b45c497cc18321a9)))) (q (q (ReplayFast.packedGroup 6 0x1a2410f53718ae61abc16d53378a9e03bc41a51ad858600dc7ed457385863f6c01b85728e8704a419c4573a35a0b0c7ed867d09324dc4011801f003a464484a90190ae646b433e82c31fb612649b880232322007c84a801d20321d0c24588e30df64cda3a1c2c31fb646b424c867d113e23ac2b9c74321fa19cc8d6938723720d8c2b9938926894e7699488eb270d4e2610c80a502a14dc68d682c31fb612643a190fd10224ca447582c31fb6126435153378aee1d0c87e82db05863f6c99b937121aa4e7411f9388a73b446486e837124964f8a9b8c2db05863f6c0c2815922e2437411f9118a66f0244026804b223243540ac90dc90230b0c7ed805927e24f9c16d47438e8620428d2c65500422024403923d0df6233c105925d07f209cc3ea481185863f6c8d684990cfa00dc0108091234a406496d933722322044419883b0df64a5c99490dd091601642bb815901ae408486a533785863f6c01b849925b6451c16d824527114b6e01080ef106a4f128d2c2c31fb600dc10191ad05b602441c48075205609a417680cf01ae482a819c60f24e120468d682c31fb600844678285052219541058389012202bc3738f391e7a00d43ea8847265206fa3eac67f006a4974476832d084a132e16c885710210d3e33f902e85b70b0c7ed84cb27d640cc1a788e30faa0e24048823522321a2416d84b10d3e46b21a7c4cb01ae40cc3ea8389012208d488c868905b60b0c7ed834f21fa008401a86fb043e0b1406892db234a12c425291ad2322034c22186110f8a188429c84c724194b6e1618fdb01f6132e81987d50712024411a91190d120b6c1618fdb069e43f401080351e723cf402c8809100e486491e86fb252e4a3c10590dd043e122c1fc832d084a09cc2fd83cd241646b425884ab234a4644282847108e6132c29f887ea573016482ed32911d64c2a819c7d5069e43f432a91ad0cbe12ac8c848ef8c121f123eacbf905b70b0c7ed8499235a0e2434582da869f0e241618fdb069e123424c91ad0d16199c358434f8faa0d3c9ce47d585863f6c3ea9337212920362aa92b88fab0d3c8d693d510190d3e1618fdb27120b0c7ed834f06b64b6a1a7c34f21aa4f8c3a182c31fb60e240488235223200d409382170c9a0a0a3a1c2c31fb602440258382897f4ca447591ba85a3486401a81f50046194c3fa847308e212fc2ea85171002220a11ac04d0fa9038633f86a0812303841618fdb20ba00cc048919100464fdc02c932911d608d43a1925b235908d64068235223219fc9ce42cfa64a087a070c09123220b0c2498fda8123038411a911905863f6c82e80331e723cf40489019269a15b48d6903321fa008416793fb00b21234250937108f90b3e32a80210cfe00cc4048807247a1bec467820b11de4974476832d07f20b3c168940190fa212c14c503381c215b4048901920ba4d142789032812350048d680e12806499c8dc8651046a446433f82c31fb6417406c807100660e242b6939508fa18bc3188673098e43f4048884125934b2410f409185863f6c00e8815247a0244105819f06760542a01c23522320b0c7ed9401235a19fc82e848d26ca201c37d803311da4ca4475940f280645c29cbc63b272d503e11a91190cfe03841bb90d50d42049c32686550ca243f48dc83630ae608649a291bf029d500e11a911905863f6c82e9401235a19fc9b288070df6236ca019146a8034d34070c2c31fb642540709336840b0d0c10240e181c242529fbd3fb20b903861618fdb20ba03849fb5039894a40e29fbc77b235a50048a38235223219fc1618fdb003e417401993f700b2500e99488eb0d42193432a865121fa500c8dc540d8ce64e52a00c23522320b0c7ed801f20ba00cc071925f108e4ca424c8058a7f70b0c0708fdaa7934ca402c4235846a1d0c8d648718cbe21c2928c60f23911c26121821685d71c2419c4235a7920b0c7ed83890d2608d484a93fb266e0b9e027838d112d08d69fb93c905863f6c11a914720ba038c1c4869300663cfc79d93fb009e049c11b889705d60b9c1c6839307da45c4a0090fd0042195402c8809243248f443893b3041646448dc833b24a150061b0821308264c5a9fec67106c6085a9e4c2c31fb608d48a3905d01c650348c893fd004243f411f93c922e14ff682e850b234a12949fe864d0ca250048dc53fd85863f6c24c867d20ba00cc11a914701c64ff2a06c67d05863f6c24c8235228e417407180332817008ca04c059265223ac92d53c985863f6c019920b21fa19cca0493c9272950261618fdb0ada4df29e4c4a520654f1632a854ea68b19cc24152f980f23e62961c05924e74ca4939520b8cfa1264010865527f912f613f83ec86af1b0c13f4235871208d48d69345009e4be41ab42db85863f6c2468493097a1ac211ad05d05863f6c11a849905863f6c019936520320b6c87e802124150b6e1c482e30d260b0c7ed8f3f1e7608f411b82db009e4f248b8423587120b8c3498f3f1e764f1487e823d046a034c37c843d0c621b0c10a821705524b0a9e2c6552789501e2e494058256152a9e2d32911d60b0c7ed84992615240e32a86791206153a97ad2f526cb007401993c4a36b049c1ad814c871346d41618fdb006e4fe41618fdb0712406400e81bea36b4fe48da874326ca46b2a01c25106ba085aa00c56b2729) (ReplayFast.packedGroup 6 0x5126219831508a9216e336821490530b6442d8516827b0ffc09e87191052248ca1454478fd2486aa22c2f908b5510e09594418e16152a87ec5e521fa4e823a1c70d0e8550fe2028458a87b05843de91c703714e863f193a0a8772e54a1d87eb03ae343aa1dcb9503a62b3488c8bf8a8730efc22c5437809e08ca88cc3c3223150d63a787c4a86720c442c543184460bc23dfc3d3079e0f4411182f10f7e0e72a17c40908b1200e4288803034550b6338866d0f5950ae050921490cb0c4422d45ab869a2194436887d115616ac2ad54298d9617643d05427882e486aa12c5d91199508e38c93e2a84312ec26d541f8c0e188aa0ec7e51149506e334935ea83322ec2ad5417845e4bfa3dcc4230f7150562988fdaa82724bc45f94118a3a185aa07c3fd0e321e72a01d02b0b014fee1db8454812f025c00d53f9865e0da29fbc5bb09fd4fc627d89218cd64e5243fc87f12414fae22791dd0f3d4f9e20a87e50bc61ea29f1c3fd10d21e729efc5e5035d4f5e20993d68263151409853d78bca3e128d6c60323594f3e3368216a6fb10dc30484590ebe1f129b8d2050be20ac490d530f88061774363879e89af101c18684d6a60b027c90252e18976145a79dc6331e75496602280d4a387248445f8616a373095c03451ad817206e28c8c43722e31f8422d514788620ee422a50d9a61e0a52429c7830e820cb442950d588620ee422c5043881615ca7f7c43f228d32c630084bb20850a6e30e87eb05350e2637787ba85370a6c2038f8506363fbc1c485330ae632c486a8d13090a165469950d5880e3fbc069845d0b2a05cc86c81cb0ed6435286cc17317022dc45d086ef0e8205643b590d8a1ab2ca44568b4d02aa1d0486c486990d20d32821c7bb23a2145a7f7c4370fc6116a16dc7eb05b50a6e3f5829a9bef051c0d74cb1886a116c085922e8537187414d48ad8dde2c6a1c1c6cb16a50a6e29885330b2a0a6c8b842db877e117214dc29b080a15cc45682db189e0efc22e84590216044421a843706ea2e9469d80d316a60e0c658808d1fdd0b6e2ca85310a660a6c2028573115a1b841df845d08b2042c0888435086e0dd406982db1bee1b2c797cc3f090a31226fbcdf7190e121463b4df78dde416c80b80b910210b6e5d38c5119262d5405c82da99631bbc64848ad880a229639787a885370a6c20587e90bc61ea43ba845d08b2044418e843506ea3fb2442c72d0f51214e44287bc8ae70c5426bc43308b513562af85c8853714c4299829b1a1212142ca8d1888371794942429b89aa435429886e1071212ec14d8cd9197234ec19683f908362d4c2f28409036206bc08281110266135c43287eb07f234ec22d845d086610d41d38c9101a62e941a586ef0172410c145905a89af10a43c187eb08b610cc21a8c91174a09cc0c9887c883714cc28c819f09ae166c69543cd8e821ee214dc4bb09aa435428c87810bb21b2c200829b197618041e68b1f0322023426d88a5115a22a44408829123e068c3d085510b3632c21e6d0d509aa0a6c36585d9097614c437085190bca10240d88081020a044426d88a9123e23343e5845b086610d42b98b78853712ec29886e10a66146414d84d709760f3420086cb0bb2023426d88ad105204dc0d143cd8b362d2a14dc4010d9617643c085190bca10240d88081020a044426d88ad1152221c429891f0f4223343e5845b08ba106c21980d3079a0f2c1a0829a879b464413983cd05323cbc1668df6a3230f0c5e044d5a1fa10dc30487e30f8a435429885330a321d342cd917109aa209668584851a49135625d85d509ae32a458f8cb9196611a40c887810d9617ec29f93d709a9135e2ea83f909ae1b2c38c87a1123e2484454880309aa04f42348b3c89af17546888b5308d2023409e882509ad04f61fc85d5011a04f40d151719a12121468c5147818a48ba88cc31d08b943f63f184370bca10240d8811108b543565da9095863a1fac97048b5a3f64ec242dc85b116920964548824a05723144975019910e24827f6cb0b03962d927edc4c50b913e1604f81b09e7f0ae479ec2790db53cee32086da9e7310c41d991c287130e2466ec3b923b120465b5808d15ed15ce0698cbb18b6309c65c80b90dde1b2c82d44cb84460bba1c4c43102160c749178b6502220dd418e81cb16150e0e05c8c9086eb179490942db811a1b2c7f642c38bca06c212fc037008601047c241bd8cbe153a0d3c14f032e069c2e4409185b615cc0488689223209241269147037a4c12048c2c31fb60e0c87e8811279e0e2404891ad0ae60b6c05786e71e723cf402590d51012201c91e86fb251e082c0de83f9228e1fc412f902b223245c480c90dd043e0cf41428375099506f61c4809126e2435440386fb27c6202491e921927be4254093804b21fa4fe440893cf235a15cc1618fdb1e7e3cec99b901900ea03540de8cdd10e2464266ec66519ba4f9a87ed3df212a20449b8865f0cba464493391b8a1ab4fe487e90d5228d43f62b9925905b543569e791ad05864ed47ed48118ae60b6c1618fdb21fa09648b8937d012215cc16d824322321a2412c9171279e46b41618fdb27d646442498811100e1bec94b90dd11a2122c1b890d50aee012c92553eba69a15ca9e7c57305864f3c7ed51cb8096472a9f3c57127294f8e8d6809107120b1417691192713)) (q (ReplayFast.packedGroup 6 0x744295548b9b5e171c0cd85b7033a52b400d84611d6e522c75d84fb099e123c51884b71ae603c408f8952a91706740cd94ad00364dec04484611d6e190c33083e707aa0f742db83e309621ac43b987770ece1dec3d48ecf1d621b7415c890729163a2c1ce94af86f22832a56c0890cc20f9c1ea85b703f6191415c86dd293f1dcca4f54ab89f61b7a503c379140d4dee0cd819d26f522c63a388b10e1d52a66f285151d8d529e28a8de4a94b142475d54a38d76337c35854a19d76142c6f2549f8eee1ea2a4ec19b033205c2a4dc1992521526603880dd0125525e248930aa92700dc0ce819901aa0bb46d594898d12523a95cc0370c9e126495c548788e2520e95b8058a8ff06740cc82ed01a9488e269922291eb23d491f8470a8fb48f442f547981ae0332a04d2b3088e0c22955d0ed00b126460ce819928fd25160c38e2a89930c14955821e81130f541f382bf03360f740ce8089128a07ec10192470992524c00d948913220a3ca3e8dc71b560bc479ac2cb140926462db85c70a020f9c0cb83dd1b863cc477a899105e23a7416589fd011a25ba4c8c681005209041218d871e3a03bc24980372811251604483d507ce0afc0cd83dd033a2644a419479128a0bc40fe9486928b51e40cd819d033251eca4b8f351e6239ec16582cd004e3a746fc81fd0196006c06b89449e6b51ec0ce819901aa066c0ce949503fa006c2308f34a92f51ec0ce81991b8e0b3406a8d9aa8f3525ca3c8dc2a907264404483d507ce0afc2e3819b07ba16dc0ce850108c2006c0fe82f113d65254a3d94972906370aa4bc289051e39eaa4ad495059a0b2475054958b8e16fc2db85c31bc20b2c92249eb833a066406a499181120f541f382bf0b8e066c1ee85b7033a06647618daf1d8e39944f582930a02118400d81fd05e23a2ca3d82d301aa3792044c3d507ce0afc2e3819b0b6e06740cc80891d8636bca498e65052627ac2808461003607f44c88e8b041220cc34480430df6087c16280d5017237924f5ce650526066c0ce89eb09a2134c75d8eb708c2006c0fe863708fe12a425382691369524e6d78ec307aa0f9c15f85c70336065c2db819d03f6491c264801b0a023adc2698657005227b44bd808712a6522c518847100c222646b9880f2909522e24884931d7e096c6b954839b56366c6d382c9051651ea264c19b033a522a044c4c907aa0f9c15f80890b8e066c2db819d29120a2c1478da703f6491c00d85012926520c5225493851e06740cd828b1b4e491c6db8dab2926010c344881f1ab6008c249948ea927190c31e949187ce0f74941548f833a066406a9207058a035c23b548da57a0162a45c21503f618d400d548987aa0f9c15f896ca90f27cc00d49eb833606744f589ed0035520ea4184d1099a36daa41cdbb09a63bb24b6c19b032e06740cc896b92d6006c4c981cb12d925ae0cb81991322072c4b54f35833227b44c980b91bd6134c6cd49e193e2006a40fc109240d13260cd819d1b86132400d81fb1cf60a2440f48b18eda1f1240fc3d507ce0afc4f844c987aa0f9c15f80891d3a370c373819d0332118477a80290d12010c2648e7b0512197c947881f1065132674e80430d12118477a80290c6a06740cc82150432132478e825b1b0e03bc2498059100e207e37d9349043e4d1c6fc44c99d3a010c34484611dea00a46a883e7031e065c1ee84910ca63cd4a41923f113e11cc238924d09161754264853f0bf6207c4588517015e0b24177896f011a2782a41c0430d1206740cc884711d6497c10f91bb1bf20b14785947f8212032a79ac4611dea124434c8e9d008600a46c3826d01de0d6c1ae80591c4e3cd44049219101902262e3819b0b6e06740fe801b08c218d428094831b863bd401480891cf6085412082431b0e3c74077849f006e19f4a04408988c23bd40148197051227b44b68089128b251478e84611dea197c1448029136e093c6c3849328fd25164a284611dea124446789e9136e20ec03093291b0e521601b8058a90751f4a40c28b13e551fe01b9336a8fb18d4230947d051e27caa3ec19b032e36dc6d38657042a08fc12082431b66356c6df8023093e19f434f88e5243211cc2a6818b0296367aa3dc19b033a27844ef801aa8f30a2c6d354778f1e1b042e4547583fe07f417754738bd601f403a85c907ae06c20b5c16502d6006a306c3630c1951c6230846309f11cd62e794208e531ca439a864aa8db09cc05a946ca8df10ec307816d24e151b617e83c7885a1bbc8e6429d887605a40e04297853a0f1c14b4fc3a2f2124c7e1472d8bd61f94396943aa8d7175c38c87a12546478aa33c6bd098950ee20b87a88b07160c2e45291a8764a42a13c5f1284d516e2f8945a919b0fcc17d946690ff21fc466460d8ce2086217bc74d0c1a1f12179c2f707b60bcaa34c5cf23862332a33c273053121fe25d887ea8cb088c1d041678446059c17854638c121f7ca30c4410f8d517e0509204a8bb178c30487db0c45516e20b81aea8b3105c90284f31ce9515e05c86ef05b106b605081aca8ab0c4c08282f4905f22a441754478bc6511a8e7c6ef239e1ef247dc27305fa23eaa29c7e708b14df63f1840b0bc64df43d454518816486aa1ec605085e1d04a1e544fa19a06dc82b5419a8322472a26c42f0c0a1eea19ec33d10f9512e21b87dd08b1) (q (ReplayFast.packedGroup 6 0x16dc2e1819d248e13ec9cd8ef908e21894314865b1e8e142c30692451c56523c7508243160e020c09a54d1806e0a1400e8033298a0162237c5c7033616dc0ce8dbf1b063c1ca62849729a2534c14494d4826b48643fa813508dd534e6df8d831e0e5314a6884970b8e066c2db819d29a6535673b81fb248e13ec25c8a310035534ea688037092e00740ce81990a12016499b8f211012189440a94991be6523c06a82ed1d31534601b8497003a066c0ce8199099e3bc49238e770512016440592b30a164e9c6f9547f8e4a1ea2066c49d01994af602c92bd0d050c1e392870f0ec21ea2066c1bd2422498a019d369019a0a146df803307ce066c1ee819d28fe0b1417882f503fa0c1ca60c46100350c1e6c1803701de0074778849329363c0c903853300b2202c9598306a90f066c0cb835b029151fe9b480cd00663c840ce81990a2a03546f940cd80660a1404483e707aa0f74330947f057253046c580cd29a2090ca4354d189621ac2066cd8b07ce0f743478d6f05e20b2c3bd87770199530625894c0a99f3a8428a8de0a98f124c76a54c187aa0f9ca3f82b900660a14a638907292a53041ee82f503f6066c0ce801b022a25224f5c2f113d5533633083d50b6e1ac431c87730eee1ea436d54c9803a008c6db54c787aa0f9ca3f82b9006606741f383dd0332035417884b1120d3ba6223844d1dd152f608a94b395522b1ca57c2fb1539527e32f9336a90f0bc44f585151abd51fe044866126be1b74a1ac19d03361914321801aa4f749ec0494f038a5e481a066cd7707aa0f746cb8457089231c2019c0890d763c0c0668032a6bf0f542db949e9417008400e8da68eb71bd43ec9434819b198436e868b07aa16fc1ee85b70dea1f643d4875b0f8900ce0448f0329664da41428dbf1b063bc400e80ef006639dc0de865f10764ca4249933726ca00d46f9947f1d3100ce6c186bb0cda282c01986770d2600dc74c8059100e523ca5740338d7619b49af80cd290e00cca3f8df2a90f19b49af84c70d761b74a598ef10b7e0f7402c8809243211c432d8f250f461bd4a4387c4819b06640669290a95f1bec46d8df29e07022435d9369050a0f9c1ea82b90cda282c78194af1b7e06740cd92471de219b4077801d298e3ca434280370336066402c8807252e4caca5694bd1c99531e01b80ef003a1aeca43c3d50b6e1d8c3ae8f250f52196c36d84c7290d52be3b380890d7616fc1ee94af0eee1f12a57c68b0de903361f383dd033a066429786f9019a0bba781c28526d2022435d83d507ce0ae43368a0b1b061a2c33681fb0d760f741f185c309621d9c3bd86b1120e364c6bb839d19be52bc6b74a0b833a066c92381fb07aa0f741f185c3091a3c0c6c1868b0d62241c12c87770ece337c6b78d77073a115c6cb8a0b1b253c0e249848d03f60f541ee83e30b863bc434586b1120e09643bb876719be3a4476a839d08ae3c0c77f8a0b86f21124505536981120f9c0cd83d5033a4da4a6494cd298e491c15c94b2a99b4da4a6684951afd533624c9368a99705f470f54c9a6d21264a6482851ab6362c6b586790caa43d49e254c9a6d2066c0ce9247298f1264a5dc4911af5502e9dc88118a2a37aa183c19703320c1418394bb0502023440881dd16a14da69b48285281603bc00e80372585502e14294c7281552ce33594b2a98f035c90394c0a987020c003540b83360674a61867d006e491ca058db6a98b03f40778dbaa987369c905c0372415530607180ef1b3552d608f9206a6d30a149b48d5b07aa065c1ee8199297e52d46cb845b01e61134948929f171e2cd429981d119f952fe6c585091afd52d614294b51af6194c9b48d8b297235bc0fe8197033214246bf8621297e2bdc0eb8b50a97f066c0ce81e314a2006aa5dc19703322d145cc81d11a3552e6021890ea6d30224a5c94b51af6356c14286bb033a066433e94bb1b264da4a6080d51abe00f4a5f54c1a97e010c01e8d6f05da357aa5fc19b03324cac2458d67297b15dc0b853698052194c44e889f243248f44758471278a4eec2638d6b1b1e19b49b454bb8d224b3aa5cc0890d76356ca5a8d7b0052194c14283d50b6e19f492d88e511c6486491e86fb08e24f142638d6b0cda1b6c3d4875d0cfa16fc1ee87c50dea034c34982c51ade010c10f54b78f8a1bd2a5acd5b050a066c0ce92471ad64c869e2923d264152ce277935ea96352c434986911d5152c67a586951d4152b601b848aa917066c0cb814aa8f31aec95f539d9d6e3aec97ec66b05213b2e31c86de9d6305ec71e4d498cf61a82142c28529163afc044852b1d6e124445b8d73006e194c6d780291a9215342398899101e06740cc936500b251e46f24d49850a522c75f80890a563adc6d78d491d96124445b8d73006e19f401480ed273a01626a4cebf0a563adc0cd819709221dd475888b71ae6062c0a58e14916f066425992908fab066c0ce864725f914ae33584a5052313bc23f4285a9163afc6a48daf01120f9c0cd818f07aa067475d852b003607ec0fe86370c8a0ae47328e8b004e195433f88b7092a1a7c47288e311d648f437d9329251e082c1488285295a4a846b9850926ca1f52a56c56d0ad638541a48eca916f171c2db94aa8a573aeca458ebf1b5e171c0cb85b70332118475b84fb099e25ec4cf924d112a22dc267849b01ea) (ReplayFast.packedGroup 6 0x13ec3148693029e254c783824f0eb6225a4a9c08303fa26340a78eed033606744a9801b0922066c0cb819912d2263c4e489e3139e16440b889d102ae39224f1c54d0272522c70f49538066020c0fe898d011218a435d85c70b6e13ec1f3819b07aa067412082b9003618d436f414f8066020c0fe898d050a053c4a9824f0482278c7788e77099e00a4144865f251e123c4fed21108e1278e24a889b264239aa4a9c0830c521b9c0fe898d0436254c2858e2a92a706740cd808303fa006c1428629046a053c07b85c70b6e263427d84cf0236254a4a3c50b1be51d6e34986bb0b7e0f74330875b0db5053e0418629029e08d44a3414f8066020c0fe898d1b6e093c12582411b7e36cc6d3802f0ca6126c0cd81970cfa46ec4729219247a11cc10592790a9a0cec0a78d9e8c53171c01980830b6e07f44c684fb0c520f541f3824105724d1c044462993c618a4783808303fa26347768dbb0336065c0ce819909224a449bd801b112e25a40cd81970342387c0a581490b323ce40f089fc8c53020c0fe898d0112066c0ce93690cda085c9bd801b112e3ce49cd8629099e4e9a9cdc5c70b6e13ec0cb819912f6267c0e78a1aa6d3020c2e385b703fa263427d808907ce0f5415c93478336067400d92958c6a190c36f49e193c236da81ac68f246d278e01984b713c527f64fe81991336074451149fd832e06644b2898103ba25d24f1c0830d1e00cc12792370111277e09d946a931b066c0ce94c0826b1f643d44083810626344a383e7131a27f41ea81350572020c14283dd07ce0bbc0cd819d26f6006c32286f9292a277c1449034931b27f41ea83e7026a0ae40418033050a022494a89eb268e278c4c684951c47123c778498d833606744c6801a93c7066c0ce801b13c62636a4d9207032e06640308967039626324f1c3d507c6123424a89211cee15ac2b682891e4a388c1b6834913c54d1e04483d507ce04d415c949293d70f9c1ee89eaa52b36ac6d392951b7e524c9d352958d12010c0ce8199092a0d3c47186fb268e087a4fec3d507ce04d415c80890b8e16dc23086350c8652aa4f0c2891cd504d604182850112171c1f3819b07ba16dc0ce81fb248e13ec9bd801b026a0bbc4a389e126b652524f0c9fd099e26a62858dea928f142c6cd4135810606740cd92470b8e16dc27d81fb0066006c1428089032e066409a8db7091e481c9488061128d25ae4c081cb135104d60ce819b03f6006c923866d026a065c4b58257042e0d6c70d81a112d125ae1ea819707ba066422a8ed51293111c4cd8863839625d209ac1970332133c4bd81cb133d020e6dd828501e6020c019819b032e06740cc886303f6491c00d8eed026a251e4b489438396263a09ac1990269218e6dd828507ce066c1ea8197033a066415c806b051225aa237c2b90dbd04d612d80611e0e12449484083a40e3a5414283e703360f740ce82ef1bde0b244a48947003500ce1f383dd033a06640198083026a3c3c23782f101aa14546f7446f8066020c6bf803729a20a146dd819b033a07f4237806b003611847768493293d11be142803326d211bc347813507ce0f741218237296a0bd209ac86301121aec1429369006611bc34586f9010635fc01b94d107ce0f7409a82ef29123a5209ac0890d760a149b4803308de1a2c37c80831afe53141f383d505da046409a82b9048625044a141358d7619849cd86dd026a4a524a1c19d033607f400d48638066020c6bf828526d211bc04483e703360f540ce849329263bb492382b881072784a688083050a4da4019846f0112146c43194d3099e250aa69c0370a12142c77c8deb0d761a2c37c82ed29123a42431c08313c2534428d828500665314263936908de02241f3819b07aa067492382b927364e9c2e385bf0b6e170c0ce8199006e14242858e7f248a0a2406a8059058a218aa68c19b033a282c92394c893c3020c263828526d200cc237808907ce066c1ea819d1ab6133c6bd924705724e6ca6840838066171c0cd85b7033a020c4f08d6b248e13eca6954d5848608d2a69c1fb03360674522801a93c3020c4f094d18a12362a4f0c3d507ce080c15c8d5b050a0a240449369006611bc0cd819d27364a5423089e0a9271984a494083892e020aa49c6bb060f4d7c36e4083850a00cca62936908de020c18353a78a12371a183c19b033a0c1c6d392472992250e2848dc70a16524c6cd4307806e022433083e707aa080c01082b900b2202490c93c11b6e14246e386bb0dba04d46d5850b0d12523c6cd4083850a4da4019846f0112171c1f383d50b6e00741838203019a0ae404184fb273618a2041c083060e11841ea83e704060ae41428033298a066c0ce801b023e250a7a3c19b033a26d44db801a860f0a14019936908de02241f383d51e8e0ae400e86610a1239fc35d939b0dba4a5409a83069c573be47158dea9e8f00dc2e380330b6e06740cd924709f6020c00e8285298a4da4237805910164acc7a381fb0336067400d86af14613d1e2e380330b6e13ec142819d03322a449d381189c5708d474846298a123be2183c037060d020ea688809050a0a24140801d006602249b4846f0cc200dc28480831cfe1aec9cd86dd252a04d4183ce630a161a24a478ddc826b11841ea85b707c6170c18392be8107142490c8281003a171c0cd81970b7e))))) (q (q (q (ReplayFast.packedGroup 6 0x2143f88e9c810b03340fd89911b0e03c42858df90a32171c2db808109fe066c0ce898d1e3a0214044924704aa3bd426789cd0035021600e803500b2201c94b86fb101207d42e385b7010213fc0cb819900963944102868921ba122c12c816102ba2d8457380850fe926364c88d8701e2007401a80591012486406685190b8e16dc04084ff249a3bd424384a18b3a4d12066c9911b0e0074078850b1aa2063c73d80cd1e3a128432a898d1d3a00d49ff805925b646924c6c50b1bf202043f8c04d01120b844c640cd9cf6033477a87f1136b26444ccc4971b0d1fc60cc84ab252103364c88d87003a03c42858df9093a03349318ec311321fc44078e9d132b00d402c49918a1637e4040819d033201149e38088931f013c1c68232931b06740cc804d01a925b653e81cb14d9259e75d8f0f0d063a52201c5dd08061e7a4a1c1610e823972421c291092237aa40ccbbb01722d7a3eac50b0e511da60e589988e53171c2df85b70b8637bc2849244841f066c0cb933a841351f418242059ca2061476e40878066021c6af804d1ade012c6b382050ed2082412c8d7706ee356c6b9820f1b0e0a3c1ea83e7057e0f8c1ee839b186108263b48033010e357c0268205041e361c6ad8d6f0096359c6b58265041220cc37d872921b91da601980871abe013410283d507ce083c15f8d871ab635bc0258d67102635ac10488330df6234486e8d770e530dfc3b48d9289934b3c22f4285801e003435d864b07aa16dc1f185c30dba086439487a9259e1c3a107c2050066021c6af804d1ade012c6b38d5b1ae60f741f184c90512083c6b582591aee0e6c1bb82851ade35cc1f383dd1b160bc41658c64899300cc0438d5f009a35bc6b9808300621d6c6c58285840a00cc264848d05091d6e16593a90d051326330800d001e0f8c2e1868b29450a161028033010e357c0258d67009a35bc40e87671b25081601980871abe01346b78d730106356c10282cb1b160b146c1804b1ace0f9c1ea8285057e361c1478197176a2c4c134826d0342521c6b1428589921aec40e86f90d22364a102cd5f009a35cc6c18285040a09b2264c495297614ac6bf42059abe01346b780310d12087c42192b3040a361c420923d278a35ac336804b1ace1324140821906b649fa264cd5f009a35bc018868909910a160268d6f00621a2410f8843256608146c381970332083c1818285018629c40e78a60850b065c0cc8b59039e2bf2102c28f0609021e40c87d5050a35cc3ad82cd1b161a4c1628d5b00e2020c01983e707aa0f8c102823f0486360c04386730a5612949ca933d057e15b41b48218810f35eca5d8086840b00cc0278d671ab635cc01885c707ce0f542db83e3057235ac1448027040a358c4a18d7704de4d346bd87732926363c1b38d870a020d142698c229287066c0cb824d0296360c2a6856d29764d5c6bd4205804e0a240f98123000e20cc9e282051b0609346bb48198a1635fa3eac033050a013c6b380af1ae606643ea475b80660a140278d67015e35cc0cc875b044a1f5608a84e6841f0a04107475b80660a140278d67015e020c0cc8115036e29ca237c87d11a90a160578d7307ce0f746b782ef0592020c0cb8199022a1d6a107c28910b635aa043d35b2446361a041c033010636bc07680db1ae601146f2408381f203cc0738d5b008a366a019c083006612cc044803301060a44043828507ce0f540cb83dd033211bc40c82b9041e1b4c0fd824104ae4dec3ea864b12ce11544a14967811200cc0418291010e0f541f3881905724dec10781fb0faa11bc369864b04b60a144c68a38903311bc044803301060a44043828503360f740ce881903f619b4120825b0432006c4b391c512da2636079852e92db285c18089e892cf4dec1f3819707ba06648e28943903e042429882ef26b652544ff896f03a2265240fc197033224e449e81cf1299206623780890066020c142819912864a4440c896d103e0194019481f851204246ee84911cee524c28a8e7e90330a1426380890066020c14880871cd6278440f802707ce0f746f59499103220ec9e28ef1049e0bbc74882c928f5254e017865f13fa06f24a1c0330106066494889431322366c044937b26b614546e34943811200cc0418291010e0f9c1ee881f05de093c297493f88aa52ca3adca63039629ca297cdb7092236fa237c19b033a11bc254c6350c6e006a237c0890066020c148808707ce066c1ea819d0952006c321852f04b611ba297c19d033612a400d8643011214bc36f46299cfe14546ee452f833a066c254801b26f6022401980830522021c14283e707aa0f7415c82410a5e1d6c31482f11df22644408452f87ce0f7429783e707ba0bc479089910a2a37ca3adc3e707ba1d6c1788991292a12444fd475ba6f618a61f383dd0a5f207c177935a895302241f383d503f6191423742918cd612a414840878c52020c019828507ce0f543ad81fb057226d44f080870512207c0fe8dab07ba51d46cd82c91371021e0cb896703f6369c0468087139624fc2978491138d18a63ad86291b7e0a141f383d503f60ae473b82891e8d1d6e0cd819d03321d6c4a1801a8eb7066c0cb819d12d2006a314c08300660a1404483e707ba198425a86b10d161a3c1788991292a2f020a7c7e708b5020e01980890b8e16dc04181fd131a) (ReplayFast.packedGroup 6 0x1bd43a392be82b719f424c8039031e35046cd8a631012201c90c92970916143c289850b1b7614aca6493ef1b6d014601c8051299200746cd850b0a5636ea028c0530066014433e84990062020c0cc8059100e1bec94b848b0aee056c1168de082b7126433e80330062020c02c8807252e122c2bb932911d61bec404921907ba0f9c177805300a206640ad8e8b045b43741b8817282b7126428580390b7e0f7492f94cf1d2a1aec06980890f8a4eec75287a30a561b6c74884c70177194c2384093806600c404180391d7e36fc6f9801d16be016440386fb012639340278e990d12236a049cdf31b7e00cc041800700a6054c028803916be145479086930d7600c4336800d001e024c14092810429024e01c86bb00e200741ea85b700b220244038815252e024c99584c71e52132436d4007806600c4041803907ce0f740cc92c114162d8402c8809100e4a5c11682c505de08bc0278225000e3afc73b8dbf1be639340f99337051201c43fa862516ae056c2454007810600cc0188a0b00b2201c40d92970cfa122c57e8ddd1b4e38d403880bb02b605844de800695fb020c905422d80662bf40298269045a020c6118d51241618a26a8d35b0071308e019805304d208b402780830062282c01c8b6100b2201c94b8809247a003475f8e771b7e37cc72681bd266e14549958ef10cba3c847948bbba53a3c925b0c49916bf2d7c24b8f0696bf1264249852b1de12bf60418053022a2a52538ce991d424ee474847058ca21c147004a63a6ca278a530c4ef090d27fe2858d5e89531dd425447fb8ff64eb24f1c1811b4527860d08b1e9397388c78349b58cda0adc10a49a78e52142c28a8f0e839b065c0cc81cd133607944b241cd839a07644ba499989e64b524c8c97f039a269a4c6d2070202041c01944a98ef21ea2233c14b06d90dbe0cd819d095106fe24a929081131a4437c4085855a216a01cc0851e1600e41b7803701123bd40df8e7b005e00e424681970332119c02c89310b3e00e2233c1bf1cf600e40428f0b09623c740448ef50cbe123482e41bf8072021478581bf09623c720dfc039010a3c2c0df836f8966361a0dfc67d01123bd43298039091a0dbc97a80810072022401b867d1dea008c24680851e1635440c78df9037e035c08580590066202440393290096013437d929711d6394474e94ad27724c7c2bd85fb02ba0b420dfc03701123bd40118039091a119c40381be88cf00dc0cc86fb240e034402682c5043e3a721b7c03701123bd40118039091a02147858197033a06646e1836f1bf204140548f03098e013423880d11d3a22441a7c2c5069d0dbe6e180891dea00e424680851aa2063c0cb819d06de035c07180a705563b0a1b7c0370046016440488070a26143c90c929727ba52b2044c039010a12947854039811200e477a949b08ce37e4022804b06dd119ea4d80391dea02242338e51008e361c24c89cb1e391fc63bd836888cf00e477a80851e161fc423381b7010a3c2c01c8ef51322370c0cb819914be06841078e2688cf0224233805b13691fc606b899101b6370a233c199036e2d921b7cd871ca212644c68f1c869f1bec10f403983324a4401c84931b0d00e62338089010a3c2c2e383e707aa16dc0228049008e37e472884911e3a00e412d8813069e140415f81130a6d0d3e12d80851e16066408789e109ce3b0a01cce51010a3c2c0db8e9d07ce0f540cb83dd07c606740cc80391b86043c1b780a71dba0e6c15d837704c22d6a01cce7b03360f540cb83e30072389c0a581490ade1dec1b3403981b606dc0428f0b032e066401c81a11d86044c52f4089869e361c0448064869f02241a792071bf10d3e0ce819b01120d3c6e187f11e3a036424c91e481130d3c04487f11e3a021478581990226361c24c9290869f1fc478e80851e160f9c0cd83d5032e06740cc8999021e04446c39291093e3bd492384f1069d26663f88f1d03324a440428f0b09223bd44c8c4f125a91fc60428f0b033226446c3899903324a440428f0b0112278c6c387f113fb044c03649e389263bd44e5d34d0ef6389c0c58edc93334f9477a8493252126462e385b70fe220d4044811321d2140429b4835821e019a3f8c3e707aa065c0ce825b04c200cc15d810f014d021604287f0869f0aec05642058cbe00bc066c835251d02161028ec3010a370c0818199019a0b940684205840a02146e1851907ce0f5417c82bb1322066c0ce834f1d3a07f4026801a869f02146e1851907ce08141ea82f9057626640808d87092e06649488e7b0042035c2e381970b6e06740218059265202b447584f909560d3c78e4999832e06740534991832e16dc0ce9471015908160428dc30a32171c0cd85b7033a081474e89911332491c77a84f925aa010c34487f10202361c011948e9333272c4cc8e509397272c3f849e1832e0674155810d014d272e02289b58302361a4ccc04b0fe126464c88998931b4d344c64991932212340428dc307aa0f8c24a848f1e3a3bd412d866710264ac49a6933d042e028c1b783689323066c0ce89b4840b066c0ce82051322361c02489b5a48e123c77a4991892e0816102804d0fe126360be8e26840b08143f8c50b1bf108160428dc3033a14642db85c70336491c27c92d50332040494884b929aa03362848f30810b02042858df9136a)) (q (ReplayFast.packedGroup 6 0x48c2c8814b1289048e0cd83d503321d9c7a5932b1caa224c0bc8ee12892088c22389c2816f00dc1f383dd03320bc405b89eb01a2012c06b8059100e1bec4b385090302395205bc7290faa057474a40938a2608b401c80070cc21aec345857b0db61b742798281056e02dc01c84f709e61a2c35d80370df20b1409182ed01260814382c9a91dd9024e07e8092824700e427b84f3098e00dc38280fd1d2a048c9c491f127811c1601b8059040a201c74886fb271102de01b8053016e03f402c88070df6142c37c8ddd058a0bb49c48e628af74d7c0034513806600e400385130af6012c026800d0cc21a2c00786bb0c9600dc0418059100e4a5c37d86f90dea0b149c48e3926561d1c754457b8d161aec1f383dd250600cc00686610d16003c35d864b07c6170c2bd870f0e4e1c9438492c10db915ee00686610d16003c9b64513a936001c28985c70b7e16dc2e1857b248a142c2588f0e8af7142428a84b11bdd144e019804d03320f9c1ee82f101a2014c258811e8a1f003400786610d761a2c32586f50b7e0f741f185c3116108b601c822d0a1d132601c8197033a02a405384c705020adc732865f0c4908b62898ebb0072132400384ab1d6e008c2bd868d045a4dea312c47124224a3a2bdc0070ece144c2bd94a51d8d15ee01b80390992144c75d800709563adc011822d0af61aec28586f905da37922bdcecf0d0a066c0cc8e8b103a38f4a4e8577091605bc450837110924372116cecf045a03946f2804d00963a2c40e8e3c845b00dc02c88070a164a5c6f2804b0459144e00384b10072143e264949a894f129c97e44c9891a124c24b939c897f1dec15b8264869f27aca5342d190223be20aec0350436038c02c88070df6142c4b340518926125c776400780a2126402880070072123435984931de1014602880071d7e05740298039032e06740cc82d11cee0adc05684f309910b4601b815d1de2197c0118039032e06741688059040a2024140921927e602b2168c0d701fa2664783415d8072066c0cb819d08c219ac27b8483015a4b5414082b701ae39dc010815d1d3207f400d8031009a013c02c8df31c9a2024403923d252e4a3c28a932b0cba3c8479494b11775057601080d7006a0164404923d251e19742b58f248127038c6f74051800e014c01c8199012605740118021003e0b4428c8051032e067405682b71cd63834335856d09050b460298039032e067409180ad056e12fc05b415d80a600e40cb819d069e0b4406b80a91332029c2878281056e22640ae80b685a30d3c01c803700b2202490c82d10a1f131c05d812285a300dc02c8809247a486401c8081032e06740568281056e233c168806b097f14ac735434f81fa0d3c91e850f01fa00e40cb819d0cd613dc24180ad0ad60a0415b88cf1d0600dc33e8651097e0162287c51900a60664264c4b925210d3e404948485a3194c0c780370cfa01644039329252e23ac245815b0f0a1e1c6a381f311bd024e01c8197033a00dc168809300b2202490c923d069e02b426384f309ee3aec93e8eb6869f00e414082b7119e3992049c197033a024a168c039032e067406b82d1004602a427b8eb685a3035c01c8197033a02a44cc80a7098e13dc75d8281056e3adc93e8e651132057616f88ce82b717ec33e8653237611c425d93dc824713cc27b8eec8127008c0108eb71cca13dc15b80ac80a34a4427b84b8800f00e401980830062001c026809316c201446d58ea1003a142402c8e95265223ac2958a7080a300cc003804d012600e45b081230096056c00e8daf1b4601446e394b9030a19446d9875f1b95056e33f80330062020c01c8059100e4ca437d88eb24ba056c16594a50a56496c75b415b806600c433f808300b2201c37d88ed252e20241f383dd009a0bc402580af00a600e40c781991caa354c24585fb0af60574068811f0a3214ac1688ef8824700cc01880831d7e36fc74c8f21003a4af2049c03916c2020c0198031000e013402580390d76024c09183d5032e0f740cc815b00a21a4404492cf0186116c94f415b80721aec057801d00b2202440393290df64a5c475815b1c72497416280891cba4eec9668e590eea39020adc67d091617ec28c80390d761b9c0c7932b0af6056c92e90dd058a05740448d5905a214ac77f415b807214ac92d8e90824736fc74c8e4d003a1a2440e80591e52201c1a780888127001c0ad812300721aec0448033000e012c02680310106024a116ce3d26563b3a091c0330096013416280c3006600c404181231b7e3a6400e868908ed048e01980310106014c0cb822d24ba3a2c6d58e3925b600747318a9512b229bc02c826d100e202ca4392b31c220c1409194c2845b00cc0188083108e4ca402c801d13c5056e24b84991e0d024e01c8051003a024c5af8e991c9a2074794409389324b0a028cdbf1b4636ac6e784991039001e01c80070cda00cc018808301261264028804f02b6007402c880710164ca494b92b311d6132411687291bfa14aca05422d8062013c6eb932b1c0619f401c866d001e1b9c35d822d257e1c148dd44c98066013c01c866d0106142c28a822d1c7a395435d86930df20b14112821505020c12116c031007219b4006932b21e608b410d94b100723bb47878f170d76234c9dd8f12845b086ca58800f007214ac77c8eff0d76) (q (ReplayFast.packedGroup 6 0x205617f94ae90230ff44ef47358a3a1cd23c3c60128d91e1620a9370832b04b48ea403b80764d22092c19502491c0e3c287028d731e1c35c43cd88520f321f5c41107d5203602693f48feb092481a47d580864e223dbc5d7281d1e8e205944a8e5300b44064709808e4bea382c40128511a062098f848c5317ac6fb462580824caa2e3c435245d0d560cc888e845b19b411641cd86aa07322d7c66f107d169e20594468af717c4a1d457184b6204a257c4af256114be0d781b100ea48a2289c22325fd0f362fe83cc8a23182421e87c48a1f24943dd87b70b4e0df61be887c89970c6c22d44c98872132a25fc61108861f12253c4bb0baa16ba1f5c72f0f4d0d3e8e49290860f15c449042ed8bde06c2168c6d91ce90a163a5936a849b01241238066845b0adc10c4221a13a49c20e6c12905d506fe01a925c834f486491e887082bb011c925415b8396075c53641238692082a049c25106d1021e956821e81070ddc110405180960352019c1b716b100c60e6881e804b028c36d4007800e00e40cc80930246009404386b329764a42012c123012600e40cc8051004a00cc3599291092a124477640258126048c0288045033200940df8dee804b024c091805102b60f7402483e7008a0bbc02380310072065c0ce8199004a20640ae805b010603ac35980a7015209347768281098e01ac32981a6804b00e424884951dda3a54724866b25421acc0fa925f0ada36ec42080251c3d057640c805b14f22a8a0adc04529410146091809300a200e4148822d02ba00cc142815b1d6e124445b4285808a0664421929082b7011c024867d03324a44248852f1d22056c722412380a2001c01c8ebf1b06048c116815d006636fc0248045008e3a646f98e4d031f1a240adc071036e246a091c051000e360c04980391e0e056c0cc80330d66272c948409380a2024c25684b302463c1c0ad850b131a37ca0adc045128d048e0ad8123031d09360cb819d0499063e01c8197033a063c126c2b7014d063e0198083031d056e0ad8033010601740c7c05f1529056e246803907ce065c2df83dd0b86067409180a701520a0426386d3031e056c0248045008e0b4417780890b1a01cc32a81a70e09056e0cb819d0152131c053828103364dec0ad801b049a194c0d3895d240e0bb2126c95d240e0d3a0add20702b5069e0178624831f399475b802f0991056e0fe9491134d048e030805d033606744ec89d70035024e02880070072065c0ce8199010e360c09184b9012613dc05682b704d23fb2091c67d000e021c0408d3f091a00e40c78197033a12942798d7b024604146af803d015a0a0415b8d6b005e0464419883b247a4a5c91f88e502b6122a091c9990071024e0fe819b033a12e46bf8461003601344ff4051800e014425b84b1297e1dec04940b78d12010c37d92c881271a2c01c8007096e12ac6bd8d73010e1234330819b07aa065c1ee819d033235dc3b9809303f60adc142801b08aa2522049cd771ad600bc32f83eb0b8e066c1ea85bf07c6170c1b38d8f276620ec91f8473101a15340d38d6280a300e4330800707aa0f741f180510d1e241c3588773049e09343bb83671ae6363c6b58d971aee115c1a284491941014601c85bf07ba014435d868b0ece1ddca5b40518072001c1f385bf07ba0f8c2e182f1016e01440188123008a011ca4a84a7060e12fc02d92370d1a1dec3e4839d0b1a024a25fc08307ce0f5454b8a8704b60ae2183c08307aa0f74140830700b6098c49f43078cc20c1a253c0070072198405b80510062048c0cb819d094e0a04053805b060f48dc31c8306894f00e40288007016e00c4091822d008a52541f383dd05e20b4402d94cd01462ea2168c2d10b8e16fc2db85c31e1e142c92242d187ce0f7417882d0869f3bb40758dea85db01ac0758ddc845b043c4cc4123800e00e40cb819d010e362c6b786b30d0635eca5f884109e648f40568281056e35ac08cc02f0cbe4a3a028c03900661984003943526be1ddc36d84f300a102de6b98ec7069e3b1c02294a6812706645ac8bc5177a250c5db405193d652a44f583e707ba0bc40cd83d5033a52fca4a845b00a2098c77489f713f2006a028c19b033a26e44dd801a800f00e40498007016e1a3c246822d0cc2014c1ea83dd120e1ac49af824d0eee115c028804d044a046404192c12979046624686b3031a531a028c48d006650d436d86b309e6014205bc039000e024c246866100a602dc345850f29261ac425f8032816f00e4049812307ce0f74178848d000e014c05b80510d664d3401982d10232012c24b94cb1c910b460cc80d10a2a1ca205bc0390126048c00384a7092602da0aec0d71332020a05bc81113d6012c05b41238926125c77c852b1e1d02de0c08e448127001c049801d003e02dca64934d1b3d02de01c80070126008401180b71cd612ac35940b78072001c0498023032e06744da82b704b202b427b818d1da9024e01b80070072065c0ce8513012602dc25384f31332041405680d705020adc314820505a102de0498513045a001c05b89a7007205740fe8081033606740cc804d25a2006c06a80d708c2048c01b8059100e4a5c4049219031e3c3c6a58eed00d61a049e0865f091612ec28893dc82bb090c4da4123806e035c02c8807252e06740cd81fd0036065c0cc85092522) (ReplayFast.packedGroup 6 0x17442e78cec951b103c0cb89a9a3ea26a41f64a8597722a345d642ff85fe2a12176c0a105d93be600e80ef25712ea64cf8993284a26c2546c2fd15192d5e30992dd03ae07bc53b4a8796b20bec5ab4a85950a2a1a17fc30105fe2ea24a2c00912892a1617d8a849deb17ac3404ef1879e1f121cac199072a0722776c57b2836509a774d3cf057d0abe1578c089dc347e43cf4edd865a3a626fec4091bf93b5602581709b57013c9164395872a0fb2065c0cb1b5535061e08d409a7f110c0cb878b082e47d469f470d8886354417b8174872b0e5438642af897e10246c984430c2249c41c88d7f263218b40cb878b0e1a0fb406f82af03560bdc9254ecfa5123d7c0798fa081f73b3c07a80fb1eb93b3e80280ed1f55032e008800b01950ce619c83ec8dab1b5439587a68e1b04b438683388a2f180405a85169d8f033c0e0488d911a0f3273ace7503d633f2761d1dd25353afe1de943e93ff183c4ff4ebb8dde390273acc111d76102473a92ea9d77077c5a849a78826269a75bc78518111cc621487309d5305fc86b48858862221270fc40b0862387a752c40b07953a861699104869b0fc41a64513866a144a434c3f70f3d1e8643487a093d716ec4f54e9d8276478a74cc27307f21fba604c40918113a5625980648a2f1bbc28b47a187fa1e82748c62f0cda16b2289c3bb0a253a2e416886706993a0e1d5834c9cff00440a64e7b81a61a5a426c14d28b508eea13857b082e1e240cb84351b264814a2d845b076e0734188831704750d0621883b708b10a5642687ef06820a5237bd2030d761bda73bd1fb06b139d621a8e6b878611626f0cd351bc2312a168c41505a1399620a947e9cc710541f64e5d825e172272cc2b90d76395633686da85d70bac728c0110016033a726c4c10b910e061d583809c930cdc1ce4e458616088c21c91fe9c8310a4398874102b24b8a71ed0552282038c7e64e39a70609926adc43f0332371c6ad83ec9c571c642eb813b27c50d2e1d5834a9c4f10c49fd47318bfa1cc2711c1fb03fa099a70fc7e7110b0ee422b43cb8bd2221216bc3cb06560b5a28bc4bb0a3e145a708cd370dde322a37bc62f0ded37ce0ac8df29c070eec1ce4e01891a14ea432c43310c937f61db845695fb2bf416c42e985d213226fcc7e10f890ba61f0851281bf0ba406f4df7876e117216bc39d04360b5a6f9c4290e824b8c1e64def8cce085a6f5c6670579229600580628e471044452435788220d5c22c471f88220efca2946278e46189c38f409381260db246dc6f111b51cde20887370bd21eb26f2cd910f2636226f0c6cb1a35377613d809d24c9375e2ce853a9b9f05a4a0b4dcba246437c1498ffe91370d946d982148f7b19b436e47318e821ef2393c32f0e621c9c44d4dc78f1e4d626b9c6390db9225e0b4816300350d7e1af804f05dd0cce3c6833286bf0bd41778693112d04d62f684110e5e04d21abc35f0af5037e03d835681b3037c6b980d901ca400269fc5f1032e509c69f86bb0c59370e39787d90af536fe45081970bde1b944cc88709b7717f46dbc741079a14fc0ac94029b670d9433883689b5f10ec1ce4829885a02d437786010a3e12ec41448b7865e22da443c73b0ef9214630091ce8b5b099c1378049245908ee11d83ec89b70a64a0088510b5a221c26d450f885a21542874dab809605ba6d3c7e11aa116a62fd88af1182160628b85a90b01368e21a91c89547179c27c42b181360ac4551801a86bf0d7ca2d4d9f91e6239a69fc789097e18b430886911a7d366e31e86430de9365e00c814a9b2710d422c4d8f8d261bda6c5c3d908b1361e3a081591f29360e197839a9aff49c402591c89af7245c49283cc9aef4bbc0e04d739eca3fa4078904081bf3d947ad80df1f41051e2f581469adf0114977435386a60fb26b5c32f0e9e0e726b3c04702e9358e02488969abf0c5c8e24d5b8f1a192a6acc26f04ce01249744d53a38e51326a8c74f097d2406480872091f3184422188f89a970cc409383649a930cc41b34d478d16192a6a0c73104220daa69fd1e708bd308e1ed82c0871318041c44bc584460e725dec20113512eee0a9839e96c316c49fb4b5f8f1e09e41f6450f8a1e0b5a4d3c0a5134d2bf622180af2629270e06489c291a7509480c88d29547099c024826e952f472403a894694f3013c11b4a7180f6251a23ac5e708e9298e20792f091a7176436588d29417155449a49ff82d649c24f5c4c3128d23e647c804d2629278e317938e93bf0f841e983e704f9272e1f083d306cd270e063801a937b49c48f481748ff71fec39449bb94a2293c32549b98ec624fa4d4c3310035269e2f781b28c5317bc2078629035e0d5437289998282006a4c6c0ab036109f68fa827d07d9256620f895892cf4bb40d84959883a318a199c33307d9252602788f8928f49c48e4804b019d2516008817492870124119447588ea13e2044c4bf011218b249fc61108861f2246dc6f30c9514be2f5852e91a7022c28f94208d8b09e436248cd815e472245bc43b07d922c642788cc9143103c3144147881a051c05281b29137192c44782310739224e3899366911f1d243a8864a90e3103c0d748498cfe1612421c19728e520fe24a889a907719f48dd481f893647da265c4350995206e33c858482b7074c0ad48198ca23522091c65d0245)))) (q (q (ReplayFast.packedGroup 6 0x4d3c01e839b01e6244c7218ac326b2397a561c78b00861f5493f8683058a15dc2288e56922719fc3c7878b007e4e04998821f0d063b8c77382c526ad03ce12083e507be095c01e839b04a621e49a7929707d21e342de878b1c7619f4020862509163aac2bb87570d220bc49908ea31bc6142474b810924e2034201ec67d0482094c12b8879269e1bec01e80f324be23b42c892970df61a0c476837115861e343c5891302ba1d5c34881891c592b0e3c6878b1dc61a443ab89138aee122a2c8c37110f24a5c12b825307ae0f7c2da878b0b223b9c6f4845524fe15dc3a0815d035e40840308ce303c22cfa2c8c8790df64a5c966927f0aee05740c48e3081e700f4120825304ae21e49a786a311ca486494b878f07d20f5c1ef878b07ca07ec245857701e6244c1ce815d0b22384c9a486ff1d261ca46b381731d4e00643388d5a92271e3c3c5920081e73a3c1f483d70b7a0f7c17893211d46378c2848e9708aa042422380d1152e36b40798ac68b2309040ae8e1304ae3a3c12d86a311ca23fc90c8eab0d2e25140b9859100c212b42598e931d2e00b492692bb017636b474f84c7056e02aa2c8c78b10f616447498653005a11cc2a685a11fde034a2c8d40d2666153475386510e020d1c390403d808600f2244c5890ead00f612082571226094c43c934f0f1e0fa41ef878b03f600f490082f0807b164401e8de326d2011c1eb83df08aa111c2449291142e019405e8896891300f46f1806101a2111ca3785bd07be2a5c6d680f309122b0a2c8c03d1bc64da41eb83df08aa111c2c849138482094c12b8879269e07ec4898043007a378a489c04312264da41f283df073a011c0c48e1302ba48ac062859710f5244e9b483e507be0e741eb8455088e010c2c8c0470312384c0ae922b0b22285c03280bd02d516462de83df0b6a01842c88a97122649da9b4c0431d1d4d7e0218e96a69f1bec7468eb5269e3b449acc37921b94d3e37d8eb5206e38fc37d878b0b121f5486e82c506e2114476485150a12379c75e8109204121e6129825b11c621e43518ec090f3238c12b824104b60f7c1f286a31db63a6c02188790e762074966839d1c9e211c44f927f0aee0574550ce2503123b6a43cc25b0482094c12b88e30d463a6c344804303f63cac9ac821f108e227c93f857715421a449a48ef3269e21e2550c3e907be0bc479185150a1237d478480450212033c03a8dc11db60f5c1ef845501e6111c55048798f1e1e343c587570c960dc400c8edb112221e41eb83df0ec61d7422b8f2d1e4e11243948a17076238942ce93daa69f096c120825711c61a8c7798e9b11221a240219359043e211c44f927f0aee3cac76d885d0f1a0f7c3c583e50c5e19c410887571e4e0e6c39480471c4a049c0a687630b3a3cb403280d7269d4d6612d8f2b04823a6c3c7878b058a0b2c79193578d221bfa9a4c78f0f1a07ec23086730c954d1e16286fea67716149c38f36a6573b7c1488ed8a6431bec92f931f8a2a3a8a98acef325fb124c6c246fd8ca6194477e41198d1200ec37e8118a3ff102c8ff52f58086021a978c6330a954bbe145928ea5d3039c9bb52e3a8fa0c2296ac1c325214b3e7cc85c8a5972b843658ad0a593194ca4b52c5881206aa3fdc3470ff5021e33f8086a58349c494852bd8822178ca0e4df9886e37e2958c60b086a49c241ac4b3106929e6155823d042a18bc53c52ad87c60f741cd509b86860d1484d529f814213f294ec04500c94a2600e93bca5070aac9a852818556204a93fc689258923d6269802911ea4eaa8b0c06b22c249f61a49076a4cb110c9385263862a117292ec45921aa10dc3ab523f99761c6469652238016052a903d20717f148462028fe908b1481e02b8a948f4f102c3d349ff886a27fa901c7e50af547fe3f487a89be70cb46f951f988161fa422d51f78fce5142802c72f20093a963f38ea4a3e311043e151e58f6e1c64a0c51dd885e06e2820c499208135ae1da8d6a8dcb065c37246d5882a1b528eac10d0499364e2048d92871310b41c441238056048a265c4070995473e1f380070d8e0f5415f428380860a0a810c04b2041214e2148852a05b054c81647f380961fca66fc6a919bd471e0eb81e312c946ee0eb81e315cd46960eb899aa20b0d9c93383648f3b10043ce50e9879e0e7a86bc0090159417689684931f412a8e2b68aa29ebf15ac1b44f57809e4bea06ec0d901c603740758f5e9e0f03f407b8f56814f002405344f789ee3c1a820c493225d40d63cf89190846222c22750199f4612447cf500588221eb27ffc3d923913fa61ec83cf06cd3f9e01a89149f2b00440554f858256052a798c1fb1e613d962f887ac9eb71014965454580f60fb20adc61302b505162a28144916f066445b4f4b82960daa7a3c999035d3cc60ff82ba9e53173c2e68ce4949717442e68a4a9e4b1b1c0034f2185160a248074f1d8bf251a278bc65329713c4e332939482b7056c309893103c6297a767cecf251203d407f8f5a9e1f103c5de836906ce07ec4cc456783f607f413543318d2a4b9c11041458662051226ac56709a92bbe0eb81ef03c62bba785c66b08f53c1e33584829e070f641e7836c950f2a1c5ae4b1589a630f21fac3f507e60fdc58a4d838f160cbc7f34a678c2607bc93481e314cd2a16025804d1b050bfe17f8a849dff) (q (ReplayFast.packedGroup 6 0xdc9a48677007a1a6413680870f161a5c30686ab1ea20b3c9c346ab8ce61e343c4856b0e720d8c0c58e308c1b126401b878b1216193c3288a0d01a63cdc185860d0d551fde01e869904da021c6b880430fee15aca06848d0eba24546ca47f7a69219cc01e83d707ca364432887f7281a11fc2b68d6501260d1c83782ab134e27846ae47f780861234252890b1b02365428486911b191aae0c58e28810f021c76b93490d561aa476d46ab810e3b5c9a48677007a35e47478035007e1a6424c826d0d563b6435188e311d61bec994821f0a160b146f4804b26c636d400e80f100b11aae24c878f0f1219ec42487f71dbd19ee24c80350f16238c37d9297043e122c162857701a63b8c28a8de902164082167c8e3043b1bec16740879d1e00f46bc803f0d12124c10e826d1db6021c77185150a1237a476c810b24b6012c2498689006a238c37d929711ee4374245801127a5021e329803d1af2124c01a878b264a021a10ec03d1af2124c74783e907be07ec12a86671d6a0874355868b05e23b8c1658c76843b3ad4747878f07d21e341ef864b043a0bc479a8ee2843b1e2c6cd403f843a00fc7478e430cf63b9c01e8d7904aa3b6c24c867f006a232447186fb252e43740ac848a919300f46bc82551db61264464875d1dc9232633f93868cf700f401f8d791d1e390c10e82551db64cc437d88e30cf612644644a359ebe5032464c8191dca18340be8e188cf7087412a803f1db63a3c72193310df6238c33f82ad21e23b7a12fc4d308e100fe10e825504be00fc33d81851c9d19ee10e825f007e2324506867b007e4d8437d88e321e206147294a0d8f1e1e243fb403f84aa00f46c28d711ad24cc437d88e3007e19fc01e89150d3a123432986511afa36442b5940c8fef0ab43de425f843a09541f283df073600f43fb934904be4c5424c8a0c84bf097c51a8a3d1b0a35c48148d7c947b061451ac78d0f16393c72f8e470cfa1d5c2bb848b26724b223fbc03d0fee35c4464c1851c751fde01e87f70d2236540c28e5e8fef00f412f821d04aa0f941ef839b0efe1a5c46483771ad235147278e5709321fdc47288e324324a5c93f85fb0a1214347258a351c8e28f40c5856d1c1528f6252940c946b1264329802308e611c429f8a0fa3c217549e14a0d891a00f46c28d69092205fc6be8d650ada5032464c67711da1bec471862f04aa00f43c787890fee232418586dd030a36148788d88919319dc47686fb11c6095401e88c88fef35a47278e5709321fda464c8c918ca12343c58cdb0dde1a8c79148c98f16336c1eb83df0f123364662876311921f3c22c8cc091933cb424c8d98843b00f413686a904391abe1bf857f15dd0a3678284931b3108760fd83e507be0e6c01e826d0cce1d9c3c7878d0b7a17049a4864b0b1a1dcc357821d0b2221e446484931c8e3b5c77e857f051923266bc8d6906f215fc50748799b2a124c780471586f20dfc72145919ae2124c749421d8b7a17042c683e507be0e6c3c58a0d146a28f43a08ee71d560ddc72f403d8482094c12b803d043a21e438a848d11924d24a0688c90ada4ccc24a85910d2219f434e88e30df62bd475a8e8f1dc64da43414af595ea38ec0bf8e1295eb010c4688e3f0d06395a464c67d0922391c7498ed7206e1bec471875d0dfa1a7238ac879043a00f4246825704821c544644ac38c4211543f648c989222b0a3a2c4911e011c562de85c10b1a0f5c1f28673281a11fc999854d0ada0da410c89a70e2a3b9c72f817f1c611c561eb83e506d20f7c1cd87151d1e390c70c837f0afe325c09b8b268e2b19f438a8e3b1c263a9c1bd857f068e325a38ac3790e2a396c7058651068e1c049d190dc8e2b40dc42288c90afe0de43c4817f19a6325c3a287151c5d2bbe1658c609587391c0c18ed692272bbc48981d503962cca489cb8d03c22bd243cc2530482095c01e821d091a21e4561940d10f616242b689129587011c24683df07ca2cfc43d858915860e7491584911dae062470e4879891a0f7c1f28879073a057443d817312262b0c59fc49509223bba561c5bd07be04248e449138cfa12341f483d707ca19cca06847f266615341b4821901460afc3638291092a3c642c8932b26be3a5c7108f1506f21c044768347274521e633e848d0f1a1e2c248849510f24d243ab8e9306e21d7486e8591265d21e63a886910c5e21ec06b83e907ae0f940ae875d06d20864140859110f23ae475e829104720afa43cc67d0d3a239c9598309088e3a3c77193690eb5164632786510dfa3c541488f3689130c1442e92b30df6239c3ea869d0ca23a9a10ec03d04ae094c120825b07d20f5c1ef83e51db63a6c760821d0b220dc41bc8f2b09121a441788f23059616240ae8e250ec61d7422b8f2d1e4e0da4224834718a512263c6878b0911164674d90dd1082011c02181f51db612342de83df07ca16441ce87510ea64d24779848f1e1221ec084810f1bea47246e0817100e200a465345919d36437442292491d82111c1d88189067638940ae81270b26053210ec25b04ae03ce72781831db500f601e825b10f21bec12b8edb04823a6c1298ec101e6393c94b878b00861a243ea90dd24fe1a0c01d82c506e216442bb84511e4503ce3c7878b007e4e041bb86830cee08749a38f22807b21e494b86fb04ae094c12083df07ca) (ReplayFast.packedGroup 6 0x1bc2a0803f048600f40438d850cfa08f46ba823f1af21e3c3c683d707be1e2c0fd80410c4a122c6ca85770d2a1d8c3ab864b08ae366411184490a1a28bc4fc86ef1b1901be01f8243007a021c6c282e51afa194c2a0867d047a35d411f8d7907ae0f7c3c4866d0ce208446c48d912676239490c87291aca01bc245857708da35a43128d950ec6115c6cc84491bca340a236d2190e52359447f8251024e36540a687010a9a1c6c23684730d9200149b3406f8cfa010491d806f1ad10b9601f803d010e1e3c3c684610ce64afc6c682e50a123602172c03f047e08f41eb83e5094a0b921ccc3992819150601f8243007a021c6c2823f047a0f5c1f2848d092212546be8d8105cb0b94a0643998ada3d7a172c56b0ada0da41724087807e090c043823f06e3063476d43638f1e1e2c9f04087831a00fc043878f0f1a19cc23092bf047e08f475a8ee30a123b649f4852b1b6a3be476f4087893200dc01f823f047a021c1b18eb51dae3b942a0820d2592008c47288eb24324ca405d8059098e035c07780e31b6a4bb46f44363810e126433e877f0732008c1b18d5503160dc21b1c54106c6183601184990cfa1dfc0c58d4306e34b2447288e324324a5c1b880bb295a175429f855b097617ec9cc45418ce21e343c487390a9a127e9648451a4120dc21ccc0871dfa062c0c28e1d1c8e15bc3fe42518f1a1e2c34a83990ead08763ae8f00810f00fc11f8087031a3b5a043c03f047e126401b823d00464eec475932900b2063407c8eb4807f00f401f8087043a35c41288e9308a21dac75544518eea3a9c24f881911ca238c90c929706e21ca4312854d1c2646d471d4251807a08746b8803f04a23a34043867308a23a5c252823914c236b477c8e9e88a31dd47538651093200dc9a48509107603f475188e311d61a4494b93291d56189402c8e3b003e384c1ad83738ada4bca10ec21d007a0dcc47186fb007e09446ba80430d06363422887d48a1b1e3c3c586fe894f12443944373843a00f401f80870cfe1a7432887751b210876043821d0df6238c24c86a3010d0dc6329849f26b90876043849904390b9683782cf87d20f5c167421d810e00fc10e82e506e22432172c02306e5087601f8251010e0b94253850d11d64ca410e8371806a00fc128808705ca129c47593292512238c94b868324be19fc4768371037e0b146f68db900ea15049988e47009649fc47b857701ae492c02c801f1c39150677d878f0f164d5c780421d80460872286c6fd01c1129e33f8eb90046194c1b98ecd0d42194c472921926ba1ca42a68e1706b6053409381811c7d0dce329878d0f120d7433887390a9a11cc90480e085cb021c01f825904a20b9410fc373269206fc16293bb1d9a1d7c10f4373a69219fc01a88ed06e2238c4759329094e3b243488ed1266238fc2868de70a164d941b98ebc8a1b4a5c93f85770096492c0c38e16894f129c2848ebc894f23ac9948035094e4fa40768db0894f016400e8373a7d236c2172c035010e19fc01f868305ca0dcc78880fd094e0d741ad8f491c5a194400f869f21da2652253c0350d06497c6ff867f11da49cc9448dc9045a3ccc42488e3252e49fc0ac8e57009600d411680751e66491c424812711d638b4994801f00b10dce253808685cb021c01a868305ca23ac994928906e6129e0df8451858a4bda1b9d3e91b910b9601a86832692021c01f825910920b94348852b1e650b969a481bf058a087e3c58e7a810f00fc12c8e9b007a361412883e907ae0f040438e4f043e4bf4779906f092e3c24167d3e90a560afa10fc259103a1dac7954087807e0eec1e08259007a361412880870125087607c89948127361477980231d363b0498a8689012637d401d80e3108e4ca44ca40938046012c07c89951012201c90c929724fe15dc9258e250e521dd479340879d3600d4760934920de0a0404386911e4603e43ad40879d360a049a480351d820fa41eb8697010e370415f80ef0ef214ac7968f09092e4a2440592b3089a0c22043d3490cee11840fd93e9006a3b043c58f0901fa125c2858df5009601d400d81271c4a007c02c821d100d00fe167803e80df1534979403f807e021c01e81fb1b0a199c354878f0f1a192c03787671b2901be6b883df07ca1cec1bc839d142500fe043803f007a1a641368093059e35c40378d7c824b040c976406f807a4b2432984910086242c6ca867f03ea34f40a9877f0f16239447188eb24321bec94b821f11da122c162837106e615dc2fd84511b1a145428685090dd635846c0936700964d8c08588f70a82357403780290ff211cc23885d5094e231c09287290e050b3e0c6808681271fdc24c8673007a1a6413680870f1a1e24049860d05ca3a9c2b5873906c60b3a172d3490d223aac33b878b0ca24e1c38088e511fe1aaca0684a51d2e142c6f182e501a51aae2a6856d0e420d1c709460d9d46142474b84a5281a15b4167c18b1c25024e3fb9349007a1a641368087007e0b3c34885890eba4d2433b83d707ca1834049906f06321aac46449e1803a007c6d048c9831638b2355c4990a2a1aac9c388e32042062c6ea46ab831638ba306c499269219dc093856d281a12943068f111e2a14543288df100960a0a306c4990c1a238c9c385091e91183637d90dd0a160dc42848175009637fa167c7f70932))) (q (ReplayFast.packedGroup 6 0x131c29c453d89660e8a0fcd2190d0a52b40118c19182e2754238873d0d924d9a0fbc005096200cc3c7878b1e5a3d3c782865301a61bd4162869325ea3ab2002c4b1000a18bc0fb81f90d0a1cec019803d0b6a1e243c585c10a7a1bf43be869b11ca48649e885750af21ec46898d3b1a5a167c69b87d31a0a0efc65d923f027638ba2bccf531e0a129c719453d8962001431781f703f21cec37386970d0a00cc01e878f0f121c449fe87750a7a3c147198eeb0ca600b434d88e511c6486494b84710c4a131c73086db009e3d142698dd3106a18346cc453d80660f5c1ef87890f161ec46898d3b0b3e34dc3e984591a0907e63e581f70e761b9c25880050d2e1a1428c8033007a17142de83df0b6a1e243c586210ede1fb43bc86fd03f211bc34d88e3252e189428a85791a1e344c68885d10f66185c46a882b23ba2e546d1927102160b8429e8a790a0115e634286fd0d36238c28c85970d0a1dfc3c4878b1832305c60889d5181e1ecc2e886170af21cf446a88df0d6a1adc6a7888088df0f5c1ef845483ef12c40fb87790f161e2431087ed07ae0f7c22a87791db600f4037818d1b0907e61eb83df0e0507de01e87291e59001600281fb0f1a1e3c32580bb807a2762037c4b313f9001625886710cda18d4326868500660f5c2da81fb000a3c7c77b8f370d3623944719219252e129c31285151c52394c6fd81270096006c03a8dc5005211cc2a681b124ed001625886710c9a1a14019803d0d6a00147798efd0d361c0447289d526cd0016019803d000a165c5fc40058d6a19c433686350c9a1a1439d84b10a3200cc01e877f0f1207ec0028d4d1e4e1c042c887b30f6a1ec479686210ef23b6c03780bb113a4d9c0fb81f914a629343cb879908de185a05dc73b07be0f9431285151c9e37d4025812725f605d44e182370739001635a868507ae1e243c5869b11c64a5c00288df0e0202ec39e8c1881773434a5684b31b210016342869b11ca48640028a3714a6296405d859f098e1b2c3778a4d0a7227bc50081e3061e47cc04f89828ff3131c014920c896312c43af47f194ae29743e689ba8ebf00f4353c03317f114363778d12828f1a9c3254033807a123401981470cce1434243876710f24ec43bb828d0fe236343fb8d890ebe1dcc6c847f78f1e1e2436d475f8f621d7a3f8c033091a143424381470eee0a3401e866727621d9c43c878f0f12124c77d87b10fe23bf436d875f1ded1fc63b981468ebf1e243c587931a751d6e3ad849709263bba3adcd81091e35f2394c7b10b231e2c60c450d828e143401e9355091a50349a687288a1b00f424681470cce4ec43ad80330ece21e41f483d707be1ddc22d828d120e1dec2c882f10a1a1e2c2498efb1d723b5c3d8844917dd1d6e01e85c50b6a283494085008a1b36342868d7489f300f42e285b509f626d427c472987ae0f9439987f0828f051c019848d262a3614a06856d030e38920a3c0330e361234a06859b028d1c6e24c84911af9051e0a380331c020b92381ca0d08a9056e498815b12d91abe01e83d70b7a0f7c2da81fb0d5606bc8df81b1013a084c10a81410c6a006c6bf8b5725ba2b140ea8a7c8d5749a45338ac503c229b2172c495093236020a3c033092a123401e85bd07be12642488d7d1b024d449aa8487281a1abc298814702160c6c8e4891280670b94022848d00661aac375869d0cce2374381848f1be2145478847039bda145477d46eb88da121a34ecb3f0d391aae1728033008a01241ef83e905de1e2c06986ab1be214246ff46ab8f16034c28a850b1e2100ce1ef82e5008a16f402381c90092123401e83e907ae01b408781130d561244375803326a20a4415f403387be0fa41778e931bda00cc75c46af807a1aba375c03d1c8e1abe16793508d570b940228049008e00f4246806d02260f7c1f482ef001e1e3c3c685bd0b8207ec3578e4f1c7e199c325868d0d1616343bd86aa8d5f1e3c3c681fb0d5e3a6c6f186670c961a2c98f46af87be0fa4177878f0f1a16f41f285c103f61bac6fa8de70cce192c346868b074a163470286af1bfd1bae3c7878d03f606dc37582c905a63b0476486671a8d1bae1ef83e905de00f41ef85bd03922d62019c2c900651aae1ef83e5074a1aac72b85151bb11aae3758de31bd21aac70246eb8dd63a3c7558ea30afe0dec1668c608dd714547718f4d0d5715fc81642e5891a0b9234ecef3091e3c222a0c03d07d20f5c77482128a1b0b2c5e0446d807a17142da8085250613fa172c03d00d108fe1668c1e847b50244734211a4121ca2043cedb1dae3b945058e1880df3c9c7798f2b1c4a1c043fd403f8f161bd201ec541007e090c01e80871b0a19f41728d7d0ca60c7c01f823f047a0f5c1ef845503f61e343c7806f007a00fc11e823f010e090c6c2854105ca35f41088d6904a23654236850d0c964b2447492491aea35e43c4878b088e28ac50f8a17145e167c2ce85790e82288c50e83b10ba21f3434e450d9afa4b2447186530cfa35d46bc83d707be1e2c113822b0d26363422a84470a191a760c491e48a1b143434e8a2d198631d439f86eb11bd1a763a086ef18b9143667d86ef18d911b66ba8d790f1e1e341eb83df0f1611b4325822708aa111c95f8d8d0b2e319c3778ce288db35d46bc83d707be11542238597142d09462c482508423) (q (ReplayFast.packedGroup 6 0x3c2425b93a52581141e76c82f91e1a0f5c1ef87890cfa4cec47392b30966035c273c455088e2fb45f386cb061112ce2de83df00c601140238df12392139c72544b182a2053404f88a484bf00a412f446b8f1e1e2472a404188ae1124049859f17c9000610b800509f21e3c3c48001099a133c020866708d61b6c245c667006600f43c7878d03f6122c325868b094f1424799448b896e2722235c03d1026199c3c7878d03f60d8c4da93351b123b1407e85091e661a2c32580191282027c0a543638cce1e3c3c486db1b89020e2848dc88083133c266803d00660d8c0208bf308d601740418dc11aba00dc96488eb0d0e4f22041c03d136a3b7c0c68d8880bb00f401985bd07be0e8c9604041899a133c1b1803d27fa001427c80330972122c02e9277029622942588db51b9a37046d2865b0082020c28484a71b5a08d46e444b1807a26d4080850b1bf5017626784cd007a16f41ef805d00c6011402381c9094e26d498d82ab1bf6394c2738ec4894f142c6ce405d807a4ff42da805d0c6a1a0410a448b807a16d41098151029a1a044524363807a4ff400280330f124f441ad866d04263cdc6e2853d09720d8c04f81508003085c00284f9006600f42da8bf117fe00049ea835b0972084c0a8868106c5000610b800509f200f44e68789180a00cc5f893fd0f1e1e340fd80010e322f342cf8c0103c62c1c24584a70971122e2cf8c01139a01742928a9080bb0f5c2da805d1e1e02540d84001842e00f400284f90f1230142eb803327fa1e3c3bf8d5509623c9c0008e551e6d0006329867d0d3e23944719219252e4aec00085070a0a122c29f939923c512c6772803d139a1e3c3c683df07ca07ec333864b0d1e1a341ce8ea71ea20de45ec44a78cce051a10bc00509f200f471084b1094e085c5ff803d0f1230140198bf10f161dd47178719179a1de42cf83bf012638ca253c0051c4216d42e0854d0aea1dcc2538e24896300f426684cf1c5226d46d044a78cfa129c40f8da0894f194c019803d136a38a4266930d0b09085e00284f91c42129c70c803d07ae0f7c10b876f0ee638cc712883f1b424cd470b84570b21085e01e83d707ca0da410b44a7807a0f5c2da878907ca170433686711b6638a47178575099a2ffc602871917990dc63778c1885c7043c0d841f998321ba44ea8893181500163af859f000a129c0fc82e30ca219f4019803d07ae0f7c3c4878b0d4223ac9948371006e063476b8eeb0046024c02c8457141a3b7c3c981ed18250dc63af859f000a12cc253803d07ae0f7c3c4878b1b321164049d31d012500163af84b303f20b8c32884a7000a00cc3bf87631aae3c047738d95259223944719219252e19ea171c4a7096215e410ec3711b0907e600284b103f23c9c3ae8f2a83f300140fc8653043a1bf20fcc4a7000a00cc01e877f0b7a0f7c17188e511c6486494b860d1dca355477e867b03f2364233dc67d00464d740c294ad08e214fc2fd84bb141d18362538005007a4ff401985bd07be1d747738e31031607e46ca459188922faa171c67d05c5129e0028775094e1dac7a844a78eea001425880330ed63cac780867d0dfa15e46ca869b11ca4864253935d1c6215348da85791b2a060472f4579806600f42de83df03f114f65fd8bf30e322f2a1b1c35b114a0532171c0330d35024e0498bee83f312cc29e409397d21f345f6400580661e3c3c5800501260d8c0fc8efb0ede1de437e93e10af107e6049877906c607e404980050d0a00cc1eb85bd07be1e243c5860d0b2218843f6845505c61ad47478d79258219ec96446b58ca607dc0c68d708c1b00cc01e85bd07be14f629e92c086c707e40498005096200cc01e8f230ef23b6c39d83df07ca0d8c74d83b1873a4a4a0fcc093000a1cec258803d07be1e243c583e50c421dbc25987ed0ef2167422281f91e463c9c6c28edb06c63a6c1ce936106f221145f18bdb24921c641d841f981261de4259800503f21e3c3c593e10b2336340c68ee283f3024c3b786fd0ef212cc00280330af207e497b8ee303ee3a8a2bcce9303ee3b5a0fcc2c503f235c40c68e8e83f307dc6bc81bf0df6238c96441f78086242a049c005096200f43c4878b03ee07e47798f230af23c7c0498ec105c6164430687751e4e1e4c69d859f0b2e34d469887d10e82340c1dc8cd88c1b3a6c39d83df07ca3b6c1ce837917c1164678f803307ae0f7c3c4878b1a2634443e7879319c23c9c3ba8458812712c43c7878b01264f8474d409385f212c4019803d07ae0f7c3c4878b0436306460b8bf9103a1f3c2598e4f17d6115c44280928af300cc01e878f0f1226d43368a0d0db61ef46e08ec1098e0a04014859108e222542bc88171d36526411a8df48b2300cc01e865b1e4e4ff43ba8e251db62424727853d031636122bcc043141a3b0401e89b51b8200cc4488899252e203c31292891c9e14f46c241f9800a1a14019803d0f1e1e242bc8efb0ca607e479989b50cda1b6c3fc8dc883f3194c3428033007a1e243c5869b11ca238c94b86251cae14f40fc8d8c85c71e3c3c582e31b1d15e634280330f1e1e2c06986f5058a1a4c2bc88e30b22496c7494591806624322bcc6fb0af2194c3ea8e928af300cc94b86250df61a143ea8033007a3a4c71d853d1ae200dc011869b11ca23ac90c932900b22fe423880d70b3e) (ReplayFast.packedGroup 6 0x4d2401e80330d2203dc01b82111d3e3a344da80fd03ea4b0a108c03d00021a6401b93490d2202ec019825104223b1476889b5122a36c475a80f1291a087a108c03301fa08444ca42518d3200043398033007a007c0fa89b5012238a448a93d11dbd0846019927283eb00043398033007a00744f093d1042103de00093490d221b9c05d8677007a4d5419d9351050219cc019877f1b1234f46ba8d711b2a26d40fa80431aba245407b8d7906ba4f446c88d650e022064328848911ca238c16388ff26ce4a5c38e872124fe175c2a8857d0a0a1ae4441423da57e08d62848d8c842f11b49a2859d0dd508466e08dad1ba23f9c6da40bb8a32000405d8217007a08d46088525000200f405d93510d8e0fa41eb8211057d08d62cf80ba842f11b42504211807a00049a88a9501464d1460185990a3a30420a3c5091e4503fe2848ec881770004a06859b00020f5ca06856b007a4d541f285c50d8e14642438aa306d24d442da84ff01460efc3574041808211c2043c81b1b3e4dfa02ed37f11e223942c24041a56e265201fc0ef006a11da002c78f0d1600fa000c00509f200cc01e878f0f160004777805d1c3a4ff40208ef30cfa1bf40438db9136a3bdc34f88e7256602ec75c80ff028e4f441ad862f04260a0418282c50a121bfc77d41479d720f5c1ef878909ce3b5a05dc001007a021c6dc89b51dee001427c853c810f000401e80051dde13e40438eb9010a3bdc2688c02810f0204020803d0002017470e93fd000a3bbc01982f901ee15041ad808705020a3c42d8ef6810f3b5c77e8ef30cfa08f49c3405d800a000427c878f0f12017472a8ef680bb00cc01e8bf900020104779864f0cfa00cc002869f11c61bec3c6878b097202ec317867100ba3c040438e9321ba165c8f5408782660e3c128808702fe391a02ec00100823bcc327867d00660014777869f11c613e401e87890f16038c02e8e93046a142c6f640bb808200140008ef30c9e19f4019869f11c613e401e878f0f1a1e243c580bb1e0201740718e9313b24afa071d2970df607d486e927f0e7e1d0446f8c1b0d92301a02ec05d1ddd02ee00080051dde1e3c3c681fb0176192c348805c808300040028033007a07ec33380411dde1e3c3c689c90c961a2c02ec5091df50106333803d0f1e1e340fd802d93b2051a000c00509f200cc01e878f0f1a07ec020802d0cce0004266867b17e100060168001000a00f43b981330b6a17042ba8f150aaa302a016c041000200b4099800509f200cc01e85b50b820174338857501c619f41088a0b1e29084695d920921e5038e7848f27099a15545ff405d8082001427c803d00ba038c784405d8082001427c803d00ba038e2668c0280bb010432b8005006600f407193351b7a017412f40e38cfa00040028033007a0f5c1ef87890f162fe449a85551e2a1dd43b7859f0127115c0498f1a8083001427c878f0f12010472a8f0c8083000400284f901c601041088217096e196c2aa846b1e3e122c2c84217826600f41eb85b50102133c0d98bff02722c1a108c001000a13e40208033107e4b2410884b6808300cc01e83d707be1e243c586710eea1dbc3b98217107e0ab476f8dc51e8a4cd40208ec4855b00cc01e878f07ae0f7c3c4878b136a1b8c6da8dd3055a01046d84217806600f43c783d707be1e243c58f1f1db63cb437182ad00823b02071c00509f200cc01e84b3007a00cc28e859d0b362fda02ed21911ca4b22000c00509f200cc01e800101c6017426784b280bb038c01e82170002001427c8033096200f49fe84b706c61534228859d00b911462288d89093e3c7a228c033007a26d46ae84511b8112de01e8f37136a37321b1c54d007a4ff428384b706c616444da865b1e6d12de9ea8033007a16f41ef878b07ca170425b93a517fa01a43b3858d008a0e7c5fa81c917ae2df43a08e5e8b23199c019803d06c626d499a8d891d8a00dc011935d01fa520a283c033007a12c626684b281c700f410b93fd0002153400284f900660f9478a865b09623c2433393d51bde1a1c5318f0d0966134c6de93351d7a141c6c0803700464d7444c880f00b2035c07192d71be112c601e8217000a000427c803308d63c342588ebd0c1a36f429ec5910a79183626984b38b3a2fc2258c54d08d63c3433e803d27fa3c5432d80330b7a0f7c2da869f11ca239c90c92b326ba097c6c08dbd0a0e12cc1ad80d70202084c34091c91be20a041a791bb060a166405c8b6288a311449dd4001807a085c00284f9006600042588d81006e008c3068dbd0d0a3c2425c8bf109a64b2478688eb010a4ca49de8ebc8d0b00f49fe8f1500661e3c3c681fb0cce1a1c78684d30cf61a12343c6670fed19ee4e681468c1b00f49fe80051e2a196c27c80330f1e0fa43c683df0f1207ec4da8f0d0a7a3af430686670cf6276c325868f0d163a5c1788f1105962f0a342c78917f619ee3c987771e3518363c48f09097219f45f989c517f62fc434f87130d92470229ec00509f200cc01e8789266a0aac33384b917f62fc43658bae8963000410b800509f200f42588ebd0a7a36f42c8c2ab021a4c6a29ec001000a13e410b846b1e1a00f49fe8f150cb600cc269825f17e2486447284b725923c22258c03d05f214f41ad82130962150229ec00509f2141e235803d27fa00cc2de83df0a0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18f43238757012227744e88741137d1ece2048573032e003c00a8c09244a117406a83df23ce186408e859f078601a23ccc59b02991e5e2eb853f027647923bfc43b24e11d7e0ea89b28e7f00540568635042a11844e68969139e276c4db813d011a4054805808f1ff51cf639e844b088e450239ed165089a447a394c1e11271097e12f8a168e3b14742908a308e273fc426790628e07456c248914e8a4f11842939139092244b20fac0c503e91bfe770944c8c4f366c3c58019001e189c30486ff0332110c93880e30e191bfe23886fd930e072c4d646eb8fbe188a1c7c38f14ad12de2bd856f28b5122e24584b712c91b660ef894c8c4f189c6cd46cd9492261c6cb81391fe91b26007859f00ca257451c86770a52291235cc00105751ade38d93148d6b15cc3bc944886070c3418146af8fce4352342c6851272076c4b2468583a21a12353c40908a9189e13f8a5087330e644ae427f8032003c13f861108861a6c3f086268d3f031498c469b83de289a346c3bb28c90ce61d784f884ff09fc0f791a484ff1f84346843705ee006400781710d361e2c32180190c8e00548e38197081248942b9845906360efc13f83388d3710dc3a783b9073e0f443f086430c7a1d3c92b83b9110a4b1c1d0468d83ae07b449e4687943e121450b468583ce24f233dc9b90c5919de230865b9f86124424c8fb48c571ddc3b384be8c4f1c34938460d8e1a49922c8c44305ed16162be80191d4a21322bec72f0fce15ea2bcc6df2009141e17693050a0d129e98c84a70c5915d6111856b8776099a2a8c0190826027c77a814d0355150636f91f68a7b411c285915c8a570c741de845c8a0f1b7ca1341b3882e06ca273c40509cd06b62f781ac8a0b118c23086d90146483a27cc3fd23de1eda273c32f07660da2266c5f70a3a51a2259ca4103c625ea171c2510966132c1718980896f122c0f0899a896709440f181df03c2255c2658a22896310d4a1c42e383de25d2146c4611e0a0f5c007848f051a3c6c1718064895710f46b544a7818a1be2252d2610c2d12860f0897c893f25840f2898a8917075443142ad8bc61e242318465055911de0e981eb133511ce4c481e5145511c60cb85e5019911b68d0850b20b511ae3218635028e11468df86dc855b066415641d992c228bc2318465006207642e4860b13650e664d680b114090e3e52286cb13e50d8e032911900d10d7621a925086b7096c3584235851208d40de430388664a9a167c44b089a4472163c65925dd04661458118855b182c2e4425f943611a450e4251a38e25aa11ec44705124b8c9e24235a8fa0c0a10fca270fa2297210bc6430c7a18d432387f0842329743e68a56841b13cc90241f98bda1ea20fac43f2391073e2f28986828f1784a3840ff8512046207bc3151e7103c618c820d0579038e30f861b23cd038628e8a44819b1e2c30491e681772d145cc81cf19d5024e3178eca807700ec31586cc810f111c9744085827604dc5844083979e04e457f405d806e0084066403fa082406201ec4090a5d00ce2678952805b121c0519350803f00bc239401d8bc647fa000c03d00024d541eb83e5003e00742528398803b00cc00e802d1e1100ce00f803d00024d541eb83e509564d3451a402d803a00cc78a8651005900ce00f801d000200f41eb83df0f121e2c2b5940d268a1dbc2cf846d012500b600f801d1db200049a48677007a4d5401983d70f121e2c1f2871106d215b435088e5005a3c4434986911d2e07dc78c402d83f2305a00fc01d00024d2433b803d26aa00cc1ae802d00ba3c54328869b00ba007401e800126aa0d7478a802d269200fc34a8f190ca21c0433993d11c420cec01988e511d623fc99487210a9a4d14950846d1b023af400f8037276901760168001269200fc3c784610f1a19cc95f803d26aa0d7433b833b006614ac2528779281a153402e8f331e9e3d2432787930d364b4c313405d8002129424384c70a5600b49a4803f0d2a00f433b9351050200cc04180910c9e0172041c033007a00049aa835d0a5612943bc8487098e00b49a882810f16020c7a98f450ca2021a041c7b11a2500b60009349007e1a3c016403f803a000401e9351007e0b3c041877b1e11020e3b5801d007a00049a8803f059e3c649aa835d1e2a1c0474b867327a2388475e93490cee0cec019865101c2239447188eb11fe1bec94b93290e42497c998854d1be2392c9508d8126be007ca5680590aee035c810403f807a00049aa835d0ed61dec016803f007a000425286a6807f00f40008085003a4d2433b9355067600cc3c4878b1e2a3a5c2368f0d1e32194438093450a9a1c8407188fc805b00f4000867327a200747848e250af2061c6c2401d800200f49a88519003a12b424386eb00d201b402280a30235007628c8001042e00fc078803700024d24016878f08c21e3433992bf0d1e02ec019803d028e142479989b51b921a8c00e92aa807f1e3c00084610f1a19cc11e802d80024d24041802d1d821a2c07f402d806600049a4808301ee02ec33b803d0f1600b434586911e3e3a6c4da81f51b824c9401f402d800219cc01e80330f1e1e340fd85091e4600b45fc40f79b0a1a2c11a408381ee08d405d803d006600dc93980f100b2007404189b5094d03c605d803d01fa03c476289b51b6103de34c80bb0002) (ReplayFast.packedGroup 6 0x38452881e50bca038c00a800f00ca285c078c0f10c420a320f2c01504be07940f5897483cb038c00a81e50db1097e07180150e522532128c9250711084613a830f05e9033631380cd07ba1f1a071c0e314a203860f780e0828f183c0fa40e381c608440a38595090a1282071c0e30c1606640a3859b0032179448891e707be48bc082810101e108460a38595091a005434340e3802a122c00a80e3028e165450f899b02ae006400781710b361234321863508c217949eb891113ce028450d825f04221b8c85c86cb1455038e0a3859b002a190c31a801908c2122c0cb85e527ae244405082110dc60b8c12881d51346267c4c984690d963bdc071919284a3166c00a848b0bca006448880a104220b8c238825085c707544d842518f9e1d7a10bc6090f81084600c8681042221320a3c015028e1a6c52842118c8618d42bc4147802a190c31a80190b3e166c50b929103c206647f7860b055a25e40e789fb27ae24448f389e901420f7c17d846b0dc648bc0928ec481e311843ad40e1802a289a056c5b50b7a188a00ac14714a209fc00a814714a217dc0564015842200540a3862709be03140788250815b16141088015028e294423080f105c61f2c0708929125e246445f86170a32085c4c38505270a4c3c05640f1802a084418d86430c6a027ca158551260a4b1436d80f126a64f4415e4585842200540a38a510b96174c34089868a9f184410a45418b62251a296c7e71d6d149e3638734811710c404544b38766494a232d0451d42452a231c09f0571085e528851d096508563ee8e70802b00544c3814703c62942045c3b326e500563218635002a17c42a080150be2022c8fb420d86221a9a045c08b041a005600a942b0423051c10a8a50802b051c04580150a720c744ec4015828e022c29a8409228e051c5288211042e292c04585190032003c00a85970bee185c0ba88d724ea24640eb8ba8802b085c204808b0032003c00a8465258a05341df8f5b0a5a1152108c27f0421085e231859d042d118ea15808b028e375a1c7c19507d909560078e94848710dc3e142178116051c29a408b828e2944045821583da2572045c08b028e2944a1581e3130d03860f1898b071225ba056c1e31311022e0a38a5101161c74045863d0c6a085c35883c308c2038494a917b048601ac017865f042e022c00a8215049e09247e2913b092600dc99b900f015a102422a843525210856070929508c245ec121806b0cbe189c8d08217221e010c10a826122761a0c420923d0a9e403c9938515209d0856121846101c24a548bd808b04ca3f1418e84930429090e31380e1252a4684230917b042e022c31a8255043209641218571227610148878fc50596124c4fd94490429085e32186350dbe0384045846122f646642488a38842b28c44f4801501564c0c4a840e18116051c528800f002a08541c78a390cee085c070831d062202ac43d92050d0a10d476340e1842e085404586270d8e0e3c51c867701c2051c52884450c6a118400a8a4513e6149ca40828f00d6086412087370cfa2924234917d2212402402182cb0156035c9c64217842a022c51c8677001e01a210ac6c7071e1f9c32340e1811611848bc80e12272085433b8a38842b11848bc8015042a01ac39f89ed09a61b2480642158c6a094c10a40e1871e1b1c31a8a45147227cc234828b149201ac39b82188117190c31a8461002a123407086df0cae12e410b806b042a090403082530156118c2f4808b22f240342c291388bd3189c808913d051e1bf2045c64f002a02ac52289f312ba022c80094b91ff9118e3138461234245ec8cc910f1e2e44ea10bc6430c6a1b7c0708015042e118ca1380ad0bd2403c52289f3011a261a2f4c463042e190c31a86df28a217a400a9427015a03844f982930d991cfe00a82930516403436491388dfb189c230917d002a27b44db84d300c202ac80846c9821a02aa231c7e7042f118432b86430c6a1b7c0708147071e085c8bd91990ef21dbc8ae846323451ae614982892275085e32186350dbe085c52846578eee190c31a86df01c2051c5288657042f0e3c8d3827f042d195e32186350dbe191e3b987a68b0b195c47a40e1828e0384528452d886a0352235ca3113d21b2c51d4465802a04140554463868a023a228c00100d60a2c75e41478fd6051a11bc3e90d71051e0a3800f002a073c11b83c32232117418880cf0b8e118a11bc1470b2a179400c800f046e0ee40ba92b10df908de0a3859f0bca17842f185df0c8618f431a8237086a116420386e30d620e3c39f42378b3e18f431a86b10b2a0064007817108a2051c22e861d0bc2189c2d1863d0c8e1df43ab925d08620f441cd8237062a1b22228c14708ba1794228861d0bc2178c2ef86350c8e1ce43b9840508b20f6444d831b0d91118e0e581df1279051e00c800f0b2a118c30c814703324ac48f3817507ae43520a3c1470df9118e0a386230c161bf2228c0190b36052a0a3c6430c6a051c2c2839988a21b6a0a3c7b308120dd40cb800f08c200540a385a70f66189c2d1800f08c6119400a80cf0b8e2974502839912ba1bbc922861908d6414428f8a44828f10cc26b845b285e02ac18881470ef64c1c30c852d23ce1adc51c47b388120dd43d981110c46181c86a831d0c6a50ac9eb86430dbe169c1c786270b46)) (q (ReplayFast.packedGroup 6 0xa0e7798ec11db6111c1ef83d708aa000473c83e90b8a16d478482830202370415c84fb0512133c61942838b7a0f7c14142459d823b6c22383df07ae11540008e7907ca00bc933836718420a4414582448107000476d821d049a388c1338049000239e41a18e25067601941488083024e0a32148c3d70b6a06c498b828d8306393a13fc0cd036109360008e791db63b041eb83df07ca1154223876f06ce3c9c1a28bc8843b000473c8edb07ae0f94137876f06ce3c9c1a28bcb0d6e3b040008e79005e2eac1458289049903ce05b821d016e00cc079825504fd0a0e34e834e84ff16f41ef87890f160f9412fc04700d20194083831d23921fb42ca81730ec60e72079c0b701e509366e082458d663c7a11fd26d14fe086e0e58a6e83e716f41ef834e839f000432a86511d0906fe76084951d7906f624a8df081e33a6c24a8e9681c7040427f406785f2019c788823f1be1019e2288f0c806f000401b80671cf900de14582891b8900be00083e907ae0ae43598236803f00bc91e820b2432007c0f987890f1600dc38b8d150dd2237a05bc7790065019e1478da880b3321c3778d328087143463b40338066038a01bc02f243248f400f8719041500ce033876b0cfa00047448f550066366424c80371cc2189444f88eb205d00de0198d99093200047448f550caa010c756930b093200dc0008e89004219f447188eb0df64a5c99481bf295a01642bb80b501ae4084703404380023a2432a80670f160e3402180b7048a3b4a05bc49900023a2432a930b09320004744803725b6374c010867d11ca238c475923d252e4ca446794ad00b20a04145857701ae03f47a28945015613cc78d4043893219f45fe8bd70e820c7ca5640339eaa019c12680430066092c1d1404380ce15940f281ce80673ab4021804700ce19f40008e890caa1e3c1f483d71da6097c4878f4f04363c140198f1b03b2374c15c80f112a606f42638833012602da10dc04700023a2432a93331ea6206414188e5024e48f410d8e3284bf3ab4023867d00023a2424884951e0a3c6c999829103b221ec7a28dd301ae04241498e0705921222126cf5500ce000474483e907ae16f41ef83e50b8239842c6857f049a3ab41d2881d06fe124424a8bdd1e0a3c6c12e82911da60aec7a2828b18590936033821f84964e4a10dc0011d12048c3ba8f5281c7038c796403380023a242de83df0066374c8eb834e83cb09744fe40e38ef6019e0338d99031a3baa033ceeb07d216f41ef83e50b82019c76981e5008a01240238e0705de3ab4730839b05920ddc0718f550b1a15fc63041e59dd60f7c1f281e5043e086c3b3839d073e093c1d1421f80023a241a287731ea5086e0f280011dd60f5c1f2877306ce01a400787671eaa1e3c1f285c1049e337c5038eac83cb000477580671da60f5c1f28f2d043619f40f280011d120d143ae8f5283cb1d740f283671e361254654421b9e5a00047448eeb00ce0f5c1ef845707ca3d543be93331e0a086c1cf808f00023a2419d83431c6615bc979421ba6663c140008e891da60fa43c683d70f12086c719856f043e0cec39c814d0cd2049c7a282bb1cc20a2c1bd83af1855087e000808f1d11086e0008e890686023a0f2c0011d12195487a80011d124f146e981d9821e0192071c001176e1d9c6ac406780ce038c089806480cf019c1308f2d03ca3ab40ec8eeb00023a241eb83e50016011c730849111a23c14420933d247a0d9c93c8e3303ef15b40a6406783ca3ab477585bd07be0f940338045008e381c730839b03920ddc0db8b5a80cf038c089806683cb038c089824c83b3038c08981d9049a3ab20ecc0e302263bac10d81d91e5a098410f41d99dd6000474486550cfe1a8447186fb206e21ec73040e39dd6000474481d903ca3cb432a80e31eaa09540fb8eac84ab0124123806881c7003c78d878f0f1a095475681fd23aa1a9434a864b1ba6038c7a7866b0cf2207c782425580023a2432a867f0d422394471923d0df649e481b8e331cc2049c023828283cb076413081e51d5a3bac10fc21f0ece3d5210fc3df07ca1cec1d841e5a3aa1fd407141d99e3607642478f0483b33c6c0ec82611dd6000474483d707be0f949a69333276e1d9c1b2909b1cc20e7c7aa837b178d076624a8f2c839f3c6c2858e0681e33c147a280011d120fa42e283d70b6a374c160850105262c52071cf451e36000474483e90b8a0f5c2da84ff1ba60b0426882931879038609591e9079e06ba066c00f21c502169438f7702f63e1a041c00f003602540a44031810a020a00cc00f0cda51e200ac5211a11003e00a800f0032294413f821e8033003c3e580e3002a0064230803101c203c430e861904aa03348f383e507ae00042cf859b14721adc3b9877b06ce05340d781cf093e1ca43e78472839f038c00a803101e2187430c91e707ae00642cd825508c2167c51c86b70ee60f94000877b06ce05340d786d912e903c6071801501e2073c4a681d31335073e00a80f10916179400787cb015a038c23881d901c21f3c17140f1801e1f2c05680e3002a00c430591e7039e078436c40e1802a003c3e58019055a122ca2d84b7257a0532007c0e114a207942f2819701c60054007825f129a075449e860b23ce167c03280f112a1097e0708a5103ca17940cb801503d611dc30591e70b3e) (q (ReplayFast.packedGroup 6 0xad61c68942854b0a9415a83ec88d72fac60c87cf182d0dee30480d286ef0dec1bb910286f342ac1bc909e80831ea42d885b70f8a47d40de402380461274020446180ea003a22fd1c908af0f3c0d8445198222fac3e98c1687631014a2443a5882a399436a921b0da200ba019c69124361aec01943478e9e1442198c78b088647a2172c5e10a62188a0a7c40b029d0b8e27b84830cde1eb2160c6bd00f21312007c00f239500f6007803c8563003c4ff42ad801e3d1a148c00f1e1d0a160078bbc8507003c4d4427f801e2a3213ec00f133109de007889684bf003c3934255801e236a122c00f1b7d089e00782b0843b003c31441f7801e270a0f9c00f04f9073e00789de837f003c29741bd801e0a120b5c00f111d056e007816a81e3003c9144097801e025a071c00f0fe502de0078cde8107003c9e6406f801e09da033c00f0f5500ce007845e805f003c325401b801e006a00fc0330ede038c0338083016e007c019802f0c4203c438d83d70b7a0f7c2da83a300de01b49388455021e115a078c699000209ac13387630f121e2c3a283e507be0e741eb83670b7a097c93881cf037a0d1c248828281c700cc05b8083003e019c01786210d3200041eb85bd07be16d43c4878b07ca06fc07182670226097c93890390362056a071c1bf00020f941eb80b706ce00cc041801f00ce00bc31083df276e0e6c07887631cbe3b9c75580e3058106fe00083e507ae02dc1b380330106007c033802f0c421a641ef826b0ec60e740df80f106e61182078c00107ca0f5c1b385bd07be49c40e78bc716b62f7c078821d03a215b423e82ed1601073e38a82911d1d06fe24c8d94837b2f1c5ba826703a60754556831d192903c65ef8b5b03b62a2a071c0011dce3a1c1a28f50805f16f41ef87890f160f94172802f04be0b9434c869d266617142da87890f1603c40718065021a0c743f6859b034f248427f847c81c700041f283d705ca1a6434e933306ce002c0fb80e281e300041f283d706ce0b942da806d00d2043400581b10292038e24a82ac805f0b9434c869d01e200041f483d70b7a0f7c1338455037e00bc9db927100d201140de82ef05922a1c0ea8bb880cf007c0418699016e00cc00085bd07be1e243c583e52582019c135825f04cd023e8ed8abd03be2caa033c0b70066019c4e385bd07be4a446bf92c107ae16d40478bf701c6049c0f181ed160a09fc54740e387ae00041f2836517961dbc10e408f8b7a0f7c1a783d70b6a023c3f58be4811f07840f58b05151e040c0d84067816e271c2de83df252235fc96083d70b6a11545f281e103d62c1454781af0362049c066401f81061a6405b800107ae0f7c033801f011e09bc22a8be5076207bc5fb408f803e019c0718033016e020c2de83df25821144024800103e613b40478db11cce009c32a930b11ca48f4105876f0489023e0f9808f0d4623940d3806500020424284806a834f48f427683d70b6a240c6da92791b42069c6dc81b12695023e0008e810caa4c2c472923d278a407c6e4401f80ce038c05b83df07ca007c024824705c621840f9401f816e007c03380e30066020c3b7800107ca0f5c1b2821d18aa1e2c65581cf00024c2c472923d011e35b46bc92791ac9023e377845111923b8a00fc033016e00041eb83e504aa007c3b78366803f00cc05b808301c6019c113876f0002007c734818d1ad9007e2de83df252235fc19881cf011e0a0c33e83a51dca3b9c40c88e511c6114400f8ee2874b0d140c68d90811f0e940478ed6874b06340478d7c844f0f7c1f2856d272a18bc0a6800b024e48b43b1839e80cf038c01980b701061a6400083d70b7a0f942e08067074a0b9435b876f0c420d9c3b1822708c312646bc81891ac90e961ef83e50092091c17193b713fa1a721a3c001092239b2033c3470092038c01980830d321e3c2e285b50f160e94310859b037e1a746c792a1005e19ac032847d09fe040424a8066874b0f5c05b83df08aa0e9222bc1b1122511463c7878b1b1d0d1e01980b701061e243c582e50c4211bc3f640e381c60954071803301060b842de83d707be1e243c5834705ca0d3a1a3c6210fda1ad429d40e3806602dc1eb83df0f121e2c0718455068e1fb41d8c00107ca0f5c05b80330ede0d9c04187890c4216542cd82e517ea2fcc5e5879717f50d1e0719392863f0e8c1cf42278ada05342d081270b19038e01980b701060894113831f07d20f7c17a83470d32000413783e507ae1dbc1b385b508aa038c0328101036205442cd83a481c7003c1ef80b707ae11543c6878f03fa192c00083e500661dbc1b380830b8a16d410e83a50b360ec4335806501c611f21d8c6990d3a32a21d2c0330f121e2c3f6434787ae0f7c3c4878b15850c7e007878d0f1e07f4113864b0f1647ea171cddb073e08ca128c251122d069e09381a685830ddc5e342ad9db2392c0bf8e2085230dec71d428d9972309c3658cae85073b5c1a28efc8107020c3bb8032849b011c09381750b1e0532122c0011d6a399c1a28ecc843b000410e8e691d0a0d1c707421da54a0d141a48e18806f000401b8e671b620a4c76240f380924eba041c0b7006603cc5508083043a000412682671d823b6c22383df07ae115402480011cf20fa42de85b500ca091414181d90212370415c81b123920a2458781cb16cd) (ReplayFast.packedGroup 6 0x1b741f783cf067607f400b81fb0d0e1db43b0836b24a6052c337854d06fe449c891844f1d5e437c8808eb32252197444487010e42241416f820714220a1c1be46878a4e0f3c0fe912b06fe1d9c929437f875a2842178c6450a4e0f3c0b7863f03fa07fc1bf864705e21bd448987df0c121d9c3e24679801a004c33c83c11c461dcc148466f883a107c337864713e91a160f581ef12a91a0e1968e2a8cfb07f4100843d1c0519e60b785510cef07bc527466f884210744cb464783fa07fc21f86468cbf17e43dd46578ed612fa325c7d114b50ef68358ff3052641ca0d9c5f103650dfe501837993e20bec512416f840207ec0b783cf0c960efc1b389d721de0ef21bbc65706ee0de4851437786fe0ddc8804657a2520ddc855464b82de10d432589aa8ca31bbc05c943c8c970d8c322863f0c6e19240eb89ba8c871b9c23282cd059640f20b7c64b02de0f5c22a43bd877a388a31ec65713e105be31e89f10ca2190c0ff820107da0efc0fd81970cbe00340cc8017077205bc337828b1c1a05ec71a466f9d62385232fc0170291194632884548caf29543658a428ca3102422e86450c7e18dc32489850fd6078c4dd464b8786275a323c0c505dd190e00391f50c7b102420283630c8a18fc31b86491376078c4c24635a1ce448c14490068c5310d420591f48c4b191431f86370c9226ea2b3c56703de078c4b9456792fe078451043638aa21fac006859f06c6166c00b814d0b2a159c3bd87670c4a02169438085030606247b845678aa2275c1e185668c4f256c0e989aa804b3cc401282b88c4b07f40068017040205c46d781748aa318342a88645002e19240098625032e179451281d50b3616540a6854b035e0f5c313895f135e06b431446278bca005c2cd814d035e104c2ca89f11412256c2f281af07ae192400b854b032e191400981ad0c4e18a63058fda8c4f26844ce89a50d962042312c98503c228922e9c7df0ba518360f58a248c0b167c9ca45858c8a18fc2c245e98b3e14da2e9c00d002e182c30645858f8a16143e04579944a15e452a45cd8c8a18dc8df84130db63cc22e2c1fd001a07ec71c8e228b4f1f7c2c8458d8e820e022c2c4410df115e63e78a5a8aa3166c2ca859f0aa215e42c28637272a005c0a687e50b4e21342e2858c8b4f161431b93950c92005c2a5814d0bc61e2442685a70b8b04e409d89708b43191400985a08b4f003432280130b4e386c7bc80690b42003400b862320fe182c24a81712102418c131818320e9169e006801708d2123c24885a70a62057c2b2908702e201a41319065030641da2d3c485147d168630c94148b0b005c4268977252207842768a148af3166c2cf8017109a15e44a781df12ed15e600b859b109a167c00680650aa218dc9ca814d03f615e409d85850b1b12642499081031a1dec83a45859ef23dcc2488f7d0ef61dcc7bb83451f0515e64a581df12e115962b28493092e41fa2b2cf79091e3dea2a8c59b0b2a167c5198485148d14be0c9860309764f62293c017040207ec1b383650e66052a288c1970f12105c8fa450d8ece0e721cdc3cf07350e06196838081df10e413a82f5032e104c1f68335066e006404d801a81bb148456640d981b203747838f6901de3faa0c2d2cb153905f60be8f8b215e062c832417d82fa3dec0c2907682fb05fc0be8faa8a13055c60745058a3a2b6a280c009015113b621a860b1afe4ac42e381990f12102c2d387e923f21164151838e82bf182c172406782be335403381ef198112962528388894310fc06281c089131d2c37991f0885f10fc239437b8c121baa16ac2fb2535057e2ca859f19a21214662406789122e040af87eb00ce12245c0840903a6075c55d8cd521fa0a6c2b985e519b6188c632837b0c0e33440b986ef02ae436a0afc1d719a9019e250850119aa4af43e584a10af617c4204850119aa06bc0e68375284e1e240cb806708b60fb4153831117c1019e3e584a10af6019c058c77508b9019e2198c650f961284a13850119aa0dd464c80810d8e0be43c28c3107f209cc14c884b1056215463284a10f96140466a8785186209cc17c8489170228440338cdb0c0a10bc3c884450b2a1f5c66889330df613b455d80b123ba0b6416a815f0dda23b2280c7cb0a022aec88c8be08a0312240ed8b80806700cc3e244a189122e0425081d31575128666c942b1996128421b8cdb0f9a33549eb829b0b36167c61886e1199e331423e86cb0a3611a48bd44a18f9610242b98c652856332c66c84891702116c18d8c310dc21b2c2508cd521fa0b0c66d80d302061bbc05c905a894312240eb8b808913102421a84a1157612243e5845b09db0c745f0448989422aeca158ccb1422122c66a84350812122446b88a7123213b466c92050fce0204293942689db2844a128c310d02027c2d881ab239249c4268c0bd001d122e20485e50586122c0d744a18812284425081ed19aa179495882c308c206ba250c5c703da3352244c435081228442688ccf09be17cc24484a089bf47246bf81be89a31344665942b03da2aea268c5f70b9a5042250c61703da2aeca15851d199508361e1820c893f0044005829089174ac423085c6891317447528cd8803309d417791f300320ae223bc6090fc610dc3e244738c1648bc007927088e31b1c8fb446f8c12178c3e280330f8d)))) (q (q (ReplayFast.packedGroup 6 0x9da241c4170be20b8c0d985af090619ac371460d843a05722e9c4b1055d17369a0920528b60b6498c45c58c3217949428375032e1e2c2d186e90ad11686a2e87db28b1161605e80f1035915e63ef815e85a31f941684567879e0b0a156c413104e026c15681ae8aa34d041e489451f31149e2f2860b0b361e24902945b0fca4af40a6942705820382289c7df0c5909f6220827c8a23182c2f286228a0f230445c44ef816a02cc5b844df8e221e720b3c43902cd13263ed85e30eea1dac3d483cf11dd122e066930100fd11ce79086b888df0c2c26444678c160874938446189de3c2a070c19701c21722217c6c70f96509a019c437081617b40194411882606c21f7c32d28450e96982945f0126509a1bec7df042d082e1a4890104150de60808062848309049c943638cd21af4017400d801a144a178c00d0db100ce006803285bf003423742d9801a1182158c00d07490ab6006842e850f0034239427d801a1042077c00d01dd09de00684de84bf003424540cd801a0332007c00d001d00f6006803c84ab00341584245801a0ab2113c00d04f908760068276840f003412f4201801a09520ffc00d048907f6006822683ef003410e41d1801a07da0dfc00d037d06f600681bc82d700340b5415b801a056a078c00d01e1025e006809681c7003407140b7801a02da041c00d010500be006802e8037003400d416f8b6249c2012c74d127d00360b789d7004a0744006861303fd05be0b7802483f710b48e6416f82de2892006c1d113ae0094103800d03fa08040fd83630b8a103c1b3877304cd081e0b78a2103ff05bc00685cd0aa2081a0e8c025001a0a1a0b7c00d0b9a05ba012c00d004a07fc0b7869a804b0b7c4eb8a2507860b7c0128a25001a05bc203845d08aa10d43f5866f12aa24ec0e88936804b0b64342800d00490b6600682d9004b00940b742d9801a191c16f89d713ee159c2e9836306fa1714293840d0af20de438786fc850f0a1c288401791121bbc2874013881e0bb2006c60d0b0a289433b862913ae2894233860d05f2191431f8319062627c437c8a0304e6107c2d0800d0c7a005c52d83ef0dde24b442b82d9015e004c16f838b05d9004e51281fb0a0e1fb405090ff0526406a006c60d0626191431f86f90c6e0c6436e8467002e280c5128a5507ee00340098a5b07de1bbc49491b712321fb4178879b05be17143888290802f16849a086450c7e183418986f9127e003400b867d0e9a05d22d0ca2503aa26aa253c4170cf1119e233860d0b0a192c314857888cf129c30684670b0b0c744eb44678f96005c32485510c1216143a6859b0a961c5c3c5860d0c3a119c0cb85a08e2f182431185e508cd192e322863f0c6e192432589ba8aa3191431f86370c9215444dd4715a6321fb2387c9e512e6023450c46fd93ee27945148a1904e61004365931128491bce20094250d9643622a8c5511449149e29383628c4f17448e187b68c1b256c306895b03da293c31387eb09620d8a376d0310b911bae3f293228a270324063801b04ee144a2a2d38724864eca1c9c39707260fb2067cf951099032e02580cf01950b1e2569392819f033c0dd854484130b1c14582088dd301e42728f988dc7105c7b24457838607042d884568db3066c04b91ce8da71b3457381e116b91b360e581d516051ae635c900084bf0ed412f446788ce0d8a2e6c1ff0b990a9600082a486631844198420d8866083200ac51d002912c620284b08d93193c9bf46c5875637ca33ec74f0cf912ce21884b2839f0f6c0e744eb80ce2ca21a3c7df068d0b0627582c0846f0f5c11b46bb8da61b1235bc0011c6d0a561fc8294879335fc4de42d787920b5a287c7830a1d1a964a280aa84bf10e412f46a38bfa214a156c40f05591a863308e908d3b10b44284687886237f20e7c3e9039d085619b870e80671f7401982148cf31f641e544d1886e1f8417b446fa67e134498c44118fb611ba0ffc415082207fc10082870cf1190e17c864320be0b2488d46798f12398a012c4070049189622083ec88c7104c23140258c8a18dc0ff81fb004917161e08362804f009c93d928e8a0f293c0f48984850f171434d85c50c4a270428383cf0cf2191431b85f1260a0bb436f82870f59189634381e90d3a1892343c68713ad1a762e284a70cf2081c31493050acd1a1e33c8687260a261234dc6290acd1a1e25382068d0b1a140f086868a0f0f3c31485070b8a159a343c1d512c51a163b489728b8b1f9c2e246258c52274a2e2c40b0a0e17144d581cb1309129e2538625144a17140eb89aa894f191431f86370c92129c31489ba894f11143e5864b0cf2129c0ee89aa894f191431f84a68a0f19e432286370a0d19e64ad86790c52035c342434d87520cb41a646798cf22892312c6290c4919be33789908cf318a42e2862503b626aa337c1e703b6258a325c64b144918a695e83628b8b06643c486288aa31f4c52a44678fbe18242a88ef108cd154600b81fb0b36052c2a844678a4e005c10081fb0b361dd4233436d86da1dd41b245518ed61d741b544119e4a3cc21f7c38914050dfe305927086fb005c0fd815f0ef2166c3b78f4a85e315443f642df83c22612103c16f0cf2081c2e283c10aa21aaa103c67902de081c2a88566850f1db43b88e22840f19e41e08e2305e2191431b85270822) (ReplayFast.packedGroup 6 0x4464231408b81160542231c409013e3ba42314847885a1e0c76e4845880e20fe18d914690772b84a128a9c902f4bcc0d548158dde2e9a3fecba5284a2daa32ac39f07a2116202ec655093201723fcc31d1bed1dc618e91c48e2b2c6c3778b5486070fcc1fb8c44816702cc18142e38e2a035c17140eb8a3a03aa2cbc4131075037629280dc86c30fec40b435386c20d4a2c6c7d90ee1119e21d846683ef10a40fb446f901249aa210c4210ff90a9620282a486f301141bc42c784ea11ba15bc24b058d0ad612582b480831f6402041fd856e07f20fbc1590b1900960cb81f6802b00942cb80148ecb1f4c690464b883e108c64046498a3a33aa313c139193900960f7802488cb056c93842d587e60b52067c3f70c91010e3918f9502990096070880b019e184ca3784650f96010c3f6845728de183c77f802508864c649a086e71afe02bc05e8165019a18a43138cbd19da326c3418ce48c4f17dc075880111b2185a232c0cf101616440f68eff0eca11942c8864b0b26115c2fc87f918e631ac3138c528ff317e42524765819e2022325c1ed28de2b2c6618d0708ae202465286830b2633d222bc60f0a8e115c04a864702b6070a2d5c7810e320eac196813b0b55115e307854708ae056c32382fe819f033c070c1d7171d033e3c4860f28de202c2f89205019e010c32580e1058219e2067d205082e17c43b2872307961ecc06747658c1e1e24a1385f1240a0b04070864a830b075c5c3404383da010c3d992ed14ce48140c2471598e20bf461c44658f6607bc55f8ac915963c7454c42ffa3920f6c3fc845e8087165c02141858c2614e419287650309010e5338b570f66119420b871500850b8e40a8301183d03668cd849122f9010e23287d90f6620fc2c986130a720c9406c81770be2105c3ec801505c6010c17f87790eee19e413680932459010e069913d20ba010a41fc0d3002a184c29c87b3064a52cc7d0913d0eee010c24c913890331de43bb82668e2b17c40d8817700c91196309871487eb0fd440c8ca2868b033c90241858dc252cc0c2913a86072aac05c8a8281fb190c23240eb8bee4b82072ce3d01ca03f40758f6e845f0d1493e40ef861a0c0c11780ee907b19846f545878b62161a41dd2df0fed02ce05980b516e520d660c87cd182d20ae3e68d20809b0134022826c8aa718bc2a9481f833620f240ecf3f057914062808064903702c42bd42bf857e19b415c481987fa0fec59b4817865a04dc741480f958e1f4c570480990121f443e98d3a9017078c59a48099a0a1f34681480780fa17223fec423083a2e12072d141208a03947d347658a3a2b42312c78b04ea189227dc6c100fa1312183c4fb060e13fa3acc7590eca0da21a9c00106a51fee04d815a8ff316cc03f4265877609923fbc09b00351ed630787b48f671ecc3f887b30f911fd63e487f08fe72e9c3e68ba48fe3075c53f47db83ae29ca3ebc1d714f51f560eb8a748a0b184c28247c98c264baa3dec5f70a3a189a3d9c60f0f661ed621f91c924e2031c0ad47b38f56104c3d98677086a07b43de87cb08b21ed415787c795c61f0e3e68ae08f830ae415e86611e791ef63de84d115c51ef61ae80af237e2aa45688705885a1c123dac60f086a49c40b28d7f033201bc54b9213258a16d41a847b383da07bc56347ad8dce0092341c3ab0d051eae0f6879d83c629ba25ec00b029904a6008812909790a8e2f892850f121f9c752857d0546213409392748f3710541e546e38dc60bba3b8c6d503791d2e3b88cf685631f6436a862d0e8e12fa100c7d90daa0ac473282010e9647c23a3c74704011c2e385812f0a951dc63e88d328edb18cc872474f88461d3a35cc6b924290ab62f282ac8b4b16940f58ad88ebf1f3c69945a58b4a1d7a240c48102e11da6219840704ea4de4739475f95b2077c5a645a58b4a1d7a1ccc66107311d7e56c81d317411d6e18b86fc8eab103c38e45a5866e097c67b429592321e0443492990b4a0a523a7c41f19111d3621283808e8b1f4c67b4337866e34ba28bc51723a20e2226bc4d70ef239ca39fc43518121ce63bc86a68e6f485496f809d043a1912399c1e316990cde0f68ad8854b10dc3f09438803347cc15c8019066e0a922e9c7e10ba51ca605c869c8b8b106c1ba85e5032e1e2c30485a308ee4e8437485c528861722393c08b1eae12ca390c6ef03f51c76161871b8876119c03a922e8e2f516c16c92048e1f10248b847058dde147465846fd88620edc35346e3825a013c0ba46dd8fd6435236cc647239119f620587dd0f5110f621e87550f9119be21a860f0cde0d7227bc21d03810726307815b039106ce33e91d309ee06ca35cc09d00350b7e22182de8a87183c2a185eb032e070c8e4845f02b60f7c9df469b815e07ee13981fa8d0b485416c92848c97183c32381c30c96117a33ed26712421b8a33cd4270ede1b8a27bc4f70dc519de307835d086a4814a2d866f85b249c2325c09502b51926a1282fb1d85151e2a38165028243da22bc64708ad155e2ab92a30e09191e06080bd0035191621f81d10381122e31f843b0bd607048e481630b76033424586288c7f030414e463d8206451a151cc09086a10240cb942704763adc151832307da04a40e844dd8d96137231bc585263100ce30880328c5303c48704585818216122d7c409086a)) (q (ReplayFast.packedGroup 6 0x29bc2b98b55163e13ac2668b1a8e730e1c00c87390ba61f2c6c983c310691ce600c81e303da1f2c43c8a6e86af10dc1ab8242870f0e1c43180e1086e00640eb87cb081211641e18b648e5f10242b9448b8e8a33e21c3c7c30032218c39c8019002a122c1c385cf0f9615ec388841703ae15f47528b79173e3a7445c886f21aa07dc5c0470f880a4352245c48b003118a65aa87cd16a5122e0eb87f285ff05640ab8b7a8523103c24f8291019a191c0d885b105fd04c60ac874123c103c631f848b017a06fc31480f107a2033410e81308a9f485c8f0451d90a622f2266c32d1d7505ae0b5877c88e31c6474e401983de0062171c2e329650fae209809f07d509de308844314e24c62075c1590e9900660f6801904ee078c238851d01d6173459a40eb802a006413b84710a3a13342fa9319015e173c324861711aa22bc07586e70cf5133661a84cd19f114762a780190bea4d040a99319015e18442e7851d0c2e23543f08df90c5a1cec37385a88a9f006400a838f03c6174c4418b4e88e309dc0708019054a006443184710fba090c0214471802a0e1c0eb8b6b0a3a17d40eb946917490e1e0eb8ba08487102421b81970f161f74a13945b240a410c3d183a526b60a9c12183ed070e1d0a1c7c611088635fc9a0931903321e2c205854f0f46037c1c7427788e209dc5638019101610340eb809f03560b7c5c7427788e2075c00c80151016104c38785a5155e29dc22186110b9a09dc564879715811c3e00c80151dea4c1440b8b7717162e243cb8b9088e3006400a8471080e10dc3c5872f032e1c3c3fa861126324d046bf8175025a1894065472f83c629bc18d885a88e3006439784710ba61fd2397c01903ae078c2388da714bd11c6238801887d74d0498c80e303550106206878b0fb21cbc1f586d50da2010232bc7790cad205e04f841326823bd440b485b880e4642387c43706361c3a41dc31b0d4d1ad610e934088e3101c18d87e1110900660f78018882317c43c4840f08e101be04f8413082206ac31f85b5028201bc45b44718e5e401445b83b50d7e48d44e54019803211c4282c1ed158d003600682c688e3006423884d783da2b8a238c01908e207b426b81d7054629fa26bc1ed09ae17e42e785050c2e235c48c883a89af07b42fc85cf0a0a185c26b88d5124a0e2455446af88161aba238c0190f5507d60f68a6e803307d400c8d05002a1f0c35a87051a6617d42e78c510a3a133430b8d3b11ae17c490288a7010211c439a46b58ed2102462884cd0d5e34ea00cc1f5002a17e435a801900ce33dc1e687410d8a05644958ca10ffe22848f08cf280331ad40fa80e10c9218fc2fc888f18e20314250801902c630e40669469240a340a35ac1f5002a224435a4705886a027c34092c50b6235fc92592708d6b17e42e780670e0a102435a885a9123075c0fa8769112220fc204889521aa1f9c44b84cd1921225e2fc888e912b17e444b4891881222442fc888f16e1216e2fc888f190d20fe062885a8dfb0c7437e4769881220fa0fac1f503c62d520fac89510c6202c0f181f50bea173c2758705a8260f320fac5f50332223c58d831503ea12842de87690e0a387c5a94897911e307a44ac0150e65224e75286e091230c548a3485b887647240e085b110b5223e2e7851d09490d7e062835f0941220e2668b1090b718fc2458163019a2442425d2f328b51ff63f387228f8f078c0f68a6a8f6b1f2c2c8846e842307b43e3401584221ed400a421184221fd23edc1ed14fd010e20b85f1240a516c1e580428fa32b1c3e88ae28e3f2dac3658ba4868b3a9438f83448e73075c3ed421183de075c39c40198872065c2098275013e0c3c00c82108fb72e3c3e88ba68faf04cc9fc4739971e0054219831510c61ce491247c383ae2e9a119c1d715ed005600a84d104651ef60f181d715e11c162668b128467005411987bd0e0a078c0eb81ed16322dbc552867708ae183ca378c7f18ae212c2d78c5f0d0631e23dec2331a451c16119870503da2b423d9c1ed0fad1c163828233002a078c3d987cd1a4219dc5a247b383c61c1400a835d015e10b42fc8233168a1bbc3dd892d10ae1ecc39f82f9063a4c245d847b3886a0c6c39c84ca8e0b08cc128c1d7173108ce1198c9304660944321c1ed1551136e0f687da84a308cc00a81e303ae2c6c5b8860f0cee51bc2d78457109632446328c850d06316a119c01510b607b411984350c1e19dc6bf92710b5e059412887cb0f8e12c4066814d2589094600a885b0466094433b81ed09b61ecc57284cd153d136e30785af0cee115c69d8d2d0f7a32ea128c67703da1c143e587cd0f86302418e8c168467075c5d381ed03ae005411987cb0fe244645b2423383da1fc442d8251240a025400a93050102516c2f8842d0f06075c20485cf16d609cc3f38ea50afa47dc88c90d516f212f406980d50d8e08cc03383f9065a147432184da84a307b43f881d7110609443fe488383ae2e9400a885b08120c6c04f8ef5228e2e7c033868316f20efc35383db23da2d9242dc85b00291c161ae80af0e09216e0f181ed14de216c0f188818fce21e688c8b0a90b707b40f1886306ba02bc53781e316aa1c143e5911910b5218e0eb886183c62bda42dc7cd1619214e454873490a30184948484d9926212e3e68c9090931b2c69d446387b6) (q (ReplayFast.packedGroup 6 0x521d9c43507662a1414e44198bde4a1433781b087271f2c3918808869b0eb46324227868a089a19ec2fb16250c0e3e98c90854f1f2c6a8846e852b0cb42128e990a050a4621591ac80471a8c67e8cb502b634d4348829505f2008c1d781470d3e0fc469b8d2f0846154427c8cd51a4e03c414840238d220a5401182f9075e0a441f88c8b083e4a6c27c88891a4e249431b83891a6d0a5665a815b08de1f2c17c829506320c4c33d93410c5a12fc6a881530dce1cec4ac8c4b1916335413988cb10ea215c57e429582b611420d4c5850a85008e3518cb50046056c23782f903520c3c1898de11766304c5f48c01182a19241fc82a68353008c0ad846f0fda0be460883190cba37847a18f41052a0ebc61b8ce918de340467f81a907f25094139842d06790a560ad8de108de0e4c6208d1d19d20c0c63d864b069a09cc14a888a8727056c6f0846f1a6a0ff42ec879f124620141a68cfc854f176481a422b9fa212447dd41a9986e19e467440238d6a18ac35a86bf18220c740ad83191bc2197418986f10dd216a49a0802311f208ac973893f11f2058c0b6861103321e2c15386f90d860e4c20c80f10a9651dc0d484cf899e06240c68f7e899f3ebc0c3907a8047056c6f080d704d641bc01184b91a1e196c28d8cfd075e32b2011cfaf22ce401c8ae910722a6194c26780228de3195c35a46e982164c6235fc10726311ad634886a3863a304234dc04b249e0142324c64917d11a4667e867b83aa2e8a33ccc6f19fe09cc379465d86321b822e2c13120561cc22d4c1032631056e0ad85a9260a1f9c26585c516a116a667e8291260a056a098c5fd0261153e1fc82730b510e6e1e8839a83ef17f40fb874102b2153a324c3af17a118fe83784fc887b10b4a2b415b82b633f421e8c108b8b072c5d144f789ee06340c18f9089ef3ec40c090b2887b1f9c88c442f887613da208c5ed0ff9056e0ad8d1b28be0a421a6c44f2536108c64742a7a72e10f20adc15b052307845a8415b98960fcc2f8841703aa2e8ca2d9205026602041488cd5075a056c3e5857b0e460f2c3888cb525e60d34250842f1915056e1488cd503aa2e8c2e68d3702b634bc3a086c502b217f41e68cb5125622843ff91e11a4d056e90280951896051c307815b1916070c30086ef0b8a1a6a148c1d517464814a2d8417098e1e24208843b01e20a440a6881f054e19e22f5c3ad0aa1173e20b85f1285a08622e2c2fb189516a637786a28b1b0d34217c27305f621ac433884f11160a6421782d48b07034c8db455188462232296c44d0a59147628e91488a5b112c891451d888e45ca100c4410fb2080227dd35b24ad080610085b128c21f14378858c80871fa400e804301631e1405844df8bc61fa431143878fd60e1c22e43c784e60bec1e3437d8d960df4a1244cd9af650921bec8b1123d0cf619e8916850b0d1c142427d882e09f43ef860906fa0f3c7fc87c50d221d749ad86ea86fb178c3ef921b0f52024c3ae935b06f91196307846486af1f741ab4395881e21c40a080cd03610e1e2f184a8866f165427640438fca010a175c4770c12168c3c581970bca0dd42e293a10dd2160a142c7df0c5a169c2f2861108861e2c2a8427f8eca33aa121c7cb1aa1061600c8185071e0e1a0c2c24305d6053c00c8015071e0cdc0c28227881e1e2c221861107d64d046bf9319128a0a1413f822701be18b43ac893e866f0e3c00c8336871f090c1a9c2a5029d090e121801906a60e1e0f781ed157d0d4e1a9814f0ba6090c00c87b286a700643e38243829e006400a8353048617343ec8745066f07bc0f18b2c84870d4c0a78019066e090c0c2435385d6053c3c58019002a0944221861104f24c640f785d306a617ac1e484fb0cf509e600c827884171974105438582b2055c5bf433780321ef2175c14f0f160bac1289319066e103c45b807b0d690cde0a7825105d617340f681ef0c22006400a8613070a0cdc5588abf15a61e5c2d78ace870b053c12882eb0b9a07bc00c801501e2369c1a9cce719da326c3cb8ce4868b4d0498c81630c8d06160f7818485d7053c00c81ef03c61ef46d38b2c829f00646918019029e07bc675429181e2212c250414f85220064128843504f2516c9028ea50a5a15f40a7834525e6040c0e04291803207bc6758019105617e400a829104f2346466583cd0d8a05643a0892b195e1ffc45091e11a2d0a4600a801904a209e40f6882b1a32348456885d101e21da431f883f1a2e310c63e8797071232bc49483b30522246426f427983c62d12128c01904a1049649587ff23c101061a9827b003500660f780190f9600541c38041024a09e469f8417284e15ec3a583cb0d8e1c44a2d9205026602042e78cf3056314fc28e855a84f300641c38041024a19243e5861308de12fc39d862d0dce00542458d510c22110c3c5819f0b9e340c275815903da4c646bf880f015e13ec05e83eb0792037c2f585a904fe33cc45c8471194104964058041870e066400c87cb086a1ce43c4840b008230246c98eb7284e15eca2d92050cd2049436f81c10d7e0fb41c281cc8083005400c8739099a0e1c1c787cb0e8a18b425f86910c22102c3c4843503323544020858d05624d6c13c8b5f0f4e0bac1ca474589960e3a266c73908160e1c21a80190f9600540f181ed08b22d341d383bf0772) (ReplayFast.packedGroup 6 0x2d4a068c1ed01a2174c3ce40d1826203443ea81db16f1034600a84d10b4a079c3cb87f10fc2075c5cf80150c26034427782271bae41520f3cba503b62b820eec851023d070600a942b030900560f6801482d70eec0b5401583ba070400a87d083bb07b40f3801506061f2c0ee823b0fe107a609d8b4a83cf005454a41dd8382005410841c183ba076c0f8835f0382079c2e68b8e83cf07740f381f103822cd20eec35f002a1f2c1c081dd03d229fc69f8a6e8703070400a8ac686bf070400a81ed101d07060e085d3060707b400a879c83831f240e04277808e05c20e0c0150fe105861a08322803310d4819401583821f2c00c840b02c200542f687a928561dd43e58459086a218a00cc01903820c0ca158276860700540b0c1c102c21f2c17bd119181d00660e08019285613440b08732803307042688161003234620e0c1ef0382053c18181e328be2cd20e0c35f0f96184c2c882f7079e070400a435f83de058467b43038c2605841af87b506050d7e24587d31a610706176891282c31f2c0e0838102c2094618a843310c644642b9845d07a60ee41af41c1826205840e08381074a102c3e590d507020e94752825102c2078c5aa84eb03ee2d2a1d2c16104a209de0f1862884a305841c082511b4e218a128c251026205840e0425184a20584431425182c21f2c25f862d26324d0439d86e7015e054c13b825103c613aa128c4250bea1854128438182c202621abc3d121d10ac65dd829084a309441c0427f8c4e09ee09b813b165d094643a8877100223142c041f39d3220b4148416184a20584a158357029d0586128849f04a2517c12884a703e604c43e59305074a516c09987cb284e481404086c70af61c4469f84fb02c2019c0ee8b7116d62de41d4827e82c33ca45c78ceb0562058413d42b1856231aa13fc3f1240a516c04081330b190946128942b0c2611bc13f8637060509fe128942b0c2611bc0f9813104fe0c0e0eb8302855f0754681427fa6824bcc0d64251829e09fc0f981310f960abc128427f803209fa103c7190aad08062d881b083e71284103945f0f96509c2bd8669082e11043c581971b861224100872503e63bb48f892570e86516a103c7cb040e1cbc26181dd0605130e3e582070e5e0382250c7cb0e5e202424fd45f029d081e309869f029e1a7c3e5872f28be11ba019c09d03c615dc0c282070f161844221803316a61e5c5a585e703de127c59a4033840e078c0c2803303de2cd2103c09d03c62c6c5aa84a10ba21e5c103859d1695128604e81e303de2d545a98b350d8a1abc275449f9b4e0f2426087e1011101fe250807f04390106309891300822baa0a1c2ed079e06b4050814288e7517c0c24471902a2dc220fc6ef18e10fbe2eb83ee8833102420f43b18bae11c21c9c409083104d609a8c5882630cec0984019898e006219ec3fd0b55082e015820a853b11cc0354219a3f6086213dc735105e0a42122c6cb1a05081e1c98b3c83931bbc55440bf867a2c6a012c041017e061453388a1067604c45ab8025048a07242f9861101920a742d281ef03da2b2c55b8db7158102fe0c28041002602660f7880a80830cec09883b1054a0cec0988099080a1eac20f85f70b4a228402081ed15c62b5c6db806680830efc0cc8433080a0cbc6e38207093e010204cc33b026210143fa83bf289101fe13d80bf0986026403f44e7a37a1bd226dd2a91da909162f786e504890ec61df83b08083101421f8199065e373c273804106cd135e2628e5c88a311441f644a58ee60daa180c3011769073e17982ef0d16073a23ac6df25e21722228c3e10dc5072621f854703a237740e44131813a075c4308131054a053c0eb942b0fb504c60f781d70c262d5c0988019170d1046319862f0ead037623a80dc82c3058403343938bf21484252411b823e046c022806886a7046c92c811e86072e3c3e98ba484f3028c15e42278a4a29fa09acc5b044e04d413c82a5109909e62be841104f1089e09a809d071e136c0098226826b0d4c09a8393029d04d663883031b8604d413c4353830a0274309813116ad089e0eb81e315d104c60098912813b07bc04e822718b611441a9813088a3004c13bc1e31635089e04e864282630064634409d84ee027409882270fc244645e94277844e04c404e84510383078c58f414381e216140a181c11ace045a113c13103de328204ec09d026207bc13b85d3194104a697984bd1aed0276098809d04ee46fc0a7409d826209dc09881ef194202741e18226813b07bc0988ca10812107c0a79215013a17bc94284f90c2604a426b8d9307661ddc135880d24ea013c093821d02e913e6306822d9ade49d2094d06f0002102421a8199242a17bc54b822d250a08642c386310a7604a481d44d783de04c4650832304ee0ece21a86a684ef078c0f68a64844f07b45444131826207bc13b82a50766089c40543b3854a115c405427784ee0a94098427782621844221819926324d046bf82771ca20ecc0ba8d83081e299a1d9c01503fe299a1c9c393101104c60f781e302620ecc26b84350ee22c2a26bc3b308a350ac0a743b3829e004c59a413183c607bc09887cb096207bc0f18131029e0ecc1c9c5ed07250ece0f781e3101204c62828405030a135c0fa88a1083207fc2d283b3071207b449587ff09d604c456b441f8832))))) (q (q (q (ReplayFast.packedGroup 6 0x4bcc0748ea50a4903a6204843501c605a40cb803d1b4616f42d89213043a01dc1f6819502c61ae412f853901d2063429e40e98a723db47e280e9013900f60b181690d72097c38b803d258a1fdc99383b90a4a1b84267403d877200f412f875b025100f60b782d901c6097c01e8053031a03ec04e403d84be038c0b181690d721c5c01e840902de10d422c86e10a4a11540ed851f0139076e7e28063048e4bcc3b184b282df05a407181630d72097c29c41319fb206348b740e381c604c40b79274826304c4382942b04be056c0b78da3263216c4942815d044e04441d98c090f960f0c1c0840b03b60e3a113c15b023a0c5406980150a4a1b84236416f8262040c39f4131886a10240d581b10b62368c113927081c710d42048131035606c42d88da301c649c2098c409012a18f4217412d835606c4925816e81f304c4290400f886a368c007927081df035c04d84350a824a12064c4350812065c0648da324e204b400783ed0b6a4a12064c435081216c42de881f2509029605280d703ae026c21a84650812065c3fb8d7f0b6216f430892850a72147c2a3855108a603e413a80c901de114432240f9886a119406b80d3002a13e489e80f91f8d154673980d3002a457a2a3c43508ca0e9c0c68e7301a6005427c8fc68a3f147c163434b865a04dc1a545438a4a1b8489d453b8f96075c04e43f78aa648da1e3c3f727d506160578601078d01360268cb3030a167c2428ca8870f0c6c2038386802b00547084023802a008a0adc01502b5149600a8de08a43005455c450d802a2a9a282c0151839140e00a8c8c89f7005463144ef802a335a266c01515a9130e00a8c82894f005469444a1802a34ba24fc0151849122e00a8ab28913005465b4473802a2a6a220c015185d10de00a8c4088330054623440b802a30321d2c015177d0e3e00a8bb287030054609435f802a30521acc01518010cd600a8a928617005456e42f1802a31ea163c0151a35099600a8cd484b3005468f41dd802a34e2062c01515bd02ee00a8c8e811f0054626405f802a343a026c0150b2a32d2012c1d515f500360068e4506160d7c1e882230872009418182bd04b21432012c30b044615ac02682c71c8a0034185835f080e104c02f808f018a14e405d8025018b03142998912811f4a44062808e80bf0b1c1858223091a14dc084805e809b0034722830b06be104c20383d104ea47b4163822304ca0774246804d090e196c12b92ff0e064c5c0c482b3a0fe124484341dd856603140ee42b38d56023c01280bb818e119a012c3d10446009402fc3bb04d9009602f825704464bfc21c802526e901360068e4506160d7c2098407058e123402680c50175099618585748177146c05d423783c2072c5c740a9966a075457b404d809a07840ef8ac6809b0134534851b14d5013628f852316710036054800d0776027c18582c725a2012c02687670d19030e6888ce10f9e344a054c2c70616088c06182b304ca01d408080a881870c2c72282c704ea10e496b80c305e2025c19a862507da47ec1ac823686bf09d472c91f286b7182c9178843050d0c0e330835885471e343c7802e84771f7c11d8251888223ba11dc74728c508ce3b7924b06d504c600a813118c5084617c863505160a3c7fb41f58cce0d6a0f8c5e510e107be00a8b5083db121461f41e389e211f20edc01517be30542668c0083af005473a41c1802a312a0d4c0151a69061600a8cb4829f49bc93883cf12cd04c600a8cd70a2e3322094c015182103863e78ba681bb00545d1409d802a2b6a04cc0151915022600a8d2680ff09cc34e4041802a34da019ccfd002b07bc00a40258ea62f1200ac1e303b602240198b1f002a0092019c1f5006608cc0a38b4d002a084436284eb002a01fc0c24033802a075c019809d008100ce58d8233042200cc00a8389125224643db8b4d0b262d2a044c1db01ba03840e08015054607b40128ab50112053c0e084190b4a07b400a879701321b1456b823b00cd038606e80e10a0a051c67b8015004a32840ed850501c207c400a87970d8a33cc0788cc081bb076c12881c1026202241518435083202742d283fd0bea053c0f6812913d6026406e81a9155103762e88015125224bc48c88bf0f3e185c363851901b90a8e0e087f484a307c428280e10262076c6388015030a0bb41e781ad014202741fe85d1085a1bbc32f892912321e7c36382510a324a7c5b0837324e1094600a842d0dde197c49788bf0bee174430b41db83da076c5a981db04a222045374251966a076e0ed825103822b82128cd0303b7076c12882a303b61fd2128c1db158d08ee2048736835300541c441438352050a094c4350bde4854094928480670054019421181122d520f8c0891a090266571808983e2022404c41f183de00540f8818504224d0498c81ad044f049c3234211811203820f8c0890a09079e095814c83b7005423940898fc200540ed81852856094404441db8fea00541c781e303da29bc98c85ef0d0a4d02068c311076e1efc7134089811200541c785ed0cfa1dd43d140898262022404e81d716f1022600a838f01a250ac04481e309a22d32044c015071e0344a1584370f1615dc0f181db0f2e079c30887e11aa218b488c80890d820f242f38b0883cf00540f1838f01a250ac11941db802a078c1c780d12856) (ReplayFast.packedGroup 6 0xbac690873b168a07ec958815303da01340ef809d05364e842c485df1a32345c2fd83b10a0e47820fdc2c7002e33ac1758b4503962e620f6c017054a33aa00bc01703d307ac04e401783c2005a0c2c595058d005e5a280171a460b1c09a8184802f005c0c2c1d51731005e00b81e11689005e1638fef18fa4f5c62181e9002e332c21d8185245d07a616387cf0a4e348200bc3ad058e3fbc63e93d7188609cc17d83f30846005c22740e383d20132065c15b0351027604e80e314fe032c57081dd0a4e29ba0eec09d01c629fc0658ae103ba15dc27681e1158d07760ee8ad881f31f941e540cb813a038c53f80cb158e03e43e78ae30b4e07ea07cc0cb158e4a2c0ee8ad9013a03e4026879703d903e60ee8ad901962b1c0718a7f013a1d540b788a115762b8c56b874102b203e2065c0e314fe02740658abb28de07ee56c859f03fd032e0fd804d013a038c53f859b15ae1c640078a6f06c221b445583b1019507ee0718a7f01ea0272071c1fb013a038c57182eb0435038e10d81dd15b2038c04e8409044e1f2c86a8abb03ee07b2113c09d0d8a2aec100c4090db9038e071804c83ff121456640e381c607ee0ea8ac681c7027420287eb077e0a94387845915c62aec21981cb14de22842ca80e315ad07b62cd8ad683bb165404e41db83b600cc3f381a883b71fac3f28d0283a3042498c41c9845612642499186838b3f440c39090833f182c0cac5e30fca188a0b7c60908860a146bf81fe82d331240e0859f03d9058609681c0826b15e4142412d8b3e165479741258c161f942f186230f1216543ba83bb09521bac1e7838b079201f4271946681f317f409287b881eb1fac25840ef82660fba076c3ff10060a62074c0150dfd038e0e485c515b1032e2ca8ad8819318bc6b940c7a182456c0bf9086818b425c7549172814b48cc273408f98a22124691407b8e3e2e6201ec15702b22e02014c3ab065a1c643d0400f801e097c014845700461cfa014c1d1001e134412f802903ae1f2c21a800f0c1e00f42d7867728de13bc0ee84a70d0612246af835e8053097c0eb8409001e0e4c06b835d12ce16d401e84350c1e49c46bf867728de097c0cb87cb014a0b1404789490a4a1b8406285390a3e2a5c065910f0a86403c0d5807b00c601940e684ad04ba094c130848d234645ec8ae806b233200a433f8544811f096404788fb03b9031617e81c0817741cc0c38fa4814b003c12f83930cee0d740628254807b035c21a800f0c1e49c42d78d7f06ba19dc1c9825f081200f4052806304aa01d40d581c525e60c5c75f87cb0189029600783930cee097c052873f0176149437084cf0cde01ee06b85390a3e01ec076900e818b031c178850311a6141205dc45303ad029606b800f086a183c938839304be1fec05285391d9d029601e825f061a026203dcf6101ea3f1201ec2c501ae003c1ae80af086a183c93885af0726097c20481970c021bbc4a38a9700f606ac0d892f30b6a0d4422a845905f21f2c0fd8517086e357c0b0400f832a00f407185a504be02ec00785210a1a1d0437787310b8a24ac2668873114203ac245400f817610d40ca80e30b4a00f40528945128e17cc0a9825f018a1f2c00780e909f5003e06287cb0176003c01e80e30b4a097c377878708821b142e2849f114203ba05dc25f086a0654071803d014a25144a386110081029612f934101920ecc05283c306bd029612f8195001e02940648c090f9600f405d84fb0f0e1102064c435032a038c93885b1242608b49a0825f0192114c069801509ed02ee05d80e30b4a0564052843524e217cc007825f0e821b141e6892b0ffe478407788a10f0e127a077c787083102ee07185a502b210d493885f32682065412f80bb01d31d0436283cd026a24ac45087ff23c2130a064c0a5018b097c0eb40a5886a49d40579341001e065401e80e30b4a097c204852108e61434062816f04e61d043e594450d39003e07191bf032a00f421a825f0812032422a831702d2251419a825f081203a4093800f014a0802074c0ef2589032607191bf032a03a42048435007a04b404d80e3032a097c07c82d90e2e012c94280ef06161fdc2cb85cb0a42143406484cd084a09c419e83bf091503e62048435007a04b407191bf032a097c6d193190b624a1409381db054230243e580f9014a05be0ca803d01c6169412f850d02de031437788a1033d076e2048435007a04b407181951b4616c494281270b7a4c641d385a504be065c1f6832b014a00540208e410a41065612f8195062204a20e8c25f013904b60d8812d0b6235fa0cac3b3077e06520cfc5c50999065660487cb007a038c2d2825f033e174c020804d0d8a13aa0b7c52109161b14062416186b2145c1d2403d886a00f49a080e304be10240b791bf032a05843e58041013207043c3809c82c3058422d4195807a49d421a92710b62484c03a840903a2032416e914682df00f40b4d275086a49c42d8921300ea038c204896701d2074413a80c881d3097c21a9271081249d42d8896724263944052809c80ef3f1c0c090c4807b038c2048169007a368c2d885bd24264a1410e8077116e4bcc074859d00c903a62048169007a368c2de85b124264a1410e8077116e4bcc0b187f70d72224c0b181690d72097c01e84091b4616c490987f70b7a4a1410e8077116e)) (q (ReplayFast.packedGroup 6 0x5b406e84350ee204a200cc06f04ca054c0aa815901ba006425040ef83de027e065806f04ca027c77a8413035603bc04440d1813a076c0eb406f81ee02740ad80cb00de0134068803303c207540f780dd28de03c42508089054e1e5a068c0f7013a032c037804d07fa008c3c081450862117442287e101a21a9c3e581c1008202640f7842d032204dc2ee80d3002a0e24494882312323a640d1840311c20a3c19f912481ef077c0f592eb03de003c019406f82b603dc01981e103aa07bc06e8345002620fc037846f040903de0658781028a10c407b870f1e7221143f080990f960be40e08041085a09cc200816d01ba003c00a81ef07120644494892d0fde215c3b182d682db072c074942b03dd05160b681c9077200cc0a2815b019611bc1da804d03c207bc078946f01121e5c25041c9877206ea0a2c145077200ca0a2c14502db02743bc81d6828b05149a082430196056c222839102da0e3425f84a1039201343cb808901e200d216fc59b08f90b76219831508ba0f0c9128fef1fd9097e12f8385198d09fe0c08f7e843315a40a840d181a204a207bc27f07720c549b740d18432034407b4219876e498a07bc3b7044609fc07b8433062a115473983d328621d8410c8266858f178c0ad427f87720c5413f845c855708446e5427f8fd609fa154c017176a1b2c60b427f887251241e8839d044604a213dc27f04f62c72071c04d026e038a152d2d901390a868a784931f550a7e83f817f2169081629286e10fda00542c141ed804607b416f907283db008c0c486572245072625587ec8007000c0f641bb806605160ea80dc806b07840f74003861e0c6c9eb80030dce02a428980a303c21c52013c3711781000e2cf831b27ae08cc18c8027028a0c3c4f18035000606ec11686bf015106ee9eb831b0dd202a20a2c02727ae0c6c3ef862d015103664f180358b3e4ec2013c0350c16009a03bd3d7015100d618780d300064f5c18c831b006a03648aa807722fa044c0e440d98312060c0c69083217605147dd4077806a0c3c069800327ae0c6c2cf8233092a1dec8c34035861e034c9eb8319063600d408980d900ee457c0c48183211243140a2c127074616640a540d9806a044c18780d300064f5c18d81450b3e08cc3bd80d8828b4f5c18d80778b3e123c1194035861e034c9eb831b006a01dc0a2859f0465051624d849d0ef63f4203bc48f27ae0c6c119859909ee01dc0c3818d24ee41f203bc4f71f62062493b8f80806b0c3c06993d7063600d40dd80770a6608ca03bc4f709263ec40c48f810b3649da01ac30f06324f5c00180d3028a0c6c140829f1f8e01dc88881872112124c01a80d7046616648da820500d50a7e18780d300064f5c18d81c98a660724119cb3d03c233820e4c77b039105160a281c924aa013c3bd84f6828b05144c78077021614cc96a414589ee50dc1cb814503773f1c0c6915e828b042c299834e8147107c68240038006009e9eb831906361b4a001c0030222042c2988533245e121c91c82988043167c23d40038b36000c2cf847c8007051430593d706320c3c14080d7098e028c0af82a10eee045c05e80c1055219344f186d708f20a64233828708ca49c43bc84cf046600c414f81bb00060a9401380211eb10aa62cd8604853f00c40dd82a5053e06347be429f853e233a152c18d1ee50a7e3278837247a23cc47286c92616125484441bba0f23ddc905906c828b182c0cc831900020aac14f82a90ce64d541508117017a030432382830376051430242a1820e4edc0e14299879e308a116c22d092a196a11bc1cb164102a611b80a884eb060c0c68f8e84bf0e140aa8b9684b32d1c5a18b410b8a2c8a0dccb8f1a0a10ac30180b903721bbc6a9425581c22e92116c65b091e125c7db422b98e22e3c67b8d050ca23302113c64724dd086e2d992ae83ff17841728b610b764fc20f6c31902510616296851c81d307540e9809d01d20614019852b025106160f6818503a602740ea829b03f7165467b41ed830a072c0f681ef0b2a2d320f6c1cb01d207540c281ed03a602742958c0f039603a40ea818503da074c04e852b03f6179409441fba83e04a20f6cb35006633dc2f2941e81d306140ea80e919ee07542ca803281d306140e9809d03961fac3e584a103de0efc074883b0636027c1ed91ed025103a62688041080a0efca248017019617640ad852503821004074418583a602740ea81cb002e06143e581ed03f607bc4508089054a01046dd82650dfa04a20fdc7eb03db1f2c2ff8193166a00cc45093d719e630e429f85d503b61e0443f418583a602740ea81cb030a032c0f692bd1a0507b606584050e1e15cc27581ed05d617943fe8d3b0ca232420f6cb530bc61ff20c2c1d5030a00cc242859f19c106160ab857703a602740e581b50e1e05cc2958791002e0efc22e831b02d21b8436590b1031a04a45858f8f021a0dd200bc2c7002e33ac0f68d2303f610140c28d1903fe2e641df87eb21aa116466584330ca231f20ffc1fb002e33ac07a82c683f7005c67582c70fd607ec5cc804d03fe086c0e9809c8437005c67581ed1a46072c5a2840903260b1c14d86230c0e34649eb872f188631f42a790d5199507fe16385e503962d120fdc01719d607ec04e9119180507ee00b8ceb001e077c5a241ed802e33ac163937d08ee) (q (ReplayFast.packedGroup 6 0x306200ec0150536005c00185950fd6166c2cf831d003a043408381a9037611f42e3814b005a10141df8d8b113500b607180cb0a122d9200ec0150536166c2cf831d0006007423e802d026e0b340c9401d802a166c2cf847d002a0c5418e859f05361fac2ca801d0006045c06c859b05a604dc0a484b103250526370807b029103662cd81b50d3611f409b80d90ef6072c2d1871509ed052606c877b0ece168c2678815029213da00ec015003a1c44357859504860cdc9be859b05a60c7400182f902d2013413981f703e634945cf8d2d0e821ca20fbccd119b62e040ab829083e70fe40fb81f3174d07de0fb8c0e85a70c7418a8bc0859b1fac1df877324210b2e16982cb059a0b2485042cba0460b2c81342d3a13e42a41699024840b081467b42d78b36167c49042d584e60a4614894330879029e0538480816b056405a8b6c85a30acc8bd40ed827203b213ec0210b4209f2163c295050645fa162c255171d017e251805e80ab015402f42c18a52017a159c51b00bd0ac624e805e854f126402f42a1892e017a14ac49500bd0a3e249805e8507124402f4279891e017a103c5d5040d04f6197813c84e3000c13c42658b161c2a121d2bd002908ce1d783ad178d08b60bd8189215d08362f28910840b1d7c69841f3865a0eac0aa813b1d160a420f7c0d5029507b61908003064d05e66a583651bbe3ffc0bc41e9850218fc15541dd8b3e00520edc59b0c3a1864a03403b85161964164830510be217447886fb0075075e0f480a28393003c2ca820102e50526093817304021c9c0a441c18ca2303a02bc05700bd06e6291805e8357178400a40778c821af4376402182b600840d5807680430b1c20a802102b6188490d86d10c3214c40dc8003021e473c0848789245e070c21d85950376251426b41bb808e359c9208170837306ec0dc815b004214c41638003082a1e24310861924361ea436386d1000e01f42e484d50e0e40c42a5812b010906ee2ca815a83730b1c20a84a880fb0b04262807d022906ae1c3815a8353002c0344145828a017a0d1c47102ae016206ac0110016035204bcc71032206e2010c15b257a1f943cd82d127ce1b543b993d70042054404b859f00bd025e071809683270544071816c83232e3c0ab8cf682db159402f40eba84e03aa01fc03f00bd059633592a0828f121402f41458542123c24b8fa8827b0ed4882402d805a204c09bc4b9045a017a061c46900bf017c06140eba43a054202fc05f0fd64a4409b829b066e182c31184cb02be177c07a812d1a2203ac59e8d0b009a04f4684413781d62cf40ef81dc82530b6c00a40f78fd60052078c7e928b2137a077c0c90eda1d5a061c0c319c103ae0619291001e338206fc59b002903762ca801481870054222929101ba08cc29381351a22344c061859b0b2a342c6868dbb0f2e33143aa804c81bb07ac56640d18c121f8c17240cb8e26419204fc377223e44742478cc4812f025c159409982e6011c1dd8068812f1254247908081134194285901c80df2e2c0e58b3080833b3c04e40359fde0052019c0b9087a1a7442c873b10620ac2011d34100964c6200cc24f05e5005600a84450032032c0684019804607040378265003203740aa842703260054044832d0f0200cc0eb809d039607bc39781f3013100ce3c08089004607041fc806f04ca006406e84270326005419687cb01ee072c04e81ef2856005ca12891710fa09cc04c820d0251008e06f801901ba008c0e581ee8047008c3e5806f04ca02241d5809e8047006406e801501120cec0eb809d0046072c0f784632449006600a803303ae006404e84cb038100ce01987e1002900660198015001e07bc0c8806f04ca02241d581d7097e027439d80cb00321a7c3c08295013100ce00a80330f96075c04e9119025100ce0378265008210a43c18089002a003c0f783fb032210d4196833b0d8a1284307803301320e2449488670fde211c1a582710382080c20380f724e235fc04e8165012e008c15c40338082022403782650d8a12840a380de802b02240378265002a026407b809d037600cc02081370d8a051c2504033802a026407b809d0d3e06ea00ac033002a075406e8035026e037c037826501120eac0754035802a01bc132803301120eac01a80f7013a056c3da80eb83c203ba01ac03501bf03dc04e403587d600d200ac03301120cec0e081d501ba037c00a80eb0f96075c04e81e103de4d040d6863725e503ae019806f04ca02240e082fb03aa037400a84430c2210741d582d5111221544378145094203ac39d893f0dce03c20a2c88910aa00cc037826503820bec0ea80dd002a110c308841d0f5a03c64669308802b00cc037826501120bec13982c507e20eac020813705aa222400a850e81bf070400b80df008203c409bc53b02b611ba078c03300de099404482fb04e60eac06780cb1052027206fc017006601bc132808903820bec0ea80dd0756037c06781e1035217340f740df81120cec3e581d7013a056c29286e103d902260378265009a03dc04e80cb01e200cc1d681e103aa07bc06e8197081e004c22b801701121e2c34f861126824c6422183eb013235fc4a281c10506033c06f87cb0c59022602680f1006607840f780f7013a075406e845709422284044815b00de0994020846f1b7503c602680f7013a) (ReplayFast.packedGroup 6 0xb0400b41eda32a0a3c7f04195851e3d720adc15b1f8d04d609a912c83270c3c8c14117822e45ea0adc28f22f904d61478fa0825b056c3109322822f0a3c7e24113842e09444f1411184f20a847dc410d81860acc019d183089a44b200ecc3519ce33c465f8d03193e04ec2ea801c805304345d085270bca1a04624810d1742003c67b8035190e0bec014874f0b363494698820500660ce40264033805204345d0800f040a34c467b85e50d0231240199230821b04340ea8cf6821b1fac17b40338102028400b837d190e075401a8ba0805304d45d08029009a004c074402985d633dc2f2868118920fcc13e8d310b360dec1a38d250a62334409d85d7002e007636580288007000c06e801d19ee075406e800300662e82037c06f03aa078457940e1852a3df206ac0a90193481437040258bca0e52001c003019203a401240c98006004c096409789fa4884064876d09820c1401740618ef61292001c02503aa000c00e81108007064c0128015003a03840ea81570aee00cc2f28003021a0c84298817906f61f2c04b4003802a179400e81ed0066000c3708531014206b41bd86f70146035403082610e12433c14a90c481ab00cc00a811701aa1e62086c015003a064c0f6802502ae15dc01980df022618243ef83470b3e0b940b9810d08fa3e3c14790b88227037c00a801d032607b401281d502ae15dc019859f021a028c06990d31fae05cc979818d030e0eec83d410d802a00cc086811304c2477c38490c3052a43320c9c025002a07542cd804d032a007401280e1055e064c00a879710221f2c0bc8320832b0c4c00e86cd004904b601983268223072c59a40e1825a0384088802502ae007400182f9032a0c4c0e58b1305aa2c5a0cac01d00661b4a0c9c01d19e504b60708577022200540128157006600740968193068e037c0b9815104f61324830419381c20074682412d804a0444070812d003a34141d5801d002a0d1c11b412d803a072c58e40e183aa00960ca802501c200cc5d28111802a1cb4a2f92052406120c088810d0ee604da070c03315ed00960ca803315ee000c0198791004a038403d804d1022037c5cf40e1802a1794019853106f62e9c00a81790f961794298837b00061e440968c2900660be421185fd009a0ebc2278889124a1eec0c98b64804b00cc00e8b8f048606540198015004a09cc197834704ea038457b82430066000c00a82f9002622840f8840f246201ec5cf8133010214fc2eb8869123a247c45d884f0ab61564388836704060a5c5b4859f018509d60198ba484e7009412185770066000c0b9827315f22e0c00983ad02b201ec37090b084e715dc01981730486000c00a82f915ee179400988a1246201ec3708b9f022204342eb837b0842038413a83c6804b09cc00e83c103da0ed41d382430066000c00a82f90b361de43b58b9f04a2175c21080e1078e01ec5c080131b760092139c03304862e92129c0c3217106560f0812c83270c4c019847082f314c4050830a825b00cc00e8b8e821741241478f6a820f42dc1478f8c81db09e41508fc0811b02347e4828f22fd033e03383a9051901de7ee828f2325002603b800b0012131423a408d811a0a847de408d8562064a019c107002e007401980150c16000c067811102161ba4937838b23920f7c0f08c39011a037407c812c819f00cc00a860b0b36033c0ca81e10066041c00b808d0bb600d400e82f918e233cc190827301d904b600181070dc200d4069801d01460c8480b41078066005401a801d0bc214c41bd85950b36041c21d922f024b02f4233410783c2040e66080a319e633dc2e28d04819f0054001812c8067000c0b080150c1606640ee80330bc214c417287cb003e033c08181ad00260284a2f8373060e0cac94f84c10731033e00a860b00660b943e5832d006a007417c859516362cd45aa8b4d07e617ac01684eb015e489a019c0150b2a0cb40ee803316aa007459a8035163607b400a80030b36041c0678243024a034c026815101c61c541d7907c819f005c5a580c30dc20e0c5a987cf019e063423e8fb8820f077401980150b362d2c00e8b4d002e00d40f6860b020e044c12e825300b649bc1c5819f24ee0e0c5a9817910220132019c0150c16179401985110b361ddc23e8137020e043422f432d802a1ba4196432b8206005417681ad00260cac1c54103802a49bc1bf81030acd03e630581990bc61f9407c921b0f52024c3928363124d0cd60c68fc6865b00d435f85130b3e18ac4f182908657041c1b98136864f00740544321803a000c122c245187109fe13f818702f63e3a13fc27f20d109161228016863b0a3c7d9431ba2b60a0c8a7431980da3b3a18ad137051e3e9a187c28f1f990c3666e801486171784311821b16c20b5c91043058cc204da180d2e501390bf61e7938a85e31b3c37542db8686422a169c1dd01ae0b3606e81470b490a4609b859b272907de5ea83ab179107ce13c8fbe838346041478fca81b301e406c419384f23f220a4c30117d5036627284c481a3163c00a40cb8a660052019c0150bca182c088810b08bd00b63008720803b0b4c18e801500060be43f5859502d200740af80d104e61fac0168431077243541e88b6500663062016c273005a07da00ec015053616543f582d3063a007428882eb0402019c016cb650382)))) (q (q (ReplayFast.packedGroup 6 0x1e243c5800308b611aa000c015006e018c2cd815103ba1884000878f07d216f41ef87890f160f942e080b7013a000c172826f04d20eec02a85530dc23c2c73b8281057251546d5805c80ab025402a81871c524ae4712409581c6359201bc01500c6188400083e90b7a0f7c3c483e50b2a166c2cf943906da488c152800305ca4fb4089809503b20ae4370803702d1025605e8094822700041f2877b0ee60d9a05ec01f0f121e2c0c6846b078202f2031c0150c420f7c0319439002a16d40d781410b2a045c2cf801f0f121e2c08982c505da03a208bc0150b7a0f7c38e92711afe05d2089c01f0f121e2c078c09d03a60b12031c0150b3600542cf80150b6a06c40f183df035e188403192f3097a3a54078845b001f003c04e40f181e202540c080570d6e482c08340f18f1e0f7c1f285c10ece1dec05b839f017202f202ec0950302015c35b805d020d02566c282831af9018e00a85b5036206bc31083df0f121e2c00182ed012a043c299922527da018c00f8595058a166c10292f302ae35a41478e4681df17242b481e6815b005400f87cb0159039604e846b01c902f66bc828f1dad02d69ef8014816717a400a40b1a16a0a0c86040438e923922007c1d303ba005406e82eb0162003c05e80430402035c2d28173016600f43f58f96816705cc18880d70b4a4a7406984710fd6417c05a90da808700540ee80dd017a0c4418b804301ae169417580b10812003c3e58341039200f403380ef253a034c23890270b3602cc2e28b9e81df00f4078875d01de3e4c7c78793174903c66c38ba6817b003c5b240b1817a0052021c24301ae044c05887e7002a4814021942709e61abc08b84330646516c2f884090f5207342b780f10b721b3c33484bd0b3e02dc0328290822f17c420487a90eea50ba021c0d700860052089c7e7103502c63f385f1081202c43d44111800614c405086e506a503fe101809c81db03b40c940cfa4460192062d16b05064562060c283226d02ae18e915880ff000c22e4079856641fa016c2fb005a01fc3e58886804f111c2258314803b030c1034009802a002400e82d30139007629882ed028606b41e786e5050d002600a8027081e003c0cb85e5058607c40b788a102820074001802508ae4f5c04a8647044e018c0dd811d006a034c02780030c1600e40048621243e11ac07e4039806a2f0200ec0270eaa103c16185e5032e007401c896701561a94917807907be071a05ec59f00ad02e611981f6804f005430585e5004e02e416191df08be0f3c05e8286817300542f2871b01720de41c5926f049a06ba05cc0b9034a005401380c5018204140df85110b3e1ddc23e8136818b49bc2cd92f281730054013809500c61c6c2f2860b035e0f3c1c58465020a0f2428884c50c62167c3bb829080c717941ef83d7050e06ba013c015050a009a020c111022d009e007801d004e052404e4027804e007400a80390bca182c1c5845f0e3a06bc4c681771f2a05d42c78e7e804f007400a803925da009a01cc5e50c16053a013c027003a003c02080710652003c00a92050b3e477c09382c3079e018c013803908d60c5204dcf9f05063e8a038c6210029018e0a6856306b5010600a8027007200740078329008100e6459926f008a018a013c0150bca00e438e82c3035e009c1bc824d24dd009e00a80030072003c38e83c505da00d400e8071004e149c04d4027806a034c0018027224901c606983c503ee028c89240398006005400e8213001e0f3c1c5841706fe03141e28039017201c40fb81050dc20aac5d640c5824a0e2a05cc41700060f1401c807102121b8404d82a92245026e370818d019e3e92038c00300e2047c0d2809b031a06247ba409b9f3a061c838407186f209348ef4039800614c405081ad049a047a00ec015104e026c20985e5035e0a1c221800f237e0ab400e81eb17ce2ee45f78517104e026c20985e5035e0a1c221800f0a4e11aa00ed3d7013900462f093ca800b00540088071096a1a2c0fa810f021202e4131824f0eee1a2c05c86ad0006166c2ca8773025a4254002926f0072007437a91fd01a61b040e782e905fa0f6416181db06da0314296820504f60bfc834401d81721a2c3569095000a08ec9cb86f90d821d9c2cd80dd068e14c400182bd0072024447783d9079e0b0c3b9812d03b60db406283f50a5a09ec00e857f20d102e634586b1116a2cec3b38112802301c400a80050a62042401c85950c3218740dd8011025e4b3a043c347002901c6065818f021202e404380710506415a038c003036a08f4023810f00e246e4141901501fe43e20dac283228501c611e8047021e035c141901522ce01c434481891236423c0da92fb046a165429a423d8506445211ac5310029021e023810f0212000c898904b2016442c8c2925f108248f49e290eb2372021c8a940b9831e011c08781090006035c3498241046a02e41419131201643ac11e91528173000c15e9143230a405482b801521f218848d7844d01724274917423584960b9a05cc2890006035c22e8b67017208d20c7c18f019609d414190cd0306087c8b34275a172087c0c19152831f043c08480cb031e0a0c00180d72286405482b944f222a01c49cf418f8006035c898904b201642e40c7910a84e7000c08f4237846e0a0c13c9198846f461414a917a8407) (q (ReplayFast.packedGroup 6 0xbcc065876700b204546b1843905ea0f843bd831e80fb032c11a811300b2000c08480710ef6058401382aa80ab079c02a4059834a050404280d90c7218c411a92f90006043c03e816f0196016401f80850196043c0b78071000608d403e92f901b218c431c8059016a079c0854077a3560a0c8c7405980e205bc0878081046a032c28c80030d621dcc15480dd01be1dec3b387a5042e023c03b8091026206141028d030f021e5405d80590f6233cc01a8cef0a7e14bc16240bba2da06347eb408f82de043c08280cb000605ac01a81eb00b210ec0668102810b07c40ed808f02de043c065800300e203743bd87670ee611743d280850c6618ec3208549020e1ac437a80bb00b207b40668d0301d606347eb87931fbd03ae8b6879322e903360f68027089a449202cc0cb028e016205dc105000600d417980a9044a033204dd09d03d5023e06e807103b607c408781050006026c09780eb0f4a079c05d816b03d610ec0ba804f049a0024047826d04d215848da424d80c607840658147169905ae11a80ef857601ea075c5c30b82096205dc10f00e2076c0b780cb00ee07c404d812f0b86170407580df2882249c3be80bb029603bc1e080088177043c00180bb0217113403140eb821e01c40ed816f019601dc0f8809b02e6021c2e185c101be40c449386330c8205ac235409b80e2076c0f885c30b8205bc08781050196000c0e7810b00ee09fc2b080eb025603bca20854b0252041c04d82c4821704140e7823503ce02a40ec942700f5041e10b8251272d026e08581b70136041a085c10b0137026c14182a7089a3d9c7c481b7171d02d605a8283054e3f020edc1e70499021606f80dd0b8617040ed90310109093611a81f1020a09340108f3b05ba070c06f903085bb093415dc1d9015109360658235000e07c42e186e1049a516c25b857b02561c1c06e854a84b3157c493424d83e2170411a86e1020a08d406e80f9815206fc07c81c284730f741f1819901ba1d9c701817283e306b41ea800307ba01c422d8197033202a20b7c2350196000c11c847d090e1acc318819301b206942ae816f035b1724000c3d7000105be0cb83d507ce0dbc15d90d6816b3f54147918c8067028c0ea8470803b007401981e701be1ebc01a80d30196057c0018b3501ba05bc05a80c3115a06b423e9132835b11f422691948067007406f803502be000c0ee80dd08fa05bc05a80c303ba0acc019416f96921d0459240b58f5e09643778b18806703740ee907f006605ec0c38189028e42d47da914f16620f0c1d1401d849a00745aa808f850a071c05a8105037d00765aa945b035a07c4113800301ba05cc04780df03ba007423e8b9f173a04345c9408f838e516c0d681d9021e05bc047827e803b037401481d901be07740ea8cf50a7e07546818cef18760074652424d8e76093425f8275079e02d4054415582b2055457942db81862dfa16bc17b211a09e484242d5a17e09e486542d383123dea163d0870312456a161c1bb0c8e09da0aec70902ba058e21d81630db108861108279052a462215fd12d052a44ba122c245210d08b614a90b684430b1c8ce421da33e0a0c8c0416f83b2516c3704143973e075467940c983b20322063c5530dc20fdc0fa82610f81001e0a1816f0dc2001c07f821d2472037c3bc877700da031c03241fd83120912063c00b008e031c0a581fd0419087603880df0eee3c2c09b41438a6e001e03892390eee04dc0d781430ef2037c001816f0dc207642a980f70f96007c11686db0152001c14881cf079e0f6c08082be800f19b40d781430ef2037c00187cb003e0e8c02388190c661b1c0018007006a088484e86a120624724403821c845b1b1c00386410d7a17248188f85022e031e063822d048b0a0c83f407b80f60754122422f845e0b6a088c1b90139005608880148023004400a40f981f2005215cd323002900a60148014804b009400a4097812e00520bcc17900290ac616b8014855f0bc400a41c983920052106c20d002906ee0dd801483b7076c00a42ada6260052154d09500290a9616f801485370b7400a40f581ea005214bd41f002908061008014833f067c00a41ff83fe005210dc21b00290a461bf801483e307c400a423b84760052128c25100290a36175801485131c6c00a428786f60052142c5110029085e10b80148503119c00a427d8dd6005213ac8ef0029093623b8014847b0a1c00a415f82be0052119c2e50029089e20d801484274ac400a4207a4060052101c5c7002907ee9f3801483ef0b0c00a41eba45e00520f3c29b002907669eb8014839f49bc00a41cda3b200520e3d1df002906fe1c580148363168c00a41af8c3600520d2c6190029064e2ef8014831f182400a41778c1600520b7c7e50029053e3ef80148293188c00a41438c3e00520a0c61d002904962f28014822f0acc00b4113817a48da060c0c105060b3a04dc699054e026a05ec0930042154a03ec6bd00f902de00a85e10d164cb48de86f8814b00542f0868b0149025614a82a71f95018e00a81fb00bb07740a34055802a14cc00a8595006f051c67b4001802a0f7c3108063000200dc04e80030212116c91780a8806f0054000806303ba18841ef80d700da39ac96c4001802a00dc031859b02a2077400080570129000600a81dd0c42000404e801f07be) (ReplayFast.packedGroup 6 0x2c0f18911047d00fe01b8095007e0a0c1538fbe807f037c0388461012250341538f9b03c63d8c1498fe5000a474c23e8fe305721e4c04e8c4f03be03740a391bf169900de01b8fd3051e0a848c5919f028206040c390d121264d2c2b6812703c6244201bc037007e00148cf82792316037c490403f806e00fc8c58279043a014403891b300da054c0c191691d2a097410f8045228a445c82c81cf01ce0b2422681b714e629dc17e8864807f248443d856d21a205ec8494037806e467c01f929d0a16416201fc03f21a200dc8cf82792316024406b8003228a0154849856d27da503426390fb030645a410f91170076416402cc045020201a440c81fe80ab00fc0bd90d0807f00dc8cf827923164ccc8d893b7008e21ec02a803f212501562b6808327d900fe001914501ae0244099818922d2092c8dc911721f60a2c0158123041220dc16492b320b20c2408081e1038e0af458940378122001401b918b007e014643d90d0807f0014036818322d23a5410f825d04ae011488b914521f6046482c403780e246cc002806d02820244999887b253a1e948d890d1039e41643c9817b030606dc8499169150215b412e80db01ce078c801402790f642f200ec1c1054207ca00bc005004e00fc08b80370ef61dac09b821d002e03a41da83c1035200741428b64803b037c054814b00c6078400e403f82be05e40544037800a000c06e81170e7a00da013c0df08fa00140d5828701be0ac49ca802103fd005e00280df004e02a40a880e302be018c00b847d03c22d2c0618078804f013406e800501be000c0ec8179050a00a40b0801708fa050c29f85d5018604ec2ac88bd1152009c0408101007e15ec2e7877300e60afc08b828b09b100fe00b807b0dc20b42013c017240a035403d82d080330404101800500060aa406e830d025202640d4814d044e038c044803d0032072c5d040218042009c39582b8804f001400f8101004e037c23e8237002e47ec001803f0ce20154028877504ce11aa02ac62f0092026c077403f800a007c080802701be11f411b801723f6000c33a8221007e0904028c00501be000c17980fd190a0434638403f8f2634ac68180c300b5009e8fd80030d5a1d9c331877b0746037415c81cd039e03cc17983a1019a08ac07e81d504a9007e00280df0436000c01386650cc61dec0768041055a0ae404681cd002e1e4c695801f1a05009e00280df0006047403a91fb026e11f4003815f01420a5c013829b00a207bc09480e3006607140d1906680670a9c14a8f7a804f001409b80df08fa0086050815f015100660aa8b26800f064c0d5847c800b08d406580050032001c4f1847e800f016411a80cb000a4fb40e38076800b006400180cb00b208d400b8055000e01c40138005006a074406940058032001c00180cb00b208d400b805500e2009c00281e702d602a40108eec804f009c3bd803f0169009e01380ab0a5a0b3c2698194800f006411a80bd26b600cc37080cb000e3bb403bc03500ed00ce11a8019017a4d6c01a81e70575006606580330031007e06182ce8033000c0658019003e015401f8109034a05040f3805900fa117c06e824c80fb000c0658019003e015401f810903ce016411a844d01520324902805b02d606d203bc1e70151016e226903f0a2a44ca01fc44d007d007e00f80cb006708d4152401f803201c40f38059046a032c00f80a903b20324902807b235e0a0c8c9401f8196006400f8071016a04240d2814103ce0164001803500c6073c22f81e1008e2c6c04d80fc803f00cc00180cb046a079c02d8071003202d4084801f0d2a1dac3a880fd05e603141a68c70803f032c001823500b2079c0a081a500b600cc038801901ba02d408480bd003e037c34b8241057a01dc03e803500c6073c0f5845f03c202fc0ae843b003a453203ec1e7046a005c065814302d6030c8c94077a84e03e2019c23503ce01c405e8033284e04b4054875d018100ce317863900e201f40f38235017a037c06e80190196016c10280bb0d2e03040b5808500ee08c401940c18032079c31782350d2e18e4038807d0282037400180cb00b2069402d803500c60784226844b007e04240e781eb08be057415a843b0e2a00748bb40bb8006032c11a81e700b601c43b58063089a112c0609120810b079c11a80170196050c0b58173007a094a03ec1bd042d006600c807d0212079c02c80cb0d52037c06e81a9041a06ec0e780a880fb00640f382350196000c354807d17d5016e317847e803300640a78767042d006600c80030196021411a805b00f902160f38bea80b7032c00c810900b605dc1d181c280b7079c02c80cb01be06a410680a88033006406581e7046a005c02c8003010a042402d8263049e12bc0fa80710ee6037406f80bb019a03f4054814303b2071c06492050052030c03d8709058a055c85c40cd98e207545b840bb81be037403881a5028204240f38059046a032c00181bf038607ac031816308be1ea49258f030f82031c02680e302c20ebc10883bc810b079c0428062811f03740c84085800608d4065807d802e01c406e80df0ef639bc01380ab059e030c41240198196079c11a8017000600d402a807d003201c406f877b1cde009c05582cf0186050a00cc0030212006203ec0550006032c02c86b10cca199c41e807d0006))) (q (ReplayFast.packedGroup 6 0x2c413c8046801f077400080b300ee00340c181170161003605981dd001a003c43d401b8312009a007c00d01ba003c008c70902ee0572007c00100120774008800f00ed004e83b827920e90046000800903ba0624013800f8eee077400b400d800207740a2800d000609cc08e82d9031205b2006c01103ba000409b87770ee6051400480dd01be00c407f800f010e004c00a83030dc20cd400681d6802b037c121820702a1004e33083f70d6207ec049401183ba000409b877701da1dcc046814504fa00fc3c980090896340a007c173050a49da002c22f22c10006007800903ba037c008800503c600ec0e3928d002200040a081a500e2003c0ee80dd01be004c21d9271002a11f427080aa802b077402a401383ba037c7898011028201c40ee80dd01be4e548e9847d0efa138420883312682008c386401181be03740ee800f002600b4008817700360054056940d00124e548e9892108fa18bc1b58035006635fc1aa8299064a02742d683188067019401980b904d609bc91682e1013500d60d5863302ee13a427a83c92062152c21f8e51038500b60bb80ad281a499c23e9395124218cc016940509e900b60d593cb047a0f3c7f481f702a1004600981dd01be004200dc1dd01be1ddc0398e6e8023248423e82810512004200ac01302ee005421d816324e10056009800303ba037c23e940d124209c478981770466053c9ca81610012018c31791d3006a16b400381c3015e306401680388027077406f801b024a11f414391bf272a2484024800302f2004c00a80a10ec647ec03d816700ce058402683ab03d101260048300807b055c162401b801202a2007c0dd033206740cd820f001e05cc01e801b0092382201ec5bf0b6e002401e804b0eee0522025c1970332077406f940d00124a3400182670da500f60cb8199000a4a32007c19b032e06640ee80df281a002406e800f04ee05c4789804f04d61b4a007c19b033a0024956801b032e066411486d2801303dc03f800f00b2084c02e80dd03ba037c00481370ece00742d2804b010a00f4100808a810b021485a828f1f1502161508090809705140be857f0096062c048400981ee01fc00780590426017406e81dd01be50340048767269a0184113817d0b4a038c025803d08621952025c2a11ee100260ee80df281a03dc03f800f00b2017406e800924ce4e543be804b04020a34208404b82a2052c2028d48808301048639065216a01ac86487010aaa082a020c0e304f2418a007c1cd00960774036805d01be0c44130800f016a021404b400f801e0774036826101be033c02c805d03ba037c6a092a1004e01dc0bf804104f202c2025c0f700b20774025806c812f0544071802680971174123804a80b3017407b80dd03ba037c0e4809701760544053817708ba052400181ab01fe01b423e826100ee07f402c40a782e60e8c3fc887a812f072402e80f703ba037406f821b08ba02ec0018151006206ac0a4817702e61abc86a8407014e025c15884fe80bb0374002805d0b4902ce00280b2817703dc06e80f50e1e05ca05ac227013312f4032408581ee037406f92a1266618cc31789e30efa06c43ab404b87360d02023c22d01610106013829f02fe08b2019c085054e0a848ad400980120a840be40259f1a0a547c54009801202140be817f052a3e32003c0dd000d002601280330542421a003c0df012a001c05d940d0012474c05a403181fe010402340098012037c04a80070176012c9db80308013037c0568095000e02ec04c804b276e065c23e81b30012089c0e391bf09b64e54319903109ea06bc19480e4817750349a58373081e04f2018c031240e009205ac3b506d502ae2e4892704ca1df204cc087000f037400380ab04361dbc00380ab043602640258095276e037ca06817300121de407b934b06d602e407d809c800f001c04a40ab8132025406f81a68133025406f847d272a18cc81880ad01ba026427a817702e502660cc8172809702549db80df04e64e54319903108fa000c08e80ad00960dbc27a818f035e007e359801e812b0e8c09b4027804e0912048c2791f11022615082a7218102167d582951f59020e0bb814880ef01dc18d407d800a000c02dc05b026901ee0028003023501de13c807680f30da41b5840d0ae101de14a915080eb161c039c1ab0291016e13c82a11f3d01668ad82c703064bcc860404785a63eaa020c187031a41da01fc047007e010402ac0df1e25011e01f80471f8a0a547e7404785420a9c8cc403b828206949f6856d09e2138401d81ac807f0014166403b825624447c2403785e602740e9926d25ca2dc4343803d059500ae256847c804f0a5413c9080804b03847bd400b806e002c012829504390096005803f006e01c41418005232e00948ab8183004d0096002806d03ca092c89a910d089a4ba494e904c801700fc0158921012211f4263940d001600dc14a806b004a458c15b80510076414c02c929c804b06240c1908d21924d2c1b98047004a21ea01dc2b72226014401d913e80a3000c9a1403b81ce00ea015c037001615b402880d10a9a00fc0bd8189052a4ccc8b191a921920e8c15b825710f60974889806b058644fc1a4802b0246048441988390df6208492f813f20a60684080901280a30a54846400b807e00140a0887b01be001494e81cf00ca) (q (ReplayFast.packedGroup 5 0xb40188099001a00740bd8012801b0004008801b03ba00b4036876701be00c404c825b01ba16943b9800d008205fc088857f21190036000801100360774016806d000a1d9c3bb86ad0066029406f80310132093c00780dd0ee600241428207253a269c179801505c60032019c23b016e085a018c0110ece006c0ee802d00da093c1d086a90d5a096c00787770ee60014000800901be01844e58fe9253a033c13a82ef032e103c0528333005e1aec171809f0306003200ac17f002a068c84c402d80221ddc014c1dd0012005a00dc1dd000202140c181448023000409b802900020774011887b01ba077400080770052008c008801a805300040ee818300ed005601e8204800b07740a38004801f000c95a400da14e09e4852400583ba000400680b3000a0074007877705aa02143b3800901ba037c2d28003002a00a401a83ad08920e846668cc701864292014c02919ce33c459880c30272418a00ed0af04f242b200ac0dd001200a43bb87670ee6077406f8151002a488c034825b1fd209d41024005801e02cc006800901ba00c4016801d000a00cc037403583ba00043bb80dd0b4a4e440a280ed089201f2019c7770ece1dcc00081dd02ae056401a801503c22be4576808707422bec9c887cf01d9001600780050eee00240ee80dd0065007600787770012077406e801d0067005c2d2401d83ba037c0ab81590066001416d8b9e800b003c0ee800101661d9c00e819f001e00b43bb87670ee602cc000800903ba037c01d825b0072005c1e880cf01fe01e40358005009900ee0d4814b0afe0b5a01cc00f0eee00240ee8017001e096c3568261005a02cc0ee80dd0a0203fc40e80c7053a05a2019c157005a00c4006803302ee1dfa019c1dd01be2e7c06181e115e100b6018800f0eee1d9c3b980b3001a00040ee80dd01be0a142bd802902ae2e7c01980c304be00b41d0939101d900ce007877701660a1406e80290ece003400081dd007200cc12f403980021d9c06e8029006a04cc3bb828501be055c5cf853f0d3207742ea8559117a228c00e80530566017a01ac57f22ae05fc842403387424e4400ec57f003900c600787770ece1dcc34c80b3001a00240ee80dd01be00c4142857b0052055c17f8b9f170e2e441ab853f0186175401988bd076215643eb8b768067228c454803314ee0b0402b805e806707640fb8b67010212ec26e402980521692018c00f0eee1dcc059800d0002077401880330ee6000400481dd01be04cc0bf827b028a01e41ec8290806705dc0cc8183015a086c0e19271028a004c10c80451fd2096c03440318012023a016c25f1736021c3e78b9c8047) (ReplayFast.packedGroup 4 0x281dd01be11f4005800503ba0174000877901be06ac0a4828702ee001c0048003023e007c9ca400b800a017400087790436077406e80df00a20594950802b056e06ac27f8149050e47ec0bb800700160064010400b80da169494e8036800b0174000877b03ba002c0088005001e0032008c011000207743bc80168023002c02e80010ef6077406f83bf078606a4008814d044d004604a8151001b008c0bd802680170174000877b026d002602e80010ef6077400480010ef607743b5800b01ba15fc2d2400780ba00043bd81dd01ba230c003400981120092002c00103ba037c03683c10131000602e80110eee00a400281ab00221ddc06e800d0002020c0b9400183ba00040088777001a003c0768145000a00240438013002a088c12480a500b61124051809d0372056a00ac01100261a3c0ee80010eee001491b80748027021c0ee800100221ddc006800f01da1d9c3b980050012004c00d839d07a2005200dc08703ba00040088777001e03b43b9800500120f3c00ac1f908d5004e04381dd000200443bb800d001e03b43b38773000a06ac35686a90472004c00a82150b72052200ac0110ee60014004802f055e03c2009c2a3000a06ac06f81770876010c8188e4d005d003e0ee887a801b077400080df0036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38134 : (runProg 6 (evenMask 217) (s38134,get4 s38134 0) p38134).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [12] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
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
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h20 h35 h39 h56 h66 h76 h80 h103 h108 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u99 := (R u35 Z1765 35)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s38134 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3335,Z6974,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4405 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1509 29),(R Z5385 u20 20),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6158,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z247,Z3594,Z7251,Z247⟩,⟨Z1095,Z4782,Z1095,Z1095⟩,⟨(R Z1762 u66 66),Z5558,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u49 (R u35 Z2587 35) 49),Z6388,(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩⟩,⟨⟨Z380,Z3847,Z7567,Z380⟩,⟨Z1215,(R Z5076 u20 20),Z1215,Z1215⟩,⟨Z1975,Z5746,Z1975,Z1975⟩,⟨(R u49 Z2895 49),Z6564,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z4172,Z7746,(R u16 (R u12 Z570 12) 16)⟩,⟨Z1383,(R (R Z5254 u56 56) u120 120),Z1383,Z1383⟩,⟨(R Z2212 u44 44),Z6000,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6760,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3417,Z7054,(R u1 Z38 1)⟩,⟨(R Z960 u20 20),Z4534,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1556 29),Z5432,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u108 Z2478 108),Z6204,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z288,Z3651,Z7328,Z288⟩,⟨Z1124,Z4815,Z1124,Z1124⟩,⟨Z1837,(R (R Z5604 u56 56) u120 120),Z1837,Z1837⟩,⟨(R (R Z2652 u20 20) u60 60),Z6434,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z406,Z3878,Z7637,Z406⟩,⟨(R Z1249 u120 120),Z5127,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u39 Z2035 39),(R (R Z5812 u56 56) u120 120),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R Z2970 u60 60),Z6658,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 Z682 16),Z4226,Z7808,(R u16 Z682 16)⟩,⟨Z1410,(R (R Z5299 u56 56) u120 120),Z1410,Z1410⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6036,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3183,Z6821,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3500,Z7110,(R u35 (R u1 Z103 1) 35)⟩,⟨Z1018,Z4604,Z1018,Z1018⟩,⟨(R u93 Z1594 93),Z5476,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2515 113),Z6250,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z331,Z3716,Z7371,Z331⟩,⟨Z1146,Z4852,Z1146,Z1146⟩,⟨(R u109 Z1905 109),(R (R Z5659 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),Z6472,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z491,(R Z3988 u20 20),Z7666,Z491⟩,⟨Z1316,Z5158,Z1316,Z1316⟩,⟨(R u45 Z2095 45),Z5879,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z3018,Z6685,Z3018,Z3018⟩⟩,⟨⟨(R Z771 u80 80),(R Z4270 u20 20),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u124 Z1454 124),(R (R (R Z5336 u20 20) u56 56) u120 120),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2323 109),Z6080,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3258,Z6847,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z186,Z3547,Z7177,Z186⟩,⟨Z1034,(R Z4752 u20 20),Z1034,Z1034⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5526,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),Z6292,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3767,Z7504,(R u16 Z358 16)⟩,⟨Z1180,(R (R Z4899 u56 56) u120 120),Z1180,Z1180⟩,⟨Z1951,(R (R Z5713 u56 56) u120 120),Z1951,Z1951⟩,⟨(R Z2784 u120 120),Z6518,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z531,Z4048,Z7709,Z531⟩,⟨Z1350,(R Z5199 u20 20),Z1350,Z1350⟩,⟨(R u108 Z2166 108),Z5960,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 Z3083 124),Z6726,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z4316,(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨(R u93 Z1493 93),(R (R (R Z5359 u20 20) u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),Z6118,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3297 124),Z6880,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3352,Z6993,(R u65 Z24 65)⟩,⟨(R Z906 u20 20),(R (R Z4454 u56 56) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1529 93),(R Z5398 u20 20),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2411 109),Z6170,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z262,Z3614,Z7268,Z262⟩,⟨Z1107,(R Z4786 u20 20),Z1107,Z1107⟩,⟨(R u39 (R u35 Z1783 35) 39),Z5576,(R u39 (R u35 Z1783 35) 39),(R u39 (R u35 Z1783 35) 39)⟩,⟨(R u49 (R u35 Z2591 35) 49),Z6400,(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩⟩,⟨⟨Z386,Z3854,Z7589,Z386⟩,⟨(R (R Z1227 u20 20) u56 56),(R Z5081 u20 20),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u39 (R u35 Z1983 35) 39),(R (R Z5757 u56 56) u120 120),(R u39 (R u35 Z1983 35) 39),(R u39 (R u35 Z1983 35) 39)⟩,⟨(R u113 Z2928 113),Z6608,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z4184,Z7756,(R u16 (R u12 Z577 12) 16)⟩,⟨Z1391,Z5261,Z1391,Z1391⟩,⟨(R u108 Z2225 108),Z6012,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6769,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3458,Z7082,(R u1 Z42 1)⟩,⟨Z970,Z4546,Z970,Z970⟩,⟨(R u29 Z1566 29),Z5441,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2494 49),Z6216,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z295 u66 66),Z3675,Z7339,(R Z295 u66 66)⟩,⟨Z1132,(R (R Z4822 u56 56) u120 120),Z1132,Z1132⟩,⟨Z1857,(R (R Z5613 u56 56) u120 120),Z1857,Z1857⟩,⟨(R u124 Z2663 124),Z6442,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3882,Z7641,(R u65 Z440 65)⟩,⟨(R Z1253 u120 120),(R (R Z5134 u56 56) u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2043,Z5846,Z2043,Z2043⟩,⟨Z2979,Z6666,Z2979,Z2979⟩⟩,⟨⟨Z716,Z4236,Z7815,Z716⟩,⟨Z1414,(R Z5313 u20 20),Z1414,Z1414⟩,⟨(R u45 Z2306 45),Z6048,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3207,Z6829,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3506,Z7131,(R u65 Z117 65)⟩,⟨Z1022,(R (R Z4660 u56 56) u120 120),Z1022,Z1022⟩,⟨Z1624,(R (R Z5495 u56 56) u120 120),Z1624,Z1624⟩,⟨(R u113 Z2519 113),Z6262,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z343,Z3735,Z7375,Z343⟩,⟨Z1154,Z4857,Z1154,Z1154⟩,⟨Z1931,Z5675,Z1931,Z1931⟩,⟨Z2742,Z6480,Z2742,Z2742⟩⟩,⟨⟨(R (R Z506 u66 66) u76 76),Z3996,Z7681,(R (R Z506 u66 66) u76 76)⟩,⟨Z1327,Z5172,Z1327,Z1327⟩,⟨(R u109 Z2128 109),Z5907,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3029 124),Z6692,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z776,(R Z4276 u20 20),Z776,Z776⟩,⟨(R u29 Z1473 29),(R Z5341 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2328 109),Z6088,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3263,Z6860,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z3566,Z7183,(R (R Z191 u66 66) u76 76)⟩,⟨Z1038,Z4758,Z1038,Z1038⟩,⟨Z1723,Z5533,Z1723,Z1723⟩,⟨(R u113 Z2553 113),Z6360,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3797,Z7523,(R u16 Z362 16)⟩,⟨Z1190,Z5059,Z1190,Z1190⟩,⟨Z1957,Z5720,Z1957,Z1957⟩,⟨(R u39 Z2801 39),Z6530,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z555,(R Z4128 u20 20),Z7721,Z555⟩,⟨Z1356,Z5213,Z1356,Z1356⟩,⟨(R u108 Z2175 108),Z5968,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u124 Z3087 124),Z6740,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u16 Z793 16),Z4332,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1497 93),(R Z5368 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2361 109),Z6128,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3306,Z6889,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3366,Z7012,(R u65 Z28 65)⟩,⟨Z924,(R (R Z4498 u56 56) u120 120),Z924,Z924⟩,⟨(R u93 Z1533 93),(R (R (R Z5408 u20 20) u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2424 109),Z6182,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z269,Z3632,Z7279,Z269⟩,⟨Z1112,(R Z4790 u20 20),Z1112,Z1112⟩,⟨(R u35 Z1821 35),(R (R Z5582 u56 56) u120 120),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u113 Z2612 113),Z6410,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z395,Z3861,Z7608,Z395⟩,⟨Z1232,Z5096,Z1232,Z1232⟩,⟨(R u39 (R u35 Z1994 35) 39),(R (R Z5784 u56 56) u120 120),(R u39 (R u35 Z1994 35) 39),(R u39 (R u35 Z1994 35) 39)⟩,⟨Z2946,Z6616,Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4194,Z7761,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1396,Z5266,Z1396,Z1396⟩,⟨(R u108 Z2270 108),Z6020,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3158,Z6775,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z88,Z3465,Z7087,Z88⟩,⟨Z980,Z4556,Z980,Z980⟩,⟨(R u93 Z1580 93),(R (R Z5450 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),Z6228,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z308,Z3682,Z7348,Z308⟩,⟨Z1137,Z4829,Z1137,Z1137⟩,⟨(R u108 Z1861 108),(R (R Z5634 u56 56) u120 120),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2677 u120 120),Z6450,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z455,Z3886,Z7647,Z455⟩,⟨(R u93 Z1286 93),Z5142,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2071,(R (R Z5858 u56 56) u120 120),Z2071,Z2071⟩,⟨(R u124 Z2987 124),Z6674,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4248,Z7840,(R Z721 u80 80)⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5318 u20 20),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2313 109),Z6056,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3216,Z6835,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3533,Z7148,(R Z139 u99 99)⟩,⟨Z1026,(R (R Z4696 u56 56) u120 120),Z1026,Z1026⟩,⟨Z1637,(R (R Z5505 u56 56) u120 120),Z1637,Z1637⟩,⟨(R u49 Z2524 49),Z6274,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z350 u103 103),Z3741,Z7386,(R Z350 u103 103)⟩,⟨Z1165,(R (R Z4872 u56 56) u120 120),Z1165,Z1165⟩,⟨Z1940,(R (R Z5694 u56 56) u120 120),Z1940,Z1940⟩,⟨Z2769,Z6488,Z2769,Z2769⟩⟩,⟨⟨(R (R Z511 u66 66) u76 76),Z4012,Z7691,(R (R Z511 u66 66) u76 76)⟩,⟨Z1336,(R (R Z5183 u56 56) u120 120),Z1336,Z1336⟩,⟨Z2146,Z5935,Z2146,Z2146⟩,⟨(R u124 Z3034 124),Z6704,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u16 Z781 16),(R Z4292 u20 20),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1485 93),(R Z5347 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2332 45),Z6096,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3274,Z6870,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3574,Z7227,(R u1 Z195 1)⟩,⟨Z1042,(R Z4768 u20 20),Z1042,Z1042⟩,⟨(R Z1735 u33 33),(R (R Z5538 u56 56) u120 120),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2557 113),Z6370,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z366,Z3811,Z7542,Z366⟩,⟨Z1196,Z5064,Z1196,Z1196⟩,⟨Z1963,Z5732,Z1963,Z1963⟩,⟨Z2828,Z6546,Z2828,Z2828⟩⟩,⟨⟨(R Z560 u76 76),Z4138,Z7725,(R Z560 u76 76)⟩,⟨Z1360,(R (R Z5231 u56 56) u120 120),Z1360,Z1360⟩,⟨Z2180,Z5980,Z2180,Z2180⟩,⟨(R u124 Z3091 124),Z6748,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u16 Z797 16),(R (R Z4354 u56 56) u120 120),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u29 Z1501 29),(R Z5373 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2365 109),Z6140,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3318,Z6901,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3378,Z7029,(R u65 Z32 65)⟩,⟨(R Z934 u66 66),Z4518,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1552,(R (R (R Z5414 u20 20) u56 56) u120 120),Z1552,Z1552⟩,⟨(R u108 Z2466 108),Z6192,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z277,Z3641,Z7289,Z277⟩,⟨Z1119,Z4802,Z1119,Z1119⟩,⟨(R u35 Z1828 35),(R (R Z5594 u56 56) u120 120),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨Z2628,Z6426,Z2628,Z2628⟩⟩,⟨⟨Z402,Z3874,Z7625,Z402⟩,⟨Z1239,Z5106,Z1239,Z1239⟩,⟨Z2030,(R (R Z5803 u56 56) u120 120),Z2030,Z2030⟩,⟨Z2965,Z6624,Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4210,Z7803,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1406,(R (R Z5281 u56 56) u120 120),Z1406,Z1406⟩,⟨(R u108 Z2279 108),Z6028,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3176,Z6798,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3493,Z7093,(R u1 Z99 1)⟩,⟨Z986,(R (R Z4576 u56 56) u120 120),Z986,Z986⟩,⟨(R u93 Z1590 93),(R (R Z5460 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),Z6242,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3707,Z7357,(R u39 Z320 39)⟩,⟨Z1142,Z4844,Z1142,Z1142⟩,⟨(R Z1867 u99 99),(R (R Z5648 u56 56) u120 120),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2705,Z6456,Z2705,Z2705⟩⟩,⟨⟨(R u12 Z472 12),Z3980,Z7661,(R u12 Z472 12)⟩,⟨Z1304,Z5148,Z1304,Z1304⟩,⟨(R (R Z2080 u103 103) u120 120),Z5868,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2997,Z6681,Z2997,Z2997⟩⟩,⟨⟨Z750,(R Z4258 u20 20),Z7846,Z750⟩,⟨(R u124 Z1446 124),(R Z5329 u20 20),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2318 109),Z6064,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3234,Z6843,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3542,Z7161,(R Z164 u20 20)⟩,⟨Z1030,(R (R Z4717 u56 56) u120 120),Z1030,Z1030⟩,⟨(R Z1655 u80 80),Z5516,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2529 49),Z6282,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z354,Z3761,Z7393,Z354⟩,⟨Z1172,(R (R Z4890 u56 56) u120 120),Z1172,Z1172⟩,⟨Z1947,(R (R Z5703 u56 56) u120 120),Z1947,Z1947⟩,⟨Z2780,Z6504,Z2780,Z2780⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4033 u56 56) u120 120),Z7696,(R u12 Z522 12)⟩,⟨Z1345,(R Z5194 u20 20),Z1345,Z1345⟩,⟨(R Z2158 u44 44),Z5947,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3079 124),Z6714,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u16 Z785 16),(R (R (R Z4300 u20 20) u56 56) u120 120),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u93 Z1489 93),(R Z5354 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2337 45),Z6108,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3291 124),Z6875,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3581,Z7242,(R u65 Z227 65)⟩,⟨(R u93 Z1077 93),Z4774,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1755,Z5552,Z1755,Z1755⟩,⟨(R u49 Z2576 49),Z6380,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u16 Z370 16),Z3830,Z7552,(R u16 Z370 16)⟩,⟨Z1201,Z5071,Z1201,Z1201⟩,⟨Z1971,Z5741,Z1971,Z1971⟩,⟨(R (R Z2836 u103 103) u120 120),Z6554,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z564,Z4152,Z7742,Z564⟩,⟨Z1369,(R (R Z5243 u56 56) u120 120),Z1369,Z1369⟩,⟨(R u35 Z2203 35),Z5988,(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z6754,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4380,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1505 29),(R (R (R Z5378 u20 20) u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2385 45),Z6150,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3325,Z6951,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3337,Z6976,(R u1 Z4 1)⟩,⟨Z883,(R (R Z4406 u56 56) u120 120),Z883,Z883⟩,⟨(R u29 Z1510 29),(R (R (R Z5386 u20 20) u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6162,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z255,Z3595,Z7253,Z255⟩,⟨Z1098,Z4783,Z1098,Z1098⟩,⟨(R Z1763 u66 66),Z5567,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u49 Z2588 49),Z6390,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z382,Z3848,Z7576,Z382⟩,⟨(R Z1222 u20 20),(R Z5077 u20 20),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z1976,(R (R Z5748 u56 56) u120 120),Z1976,Z1976⟩,⟨Z2916,Z6566,Z2916,Z2916⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R (R Z4173 u56 56) u120 120),Z7747,(R u16 (R u12 Z571 12) 16)⟩,⟨Z1388,Z5256,Z1388,Z1388⟩,⟨(R u108 Z2218 108),Z6006,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6761,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3452,Z7055,(R u1 Z39 1)⟩,⟨Z967,Z4536,Z967,Z967⟩,⟨(R u29 Z1557 29),Z5434,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2485 u80 80),Z6210,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z289,Z3656,Z7332,Z289⟩,⟨Z1125,Z4816,Z1125,Z1125⟩,⟨(R Z1844 u44 44),Z5606,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6436,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z408 1),Z3879,Z7638,(R u1 Z408 1)⟩,⟨(R Z1250 u120 120),Z5129,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u39 Z2037 39),(R (R Z5813 u56 56) u120 120),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R Z2972 u60 60),Z6660,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z696,Z4228,Z7809,Z696⟩,⟨Z1411,(R (R Z5303 u56 56) u120 120),Z1411,Z1411⟩,⟨(R u45 Z2299 45),Z6038,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3195,Z6823,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3501,Z7114,(R u35 (R u1 Z104 1) 35)⟩,⟨Z1019,(R (R Z4606 u56 56) u120 120),Z1019,Z1019⟩,⟨(R u93 Z1595 93),(R (R Z5477 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2516 113),Z6252,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z332,Z3719,Z7372,Z332⟩,⟨Z1147,Z4853,Z1147,Z1147⟩,⟨(R u109 Z1906 109),Z5662,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),Z6474,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z492,Z3990,Z7673,Z492⟩,⟨Z1321,Z5159,Z1321,Z1321⟩,⟨(R u109 Z2110 109),Z5886,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3021 u60 60),Z6687,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4272 u20 20),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u124 Z1457 124),(R Z5338 u20 20),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2324 109),Z6082,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3259,Z6857,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z3550,Z7178,(R (R Z188 u66 66) u76 76)⟩,⟨Z1035,Z4754,Z1035,Z1035⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5527,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),Z6350,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z359,Z3793,Z7511,Z359⟩,⟨Z1181,(R (R Z4900 u56 56) u120 120),Z1181,Z1181⟩,⟨Z1953,Z5716,Z1953,Z1953⟩,⟨Z2785,Z6520,Z2785,Z2785⟩⟩,⟨⟨Z550,Z4122,Z7710,Z550⟩,⟨Z1353,(R Z5203 u20 20),Z1353,Z1353⟩,⟨Z2171,Z5962,Z2171,Z2171⟩,⟨(R u124 (R u108 Z3084 108) 124),Z6729,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z4318,(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨(R u93 Z1494 93),(R Z5361 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2358 109),Z6120,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3300,Z6881,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3353,Z6996,(R u65 Z25 65)⟩,⟨(R Z907 u20 20),Z4472,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1530 93),(R (R (R Z5399 u20 20) u56 56) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2412 109),Z6172,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z263,Z3615,Z7269,Z263⟩,⟨Z1108,(R Z4787 u20 20),Z1108,Z1108⟩,⟨(R u35 (R Z1789 u33 33) 35),(R (R Z5577 u56 56) u120 120),(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u113 Z2602 113),Z6402,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z389,Z3855,Z7592,Z389⟩,⟨Z1228,(R (R (R Z5084 u20 20) u56 56) u120 120),Z1228,Z1228⟩,⟨(R u39 (R u35 Z1984 35) 39),(R (R Z5770 u56 56) u120 120),(R u39 (R u35 Z1984 35) 39),(R u39 (R u35 Z1984 35) 39)⟩,⟨(R u113 Z2933 113),Z6610,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z579 12),Z4188,Z7757,(R u12 Z579 12)⟩,⟨Z1393,Z5262,Z1393,Z1393⟩,⟨Z2231,Z6014,Z2231,Z2231⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6771,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3460,Z7083,(R u1 Z43 1)⟩,⟨Z971,Z4548,Z971,Z971⟩,⟨(R u29 Z1567 29),Z5443,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2495 49),Z6218,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z296 u66 66),Z3677,Z7341,(R Z296 u66 66)⟩,⟨Z1133,Z4825,Z1133,Z1133⟩,⟨(R u108 Z1858 108),Z5616,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2664,Z6444,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z441 65),Z3883,Z7642,(R u65 Z441 65)⟩,⟨Z1254,Z5138,Z1254,Z1254⟩,⟨(R Z2056 u56 56),(R (R Z5848 u56 56) u120 120),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u124 Z2983 124),Z6668,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4238 u56 56) u120 120),Z7833,(R Z718 u80 80)⟩,⟨(R u12 Z1416 12),(R Z5314 u20 20),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2308 45),Z6050,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3208,Z6831,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3527,Z7132,(R u65 Z125 65)⟩,⟨Z1023,Z4668,Z1023,Z1023⟩,⟨(R u16 Z1625 16),(R (R Z5499 u56 56) u120 120),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2521 113),Z6264,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z347,Z3737,Z7376,Z347⟩,⟨Z1155,Z4858,Z1155,Z1155⟩,⟨Z1935,(R (R Z5676 u56 56) u120 120),Z1935,Z1935⟩,⟨Z2754,Z6482,Z2754,Z2754⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z3998,Z7684,(R (R Z507 u66 66) u76 76)⟩,⟨Z1328,(R (R Z5174 u56 56) u120 120),Z1328,Z1328⟩,⟨Z2133,Z5923,Z2133,Z2133⟩,⟨(R u124 Z3030 124),Z6694,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),(R Z4278 u20 20),(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨(R u29 Z1477 29),(R Z5342 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,Z6090,Z2329,Z2329⟩,⟨Z3264,Z6861,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z192 u76 76),Z3568,Z7203,(R Z192 u76 76)⟩,⟨Z1039,Z4759,Z1039,Z1039⟩,⟨Z1730,Z5535,Z1730,Z1730⟩,⟨(R u113 Z2554 113),Z6362,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z363,Z3799,Z7526,Z363⟩,⟨Z1192,Z5060,Z1192,Z1192⟩,⟨Z1960,(R (R Z5721 u56 56) u120 120),Z1960,Z1960⟩,⟨(R u39 Z2803 39),Z6532,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z556,Z4130,Z7722,Z556⟩,⟨Z1357,(R (R Z5218 u56 56) u120 120),Z1357,Z1357⟩,⟨(R u108 Z2176 108),Z5974,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z6742,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z4334,(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨(R u93 Z1498 93),(R (R (R Z5369 u20 20) u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2362 109),Z6130,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u124 Z3309 124),Z6893,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3372,Z7014,(R u65 Z29 65)⟩,⟨(R Z930 u66 66),(R (R Z4500 u56 56) u120 120),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u93 Z1534 93),(R Z5410 u20 20),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2435,Z6184,Z2435,Z2435⟩⟩,⟨⟨Z270,Z3633,Z7281,Z270⟩,⟨Z1114,(R Z4794 u20 20),Z1114,Z1114⟩,⟨(R u35 Z1822 35),(R (R Z5583 u56 56) u120 120),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u113 Z2614 113),Z6412,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z398,Z3866,Z7610,Z398⟩,⟨Z1233,(R (R Z5098 u56 56) u120 120),Z1233,Z1233⟩,⟨(R u39 (R u35 Z1995 35) 39),(R (R Z5785 u56 56) u120 120),(R u39 (R u35 Z1995 35) 39),(R u39 (R u35 Z1995 35) 39)⟩,⟨Z2952,Z6618,Z2952,Z2952⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4196,Z7762,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1400,Z5267,Z1400,Z1400⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6022,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3169,Z6776,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3488,Z7089,(R u1 Z89 1)⟩,⟨Z983,Z4562,Z983,Z983⟩,⟨(R u93 Z1581 93),Z5455,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),Z6232,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u39 Z309 39),Z3684,Z7349,(R u39 Z309 39)⟩,⟨Z1138,Z4833,Z1138,Z1138⟩,⟨(R u108 Z1862 108),(R (R Z5639 u56 56) u120 120),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2681,Z6451,Z2681,Z2681⟩⟩,⟨⟨Z459,Z3887,Z7648,Z459⟩,⟨(R u93 Z1287 93),Z5143,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2074,(R (R Z5859 u56 56) u120 120),Z2074,Z2074⟩,⟨(R u124 Z2988 124),Z6676,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z722,Z4252,Z7842,Z722⟩,⟨Z1440,(R Z5322 u20 20),Z1440,Z1440⟩,⟨(R u109 Z2315 109),Z6058,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3228,Z6838,Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z141,Z3534,Z7150,Z141⟩,⟨Z1027,(R (R Z4713 u56 56) u120 120),Z1027,Z1027⟩,⟨Z1650,Z5510,Z1650,Z1650⟩,⟨(R u49 Z2525 49),Z6276,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z351 u103 103),Z3756,Z7388,(R Z351 u103 103)⟩,⟨Z1167,Z4874,Z1167,Z1167⟩,⟨Z1943,Z5696,Z1943,Z1943⟩,⟨Z2770,Z6492,Z2770,Z2770⟩⟩,⟨⟨Z512,Z4016,Z7692,Z512⟩,⟨Z1341,(R (R Z5188 u56 56) u120 120),Z1341,Z1341⟩,⟨Z2154,Z5939,Z2154,Z2154⟩,⟨(R u124 Z3035 124),Z6708,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),(R Z4294 u20 20),(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨(R u93 Z1486 93),(R (R (R Z5348 u20 20) u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2333 45),Z6100,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3280,Z6872,Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z218,Z3575,Z7233,Z218⟩,⟨(R u29 Z1044 29),Z4770,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1736 u33 33),Z5540,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2558 113),Z6371,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3813,Z7543,(R u16 Z367 16)⟩,⟨Z1197,Z5067,Z1197,Z1197⟩,⟨Z1966,(R (R Z5734 u56 56) u120 120),Z1966,Z1966⟩,⟨Z2831,Z6548,Z2831,Z2831⟩⟩,⟨⟨(R Z561 u76 76),Z4146,Z7726,(R Z561 u76 76)⟩,⟨Z1362,Z5234,Z1362,Z1362⟩,⟨Z2182,Z5982,Z2182,Z2182⟩,⟨(R u124 (R u108 Z3092 108) 124),Z6750,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4356 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1502 29),(R Z5375 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2382,Z6146,Z2382,Z2382⟩,⟨Z3319,Z6905,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3382,Z7033,(R (R u65 Z34 65) u66 66)⟩,⟨Z936,Z4520,Z936,Z936⟩,⟨Z1553,(R Z5417 u20 20),Z1553,Z1553⟩,⟨(R u108 Z2467 108),Z6194,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z281,Z3642,Z7291,Z281⟩,⟨Z1120,Z4808,Z1120,Z1120⟩,⟨Z1830,Z5599,Z1830,Z1830⟩,⟨(R (R Z2649 u56 56) u60 60),Z6428,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R Z403 u80 80),Z3875,Z7629,(R Z403 u80 80)⟩,⟨Z1241,(R (R Z5111 u56 56) u120 120),Z1241,Z1241⟩,⟨(R u39 Z2031 39),(R (R Z5807 u56 56) u120 120),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R Z2967 u60 60),Z6628,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4212,Z7804,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1407,Z5283,Z1407,Z1407⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6030,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3180,Z6804,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3495,Z7094,(R u1 Z100 1)⟩,⟨Z988,Z4584,Z988,Z988⟩,⟨(R u93 Z1591 93),Z5463,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2512 113),Z6244,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z321,Z3710,Z7358,Z321⟩,⟨Z1143,(R (R Z4845 u56 56) u120 120),Z1143,Z1143⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5649 u56 56) u120 120),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2708 113),Z6462,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z475 12),Z3982,Z7662,(R u12 Z475 12)⟩,⟨Z1307,Z5152,Z1307,Z1307⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z5871 u56 56) u120 120),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2999,Z6682,Z2999,Z2999⟩⟩,⟨⟨Z767,(R Z4260 u20 20),Z7848,Z767⟩,⟨(R u124 Z1448 124),(R Z5330 u20 20),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2319 109),Z6070,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3235,Z6844,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z173,Z3543,Z7163,Z173⟩,⟨Z1031,(R (R Z4718 u56 56) u120 120),Z1031,Z1031⟩,⟨(R Z1656 u80 80),(R (R Z5517 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2530 49),Z6284,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3762,Z7394,(R u16 Z355 16)⟩,⟨Z1175,(R (R Z4894 u56 56) u120 120),Z1175,Z1175⟩,⟨Z1948,(R (R Z5704 u56 56) u120 120),Z1948,Z1948⟩,⟨(R Z2781 u120 120),Z6512,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z525,(R (R Z4034 u56 56) u120 120),Z7706,Z525⟩,⟨Z1347,(R Z5196 u20 20),Z1347,Z1347⟩,⟨(R Z2159 u44 44),Z5954,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3080 124),Z6719,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u16 Z786 16),(R Z4308 u20 20),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1490 93),(R Z5356 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2338 45),Z6113,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3293,Z6876,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3585,Z7243,(R u65 Z232 65)⟩,⟨(R u93 Z1082 93),Z4775,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1759,Z5554,Z1759,Z1759⟩,⟨(R u49 Z2577 49),Z6382,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u16 Z371 16),Z3837,Z7555,(R u16 Z371 16)⟩,⟨Z1203,Z5072,Z1203,Z1203⟩,⟨Z1972,Z5742,Z1972,Z1972⟩,⟨(R (R Z2837 u103 103) u120 120),Z6556,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z4156,Z7743,(R u16 (R u12 Z566 12) 16)⟩,⟨Z1370,Z5247,Z1370,Z1370⟩,⟨(R u35 Z2204 35),Z5990,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z6756,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4384,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1506 29),(R Z5380 u20 20),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6152,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3326,Z6954,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3339,Z6984,(R u1 Z6 1)⟩,⟨(R Z904 u20 20),(R (R Z4408 u56 56) u120 120),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1527 93),(R Z5388 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2398 45),Z6164,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z256,Z3596,Z7255,Z256⟩,⟨Z1101,(R Z4784 u20 20),Z1101,Z1101⟩,⟨(R u39 (R u35 Z1770 35) 39),(R (R Z5568 u56 56) u120 120),(R u39 (R u35 Z1770 35) 39),(R u39 (R u35 Z1770 35) 39)⟩,⟨(R u49 (R u35 Z2589 35) 49),Z6392,(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩⟩,⟨⟨Z383,Z3849,Z7577,Z383⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z5078 u20 20),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u39 (R u35 Z1978 35) 39),(R (R Z5749 u56 56) u120 120),(R u39 (R u35 Z1978 35) 39),(R u39 (R u35 Z1978 35) 39)⟩,⟨(R u113 Z2921 113),Z6568,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4174 u56 56) u120 120),Z7754,(R u12 Z573 12)⟩,⟨Z1389,Z5257,Z1389,Z1389⟩,⟨(R u108 Z2219 108),Z6008,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6766,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3455,Z7056,(R u1 Z40 1)⟩,⟨Z968,(R (R Z4538 u56 56) u120 120),Z968,Z968⟩,⟨(R u29 Z1564 29),Z5438,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),Z6212,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z293,Z3671,Z7333,Z293⟩,⟨Z1128,Z4817,Z1128,Z1128⟩,⟨(R u108 Z1855 108),Z5607,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6438,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z429,Z3880,Z7639,Z429⟩,⟨(R Z1251 u120 120),Z5131,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u39 Z2039 39),(R (R Z5839 u56 56) u120 120),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 Z2973 124),Z6662,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z714,Z4230,Z7810,Z714⟩,⟨Z1412,(R (R Z5308 u56 56) u120 120),Z1412,Z1412⟩,⟨(R u45 Z2301 45),Z6040,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3205,Z6824,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3503,Z7117,(R u65 Z115 65)⟩,⟨Z1020,(R (R Z4608 u56 56) u120 120),Z1020,Z1020⟩,⟨Z1606,Z5479,Z1606,Z1606⟩,⟨(R u113 Z2517 113),Z6254,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z334,Z3722,Z7373,Z334⟩,⟨Z1148,Z4854,Z1148,Z1148⟩,⟨(R Z1920 u103 103),(R (R Z5668 u56 56) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2731,Z6476,Z2731,Z2731⟩⟩,⟨⟨Z495,Z3992,Z7676,Z495⟩,⟨Z1322,(R (R Z5161 u56 56) u120 120),Z1322,Z1322⟩,⟨(R u109 Z2116 109),Z5890,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3023 u60 60),Z6688,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4273 u20 20),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1460 u76 76),(R Z5339 u20 20),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2325 109),Z6084,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3260,Z6858,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z3563,Z7180,(R (R Z189 u66 66) u76 76)⟩,⟨Z1036,Z4755,Z1036,Z1036⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5528 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),Z6354,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z360,Z3794,Z7514,Z360⟩,⟨Z1184,Z4903,Z1184,Z1184⟩,⟨Z1954,Z5718,Z1954,Z1954⟩,⟨(R Z2786 u120 120),Z6524,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z551,Z4124,Z7711,Z551⟩,⟨Z1354,(R (R (R Z5204 u20 20) u56 56) u120 120),Z1354,Z1354⟩,⟨(R u108 Z2173 108),Z5964,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u124 Z3085 124),Z6736,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u16 Z791 16),Z4326,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1495 93),(R Z5363 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2359 109),Z6122,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 Z3302 124),Z6883,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3357,Z7010,(R u65 Z26 65)⟩,⟨Z920,Z4476,Z920,Z920⟩,⟨(R u93 Z1531 93),(R Z5403 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2420 109),Z6178,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z267,Z3619,Z7270,Z267⟩,⟨Z1109,(R Z4788 u20 20),Z1109,Z1109⟩,⟨Z1818,Z5579,Z1818,Z1818⟩,⟨(R u113 Z2603 113),Z6404,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z391,Z3856,Z7595,Z391⟩,⟨Z1229,(R Z5086 u20 20),Z1229,Z1229⟩,⟨(R u39 (R u35 Z1989 35) 39),(R (R Z5775 u56 56) u120 120),(R u39 (R u35 Z1989 35) 39),(R u39 (R u35 Z1989 35) 39)⟩,⟨(R u113 Z2934 113),Z6612,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R Z4190 u20 20),Z7758,(R u16 (R u12 Z582 12) 16)⟩,⟨Z1394,Z5263,Z1394,Z1394⟩,⟨(R Z2241 u99 99),Z6016,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6773,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3462,Z7084,(R u1 Z44 1)⟩,⟨Z972,Z4549,Z972,Z972⟩,⟨(R u29 Z1568 29),Z5448,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6220,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩⟩,⟨⟨(R Z298 u66 66),Z3679,Z7343,(R Z298 u66 66)⟩,⟨Z1134,Z4826,Z1134,Z1134⟩,⟨(R u108 Z1859 108),Z5620,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u124 Z2669 124),Z6448,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z446 65),Z3884,Z7644,(R u65 Z446 65)⟩,⟨(R u29 Z1255 29),Z5139,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2067,(R (R Z5849 u56 56) u120 120),Z2067,Z2067⟩,⟨(R u124 Z2984 124),Z6672,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4240 u56 56) u120 120),Z7835,(R Z719 u80 80)⟩,⟨(R u12 Z1419 12),(R Z5316 u20 20),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2310 45),Z6052,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3209,Z6833,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3528,Z7135,(R u65 Z126 65)⟩,⟨Z1024,(R (R Z4693 u56 56) u120 120),Z1024,Z1024⟩,⟨(R u16 Z1626 16),Z5502,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2522,Z6270,Z2522,Z2522⟩⟩,⟨⟨(R Z348 u103 103),Z3738,Z7383,(R Z348 u103 103)⟩,⟨Z1158,(R (R Z4864 u56 56) u120 120),Z1158,Z1158⟩,⟨Z1936,Z5687,Z1936,Z1936⟩,⟨(R Z2757 u56 56),Z6484,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4008,Z7687,(R (R Z509 u66 66) u76 76)⟩,⟨Z1330,(R (R Z5179 u56 56) u120 120),Z1330,Z1330⟩,⟨Z2136,Z5930,Z2136,Z2136⟩,⟨(R u124 Z3031 124),Z6696,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u16 Z779 16),(R Z4280 u20 20),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u29 Z1483 29),(R Z5343 u20 20),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2330 45),Z6092,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3267,Z6862,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z3569,Z7204,(R (R Z193 u66 66) u76 76)⟩,⟨Z1040,Z4763,Z1040,Z1040⟩,⟨(R Z1733 u33 33),Z5536,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2555 113),Z6364,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3800,Z7540,(R u16 Z364 16)⟩,⟨Z1193,Z5061,Z1193,Z1193⟩,⟨Z1961,Z5723,Z1961,Z1961⟩,⟨Z2805,Z6538,Z2805,Z2805⟩⟩,⟨⟨Z557,Z4132,Z7723,Z557⟩,⟨Z1358,Z5223,Z1358,Z1358⟩,⟨(R u108 Z2177 108),Z5976,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 Z3089 124),Z6743,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z4336,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨(R u93 Z1499 93),(R Z5371 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2363 109),Z6132,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3314 u120 120),Z6896,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3373,Z7022,(R u65 Z30 65)⟩,⟨(R Z932 u66 66),Z4514,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u93 Z1535 93),(R Z5411 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u16 Z2455 16),Z6186,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z275,Z3635,Z7285,Z275⟩,⟨Z1117,(R (R (R Z4795 u20 20) u56 56) u120 120),Z1117,Z1117⟩,⟨(R u35 Z1824 35),Z5587,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u113 Z2616 113),Z6418,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3868,Z7618,(R Z400 u80 80)⟩,⟨Z1235,Z5100,Z1235,Z1235⟩,⟨(R u39 (R u35 Z1996 35) 39),Z5788,(R u39 (R u35 Z1996 35) 39),(R u39 (R u35 Z1996 35) 39)⟩,⟨Z2953,Z6620,Z2953,Z2953⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4200,Z7765,(R u45 (R u29 Z637 29) 45)⟩,⟨Z1402,(R (R Z5273 u56 56) u120 120),Z1402,Z1402⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6024,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3170,Z6777,Z3170,Z3170⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3489,Z7091,(R u1 Z91 1)⟩,⟨Z984,Z4568,Z984,Z984⟩,⟨(R u93 Z1582 93),Z5458,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2509 113),Z6238,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3688,Z7354,(R u39 Z310 39)⟩,⟨Z1139,(R (R Z4834 u56 56) u120 120),Z1139,Z1139⟩,⟨Z1863,(R (R Z5643 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u49 Z2682 49),Z6452,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z466,Z3889,Z7650,Z466⟩,⟨(R u93 Z1292 93),(R (R Z5144 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z5864 u56 56) u120 120),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2990,Z6678,Z2990,Z2990⟩⟩,⟨⟨Z724,(R Z4254 u20 20),Z7844,Z724⟩,⟨(R u124 Z1443 124),(R (R (R Z5323 u20 20) u56 56) u120 120),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2316 109),Z6060,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3229,Z6840,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3536,Z7151,(R u12 Z156 12)⟩,⟨Z1028,(R (R Z4714 u56 56) u120 120),Z1028,Z1028⟩,⟨(R Z1653 u80 80),Z5511,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2526 49),Z6278,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3758,Z7390,(R Z352 u103 103)⟩,⟨Z1169,Z4884,Z1169,Z1169⟩,⟨Z1945,(R (R Z5698 u56 56) u120 120),Z1945,Z1945⟩,⟨Z2778,Z6494,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z518 12),Z4030,Z7693,(R u12 Z518 12)⟩,⟨Z1343,(R (R Z5189 u56 56) u120 120),Z1343,Z1343⟩,⟨Z2156,Z5942,Z2156,Z2156⟩,⟨Z3038,Z6712,Z3038,Z3038⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),(R (R (R Z4297 u20 20) u56 56) u120 120),(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨(R u93 Z1487 93),(R Z5352 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2334 45),Z6104,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3289 u56 56) u60 60),Z6873,(R (R Z3289 u56 56) u60 60),(R (R Z3289 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3577,Z7238,(R u65 Z221 65)⟩,⟨(R u93 Z1070 93),Z4771,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1749,Z5541,Z1749,Z1749⟩,⟨Z2574,Z6372,Z2574,Z2574⟩⟩,⟨⟨(R u16 Z368 16),Z3816,Z7544,(R u16 Z368 16)⟩,⟨Z1198,Z5068,Z1198,Z1198⟩,⟨Z1968,Z5737,Z1968,Z1968⟩,⟨(R (R Z2834 u103 103) u120 120),Z6550,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R Z562 u76 76),Z4148,Z7727,(R Z562 u76 76)⟩,⟨Z1365,Z5235,Z1365,Z1365⟩,⟨Z2187,Z5984,Z2187,Z2187⟩,⟨(R u124 (R u108 Z3094 108) 124),Z6752,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4374,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1503 29),(R Z5376 u20 20),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2383 45),Z6148,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3320,Z6909,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3385,Z7037,(R u1 Z36 1)⟩,⟨(R Z957 u20 20),Z4528,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1554 29),Z5426,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u108 Z2472 108),Z6196,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z282,Z3644,Z7312,Z282⟩,⟨Z1121,(R (R Z4809 u56 56) u120 120),Z1121,Z1121⟩,⟨Z1831,Z5601,Z1831,Z1831⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6430,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R Z404 u80 80),Z3876,Z7633,(R Z404 u80 80)⟩,⟨Z1244,Z5116,Z1244,Z1244⟩,⟨(R u39 Z2032 39),Z5809,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2968 u60 60),Z6654,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4218,Z7805,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1408,Z5284,Z1408,Z1408⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6032,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3181,Z6818,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3496,Z7106,(R u35 (R u1 Z101 1) 35)⟩,⟨Z1016,Z4588,Z1016,Z1016⟩,⟨(R u93 Z1592 93),Z5464,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2513 113),Z6246,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z328,Z3712,Z7360,Z328⟩,⟨Z1144,Z4849,Z1144,Z1144⟩,⟨(R u45 Z1880 45),Z5654,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2713 113),Z6464,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z478,Z3984,Z7663,Z478⟩,⟨Z1309,(R (R Z5153 u56 56) u120 120),Z1309,Z1309⟩,⟨(R Z2082 u120 120),Z5874,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3011,Z6683,Z3011,Z3011⟩⟩,⟨⟨Z768,(R Z4265 u20 20),Z768,Z768⟩,⟨Z1450,(R Z5334 u20 20),Z1450,Z1450⟩,⟨(R u109 Z2320 109),Z6072,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3237,Z6845,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z174,Z3545,Z7165,Z174⟩,⟨Z1032,(R (R Z4720 u56 56) u120 120),Z1032,Z1032⟩,⟨(R Z1657 u80 80),Z5521,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2531 49),Z6286,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z356,Z3763,Z7493,Z356⟩,⟨Z1177,Z4896,Z1177,Z1177⟩,⟨Z1949,Z5711,Z1949,Z1949⟩,⟨(R Z2782 u120 120),Z6514,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z528,(R (R Z4036 u56 56) u120 120),Z7707,Z528⟩,⟨Z1348,(R Z5197 u20 20),Z1348,Z1348⟩,⟨(R u108 Z2164 108),Z5956,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6720,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4312 u20 20),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1491 93),(R Z5357 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2339 45),Z6114,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3294,Z6877,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3589,Z7244,(R u65 Z233 65)⟩,⟨(R u93 Z1083 93),Z4779,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1760 u66 66),(R (R Z5555 u56 56) u120 120),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u49 (R u35 Z2578 35) 49),Z6384,(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩⟩,⟨⟨Z372,Z3842,Z7559,Z372⟩,⟨Z1204,(R Z5074 u20 20),Z1204,Z1204⟩,⟨Z1973,(R (R Z5743 u56 56) u120 120),Z1973,Z1973⟩,⟨(R (R Z2838 u103 103) u120 120),Z6560,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u12 Z567 12),Z4168,Z7744,(R u12 Z567 12)⟩,⟨Z1375,Z5248,Z1375,Z1375⟩,⟨(R u35 Z2206 35),Z5992,(R u35 Z2206 35),(R u35 Z2206 35)⟩,⟨(R u124 Z3100 124),Z6758,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4388,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1507 29),(R Z5381 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2394 45),Z6154,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3328,Z6963,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3351,Z6987,(R (R u1 Z18 1) u33 33)⟩,⟨(R Z905 u20 20),Z4422,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1528 93),(R Z5389 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2409 109),Z6168,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z261,Z3613,Z7266,Z261⟩,⟨Z1102,(R Z4785 u20 20),Z1102,Z1102⟩,⟨(R u39 (R u35 Z1772 35) 39),(R (R Z5573 u56 56) u120 120),(R u39 (R u35 Z1772 35) 39),(R u39 (R u35 Z1772 35) 39)⟩,⟨(R u49 Z2590 49),Z6396,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z385,Z3850,Z7583,Z385⟩,⟨(R (R Z1226 u20 20) u56 56),(R Z5079 u20 20),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R u39 (R u35 Z1982 35) 39),Z5752,(R u39 (R u35 Z1982 35) 39),(R u39 (R u35 Z1982 35) 39)⟩,⟨(R u113 Z2927 113),Z6606,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(R (R Z4176 u56 56) u120 120),Z7755,(R u16 (R u12 Z576 12) 16)⟩,⟨Z1390,Z5259,Z1390,Z1390⟩,⟨(R u108 Z2222 108),Z6010,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6768,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3456,Z7064,(R u1 Z41 1)⟩,⟨Z969,(R (R Z4540 u56 56) u120 120),Z969,Z969⟩,⟨(R u29 Z1565 29),(R (R Z5439 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2492 49),Z6214,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z294 u66 66),Z3672,Z7335,(R Z294 u66 66)⟩,⟨Z1131,Z4821,Z1131,Z1131⟩,⟨Z1856,Z5612,Z1856,Z1856⟩,⟨(R u124 Z2662 124),Z6440,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3881,Z7640,(R u65 Z434 65)⟩,⟨(R Z1252 u120 120),Z5132,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2041,(R (R Z5843 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u124 Z2976 124),Z6664,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z715,Z4234,Z7811,Z715⟩,⟨Z1413,(R (R Z5309 u56 56) u120 120),Z1413,Z1413⟩,⟨(R u45 Z2305 45),Z6046,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3206,Z6828,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3505,Z7123,(R u65 Z116 65)⟩,⟨Z1021,Z4650,Z1021,Z1021⟩,⟨(R u16 Z1623 16),Z5489,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2518 113),Z6256,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z340,Z3733,Z7374,Z340⟩,⟨Z1149,(R (R Z4855 u56 56) u120 120),Z1149,Z1149⟩,⟨Z1924,Z5674,Z1924,Z1924⟩,⟨Z2734,Z6478,Z2734,Z2734⟩⟩,⟨⟨Z504,Z3994,Z7680,Z504⟩,⟨Z1323,Z5164,Z1323,Z1323⟩,⟨(R u109 Z2122 109),Z5899,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3026 124),Z6690,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4274 u20 20),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1470 29),(R Z5340 u20 20),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2326 109),Z6086,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3261,Z6859,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3564,Z7182,(R Z190 u66 66)⟩,⟨Z1037,Z4757,Z1037,Z1037⟩,⟨Z1712,Z5532,Z1712,Z1712⟩,⟨(R u113 Z2552 113),Z6356,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3795,Z7517,(R u16 Z361 16)⟩,⟨Z1187,(R Z5057 u20 20),Z1187,Z1187⟩,⟨Z1956,Z5719,Z1956,Z1956⟩,⟨Z2787,Z6528,Z2787,Z2787⟩⟩,⟨⟨Z554,(R Z4126 u20 20),Z7718,Z554⟩,⟨Z1355,Z5211,Z1355,Z1355⟩,⟨(R u108 Z2174 108),Z5966,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6738,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R u16 Z792 16),Z4328,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1496 93),(R Z5364 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2360 109),Z6124,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3303 124),Z6887,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3359,Z7011,(R u65 Z27 65)⟩,⟨Z922,Z4492,Z922,Z922⟩,⟨(R u93 Z1532 93),(R (R (R Z5404 u20 20) u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2421 109),Z6180,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z268,Z3620,Z7278,Z268⟩,⟨Z1111,(R Z4789 u20 20),Z1111,Z1111⟩,⟨(R u35 Z1819 35),Z5580,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u113 Z2605 113),Z6408,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z392,Z3857,Z7607,Z392⟩,⟨Z1230,Z5091,Z1230,Z1230⟩,⟨(R u39 (R u35 Z1990 35) 39),(R (R Z5779 u56 56) u120 120),(R u39 (R u35 Z1990 35) 39),(R u39 (R u35 Z1990 35) 39)⟩,⟨Z2942,Z6614,Z2942,Z2942⟩⟩,⟨⟨Z618,(R Z4192 u20 20),Z7759,Z618⟩,⟨Z1395,(R (R Z5264 u56 56) u120 120),Z1395,Z1395⟩,⟨(R u108 Z2269 108),Z6018,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6774,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3464,Z7085,(R u1 Z45 1)⟩,⟨Z979,Z4552,Z979,Z979⟩,⟨(R u29 Z1569 29),Z5449,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2506 113),Z6224,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z300,Z3680,Z7345,Z300⟩,⟨Z1135,Z4827,Z1135,Z1135⟩,⟨Z1860,(R (R Z5621 u56 56) u120 120),Z1860,Z1860⟩,⟨(R u124 Z2674 124),Z6449,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u65 Z447 65),Z3885,Z7646,(R u65 Z447 65)⟩,⟨(R u93 Z1281 93),Z5141,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2069,(R (R Z5853 u56 56) u120 120),Z2069,Z2069⟩,⟨(R u124 Z2985 124),Z6673,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4246,Z7836,(R Z720 u80 80)⟩,⟨(R u12 Z1425 12),(R Z5317 u20 20),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2312 45),Z6054,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3211,Z6834,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3531,Z7147,(R u65 Z128 65)⟩,⟨Z1025,(R (R Z4694 u56 56) u120 120),Z1025,Z1025⟩,⟨Z1628,(R (R Z5504 u56 56) u120 120),Z1628,Z1628⟩,⟨(R u49 Z2523 49),Z6272,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3739,Z7384,(R Z349 u103 103)⟩,⟨Z1160,Z4869,Z1160,Z1160⟩,⟨Z1937,(R (R Z5689 u56 56) u120 120),Z1937,Z1937⟩,⟨Z2768,Z6486,Z2768,Z2768⟩⟩,⟨⟨(R Z510 u66 66),Z4010,Z7689,(R Z510 u66 66)⟩,⟨Z1335,Z5181,Z1335,Z1335⟩,⟨Z2145,Z5934,Z2145,Z2145⟩,⟨(R u124 Z3032 124),Z6700,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u16 Z780 16),(R Z4288 u20 20),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1484 93),(R Z5345 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),Z6094,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3268,Z6869,Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z194,Z3572,Z7207,Z194⟩,⟨Z1041,(R (R Z4764 u56 56) u120 120),Z1041,Z1041⟩,⟨(R Z1734 u33 33),Z5537,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2556 113),Z6369,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z365,Z3806,Z7541,Z365⟩,⟨Z1195,Z5062,Z1195,Z1195⟩,⟨Z1962,Z5724,Z1962,Z1962⟩,⟨(R u39 Z2807 39),Z6540,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z559 u76 76),Z4136,Z7724,(R Z559 u76 76)⟩,⟨Z1359,Z5226,Z1359,Z1359⟩,⟨(R u108 Z2178 108),Z5978,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z6747,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(R (R Z4353 u56 56) u120 120),(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨Z1500,(R Z5372 u20 20),Z1500,Z1500⟩,⟨(R u109 Z2364 109),Z6138,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3317,Z6897,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3375,Z7027,(R u65 Z31 65)⟩,⟨(R Z933 u66 66),Z4516,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u93 Z1536 93),(R (R (R Z5413 u20 20) u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2456 u44 44),Z6188,(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨Z276,Z3639,Z7286,Z276⟩,⟨Z1118,Z4799,Z1118,Z1118⟩,⟨(R u35 Z1825 35),Z5592,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R Z2626 u99 99),Z6420,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R Z401 u80 80),Z3873,Z7621,(R Z401 u80 80)⟩,⟨Z1238,Z5104,Z1238,Z1238⟩,⟨(R u39 Z2001 39),(R (R Z5798 u56 56) u120 120),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2956,Z6622,Z2956,Z2956⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4206,Z7768,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1403,Z5279,Z1403,Z1403⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6026,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3175,Z6778,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3491,Z7092,(R u35 (R u1 Z92 1) 35)⟩,⟨Z985,(R (R Z4573 u56 56) u120 120),Z985,Z985⟩,⟨(R u93 Z1583 93),Z5459,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2510 113),Z6240,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u39 Z316 39),Z3691,Z7356,(R u39 Z316 39)⟩,⟨Z1140,Z4838,Z1140,Z1140⟩,⟨(R u108 Z1864 108),Z5646,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u49 Z2693 49),Z6454,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u12 Z471 12),Z3978,Z7651,(R u12 Z471 12)⟩,⟨(R u93 Z1293 93),Z5146,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z5865 u56 56) u120 120),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z2991,Z6680,Z2991,Z2991⟩⟩,⟨⟨(R u16 Z729 16),(R Z4256 u20 20),Z7845,(R u16 Z729 16)⟩,⟨Z1444,(R Z5328 u20 20),Z1444,Z1444⟩,⟨(R u109 Z2317 109),Z6062,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3233,Z6842,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3540,Z7158,(R u12 Z159 12)⟩,⟨Z1029,(R (R Z4716 u56 56) u120 120),Z1029,Z1029⟩,⟨Z1654,Z5512,Z1654,Z1654⟩,⟨(R u49 Z2528 49),Z6280,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z353,Z3759,Z7391,Z353⟩,⟨Z1170,(R (R Z4885 u56 56) u120 120),Z1170,Z1170⟩,⟨Z1946,Z5701,Z1946,Z1946⟩,⟨Z2779,Z6496,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z519 12),Z4032,Z7695,(R u12 Z519 12)⟩,⟨Z1344,(R Z5193 u20 20),Z1344,Z1344⟩,⟨(R Z2157 u44 44),Z5946,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3051,Z6713,Z3051,Z3051⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),(R (R (R Z4298 u20 20) u56 56) u120 120),(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨(R u93 Z1488 93),(R Z5353 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2335 45),Z6106,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3290 u56 56) u60 60),Z6874,(R (R Z3290 u56 56) u60 60),(R (R Z3290 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3578,Z7240,(R u65 Z226 65)⟩,⟨(R u93 Z1076 93),Z4773,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1750,(R (R Z5547 u56 56) u120 120),Z1750,Z1750⟩,⟨Z2575,Z6378,Z2575,Z2575⟩⟩,⟨⟨Z369,Z3823,Z7545,Z369⟩,⟨Z1199,(R (R Z5069 u56 56) u120 120),Z1199,Z1199⟩,⟨Z1969,(R (R Z5739 u56 56) u120 120),Z1969,Z1969⟩,⟨(R Z2835 u120 120),Z6552,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z563 u76 76),Z4150,Z7728,(R Z563 u76 76)⟩,⟨Z1368,Z5236,Z1368,Z1368⟩,⟨Z2189,Z5986,Z2189,Z2189⟩,⟨(R u124 (R u108 Z3095 108) 124),Z6753,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4378,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1504 29),(R Z5377 u20 20),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6149,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3324,Z6948,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3410,Z7039,(R u1 Z37 1)⟩,⟨(R Z959 u20 20),Z4532,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1555 29),(R (R Z5427 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u108 Z2473 108),Z6202,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z287,Z3649,Z7320,Z287⟩,⟨Z1122,Z4812,Z1122,Z1122⟩,⟨Z1834,Z5602,Z1834,Z1834⟩,⟨(R (R Z2651 u20 20) u56 56),Z6432,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R Z405 u80 80),Z3877,Z7635,(R Z405 u80 80)⟩,⟨Z1248,(R (R Z5123 u56 56) u120 120),Z1248,Z1248⟩,⟨(R u39 Z2034 39),Z5810,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R Z2969 u60 60),Z6656,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z671,Z4220,Z7806,Z671⟩,⟨Z1409,(R (R Z5294 u56 56) u120 120),Z1409,Z1409⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6034,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3182,Z6819,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3498,Z7108,(R u1 Z102 1)⟩,⟨Z1017,Z4598,Z1017,Z1017⟩,⟨(R u93 Z1593 93),(R (R Z5469 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2514 113),Z6248,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z329,Z3713,Z7361,Z329⟩,⟨Z1145,Z4850,Z1145,Z1145⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5657,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2714 113),Z6470,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z484,(R Z3986 u20 20),Z7665,Z484⟩,⟨Z1311,Z5156,Z1311,Z1311⟩,⟨(R u45 Z2084 45),Z5875,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3015,Z6684,Z3015,Z3015⟩⟩,⟨⟨Z769,(R Z4268 u20 20),Z769,Z769⟩,⟨(R u124 Z1452 124),(R Z5335 u20 20),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2321 109),Z6078,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3242,Z6846,Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z177,Z3546,Z7169,Z177⟩,⟨Z1033,Z4751,Z1033,Z1033⟩,⟨(R Z1658 u80 80),Z5523,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2532 49),Z6288,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z357,Z3765,Z7501,Z357⟩,⟨Z1179,Z4897,Z1179,Z1179⟩,⟨Z1950,Z5712,Z1950,Z1950⟩,⟨(R Z2783 u120 120),Z6516,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z530,Z4042,Z7708,Z530⟩,⟨Z1349,(R Z5198 u20 20),Z1349,Z1349⟩,⟨(R u108 Z2165 108),Z5958,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u124 Z3082 124),Z6723,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),Z4314,(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,⟨(R u93 Z1492 93),(R Z5358 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2356 109),Z6115,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3296 124),Z6878,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨Z244,Z3591,Z7249,Z244⟩,⟨Z1091,(R (R Z4780 u56 56) u120 120),Z1091,Z1091⟩,⟨(R Z1761 u66 66),Z5557,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u49 Z2579 49),Z6386,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u16 Z373 16),Z3843,Z7563,(R u16 Z373 16)⟩,⟨Z1209,(R Z5075 u20 20),Z1209,Z1209⟩,⟨Z1974,Z5745,Z1974,Z1974⟩,⟨(R Z2839 u103 103),Z6562,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u12 Z568 12),Z4170,Z7745,(R u12 Z568 12)⟩,⟨Z1380,Z5249,Z1380,Z1380⟩,⟨(R u35 Z2209 35),Z5998,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3105,Z6759,Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4404,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1508 29),(R Z5383 u20 20),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2395 45),Z6156,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3333,Z6971,Z3333,Z3333⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38134 ok38134)
