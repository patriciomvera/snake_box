import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s33012 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457353) (lf 57349) (lf 57349)) (node (lf 130304812884133) (lf 1144052852273938499) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259970569) (lf 9298077857433082495048) (lf 57729259970569) (lf 57729259970569)) (node (lf 9298240007368015970476) (lf 666607517010395144) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11476787339) (lf 3424633) (lf 11476787339) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 9297942734051098345516) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430150867) (lf 1130537656016338952) (lf 14430150867) (lf 14430150867)) (node (lf 112434528969722038816768052) (lf 96766418878476) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5838921751) (lf 810743601377476654) (lf 5838921751) (lf 5838921751)) (node (lf 12416639157) (lf 9150449847353957941294) (lf 12416639157) (lf 12416639157)) (node (lf 6241755165) (lf 16845537300) (lf 6241755165) (lf 6241755165)) (node (lf 16712130805) (lf 7305739396888977145876) (lf 16712130805) (lf 16712130805))) (node (node (lf 10847144912192639614982) (lf 1135012670153392192) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 516143) (lf 9372062981116543303732) (lf 516143) (lf 516143)) (node (lf 9076870068535266164902) (lf 1130534360702631992) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391773) (lf 882802289357127728) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3473749) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318524510375) (lf 8855220867485170778140) (lf 97318524510375) (lf 97318524510375)) (node (lf 15638012041) (lf 7896161338824648720460) (lf 15638012041) (lf 15638012041)) (node (lf 140203773485231) (lf 7305739390291907379208) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112711552835717) (lf 3441023) (lf 112711552835717) (lf 112711552835717)) (node (lf 103916265447589) (lf 7379562415175108132908) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308438262509764628) (lf 1130512367516958732) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9298276040563618513076) (lf 828744804338171926) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 153935386165268) (lf 819754099167117364) (lf 153935386165268) (lf 153935386165268)) (node (lf 417835) (lf 8855392014166615818286) (lf 417835) (lf 417835)) (node (lf 1990891) (lf 1130537656955863062) (lf 1990891) (lf 1990891)) (node (lf 2072701) (lf 134150351650836) (lf 2072701) (lf 2072701))) (node (node (lf 11879637129) (lf 1135017065582231619) (lf 11879637129) (lf 11879637129)) (node (lf 1441187619047669808) (lf 8855355989767643299894) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 132506789388489) (lf 108862053679174) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162407) (lf 1044936275599687736) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074117765) (lf 3162467) (lf 11074117765) (lf 11074117765)) (node (lf 35737416622125) (lf 7896071240443822080028) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344237589254090412032012) (lf 9150666041026793046100) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129454063665) (lf 127552476479496) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436219405) (lf 918823944650850332) (lf 5436219405) (lf 5436219405)) (node (lf 65424767508519) (lf 8855355984270085161004) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134471) (lf 138000521609264) (lf 14430134471) (lf 14430134471)) (node (lf 136905775538391) (lf 101164599869496) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 2342934) (lf 1135006073083625524) (lf 2342934) (lf 2342934)) (node (lf 9224227824150015983770) (lf 8855256909476329340980) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6778560549) (lf 891803996086911014) (lf 6778560549) (lf 6778560549)) (node (lf 140204511772910) (lf 882787995705966614) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 1044936280432230564) (lf 1144026466477916236) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1728707) (lf 7527172407557188288576) (lf 1728707) (lf 1728707)) (node (lf 15772246187) (lf 2056272) (lf 15772246187) (lf 15772246187)) (node (lf 3424565) (lf 13153992772) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208351879) (lf 3375473) (lf 11208351879) (lf 11208351879)) (node (lf 132504104607919) (lf 9150539909450900865052) (lf 132504104607919) (lf 132504104607919)) (node (lf 1504262754050588742) (lf 698134917183275016) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 16443662547) (lf 6789068428839538032652) (lf 16443662547) (lf 16443662547))) (node (node (lf 3557007381) (lf 810742501865848876) (lf 3557007381) (lf 3557007381)) (node (lf 9076653869361651925142) (lf 9372062976718496792620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2040009) (lf 698140415546802196) (lf 2040009) (lf 2040009)) (node (lf 9372063017957968363702) (lf 15838855276) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10773348927598900822020) (lf 1144014371850010678) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16980123837) (lf 7822338320538517733428) (lf 16980123837) (lf 16980123837)) (node (lf 7047274535) (lf 96767425773616) (lf 7047274535) (lf 7047274535)) (node (lf 3391755) (lf 11006509092) (lf 3391755) (lf 3391755))) (node (node (lf 26941055082509) (lf 1135024762163740739) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821732469624815622) (lf 9298113881832055013440) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104127639757) (lf 16846340214) (lf 139104127639757) (lf 139104127639757)) (node (lf 3506497) (lf 15570108496) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486564) (lf 6715389547731715719196) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12101532526851584983048) (lf 9298113886230101524552) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 62129856929839) (lf 7231799291609604079624) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 64325255864341) (lf 7527082324569524437036) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309182611) (lf 85221681758220) (lf 16309182611) (lf 16309182611)) (node (lf 139104664576181) (lf 101164465455116) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118209782145159) (lf 900827139535339566) (lf 118209782145159) (lf 118209782145159)) (node (lf 16711622839) (lf 7822320302841473335342) (lf 16711622839) (lf 16711622839)) (node (lf 942183) (lf 1130500273559961622) (lf 942183) (lf 942183)) (node (lf 16712114409) (lf 7305793440084505690132) (lf 16712114409) (lf 16712114409))) (node (node (lf 15503581351) (lf 1144019866924638272) (lf 15503581351) (lf 15503581351)) (node (lf 12953575599) (lf 7896071254737473241142) (lf 12953575599) (lf 12953575599)) (node (lf 66528037642313) (lf 16845832248) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522845) (lf 11811815472) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3408215) (lf 2483101701) (lf 2483101701)) (node (lf 131403384971407) (lf 7527082315773431414812) (lf 131403384971407) (lf 131403384971407)) (node (lf 7181279307) (lf 8855401037858544992332) (lf 7181279307) (lf 7181279307)) (node (lf 1080995317913796782) (lf 7305793433487435923464) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 918828891447050372) (lf 774708756574732316) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915996881045) (lf 9150449846254446313516) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112149942421) (lf 1130534357749841932) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298276040562678857908) (lf 11007016996) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1269907) (lf 900827139937992756) (lf 1269907) (lf 1269907)) (node (lf 1548459) (lf 9298122879135705120814) (lf 1548459) (lf 1548459)) (node (lf 1990819) (lf 16845553686) (lf 1990819) (lf 1990819)) (node (lf 14020088513050138345532) (lf 91269531746326) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 15637733513) (lf 954875282128011340) (lf 15637733513) (lf 15637733513)) (node (lf 12953559225) (lf 8855392018564662329398) (lf 12953559225) (lf 12953559225)) (node (lf 136905372803273) (lf 1130534361642156102) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326247) (lf 127555697705016) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 3309923) (lf 13221798021) (lf 13221798021)) (node (lf 62126769446959) (lf 7822320292945868685340) (lf 62126769446959) (lf 62126769446959)) (node (lf 100344827939109294114897932) (lf 9372081013107238862932) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507192107241) (lf 738668413609869324) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 149538950479884) (lf 954848888547205148) (lf 149538950479884) (lf 149538950479884)) (node (lf 93696104730989123407855638) (lf 7896161321232462676012) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430036119) (lf 108862054187078) (lf 14430036119) (lf 14430036119)) (node (lf 140204444672183) (lf 12349194296) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1581213) (lf 864791194952532022) (lf 1581213) (lf 1581213)) (node (lf 4362575901) (lf 7896071253637961613364) (lf 4362575901) (lf 4362575901)) (node (lf 15638241445) (lf 1130531060959739942) (lf 15638241445) (lf 15638241445)) (node (lf 3187075) (lf 8560181045397803286550) (lf 3187075) (lf 3187075))) (node (node (lf 1044936280432214152) (lf 1117009266760155220) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 97926681115941660810297348) (lf 9150485886046581620800) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68726792478765) (lf 15570526312) (lf 68726792478765) (lf 68726792478765)) (node (lf 3424567) (lf 135253084520516) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 16174817457) (lf 9298122869240100470812) (lf 16174817457) (lf 16174817457)) (node (lf 183625824469062) (lf 1130485978969063432) (lf 183625824469062) (lf 183625824469062)) (node (lf 16309182643) (lf 8559955859918876213260) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516339626131) (lf 900814488306475052) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515577) (lf 8855247898978539700270) (lf 1515577) (lf 1515577)) (node (lf 680011) (lf 1130494775867523092) (lf 680011) (lf 680011)) (node (lf 9372058511608756486326) (lf 7231799298206673846292) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 15369347237) (lf 900827140743299136) (lf 15369347237) (lf 15369347237)) (node (lf 12684992669) (lf 9371864822732938641460) (lf 12684992669) (lf 12684992669)) (node (lf 7986798631) (lf 1130533260654116912) (lf 7986798631) (lf 7986798631)) (node (lf 3440913) (lf 96768163708966) (lf 3440913) (lf 3440913))) (node (node (lf 90671650296583557193433100) (lf 1117024657037197347) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1035937878814244998) (lf 9298122889031309770816) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132507057823949) (lf 76974940848136) (lf 132507057823949) (lf 132507057823949)) (node (lf 3195205) (lf 16509747280) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3539277) (lf 1204359) (lf 1204359)) (node (lf 8707709976289488437388) (lf 7822194192156302082076) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595147973) (lf 9298122893429356281928) (lf 128106595147973) (lf 128106595147973)) (node (lf 8523735147) (lf 82472499068936) (lf 8523735147) (lf 8523735147))) (node (node (lf 5167620109) (lf 3416479) (lf 5167620109) (lf 5167620109)) (node (lf 93091568025198314593337380) (lf 9297969755648862617644) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 46734814781461) (lf 1130485979237498892) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028021) (lf 1098955282677628940) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 963870385950048390) (lf 963865983540813870) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16711688377) (lf 9298059828740921819182) (lf 16711688377) (lf 16711688377)) (node (lf 1925349) (lf 891797948437413910) (lf 1925349) (lf 1925349)) (node (lf 2056315) (lf 107762072190996) (lf 2056315) (lf 2056315))) (node (node (lf 100617059360903) (lf 954873077803057219) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114325167) (lf 9371810780636921724982) (lf 17114325167) (lf 17114325167)) (node (lf 13282196226605860044872) (lf 138001863278660) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3473695) (lf 134152230699056) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483200005) (lf 3539287) (lf 2483200005) (lf 2483200005)) (node (lf 131404458745999) (lf 9150395794262824747036) (lf 131404458745999) (lf 131404458745999)) (node (lf 1053954476615417994) (lf 9150666036628746534988) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1974385) (lf 891787498379329544) (lf 1974385) (lf 1974385))) (node (node (lf 95667109314694) (lf 783712101566103580) (lf 95667109314694) (lf 95667109314694)) (node (lf 9002857885867424759972) (lf 7822320301741961707564) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 16845471756) (lf 134704470204565) (lf 134704470204565)) (node (lf 69827109511271) (lf 11141234726) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1279072873654419468) (lf 954870335466537012) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1564843) (lf 9372026949020989390894) (lf 1564843) (lf 1564843)) (node (lf 7852597349) (lf 1130504672546062372) (lf 7852597349) (lf 7852597349)) (node (lf 139105000128700) (lf 9076590800270807924758) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 12416491657) (lf 1080976071694614604) (lf 12416491657) (lf 12416491657)) (node (lf 1597507) (lf 9150548930943806783542) (lf 1597507) (lf 1597507)) (node (lf 9150666052579048063176) (lf 16845946950) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3506477) (lf 8560181070686570725444) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2617434119) (lf 3228009) (lf 2617434119) (lf 2617434119)) (node (lf 7583703085) (lf 9298059818845317169180) (lf 7583703085) (lf 7583703085)) (node (lf 130305886822541) (lf 9298276023513268551766) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507124990184) (lf 882783601685987340) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10134659219) (lf 1080949679992627228) (lf 10134659219) (lf 10134659219)) (node (lf 135802505339063) (lf 8855401020266358947884) (lf 135802505339063) (lf 135802505339063)) (node (lf 1761493) (lf 138004279705704) (lf 1761493) (lf 1761493)) (node (lf 140204310421719) (lf 13154500676) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 352291) (lf 963870386754863158) (lf 352291) (lf 352291)) (node (lf 8389107765) (lf 9371810779537410097204) (lf 8389107765) (lf 8389107765)) (node (lf 16443547845) (lf 1130538757541249062) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 1107967979624726550) (lf 3350935) (lf 3350935))) (node (node (lf 11745468587) (lf 1135023667417153620) (lf 11745468587) (lf 11745468587)) (node (lf 8412670172896167502018) (lf 7896125303430559924288) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 68726792429645) (lf 15838961772) (lf 68726792429645) (lf 68726792429645)) (node (lf 3506491) (lf 1107994367903793222) (lf 3506491) (lf 3506491)))) (node (node (node (lf 598025) (lf 3277173) (lf 598025) (lf 598025)) (node (lf 7717953587) (lf 9372026939125384740892) (lf 7717953587) (lf 7717953587)) (node (lf 7583965257) (lf 882790748243132424) (lf 7583965257) (lf 7583965257)) (node (lf 68727329415253) (lf 7231799293808627335180) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 954848892909928580) (lf 954857684640227372) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362543159) (lf 7896026214343152943150) (lf 4362543159) (lf 4362543159)) (node (lf 1728667) (lf 891797948303196180) (lf 1728667) (lf 1728667)) (node (lf 66528440295481) (lf 82473304375316) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 99517413499013) (lf 954868679756505152) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564735) (lf 8855401024664405458996) (lf 1564735) (lf 1564735)) (node (lf 15638257863) (lf 1130538758212337712) (lf 15638257863) (lf 15638257863)) (node (lf 3358995) (lf 8560181054193896308774) (lf 3358995) (lf 3358995))) (node (node (lf 97318390292645) (lf 1135039055815114819) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120453701) (lf 9372026958916594040896) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507057627309) (lf 891790800672309256) (lf 132507057627309) (lf 132507057627309)) (lf 3342661)))) (node (node (node (node (lf 1335435) (lf 3539279) (lf 1335435) (lf 1335435)) (node (lf 11142112670088899674150) (lf 9297933718055750565916) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 128106595147913) (lf 9372026963314640552008) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507192090799) (lf 6789194527430081380360) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112710479093899) (lf 3539325) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702591025331) (lf 7896026213243641315372) (lf 134702591025331) (lf 134702591025331)) (node (lf 12544308438262509879364) (lf 1130500272888872972) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104664461493) (lf 891794099609845780) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3825393685) (lf 1116988373153112110) (lf 3825393685) (lf 3825393685)) (node (lf 499755) (lf 9150503890549486485550) (lf 499755) (lf 499755)) (node (lf 1925351) (lf 1044920335768289302) (lf 1925351) (lf 1925351)) (node (lf 2072827) (lf 108861583835156) (lf 2072827) (lf 2072827))) (node (node (lf 12416508069) (lf 1080973872671359048) (lf 12416508069) (lf 12416508069)) (node (lf 11806208975238779568176) (lf 9150485880549023481910) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16175145191) (lf 1130537660042870852) (lf 16175145191) (lf 16175145191)) (node (lf 3195173) (lf 8707746009480191049784) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3473755) (lf 10000343173) (lf 10000343173)) (node (lf 8781505959783715651726) (lf 8855256896282189807644) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535388872717) (lf 9372062994310682837068) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856913457) (lf 1062924286098538504) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11678113926) (lf 864776894858919964) (lf 11678113926) (lf 11678113926)) (node (lf 9002857885867424645268) (lf 9298059827641410191404) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1540295949585891398) (lf 137998776778774) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 69826975260759) (lf 1107982274886811696) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 12684861589) (lf 1080962877555081268) (lf 12684861589) (lf 12684861589)) (node (lf 2056371) (lf 7084369478396991160372) (lf 2056371) (lf 2056371)) (node (lf 7315693637) (lf 16845668388) (lf 7315693637) (lf 7315693637)) (node (lf 1720444884832141374) (lf 9002839852772854530070) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 15637881009) (lf 1117004870861127756) (lf 15637881009) (lf 15637881009)) (node (lf 680003) (lf 9298239977124063477814) (lf 680003) (lf 680003)) (node (lf 15906726091) (lf 138004682096720) (lf 15906726091) (lf 15906726091)) (node (lf 3506479) (lf 1062957271447371844) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10134560903) (lf 3506539) (lf 10134560903) (lf 10134560903)) (node (lf 106114751783085) (lf 8855355975473992138780) (lf 106114751783085) (lf 106114751783085)) (node (lf 129756131000460) (lf 9372063014101892137072) (lf 129756131000460) (lf 129756131000460)) (node (lf 132507124957360) (lf 1098956383800164364) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 14161436819) (lf 1134992876326379548) (lf 14161436819) (lf 14161436819)) (node (lf 100617327796375) (lf 9150666019036560490540) (lf 100617327796375) (lf 100617327796375)) (node (lf 2040023) (lf 138005219229814) (lf 2040023) (lf 2040023)) (node (lf 140204310323383) (lf 134149948997712) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1400995) (lf 1116992774085738550) (lf 1400995) (lf 1400995)) (node (lf 95509714830349899516968988) (lf 8855337974269622157364) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1892455) (lf 882802294390292528) (lf 1892455) (lf 1892455)) (node (lf 3514795) (lf 134150485868566) (lf 3514795) (lf 3514795))) (node (node (lf 15772016811) (lf 1080981565829988419) (lf 15772016811) (lf 15772016811)) (node (lf 8412670172895966150788) (lf 9371864829330008408128) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 110016382146554406048989228) (lf 16846274670) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3375425) (lf 134153707094086) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1197998185629450251) (lf 3277175) (lf 1197998185629450251) (lf 1197998185629450251)) (node (lf 16308936883) (lf 7527055302971760164908) (lf 16308936883) (lf 16308936883)) (node (lf 7583965261) (lf 137997836746760) (lf 7583965261) (lf 7583965261)) (node (lf 68727597867061) (lf 90169349013516) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1237015) (lf 1116987276527599660) (lf 1237015) (lf 1237015)) (node (lf 66524816023605) (lf 7379562416274619760686) (lf 66524816023605) (lf 66524816023605)) (node (lf 6241820749) (lf 1130534358286712852) (lf 6241820749) (lf 6241820749)) (node (lf 1693419988264583224) (lf 7305703368091958116372) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1368103) (lf 1080969474624847936) (lf 1368103) (lf 1368103)) (node (lf 8523358271) (lf 9150666023434607001652) (lf 8523358271) (lf 8523358271)) (node (lf 16040911015) (lf 1130512370469748792) (lf 16040911015) (lf 16040911015)) (node (lf 3424537) (lf 828759093828583472) (lf 3424537) (lf 3424537))) (node (node (lf 97318390243469) (lf 1135043458626453624) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120453641) (lf 7822338331533634011208) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127393965) (lf 6051198663690790535176) (lf 139104127393965) (lf 139104127393965)) (lf 3342663))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490121) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 1144052856904466556) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874249) (lf 9371864833728054919240) (lf 57729796874249) (lf 57729796874249)) (node (lf 9298226494919463764140) (lf 8559955857719852957704) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13624270987) (lf 3449251) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 9371729710346070769708) (lf 1482805) (lf 1482805)) (node (lf 16309199059) (lf 1130538755527983112) (lf 16309199059) (lf 16309199059)) (node (lf 139104933028083) (lf 7231952416195958210572) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3691175955) (lf 819750800632234030) (lf 3691175955) (lf 3691175955)) (node (lf 136901614297269) (lf 9298023799943902789678) (lf 136901614297269) (lf 136901614297269)) (node (lf 8389369885) (lf 738675561106538518) (lf 8389369885) (lf 8389369885)) (node (lf 136905775554745) (lf 828743700665794580) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 88859811120685952352403462) (lf 1135012667535679552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8523341871) (lf 9372080995515052818484) (lf 8523341871) (lf 8523341871)) (node (lf 1908841) (lf 1130537659237564472) (lf 1908841) (lf 1908841)) (node (lf 3440925) (lf 107763951239216) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3490133) (lf 1089541) (lf 1089541)) (node (lf 105015240155303) (lf 9150368772665060474908) (lf 105015240155303) (lf 105015240155303)) (node (lf 1044945627757707400) (lf 8855392030659290234956) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 140203773452463) (lf 828737103596027912) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112711552966797) (lf 3473791) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716973625493) (lf 7527136367765052981292) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916741) (lf 85221547048972) (lf 14295916741) (lf 14295916741)) (node (lf 9298276040563618382004) (lf 891795199121473558) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 153935386165256) (lf 864790095440904244) (lf 153935386165256) (lf 153935386165256)) (node (lf 11585104751533025017898) (lf 9150539919346505515054) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1925315) (lf 1107970730551590934) (lf 1925315) (lf 1925315)) (node (lf 14020088513050675347548) (lf 90170020102166) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15637815463) (lf 1135017070347386952) (lf 15637815463) (lf 15637815463)) (node (lf 1441187618913452080) (lf 9150503894947532996662) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16175145189) (lf 138001997496390) (lf 16175145189) (lf 16175145189)) (node (lf 3211559) (lf 1062950674377605176) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3195235) (lf 13221601413) (lf 13221601413)) (node (lf 3288719405) (lf 8855301932278463594524) (lf 3288719405) (lf 3288719405)) (node (lf 100344827885064449117683724) (lf 9298239993616737894484) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13577312605488510795824) (lf 134149546344456) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5436219401) (lf 918820090991370268) (lf 5436219401) (lf 5436219401)) (node (lf 65424767508503) (lf 9150503889449974857772) (lf 65424767508503) (lf 65424767508503)) (node (lf 16577650899) (lf 138001058480184) (lf 16577650899) (lf 16577650899)) (node (lf 136905775538359) (lf 1044936278150021176) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 19193643030) (lf 1135006070465912884) (lf 19193643030) (lf 19193643030)) (node (lf 1548349) (lf 9150404814656219037748) (lf 1548349) (lf 1548349)) (node (lf 15906709733) (lf 1130512369261789222) (lf 15906709733) (lf 15906709733)) (node (lf 1148555360443678910) (lf 8560172038198548529174) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1044931881714614408) (lf 963886879429279828) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1613893) (lf 7822320312737077985344) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234301610) (lf 1130533264412213352) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506485) (lf 9076843027138708570180) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13355835527) (lf 3408241) (lf 13355835527) (lf 13355835527)) (node (lf 12953460909) (lf 9298113862040845713436) (lf 12953460909) (lf 12953460909)) (node (lf 183623811153990) (lf 85221681725448) (lf 183623811153990) (lf 183623811153990)) (node (lf 16443662515) (lf 7231790286609372577804) (lf 16443662515) (lf 16443662515))) (node (node (lf 5704491029) (lf 819749701120606252) (lf 5704491029) (lf 5704491029)) (node (lf 9076626847213796245654) (lf 9372080991117006307372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136353804878024) (lf 1130485979774369812) (lf 136353804878024) (lf 136353804878024)) (node (lf 9372063017957968232630) (lf 15973073006) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 88255274414894044026257412) (lf 1144021519950659638) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12685058221) (lf 7896125296833490157620) (lf 12685058221) (lf 12685058221)) (node (lf 7986864231) (lf 138000521101360) (lf 7986864231) (lf 7986864231)) (node (lf 3490059) (lf 134151425392676) (lf 3490059) (lf 3490059))) (node (node (lf 59926672416805) (lf 1135024766928781398) (lf 59926672416805) (lf 59926672416805)) (node (lf 127007083520135) (lf 9371900858127027437632) (lf 127007083520135) (lf 127007083520135)) (node (lf 139104127639725) (lf 639588122027458568) (lf 139104127639725) (lf 139104127639725)) (node (lf 3522881) (lf 15838576720) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3440973) (lf 1335429) (lf 1335429)) (node (lf 8707655931444491223180) (lf 7084324429206577840156) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12101532530700077023240) (lf 9371900862525073948744) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 8523751535) (lf 7305586267904576503816) (lf 8523751535) (lf 8523751535))) (node (node (lf 1946263563) (lf 3219847) (lf 1946263563) (lf 1946263563)) (node (lf 33538661720085) (lf 7896017206044386557996) (lf 33538661720085) (lf 33538661720085)) (node (lf 8929188018558074372242) (lf 137998239891468) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 134706483601589) (lf 882782498147827724) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 100065692762246) (lf 918829992434565166) (lf 100065692762246) (lf 100065692762246)) (node (lf 12953526453) (lf 7896107279136445759534) (lf 12953526453) (lf 12953526453)) (node (lf 942187) (lf 828747553654112278) (lf 942187) (lf 942187)) (node (lf 16712114361) (lf 882786896194338836) (lf 16712114361) (lf 16712114361))) (node (node (lf 12282290311) (lf 918844280247222339) (lf 12282290311) (lf 12282290311)) (node (lf 17114341567) (lf 8855301946572114755638) (lf 17114341567) (lf 17114341567)) (node (lf 13282196226605860044900) (lf 891820488761327684) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359007) (lf 127555160834096) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3424599) (lf 4630585349) (lf 4630585349)) (node (lf 105015105872015) (lf 7822230220953321111580) (lf 105015105872015) (lf 105015105872015)) (node (lf 5167996939) (lf 9150548943038434689100) (lf 5167996939) (lf 5167996939)) (node (lf 1144046262788374702) (lf 882780299124572168) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 918828892453707914) (lf 774704902311346204) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702859460773) (lf 9298023798844391161900) (lf 134702859460773) (lf 134702859460773)) (node (lf 16443416773) (lf 1130537656284774412) (lf 16443416773) (lf 16443416773)) (node (lf 2023543) (lf 792724803412164646) (lf 2023543) (lf 2023543))) (node (node (lf 1269899) (lf 918833290969448500) (lf 1269899) (lf 1269899)) (node (lf 1548443) (lf 9371909855430677545006) (lf 1548443) (lf 1548443)) (node (lf 8929278100447367282850) (lf 747687708499165220) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 114852565098911132447113276) (lf 6789194535126662774806) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12416589989) (lf 954875276826345539) (lf 12416589989) (lf 12416589989)) (node (lf 12953559217) (lf 9150539923744552026166) (lf 12953559217) (lf 12953559217)) (node (lf 16712081641) (lf 1130537660177088582) (lf 16712081641) (lf 16712081641)) (node (lf 3375405) (lf 129754720993336) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1543577607) (lf 3342691) (lf 1543577607) (lf 1543577607)) (node (lf 7583703087) (lf 7896107269240841109532) (lf 7583703087) (lf 7583703087)) (node (lf 130305886871749) (lf 9150666042126304673878) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192107185) (lf 747675612864626700) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 149538950479880) (lf 954870333855924252) (lf 149538950479880) (lf 149538950479880)) (node (lf 101717107957927) (lf 8855392013067104190508) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577650839) (lf 138001998004294) (lf 16577650839) (lf 16577650839)) (node (lf 136905775440087) (lf 891820487888912452) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1573020) (lf 864791188510081078) (lf 1573020) (lf 1573020)) (node (lf 8389140541) (lf 8855301945472603127860) (lf 8389140541) (lf 8389140541)) (node (lf 16443613413) (lf 1130533259983028262) (lf 16443613413) (lf 16443613413)) (node (lf 3195139) (lf 108861718052886) (lf 3195139) (lf 3195139))) (node (node (lf 1400875) (lf 1117009263874179139) (lf 1400875) (lf 1400875)) (node (lf 97926681115943859833552900) (lf 9298059838636526469184) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68727060930637) (lf 16846225512) (lf 68727060930637) (lf 68727060930637)) (node (lf 3506487) (lf 1044943972181082182) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7305658333200028598407) (lf 3539313) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1080969475564880044) (lf 9371909845535072895004) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5436448841) (lf 1130494775062216712) (lf 5436448841) (lf 5436448841)) (node (lf 9224480056519836713138) (lf 8707529812508821061644) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516339626117) (lf 918828892922937388) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558581) (lf 9150395804158429397038) (lf 35737953558581) (lf 35737953558581)) (node (lf 1558312547454173258) (lf 1130500273425743892) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 2039929) (lf 7305586274501646270484) (lf 2039929) (lf 2039929))) (node (node (lf 12148056197) (lf 918839888039215168) (lf 12148056197) (lf 12148056197)) (node (lf 16980091053) (lf 8855392017465150701620) (lf 16980091053) (lf 16980091053)) (node (lf 6912794663) (lf 1071953478740197424) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 882796791798988838) (lf 3457297) (lf 3457297))) (node (node (lf 90673421184014633310388236) (lf 1117024659922944112) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8486466154191170060422) (lf 9371909865326282195008) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507057823917) (lf 792711608869978120) (lf 132507057823917) (lf 132507057823917)) (node (lf 3227973) (lf 129757942218856) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335431) (lf 3359055) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 7895981168451274506268) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 9371909869724328706120) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960495) (lf 7305658325498614562824) (lf 7449960495) (lf 7449960495))) (node (node (lf 5167751181) (lf 3441021) (lf 5167751181) (lf 5167751181)) (node (lf 93091568025198314593337364) (lf 7084369473998944649260) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327672045637) (lf 1130493675819008012) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641205941) (lf 9395896332) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 117659959222406) (lf 1080959579020197934) (lf 117659959222406) (lf 117659959222406)) (node (lf 1116998273120780468) (lf 9371846805035894243374) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1990885) (lf 1130512368188047382) (lf 1990885) (lf 1990885)) (node (lf 1024123) (lf 891794095449096212) (lf 1024123) (lf 1024123))) (node (node (lf 127005875364007) (lf 963880282359513160) (lf 127005875364007) (lf 127005875364007)) (node (lf 1144019871287656622) (lf 7527172402059630149686) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 13282196226605860028488) (lf 1130531062973005892) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3490079) (lf 135251742343216) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3359067) (lf 4630683653) (lf 4630683653)) (node (lf 7010555477762724118670) (lf 9297969746852769595420) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1679437) (lf 9298239989218691383372) (lf 1679437) (lf 1679437)) (node (lf 62129856946281) (lf 8560181037701221892104) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9597698182) (lf 810737553593761820) (lf 9597698182) (lf 9597698182)) (node (lf 9002857885867424759956) (lf 7896107278036934131756) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098995421161226388) (lf 85222084427796) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69827109511255) (lf 828759097989333040) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1279072875734867988) (lf 963869287243235380) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1564827) (lf 9298276001523035996206) (lf 1564827) (lf 1564827)) (node (lf 7047258181) (lf 882795697320525860) (lf 7047258181) (lf 7047258181)) (node (lf 139105000063164) (lf 96767089967126) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 15637880997) (lf 1080976068271767619) (lf 15637880997) (lf 15637880997)) (node (lf 565315) (lf 9298122883533751631926) (lf 565315) (lf 565315)) (node (lf 7449976939) (lf 127553751547984) (lf 7449976939) (lf 7449976939)) (node (lf 3359023) (lf 9076689904751377694788) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764917767) (lf 3260777) (lf 4764917767) (lf 4764917767)) (node (lf 7583834161) (lf 9371846795140289593372) (lf 7583834161) (lf 7583834161)) (node (lf 129756131049668) (lf 9372062999808240975958) (lf 129756131049668) (lf 129756131049668)) (node (lf 1085498367919587504) (lf 78074721468428) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12013707411) (lf 1116982328255512604) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 9150548925446248644652) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430150857) (lf 130852286742638) (lf 14430150857) (lf 14430150857)) (node (lf 140204310421687) (lf 108861181263942) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 417827) (lf 963870381587324982) (lf 417827) (lf 417827)) (node (lf 4094009373) (lf 7527172400960118521908) (lf 4094009373) (lf 4094009373)) (node (lf 16443547813) (lf 11141341222) (lf 16443547813) (lf 16443547813)) (node (lf 3416479) (lf 10066984982) (lf 3416479) (lf 3416479))) (node (node (lf 11611234443) (lf 1144030862041055299) (lf 11611234443) (lf 11611234443)) (node (lf 7822338331541218279556) (lf 8855355995265201438784) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 68726792233005) (lf 16846258284) (lf 68726792233005) (lf 68726792233005)) (node (lf 3522875) (lf 13288210502) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13490004103) (lf 3342709) (lf 13490004103) (lf 13490004103)) (node (lf 7717969971) (lf 9298275991627431346204) (lf 7717969971) (lf 7717969971)) (node (lf 663625) (lf 1130511267736879112) (lf 663625) (lf 663625)) (node (lf 68727329415221) (lf 7305586270103599759372) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 954862087519248530) (lf 963864884029186092) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 66524816023607) (lf 8855256906177794457646) (lf 66524816023607) (lf 66524816023607)) (node (lf 2056395) (lf 1130512368053829652) (lf 2056395) (lf 2056395)) (node (lf 66528306077753) (lf 7305649324896429572116) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 125906229502117) (lf 963875879145439267) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592311) (lf 9150548929844295155764) (lf 4362592311) (lf 4362592311)) (node (lf 15638257831) (lf 11812429872) (lf 15638257831) (lf 15638257831)) (node (lf 3391763) (lf 108862791794726) (lf 3391763) (lf 3391763))) (node (node (lf 130303739125925) (lf 1144046257687216240) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259987013) (lf 9298276011418640646208) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104127590605) (lf 78074453032968) (lf 139104127590605) (lf 139104127590605)) (lf 3162439)))) (node (node (node (node (lf 1597579) (lf 3375445) (lf 1597579) (lf 1597579)) (node (lf 91277957943850287122169894) (lf 9371720694350722990108) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15638012101) (lf 9298276015816687157320) (lf 15638012101) (lf 15638012101)) (node (lf 140203907735783) (lf 792708306576998408) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 112711552835723) (lf 3359103) (lf 112711552835723) (lf 112711552835723)) (node (lf 99517816152213) (lf 8855256905078282829868) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544200348022960848916) (lf 1130504670935449612) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104664330421) (lf 1044916486940721172) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3825393673) (lf 1135002774548742190) (lf 3825393673) (lf 3825393673)) (node (lf 516147) (lf 9298077843139431333934) (lf 516147) (lf 516147)) (node (lf 1990887) (lf 1130531059885998102) (lf 1990887) (lf 1990887)) (node (lf 2089211) (lf 1044916484390387732) (lf 2089211) (lf 2089211))) (node (node (lf 11208532105) (lf 1080973869248479299) (lf 11208532105) (lf 11208532105)) (node (lf 11806208975238779568176) (lf 9298059833138968330294) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16712016103) (lf 1130538759554515012) (lf 16712016103) (lf 16712016103)) (node (lf 3260709) (lf 107764488110136) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074084997) (lf 3539291) (lf 11074084997) (lf 11074084997)) (node (lf 8781505959783715618958) (lf 9150404801462079504412) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928820162573) (lf 9372081008709192351820) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722695761) (lf 1071931485487497224) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 95667109314694) (lf 900809546141335580) (lf 95667109314694) (lf 95667109314694)) (node (lf 1499191) (lf 9371846803936382615596) (lf 1499191) (lf 1499191)) (node (lf 1540278906820018198) (lf 90170356514852) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 69826975031351) (lf 11812323376) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12684861581) (lf 1116991674574110772) (lf 12684861581) (lf 12684861581)) (node (lf 1400987) (lf 7379517383576880857140) (lf 1400987) (lf 1400987)) (node (lf 7315693605) (lf 1130500274633703462) (lf 7315693605) (lf 7315693605)) (node (lf 1720444884832075838) (lf 9076626829067826954262) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 15637815433) (lf 1135019267223158860) (lf 15637815433) (lf 15637815433)) (node (lf 1614019) (lf 9372026953419035902006) (lf 1614019) (lf 1614019)) (node (lf 15906726059) (lf 138005084799056) (lf 15906726059) (lf 15906726059)) (node (lf 3211569) (lf 1071964470836330564) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208302727) (lf 3195245) (lf 11208302727) (lf 11208302727)) (node (lf 132503030849709) (lf 9150503880653881835548) (lf 132503030849709) (lf 132503030849709)) (node (lf 5436432455) (lf 9372081028500401651824) (lf 5436432455) (lf 5436432455)) (node (lf 132506990739632) (lf 9530605580) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 7748434236364146507923) (lf 1135014318951071772) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 9298239971626505338924) (lf 135801968320663) (lf 135801968320663)) (node (lf 1745097) (lf 1269902) (lf 1745097) (lf 1745097)) (node (lf 140204310192311) (lf 135249460641872) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1466531) (lf 1116992771199623222) (lf 1466531) (lf 1466531)) (node (lf 12953559221) (lf 9150485879449511854132) (lf 12953559221) (lf 12953559221)) (node (lf 7449944167) (lf 1130511270421233712) (lf 7449944167) (lf 7449944167)) (node (lf 3547567) (lf 135249997512726) (lf 3547567) (lf 3547567))) (node (node (lf 8633859947400709554314) (lf 1117010363385823299) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630279) (lf 7896161332227578953792) (lf 1630279) (lf 1630279)) (node (lf 139104396091627) (lf 1130538762775740532) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408193) (lf 135253218738246) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9597722763) (lf 3342711) (lf 9597722763) (lf 9597722763)) (node (lf 12282388627) (lf 7895990184446622285868) (lf 12282388627) (lf 12282388627)) (node (lf 7583965257) (lf 1130531058946473992) (lf 7583965257) (lf 7583965257)) (node (lf 66528305913909) (lf 91268860657676) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3691175955) (lf 1135001675037114412) (lf 3691175955) (lf 3691175955)) (node (lf 8120639541) (lf 7822284274044454305838) (lf 8120639541) (lf 8120639541)) (node (lf 8389369941) (lf 1130537656821645332) (lf 8389369941) (lf 8389369941)) (node (lf 1693419988264484920) (lf 792714903646765076) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 10846928735012479320070) (lf 1080969471201927232) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4228309039) (lf 9298239976024551850036) (lf 4228309039) (lf 4228309039)) (node (lf 16577781959) (lf 138001057972280) (lf 16577781959) (lf 16577781959)) (node (lf 3490073) (lf 9002839867066505691184) (lf 3490073) (lf 3490073))) (node (node (lf 130304007577765) (lf 1144050655733727352) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259986953) (lf 7896125307828606435400) (lf 57729259986953) (lf 57729259986953)) (node (lf 9298240007368016167116) (lf 6124985639985762959368) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3375433))))) (node (node (node (node (node (lf 1106053) (lf 3539273) (lf 1106053) (lf 1106053)) (node (lf 130304812884109) (lf 6420241642551826022428) (lf 130304812884109) (lf 130304812884109)) (node (lf 12101532530700077023300) (lf 7896161336625625464904) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 9298240007367613317292) (lf 81372987424776) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13624500363) (lf 3473785) (lf 13624500363) (lf 13624500363)) (node (lf 31339638464533) (lf 7084360466799689891884) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309215443) (lf 10402988040) (lf 16309215443) (lf 16309215443)) (node (lf 136905641320629) (lf 828739302619283468) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5838921751) (lf 864786796906020910) (lf 5838921751) (lf 5838921751)) (node (lf 12953526455) (lf 9371810776238875213870) (lf 12953526455) (lf 12953526455)) (node (lf 843877) (lf 747682760361295894) (lf 843877) (lf 843877)) (node (lf 16712130793) (lf 9002839851673342902292) (lf 16712130793) (lf 16712130793))) (node (node (lf 12282355879) (lf 1135014321366990912) (lf 12282355879) (lf 12282355879)) (node (lf 1040447) (lf 7379562420672666271798) (lf 1040447) (lf 1040447)) (node (lf 66528037642343) (lf 1130538758749208632) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473693) (lf 891809488611885104) (lf 3473693) (lf 3473693)))) (node (node (node (lf 872488965) (lf 3539285) (lf 872488965) (lf 872488965)) (node (lf 97318524477583) (lf 9371729701549977747484) (lf 97318524477583) (lf 97318524477583)) (node (lf 1663051) (lf 9150539935839179931724) (lf 1663051) (lf 1663051)) (node (lf 1144046262788374758) (lf 8560117987306438590472) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 774704907278172292) (lf 3506559) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702591025317) (lf 7896071249239915102252) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443416787) (lf 137998105182220) (lf 16443416787) (lf 16443416787)) (node (lf 9150688575524852891828) (lf 82472902197270) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 153935386148872) (lf 900818892459933748) (lf 153935386148872) (lf 153935386148872)) (node (lf 1564861) (lf 8855401021365870575662) (lf 1564861) (lf 1564861)) (node (lf 1925283) (lf 1130538756467507222) (lf 1925283) (lf 1925283)) (node (lf 14020088513050675347516) (lf 6494001593950499291158) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12416508041) (lf 1144024264971190339) (lf 12416508041) (lf 12416508041)) (node (lf 12953575609) (lf 9298077847537477845046) (lf 12953575609) (lf 12953575609)) (node (lf 16712016101) (lf 1130531063107223622) (lf 16712016101) (lf 16712016101)) (node (lf 3260711) (lf 1071957873766563896) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074183301) (lf 3228003) (lf 11074183301) (lf 11074183301)) (node (lf 62125695688749) (lf 9371810766343270563868) (lf 62125695688749) (lf 62125695688749)) (node (lf 100344827939109294114947084) (lf 9372026969911710318676) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577312605488242360368) (lf 135249057988616) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 149536802701320) (lf 918841536836894748) (lf 149536802701320) (lf 149536802701320)) (node (lf 65424633159703) (lf 9298077842039919706156) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134423) (lf 107762542559300) (lf 14430134423) (lf 14430134423)) (node (lf 140204444672231) (lf 1071957875914293304) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 2342974) (lf 1144013272338382900) (lf 2342974) (lf 2342974)) (node (lf 4362575925) (lf 7379562419573154644020) (lf 4362575925) (lf 4362575925)) (node (lf 16443580645) (lf 91269867634726) (lf 16443580645) (lf 16443580645)) (node (lf 140204511772862) (lf 107762206408726) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 1044936279761125512) (lf 963886874261880899) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 46734412161093) (lf 7896107289032050409536) (lf 46734412161093) (lf 46734412161093)) (node (lf 1941613) (lf 1130534363923857512) (lf 1941613) (lf 1941613)) (node (lf 3359031) (lf 127556503011396) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208417415) (lf 3441009) (lf 11208417415) (lf 11208417415)) (node (lf 16174686381) (lf 8855401011470265925660) (lf 16174686381) (lf 16174686381)) (node (lf 1504262754050588742) (lf 1130484879457419272) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 16577880275) (lf 7305577262904345001996) (lf 16577880275) (lf 16577880275))) (node (node (lf 5704687637) (lf 864785697394393132) (lf 5704687637) (lf 5704687637)) (node (lf 9076653869361651826838) (lf 7379508373079091216430) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761939) (lf 1130493676355878932) (lf 761939) (lf 761939)) (node (lf 9150697582724241866934) (lf 16375726196) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12148121765) (lf 900825489529700416) (lf 12148121765) (lf 12148121765)) (node (lf 12685058205) (lf 8855355988668131672116) (lf 12685058205) (lf 12685058205)) (node (lf 7449927719) (lf 1044931880975925296) (lf 7449927719) (lf 7449927719)) (node (lf 3375377) (lf 6789194543922755797030) (lf 3375377) (lf 3375377))) (node (node (lf 59926672416781) (lf 1144031964036055126) (lf 59926672416781) (lf 59926672416781)) (node (lf 1035945575462789314) (lf 8855401031261475225664) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 130307900154029) (lf 6789032397843495747592) (lf 130307900154029) (lf 130307900154029)) (node (lf 3547567) (lf 15972810832) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3457357) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488486540) (lf 7379472334386467536924) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12101532530700077006856) (lf 8855401035659521736776) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 69826572574767) (lf 675614716265152520) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1946263557) (lf 3375485) (lf 1946263557) (lf 1946263557)) (node (lf 64324987297813) (lf 8855247897879028072492) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 698139315498287116) (lf 1744981) (lf 1744981)) (node (lf 139104933028069) (lf 107761535320076) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 117657878806662) (lf 954858789453594670) (lf 117657878806662) (lf 117657878806662)) (node (lf 136902151184565) (lf 8855337970971087274030) (lf 136902151184565) (lf 136902151184565)) (node (lf 106994141370981130044981282) (lf 1130504671606538262) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16712016057) (lf 8560172037099036901396) (lf 16712016057) (lf 16712016057))) (node (node (lf 15503646887) (lf 918844288233209928) (lf 15503646887) (lf 15503646887)) (node (lf 12819292335) (lf 9150449851752004452406) (lf 12819292335) (lf 12819292335)) (node (lf 13282160193960349040712) (lf 1130512371275055172) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3408159) (lf 8781713125362212110384) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483134469) (lf 3473751) (lf 2483134469) (lf 2483134469)) (node (lf 131404458746023) (lf 7896017197248293535772) (lf 131404458746023) (lf 131404458746023)) (node (lf 15772262603) (lf 9298122895628379537484) (lf 15772262603) (lf 15772262603)) (node (lf 1144046262788341934) (lf 8560172030501967134728) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 7527046286980775231620) (lf 878296495806578716) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702322458773) (lf 9371810775139363586092) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295802005) (lf 1130538755796418572) (lf 14295802005) (lf 14295802005)) (node (lf 66528440377431) (lf 828753600431194150) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 1286173) (lf 954862087988478004) (lf 1286173) (lf 1286173)) (node (lf 2056381) (lf 9150666020136072118318) (lf 2056381) (lf 2056381)) (node (lf 1876069) (lf 792723704772952100) (lf 1876069) (lf 1876069)) (node (lf 139104664527037) (lf 792716003158392854) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11879620745) (lf 954875284275494988) (lf 11879620745) (lf 11879620745)) (node (lf 12953526449) (lf 9371900852629469298742) (lf 12953526449) (lf 12953526449)) (node (lf 16175145161) (lf 1130538759688732742) (lf 16175145161) (lf 16175145161)) (node (lf 3391789) (lf 134152767569976) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617319431) (lf 3178857) (lf 2617319431) (lf 2617319431)) (node (lf 4362477613) (lf 8855337961075482624028) (lf 4362477613) (lf 4362477613)) (node (lf 112713566560397) (lf 9298239994716249522262) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192074417) (lf 792711609138413580) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1225023082331209736) (lf 963856087936163868) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 135802102669491) (lf 9298113870836938735660) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116066455) (lf 10403037264) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775440055) (lf 107761669636164) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 303139) (lf 900827140072210486) (lf 303139) (lf 303139)) (node (lf 4094074925) (lf 9150449850652492824628) (lf 4094074925) (lf 4094074925)) (node (lf 15906676933) (lf 1130534359494672422) (lf 15906676933) (lf 15906676933)) (node (lf 3219847) (lf 1044917583902015510) (lf 3219847) (lf 3219847))) (node (node (lf 3154485291) (lf 1135023665269669972) (lf 3154485291) (lf 3154485291)) (node (lf 125907840344261) (lf 9371846814931498893376) (lf 125907840344261) (lf 125907840344261)) (node (lf 68727060930605) (lf 1130534364192292972) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359035) (lf 1062958370958999622) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3178869) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 9150666010240467468316) (lf 1466419) (lf 1466419)) (node (lf 7583965261) (lf 792718755695558664) (lf 7583965261) (lf 7583965261)) (node (lf 2007157) (lf 9076464693983683182604) (lf 2007157) (lf 2007157))) (node (node (lf 117110136348821) (lf 918828887084392492) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825655861) (lf 9297969756748374245422) (lf 3825655861) (lf 3825655861)) (node (lf 1728715) (lf 1130504671472320532) (lf 1728715) (lf 1728715)) (node (lf 66528440393833) (lf 675621313334919188) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15369412773) (lf 918839882200670272) (lf 15369412773) (lf 15369412773)) (node (lf 16980091037) (lf 9150539922645040398388) (lf 16980091037) (lf 16980091037)) (node (lf 16040927463) (lf 1130534360165761072) (lf 16040927463) (lf 16040927463)) (node (lf 3490065) (lf 107763280150566) (lf 3490065) (lf 3490065))) (node (node (lf 90673421238059478307651596) (lf 1117024657037197379) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1035945575395639430) (lf 9150666030031676768320) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104396091597) (lf 828740405889007624) (lf 139104396091597) (lf 139104396091597)) (node (lf 3260741) (lf 134155988795496) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597575) (lf 3408207) (lf 1597575) (lf 1597575)) (node (lf 26941189349415) (lf 8855211860285916020764) (lf 26941189349415) (lf 26941189349415)) (node (lf 15638012103) (lf 9150666034429723279432) (lf 15638012103) (lf 15638012103)) (node (lf 8523735087) (lf 747672310303211528) (lf 8523735087) (lf 8523735087))) (node (node (lf 42334217805837) (lf 3473789) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973740197) (lf 7379517379178834346028) (lf 101716973740197) (lf 101716973740197)) (node (lf 51132995510293) (lf 1130494775330652172) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641074869) (lf 127552744914956) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 963870385950048390) (lf 1080971124630487086) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516157) (lf 7896125293534955274286) (lf 516157) (lf 516157)) (node (lf 1876163) (lf 85222218137622) (lf 1876163) (lf 1876163)) (node (lf 1040507) (lf 8560181044298291658772) (lf 1040507) (lf 1040507))) (node (node (lf 8486322024707295297670) (lf 963880277192015939) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581121) (lf 7896107283534492270646) (lf 1581121) (lf 1581121)) (node (lf 136905372803303) (lf 1130533261996294212) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522847) (lf 882806687403638840) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630814725) (lf 3391835) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959783715651750) (lf 7379517370382741323804) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928551710789) (lf 9372026965513663807564) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856946225) (lf 108860778528776) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 95667109314694) (lf 819744752848519196) (lf 95667109314694) (lf 95667109314694)) (node (lf 9002839869819446395028) (lf 8855337969871575646252) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 137998642561044) (lf 1761367) (lf 1761367)) (node (lf 69827109511223) (lf 96766553358384) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1279072875734867980) (lf 963869282075697204) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 2056383) (lf 9372062977818008420398) (lf 2056383) (lf 2056383)) (node (lf 7047258149) (lf 1130533259848810532) (lf 7047258149) (lf 7047258149)) (node (lf 1139548161054703804) (lf 7305739397988488773654) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 15637717129) (lf 1080976073842098252) (lf 15637717129) (lf 15637717129)) (node (lf 581699) (lf 9371909859828724056118) (lf 581699) (lf 581699)) (node (lf 109412288176133265261412394) (lf 138004547862608) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3408175) (lf 108864805060676) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4765048839) (lf 3309929) (lf 4765048839) (lf 4765048839)) (node (lf 11216124835161333678124) (lf 7822338307344378200092) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 112713499443340) (lf 9372081014206750490710) (lf 112713499443340) (lf 112713499443340)) (node (lf 1085498367919587504) (lf 1044913188271620108) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12013723795) (lf 1116978477548462108) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 9298122878036193493036) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711868629) (lf 138004682358894) (lf 16711868629) (lf 16711868629)) (node (lf 135805995245751) (lf 13288718406) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1351843) (lf 963877534855512118) (lf 1351843) (lf 1351843)) (node (lf 8389107757) (lf 7822320306140008218676) (lf 8389107757) (lf 8389107757)) (node (lf 15369543845) (lf 16845684774) (lf 15369543845) (lf 15369543845)) (node (lf 3449251) (lf 127553416003606) (lf 3449251) (lf 3449251))) (node (node (lf 15772000427) (lf 1080981565829988387) (lf 15772000427) (lf 15772000427)) (node (lf 8412634141899923931268) (lf 9150503900445091135552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 110016824881924623630630988) (lf 1130537662861443182) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3277117) (lf 9076843028238220197958) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13490004101) (lf 3211639) (lf 13490004101) (lf 13490004101)) (node (lf 12282405043) (lf 9372062967922403770396) (lf 12282405043) (lf 12282405043)) (node (lf 925777) (lf 1130512367248523272) (lf 925777) (lf 925777)) (node (lf 64329148440629) (lf 675616915288408076) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 954862087049461892) (lf 1080958479508570156) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8120639543) (lf 9150404811357684154414) (lf 8120639543) (lf 8120639543)) (node (lf 1663131) (lf 1130531059751780372) (lf 1663131) (lf 1663131)) (node (lf 1693419988264583272) (lf 9002749779680795328532) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 125906229436549) (lf 963875884313002048) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592303) (lf 9298122882434240004148) (lf 4362592303) (lf 4362592303)) (node (lf 16577847527) (lf 16845766704) (lf 16577847527) (lf 16577847527)) (node (lf 3375385) (lf 11140726822) (lf 3375385) (lf 3375385))) (node (node (lf 130303739125901) (lf 1135043456478969976) (lf 130303739125901) (lf 130303739125901)) (node (lf 40136939708425) (lf 9372062987713613070400) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127590573) (lf 1098956383531728904) (lf 139104127590573) (lf 139104127590573)) (lf 3211591)))) (node (node (node (node (lf 1335443) (lf 3391829) (lf 1335443) (lf 1335443)) (node (lf 11142328850567662002218) (lf 7379481341585722294300) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 13490495625) (lf 9372062992111659581512) (lf 13490495625) (lf 13490495625)) (node (lf 132507192058031) (lf 96766150443016) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 95118293049477) (lf 3383707) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702322573477) (lf 9150404810258172526636) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308438262509879316) (lf 882790748511567884) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 134705544077493) (lf 9933275156) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3825377289) (lf 1144009973803499566) (lf 3825377289) (lf 3825377289)) (node (lf 516139) (lf 9371864819434403758126) (lf 516139) (lf 516139)) (node (lf 1892547) (lf 1130533258909286422) (lf 1892547) (lf 1892547)) (node (lf 2056435) (lf 9932767252) (lf 2056435) (lf 2056435))) (node (node (lf 15637733541) (lf 1117002666804314179) (lf 15637733541) (lf 15637733541)) (node (lf 1441187619047702584) (lf 9371846809433940754486) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257865) (lf 13154607172) (lf 15638257865) (lf 15638257865)) (node (lf 3309861) (lf 891813886658396216) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (node (lf 8781505959233624260750) (lf 9371765730346996776988) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928551661581) (lf 8855401042256591503444) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722695729) (lf 1098953083654373384) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3288440841) (lf 900805692213452828) (lf 3288440841) (lf 3288440841)) (node (lf 31339772796967) (lf 7822338316140471222316) (lf 31339772796967) (lf 31339772796967)) (node (lf 1540295949585891350) (lf 137999850520614) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 113038991888536552793096246) (lf 882806691564388408) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 846763051944411276) (lf 1116991671687995444) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056363) (lf 7527091336166825705524) (lf 2056363) (lf 2056363)) (node (lf 7852564549) (lf 1130504672680280102) (lf 7852564549) (lf 7852564549)) (node (lf 14093884496544902529086) (lf 101165136543766) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15637880969) (lf 1135019264605519939) (lf 15637880969) (lf 15637880969)) (node (lf 1630403) (lf 9298276005921082507318) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 138005219033168) (lf 16040943819) (lf 16040943819)) (node (lf 3244337) (lf 1098986069003206724) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355786375) (lf 3244397) (lf 13355786375) (lf 13355786375)) (node (lf 12953460911) (lf 7896161312436369653788) (lf 12953460911) (lf 12953460911)) (node (lf 7449747527) (lf 9372081032898448162936) (lf 7449747527) (lf 7449747527)) (node (lf 7986913395) (lf 6051198665889813790732) (lf 7986913395) (lf 7986913395))) (node (node (lf 1220629) (lf 1144000075715338268) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 9372026947921477763116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2040021) (lf 1163387) (lf 2040021) (lf 2040021)) (node (lf 135805189939383) (lf 1163344) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1351717) (lf 1116999922186387510) (lf 1351717) (lf 1351717)) (node (lf 12953559213) (lf 9298059832039456702516) (lf 12953559213) (lf 12953559213)) (node (lf 7986815079) (lf 891809493645049904) (lf 7986815079) (lf 7986815079)) (node (lf 3383707) (lf 96768029491236) (lf 3383707) (lf 3383707))) (node (node (lf 1417261) (lf 1117010368419266646) (lf 1417261) (lf 1417261)) (node (lf 5839069255) (lf 8855392024062220468288) (lf 5839069255) (lf 5839069255)) (node (lf 132507057873101) (lf 16375832692) (lf 132507057873101) (lf 132507057873101)) (node (lf 3440961) (lf 1099005860212703312) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11476770955) (lf 3375481) (lf 11476770955) (lf 11476770955)) (node (lf 16308953267) (lf 8855220876281263800364) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 1130533257969762312) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 6789194529629104635916) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 450583) (lf 1135001672419401772) (lf 450583) (lf 450583)) (node (lf 8120705081) (lf 7896071250339426730030) (lf 8120705081) (lf 8120705081)) (node (lf 6241820701) (lf 1130538756333289492) (lf 6241820701) (lf 6241820701)) (node (lf 1693419988130267192) (lf 9002803822876323872788) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 10847144912193109418018) (lf 1116998271643877440) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 516151) (lf 9372026952319524274228) (lf 516151) (lf 516151)) (node (lf 16577781927) (lf 1130531062167699512) (lf 16577781927) (lf 16577781927)) (node (lf 3522841) (lf 9076626843361478115376) (lf 3522841) (lf 3522841))) (node (node (lf 130304007577741) (lf 1144050653250650179) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874309) (lf 8855355999663247949896) (lf 57729796874309) (lf 57729796874309)) (node (lf 9298240007368016167084) (lf 7231790284410349322248) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3408201))))) (node (node (node (node (node (lf 1138821) (lf 3375437) (lf 1138821) (lf 1138821)) (node (lf 6936768500368374268044) (lf 6641602571436743295004) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12101424440460528091144) (lf 8855392028460266979400) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1957999) (lf 6124994647185017716744) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 3539321) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864357) (lf 7379508371979579588652) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 16845438984) (lf 14430134419) (lf 14430134419)) (node (lf 139104664576213) (lf 8707691942095406694412) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118209782145171) (lf 864786790463569966) (lf 118209782145171) (lf 118209782145171)) (node (lf 136902151184567) (lf 7527172397661583638574) (lf 136902151184567) (lf 136902151184567)) (node (lf 876647) (lf 1130494776001740822) (lf 876647) (lf 876647)) (node (lf 16712130745) (lf 101165002326036) (lf 16712130745) (lf 16712130745))) (node (node (lf 11745419399) (lf 1144019869408149568) (lf 11745419399) (lf 11745419399)) (node (lf 12953575607) (lf 7822284278442500816950) (lf 12953575607) (lf 12953575607)) (node (lf 66528037642341) (lf 12349300792) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490077) (lf 108863462883376) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3359063) (lf 1409359877) (lf 1409359877)) (node (lf 131403519221903) (lf 7379508363183486566428) (lf 131403519221903) (lf 131403519221903)) (node (lf 630859) (lf 9371900864724097204300) (lf 630859) (lf 630859)) (node (lf 9372026984762366017710) (lf 101164197019656) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 918820095354028164) (lf 3539327) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702591025301) (lf 8855301941074556616748) (lf 134702591025301) (lf 134702591025301)) (node (lf 14295916693) (lf 1130533258238197772) (lf 14295916693) (lf 14295916693)) (node (lf 9298262528114529304756) (lf 10067492886) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1286299) (lf 900818886352986164) (lf 1286299) (lf 1286299)) (node (lf 1548467) (lf 9150548926545760272430) (lf 1548467) (lf 1548467)) (node (lf 1990851) (lf 10403102742) (lf 1990851) (lf 1990851)) (node (lf 14020088513050675216444) (lf 7305658333195195957270) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 15637880999) (lf 1144024269602144328) (lf 15637880999) (lf 15637880999)) (node (lf 12953575601) (lf 9371864823832450269238) (lf 12953575601) (lf 12953575601)) (node (lf 15638241481) (lf 1130533262130511942) (lf 15638241481) (lf 15638241481)) (node (lf 3309863) (lf 12348686392) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3260771) (lf 13221666949) (lf 13221666949)) (node (lf 4362477615) (lf 7527172387765978988572) (lf 4362477615) (lf 4362477615)) (node (lf 100344827939107644646129676) (lf 9372062998708729348180) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13577312604388730732592) (lf 675618018826567692) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 149538950184968) (lf 954852741669879836) (lf 149538950184968) (lf 149538950184968)) (node (lf 93694038668630720082395158) (lf 9371864818334892130348) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16577650887) (lf 138001863786564) (lf 16577650887) (lf 16577650887)) (node (lf 140204444672215) (lf 1098979473678565432) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 19193643030) (lf 1144021519816441908) (lf 19193643030) (lf 19193643030)) (node (lf 4362575917) (lf 7822284277342989189172) (lf 4362575917) (lf 4362575917)) (node (lf 15638241477) (lf 137999850012710) (lf 15638241477) (lf 15638241477)) (node (lf 140204511707326) (lf 891795194960723990) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 1044936280432230536) (lf 1080980466318344259) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 97926681079912863791333380) (lf 8855337980866691924032) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68726792478797) (lf 1130538761970434152) (lf 68726792478797) (lf 68726792478797)) (node (lf 3408183) (lf 134153572876356) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355901063) (lf 3457393) (lf 13355901063) (lf 13355901063)) (node (lf 132504104607917) (lf 9150548916650155622428) (lf 132504104607917) (lf 132504104607917)) (node (lf 183625824469066) (lf 698140414741495816) (lf 183625824469066) (lf 183625824469066)) (node (lf 16577880243) (lf 666609716033650700) (lf 16577880243) (lf 16577880243))) (node (node (lf 46732801187861) (lf 900814494413422636) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 7896017207143898185774) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761931) (lf 747682760227078164) (lf 761931) (lf 761931)) (node (lf 9372063017957162926262) (lf 16509943926) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 11611185285) (lf 900825483422752832) (lf 11611185285) (lf 11611185285)) (node (lf 16980091061) (lf 9150503893848021368884) (lf 16980091061) (lf 16980091061)) (node (lf 7986798663) (lf 1130531061630828592) (lf 7986798663) (lf 7986798663)) (node (lf 3408145) (lf 9076590809066900946982) (lf 3408145) (lf 3408145))) (node (node (lf 59926403915789) (lf 1144031961552699459) (lf 59926403915789) (lf 59926403915789)) (node (lf 963880284776317062) (lf 9150548936441364922432) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 139104396091621) (lf 630578719991365640) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178821) (lf 16375513168) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3490125) (lf 1138823) (lf 1138823)) (node (lf 8707709974640019669132) (lf 7527046286976412385308) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13490512069) (lf 9150548940839411433544) (lf 13490512069) (lf 13490512069)) (node (lf 7584210991) (lf 8559964864919107715080) (lf 7584210991) (lf 7584210991))) (node (node (lf 3020136461) (lf 3391869) (lf 3020136461) (lf 3020136461)) (node (lf 93089501971846011145191444) (lf 9150395803058917769260) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135158341) (lf 1130484879725854732) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028053) (lf 108861046964236) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117659959222418) (lf 963865988708352046) (lf 117659959222418) (lf 117659959222418)) (node (lf 16711622837) (lf 9150485876150976970798) (lf 16711622837) (lf 16711622837)) (node (lf 1892581) (lf 1130511268676403222) (lf 1892581) (lf 1892581)) (node (lf 1121531563521933496) (lf 9002893894868871446548) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15503515783) (lf 954873083104755784) (lf 15503515783) (lf 15503515783)) (node (lf 17114325175) (lf 9298023804341949300790) (lf 17114325175) (lf 17114325175)) (node (lf 13282196222757368004680) (lf 107762542051396) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3440927) (lf 129754184122416) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630618117) (lf 3490135) (lf 4630618117) (lf 4630618117)) (node (lf 131403384938639) (lf 8855247889082935050268) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980235) (lf 9371909871923351961676) (lf 13758980235) (lf 13758980235)) (node (lf 1144045712696983726) (lf 107761266884616) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 918828892453707908) (lf 783715955829489692) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 6936804533563976614036) (lf 7527172396562072010796) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443416725) (lf 10403020812) (lf 16443416725) (lf 16443416725)) (node (lf 66528440377399) (lf 91268995219494) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1279055281468375052) (lf 954862082686738484) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1564851) (lf 9298239972726016966702) (lf 1564851) (lf 1564851)) (node (lf 7315726437) (lf 1130500274499485732) (lf 7315726437) (lf 7315726437)) (node (lf 139105000128748) (lf 8560081966206000955414) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 15637815461) (lf 963882476215304259) (lf 15637815461) (lf 15637815461)) (node (lf 869299194305118384) (lf 8855401025763917086774) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16712016073) (lf 13288824902) (lf 16712016073) (lf 16712016073)) (node (lf 3457325) (lf 891820483728162884) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4764803079) (lf 3211625) (lf 4764803079) (lf 4764803079)) (node (lf 62126769446957) (lf 9150485866255372320796) (lf 62126769446957) (lf 62126769446957)) (node (lf 130305886871693) (lf 9372026971011221946454) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057856689) (lf 828740406157443084) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10109185075051545919507) (lf 1080953531236483100) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 105015777091751) (lf 9371900847131911159852) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108003719927611542) (lf 16845488208) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905775308983) (lf 1071964472984059972) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 319523) (lf 954863182198366262) (lf 319523) (lf 319523)) (node (lf 4094074909) (lf 9298023803242437673012) (lf 4094074909) (lf 4094074909)) (node (lf 15906676901) (lf 1130537658029604902) (lf 15906676901) (lf 15906676901)) (node (lf 3293443) (lf 1098960780235767830) (lf 3293443) (lf 3293443))) (node (node (lf 7181017131) (lf 1135023662652096579) (lf 7181017131) (lf 7181017131)) (node (lf 125908377247941) (lf 7822338327135587500096) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129722466349) (lf 1130537662727225452) (lf 62129722466349) (lf 62129722466349)) (node (lf 3391803) (lf 1071965570347958342) (lf 3391803) (lf 3391803)))) (node (node (node (lf 73733) (lf 3195253) (lf 73733) (lf 73733)) (node (lf 3691421747) (lf 9298239962830412316700) (lf 3691421747) (lf 3691421747)) (node (lf 663629) (lf 1130504670667014152) (lf 663629) (lf 663629)) (node (lf 66528306159701) (lf 81373255860236) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 810733704834072708) (lf 954857689941966892) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524279136309) (lf 7379517380278345973806) (lf 66524279136309) (lf 66524279136309)) (node (lf 2056403) (lf 1130511268542185492) (lf 2056403) (lf 2056403)) (node (lf 66528440393785) (lf 9002686729286012026900) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 15369281669) (lf 954868685058244672) (lf 15369281669) (lf 15369281669)) (node (lf 9298023808193998979228) (lf 9371900851529957670964) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16577798375) (lf 1130537658700693552) (lf 16577798375) (lf 16577798375)) (node (lf 3522833) (lf 891803991053746214) (lf 3522833) (lf 3522833))) (node (node (lf 90673421238059478307602444) (lf 1135039058432458864) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1646665) (lf 9298239982621621616704) (lf 1646665) (lf 1646665)) (node (lf 139104396091565) (lf 882783601417551880) (lf 139104396091565) (lf 139104396091565)) (node (lf 3293509) (lf 135255768875116) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204363) (lf 3457359) (lf 1204363) (lf 1204363)) (node (lf 61026184060967) (lf 9150359765465805717532) (lf 61026184060967) (lf 61026184060967)) (node (lf 13490512009) (lf 9298239987019668127816) (lf 13490512009) (lf 13490512009)) (node (lf 140203907735787) (lf 91268592222216) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 95118293049483) (lf 3506557) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716973740181) (lf 7527091331768779194412) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135043605) (lf 792718755963994124) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461525) (lf 675621317495668756) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1543675913) (lf 1116988376039227438) (lf 1543675913) (lf 1543675913)) (node (lf 499763) (lf 8855355985369596788782) (lf 499763) (lf 499763)) (node (lf 1876131) (lf 137998776270870) (lf 1876131) (lf 1876131)) (node (lf 1007723) (lf 9002902902068126203924) (lf 1007723) (lf 1007723))) (node (node (lf 11879637157) (lf 963880284506996808) (lf 11879637157) (lf 11879637157)) (node (lf 35738222010417) (lf 8855337975369133785142) (lf 35738222010417) (lf 35738222010417)) (node (lf 132506789404873) (lf 1130534361507938372) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178789) (lf 8560172056890246201400) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3440987) (lf 9463472261) (lf 9463472261)) (node (lf 8781442908838841073806) (lf 7896026204447548293148) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928820162629) (lf 9298276018015710412876) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856913489) (lf 1044909887320621064) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11678113930) (lf 864780749122306076) (lf 11678113930) (lf 11678113930)) (node (lf 9002857884217955877012) (lf 9150485875051465343020) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 85222218645526) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440148023) (lf 1098975075632054320) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10537312397) (lf 963877534721294388) (lf 10537312397) (lf 10537312397)) (node (lf 1466539) (lf 9372080992216517935150) (lf 1466539) (lf 1466539)) (node (lf 7852630117) (lf 1130537657895387172) (lf 7852630117) (lf 7852630117)) (node (lf 2089087) (lf 828744800177422358) (lf 2089087) (lf 2089087))) (node (node (lf 12416589961) (lf 1117004868713644108) (lf 12416589961) (lf 12416589961)) (node (lf 614467) (lf 9150666024534118629430) (lf 614467) (lf 614467)) (node (lf 16040960235) (lf 130852286480464) (lf 16040960235) (lf 16040960235)) (node (lf 3457327) (lf 1044942872669454404) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9597689991) (lf 3342697) (lf 9597689991) (lf 9597689991)) (node (lf 11879702701) (lf 7896125283639350624284) (lf 11879702701) (lf 11879702701)) (node (lf 129756131049612) (lf 9298276037806919712880) (lf 129756131049612) (lf 129756131049612)) (node (lf 132507124990128) (lf 1071934786035892236) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14161207443) (lf 1134996726765027356) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 9371909854331165917228) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761481) (lf 138005085012084) (lf 1761481) (lf 1761481)) (node (lf 140204310323415) (lf 129751902421072) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1368227) (lf 1080963977066709046) (lf 1368227) (lf 1368227)) (node (lf 8389107741) (lf 7896107282434980642868) (lf 8389107741) (lf 8389107741)) (node (lf 9003074085041038983332) (lf 1130504673351368752) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3482023) (lf 130851950936086) (lf 3482023) (lf 3482023))) (node (node (lf 11745452171) (lf 1080981569252753494) (lf 11745452171) (lf 11745452171)) (node (lf 8412670170696942895236) (lf 9298077853035035983936) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 110016824881924623630630956) (lf 1130538762373087342) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3350935) (lf 127556637229126) (lf 3350935) (lf 3350935)))) (node (node (node (lf 109960357789828) (lf 3252619) (lf 109960357789828) (lf 109960357789828)) (node (lf 12148170899) (lf 7379481350381815316524) (lf 12148170899) (lf 12148170899)) (node (lf 5436448841) (lf 85221278613512) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867093) (lf 82472767504396) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 954862087519248516) (lf 1080958476085649452) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4362543157) (lf 9371765740242601426990) (lf 4362543157) (lf 4362543157)) (node (lf 137453047988378) (lf 1130533258775068692) (lf 137453047988378) (lf 137453047988378)) (node (lf 13872496543863466164280) (lf 7305658332095684329492) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8412526040113556504708) (lf 963875879145463872) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 532543) (lf 9371909858729212428340) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 1130511270958104632) (lf 16040911047) (lf 16040911047)) (node (lf 3408153) (lf 134151559610406) (lf 3408153) (lf 3408153))) (node (node (lf 103915728511141) (lf 1135043453861691459) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729796874311) (lf 9372081002112122585152) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307497500845) (lf 9530572808) (lf 130307497500845) (lf 130307497500845)) (lf 3293511)))) (node (node (node (node (lf 1597587) (lf 3424597) (lf 1597587) (lf 1597587)) (node (lf 11142328850567662002214) (lf 7895990175650529263644) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 128106595131529) (lf 9372081006510169096264) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203907735727) (lf 7231952413996934955016) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 112710479093893) (lf 3408255) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702322573461) (lf 9297978762848117375020) (lf 134702322573461) (lf 134702322573461)) (node (lf 12544308434414017740820) (lf 1130511268005314572) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9298276040563618513108) (lf 792716007319142422) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 153933104447496) (lf 1144021519413788718) (lf 153933104447496) (lf 153933104447496)) (node (lf 1007679) (lf 7896161322331974303790) (lf 1007679) (lf 1007679)) (node (lf 1892515) (lf 1130534358420930582) (lf 1892515) (lf 1892515)) (node (lf 2056427) (lf 127553281785876) (lf 2056427) (lf 2056427))) (node (node (lf 12416589991) (lf 1117002671837872200) (lf 12416589991) (lf 12416589991)) (node (lf 1441187619047702576) (lf 7896125297933001785398) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 136905372803301) (lf 16845930564) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326245) (lf 108863999754296) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 1450033) (lf 7379562406379015110684) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114947140) (lf 9371909876321398472788) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722499121) (lf 9127460872) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5435924489) (lf 900827138327379996) (lf 5435924489) (lf 5435924489)) (node (lf 31339772698647) (lf 7896125292435443646508) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419007622332438) (lf 96767426281520) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140204444672243) (lf 891813890819145784) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 19193643030) (lf 1116999922052169780) (lf 19193643030) (lf 19193643030)) (node (lf 2056347) (lf 7896026217641687826484) (lf 2056347) (lf 2056347)) (node (lf 7852564517) (lf 1130511269750145062) (lf 7852564517) (lf 7852564517)) (node (lf 140204310388927) (lf 7305793441184017317910) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 828759099600830600) (lf 1135019269370642508) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1663171) (lf 9372062982216054931510) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 1269840) (lf 16040943787) (lf 16040943787)) (node (lf 3391797) (lf 1107993268392165444) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10134610055) (lf 3285391) (lf 10134610055) (lf 10134610055)) (node (lf 16174686383) (lf 8855392004271011168284) (lf 16174686383) (lf 16174686383)) (node (lf 7449698375) (lf 10403037307) (lf 7449698375) (lf 7449698375)) (node (lf 16577896691) (lf 6124985642184786214924) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946329107) (lf 783720904101576748) (lf 1946329107) (lf 1946329107)) (node (lf 9076653869361651925158) (lf 9298276000423524368428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711852233) (lf 2056334) (lf 16711852233) (lf 16711852233)) (node (lf 9372063017957968363734) (lf 15570419816) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10773348923200854310916) (lf 1135007172595253302) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953559197) (lf 9371846808334429126708) (lf 12953559197) (lf 12953559197)) (node (lf 7047274567) (lf 1130512369932877872) (lf 7047274567) (lf 7047274567)) (node (lf 3358987) (lf 101166076067876) (lf 3358987) (lf 3358987))) (node (node (lf 26941055131685) (lf 1135024764781297750) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839052807) (lf 9150539929242110165056) (lf 5839052807) (lf 5839052807)) (node (lf 132507057873069) (lf 16846323828) (lf 132507057873069) (lf 132507057873069)) (node (lf 3473729) (lf 1108013059601662032) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13624254603) (lf 3408249) (lf 13624254603) (lf 13624254603)) (node (lf 16308920467) (lf 9150368781461153497132) (lf 16308920467) (lf 16308920467)) (node (lf 5839167571) (lf 1130534357481406472) (lf 5839167571) (lf 5839167571)) (node (lf 112434676557187077582389300) (lf 9076590794773249785868) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 712727) (lf 1144008874291871788) (lf 712727) (lf 712727)) (node (lf 106115288719541) (lf 8855301942174068244526) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369933) (lf 10403086356) (lf 8389369933) (lf 8389369933)) (node (lf 136905775554793) (lf 96766955749396) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10847144907794593103878) (lf 1116998268757762112) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8523341879) (lf 9298276004821570879540) (lf 8523341879) (lf 8523341879)) (node (lf 15503777959) (lf 1130533261190987832) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 101166881374256) (lf 3375389) (lf 3375389))) (node (node (lf 103915460010125) (lf 1144052854756982908) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535120437257) (lf 9150503904843137646664) (lf 44535120437257) (lf 44535120437257)) (node (lf 8855504637150434525356) (lf 7305577260705321746440) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3424585))))))
set_option maxRecDepth 524288 in
private def p33012 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14bc2c751618aea1ba48afc5210c5d457626284f6a2b722244265159842e05fa8abc5210d3d455637086210a55424e0349092a2a7154425590f4a0470eec8115151807e04dc889514f858a450a42bc7d710ae162a8a6c567096e0f82172c57b00ba0faa171c2e3065e0b92870c14d21c1450e0a79142a297053c160818121fa16428a4c4c907d5451e004800502154516002810ca2871584028818087cb0ef41f2514180c60fa215cc6c70d92043a15ac2b9064e0ad289fd0070285298626383e482270d2c1a283471521043e0898011021d1aa636490ba8d4719f433c8a608c0b1aa428986a28c0318142888600a27b1c4c27f809321a2174c0f6913b912a1ebe43487ae97c319e433d8be0a273157c2c75137839a087289ac55502ed0b5e16d82d7038112a625484f6a26711d4898c2510ea544be03d80a4a25b197c350512b8aa21a82894c2d1059a0d02893c38d05b94496068810ca043087438a9020a247034407a512181da0aca88fc65b223b16dc301511b80f602c288cc07b01511b9e32f86a48dc71b8c28d86e688930e242245117914e1f4e19187e50fa5445616488a10f93220c3e4511380f6029a888c12b024e029a241c4830cd521be445886ea21f01ec059510d82b2074c010510b85820602884c0130a55441e1da805507c11e6e3cd887190be21c2882c2750681440e02380f0a203055c2bc852aa1bf035c262848a90ef015c86f47bd90ee1ef287fc58d02fe43f6315884ca1f7074411950f99b060a1467d50f78932224c40fc883103d43d61dd841d007a0f5a879c52b0e3a199427b50f1883616c2440c2f505fa2e120b1c14d20ea058a1cdc37507351d563aa8880a1df0d2c39250ed87660f1a875c797111322243f9415f829a057a392c7130e4943a602c8076a1cf15b42d850e38e3a438a872c3b30a660ff41e350e38cc213da870c2850a6a00c40b050df83a2020405850dd8d361cc2057c0d101e102ae0558007015d436e38d86db0e8943661be90d781fa050a86ac3810289434e1c5871b0d7e1d12858c37521611a5e34b86870a5543461aa85d30e511cce38d838b0e8a15d41b087330b6e03da224c1d104b208e2221c44309ce112280fc4ff0b96407a867c71b07161d1a866c0ff0282432e25e90c9a0f21e3a07bc7190e621ccc32f854b0a5503ce079800901ed431e02383d28e9b005c00880b28e97000c3a6874aa18b16f421843ed80ce0fb23bcc8830ef10fb61de84cd0af60fb2861c3910e8543062a383d0a17f18e42ad8590a17b14d40af50bb871e1d0a85cc10d002e02ca85bc27d068142d613a82dea15f42bc05850b3808e03d2858c34b073d42be00b810ca15b0d9c1b5817694b7222442643a38746296c0498a16a15703440884cd399aa334c27b50a98f32213a853c55500920f523f7c83d0fdd429608590a3802e02c23ccc88b0f31428632f86e4a13f15c484e479f81a60d023a8c0d1008a0ab407a42238ea21e7a043c12b010d08861118221068141ee04180b28f1741ec3c543e7877a0f9a84ec3bd07d1426e2bb857f0469424e1de9092a13341b465f509788c642563ab87908e471c4c39148a38166005c08548179146205a849c57f07d106560ab8194a1230344085508f8682199c372508d8a421a82845c3bd07d942261de857f07d9421e0ab857f03294216303864290272274409485d90ee2172841c65f0d3d42061b3907f8e321cca83ec88b0fd1209e44e88268eaf1d5c40b47ad91221eb283dc89d111920be41f882ea0f31d54415507784ba0eba83ac7ef107a1e72839c35d20a141c63e088830f051d0e38d8742a0df1fa4445884ea0db04ac059506b8cf20d4439350698b6e17f244dc89b0c85419e3e08883112541960e88234a0c715bc2d8506183a217dc0b48208a0bf143c370505d8a361484312505b8a1e144431250598f0e225a82bc0890b8a414282ac5750dc1226e44d889d10c1219e3ab8866a0670d4c819504b869e412a829c15902b60d023adc4e70ede119c3ad8818a0a307441064ffd8e2a182c7fe504f8f4222243f3504d84a6093455a50258e2640923aec75d0f8a0b22825c7130a0619e4393504990c60e72823c7570ed603223c0c7db0edb22443c047598eb21db2822c16520870d8c103504186960d1c55c503f85261f6c3dfc8910f7d40f61df83c109ed40ee23f84bca0730a54816501da03a191a81bc253073d40d62e681eca067140c2e68728a06309d4816502f86960d24528488f911e22443bb502d83a20d8c1a0502b8a0604ca431d01b0fb51d4e38983550b9a190c43088630eba1d4c409888f20021ca2814c75d104e12f2813c21d06420b22812c5030e4d408e2a883d68c5b1e5c315c8890f4102e631585190c5902de05b800f017121063ec839a8fc71d6c3f1473b8e2a1cea3a4c74910821432810d0210e75228e43488a2a043228c3dbc8690f6d1ece44e87b2a03f190c394901d90c6406e448888ea033015c059500b8e2a402a80bc253202b0ddc809c39f20230514807c7d9201b22743c5500b8c160e1439d9009828a401e4528793907e1e4a802c89d1135400e044820ca003139c2334fff86c608227fec3790e760e7c7fdc89b113a1f623c3c7590f0d3fe604781351fef03247fac78111221d9a1d1c08f01222b0a1d0c3a3062a0e827f9c42d08a53fc617883730741) (ReplayFast.packedGroup 6 0xd41f98161215244e290ac275071a0b82909c36320a148463cc884f0b19483e3f8822302c1483602a856b22b1482e01d8076a41315040af90752389481e198820c87d301741f45205802e03d288dc22722351f5e01a91c502c212343eb47c78f8e0b228c0c62b22e645dc00b9180a2e715ac02a862b22e605fa901c579032945368a690e6a3ef213c83e846f21c916ee2be85baa1431a0c29545bb85b642820fac1f50b7647da900c387075d47fe13a82ae890709f424151fd83b214aa258c4b107b147ee28c85faa3f316fc8fbc07d03b542be2ba90aea3eb04f40a551f3886e43928f8c38f068147be02c9124a3db15dc845519b80a2466a8c1c533230547ae29886f30b1d439e01790e6a3d30ebc19382dca3cf14f48e251e581fe03f45ca51e382020f828f0c4ad07ad477e19282e6a3bb00f42a383d4a3b700f48d6c05d00ed1bfe2b786ff2359164e1278ffc8b23164c2828590a39b12c481151b980ba0f9a819c6f1206546a602e9060a32b10bc0435165866e0b9a001c0030f4d455602c90e9001204328a6d06f2279452e2b0817ea27b14cc2c650f1a2ca45da873c43921c9437629886f30b2543462a683d4a17b169438287090cd614aa857d05d0dbd429682d90e6a0d715fc1f550618ae20faa81ac57522a940ce2b0914aa03f1c4c80f4ff986a63fe23f4c5610fd1228e29791b8913b15848e6489186aa44f2441c05f214921ee02f90ae90f3017c451486986aa40d242fc2c110f514e631a853890b301548ca484b876a4532424c0552351211e0a690bc908b1c4c868483f8e324372399c733219d20f62a390f08e571c4c3954161829a05821e5c3b30795060e0a7818282f7053c0bd43e1876a0f820bfc14f02fd05f60a7817c8e7b1c5439e47398e2a1ce241dc25720c120e638990328fcb1c4c83547278e261c9a394c7130e511e563f287948f131f943c4477d8fca1df23b7c7e50edd1d3e41f874e904720fc411480f907e203a401c83f10051dee41f877a800720f400147f7907a1fda406c8691019200643488008ed721a43b547ff91061ffa3e0c8830f811dc644887708ec722443b1475f91221d7a3b0c8910ec1202644888088ee722743b940cf913a033a03cc89d00f11f1644e87c486b3217c1ac483790be21e22dac8590b691436425850c906b21242864833908e14323eac8450a1913ae41d84ea8fa320dc27547cf907213aa3b9c83309d51dc641a84ea86b31f541ac43238fa20c8a3b1c7cf0645033e3b880ce8ebf1dcc06740798ebe01e23a7c76300f1000e3a78002a3b315dc1f2517780aa45da8a0c3bd228144d60aa913489071c7424150df8782437a862c3bf2189431e1dd90c6a15b055485650c18776430206dc12901b519ae38e866a83b705640ed47418e361d023a2c71b0e891d1e38d874688630efc218413d824e04f20bbc15502ed0f4e1dd83d287b30eec1ec45c38e3e170a398c7190e611cbe38c872e87d70ef41f5428182b60a02245c3c109151cd638c8734a04b0d5c81243d587760f521e8c3bb07a146de2bd91b6a1b70e3c86d508780d2421a853c3bb214d472e19b833105bd08463188624830315840a791cb0301082e10583290421475e02e909ca3ab005c05251d3882e474602e91938aee42728c1c55d2396453a172c417077a131c1724a5b8b6e17ea3d0c55f0f42296c89c50318a9a464a3f9c38d20611f5e14180f48f531f5c3d447a1829e0ed43d087f30302460c1f051cf896a044287fc03921d1222e217845685970b2c1a0482b80ae01da3fcc00701691fa60a782170c7243fa24ad0fd0b190f262ba85b70a550f1e01983b50f461ea444587d70fd21fe41e383c907c21254248842709d620ac25e51cd8de2442c8e5d0fd0b1d42e602c90b8a1431c0485051c9858612dc5ca4a618af6298240ec8911039471e3c08398a38b0ecc1e451b38e1646ca8e1c14f0301466e0a7856123350dbe09d836ea2b3053c8ac51c1895a138a8dfc4b909d620ae4158883106d46f6031908aa37714cc2ad86390b1942260349088a37318f42c6514980ce45228dbc3bd00ce13341f5487b809a15a4377887aa36b04b48ccc3950295216e445885a8a73079429c843d233146ce25584e2a2eb151c8ba48738f521a043eb8872a2eb12b48ba47cd913a1f3419144118ae210428d8c363056d46be05180f0a35b197c36f51ab8a4218a28d4c2bf22ed469e01c807687d30ef42b8841907d121ee885865d0d7a21ec3d451a58d9e0b8a8d1c35d040d0f5e1dd83d6a3431444314519f865208ca8cec03700ed466e15f8180a3270eec0219192a217053c88551998b6617628cbc137029545262b883bd082a45228cac3b5058a45348bb9165a2ca1fda8c9c45107a9113622684f68823151c2085191826e00fc053518f8d7e14aa43dc7d710f5210e44588430a1946360a7804d221715a4885518b8b6e17fa208c4110b6146261d9802b0791461e2db8628a30b19242b68628a30712d48c0c2bb022145d61dd9174a2ff455c2fd517d8eda1e328bdc1d9068145e60a78569058a06028bac04722e945de0a7856b03011d863b08078a2eb106c1eb5173842602ea8b8c137007e02ba42bc8570f5145be00280150aa212ac1eb516d826e001400884ad01e145ae83e87f4a2d312bc15380f4a2cf1b8c3728575219d459641e87a6a2c7)) (q (ReplayFast.packedGroup 6 0x33268368cc89a8304ac027804d1a81484609380aa9ad703940b04d5d9ad635726acc43308a235848728d589a5b37440ee8203108e34b2056c127025602b26b5cdd1024e04ac0568dd1024e04ac6b580a7014a10cc2288d6103ba080c6ac90e51a5a1fc46dbc223108d35ae0218d590abe35848fb84752279317e6308c5f269a35aa62fc0c31b4236dc2af8dd1024e18e462f9363222202ac01180430082077469985352421317e2af804f011200ac8dd8533109e213483e888921da0f84219845f222248c4002910f18bd4d96888936388a2363a056c023005600a46ac8d2d08a2080c0565361800a41b28f1c62b1112478c8bb535f8a6643b29aec127025607f4052535b8aea18a2316c62d02bd4d6619d832b024e04ac05380ab008208229abc4ab0d494d5611380b6a6a713d4093812b015602940218452a6a314bc2c640bb80c202ea9a7c50306ae1ca29a6cd6108ba35729a0d0d52673403c1ce4c898a061ca2631cc63191202fc6664cbf89ea13c46668cd308ba332264bc127029531de3c488990e5131b6930900721b1318664b8c6d18ee4d046304c77992e31b406080bd18ed325e636932300ae32240608ccc98db4c8c64b8cbf00ae4ce4636402d806a1504016907521d9104e2099248a30b16dc8c2534ba0da33329a4c6830e613276012802b1939423684685fca68f0c0c15953458c5a05fa98ac045262931c663884010806363a638cc7707fa31c265dd06d19754d0e2908602a683030c05e8ca2a67f01543f4533d809e0f8299dc5b722014ce605f8d60a66f1a3c398533585822482999c5190c054cc65068091155d4cbe2a287090b61492e21e840121d93506664924b1a814cb60598238a65701348ac53298b5a108a993c37707394c96992843b086e3272992cca3087a363a991d06d19b523ae04888eaa4234844423532181fe050241fc367107d4c7e04a8134a63b17742f4852aa6370db4980907f0d064c3a98cc71f0b7a13da98bc15902ae08ca98ac2ad25f14c4e0eb8238a6230eec1df8452a61f179c2ed852aa61b1a2434c852a83df07340f750218a36143c35241ef84860e0c30a902083d707bc18c81eaa6170d4c04781349f973edc71b83f51f954c261ff83fd1c814c1e7e08e2f08063f12982c68f26014c0e2dc8430a6030db439852ff88fe12727c6c2450c1a3e3297ed0c509ed4bee29086a6a5f3154c0bb46c7872208ee3638744846f08ec1988236a5ef187c97752f5a5ea2d6c1798b3aa5eb0be41758b98a51b06148e5d1cb046949a639c926925194bce23692c0a51b0be494652f18fc613aa977c3910e8d4bb67fd8738a5d720343c852e98cf219ec60452e7839a090c44852e5890e036a971c36120fd4b461c286bb25a14b868db906b05bd4afe95f8892a5bf183496ec3850e754a2e06e928aa48b152c92285fea5b713fc39452d98e2a1ad413791170e714b5e332848aa5ab199c92752d381ca3c82968c105227e1cf2966d2cd04391b263648744a59f1c543898c1ea59b1e4c3dc52cb8aa6153c39a52c986da41fa422c4ff10894b1e19081df05214b162138444a5871a44398518b8a96462a960c3790c16226a95fc81f09394af636986d9257717ac2ef852aa5730de494952b786f21ce2936c89924d94ad61a8867d0e4d4a661b5838f20fe1d143a385e325314a0e1b59282a5670e1494a52b182ca0aba957c27505654ab63ab8466a5571a3c95052a98a9a0f5a953c6ab01f20b8a92fc4fb0df2497c39352a590c61ca2951c4ed08ad4a861b58730a0cf0d448338726a53f0df408286b7253b051c164929b8f921e3a94cc57501ed4a5e3c48824910f1f8c44352958c161cea949c6b30e714a461ab85030b8a1ca2947c16505614a3633d86f8a51719b41595289865e0aca943c42708cd407e23c901ea50b19dc33c8b54a50717bc83f526b8d6a498433b926a9137226c39d5281a12a119a93fc38520121ce293ed0e30d4949ee30a873aa4f31ad435d8c4aa4ef03840995067a0ce0a4a93ad01b0fc949ce39d881708cd49c61988208a4df13ec33b8726a4db19dc812526b8df249a63aa88a0a4cf207c24c44a5894a13da932c6bb0e71498e08082c8a4c30dfc35a8738a4bb4974220525f8eaa224a92ec80d0f0920be41788a4a4b7203c44b5259886213da92bc76d0eed49562578604a4a703e435582e0a35306141194f278eae118a709c06707cd381e3b587908097012c709805500a6381a709c04b1c260144705404b809601340278f26805b15040164419883246a2928c56b02fd493e0698280a1471bac2c8411580be428c08a524d80be0432925c22f017549260319192a3cf125c8f343c785760f1c8e1524785060582922c5210d49040e081874aa357146c8d552338aaa48ca921c4c921151f5e2a087d6a4830d0491fc663050148f602183d2a3c3103c8f0523b8a6a00b291cc55500920f62862c07f218948de0ed8340a46b14d42ad8639242200b2919c04907ad130626084f6a46314cc91851cd808e4732918d1c521da13e423f8445245f20343e751598aca4562915c287245548b62a090eca45714fc0b045c3885a170a914c27505c1489e1f79208a44b017c88747f98ff201da911c64107ee1632910d0ed20de1632016c02d03c2057a90fc033050a058290ec051057e470a90dc4c92371486640f87d0a42f) (ReplayFast.packedGroup 6 0xa429e6c1cd27814f2e23a80caa7930cdc19482b0a78f09e433553c584ee00829e1c363205a414c13c852aa78343541c092cc98ef0d542818c7726fd4efe3bc8122a73f1b649cf53bd885a10bc0ed53bb89ea4d4c22b51fda0a647f41a053b98f020e82448c24d11214ede0b281c28b5316a432c53b584f20d029d9c5130a1e1b929bbd377056d4e9e1b193a6a7634ce486c53afa01e0e629d6c04307b14eae00b8110a7531994295503983a20d8c0139039040d020604081daa74f082414ac29506814e96076813ca747188c29553a1848e42c29cfc6d30a554e76049939b88de4b129b9c5d326e54e660ea85c2a72f0dcc82453958fc60e729c9c37702894e463b69108a71f0da4051820ca71b187c12d865291230d2c422889111320c743f1839ea7171e547235389820a050a80ec5cb08f2407496d538791321f8c865538586c603b49c1c0a302794b6e2e592daa70305b40e4537f8a064c2a9bec25f26a2194a9bdc8390a06416498553798a564dd40c982dea6ef0cdc10753758d861b342955373812607b29b8c7b30fb14dbe0b281c8a6db074410453518c32187429553478ac24d42963c34d258d485e2a09216a447157c911514d87fa4532947c695268d46a612d91a8996f14c465b4c9d8a7e327293bc34f24ed48261b1928e8e2f00d490445b58e2e16d298fc25726d94ad61a9931ea4cb0dfc93245df86ce177a148c3570521494602a9250a3cf13ec95a51e18066479a2ddc4cb0b75368602391e094c30ef4530484b80a6212a6aec54f1b410a7e14f8d5c8963154425851dd883e4772835c06920d544d6024913487930e2c86783c90e894db61c886230312419298fc501263d4dae8539031040d4da60c5805703854d1e13a80ed268d4d9e1c28738a5170d5c281876d203604cc9459024a6cb13ec071835702654d8e0c29126a69b1b0c366931ca5db0de435992ed21954d2e1c78744a4630d1c1268398a45b13f4985521fa01a40140a182c30e7144262809108a353062430e9064a1970bf41d0502786fa0bd407e813f0f221e3c3db87c9204d41d68658142a09f051470380ca9ff303fc0a14edb84a23fe2751c38d2351391e21384f909d5177e348873489470cdc193816504110bbe1a5926e8523140c09a421f87160e4457c90d50f1e1de43c887b7016e0e3c5c2896906e2087c0a580fd052211bc5e082ef1c8e028c5508243039a0874303845d0e82298475142ef87160e3c5c280fd07222be41b88325021e132c26c87411792181c44081230242030c06e821d027a07340518aa085230e3c199871b1d4a043c265915d084a41d210fc21f07160e4405b8af921aa1e3c3bc838f170a0c940448291094602fc0a5813d01ba03f408f4291843e0e2c1c88af921aa1e343df838f170a0cc4192823f04862a848229283041a081c5a28bcb0bbe0574137835117920bbc33c829089470e2c1c78b85094603f475244a387160e4457c90d50f221edc1c783710946087430387410996043a251c1cd1542099475a421f87160e4405b8af921aa1e443ab87b70ed60dc4199871b209e2f1c23a860f0192119c234821f0112109421384f71782484439f8edb08ae115442c918709463a9428d90dea423183c771518f812245fe0648765229740340a244a9808e12a495451118bf241fa884c091026942661c8861f0e85177e4b289690bd6177c83685f11782109c23790758e8a1d041b8860725020512836c6c5231d413e827824704962f1a827cb0d04a62be26dbc32106e60af41cc4db386e609040e6839906460af615e82189b43010410181769b1f152c99d4d8b872202da6aec0d3247d3516026914a8faf41f43cc87d68963011c2584d4180b242aa699c4c70dc533362db8cc98aee1892662c54b22fd32de2ae86ed0b1d32761468160991b06ac1594495892a05fa642c2bf030131c62a08c70804f009c991805719b531c601a8d40804f009c6424c5f806a15040af40ad8be2029a013cdd1004e02b41f78cc920623182056cc61015a018c88740ad804e0fbc6e890311b7e0ffc6624027804e36bc63080ad221e33346b940ad9ae6018c6664027815a3514012802718be32748ba8c8c98bf37446388d45005200ac65b8c5f1a6532de6e88c71024e04ac65b4d459a8a31846b98d5d199a3596030910e9abb0cec1998235016e33326a2cc611ae6374405685430b6e19246ae85fb0bfa080c6b28dd10ada19242db8629042635141178ccd818633326a2cdd10866013c0618d4526c64944827922c9acb030c7b04d5d9ba2318463881270256029c2fc80a49ab300548844d41a1da41d40af4d2d86661d1a664ccc907ea0ffc6d04cc99b160fe46c74cbb8a82487a638c005264502b60368dd118c202b41f7903118e232ea056c0ad197735940618db298bf114488840ad815a317c65d8063199932ee056934a99670c140a540ad815a00140619098815b02b46308cb31ba2049c09580c3014a34b483a8d589967444463040ad98c2374406180ac98bf318462f8d5d1966008c01580c326ca3742659cdd1024e04ac65980c3014e029465d81dd04061fc46db8f60997710cc9af9362996f080c0524cb39ba2001401f8cb7242210cc659907d26be030c9b14cb7808200fc00281dd19661e644238cba9967350409487f51992157c1f084b520da04346598117196d))) (q (q (ReplayFast.packedGroup 6 0x55c0e0553d860e0ebaa9dc42708de119aa7ac0e729e954e61ae82632a4144560809114aa6f09ec1705535aa121f62a99c3792a630be41ce552f8bda1cba001c3b50005545e8069516aa5b16b432d5511838254440e3552b8a024e6aa94c38904ba549e18883aeaa4b0d8439855238be61a34397542f871e50ba850d07f0e6217842f990a0aa430e1ca8fc305075d54762b8852aaa371a3c3975519800a02d2001c05500064942a8bc7d92461472e1c6818504ba0c14a708793114a4d9c96e86ab0c0e472aa8acea3066e4d8aa61d4c30f0540ae1ab902aaa270dcc918551180764be2a87d5032a0144561bf86bb222a4992846c54b21195436336870eaa17064411942d985b208caa84d00d29c1541e82b95058f1a5382a81c7891132412aa80c50324ed53fe1a784fd01ce04caa7ec3730739415e1ab85030eda406c82b54fba8e6416496d538986fa4e2282bc29120ae1ca2815c76d203640ac1449024a53b041494e54f984c2510aa7bc5450d4153d68388292912f225c3c392769c9b140c1ab8e4d052153ce00c800b014d00fe020803f055d52b6a5687d8a52b0de494a4c8d991a0ada9d1c621274553c61a381eca9df03f479954eda21e018c02b8422a9d7001407854e9801e001405454e78036003405254e5870a050aa71c3670d361cd2a70c3850289537e8a390e8a4b7110c92d8844a9bb403c86c54db89ca12f2a6cc54b0c05535e11a823703ae4062a6ace07027d523629085190dc905d62a585fc81d703ac0ba82b4a2771654a46486986aa09442e6886922761c9294dd29b058d534e96e9009870a40226b2c2391aca08d298bc0b3262d534602b910ea99f153c2fe4693831208da342c2750d261a149bc517b8e3e45ea44dc60b08ea226aa66c38906b60eba9dac71d27694b0e1b392c28faf0ff489e87d7109d532e32f905f0d3d498e35b926282d70d94075816aa9930d1c1cf51218d364482a63c5af00ed53163c794c38ef20482a0cc0932831530633680dd25fd494e1c2900d200a494a364c38f0d9152fe1578553056552f60338110a97702dc76454b9a01a4c82966c243039a0e0496654b7839a5272966d2cd028952d61aa926ea967229439e54b18382072402d8194a77b4ef41a054af84d2525a407c80f088952b68029366a9574fac0f654a982f20b7aa53c379073d529602f810aa9471bcc76f54a190c60e7aa4fc4fd01c61282a2dc0e328b5527630793c0a9370e048a554998afa1b82a4bc38b075d52562d5865a857b1e343c887630f6e0af2726c7891c99031604780c4a927152c2a286509bdb02fc6f654918efe0e0c8a553ef812e07f49f78020a91f11bc064548d8afa1c3aa45c7810739522635b9074a90f074412b8208a4af495c092547f89fa51faa42c04d2385520e1be904ea90313f41a4947f81c604ca248c4910ee149c693883aea8fb038c97f547b871209641d754798a3a148c31254078d5603e4a03518f88f2463aa3bc091026151d627d8722a8e70d5c88453bfa77e1e3aa38c6b324fd22861ab902a8def22843aa82f50ded51be07e8ea6a78f12143608685278d41d623f9074a27f0e1489f92dca073171481c546da01a04faa35c3f31c6150f61c2943ca8d30c2c1d753ff86ae4ffaa33c27505b951963c78071277d518e70e8eff022e3ccaa00d00d21b13ad61ab85032801393644c872a815b02b41034deb9bd6393405f8eb4a8c31a7c158545f8eda0a42a2ec56f0dc1516e1ab902b24db1e2493646458b121912a2cc0ff1d4d03161488ff50189515e1c29265020a44faa2ac381287d514e94b92fea8a30a6c1a0544f8f8a1dfa0b8c36302e203ac157544d8c0e1d1aa25c7370171512602c8110a88f032c32294458ede21aaa21c389075d50f68328607287951061f7858ea407016c901543f8c1a50f60a2900725b950ee3e28774a8730274103543781fa0b22a13c6070439508e051942282e709d40b987f30e3a509aa1ac37305e20e723cdc79b0d0109de13b82b0a8670cdc15b543186961c9aa17c6db0e8550b63489300a59b1834966542b8fb20e82a14d1c7025d509e13a87f3071a1c7c9bc542586320e62a11c16504ca082aa10c69302da0ad2a0fc26502ca17c4105541d88ea45faa0dc8092735506623c917ea7bb4f748845417a2fa4422a0ad03d01ed504e8be814482d705ac1574ff781223fdaa08c4750191503e2f6907ea81b17c4104540b869244229a2c051268950269ca88a6a80f44fc9b35253a6ce494c0a150478eda0934823540582b64f1290fc379243d500e21e8f94a8031ca482c8290a7ff406c3b6850305221ca404485c524254ff619782aea7f71c7c0ea834082e70d8c0b986930561487e4468899243e4e52823c7db073d1ec682387908eb31d643d853f9a7f20f7427484bea7f311cc1ee8462a7ef4f841cc53f58b5609940b281c08f9b09b43e653f3a0361ca2816c12904ee40b29f6c50306ae4fb4099525f8cee497a9f8c84524b64e729f7c1c100b607229f6d05920494fae3d78784a5fb028c97e53e9817e048a9f3c69f05654f963d9877ea7c703a40758020a7c3403c09f53df901a4e6a9eec781073d4f6e807839ea7b30ddc17e93391ff144861b29120a73b13fc2e9939ca7af11fc72353d58b6e08229e9c26b1d75468628791a0a7a3040409051af8bf600fc8d753cf8112) (ReplayFast.packedGroup 6 0x37366e691bb1b2943762a785532c8a15846a58d4f0c7a4372b22c8a323d6373a108c71f0e365914b2396532c9e084c6c496511a7e592c89e8575042159466d892510f4e1fdc88384b51b3e015438d8533227a58e444e86310dd642bc6f0564faca61c6cb288d772c9e44f2b29c55f0ac2350ab28c71f0e3659442ba86270c6244f46cf56519bc21c6c37885912c9f18c405c564b9a8634fc6a886f12c71591e38f871d02aa0eec2aa852b0ab215d4b238d3d1aa21bc42c886411a8d591eb2380552c9659366c29153196e360ab25d1eb22a6376c81996498c8236eab23cd7923d6591ab22d6451af2350c6d48565237647ac6c69647a2a636aab22cdd90abe18e48dd858d0a62367c22e91531b75590e6d28d9307ea31eab20c5330a623662b1fc1e302bd58f60078430ac770c34a7c56398a660fcc89c56378ada15e40e1429b8536493ab1ac5610b1d12562b08494ac670ddc1a283992ac21f62a59c38321aa18543c994b285b30cdc16c563181c6530ca3f42a1871a0a82b17c2f329f958b61c58744ac5703f486c82ed2989058e2a08162a8130aec8bb4f21850a0a1c79051078ad6441a95bd409256d0f2e56585d31845058e0b183caac533d847f382871f4d53ae00894eaa4e30d74938562786c21cd28bec8a122fa050ab12d27722fa3fe288ac26f2229588ea9a83a0ac43093ca64561fa8621bbc1ce561d8696093c2e692a52991586e2f6951aac330d84a0756178ae20f92a98c38525254b7e1a29530a22f1c540e6911725bd4afe8f3867d257d51de2809476a7eb0c3c9fa55b986d656e293dc38324f54a3e1b2928e993b00c464e4e1d84fe3872b0ac33b004e1714195820c9b6700a47b047b98f7236ca3d0c0550f41460602f9180a5b30dfc96c50bd8b3642f2970c06725c149a61bc9268a9170d24a45555182525542b00c4c92c01584e1aa8726ac230d4c09a560f864a0b82a45d48b026957ce2a395f2ac1b12b4229560b89560acab04d0591089581e1bb8ff8ac0b01948925003a5160a4419b9002ac070e4c1a04de3818603046f1560180ce0faaaffc00f000a0292afec57f0a554eb622893acabf7090c5564a83848e093454155f9802e002405455f182aa57c2afbc42307760f3429553a586ca4e92afac071024557ce02183d6abe3056410454a78696529aaf7c54f0c0557b62e28026abd744f4837935e94f3091c53c51578a96455c30155e98a8a152415855e78a8e0f5aaf2c6b50d762f9a411c8230fc1578e35a8a369bcb379470c80c11c454d0e2899342a64b055499255e1849a091c46f53338a1e4ccaaefc10f01b51a7634e82b0a807500c7d1532582ae06fa6e8d3251ba157762a683d0a75b15349d655db865e0c9415b55d986960e72aebc37720210a869cf8742852b0a8414a51f18e3609d48f8542ba01a50aaaeac05f00c2519aae9c347069623eaae8c24315f94f161b2812720a64f141a055cf8a36143c34f546182aa056ca3054a186965284a1854618a52145ca3055a585de0d2c82453e78566197ca5f93e6a757003c9d55561870251b2a6dd4db0fc9462e980918b25911ed61c280fd0f6932261ab876d20360a4464480892ac1562607f94c51ff153d633d94f48f6b4a6c86c421b8c1a09bc1bf8715048a56240e6889f0f1a1ed439e95a504354bee2a592fb0bf557363ab953aab97049ca0a55c981fe4efaac7c37d2b1e0512a8fc35f2a3d571e17a8122ab8b0d2c80b55c38aa61a82ae0c30506160a026acd56b1ab214aa3fcc0570ff150e62a78176a8430c3ca10416782ce50e2adfc63b1f1156f608c8f1caa33001ca8c55bb800e001405953a9a07a4ea427b518f8702463a6accd59003602c2adcc5f50d1a1cd2adbc66705014a76137837d253956d68b98796a7070da49c155b387060512ad8d0952a7556be367810cab5b0d84a9ec3872a7956ae13794f4a66f0d8499b55a9868a0a4aad3c045040d56961628142ab4707f413555a19aba0722acfc34b0e5156663609598ab3b121427b46cb8d821b2c95d559b81ca0a4aaccc6cb2639565e26586e8a1e715ec8795595807643a2ac9c0e525fd564686c86b52b1f1e3c3e49436ab1b5424446558ba2962232ac4c1cd069a1d8aac3c5f1271d50de13782ed286d561630a953aa2bf146c8af558386124d8aac0c08928391d663ac81ecaaff0bb41495205800e4812a03c38d030a0e149b1940705bd52a63c687910ec61edc13694a9043155f682d8a5aa2230dac888557b85ee4ee493b55798332081a050c1670141505ea0b8144a6930dac9a4557785d64eba98bc01900264c5aabac6072ab155ce1b58340aae305a4105556f885a4d6aab6c2070b6e153c2fd54f5869e53d4a7f556b8032004c0585569810610c2ab3c017002202d2ab2c42d09ed558e17682c8aac317141055071a0e249daa7dc35729f502860508206aabf0e2ca93550784b20d74a83555d870a4ec2aadc257030a0e34a1e555984ae06141c690649c3b12243354de99bd2387474080bf1f1137a6aac80c1018637a2a63d4c7037d556674980bd1c7d555e18981c0aaab094c7fe55539c7e3c7408b8f52aaa31c7413f8340aa9f147c2928624aa9b005c00480a6aa9719f427d80e520cd55261ae9528aa670d14a995547848e4f761a493dcaa8b0d4496d5543a9fe41648f3554185ee522c93b553f82aa)) (q (ReplayFast.packedGroup 6 0x31f44aac52f0c66162a439c71b0dc61bac2ac91c30c5621340d780011a5221cc3188955023631ec1fb8c7892ab00042c8811b18f521ce38d887315e62bdc3058dd890e71c6c4aa8bbb0c1e21ca4aac61510e7046c63f417d86720cd416e800109de071c029817d0b3616642ce856d0ae2133c6f0833d066a08d419c82dd10e632544aa87a515ea47246834af58e360b0442c8b9d172e2bd43068d1e992b0cf419a82350e36357c6a18da90582085c57a4955867a0cd411a871b12aa341c6a682c3096e2bd45da860d175d255638d82c112aa347c57a82171a112bd657a8af10d662bda4aac2c10e3612dc5da8baf0232182c8ba8cf890e70cf419a823506720b746ab8d3d1a1a35e46c082c5096e34ea3d2cdb10827367c1fa8c8682fb055419c833505ba00040e3854900a61c7c38e84ef237614ac1de84cf08261c242d7817d10e632546d887a507ea343c6bb8d99096e217a3d2cc6f18d20b0425b8954882713bc1de84cf06720cd416e87a502fa21cc2098c95990636b41fa8d9a88271c6c20982c1058a3432439cc6b1a860fd469f47a5877a0ce419a82dd07de08446aa84ef077a133c38d8de10582104e4b189550d662572108cd3d1a1a35e442c8d8482fb13bc1de84cf06720cd416e871b129a265c4d386bb1b0a354415f8d2480a71c7438d856f0e0a1b82000c19b035a06c4000821100a605f41f782e5197246ec91984ad082635e46a08d1288270b9465c84ad22a60fdc64a84131af61bcc67d81191a41104e2ba84131aae33ac08c8d088827594c3d2862b109a104a3d2c8730f4a341c08c8ce890e734f46c0965522b11e9602a88491a12456468f4673895e1a7a209c4130b1505f6029821100020fbc0d8819b02fa32e427784cf00760cb419c855524660f548a9848d095a0acc0bb93830ce63614692811919f919ce196833905660cd416e86731a7a34346bc8ced058a12dc59f80e1146d19ceb2986731a0e350c6748d4f058612dc1448b3e8ce71bc416086731a42338c68985310512197443991768ce71bc48cd87a5106e19cc25b8d41823233ca339c2c10e3204645d98b3f0d7a19cc67d4d3b842e2bc2669c5551b4133461788bec9983362465ec6f11bc132e665c83f707fa363265ccda307e6364264ac5311b75104e31c8dd8842306d46e5417d800201741f7920a82f71c7c38d964e80a700041f79594800306d4000805302f63692029c001036a592c31581b11afa066c6a481ad1ace014c68d88890e3601549289177220e456410982bb197a12d48b08dc482f700040da8cd1036a066c0d681b10002359cb25862b1afa35240298d1b07da5942029c71f0e36014490e82bf22b215640bd90dd1b890006b2588890c5606c40d6819b066a0ce4660800105ba014c2b082111a1a32e42098d25058245dc0be8d13042e105c9248d1e88271c6c1728d1300aa49448839159042612d48b08d1e8423158438f871b00a248748a7817f22b236046c282132c8d014e0cd8339066a06c400082dd2c96222438e871b1a0e0844b298d4300a6212c1f08d51096a1ba42ba8d4d08ba351a108c03b00ba105c03b4001833606b40d8964b19820844427907d000215642b084132ca500060cd81ad0362592c660862b0e3a1c6c0008c9502fe470c10982bb197a334c66cc57b099a1ba2669c8890c5645648e182bb02fe084c279871d0e3613bc66c86e90aea220c6694cd9896a0f844418cca997b0aec0d88cbd1106330a65ed64b0c56442c4418cd8992b00040cd964b1112486c6a183e1096a42e465e443d8992384a209c339066a066c0d882e505be0ef438f871d02aa46ec2958d3f0aa6353c8f08ce909923502000c41305ca104c0cd81ad0362592c660862b0e3e1c6c00080552cae10f464a82172c8e36a264ac17d0576220a21ec33d0e3a0cd438d8213046a05f42ba82bb2b2d00060cd81b1082600040d6964b19820844427907d067a0cd469d82350aea46ec69f935f0aea46ec69f8cbd00b21c7c38e871b02aa443c0598625192a006c9a8843d0a9e352a69dc0b71979104e0cd81b1082634ec65e965780aa332a69dc339066a34eab2acd7900aa34f2209c4132ca30ce419a819b036234ee16f88788827104c0cd81b1197a33641608cc288270cd40cd81b1000206b4b258cc10c561c7c19e871b082608cc69d8cbd042e593c66a4d3b82fa32f2209c3bd06720cd40cd81b105be06b4b258cc10422213c83e862b0e3e0cf438e81551a7605f444182350aee104c2958d3f0a9e351c8f98d4aac9f15dc3174d3b84260ce419a819b03620b7c4414cc18c5634ec6ab919b1a1233046b882c122ee357c90dc417243533063158d572336342417284cb1abe4604660564b836206b40cd81b50e321f9c426964b1ace34ec6ab856123d635bc2a9964f1ae2454c3808d5b210614cc24691c5095e00cc675564f8ac247ac6b786f10b1e14cc8a98d5aac9b18dc6af85771ad9592e0da819b036221341088dcaac8f15d431751bb8e3e1c740aa83bb0aaa14aa86ec2130c5d084638f84f30e3a0cfc0aa8211077a43742aa90f30a5615642bb964d23d646ec37891531bb546ee2c890bf0c8236e286ec71f0e36437469e8d770ac246ec89e8d810c62332286ec3bd0e3e13cc38e833f02aa4374879852b0ab215dcb238d971b361bc485f56478a6646ec2c786f11bad) (q (ReplayFast.packedGroup 6 0x213483e862b1112462487683e109f211fc23784270fa241e425e918d1a8d05fe1fd855f1a7e05fc2c7859082ff0fec027855f109a18ac444817f23860f8410982bb096a04546634025878e01240008583038e36240258155004a34fc02683ed231a18ac426887308063642439c5612066163e8b1863118e636521f6cd8d0e3a1c6c6cd8c69099a15ec8db852d0dd20fbc15d8180804b0f1c6c4804b0a661004439889d004a41f4427858f2c6a594c1f68d50804b012c6c483c710e62274200802518d625546a791e119d1255620085330e3a1c6c02681810576047466c8cf2804b14cc015840121da10cc8c4848d009636241e38873113a1c7c38c804501a225540268181057603d4078816d02ca180c6378da7026e00946504c6f899252f24aac0d1008a1c7c279833f02aa350c6a883bd21e605b407a489d880214cc19a83390d56157416f858f109e213483e862b231a350c6a7806723c233a426490aa90e71004299871d0e32154c44e855d0b1e213c426907d0c5646248c6848d0d4e0ab4439489d8aa61004299871f09e61c7419f871902aa22741de852b21e615642c7884f20fa4624635848d055a1a9a44ec4010a661c7438c8d431b5a58d4427907d2312123444e43c780923624025871d0e321c6c0aa86eb0de21bcc6ef85530d3e570c24682ad12aa0f1c634840123121f9c3158c6b09961b8c36f82bb0ab215eca428d4298d7047467e4c698e3e13cc19f8d9b1b1a0ef487949558a66367a1e3c04b00921bac6c486f31bbe1c7438c95c3055a21cc1fd804f0de2157c37580f90e221c6c6608d9f1a02132c1e386e2809301246aa4873823a33a2024cc6512aa46ec2aa8d8900961c7438c88730aea132c02484ab113b1c0434f4049a376156402483fb113a47ac4269181023a32d244ec11d19f501261fd91bb0ab2155402480d1095a0f6444e8dbb0a621bcc667805f0f4122761fd889d109a47ac6ea8637017e4d1c65584511b9d2276315917705761174088805f19a921ce4aa8c6507b646ec0008583038e36242c08de107f6013c38d889d206614bc298863118e602e46e78257262a21ca632c001190d25568dd8555077600042c181c71b121c7c279833f066a0ce40aa895518d631d4879857705be320c63f82c118fa0004196833919a6103c6329233095632046468289226a09945a049559b6236240008583038e25542aa83bb0e3e13cc19f815521e635546f0804d00e240ca57ac4ab1b5525568dd863118e625546a18da7009a14bc3198da90aea36b444e83ef246612b408e8cf292ab46ec2bb895519a6047467c49558c66334c439c11d19ed0846589860b161905f638d94788097000438e83350e360ce416e817d035e012c6378d3d1afa34342b082111b0a25546348d7715ea31ec4398d7895eb14cc38e871b227a163c31886eb18e6415457a8d7e98f7158402691e3109931a68dd85751b0205541dd871f09e60cfc2aa90f31af22bde22e8d7a92ab10041fd8d771af215ec8dd42118002012c6378d3d1a1a05f40d78d7d065a0ce48a7862b109a08444aa83ef08020fec6bb8d7919a644d4b05923292ab32dc6c19315022e33b2108c17d035e012c6be8d3d1a1a453c315884d0f4641f42b0800118de09940fd81f91afe326c0128d7704220fbc1fd92331af212ac6348d831b021bb44aa42118a5e34f4686914f0c5621343558561042216346348af58c663602012c0250a5e492a025c17d035e012c57a8af719e931e6255869e95ef05f40258af518f232e457b8c730de2157457a918d0c5621344aa8c7a95ef1bc457a863119d616441f784011b3e48cc08d8af699d72134315918d197131e6025817d15ea355463c804d2066100c664c11b1a2d31ee08d8d1c98f31bc42ae863118e631e46a58d071a9a14bc664858f109a22244258c7a99930fec63dcc691a8531e63188c730de21574026910b0c56213408d8d1f1a3a458c1fd8c691a2531ce38f871919d531a638f871b19912bd60d7800118f631ac63486f118f231cc63e8c7f0aee31d457a885898e7453c315884d00a21bc42b080012066162c1f785330a6231cc64084ab246531f638f87190c6218cc63e8ceb83f6533a63cd14f0c5621342b080010e3e1c7438d8155237631cc29996390b1631d431883bd0a56153c63e86330c4a31fa025c17d035e0ce419a82dd00021c7438d804b18f2320c439c57b10e531e665c8ceb0af631e2675c04d077a1c7c38e871b02aa46ec295852d0aa633ac67a88731a4a376c3798c8499eb046c68d4ceb8e3a1c6c67588731b8d33ae38e871b0802366c439c4c70dd1012e0be81af06720cd416e800110e646ec025964319d60fec2008d8c99d7000457a8c748097012c38e871b19d633d463d8c6b190631cc15f86e10a661bac0c04cf5823633ae38e871b1a3634946898d0f2ca61ba437084b50dd60f848ad963890e700044398c6b1973046c6834873800221cc2ba8c8318f3046c69248738002012c0be81af06720cd416e858110e60afc6944af7823a12b467148738ab206bc00091c30f4e1fdc43984b515ee344c08d8c7495ef00041f083ef15ea0fec68d9643023248cc2568cf495eb0fbc0008c7b18d20fcc08c8c7318ca12b491948738ab2470c315884d0a1e06bc000871f0e321c6c37186eb1b6234a4439825704be17f408d8c7b18fe) (ReplayFast.packedGroup 6 0x2134444933d096a117408d8cd5022a347a152c11d0236345c9d58111016a034465a4273804a040c38f871d0aaa0eec880819915ee3602081c0250332362408183fb0abe0094388827300560a9408e811b1a420d6437586f11bb6132c06742a5804a0a94156802b07f6157c388811d0236338c2dd8cfd0de20d66b1c884f109a41f4444821526be4cf427c847f093a109c90c42a58aa61c7438c95c30d4e1bac246963920de0852139c1031b32047408d8cef1a1e12bc3a841af8e3a1c6c2be82db0dd1040e1fd855f004a06640818d7723d62134444933d096a35dc08e811b19de58146874103804a066408183fb0abe065c0ce802b042a4d7c8f0848f086606bc4268889267a47dc13982a51aae33b405e8c9b22a2330a152c0250332067408d842709f219b438887d120f240ec355870e84e70fec2af8889084e4cf425a84f90a620ed438880cf04e61bcc08d87d120f2358c81d865d017a109c3b98771100e2054222953b0b8a18f430385b30e9219544f442738e223614723884b0efa0482067c71d0e36033a0d7c55f23d63622081c53107f6157c38e871b0fce41f4444884f267a32dc89c91eb096a361437580cf8afa1b7a012c0251aa901e638e871b0e0e01e2012c001004a321a03cc57b098e1b7a012c1af004a01e43d1907d019e09cc0d780790c56213408183fb004a06ac0678d7507da02f42b0871f0e3259042c68631054a32dc65583591b9d0a960d780790c56213408183fb0ac2163431891390dd6013401281ab019e35d43f483ed0f4e02f43fb9107096a1c6c15284290dc615d41808dcd1aba32a2214c71f0e323fbc65683598406533a152c71f0e3618940278dd6819f00940d58d75004a06bc03c87a70c56213408183fb019e1fdc88384b5017a0fb40d782a506b21bac0d780250e360c042d786e30a621bb49118dbc86b30d649118531195635746e743599b6a357465242a5835e44e42c885312c9109ce38e8719054a154c353848d1b3e085629984012311040e03c862b109a06bc2b08025035605540678103077615548dd82150a5e14c46b78dab1b9e02f420790311955085610a84030b1a1904b2642158e3e13cc19f8d631b4636ec87985771b7a36e437686390b15040e01280cf00f218ac42687a320fa06bc0d596410206100c2008d90820715842c681031ab619046c841038ac21634318804d0e3600ac9af84791ac6368c3f483ed1b7233346da40fb8406180a03cc04d035e00940d5807907de100c1fd8d6322b236e46d19249199d033e38e8719054a1c2cae14079835e009425e80791b3e00ac2c74079809a00940d581af097a35d48ac856123860aec6a2821310e6033c03c8dd519ae05ec6d5888318f63482067c04d004a06ac0d784bd1aea02f442691591a8a084c6cb8cc7193e01ec067914f1a1e017c0bd91731b19033e6cb871f0e36591c6cd4079809a00940d581af097a35d443980bd109e41f442d88532c82351410a856123860dec0a782e90e220ecc015935f23124784249848f0186092c123824300f2210c139865d0ce219d42eb80cf08561d2c07d875f0f8d033e0818445064620441ac8789026101e601281ab035e12f46ba88730056030c427907d009a59048c4848f092647849af83b30cde02f44378d45042a45642b091c3029e0ba428584290b6a040c2e387cb0cfe09bc232914f02421dd403c80cf0e9511960d78d45004a06ac6ba821505d2158402691c306f600ac13780c3076602f44279159029e0b2407d8c7b0e961d8440a84648cdf013443980bd109e41f442696411a8a08548ac856123860aec1bd814f05d21c6438d86eb0dda217c1d9802b26be46248f0867b0cee19bc12387490852040c452873d0f49040e3bd874f020604822dac429101e16d2439d6410ac216341258d4490bf1c7438d8d9b20aa365a3d2cbf706162e0a2c7c5330e3a1c6415285530d4e570c24686eb238a41bcb1a44bd804a06ac6ba804d22b212f40618db8897b06bc8dd80250e3a1c642ba80bd0b1e12f41f68cb70b5e217c6ae8ca50f4a32aa42fc71d0e3236d46e787a58c82428cae145af8aaa1c7c38c82a502ca373c65584510c0512f60d780250ac201348e191bb0aea12f46a282130b1e453c05e82bb0e3621344449107096a1adc35d80b90b5e0c3c0b2830b15c209045fa45af804a06cc0d587a5022a16bc64547a5992216be6ae865a8b1f030c6de44bda37615dc0618da287db18f49a341af804a06cc6e5404f8e3a1c6c36f86e1096a0aec1e3404b8e9a4932012c0251b9631946c48001065a0cd419c81af0096166c2b7859d0ada0b7c02783af07c322045cc82f1179105f63598de0809f0ce419a82df02aa152402787a5246605f46a18dad192a12d442f8af482fb0fe46e0404b82aa152402781af18ca3624025871f0e3a46ec2958db1066a0ce46cf83f507c20b7c0be83ed0b5e25341608d5487db0ce419a82df0e363554160896312ba1acc1e3417d867a0cd438d8d711aa20fb425e85ad02fa08d46eb8217123e182c48a44bd933e0bd44a643ed9aa235c419e83350b5616bc0be82351bae085c48443e18e0a1c7438d817e878f43c4883417f89961b7a027c71f0e3a0ef4a8e4025804a3192024c04103f24462012c0490002160c0e38d89009603e438883c7004a157c02783fb02fe00ac2999639109e))))) (q (q (q (ReplayFast.packedGroup 6 0x344a4aec001041125569849306929b0d4c0f28134928f0964388493f86ee0d2481b4937868a0bdca7e4931ac0e403c993489d86b62272494c3fb1c55247ea3f80e324ad2456b0389e2921316b403b48cb81ca58aa45fc3812c49227618683ae9107038409048738702413a438c3a5068121be9fe83ae90bf17b4964449da9fe4a5c24e4853824a1de43ee839c906b581c07f94c4902b0bdc1ce480f84824f323f6c46d25891fae2f792e28fd30914a5b47e78bde4db23e5c47f2716581a3c0c36d02791cf617f92008c270d2c9ec43c186b60f022b3d32f0389147638c8127207913563c08132878309d417f82b287630d2ca1a42d3870e0b720c1c30f02ca0ad20bec01f001a0eec0be903d024e0cac6ce873105a603c40c18cfe85a7049c33f84db0e79060e24b89d107da232a0bec3bb1b3e000419687190e360ce428e801f001a149c0be848d092e340407a82b103060c3c36f8de105a619dc50186b313c50b4e38d85270a3a1b7c6f083bd1b62007c00a89dd096e0434694418382fa123400f800d0776367c24b8d0101ea1fa40be84d70e321fb44d18677133d05f61dd8d9f0a7a05f43e5818307de1fb20c1c3bb1b3e000469c803505a505f626a83bb1b3e000469c80350a7a0cb419c83c1096605f414182b101da060c1f782d3a41e09ca0c1c7190e7a0ef46d883bb1b3e0fcc20981bd1b9505f60c1817d09a61fb4494417d8e36251c49f851d0a4e1b7c0be89368307000469c814d0776367c29e83bd1b621c6c291851d0762007c00a8527050e36243f583ef09a609cc36f87e70fde378431588890ace197442588351a52044416982bb1aaa01540c182130c2618bc6ec47eb8e321fb44d18679133d13560008d390e361fac26f84d50fd21fb44d3899712520a1c6c49115061225323f6c3bd1b620eec00a800d00ee104a3f4c001065a0ce43f447eb80020cb419c87cb12621fa618782b08f97000469c801f001a0a0c14680f51a011f1e1df83c11bba377c27b47a7aa76204c3bf47a5870a0944a0e4761868e4f623afd2e302951d4609384288e9f0964839474b88de3b7239ec9a307da22fa388c38921f5058e01a81628ca716ac12f865287db0fb433fc671077a0efc1e0850907e236bc6d884f68ce30eec6cf8d9d207919be1fa8e3e8cab1004a3545d787e238d22eac3ff07f23ed22ddc36302ca50cc8224493892622822dac27506c64ac22d7d6092569163e1ae82632abd154e0a881530ec514c612d92128a170d6cb1d43ed87da14266df8dc12079141e13a82ff25151336048925c8857037445043ed88560fb4270850709b61332283c4d706ae140ca2d89dd08fe51fc07184bd8f06207c24d43ed885612f428384db07da26b2283c4bd085613841f6945b137114161bc839c899b0034096801b07da029c1dd89ad01223a3425ec439086e3ad2249d059269d119633680dd27d910ae1ab812d001a006c1f6898d014e0244884878911324d3c1dd8e8d086e3a4a214c71b20790fb61df83bb26221154167c5c501123ad2165c2cf05950d6628785190bfd0b5629a858c855b4eb4258813c805b10e401642a58a7658fa139c0352389065e1ab9049269d063e22e8cd482df089c0bd414f8af218ba08ad1f320de157c31d913c82071c7438d857d05aa1b8207dc009000a0b4c08840cf9b961bb46ef40698c1e185460c4003829e000a012c5b30c661762000c02500d20fbc8498069020600940ce800118ea36942018da280d3040c6d8802500d215fc0678c650332490c6648d7a819f055401280cf0aa606bc08181971abe030c63240cf98ca00940cc8197033a055406780fb022a15fc0d791bb0a5a063c139863b0b1a213c83e816f1aee046c68742738186359a0c7c0690afe490a08ac0fb0b8a033c6328103004a06640cb819d1af236946af9645109e41f408d8d13023a33cc08a8d8d02df00ac8f9411589e612b491c917108ad03ee6328103004a06640aa80fb0aaa46ec0d7818d031e35e408d8d13023a424467940fb822a033c63280250332065c07d854f02de05b46bf8d951ad2373cb22884f20fa08548f0811b091a33dc8918d1c81f704540678c65020600940cc81970e3e1c640aa81af1af2357c6d58d8d0c8247ac015914d109e328483e90e5086603ec6d341af8e3e1c741de95fc822b040c012819d0e3e1c740aa8da51b860ef42bf81ae819f319408180250332065c0ce80010e3e1c740aa85592376033c08a8da51b860ef40d7c54f0a550456012819d032e06640818c650ab246ec0008155019e1c7c38e855d022a153c29583bd1b6104566bf8fef0236045468e40cf819e18fc31d8d66819f13cc2e284530ab21c7c38e81af086e033c9c0852b077a108c4c641af9aee364c6c6855d1b36046c68784cd035d033e27985c508a615642828507005610dc87687eb0fda41f442e8871109e1754152855d0b221bac1398dab1bb6131c06742738cee19e413942a59afa3694034811b2486346a139c5090a0a1c6c3408b6916c22d4c37586b109a6033c6e386f31b09045626581ae820700046438103004a06746e54103804a065c38f871d07f6040c1dd8555237644042be8273022a32f42c882a51ac642fc6dc42a58c8218dc6b6411584e6009408191bb031e06340c4871f0e3a15541dd910107f6157c4268889267a12d415283fb0abe) (ReplayFast.packedGroup 6 0x15464380290e3e0ce427784130e12377c91587970c5646346aa81572179104e0068d89134e068c139805500021c7c38e832d067219cc1588b5b168624ec16082c31aaa34a42b996010a5636c42a3841284e7362437586ff04e6378437786731bbd1bfe3758d8900021c7419687190e360ce46e586f31982377c37094cb0a1e26320d1c6ff034636c42bf8055190e362408d96011a51068e00686ff02ae01546c480011a721c7c19e871d065a0ce44d68dcb0ae614ac2a285470a8657a40d18ddf0826374c6ba8209050e078c54349ad9b12015464389ad02fd228e4518160935b157c0008d390a6a015464383fb0dfe06046c482db198244e408e884d1a022224068933d096a043237fc2bb1b12000469c8055190e00a419a871b0672355416f82dd236e36c48bb87a30f3248ac6ef88a30996058437f85351b9506060c0805f19bd06066c48055190e05fe08d8d2880ab362419a833900aa269c0c0817f0e0a06a416f417f9b1201544d3818103521c7419a871b06720b7c16e856f02fd19ce000871d065a1c6419c8672934f000469c871d0e320a0c1438ddf0e1253da0c0c05500020cb438e8719067206044d386738a8a19cca7b49a784e637846c48001065a0ce46ef82b1035235544b4c6ef05822d0a139c71d0e3651720c0c0550002362419683390e120ac400687051bc21c7c19c84ef035242f499a8d5480ab00340008d391b1206046ba871d065a1c6c19c8dcb12d20b946d888a304e6269c3758701242e0ac46e08d9f0c820fdc02a803d16b224946aa913b0cb61ba4acc90d0934f36244b488a304e6000438e832d0e321c6c19c86e1134e143cae7898da25a12bc15748a3800234e438c8283050e0a146ef8d010e024952139cdcb12d20b946d8855f000234e429a81811aea1c644c689a722a6367c01a83f302c21e743cc87ef109e09cc876858d114612342198631198a374a4d3cdcb12d20b946d88d8900020cb419c8ddf05621bcc5ad89a387ee37024c6c00d1b9625a41728db1000234e40c08d75065a0ce43758701242e0ac46e08d9f0c820fdc01e8b59124a196c9a690d092d3372c0008d391b1206041968335075e0ce46f08cc112d21c3c8a98d9f131a268c17089a7242e36c42bf9600934f000469c8283050a340401c84af2245268e8a98d9f000234e46ba833d0e3a0cb438c89a71a0200e425789a305061a9c07a854b01a2374c1048d2903c60b0c17b8a92934700044d18d38934f000469c82851347485c8498db0931b00040c081c092d300040c081c1001a372c660832d066a06041d78d750e3a424c6d88dc112d219041fb8b0f182a2f24120865b0cb22adc2f5933a92d300346e580011b1235d41968335075e1c7419c8dc10c820fdc60a8bc90cb619640c292f51b1e0ac2424c235016e337a0c0c8490376372c0d08d55030236240008d39066a0ce48d38d0121c21e5c315919b1a5243a4004803d1b3e0fcc6d882e509920b7c08848498376372c0d08d55030236240008d39065a0ce4008800500ba01646d88d2907e621246cf87a322de1e6415890e11a0212b407a4181830225a40dd8dca92d315840008d390a6a362438e832d0e321c6c19c89691a020abc87087970f3218ac427919b23d658d46948ddf0dd63304265912d130b143c36f4969a34e015c66f41818342355202ac0011a7214d438e871b05ca36c402a845d1bb215d402786eb0302321415d95971a51258e974928516b9257617b89308263038c0984915a742403cad948db801a0e340e882750fe640b40959615007e0084aea950a918b0cdc19482ae915b00248a24815a4f6401c86a480b849a53223e3c3492c5d1d4640f880a8cff094c3234671868a2052282c3490a09149e1c787468a130e1c284452385fe42d228ec38904b2419228ac2692a41142617f922888530e147fc43838706445a1f6c3612a4d0efe1218eba877b094432343bb84d219620c7c38920ed05f61c1861524e5006e19e895c802b0fdc2018e28801b003400a801b016605f481e83bb031e333a1ddc3bd199505f600d8015016600341de8cbe801b0efc0a483ed077e049c81e800d0e4214541de8527077605f46cf8db11b820fc4214896887db0fb40068721077e1d4428a85270cfe269c0be842989b6138434f43ed801a181c33f85090ce205f433683ed111a401496e43ed86961c94a1885c5086e13ec988898d09b626b200fc4fb08fe039495f400d877e14741f684d909c2278c4d183bf024e0ef400f8015001a0eec81e810d00ee03fc4b143ed877e1d4433f88c5130a280c4fc89a306f2135c4f19293114a1e4c48a417d82fa1f1a1dfc3ed08524c442f883bb077e539c22a43ed918a0fb445688c5029610a42918515001a0eec00d80a711b6180c6e8903d01220eec57b8ca7086e327a456c8c5029610a4006801b014e22b446dc267137d22b646d85230a2a0eec30188ad1ba2174c0498ca7207926fe00a9323207a0cb419e8001040d231600a8719264640f21f6c8c507da26fa632d5b121a92da61bc82fd29152bde6518ca520792bd69d796068ce719cc157466f9f8219bc7e949dd9f423e541f98f9c8e7b0d6c39e49d183c639e24dac2431d3d10a6a3c89b5001a0efc1dd9311085211542e2935d004d26d6284847508de26d24dcc375073d267e9d383ae932f094432149638826)) (q (ReplayFast.packedGroup 6 0x43525d4c0f91537181c89f40f782922e2c07b84d909ba13845d78ba9172e11fcb0380ff0f1e41e41ee84ba81ef2edc0a48b8b18d22ee407b8c8b068a20fc5a040f797520db40a48b8b20fe4c0463e8347153644445d082ad01ee2eeca388baf09ae2e5c1e28c8d88ee3f0207bc957134e03dc1c88af298fb0bf463e4c69976e05245c5834b19162ea417788990fc631a2645cbb702922e2c26893d9175d0e6e120839a990b181c8674c838dae1b441084c81a89200248744c7f86964a941cf4c7d86ee31ee808932698f30d2404790472c2118b697f862d1ff131d61a086630e6131ce12694a698df0c7c7fc4c6b8ee21e347fc4c6985fa4c9a57bd4c5028503de4ab827317160bf486a824706ee1e4480687b70fb20e6491883191536087430380f695270d9c39840f795260dc41b589570e821aac83f85e301ee1b5c4fc8bae9527255c1b589a78e8a269c3a3449da5024352073c4fd01ce1272501c38113f303fc83a462d903e1e3a100c029009a18b48e141f383e608041a042c385860afc7b349e39e620b0479246378a320c0c13a851b0a1e18da4dfc24d27724c2a4d6c36b269256e483f85e30421269e2ba907f0b6e03da4d1c06307cd26362db85770421228e2d5865885570d2c9378863076107fe02081ff05564be2444c6e523e21b7a437c043275a0f64434c5510e690a862dc807f0861003600682a090ab0034a024849801a4f12423c00d27c51b2e00686ca8fef00348504685801a1a123fac00d27451ea600693ee8f4300349e14733801a47f20b9c00d02e51c5e006939e8dff003495e46af801a41b2356c00d26991a5e006933a8ce7003495d4637801a4de2301c00d26a11726006937c8b1700349ba43c9801a0f222bfc00d263515ae006930e8ad3003498e455d801a4c32295c00d2531143600690bc8827003481a4335801a443216ac00d22010a26006869684e7003439940f7801a03da108c00d0a550086006802083c30d6c43741df83fa44620d7c56105a9068e2b5847523ee0b520c0c4ad216505fe01e83d282eb0bc4aae416f800205bc6988d37051233920b7d0f9050e0a346764055800201546978c9903ce35a2081c71d0e32154463c40cf851a323a03cc57900d308bc3174055800201a402a8d3480d3078c0f08ca680ab0794649405380a62c943058b2a80a718543078c4e809f01a4108402d805a372c02981bd0372321c03c8d74805b01546d889a3019e321c029802d0e0e040c6aa80011a7214d402a8db1009e15d46ec933f036e35d2067c053005a1c1c0818d5500aa36c41fd804f0aea376422e8dc0805b01546d8855f00a6000469c871909de37840168c8700520fec0678d29099e12dc425885918221fd43fb8d55033e1e6442a8d752476211c65b82d503be21a2067c0551b6200b464383fb000234e40148de10abe14d42c183b5029a1c6438d816f1aaa060489c82d50dd6033c0bf8631057605d48bb83c71ba61e8c3d486b30d5a1e642868c1f0b92211a0c0c3fb0abe2134444933d096a460466f417f80aa36c41fd80011a7200a42af85350e3605fc0d186b703024cf4875815e83470f1c3598b9c830307742c180cf0dd60fec0008d390052157c29a83b5029a1c6435b86af267a1fd43fb8799108621540b085c905aa0a0c6e98631211905fe38c871b183e1ad45cd4175800234e438f871d0e32152c0ba869f03ba123425587171b3d05be0298079033e35d203cc0c31b8100b66f0805300f205bc0d2802c82df06dc029402d80aa36c46aa805900a635d40b7817f1b3e00b46e0417f80b2000469c85350b06454c6ef80cf196e1e8442780d10f32068c680416f80aa36c41f9817f1b3d01e66f080551b6234a403c8d551346216203cc1a500a50156029816f00aa372c8a491751a5234040de8117190d01560b780551bc2014c0008d390b0614d42ae818100f234040d18799109e37042018c8722a6033c0db858b0c8235d20c0c0011a7214d40b780551bc2014c27981811a5206bc0d18d011b4212b42a690c708ae45b48ce8137190e03cc0149246835f1e5c3cc862b109e453c65b8d551bbe055c2a881ae8347000469c80310e3a1c640b08c9d0506377c385912a830305bc02a8de100a6000469c96010992143c8d98da11bbe340465b90a9193901e60b78da10a1e01e20b7c181190e37040b780c31ae905be6e08181190e09cc65881a3000234e46cf8541006a01546f08053033e06e46aa8dcb0ad20cd4219922119be18dc0b78dd8866b01546f08053033e35542b481b91b96068c6cf871f0e320cd421b8dd303fa4ccc30196010a9634a40679182866b000469c8541006a1c646388c012442077431885cd0c02374a139c0bf1b8106060d1818104e6372a016c0011a7200b48ce8cb084e7017402980011a7247448ce81b71bb232c491a8d748347367c029833d066a068c6e58401190e47448eb857f036e21220d1cd9f0302321c1ff8dc0830306f4029417f807a43a203cd14119bd015603c80539b12015464381a304e6014c6e58181082636c48db817e8827000469c853500520fec89c884f0f32228a0c0c0011a72014c6e58535034609cc0c08d8900aa321c6f0855d0826424c6d883fb2272046c08e884d1a52340444480d1239e4cf2209c053000201540e240538346104c0298de0882700346c480011a72) (ReplayFast.packedGroup 6 0x1a846758dde9a0f0c441af832d075d33a61af832d28d1274635a895e91530c2ca9f435f82b2056c1af83611a0d0d7e1af81590026056c1d48cfc86bf34244e8835b06be077c47c435f91f60d6c28b85290dd633a4350835b11c20d7c454815527da3eb47b180dd1e4127464e88d08936f19e44db49bb9a1627bc2e789ba9a17174c2e689b099fb4c8c1a049d186be33f468589d09a1b257c2e6895693a3055468689d11d0234360aa81e703ca3d72685c00b00320292684c15902b6341e6788340939327244fa89410cf627324e4c9c9125a19dc49d4d0591ae19e44694d0387fa48824e4c6790cfa272244bc503112e4d3a67ec02720a633f467f83a92a7d33fe0058013084201da67ec3a9264933ee484953e99e3004c9914cd782b2056c1ae95f12bda0d0249cc93913d619e44f74cc78bf20dacaf840ad86ba002c0ac81550032099c05695f093af038446349938026007408649339266239a4aec5fb2be123d6126825311e922ee0ab815900260064aa780b3047a0e344c946a792ba261a169c00b003a052407742c1871a4c5a0efc1df0a2e002c0ac801d0a52056c45d814901de137435389d7075a0eac1d382c106821c6c0b78945125a25044598385050e45f407c80fd05a624824ebc8bb13870c444ccc1570016004c0aa94c72a7d0b4e0ab815b05a5264e4b0900b12ad263e86786e89177136445d4975aa6a4c9a4aed00b12f124ce1a282f706ee0e743ec900d124a53844f24925868a2572473c01d002604340ab815b124625044998945069624c448a945712e922ee00e8013021a077c49288e7124624cc07f9607201a1e4c3ec88a51176263c9b38944931f248c36483b1124122ee491834b0d56263c4a286c90e8a24841c88c671175263e1a5815702b6245435d932712eb240449082e9224d243e35d8cc891cf243c47384dd12dd0a4e3368292921f077c492835111ce0bdc4ba890f12a3094c672490f8d920bdc4c789d712a24bdc07e89c3121d263e17b83771ff240343ec8399047e091c4c78391262d263e26e890c92eb0ddc0ef892513320d444ae89e4924b0074009810d02b6250466a898113be0d141bb9607201a1f641cc824704a6246c4f7958312be331c35586bb213227fa473c14b124a002c00e848d01ea145c29481df0d4e004c4738993130219f44c789751dde1364086497582ae03e407f8975061246924c7c013003a042c4c789489327004c00e8019132626a44ff86c90216257c07e80b31d2d270e123963293530ddc4ccd5350ce1264e1bb8cd723cd263e07e8eee91cf002c00e848d01ea077c47349258016007424680f503be0a1c07288e7924625041bb84fb11ce251448a8901124a24e44c788e1202231ca4c7c34b02ae096c1b495f1287a17141c68729243e2482492c2532c3a528463f88e10b964e0c4d448e79246077c4a0834b06ee049c38d86c9124203f463388bb07224bdc829893906d2587447048bb86ee24042b3c24727ed0a1e07180e51165077e270800b002601dc4c7851f09b20fac26e851707ae007407a81df124a270c07185671165077e270800b002601dc28f84d907d6137428b83d702ae055407289c303be37fc6fe8df91bf6380401a84751332068c2d58e0283bf138426c84dd0a2e002c1eb80130a3e0fac03b80e51386264c23f8529003a122c03781df0ace22ec67b80e70cda4a844738287011e399a143c15702aa02fc7318e5d1cbe0a1c0d18e610e1a39a22b3c4e10016004c03b851f02ae05541b69301027a33e4385856683bf1c640058cf11e2613dc05f80c31cca3be474c8cf72592113c0ef49c3938633ec78983ff1e1133ee1fa83f91e15270e6ff8dfd07e238024c7c4dd09b213844e180130a3e0fac00e80ff021a263c28b800b07ae004c03b80711c12382c1f88e0c99f3002c00c9283281e02a2460c8a90126230267bc00b0032029488894f299eb16aca9f4cf3aa2e0512673d3012a4a052a670c34f2a81335e44c87e30ce1319e17682f112450b060ab800b002600740938cf301de335c0858cf519ce22cc07e8d0b1a0a3384160811d01c6348c633892d05ca1c1426f8d111a2a34641fb892499cf00740098cd70216361c0ab815519ce0a1468182bf1a55339e67382bf19c133d600e801319ae042c005812719e603bc45a892101c2338407f84d912a1335e1998157002600740ad8cd699e7002c00e815b02aa0ac4157869501e11f9e12d87e699df097c2d6953e99a7049c38c836d20a5332e093871906da332c669905299db01c40924ceb91f233a6470867911f5332e0938cca99cb575c1d04ce386ee452a66cc38f071a23fcaf0962299af0b74ad782de99ab250417b898099a70e3413549a9925619f44d44ccf864a0b72665c38706be414a664c26f2ac5331e175929c998b176c3a3832520fd330e38b90ba8daf1b5c3a04cc185d656aa65fc46d250d32f62b891bc9973061485a4cb79bd6378c6f980bd1ca532d665a8e0d1e6e04747764cb5996a380408d8f02996b046408b8e22847308e434b8232995b003c00280a69957530c4504ca9a672050a653c5010122522a652c5f9271d328e38984fb0ee132861bb824727b643523d3c7a7221111a623983dd08d1327e08e811b1de1327612380c89937039464cc67d0c5932561bb8c91a02219c2645c2fd18f531a69d08bb9a01e))) (q (q (ReplayFast.packedGroup 6 0x51540fe8987027a0e3c4a4909105ea03f475089d1854e0c4a475c14911810b06460814911820db41608cf919a6264c4bc897d06e223ac1258905139b0e441c68987136b31b44a448ebab0225e2160c8c106da264c0ac8155040e0b02460c8eb233233dc4608979116e26d423a8e92936b023c04888e5222225aa4acc381120923ae0ac871906c2056c67b8959074e0d0427a9525118226d412e84552ad6454c63148c199ee230413489589183466445b8cf711d627344b5928311ca4ad43c2880d0ed61404460939b08de05547b081e3291d23ae941919919ee056c0aa8367107e41fca0785c5118223ac15789d111ca22dc4b58501256a4f7c3c249d1875a2562475c00b003a03c2460c8eb118127364c985170a5217b422c93570e5d24761bc83751239270e292800b00260074294801900ee135c26d89b7891649624b0c4791fee502a1c1c00b003208fc4b08383198e029a4dac5250a2e4b8c13185fe93274b0c0ef496182b2055411f895907060dac103495982b205541b0820700a9255e4f980f70d6a27aa496c90512f250fc4c349218f624352484c3490a0204ca480d199124523fe0ab835d074e35546a990528dc30e4437048fb82b605541b182ae91a70bf446948c793fe231c9b348eb811e23aa47cc7d9047e0e7a47ac15b02aa46c2477c47f01cd238e1808cb891bf0ac423282ae91af055c181899305c5234e1788958918f27444fa48b586964e5c39342c59e660b147c948b38a2e14a418083090d4122a607e94888dc3187c11a44df8dc202a4089c30f03bd02c60ab800b002605542d581c309be01da054c6e105d201540588113058202a415388a9029603b445988e311de0aac98088fa91670ba437b48a78fb2403486b4763811e04ba054c2c10dc202c417488a919e21d8c38c811306ce414c1b882c10dc202c417480a919e6238a054ccf10ec6044c1b3815b02aa0adc33682c10dc20ba402a800b0032229c09e80a91166221c35586b70d6a1c6482985250a3e22d41c88741281e18a245ac9e509ae503c1df48b3a81e0e0a443c6f9110e0e82453c05502951d8e16086e1022602c4174851f001614a400c8763114e27d447d895f049a22cc05288d7011e134437289df0d6e39fa459c6e105d20b0405888a712be23eca8987dd0eaa044c4fa876302ae002c009815b02aa0d9415b866d0dfa160c0e184db00ed229e37082e901620b0445388a991f22564a6e9512914f0b041a5811301621b84174815b02aa229c471824d07421f6c3ee876d20361d549bf88b506ca0adc33687250dfa171468685830cb5229e160834b29ba58ba3b1c5170a52056c0aa869f056e0d943b188f911c623ec15588ee8ec709349dc8763245a22d446988d706e656923b1c8c726fe27321dfc51f0a2e055c005801302aa01dc2d881c2869b0d9409e42c1822602c402a894911ca25f400581590026007400c814b021603f463689870e3621241c8834d1209044e05886e100aa0c4a058c6e10602044c160805511ca004c00c8763071a02c41df89048ec70154472892312fa145c2948cd313021a8433c9317120a090c7c842c180aa248c472800b003a006405288b701de023c0708e6e82271b841808112850f0a1c4eb892c8227044c16095e0822701540a582e90ec6334c08983770fa7575c1cc476385d20dc466c92310fb240341b881448def0ddc67946e1a64a33fca9f438391ea25e412888e4819f319c06742c391ca0bc447140cf92420bdc4a4405593860e0c067805507120e1c1c5851f0026007429486e10dee23fc48e82430216055c18582c28def033c18586f685871d8c16189e31e550b0e16282c31ec91d8e7be82c31e611bde0aa8055064a033c0ad82af01ba0ac4336838306e2145c29488a90b061d8c34f80ed0dee27d49f688d28def1ad437b87388ec7033c0aa8055064a056c15782b10016007434d814901e10e0e067830b11520e0c992800b0026242428f85170c4f10842d8438380aa0c94067815b02aa0e1c471830b05620e24481838b12c2149428f851707061a4431389571a1a17f47c64383862233d2067c0cf00aa0e2c1c488ff070e2584009801d021603f448e801300320d3605889b4819f033c02a8389069a270c00e8055070e004c0858389003202c41c583710a3e14a4370838311c62564490824305f60e94759438382ae1d8c121838311c11d8e7558eb9058a3a7a1a6c8df070e0e2448189010e2a004c00e810b01fa0d343c694e4869b0e1c1c4890305da09bc1a683710f7e1d8c96383a51e550e0eac888f8819f077c067435fa8021dfa067c0cf043719b4a9240cf80aa0e241c3838b19d6033c10d85c507160e1c1c4892b06be19e44a29261113e406c9a7814911650d7e495835512761f4c4fd421b8a520e2c1c3851f0dc20e24453893904360d5449585cd1fde0d7c49d89fb122e09bc1c1421b93fe25044af821b1235229e1c58389114d24ae4ac86791241229e292851f0c5e195a3e9c917039a1c4c1b8826f0fa6229c93d435f8cf2251435a892085a726dc49540cf93fe27d44a0895f12360d340e692d880ab3424674835f1a0e002c00c82d30292029402a85c5191e145c29487190d42033c63b88b2819f0554682808f1c9a033c6494d058e3234146ef4c8f8e32250446b808f01c2323a684cce90a2e14a41af87191a0e) (ReplayFast.packedGroup 6 0x17143368c63026e028c47a81df12724b6c1694201857627cc16e81dd0152055c0aa88d7057a0eb40db88b3060206e40a5812706d20b041d389171eee390c7f68f630a6a080248bc9c909a224ca100c56104010e9e38d838f20a50b0648182c10e36259215ec157002600740ad83a7071e0af21d3c8d713e60e9c0a489030a52145c292851f1ab2247448b82fd1d910e9e292851f13e614a428b8d5923320e9c48148d785ba077c181836302b6055415884d90e02235a4f9c26505b92596093836920a522ee05185f118c50b7629485170a4a147c6ac82dd074f0e9c1d58cdb19be414a16ec8bb05ba239245dc5290a2e149428f8d59047e004c16e8905039a3b749e0847308ba259476a84d721150b7605495d3047e405215ec2df05ba1b6c08641ef83de0dc4054823f117655ac4f9898111ca261c482871306aa0e3c0e68949028a0af476449f3aba60dc480948bb8152097c1c8898713fe57144f941ef8e6e22ec47281ef120a097c35348bb917602a4ae98371047e0e7c3ec873702ae0e4c4fdd005201a27ec0a148bb84be02a4ae9873702ea22ea631c15902aa0da41074a39a01a4014a7289fba54e4d9a4fac169290d27be1a5817493d719642db865a93cb071c01d81c093bf09ec97249c18a1e0f52361c6c304fa0b822e9c5d324b526d612d905093330db439a496f8a8a150c397484b909645ac8f0468586061a120f9c00103e522a61be88a8826313f409840258a5e009232ac3fd0ca90b6619782d892770d74a3d4523870e148a48dc0f714710a8622782a080370cb400d49138bca4e62485c0011a710af61bd82bc8f5302743d449018e3250523dcc7e10f7123ae38c95ca919f049c97e48c1862e36da342c38d0d0922be17a9262912f0bd49e8485186aa4dca0b9c30302e50a5600082948fc70e1ca8f47bd86fa50da388c2692a4d1b866418744847709f4335420b86ee202a0d7c38b0475057e0e89586816326d40d780b1015205240af417b82b2056c38d838b0681057e0af891b015a092c4f7415f847e05640aa835d040e0224af885c51d6a22bc056824b119d02c60d789b502b2055411f815f2be2082c7ff836b06d202244809199130222dc28182912a861e244b788990fca25f446080b112f1057e0d789b502be05ec1b886e1047e05542e281570016004c2f785f1048e246c485834b09fe1ca444c87e3073a0ba467d81be82f705ec370c2471182244a2fdc7192ae505ee2e285ef0be205ec123890a82f708fc013815902b605ec1a08369233108160488eb482f708fc38d802d123a091c48d834b09fe16b4394953f11320ba49ca415f847e171401381af136a149428b800b0026006448286e1040a02a44c0838312d617ec49d80770b5a1c44829871b130e464430a81571aaa004c0aa80191a72337c6e58d011bb205ec29a80311b6256d40af4711847e002c009893b00ee16b4a9f801d2ad61c441c78949021651ba388c90509fe261c1c995b306020c243c6892324ea25f2370c5c5136a05640aa823f040e0dac1b48363130222dc44b8922870702240518eb5116d06be37089b502b2055411f81af025a0e0c38889810f7a1e2444c934f0b8a3ffc3f3c9232a1e077c4be47bd8a0605640aa829124ee022482189228e23055c28e88eb015a1c6caa743838e3223ac1c141af815226d40ab81590026055411f81af06ba1c448878206835f1b8410989b50a4a145c00581590026055411f88b706d257c410380a312d617ec31887e704aa1ef4428893b037a01dc1f7863102ae05542378fe11eea06bc7b0493b82ae05540e185ad12ca01c423b8e3e8fcf08fc0058013264a33bc03b46e1936a08fc37080a923320da417482fd05ee26640ad81551276518407682ae870705541b587e707051b8611f9317047e149428b80a923320da4af8815902aa081c05185fb0dc217140ab838d13820d2c1a289ff12be250463693f513e9275e1c8834093834c9c4ba87db138227fc80d84ff2b3d26d611f84de93270c044da495999ae0152496c3772aee4e22481c95912591b860ab81590dc123ae1c4825919ad2306129824b1209193e1a38ca085830dc44a4838d071e24b2153c34f221102a6460836d054e503c94192c9260233e409e812713261c640ab800b003a0554054864f138645a40e242a7858223046698993054e0e441c688d301ee27ac63689f291a70e3446983710faf094c4e642a7803a004c4608cd311d60e3c085956b054e51bc07b42a7918223ac96482c11326334c1c787d706da094c00e80130216234cab583951d920c4c153813d2b463ccc4eb80fd120523ae16087d70cda230466983711326245c17e89e504a623ac355888691d70b044c983951182334c1b8891705fa27941c9815711d6277c17149e59226278e1238ce493bf03e412993e10741245e4f589fb287e245a475c8c119a60b041ca8393060223aa4ebc2471d7523ae4c988c119a60b041ca83930fae0db428b85290d4a12bc26d813d077e23ac0fe92c8939b40441d048eb9182264c66580a88faf4c0446042c191820db498092c9058223ac4e68631250633e4a07864b0c9e239409e896b0962024c12f8157001600740aa956b1cae392472a8e4b1ca2394c2b287d6939b23ac4c9897d1182334c4e682c111d625e44c9897d11824b24980836d19a6004c482826b2ad6)) (q (ReplayFast.packedGroup 6 0x23341b6814912ee1bfc4f3849522220e44479864f12211bfe1b69111281e23cc4ec8593868e164a365c4db09ae1e3441486cb0d0a271427e88cd02924e4c4bb46cb89b6135c27086ca8dc3052446646cb90521e341dc83b70d0a27144ed869f13c21a9c40d88250ee61e2438a89e7004225dca4090d9119a254c357c36d0d5b0e3c24a46a787660ee424c849b0cda038c98088cc8d3f0ecc1dc83b70e2619dc93387d08d0b0ee41da80ff097512861ad9104893f127c27284a08ce704dcad380f48c6f0744193827b041226d402080188c670e340c2823512ea0cdc17494068c4f0244312d0d504961ec2301c35d0e2117f693b944f199117861db83b90ee117261c6928c8973139435984b88b17178400e457f884e05143c6879110121dac3ab8441018e0fd4231456b8e161c1c39883250e8915a617682f11699157612b8ea2817708bc03d80ba8a5717c43a7416f8b9605ba294c52901c203945244529944e038c5aa4525851a1e6c0b0400b80161b8228fc00b1985145e005898c8a1b002c64144df801626b224ac00b134d104e00586368793002c46d400d801600321dfc00b2bed0e9e00593a88707002c42342dd801623aa169c00b0d950b0e00587f6857b002c34242b780161fd2144c00b0f5105ce0058172850f002c38b427380161bfa108c00b1201077e00586ae82f7002c356415b801619ca0acc00b0c05055e00585c882ab002c2c5411380160f22077c00b0afd02c6005856a815b002c2b440a980161572053c00b0a550156005850c80a3002c209404d80160a22010c00b04e5007600582108033002c010401380a245e2005c0a90026137c02a800b029202b2005c5170a5200640ef86a10162004c26f85250a3e01344be898112460b7417d8d6f1ef60c4c0058965071a356475b400b8026002c00e817b01de038477e404d8032077c02a801309be46641b488bb2be217141c1804d014e27fa026c0b10226218c0264113ab3e43bc27f82d2814f26a44a0401980aa02c400984df02ae05640ad815527ea3ffc1b185c50be2044c1748301050e0adc3368019014e0e843ec87db200a406c87788c6814f0c2c4be8993130d006600984df00aa05540ac8fff0be2411400c800b014e044c185815727ea0e0a143c01309be01540aa81591ffe17c482280192321044e0ac801309be411400c919111f50156089801309be077428f851702ae002c00e852902aa01541df82c3037e070c2d883ef057a1a8414342bd82ae055400982c3037e137c02a83bf23320af2161c01309be01541df9199074e0b0c15ec30b05790efe00985250a2e0da4051895c8587145c29481130d42004c02a83bf07de0e9c26f81dd00160074143c019014e46640778433057a0d741d295f112b2114427784b3050d015600984df02b2055402a9045040e0da48cc82c302f50e9e08980130a3e145c0ab81550c4e0702089c01309be149428b8159003a056c0aa81df022648247ff88fb208a1a548d740b18026137c0ee80b0870712544be80130e36137c0ac8155024e0da44b295f1040e0e9c1b8813712920e0c07e82f500da14ee9df813e892b004c38d84df02b205548cc812706d222ecaf88207026e270c1c1c3a70026147c28b815702b214a40ad8155037e070c1898649056e1d0434f84d111110b764be867912450af605488b7058625e40548981116e004c0ac8155057a53ec8228fff12d617141c142c38fce2602143c5170a521a84005801d01de055414389c91dea31c47874055802605640aa91a300a90b065dc90b0857f08fc9e04201a1b2403c7f841ef868a24b20f3d30712aa3f842008e3e82f7466445b416f89fe31fa009c17b04be004a026c3a1294e0bdc4a2401382f6013412e817b25de089c30383910e3605ec054823f002625e44c084752262095c47240138a4a145c0058159002600648cc8965109217f40ef816f03de079c66a8ce483df145c29486a112723b920f3c5cd1dc105be28b85290d4233ac772404d815208fc100804d130e27fc081c377019f0d2c809404d82f6095c054820102f6084c11f85250a3e145c0ab85fd019e06dc0dc8113020600b44858d551ba6321c6e583ef0a76013424a86330c4a3762081c2e9057a040c1c6831302de264c4be416f871a0dc4ae9839f0fb2401439c88d312ad040e15e81270a2e147c294815b0e660d0c0819509070a1f64a6486a6820725d447240cf8152080415e81270a2e14942fe817b0a3e002c0ac80130a52056c0aa801903de040c3998849027204ec0ef86a1019e3c1c7d68f5f1d123eac14681e711c1033e0ad9407019d040e19685170a4a17f46e9890b1b1200b427982bd02b6055415f89bb03ce32c4229813709ae138408182af02de239a15fc15b280e0b0a15ed199116e23944bc937b1301080612e817b85ba098c05489f302f6080416e823f057a240a0bdc20113e60b74054823f057a0b040bd82bf12090b0610082dd04c6252215fc23f01520b744f98201057a05ec292851f0a2e14a46ac89790a4a147c314921082f7004c00e83ad075605ec47f810b1b0e0afc69342bd86ee0af44af88a71fe10af68cc8377072a0d2c1cf87d9201a0af427f84fb058222cc9c28ca1121922ceae289b0858314a428b85250a3e35640ef80cf0d420c4c76390d912550af61a5839f0fb6406c8cc8c7f2942) (q (ReplayFast.packedGroup 6 0x20943c4882110020ef4266864f2c32444491688e90e2e101a3d4c4fd11d50ef63fd8433099a136432788d5117a201420387fd0ffe207443286a711b24b8c3d491110b8a16241de88aa8d4f0ecc1dc86a6900b193c3fd847311791fee0a484cc8e2f23dc23d88e8899b039c327896708e6039c26c897f0c9e259c26689070e2e25ec97b880513111c5e1da83b7080a1fec806881321b211844a586070c1650bc4c444cd870223821bdc37b01fa133218fc3b9076a0edc470831f0e2d231e23b850107660ee41db8091118d229e216801c904707141d681c2900b0e1447047e187720ed448046cb9046127a177c3670d59039e365864f05de1f844c588051336039c26888a71329039e1dc8991121617b483f872f25920d9c33688bd01ce249a469c589082110161d983b50b1211c4202441187660ed47e98fc108223f82459d0c90975201632788b309b22012459c64f114e1f844ca48b188e62382402c99d0fc311cc47246cb88ea23922f0c801080d1336a6a80ca897b0f941f3850f000a0f52204d0c7247a04f2177c40905de12f445389e6897b0bbc25e890d114e233225ec4bd05de193c27186c906ee229c4ca895308ee101c07e946d0ff5101e1d983b500e2101a25ec4bd05de137445389da898f12bc25282a10f0112f621982ef097a131c375864f07660ed426687410e8e0c941c793b30bc229847da45e1895a0f54021813c899b4bdc1da861b016e0f9476a44c785de24cc45389d8897b1bac177864f09c50bbe26884d90812193c1d983b5076e131c4d289fd13a601c423b84f9097a0bbc20388dd14021ff446992c8898f1b2c26884d90c9e4bdc26388b30bc2133425e877d88ee26422f0c64f119222f445882ef08ee091c48b85e12506024c45544c78d964bdc86d84d109b210cc32783b3076a1bb4263899d13ee256c48c807108ee0d2c1b982f1048e101c3f08398898f136426884330d961bb447890db072a193c1d983b505fa242c0388477080e20143be8ced01ba0d3409e8313064a3e74263874492172684177899091e31344093871b0c9e0ecc1da923d12164314478490b87660ed43a084c71f6923c62608fb491a31d04a4990828ddb049c98092c90a96176c28687410c3602c405490e3054210c490287808d97134426c89330c9e0ecc1dc83b51336271c37686cb00e213e498084770cda101c24c881d0ff922ce48588d48d971b2c468476980e2214a376c9ed138e0bbc4f846cb897a271a34fc64f1336268494188e88bc301c41d983b5019a101c3ff87688813250438a864f07720edc4a484d908121784280890b0ee61f6428245e186f21c5449983b9076e234446488d509f21a7c17e8773122e1f64941839d068e22aa204c64f1282252426c83790e2a0ecc1dc83b5076e1b2c47887730bc222cc3ec87fb1036227c3389367125e24f4493849909361bb408b840891e310cc32783b309f213fc4c889cf2592577464646cb8c9e25044a484d90e2a10cc1d983b9076e1b2c3ec900d0ee6436427c84ff129e272c4e782fd259257741808f9a8d97193c4a0894909b20de449986cb09f213fc4e389cb139e0bf4941839d068e23c2365c64f1282252426c83790e2a24cc1dc83b70ee61784459888d113e4d9c4a289c713960bf4365839d139e0d1c94188f0928b0edc1dc87731036201c1b2864f0766126424d866d01ba04641a6894501121cc422084771341252645383790e2a0ecc1dc83b7138a138c27c84bd0ee622cc46687d9103603f433884990936254c49a866d01ba0d9418192ae92831c5426e84d1114e276c17e8945128227824a2c3b9076e13fc97888469283229c4ed82fd0c9e265449989d906f20ecc1da928311e648c403884770fbe20042034939887e1d463a88498926711e4472480381ca214a3f0c8030fc124b61a482f7238e49da495c7d92a65234e2e288d286670ccc19584949247094c9ee491d8722125248bc8d9097a273a486c46f0999242e4e584bd87660ee427e80e3097a5202482c76d279d240e28184fd139d24062f08829097523fe28183b30772038c25e936491f74a5ca3f48f58eda51ca475c3b307721fda473c36d092923961bb88e0899b0ecc1db940b0a021332470c3b5076e425c0a248db825a052a46bd40f06da052a431c8631ff1234e404843e8a0b0bf428248c7a45e110245dc4eb0f2a538245bc795264120be1dc83b7194620ba34fc71307720edc3b9877f26ca1a7c46a48b387720edc27587950285229eb0388638f1e41e434248498fb231ca423c34b264d20be41486848fcf0bf4ad2416f84a605ba3e7c3b9076e13ac3ca81448e2f3c9c3e746ff8b964d3a177c3b3077219dc27d90f705dd12e625c882f2a611b2e1a583772c3d193e26d84d709c20ecc1dc86cb103a193c34288310f2a581c37f87170fa21f9c01087f5117213f43fbc0e309351fd634288310f2a0db424a83711ff11f9e1d989892a4a19b4a4f814911b91f4634288310f2a10a23d4c1491186586446847178dfe138426b84db0d962074327868510621e54b0380ff12e20084a7289d28dff138426b84db0d962074327868510621e54b0386ff0e2e273c4b885030f370524464471787720edc65184fd1306052446c46ff8d0a20c43ca8c6f0bc1193e1d983b9138a276c32789e10d4f19dc27d84988c9f1a9c27c84fd135e) (ReplayFast.packedGroup 6 0x181c80d88a317ce57943f28b490d962e222c2cbd104e302dc3a541df84e22f942c2858704e216145f2900b17d6077c5f3871b08ea182426d8bdb09f619dc391888d112a40343b5814521b2050418a8b890f462a9412887532796181c08d87f521851e8e093836903a24e0c2ae87f304ae1d34339460997ce2f9423a8bc500e216242718609154a09443239445279518269c19385095e2d2433c8fe68b0f17142e68aa503a2095c9c741dfa0162fac1c884750d92043c5c492ef0e8a03f430386210d563a9c89881df2b1e4d5455285f71692028c909458584e22f945e884ff0b9616145f393f1154a161c96d87230fca0c5433b8b49028a2f6c9d2878d0112506a2c3c88d201a204c86c8cbf2aea2e222c2cbd104e22f948058beb0d922e2497790d90c0e56c21bdc24b00e211ec1bd427197ca2bf4125838104e22f4486a941d08ea183c3c880890eae219c2338643084a171422b427195fa51545f5824b08f24b9c55283691242022409e80dd04e22f9c364810f171202dca37427181ce092c27f84790b962484044838112e6231c5ed93a516920d4417d86790fca407480f9067111a16142c38609064209c4137900d0f660864421813f0f46450a464d49b0ec9231e33b8723293622320afc25b02bd230e1b98af0843b509410e4817ab0a205c93d475184b21d42460d37f28e62afa45ecc4b2a1e2dc245dcad326f6312a444d3b51111141e5328507175d22e6133889c916f0bc49d848b382ea22c6aad8bb291570934ae8489f902a3152437c27525152196ad98865143e1bde17f86f690cb56cc50f8ae72a1e2c9a431cc2b0cf22d8a269c4d316ed20be1858bb32b1e2dd2416d5b3104b43645784821902a2ca240dc10f29de2eca402c0fd17611ffe1c287152b66073493f86ab29511ff66288c6d17651fee54c8c6d15a51fde17a926a8feb1aac92f463782b618da3f0d2c901de192c3e8c6c50e811f3e1b584948f5308dc2d489a28f375434395477d8c1e435484a8cbe8ee70c749f594f082230d8c0b2827511bd035606a806502211d4618694cc859f0b3ca4347178616063a37bc35b04ea4a2c28446e184ea0c04a0346d7869649847fd962e8d9707441c687f3287a4ed400d819302b51a9e281877f111a25349a7469f83a2095c652468586c254a2284c78d113e4d9ca7286ab01f21422327c2672a7917861a494348b43168432d44eb809a1cba269c2ff2999084638d87471a5a0c9410884f70b7241fa266c617198912fe1ba95468973022406e878089670bdc37b41d383aa074c92c43b9ac420ee43ec44b18132027c00c4471831a0072230c48109a61a6ca7180ed274a40c42594447868a19ec365839c8823094c1004407a5924c042ed804d080b186c36b43bda12a05121dcc18513f50ede46082c8876b187caac43b386da21bc3c0804709620f642a68998863f0d1407282f710a5086e385873081cf0c7c0738149076a086c46687d111b9086e10d83bd09fa0ecc1dc83b70e2a1dcc40d87f684370ed418f89e701fe086a1dac0e70292104210dc3bd09fa039c1d983b9076a12ec3f088290e262074500821b0931039e1de831f01ce25dc1d983b9080a22e427e80e30936206c412900d0f1204cc18a8ff8880b0ef418f80e712ee1f4441789890fea260a1dec31f01ce101c4bb83bd1312193c4b38685105a20c440087951ff243641c0894b120e1b2497b897f080a25ea203c3bd063e193c1dc83b5029210444f389a501fe12ec416880108e6101a208d62d0d56008418f83b9082243344f04411863e1c4c20888cd0a060ee41db84eb0f2a1e2486c90d524ee4c2c4a98911126a23cc220c2590e791046b1686ab07720ed407f84bf116e20c21dec31f01ce0ee41da83bd12ee0e1407f88b31ff10ef61c28863077a0c7c37043bd88220ef418f844708821f444e24447863e1f444ed4441a66e193c220850313420e1445844418e2a0ee41db88ba88230ef438a80e70c9e259c4bf89710822231c4b64411863e039c4bb864f12ce0ed41db83850822260cb0d897b0c1611c423088190f2a3fe2208c385063e039c4bb871507720edc2818c6a877b0ef41da84b908810ef61de831f135e0c7c07389770c9e26543758715070a111c4f0961913b2162423d8410888f140c3e743bd8a020ef4220c71507720ed41db86b3237d0ef638a831f0c9e231c4ca431f899a134418f83bd0d3e11044d584070ffa20743d4871688831a7c1de84cd09a2111c20387fd10121e6c1d983b7012214042204447877a133426c84470bc220840a487a911b21a9c46a45e18d3e0ef42f0469f877a0c7c26684d10c9e262c4c884470ff62682223c4f9099a0ecc1dc83b725c654942e2866d12710ef618f864f077a111c4c584791335111e23b847b13650ef632784d1063e0ef426686310efa111c23b89bd02924a0c46188ed0f524a5c9164447863e133432783b307720edc4c589a10d3e13e49719525012617143368751088d1df632784d1063e0ef4266877d0ff723fc0a488bc8efb193c268831f077a133423b88ff0e2f052446143bd8efa26aa18fc4d10c9e0ef44c8847309a2193c1de899109b2272c18f88d3138d0c7e26883bd099a58640a488c912060c7a1dec3bd11fe0ef43d488250f122084400864f0e2e2684203847b29fe48b409889f1128623f4044941e8e2f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a5439e94e10d4d17f69bf85fd15ae1cf43fd417b82a2014c06282610a0e4bdc39283570a06142c2fe877f0f12403444c8695060e16ac0bd4751a3aa04320bdc65b0b8a05ec3cd474ba9c22b5a2fec50324ee4dfc545450784c20d742f8893b03a2196c0d98208818b05440298725018a141c26d87b30bfa1d2c9bf877f201a1d4443287b08bfb099c05b85fd1dba3aec3c680c128bd1ece05b87230e964dfc3bf900d21aa218ca2d8b1e8e972b4ca2d8ac88e473b741ae82670be2525c32d8ebb037a16fe0618df68a0f141c2df80b70bfa3b743c6876d26fe11cc55945bf86ba099c2f886570cb615b405b862f0b7e0824a9081b5021e2332283c0c52c5a02dc2838edd04d23aec06080c31cb637dc312d5ff2339141e355835d04ce17c4a4b865b05d2160c0d98c890f1a21fc37d8862818b031428385fd0f1a1e4c3b688a526fe29ec93d8ad68a0f099c269c5f129290316867962d21a6186c38280ad04d2196a029c725018a014a1e3c25d06470c14a90832726c50316062832307de136c312874b219e188c23a8edd0e9a49341178f531eea03f41e391bd1fa50c8e06284d3181a22f42838071219e58b431184730e462b44191937e8e470d6c1c481d11b7e2222269c0c509a64dec1c490cf2c5a181c31187b311762acca878a8b0e460d6c416c23f28d11ece1c4835d127609640e88305005a4ecc37285b10cce0d040138d730c7a3722283cc4b117a313c1ad8c6d175e141c28444d38f660d7412c90570f1a1a54a838c532a1e134a3a5d00b0f611a9e629950f16ed1896625945b18790316270874b0c4a1ecc6278c0d15a2538403880c5201a1a9a3d9d37b0f6518961ae893b04b2541c82b83070f1a18923d9d00b15ad1d2e1c4962d0d921aac3a58c0d175e01c4239958f29062dc411f889c8e9713749bd86c92c5a1c1c49d8ac90e962a62191c08f0f65014e0a88725064602dc02980b70e360e2c867962d0aea4d6c8c385bf291a3fcc41e882c90c74354593482d9dc2336c76f84a1117a18ec76e47b198a6516c61f4323864602dc029c0b900a63b8a2fed4e121aa2caa191c6c909c20c8c148877f06f7403415c43238d92023c2c78ad114f62a641bd8ab282a31c940a885fd0646098497b87b110c630aa3d8c1510e4a17f419192f704c251cc3bf8785201a20343d8900d0d2a0d74a90432386462c54416829110eb526c3bf482d9856140c0478abf04ce20b4431cc2f18da543c5cf873d16c520b60478abf04ce0d74a4b90d50f1a1db493b830b16c50c8ea39877f201a1e1c2d783230ea20d7413395208f0f0d5c86786070f4d17f60a887250a0617f497b850b0f0e30bc5b19277104b54243bf478782a21c942fe92f728e61dfc3c2900d101a1e1c3d8d4e1273a2b5a3c3d2f70c9e1a56a7086248bfb140c2fe8b150f0e30bca70878d0eda49dc9b288a111822d8c61080dd06ba22e4186869525111e1e1c5962d0d921aac5cf90d52b1e1e345b1876d117223022fed4730efe1e1480687af0bfa1d4432783230f625384595464f86ba193a3a8c82d0c4b43645da45fd8d920ae2191ca7b2b662b5a15cd0d51049054639282b902a20c8c3129507070a504c4604323a19e181c0a98c2918564deca878abf16c60d7449d825920ae0bfc3c690d9173d054628186eb02a21894867962d0d92181c355815318522e7c9bd837d01fa17f455f875116c5054e1ab87a682a3039c1ab87132a0e0e14460877f0f121e1c8069005113243649b392dd204a4d3c2b185b30a6e197435e8875108605440a9832285731c9446882b92b6651543c688f518510ae639282b90c4a1c6c867962d071602dc9ad8cdb0a2216fca4684a1117a44b4a7d88631dc9189662794fb185d0ae6312962d05721b2405b8ea701fa2ebca7d8b9e8c4b18940488c2e91a32c94a7d8b14919b3a9c6fb807123c9180e1c4860290a303f42398ea4902f073412181ec8e4b214440b88cd04c24bdc535838529c21e343c9901b114a1cec30386570b8a17c450983550e4a228c5338c6d0cf228dc39e8a2c919b287c05b881521aa3b74535878d0f1e11ccb16901b0eaa292c35584db09c2297453384fb0cee49bc37c961306860ba4509889584ce525a40bc85114ae22545358385102e11bc21393f1143e49cc509838904c2181c1ae893b03a250f4463cd652af1225686792f70c0e319450f485194ca402c23a8a6b0e360e2c867962d0c0e15d4355913114260d74428893b03a222546df9129211d22563648751146e563c5164851943e02dc3fac24b04c63aea391c47b0e451ece7fa80c68f63090c0e688508f474ca45e2475383be052a3a5c37d01fa1ca6071917c8e4701c42c4944683bf05240ef4625989e30bc23c8c4f0c4a2caa304d4e11c0e031a2c2c7b129c1077e0ef85850c121c8c97b8beb070a05143c6901b02be2a941aa84e117ce49bc26d8bda8e474bdc5f58385028a1e4c45287910ed61e3480d815f154a0d545e2807108e6413c063823f03ca022496e87290e4a181c27d88a317b62f9c9d28679169118260ef858515fa02dc304449f81ba0f0c24f4609a1aa1e3480d881517d63b742398bc509b613845ed8be709f619dc9378ee52c260c644688aa50c0e028c9e085878182396a2c2c1df0b0a4bdc5f5838517a213fc093846f27e2109c0a2927f154a49cc3c6836904b6) (ReplayFast.packedGroup 6 0x206c3ea834506f70e641bd87d88fab206c57387d5167d206e17882f7167d1ff662582fd06da1ab45d787d586ea03f410e468fa5862d8c52b8349125a038417b84fd073230843ed868f0eda4a84062812e8f6b140449647b1801a2f945e887b10f662fac48e92ef06860db430387a714811ecea70860b2b61035606a82328f632bf45f2877d17a1111e17b80e5088d1e6ea6483a105fa2b4a399c2fd13c5027604e80188d8b0d241a28a2c853f1d6c14f46a9868e405a14fc39106da049c38c942d0d8a4c0496486830d1a0d6415b87330d520a7c14095f90f011b161b693012a460b0c34186c48eb756e426f93490d8b0adc36290c28ea73ff461747498d7e0ada3a1c0e502411c9604985cf03d91c8e30791368d9717d42f1801c8d7b52b43e3461fa63e187c1c885ab271a1d0c35f815a8bfb2facaf28b888bef17f42fb46039156180a353cc4f24f22eba34ac34b20564c9a301ca7b048e2a922fec24d04a22f922fbcaa504a62b422e3c5c715fa094c59245c7848e092c5f2457f995a443a283c4f70cd2122a1d8c37511850b2e3b6900283ef299caf18a6a83e307c40fb834082f730bc61586b5173d04fea489472818b031404980911425031655f808f14ad003600680c502f60b2c626813f16524bdc62a83b117d2093456a815f14d20d2445943b18596313409f8b2925ee31540a48a6929c21e343b683b118a2141c56a8353011e04bc07091cb16ea2ecc08786e3061603f435a82f51e750ec6285860316ea2b54070834f0ec504fe1658c4d047e091c1218be915aa0d742f895210cb62ecc1c085ab0b5a03f46288c11027e0bd4a3242cb847e094c128824b17d22b5459483b1059631521d8c35d2c5a24eca9086ab105d05ee00680c50afe05ec5f483b1189a4bdc62a837920220e7ca64834915aa057c53443b1801a171c006817b17d20ec423a85f682f700342bf817b04c24bdc62a94e10f2622947c48ebb25ba11743038f87197a19622fbc4e10d9230445d98071290505ee006857f189a05ec2e3d00b18a905ee38d90cf2c5a0524303817b14d22b5423a808f1db61d6ca08457f801a2ca444f85c7001a15fa2e3c00d17d20034594889f001a031459490cf0c0e0edc62680b7279a1c8c56a43b7816e17f210ec3b7027e1aac3c8900d0e821edc3ec860704390ede1bb82f101fa04fc3c8878f201a1edc3e487d9076d16160b281e0872f11bc2c240c5801a03145f485c704a609341238c4d15aa2ca497b8c552ab622cc5d987fd021e0d141cb80fd16ea0c3c79e45c7801a03145f483770b8e17dc62a869515aa54d4a644695801a080445845f786ee30b49ee8a6925ee31342fb941915a917de38d812706ee08045d987f319222dd22e3cb29113e15fe1008bb30d920ec6628827185fa3392062c00d185a031462a8271047e20840a48a69012214041d88ad526161dfca0091cb17650ec61c4943d127654240bc82e90efe04d493b831716ea1ed439e8bb28597094456a91cb06ba54a43fe4271801a30b40628c5510420e240a48a69012209c462682611ae635d474080ab06ba074449d943d0596206a138c00d185a031462a814914d2024423c8584818b00348678607029229a406282710f4e0d0c1a7818f06162dd2138c23f001a2ca41218ad506ba548405b8bb3021e51ba062c091018a2ca497b8c4d0f4e0c54a0e417b86ba24ec12c81d11ae644a440d40c581222324a4740538b561c3a006c00d018a014c1d8837702f609341384555849a0ddc138d011299105ee1a58ad702f609c43ec900d0e950ec61a583b1049a40521d8d2f70696405c568429b84a6404a138c379294e19c412686e1151505ee0ba8a98819f0bf417b8b72801b014c06280cf001a46641a5815f06ee1a5480941038e3a42da006c3950206052c1c8871b03a2049c1b480a3068205ec13e8271056e0032138c5f7041e155422c400d922600320bdc3770696054463d410387221c6c0e883950d921d1497786bf056e17dc0a5812706d2028c9c183410536083a067c053018a040c1ca80cf0296096c0818377024e0da40bd914b0fb2211c33882fd02a2314c3658b7282f7040c1a585c706d20ddc27f914b0fb222341d8959f0b8a13844da808904e2556c0bd8b9484e3304c0bdc46f0afd033e1a580cf0d2a09c40bd469584a6313c0ba955b175d09c61bb8270819f0ddc1a580cf04a6313c0ba85d9aab603da138c6eb069609c42e3cc2f02ea556c5cf427186960e7c3ed901b0fb2401427f92db18fe52844ea8c4f0b8e174496e936702ea158c32e86bd106e09c2081d2f7020505ee0bd85032af60ddc12b85d882070d2c34a810304a631f4625469586961b241bb80cf04a622dc5d745d986964f741cf8b6327fe1f6a0bdc34b14ae2994533938725b5031602980c518d229ec1bb80b702f605142ec900d10922caa062c0c500a61a542f88377016e31a40bd8145201a1e4c3ec88a50bb22cac96e94a70c0e08fc32b45d989c21b24585810f10a22bc2073c5d910ba039a34ac053069631a480b8b248bfb11d476e40c5818a014a073c0e70fa90ae6073884284e3039c41941df81ce1d22062c0c518d205ee1bb834b19162c9a0a8c2fd05e22ec2062c34b06ee09c458a8247122a30bc3648b9f05720bc49d7405383be1d4c02980c525ee09840a887250a0e05ec2fe877f201a)) (q (ReplayFast.packedGroup 6 0x4a441654637a14e4dac10444499e2e3c543798f0081430d7412c81d1014220ec1c48449128e235c2bc81992aa218dc00e463d8c7a3f8a470c60f18b10e5e1cb8f3c91bf17c4a9646d5965a185462c42cd8daa1b7416642179f123f947a98e931fc23dd47b0923b0ab6085c9a248dd8b46007242ccf751fa63d4c42c8fe891b33c2c08b8f40918f006c1ae899e80170e2c005463783aa4f522dfcedd0b7e3aea2c3cedd0b0e3aea0c8c1910c6e33f204dc1d10142074441d8187056e554404d451d918e1472354c25903a20d7435448d7928e061c04d48d5804e318444dc5c526b118de13e81930c6d0b36166889a890b461c24248d381064c0a468c51320bd2336216862e91931b7417148c382ca2314822482fa1a2473439a4485905e18a211dc485047506fe84981be906f027409b810713bd06fe0df8571038d08ee36a823a837f071c41b81be9183070cb1b819490ef21dc10346a98e9e1aa4104435186a228ba45ec06100ae071a45dc50f23f51e7e094879e916705949e49044916332b48ce48abaace546407a420d841a153c1034109832204248d2489f80320274043489ba7f60072432c26f01c255fa431c3772681217613294948a1b14343a048498cee5282421c2fb2b35210612389b8907b0dac24287310afa41fa41bc5490b611aa6020911281371aa404d8018906748cc954820e905f075410648218e3607444eb481b86ee4b7a29ecfdf1fba3c6c7db84970a7a197429247d58b7a55a23dac7d50ad21ed45c6480da6b61d1a3fec253048e2cb23eac5690fa91fee084810700311f5617e82f716851f4e1788bbc8f6b0bec59c47b18f622d345f9867d17bd1ec65f08b4f0cee2d1a3d4c369024e0d049fd81d10c5d15a617a85688d531aa400c47a383a2095c10344a988aa12a422b479b800251423a9cfcb0caa24a47d7474b98e23d7a381d31912251aa619a919482cf074412b81668d3700e43c0409781ea006404b87808c07075410745f7890a19aa2e3c017090e49620b3c36902cd027604b809c8afb17d4352456f84f617ea263c1d104b6081a1d2c3a50616490224ac011000a03d2231c149019d1116355958e876302dc76e4397822e3c1a1bdc01701a648da17cc1590cad033e00682f911ae033a0a8ce911d16125c73340cf8296003417c928306f60ec40678151088a093456b874b15162b4c806892a82a30544301824d15ae1b843fd415186ee05442318145201a1f6486583971855118e3a58ad3201a1f648654151985e2b5c049846f22fd033e00682f925064bdc30180b706da1ab41d8837b2592176c98081270e32054406783131d66192c3a082dd098e40820a8c00d05f24bdc05b836d0d5a0ec41bd92c90bb64c0434d80a90766186c3a0857b0afa15bc0a8865909c60fbc21181ad036e3aa475f8ebd1d5a3b0c76081a3806a068a1d8c37b001a0be49809283258603bc2ca83b1047e180c30e81892a221ea4381858087630034961928307621116419844509662d8c1cbc093072d11161bb874b105e2a2a1bdc00d05f24b242e2836d25062f445528093084e11bc1bd8603123a2faca7086090f1a1e4403688090eae110c23183c307b60fd43d1437b88de0e5c8bf8371092a2faa17cc00d05f20dec2228377028a40343ec85c714ca0d2488885f7073d171e222800d05f20dec1bb8145201a1f643548c4b05fa48c4568869f0b8e3392354d2c322222dc42598ad08d1f0bdc07094288c47023ca0e444586f6111417c800d2222188caeb893e8c471aa4509444586f60034129844505f2188c1bb868f20221e6a347d1110019188e9618623259217141bb82531135188e1298832888b0dec129800d06da0be448e9111016e4f4a1d8c36d123a4b0c3ea437b82962f941bd900b17d50dee006836d17ca0be448e911115fa1fa455242f9801a1ec41bd83b11852312c213846f0d1e2994048940b0a021e143b6876b101a1f6c64e8445164a171417c8b69189d0be648e92ef0e5e0d9c1b586230c422dc4568804d05f248c461e831b29e91a3e614846f084e312c17e868f189e05f4592962324fe17dcaad86a68d1f0db448e85c70ffa2c921d8c14b07621a3c8058c2e8d1f0ec41bd87b10f661a3a362d0cb0fb2401494a468f84a609c462943b1801a0db43d8825306f6247498086ad259202dc75d95a30f0227440a88ec886f71ec400692c306f630a45b883b114ca0244a0585010f0a20349cd85c50e5e41fca8d866d06d630f466085f7175e1b24627837912590ec6614846f084e4c149648c3d0b8a13e41bb81450f1a202421f83c509c230321bdc00d25861ec412988210d8a0dec3a992c30d8a094c1d8831d06360de45358b772816038417b87850f061ebc3e087252b522b5c33692a087631b14129955507610dee00687b11042094c364837b173e0dcc347437b801a1ec4410837b0eb61b2496186c50f6a1b24362825310361f4a3dac253063a0dcc51b8a9928164fac392437ba5861b14129837b0ea6094caaa896114d50ec653587b516ed0dee364825325860ec4362881b06f520863d88253001a0db496485c51042247441b8c2f08ea4b0241bc7b1001a0db4410891d25921714961825325e620ce1bb814516ee20be806834505ee2102410c00d259217143d882532586208423a92c10faa30ba410c0b708f23b723eac3770d92) (ReplayFast.packedGroup 6 0x250e4e5894317d9274e70c8f79017e39f24e7c369066a027410349cb84a6093456c43b986f20ee22e6c12726024b2481082a113950f2e1e585cd0b962af24e5d0e30161272627c939a938b493cb0146158c2a27124e3c23f20ad26b680684288327086c171419183a20e34081815904b607441c68103135a064c0c8815b041127163058afe9387293c99b8a5092ef18344bb49bd8d96521a160c249058126ee07f80ce9373043ca2c49b58ae60b8a29bd0d927262e420fbc53703ed26ce86c80fd277d03260648e07028126c602c810c935f0d1417b8862935b096c83249958b4626524d5c35728fe269ea5c877e934b0c9cb0749a385c20b8c193818d0585268634380b0929f02b432b865b0c2e253a154c2a917ea1adc5c842ed82020bb24cfc61b0cb114de29b8a750d6e28f242acb4d28e22d42157c855055d17f639b85fc841f48f410742a9896a0aa2478ca8311e1189e23c8626880f217c203498d89fa51f20f8c00103e125b6941896c929b13ec4a6467386ee267a2b7c1290add08be06c898c813708bc04d43a587520e92168c67301e50b3616882cc909313ec42445c78252171a1bdc12906f5084610887408a4b1c7463a4031806214922a8d6190aa20f424cfc38507022c12319d2dd0c0e18ca29bc6bb0a6d13ce27a84f28fff090c3ff499da592266e2ed88f4930709d49f388e2922f04ac48b4029805205823f6c44f0ca116862e587ec872f0e5c4c142f98b2e02b42d082f8866f3d4cade8fa681ab0cdc06a471786b61c5a4ccc81514e126562f4865a9327090c89b45c38b8600724c8c6570cb2165405640538cda014a391c81517e91b761ad830b295d148e36e818d0a4509161228722931b19a4140498b8122023c54449898cee28aa1cbcc9f072d261e0e089e52871260e7088e27023238124a9c95328fd1a7618582b282db05b434e45fd855217f24c0c469141914de3598a3a89e713cc9de40e78a6e039a4bfcc2f0d6e2e9a4bed3fb02a925ee2f8942292f30ddc57a47cd8f9a494a413c6790df221f443f88272036536a0a3c381028d229e8c3850f20d10f3e22c8457079e229a3bac32723bd1d0e033810c8a7f15d400e420fabba083a28fc3850d6627e2272c5bd05a913361938cce812b0d4c04a437f86fe04043a1404d899a147c026412181c2048429f84e50ee925de07f913e8ebb0c5c3ae497381fa0bd4b184143828640343ec962092430bf441a491985ee40fc4aa48fda2f62462275c38d124105de1b692cb02ed0a1e0fa9240809b1334275804d0bce0a1c0584405880a23f2241c5a502d20722143c2870905174e04985d292e31d1c3a291ab0aea4d6c37284c3263125b697195250d0602c42ca85db0bce4b0c18882692a220b54451496b8bd6196a4b2c38f26961d1c13986d30db2185c46e865a918b181c29348b38c0e1272232c165208a22cc23288c48fa30a1c9a54735ab7620aa376c96507c91af6aee90c10cb517ee30d87d0880f101c3764239aa4a4b8c2a583610e320e2412c81d11276226c2fd8c7504721d34ae046b58d6a1af2107d239041d17d61b585f50a8a1cd24b2c9a312c9259e3a680968adf07441c6856e92cb15dc849823692c33e6c74484391f4d257e17488468d9f0d8c367494f8b3e0072176c2ed0a7f253c93b44e589ca40a2292c53f0a49257626688f50a3f143c28f495babf253a4086495992b228a40728a5492b303840718b608a3f186c28f41ed811e07b24a9c9530efd255e2e2881690df0c0c437495585ee0d141cc488385ee220a4a9c8272075253e07094c2912b0d7444a4383870604f2348c1010d7640ea2efc6910bbe0c0c2f385db02aa014a3a1d43b0e8523a62458017002257e4474494d8cfa564a4a5c6070b9125261809466928b0c04957494384a22aa24a0c2ff23fd24f618a9108927309d41809120926b0f6c25d493381fe3d4a497c30b120d24b633d9592925715d4444491783ae1872489c2750602059415794c124111b3e0b287a28827448ca9b80f4867f1e7c07a42bd86c21c42154d5e50d662e32084c64b2591041e0b9833f122503ae367838d024e0d94181841304ea4f1c48b810922f6007408382bd297e03ac00c82b103ae0aa2494c347068a2a2245bc377116d249e6368ba48e870bb43a141d98faa07642184045808a070a2a8c54d0aa2589a30ec38d2209165e30e859683b3076411a4921830a45947514919a5920d6447a41918002064248bc3032429244e18183c8922303f417a8af6812b4ad404a94aa921f0eb4764435186ae0d42486c5cb1665242e032810a8b83170421845978b2e196247fc2fb110517062e0834091bf0d1c1a58ac4905f011c417489f866a227a41ec48110791c96128872490cb099446f479b869e2192154c2a90f350a7e97b829e89430e1c250437f86fe23fa2aec1d10ab9238e1c688e2920f0964a664413871a104a175c2eb2c651ee61a387b8920714cc681490186ee32a2144c203051123fe080890e87930d8c1e4411587e2045216ec36d05b923f626688f491ef03848be48f586ce02a439842cb86c60b2a479c375048253221cdc347073523c6afd8b0491db094c123824d14f923ae34d91ac91d30e0c3c0417782ee011402087808d3700dc34d48e58382482c0e3419183a2064244dc02711365852165d01b0595235e01e83d88597))) (q (q (ReplayFast.packedGroup 6 0x1b2407b449ba5862b6c35586bb01ee238c48a8a7c87db03fc23f837f028e052455396070f1e41e425d87790f1a207441a811f05ee0fd42b3849b258613ec56d437f825a0dfc00592c313562b6a1bfc147069e136426e8ad1159603fc47784fd2c6219f4b1288bf05ee2b6c1b88aa70baa0fb20b6d25f0eba21f20a3d1991416051c50a837f142e1c4450d90cf0042181c50c86bd141a162423d860102da21f443f88851026406c43386450496281438b8a0720021f920b6c021143258b4355838b0dea1bec33686790cee0ba417a8a07142228241ad82750e2e0f040b686d309e6044cb0646019432285450786010b963f8a35ec37f142e466450587111436008450c962d0d56135c26d8a13142203fc81d8829203649bc18a86bc8e2346645058147201628521bfd1991416051c50a837f2016286a29dc3850a750dfe8cc8a0b035e0dfc50942eb81fa0baa35ec9f911521aac9a58a08857b0bdc0728834828f1af415e81470d7b134435e87f6828f13740a3437f8d92282486c878f20f20414b1686ab2076137450842bd8296284c9908a170f2622943c88757028e54c450d90cf09b6181c4c04147857a051c50b42bd9426284442a851f1435051e50884d91426051c1bf8a04828f03fc15e8a1b2c5a1aac0a3903a857b56cc3c790790f1a20743488a09070e1c44503894d057a2862388c38706b61c423fbca051422205450d885510a2284a1bfca1125ee1af450d8a130fee283c27c837f0a3e285a1bfd2f714360e14130850b140e03941bf8a092b5a326450c47f7a5ee286c1c286bd14260984508961914321fdc27d8a170a16326c50346bd89a21af443984d9142d1af62688a1104c2283c26b86bd141a01c41e284771c561cd476647f78dd6284439086770fee2162439ca110dd6586450c867710a2281413092f7143631b442cca090e7a281c079860525a5214642888151435214610984d7141a58b486d84cb016e21445044855ac5a1aac97b8a0314090f2e1e58acc8eb320744c646d186a6023ca0e9411063a1d622eac25d076e097413482630baa433c5988a7d0da22cbc0a48a2106a6023ca70878d0eda48b40978b21106f038441f800a8da329f48678b3129c21e343b6937f029228822eac25d04d2098c53e8149144217545988021165e4dfc368877f15e6403486d87e3a6420032368c25d04d2098c0a485d5166200845978a7d14420d7c9bf45d584d20974a2544f19e9a3e8408c8f1a846b3c7c7aa81191f51018603685d50cdd014612e8c6107120cec12e812b02524d8400c8061046a018c02f80270b8a0cac09384f12bfe32b4104883b25c61f8c18283110366196c41b84cf00a21b4482e4837801a03fc69347e38656510a3d4c35d04ce50323c5c24b10e51d8e2a387298a9a196a36dc41f007a0f5a310c825245911a607f87288017002c2b3814a86a30e0498593e51325002e2b3876316fa00845bd8351219e181cb168a2f0f4e2d943c58ae90c421b6c3c687910eda1d5c9b28b6b09b62d649bf8469151a2dc41ae883b00151b6e86c932116821b6c5b8478b8ec62df4867856700422dec517962d0aea084c86a878d0eda4dfc1488a8d01120d74242c26309091d8e3c58b79070a159c51781450f1a1db43b180e309ba2daa3c5c3850ace28bc0a2878d0eda1d8c0718b6b09a2159c5178385028a1e343b6876301c62dac3c790790f221d5c5b880ff0d664fe426d8b588ec72284a3b8b7b16ca4444546859b86a61d8a2b3c59b16f2159c5be8385028a40343ec81491696432c123824d0f161ea4574459b89b22dc42cd81491695166e2b38b7d070a3fe43c988a526ce1aac07f913f0c0e515c5a0900d0fb21e3c83c820b0fc62a345bd92ab09be2dac0c6859b08fe24d42c047e38ace2df41a5817516822454574900d0f261f6445294a7108e4b7411f82e91295159e0a48b4b0ace0db448e86ad15d22d0410ec2f101fa0ddc123821c8acf05245a587e316f21b245a082f101fa2dec1a58377106e2dc4363856715d120de41b8b6b02922d2c3f18b790d922d041788b7b06960ddc43189f915d2212e35589d4906f1f8c26e8b788fc705245a58b7b06960bf49ec932716e21f6486d900d21b22d023d4d55b15191e2e6368b408d430ddc17880fd02ea436418b929a8bd7019c02c842283cf09f4211419184ae06440f3955910620da41ae814a876b3c6c1f98f12859b11bc2398a4684fb136c91c41e784ae06441c6961503a255640f3815902060d748d489d7076a09f43d4814a83cf17acab8419184ae157403d89e5024e0da40f389e113ea06420f3c9e5059a079c184855d221e017c02b8137072d0b361c6836903a2049c08182572ab2157415b910f02d227d42a1936883cf15749128185071a252412b89e50fc6079c00682cd124a556c5fb8bf117b255143c59320859b2154aad8b830c262e020f3c9e5071a0da40e881270206059c2ae807b04ae55640c287fb1292454441b805720b6296c350820903ce06cc1cb41e780ae018c45e82cd28c6134426b820f03ce21640618e111c6a38bc7218e05109639124f2c57f0ab927862e285eb004e0642418c1d12ada41420a3c8310f2a051a090c2fb0241277e4fc862d0dde56224edc54314b527661e9923d007a379a4ebc71d0e3e00723a4c74913ab0e443a247498e924bba4e5c325240d) (ReplayFast.packedGroup 6 0x8122c7d5c51499142e390902f02e90ede86a87930f72203c462820486ff0ddc1a58631209a404a1a8c6c906fe2aea130c395019e0ddc1a59607201a1f6481b42058c3e2e141028b9b00422e741308a35070a0d4454a8353076e2e5cb0c941717250ede1308a3506a22a54047861f170a08145cd80210f4a2e721a8c61f170a08145cd8261146a4a0c8888b97172608e43138aee84c3187c0a48b84840b187c5c28205029228d2102c61f170a140c1308aef040a2a549bf877f201a56cc1a88c85173908161308aef0c3e2e1410287372b6604fca2a878d17262e5c3b685f104ce0a4432b865b011215b463092a30e0618ba102c61f170a08145cc858f1739098630f8b85040a2e64130954915290986130937b172d09861028b990c3e2e1497b850b173a2cec4129500840b0d5c30f8b85076e2e4c884877f0f12403444c86ff172e4354577838904c223548258845040a2cec54a85c503a2231a1dbc61f170a21545ce90cf0c0e20e454a885915de0edc44a82670be202dc32d90d5037a1e344828cb6876f21641db8b9690b3187c5c2950f0e2e2cea41cc50326fe0d443c48aef11324bdc41c8b9690ab140c30f8b85070a051440a878d15de1db4a83930b1529187e1bb88591736187c5cc839511024044423461f86ee21645cd88550696575c1058841073e2a5457782530c3e2e5a42cc859152a15545c2802106c22e7480594e1172e1e34a0781490eda2e4c95a8a3490b321645cc9111250656e45c98b9710e61d243be8aee90e721645cc885590aa2e7242cc3951102216454a928312a22e5a42cc24d072a2204672485586f2215417b8b3b25862e6c1a584d923ca539489f900d0c0e1f641cf823f1146094c5cb485586f2215459d92c317360d2c42bd535073921561a2893109b22e52428cb8518da2f22320c6411fd50f4e26883d2905b04b429488a116b920a61b983791739204e42b919a88570d6c4a041838a060d241cf94a10fb619b43b6842b0305018e03191ec8e47002c3918c570cfa3102406c43109811e6e04283408903003c38c92c910be176ca7484310f02120427b44e5a0e21e6a043c1d72626021c119905b20ba13921dac3b513b91fde62c9279176d1c4638883fd07ee3cfa3b4c0fd01fe2e7a33dca730cf6298a3aec51313091d4e9b38c588e4719e433d8c428bef17dc70e810c8df7077419a808f148d19be2db93330c5d175e00580e10df50186030866f0bae38ba2bec59911b913c6278857d1fbe0fc47e1457d87ee0fcc7df44f19fa23ecc1fe8fd4876b13c41da852488ef11dc23d84688a4b3c2c08c8f40876b0fcc1fe83b502323d1a251c73120fe14942be43358122024c0a3403f82ca0824251803f066917ce23b8b3c8b1717cc2c544d589aa21022dac3010b6919563be8a228c2b1c8c5804603882e46e2300c6010c2a2fc200ac6030ea6195400a47119e9a3d241f88f4288733e647d184391d0d09f613e90a68cc70e0457d46218c162cd2307c60b0c1e2c72301c7530c060ffc1f88e328c0738b41fc8fb08c0318543078b0486770dac2f1860283a70cec0e944698c02198c61892c318660aac5e986211852048461a83850292296423484dd1845198e3108c29024251c461a462189ae13645fe8c3100e218845d082f5136518861558bd309a218046118121186a1cf40a48a590c42098c560460185562f4c38880f901fe03f46148ba1070e1d74619952525c6152c26c84d10d4a197c33186008ebb1c4407f8c290eba1364618475d85562f4c00581492a1e2962388c00b024230d41558bd3029229641c294e501c20d3c47b878d18661db4a3f8c23266e30c417d958909a230a2223c2fb2b1104861558bd302922964b1686ab004230cc223800b2a021dfc3e287bd1742436c3648c29186203fc090444785562f4c2238717162d111e1558bd3029229640108c330a06433c30383511582111c2c78c30888f1c441558bd32c5a1aac8678607088e409c5d0471185562f4c1ad838b1059111e1558bd3029229640108c330a06433c30383511582098c39e42ab855630a43888b1706ea091c2238c3105fa4bb461a960710c61e3c18b834706961f244578ac11866029c5d044478eba002c3888b17258630cc22389151869111e3888b170d92111a3aec711135e2c5a388c711186a0aac614892528ae002c3708ba08e2346d452c839111ce30cc1a5871118621b2445b8ba08e2346d452c839111ce0bf461986b1abae211a223c21d17410aae26891b514b2049c61184d918620bf41558ba10e2230d41bc95a518661c641b689e3162e0e34223800b04ea1fcc47e444786f20bf407283452a6619ec93484470ed2214c3ee86b100de1d54af586fc8e230aac86d8ba0855713646188c23236a29641558c3306da1d7461a891d0e211d7626c8c6d18611c4610e8b168d1f0d2434741d5866207440ea880d0e891bee00580e514bd1bd61b189128d7b0bf4322c6b306f24ada240c481090e03d2300c30505c117f61a589008acf2c341238bc689e73e3cadf8f8a855317f41548bea88b7116c25d449ba5864c1407a437f86fe126c9618ad509e6515c3708a9e89e74b0c56a89771501126e1bf8395019e094ca5383ed935a1f621bfcad109c2137455a8acb06fe051c07f8149154e0ddcb0389f90f1e1de41f680e50ace57d424d82f115ba)) (q (ReplayFast.packedGroup 6 0x32ac18d8777183e1efc1499524859b07fc00f8c13058f03fc38b8b1321aa1e343b682c7183e549441f866d0eb2302a163c71716260e04185937f22fa2aec06e82630b0907fe0ff828782922f320ffcc1303fe307c3098c1c83ff3074609837705fa2484b0380dd201a1f649188abb25064e0c0edcc19032705cc60141778c260ddc27f834b0e261cec9b3959f0e4e158c2d986b90ba2077c43687cb0d01055619a8a28822b02ac1558e6e82030cd452a808f157903be1f3800f002226da021c0430b561944451825f12da040426e814b0bb603bc94192c30e32049c1b693010fc21a0c1c981150f0248140ed89c4822b57e41434101808617b4080865082131dd40c940ef858e179c2ed81550bde177c021810902ee03bc2ca8309031a16040e284e111d504264b6814a820316542cf80432a5e503c34183290b8501be01981148087010c32487090e5d010e67384dd09c2136494192c30d1a1a0c380870b23b20d44084864b01e64b8c83f8327064a01bc0678043034243d416f84f119020404312845882030ed41668711096e04042f980e11e2a0ff47844043802a44d4021406f8c964a0c037913522a6010e81183d10086115c2de82d5038901be325907f068604248ec928300de3fcc22c82d503fe57fc8ce81c480df14a400f92e301e64a0c06782ab015604bc7358e671cda39947348e630f0612dc08a877900de047a1d5cbc117f22d4c15e8bfa86a31a0c346870b25064b0c4f5865b05aa261a163d2c90ebd0aae37d9330841b4b0c1ca82ab001608349828c07057a0b82106d2c302e6002c1a28377282e007a0b9c2c707560ddc0b787b3183e07bc00f902f041903ae093863101d60c0c0b983b906a10eae163847906ee248c00f836d07561ab4102856b05e23e9a1d5c2c720164b0c1ca8b5f124a0b8626c80ce853f0ddc129829e858f0ddc1298249053f0bf44e6429b86ee0e5417e86132b4a033c2688c0684df09241bb82fd13c61f5c5864249849209bc60a8bff06ee05bc60d8923003e0db43568c1d28aa2c3c14d8593156d0a6e1b686ad2ab63072137cbff04de307497b838f161e1d1c213846f116509be5ff826f18364a0c2aa8ab684df224448a8ab72ab62c3a124c20504922c3c1008253049a305455b92f7250630744f78c1a849308141238200848329dc9418b1084530d241bb941684332c1c1a48ca0841b505c60041058e4207ba032c6c9040a0bc426c846300ca083431886c9040a1364231810109ba0bc41ca810f020a0a7c2b5911104a609ac795420d8d92081426c846302021374178810f041a0414473856b1b163a82106c34b09b2118c364820501fa0bc40938373072a1c6c25a89791ff2043c11f878f0ef21f2410685670bf616ac1f280b7129e525441a81230d7e03740368745064a04f422784f721c6122438784b1061e01ac0bc82c704de091c572420d847e4bdc3a4904d014607441b4820c83df136423184dd0d9208141788065020b1b241028373181208744fc884b162101961a58930803f007c528810514a6008451f806504322934941814725ee090450e406580ca293c0828a530d92081400f8a51004228fc9618a2705d607bc50e86c71495086600f8a51004228fc0328a4f049e0924506875b1439041600f8a5100ca293c9618a27233228fc4e183611492232c102896d2a42098c2ea8a4d259a051a032c06514a608645268c6d040a0414a2a91cb143904160328a530432293408286c5147d086610c82050296007c528822186c2145210cc06518da294a082c105147e007c5288361047e01945298c6d2a420812082c06514a60bf46368205020a2934124824f0e062872082c01f14a24a0c0a3834712e9019600f8a51004228fc1bb8065144e19c449287d914961f1486d820501fa1ef4355956113aa2872032c01f14a2008451f8367107e1ab448e8a49040a28744548a4b080a29341248200803f0a6c51f83ed1496007c102945714a658b435590cf0aea0e2c082810f2b1e349c513835b1d4e01944448229016d01969aa889c803f0fb4525802d053628fc1c3850b149e1b241838a53070a10a43c887930f6e229439c86ab075654f40328275144e007c26e8a4880cb08fc16f82e102f201940868129068208840e5821914390eae14d8a3f0a16293c18383ed149603fc3648a53070a10a43c988a50e721aac89f8607070e0c9c1a1832907560d7416f82e1028e01943ff810d143a005c996450b87da292c14d8a3f0a16294cb1686ab0c3e289c07f82fb104d187e14d8a3f219e181c1f68a4b0e7a4c843c887b704c617540a383811325142e1f6947114950fb614d8a3f09b213445278a4909f6142c10290db14a60fb4a5a87e5141a289c22088151439142e2688a4909b2293c14d8a3f18da0df407e8a5302da1aacb16416d85ea19dc0b686f887db13645278c6d040a0a6c51f8305053628fc26c8a4f18da08141c384d11492223480d92530a1209b451382fb2a950a6e1f6850b14a60a6c1b990db04090a6e14d8a1d0a16294c1f6858fa1b6187a14dc50b14a61c8481792f705362932285c915143a163c285824d040a1c0eaad8a0c8b1f575ca5343ed8e4240bc525858f14a60fb46509457143a556c10243ed8b1e294c5258147049a0de41f694c88b1f163c52587030c26293a381d2f7143a1bfe364861f843a) (q (ReplayFast.packedGroup 6 0x13ec27f8bf883070d2c17089a903ba402c48a82bc807f26a410582050dae03ac0c181ff059a09942d5812d06c60c3c9fa936f08ca016c044954d1d6a171401f41838416081436b80eb1352402c1bc839500160d8c0b28183061e08fc2b382cf08c9082e10589a904ca044418180eb0b560c74166c2cd16a50c762f8865a860704442828379072a1f643ed900520364a4c81280cf09a24a12105c9a92016002c088c301022107fe2f8885c809f0d2c1ca80cf0d7a03ac1bc87371ff207fc027801e83db0c0c1a4801f024e0d141a38719201607b417780eb0e66081418e928304150c7655a800b0fe62c32181c1ed06f2322c07542ef98da03aa170c17504090b161bc834b05fa215a124c2c51ed105dea388b5682a709240a9843309a203aca38800d02ee4a0c11c8c0d28aa2c2a124c0eb24fe1acc1244287a00a54c4124c4d1019d054ea8280eb29c21db495a801f0f262294a9884d108c504d62e78479132d03ae0758c1d02a62f24143801f069204d4aaa8c14826b054c5e48287003e0d240758c1d0492328458782e1156e4a0c2f88c1b0a0604d4a7080890f1a403429887d90d2a2d6a170c1530aaa2f22143c0eb183a0a1c8058c14850f03ac60e81531792092440a8555161e057c55b4153850e03ac60e8153182a0bbc55b838504ce0b8460d83570a0604d4a0b808917fe14ac2f8865b08ae195c2b688cc85df0b8460d83570a06023c09ac0eb183a209409a42e18292007c0758c1d070a054c60a87eb156e58645ff8353282d054e0a98c1b05c203ac60e838522222adc12881490c46007a170c149003e054c60d8bff08f214043138b0f04723b6c55b415381d63074a2a8b0f02a6541c1434153956e4dec14340eb85c2007c075815317fd0b86075814904922f220a9c2491792433c010860702a6306a075c2e117920ddc9c9900d0fb20bbc60d87132b8a305497b8b0f0296091c1db895501d50bbe1708bc9272640343ec837722222adc259923116b60bbc1f042e180420b8486c9321040a0bb686d800c85c3052400f8021183658b435582e116b60e2c38d878d0eda4dfc1488ab701120bb4483825920721d3a176c149003e008460d878d0eda0a44044937f156e58b435582e116b60d6c867857505da1b7460a42ed8c621212170d5010efe40343e287bd040a436c9908c0e8527081401687f3024e0a4a166c34922121db43ed83791246202c42085010bc2081467082bd80162b94543928303210a4e8da801e83db0de41ca81ed068a0bdc1ce87d9201a3fe4170426197824f5c5e24133803e4b0c29480f304c22f0c5aa8bf92a4a00841a785010cda302c09984e5070a1dfc1029625201a56b415e82590229098600f804304c20a4c1668bc717820b563be8af8859b53fc3c1881f0efe403427e80432a4a008433684e52b260814ad6823f057a3064589918f18050af6ad984d916150a4e961804300162d4c3138ae484c34b0c13086851689098600f94ff0efe403408a82390eb653845e6424f96a653fc5fc420da6021c043a041eda586010c0058b4503da164c54341eda22205cc5a94197829214a20bbcab328e22ada027c39500a6033c0cb82f1040a013c130802d0e2a0e147fc878d0696154c80687d9294e1e4c45292932036049c639891502ee03ac0f6820b950e1b8453b41ed847e1c841ca81ed09a6002c3f9856683db064458340eb84922d6c55b897b1829013e0cb82f1040a0e147fc8793114a4a4c80687d901fe44fc105860701d6092460d8ab710be1a7c02740eb83da51540758a872ab22b92075c0eb25862c420f6c1ed041a305c2d582650cb108360219111041907b655a8ab700862ae20cbc3851ff240343ec88470f262294949893124ca0e841a3820504a6065c55a8ab71572177c54341978742211c1ca89e304a6556c5888b0f0086159a029cc13032e07b400f8053260a307c1278b5f251e08140a4837d27122f3480682f10fb25762127cc13052624945e640539826302c1498bcd00a60af45af40539826065c0f6801f1816093c60f8293179a0d2c27d92cf08fe0d94166827506060984b038c190f1a207480d8771084a014c06e91ff056648cc336872b0932171421a84531805014e1bb80ff20ea1aac029862c859b093c60f8205058f0d2c45b429383da0a1e0a4801e849f4b0c5af82bd050d07b60cb8c1303da307c02192c318322d7c1a7824f181613f4a3f88ef05da1e0c3b6866d040a1de43ed952525421cc45e68abb064e0bdc441839b01f2560c589424fa5862d7c1a780e1266e4aaca8d8bcd15761714127808f025e1dcc34741ed982607b45e68293058e2d7a149c9a72a0107b60f68c1283ff1e34806886f0fb2178410241ed8a060d5c1bb9607126224946508c790f1a0ba45af8b131576095c1654197983a07fc00f8293179a0bf40f68c1f2a1e2d7c28189bf157605941b182cd01ba16d41028829116a065ca45866d0b8a02249bb42cd8a060d2424984d50b8a521c58941ed982630740ff801f05262f34166834903da24240978c032222023c55d41ed85aa2d7c166834905fa1e143c1876d0f5e1f043ed839d063a0c6cad4866d0e5e1cc42e2836b157609340f642d5859a0d241b3883f0e62302c33684fd28a651fa166c0e101c62d7c41f8c0a852707fc00f8c13183a0b345af80e1069e0bec07f958911fe) (ReplayFast.packedGroup 6 0x435438b8b0881db013400f810701da49b40754107807e1dfc8068b5d0e2e0442076c77f201a03b425a812081db1364006403f8efe40340768107007e0034090d389085208143648052807f041c076877f201a0084029933706c2013401f94e501f247940998387060e0b0c36689a2820f03b43c1877901d6048408a802100a6041c3bf9005201a10a49598c0c82431e2444c804d2096007a08ac04d003e304407f88fe81db03b426c8283009a1344079819701d60bec1828f06820f045426881070e420034076877f201a048407586c90852014a090c04d003e540c0834115822a138c08a80ed0d92014c0838721001a26b43bf411589b2013400f81070f12226482580ea820f03b4141804d020e065c07981150242304426c80eb0c0a0bec4b183051e090486026801f020e1e0c0768115181213f440f877f201a24b407586c90852307a08ac283009a03cc0cb92832c320452083c0ed04421dfc8068107183e4bdc088d0d51621041e214810589a23042076c35f04090196048952a809f31b4032404d829200fc0268bcd29c21e4c452878f20f21e341c280ed08c603fc027900b29a64a4c5e380eb10be2f2c26e8bc308fe328c22f84ba81db00fc0268bcd009e03b455094e10f2622949598bc702be205457c40ed807e03b42688bc281db013c01f80ed178e1364075804d10be2f2c5e6958d296903b601f804d20162f32026c03f043e1d1c01f821f0e8a181c027812701da01340828aa0809b00fc97b8bc7009a44cc5e5410586d22084333883b056d03b601f821f0e8a181c027812715f20e0486a87910f6e264c550836901464e0c303871b095210b49ad85f108b212b4023917510660c740e582be809f00fc0a48bc1009e2be4237842701da2f3410f88b30e8d03b6213803f08de05f457c404f829200fc0278bc725ee2f345e0812701da2a849418bcb09fe53843c6879520360414027803f178e4bdc5e6871509b2098426e8bc2820b00fc5e58bcd01d61f9401688510fe62d12076c03f0292013c5e392f7179a2f0404994e10f1a20249ce8bcb00860db483f81530b8a27245e140658a120812026c03f0099013e01f814917820b5401f81491782013c5e692ef0c0e32fc40c879521b24c84076404f829200fc3d98bc0809b087c473403f809a013c01f8065162604141608c1e820b00fc032804f16260134082810722222aea083c37511e64dc41224105807e01940c9804c80cb4664032810700990196026804f04a618c41ca806503ba0dac053911120fe1cc410285c5233204443038ff105e21f7c4338643020a0484ad181fb0f0220bc4e88f9b12c21d2a082c04d072a4b0c26e84d908da0eaa032c395029601340278631072a09ac08280650243013412988e702221cfc7c9838f040a4b24980854b06661c6c1ca80eb11021adc7bf80cf062627441a6868905421a5c8ae824882234c0433688e7071e0e54106874101d61aac4408886820b4b24980854b11ce0e3c2ff835923160844106874109865232026c04f072a0414075804d23320444586885f05fa2c441a5837727b2569406784d116110446082873301d5013608280eb072a013400f82fd009e00fc1bb81110242014c06786132c0e40343ec92310482581c3c887b706ee091c10e8863040a0c64a138526824303ac17e804f007e04845898c03048e05cc60f817915760d1c049839b0fbe1ebc4ab92c882e703ac39084d102e5048617e804f080e436c2c78205162203f42fe4111820a013c13740ed840a436c067404d820a00fc0ed820501da300c09090db03da300402684e281db076c1028349020a03aca05876d0fb604440768375048e0bf41cc40ed820a013c01f8b1301da2c32088d40b0f12226408280eb009e12fc5888891209629dc0888ae483db013c6348b0683b70d241b9810501d60bcc0ed824707321f6c3b6940b009e08620edc10501d60bcc1b9804f194e2c1a082d19903b6013c0f68b0d0086041458841ed8dfe076e01f84d900a5060ea0580910f0a1daca474173809e00fc5898c1f18160dd442440ed809a436c271404f8aaa00fc0278abb25ee2ad40768ab9123a0d0c80b40ed8e4203b2027c18325ee0e443e7804f003e05cc60b81ef053603aa0c5c2fd0d6105ce1c887cf020f094cae2810700ca09c4075410782e63002027c18307221f3c97b8395020e033c027837706920d8cb03878d201a1f6449f839f138e305a083c6c701d6062caeb8377069200b4993839f0f8e0ba4083418ba5ee013eaeb893f009e002a0c1c03f030632545af4183807e07440168363236a007c093861d040a05e41638c1e82f300fc888928303b5041e11f83c9040903b655a837f1571013e49b881b01d61b24102403f8aaa013c48a81ed007e410453b94e102ea40343c982050fb22294a53823f0c65013e0f6803f20820de455c824d202500fe4d481ed007e2d74027801f205e328458880ed01d61ad414940ed83da402c01f8c17009e40bc6508b1104b626a45ae810705c1013e01f81ed13522d748058c17005a049c40a8b110fe6081417786a102f24fd201fc0ed007e007c1b489a9009e0b140b8c4d901d503b601f801f01da0d2c4d4900b16b2057c6508ae481db00fc00f8379030605944f7820504ea0c042da8171241203a4076866d03fe50c4a50888d047e273c0c58a3883ff))))) (q (q (q (ReplayFast.packedGroup 6 0x2fb400581af18b2072c59687fd05d5072e22289d4835f002c1be8bed21b240343ec895505e24454625894306d601c617880fd09ae007c038853b18b2065e48e821d1659064e06792e3001905f60e8835d07120d020bcc5c109ed05de038801e82e74edc189415d86ca052a04ac9d3012a37920aac98b02a9054e7608ded1c9d01864b7836d26021c240ae8061082a15c42d8899d0b9a054a0b8c24d14f1054e20a8571027a125484e406182ba4c0438492c912de1c6403084d70b5a16740a985ff248a14842dc88e909ed054e98092c90d96438c1b681532592178c47a817280c34c04384815d09c6007c4b7817100c21a6c0dd882b21d201dc0bb85990b0e11dc09b833682ef4b242d885ef133a1202030c01f02ba0ecc0304173a40a10c20b8c15d003e0ecc0de806082bb4c04964836d0e3212bc2528153854204f2099c03d022104c64cc8a20825f188430688e0824331040718a6c822b002c17d82f717d9044e21d94028223434443483d4820f42248de8232820b0f7400f40ed81da311c33e8b8081db19dc33c8b6e81d71d8c1ec40bd8bd202f405640e18b2e422a05ec9d72b39025606180bd1d0901f676080c11c9d014e3b183d6809f019c8f6404d88723a0c21b8e84808715ec00ac423002a007a020c3c5003d00fe1b28382803f007c026814a803f010c010804100fa4cdc00f911109a2014a00fc04d003e00fc02192e30b8a013c0708021008202545439619054e2aba070c353011e205ca4d87aa812b2ad4a2a8aba80fb010c020803f009a007c0cb94770b360254127404f8086010401f804d003e013c0cb859b00fa02568888ab129fe2a1a027c04300420104026801f266e013c03e80e116be054c5a9407d807e013400f94770b362c1c11c8aae80a703ac026801f00a60e140a98b5317f60384223404f80864cdc0758021008200fc026801f222213440298385009e03840bb404f809a007c2cd8a87088e2aca021c03f009a007c02180eb009e0d3ca8094ff01c20bec604812f0112166c55c835d00fa2c441c4825903a21d3c630820702ba07cc136828f0f861dec268811480fb00fc026801f009e5404a7f8c09008603ac17d80e107025624082404f8082013400f803f16ba20b402180eb09a22d5c07f8041009a007c01f8291011e2a1c1ae9321009e1e443c78b5f0eae1de4b16838b219e1aac30390cd04c613a41d7846705d24fa2027d27f0d6613445ab4043808200fc026801f008613744164043807e013400f834f2a0203840978043011e2ae2021c03f009a007ca80927709ce0d7402182050d92193ca9e8c1f182e09643058b1108ea1272021c04d003e0384b154041808200fc026801f008600840278c0b01c648b4a3b8abb2222300a027c385258603aca92868925c600fc026801f009e038c91681310a3e2444102807d2222162c2918ab280fb1cf402682630555013e01f804d003e013c5fc92b515624a0c11c8c0728aa2c22027d2c301d6549434492e30b1631b4a3882050a463012021c041007e013400f804305220224027830d00fa4d94a39937f17f22ac44838b0928aa301c45c82670be2272a03ec041009e013400f803f00864d94605838b26fe22741318ab0809f013400f803f0086228406e835b009e081413a82ff0dee4f9cb1693651815013e0758c6d06fa03ac026801f007e010c45080dd06b64d9407e82f5181658b435590d90f1e1f24164826d06164f9a021c03f009a007c604947f01c648b418c83151572010c102804f183e58b435589f9182206bc48880ea809f00fc026801f28fe0c649168ab901c6010c102831521b21e3c83c8691182224440b8404388822c4439e823f04ce527460b4041812a010c41f873d007e013400f804100fa10aa020c043107e025439e803f009a007c020804f00fb03742cd80ec8083000402081f9014a04ac03e84a0809f010c1e0868b06b60bfc13a94bf012a20fc39e81071802013400f804f183e04440478ab904b2099c5889455182d044604a8043107e307c1c292cf0002057439e823f05fe09d41c3804d003e044455c8353195e12840e581e90f9a1eaa088ccaf03e1041e01f804d003e4ad4076c2631571025602182ff04ea0d6c01f804d003e228414880dd078210aca5f868b0dee02540b282aa812b013400f803f05220224083804fac5a044c36c83ce8087013400f803f008603744508205107e013c088878f0ef21344608889709ba03aa027c4d1009a007c01f804301ba228441f8205183e43643c988a506fa0d6c60892d10d76013c18694b30c162c44a7c8c16808708141be804309a220fc00693890f26229426e804f80a64a4c075404389ba1344b16835b22ce1a2c13c869c807f03b4010803f0efe403402194e116bd010e38b80ed25c61714010876d009a007c0999283008658640758173107e0484027835318162c4c6018973039a081404a823f0e7905ce0768021007e1db4a828b5e826703b4010803f0efe40340998b5f2b662b92099c0ed258603ac010876d009a007c099804f18322c4c3138c02826703b497185c500421e143d7804d003e4444090835302662c4c0478816826703b496180eb0eda013a090c0ed258603ac010876d009e2aea088d0d92642081486d8c1081db03b43bf900d0fc503b626880ec820f134402940ed81da00fc5aa877f201a) (ReplayFast.packedGroup 6 0xecc02f869b2b7608f42b685770029017e081827109be1b3498292c90ade0e341b481d10936025c09e81fd0466017c084410384e215bc1c6812703a20da40b3855d057a128c2b781670aba556434f825706d22474941812703a20e3408184d1020e42bc171830303ce0da40884303836615b44de411180ae04449b441e786d2273c0d981b1022300540f38110857b017c92684d1012d09c613893830321083e26e84e1041d09c60b38270856f1c1427082bc84e30adc1818127071a0da40c8883b09ba09c2184c035244d0c0e18482b7824e07441c6836902060644aac81670aba095c0af80a310760adc8288207199a000418184db09a21cd48e081de876b422400a43ab803616c21d3c5a312d50e962cc899e80d301a44c3407d80fa3aca1cec6590a2e00521cdc167030e00621acc08300f611521abc26902950cae132865a8653095c3494325848e094c597412f825e1b52187c2d9136a16c216cc01b20c5077e1ab81de82870ddc0a14039807205dc71a40399f3e00e478c81191e960164874919d1d1e00f47da8fd3048203047eb81bb1f0d00e601c882b1da90b0ea7591a6854b03f4ae342959f523e6c1068f9e815b02b40c68986851b16ac4c8865b0bd21a5c4c3427181ea104c13d897c82f30d3c0bc40ef81de146c1f240338066213c83e87991ad609c2121c32b06520c940e18295038d078e124839c80370e6c2a385a7003606a484981df861e3f0200dc01b0736168c2d385a50a923d842a385450a5a3f047ba9629006a05843cb862b03be0e940f191a1042649445308fd283c74bbc1d841df8c5615147f385431fc615247b0814d0a1e14b48528fe50aca16cc0ef8edd0cba45047f48fd3281223420dccbbd171a57145db416385b22cb41218ad880370ee40d381bd073615242a385430b46169c7b082c300360e9c15287970c560d6200dc1b9073606f42a3914900362364715401b8036169c0bb401b837215241cd81bd1ec20ee42a185451c7238f470081e3051a125c00d8162837306e42a4839b1ec20ee40de85470586169c2a183a7054a1e5c31583aa874f0e9c7dc43ab8772069c0de839b0a8e168c2d383598756169c2d1839b0a8e0ee40d383591ed608647b74359a6560d648d0821324a23f4a1acc3591f750eae7158e311c2a0ed49288213234106e62a385430b4e143c1d585a7005a0edc0dc88d4876f169c1db43b9837206f41cd85470b4e3e046b08d630782151c0dc81bd0b4e0e6c7c08e1b0772452479681171df6150c28783ab88b204dcb0b909d09a253aa00dc433034e06e40de839b0a92150c2d185a70b4a3d841d581dd0036226c62f87970c5617d41e083b7076a46844fa819106ba0d8c18943b78a22143c1db43c18a22143c70d82191f0a0edeb0b909d2c7a13021dac3b51c6238549068e3a876b08641ac932b1edd0eae2a48f610a86151428783ab0e5e10cc02083b5076e078c1dcce1b04323e121dbc433079613440c9810502ee38c21dad141213a53a465b43ab874e450476b43a79f9a086471c43a58e8227548d0439d849e11a21cdc5a704b5044e0898aa287331acc4bf43838cb2018c00a437f9f8238fc1308fe086f3380c10e8dfe86eb0de41ba8245048238921bccf951c4609847d043759c3e08147cb43739c4e3e6c1228fa686bf3d341228f4286b308641228fce854f0bf4153435786ae082c10f8e2e86af38d41228fb486a319ec519434f8f3613da161cf611b6600d4715417185861a9a089c1711585013621c811300990a4e1498744867f103c1e983ea867b47fc19281a921690cce0bb8122861f38fc10c8fd2861b57b49dd40e7a04a4d3c9bf80e6860f18fc320430383a20e343f9833e85ff09641c481d106ba1472179c87526150bbe0ff8fe085cb0c948cf42e188ba3b12164c2c9238506be11881ae85830b0400542d984a2092c53f42d58fa2185c29342cf8cb2196c18e91d92bba0052166d06b0029075e0eb81d101490b1617282c485971c8c12987b085871fdc16186b317750b26315884d04f10b1e2ad8902858b41ac1714287800a0f5a0b8c2fd050e2b1c672825302e24bdc2344287850e2af41bc82fd058e0b145449011219605c463686e1152d0b1e0bb90092572135c55f42c5868a200a143c287107e24a435e84d1157d0a1e46f8379072a0bf41ce82870fb10b0e35b87f685831e3480682cb0fb2257a15fc8ad2bfe1d4215ec3eb002906be30c81ae855707fc32342a7868e25e214dc65f0a7d04fe2348b2d18b229b409f8c56852724ac3a3428f812211bc06387650ece40343b68283927a051213cc3ef0b1909c61f791c484df0fbc876426d87de164200fc40b003d099e206801e84c3100400f425b88e6007a127c46b003d092623d801e848b0ffc00f424187fa007a110c3fb003d087e1fc801e843b0fdc00f421987ea007a106c3f3003d082e1f8801e840b100c00f41ff8b12007a0fdd4e10a6d026e12b809a820f426c08341f984ca25920f8c5611025074e19e81d281ab0cbc06a41a387ee068a0f7c4ff0b4107b632489da83d3151c36d41db868a246204dc3910135076618283a481ab0b6406a41cd810607620e5c9d7074d06be4eb87a0832f033c010800c80e32fb403882c718ad01c65f681af032e316486c878f20f20d9c41f8c410d2201c46254197835e0d9c0cb8bec835f)) (q (ReplayFast.packedGroup 6 0xf404b829504360464142828d02aa02720c4c14909ba03cc10384e109b20b1411f826903420cdc1108189034e0672110c2490bad086e0798097052a175c08c824902e1081e26c84e122aa13640e284e1021e0e1c10d81de838b136445684e109ba579c0e241f189b2137487a91530a26143c8d0898f0e1d029604b8525023202920d9c12f1dc5006e05b892f00a20e240f8825903a235942b6801b13ae05f43a695bb0292444c49d81b3060a57043d495b72c5a41720f8c35d016e09640e88207036624ea0c0c18102d1071626e9233038a22b408782db20461c3a0c0c181196a045c08e821f1e6907b6707821d1c1906060b481f1196a0464707821d1c1505a60c081691e2a087c78d4169830205a41028f1283cf112caee4187830e07b410582411fad061e7e081e71fc1025e0c3809684371d0c087827b25c1026e04d835f04c208147a0420fac321fac055420d88c629aa0fec21f04423d320b3c20d02ce07f410f8e40841b3f847e98203844238fa0fec21d02cd07c67118e21043a38920f6cfc11f6a08747e241e7841a3f4a0f1c3cd08b1077625e83d3000a427428784d107a106fe1f383e50a1e0a1a0bfc41d02fd034e02e803d01a5069e77f83db03763c6c0c3803d10563a6a0cecf1503763be20c4c58303123be47898eeb1dee06b40db81871de63c048a98535089209240f84189843a3c720c3c187043a090478441879e2a082c786418186f238020b4c221043a38020b3cfd7040a38d20abc7750625053e10e8f5482235454b239515029e0b8a084ce1d0476042a083c56d0755040e384860481df3d141058f5281b71d8c1ea40d393820cfa04bc0971e35029679f821d1e8502767388e75041639ca04dce0d1c12090470740979e26083478540958aaa2b6203fc0a5015601fc229406580ca201c408900d0f120a0a043c46f08ea11a2041ce591db202fc6fa405f89e60c1c31e8fe080ab15b48c28ff30c5100e638f871929b1004e009836902ce06140c3803925ee057c02a805f01065264290871d010e13442e380f4810f1c74290815f06d204f42e3809c810716ac16986c10105017e02a80392506004c0c3816706d2134426c80870c0a387404e80f50279015601c815f00260da402a84c7033a066c13e83b480ab004c01c8055030a043c0c38369013a4a0c12b81d1010e554402f822d03521962043c18902b6521c0ce808393ea055a02fc48904fe19acaa880db095e08b430286530b561c2cad0405582be4bdc0c4818704ae06140b3836903a2049c37186e90e3a199c1a0822d0b5201dc31b82b6807300e426c80390026061c12b816700aa1374270906b00ee120c1eb81de80ab004c01c836903a206940cc81a70f46028c10784e1059900e6009818704ae06140b3814906d2074409387b5062600e402f808309da13bc1a0822b113e121c02a40838292095c01c8013030a0c4c0c4818702ce020c37188d11a66134426b83d707560442041c3130f6a0da4041810f212204f49c184d109ae43a4264923d07560052041c055099e135c03b81be80bf00e4009818502920c4c3da8189030e095c1b481d1024e0cbc19c822f00be1e7c1cd809d010e020c27b405f84ae059c1b4813d2706015426884d701de01dc1d5837480ab040c0674039802606141b48127104208bc01c813d25de1c6c46740398072049c1b488210722247438d8013030e095c0c281d10f3e4b5404e8831218500e609383691042004c0c2809b27064b5486140138026017c0a4836903a2095c01c87b5062602549c180550626135c023409580be052401c83130f6a095c00991970129015631b83728073095c0098107012e074401c84e109b213741b480a3271e115416885e509da1bb406980550029025e0e881070072137424a84d90292138412b8013012e0da40ef906107d60b3c45d919720a1041e02f84d9021e138426e825700264e0c083870d059e078caa9410789b2011e08783968073138426e8369041e011c05188328027025c02f814902ce095c00984e109ae01cc26d84210626033c08781c102d200e40839205016608da083c001012e181402f810f0292033c18987b506d2074401c80f50f3e0e443718e1d02b2040a01cc3130f6a0da409e82030cb600e407f8f2a8073181416580ff1e71004e12b8167012e017c0a4836903a20774415807721d208dc119805d02124e0c31b810700720c4c383870b03621bac26c8ea9019e06040f3803518be14f43cb820b0c563d247b880131fa9079e7a18fc3096e3ec20c0c18103ce087407f8f3e83cf03fc7a041818482083407f8f4682e33d047a3820d1e9900e611a8039043a0cda088c7b5052904261c8832f0022059c02f814901ea060426e84d1094e12bc3da83130dc619ac14a801b02b24292083c1b503da521a077d3ad2472521a04bc05f02921a7c04b831301de041c34d8369024e134426b80770022125409e806105124b22083c14906261ed41b4891d2506033c12b81038dc6043c081810f055205c407f82531e5503be02f8149012e0c4c34f812700c203ba081c0ff1e7503be12b81c6812f025c07784df0aee4c141f1816712ce0ca2077c09709be146434f93050e32049c26c80ee812f1a7c98283b325924a841b4821b09c21c2400a869b00ee004424a82890279017e0e8838d04e21a7c081930509be) (q (ReplayFast.packedGroup 6 0x9a418588c304d20d6c1d7832f03c252fc0da911f0775067e17a8cd0805314d4014419b8a960a6a0cac475209d06068058bf482bb0b64083874082b7402c62e415395c2023c53a4129873204a209cc3510d462624518412997461aec61c40e9849e3a4a056c3050221026604c80ad1d9a086476940ad843e091476540999be637c41058dee8107091c598407d898a0432033d3ad09b640c2023c14b09ae105c20e842109b600c43da804700ce3a540608edf1f16097c0d088ab10f6133409e4067806215a43188067018201f413686f10de6020c2b0855f1ee606847c34083a29a09e47e48fc70a5a1b9a03ec84f109a41f431590e71f6a3e0c8bb81a11ed9019e74780310ad21ed4318855f1d1a14cc13c884f109a1e6431591771cf6396c0c2819b115639e465d8e6e808f00c42b4814b082e107421084db1fc23a4c7e98fc10abe18c4299802f04f2213c426907d0f3218ac13791770126317c7b081ad033654b44c3801306d203a4757404580ea0112021d33326861b7a00ec031003a019c0218047062601f42e285270c96009c16a85e703f24d2c97b81f5010501f602180670062011c189801d25ee149c32580b70b0d011e00e80470c96149c021806700621ed497b94ba808f16b40218067003a4bdc01880b7008e07044c38d5d03f21ed403e404789ae16b41d286590086136c97b8197013206549018495008d026697b85ad016e1964303804300ce007426d803105aa4d2c13986d3015a179c2a586ab297602643d88ee481d322ac09e409f88ba3b02021c4d7003a4bdc05b8197008617a416a89b88087010c00e8265074a056c2e2802702ca0d8c26b80670062027c14990450542465c87195da813f0cc40e986650e89010e26b819725ee16b400e84db0062010c04f9157266603a43a0934b0e8a192ca5883712bb60ba406e958881d30074021809f2666136c01891572686135c03386e5060209d40ae82b0813f135c0cb92f7016e25744dc40438b5a135c00e80310a9e09f404f814f0c360e943a081ad0085027e16a934326664474372874080d703fc4024067a5ee02dcb1686ab003a171413480270e36135c0cb90cd08fa13dc1508586803b16b426b819701fe0074033806b0ca24bdc05b8153083a116426b86170e363a844d880170252035c92c4067803a196c26b819704d2194430384db0062019c16a934b0d56078c07f8099219a050423f87912b9a2f3a04cc2fd2c0e0ddc3c889f90eae54ec6124067a5ee02dc4dc8196803b196c1ab865b04d20cac328935300d6135c30d861709b600c48cb813b01d2007403980670a261f44023406780e60efc0338396803b027c04c813b259247b42588139003a0efc1e681ad0aae0abc30241398a26122413f87d12bbd03a697b80b70e364314afc84f725ae122c9a590e30cd20acc3da8ec880d701ac32d82690ca24bdc38d803104ca4d4c8fc8357027603a41899129269503a632d806b09ae09a48cb92f7036e02dc180810f1d3a37dc08b8ea681071c6c180836f225101ae174865b09ae065c134823f0ca2185c26d92f70e3600c413281ab033e06dc0bf92c9016e01ac07482d5071e0c043028557027204f41a1808312f21ec209cc13906f642ca074c12705d2065c38d831306ca0d3406e80e9052e56241b8874525ae05e2035c4d71116116420783cd0fa20c4c087806b007d05fe1ab865a82e305c43778fe8829f266c84040ef81de0602018c0310e1a138426c84dd02fe053c0e28fe11c7e09840df8fc0838b069c0df819c834f09141208e40833b38bc1028fc482ff00c4270870d02ce06dc01684d909ba061c0c4817f007a144c03b882b00220c442c3848b192e11320c4c16721ea061a0b8cfc71fb2082c7f340a5aaca007202dc0ff01fa2eba018c0a50062016a052c0a509c210f20a7c4d90c05026e7a982411ea9016e27084d9014a016c0b886030135029602d84e1014a025c018c03109b226ea052c05b09c2077c26c88ad09c243a202dc05b0062138426c80a5019e059c01e90e9126603fc0a78f4a830307b470540ef83fa3d241028f46814b13748ba81e9038a0e5a02dc4d909ba13840df403189c2136426e805b037e0294018820709c203bc04d417189b21384b0b40ef8062081c27084dd01de5494961870906ea046408d8171196a37f41208e0282e3052407940ef89b203fc006405b806213840ef8031040e016c27084dd246600c41038181239a0524079910306b609da052c4d909c2585c018820709c2077c02dd175072d00c627084d909ba06240a482c3034e00c40f081b5033900c626c84e10312069c26e81490586081c375805b0e121c140f481b50b56549400680ff014a03bc7a78eed1e823d847a8865d092e00c2077c22104163ba2052cf4704423baa04bc0ef1e95016e26c84e10312069c26e81490586081c0f8805b038248cc10d8097052a525408c80a51aba05c20f8d19d00ee00f404b8295023202940b8c09d02e209040608f2e834f017420c906b11c906260c484e1040e136426e826904ba06ec0d3814903e2180c10d41a78292136427081bb09ba0b0c301819d840e138426e942121ea025c14a8119014a05c4120820b1e91062610383870312519c0d0873c831313840a495390c4a0e1c10386c309b20b1426e80f3031247a4191819b0352016c3fc8ea900ee) (ReplayFast.packedGroup 6 0x7f40a2825b03ba20543c6879129a6182480d88010276079412a867724de1eeca3a834310b614e40e9802504cd07f605d814917b22fdc02081d3049e0da42e98aac83cb05245eb8aab06d2074a09dc18f017605dc0a4848d296a2f5c049804103a6093c4ec813b1d15063e05d8123029200c45fa8bf309f6063c554835502ee051412d81dd0c121e340f293f2831f0524018836903a62f540af861481cf51cc073416b84d2063a019c5410065035e1c6816a80fb035c03e4061824e01820fcc25f05f1031601880c483ef099418e41f583ae15420f8c03122cd07b62318a6483d3444411c41e3803a436c0f0c09d0325075e13492e32a4a1a1c255854b0bb615f41ce84db0cb247440c3417586fa244205dc1e1049a091c091817700620c7c0f1836503a607a44bd81d703da0d2c3f38175017507b6016803115be2a0463681cd153d07a60f48c3b186e2c6c370892683d30d2c3f38c39163205d43708ba283c700c40f1801315da1f9c57541e395221f9c54741e1824605dc0eec25b209d075e57087e715c5074e04e84330082093c2048fc0839b02741c6816b0325049627d82fb01ca1f944478124824700c4091416b830a0d944a4830104ea245c0b587fa824705241c2837706fa2e443398185013a2f8c5fb831b062a0dc45fa867724de224c3bc87c1024603e44a4884316a1048e0a48bf5013a05dc091811f05d20bec06e8b5106ca260a0e2d0e903bd027604e843d00750276268809d02ee38d48aa803a837f4fc4554416d82da0c5492f41b180aa00320bdc17b03ee019409441ad80963b720d5c165001506a680687d90f1a1a5416041a78aaa2b820d2c5eb2249068e0b480ce833f0154067412b82560d3a0cec18d1191066e2938f8b26aa3b7a0c9c03109c505ee0b0816901fa49fc5da416981fe0586087802a8267235c0759239000a2302094c12902f504662f68731039a438a070c4d701c103ee093875d039502fe72d8edd017e37da069c8151605030e5ec8c39054e2b1a02dc47500b50306622825317c501ce07e8b90803301d40398018817b03fc07184fd13be0c5407d96310dde254a05dca9d0dc229fa05ac0ff0285027e1bf81a7033901ee01380bc80af457401d404980923e7404f8fa480930b8475f403b80f6012401d91a700ba015c05a91a700ae3b7205aced104163b5201dc049007606f403d802b066e0fa405a81191e32082c78840b59f3e082c7cd403b809201ec0c3805d00ee469c8ce803b016a0cdc8e881b7034a085a05ac07b005601240c3805d234e467405a8119017609047468f9b036e03047c140bb80f601240c3805d234e467411a8e95036e03047c540b59e22090478f409b833e2edc17e8b8a812f06ac76e407b809200f4415806384b63b7202ac0ff005501260bb825b1c7d00ae7a9802b1e8a04cc024802b1e8a01547aa8205043a38440698f4a80ab01240158f4523ba0774708821f1e9501260158f45009201542a380631e96087c708803122ea43d40d491531de213447948f59037e06f40da82d91e7a0c3c79182b51eb60a144b4406380aa01240158f45213e585c00284d12bcd0156024802b1e8a3d54102821d1c22476c7a54049805604cc7a2402b809200ac1e18245012e0fa4708404980c6384401584151e9611747ab804907863a9c03d864d044e015203dc0c31e65018e02483c300be3a9a024c087005616b40b480488057018c024809b082e018c7aa8f4b0abe021c318802b229a39da031c09b1eaa0f0c0318e7708aa02fc060842f1c223ccc75381ad082e015c05a8f231e9608940d18f2880c711d4015c09b1eaa0f0c0b0843309ae01ec708801500563a9c03182c71ead01ee7aa85330136105c7a5845d1eae3a9c05d805700f6446c05a8f291e66084c91190fd24a1058602494d11d4d012670880bf1cee030c7998ea700923c8c2a091511de200ac122803109ae136c043811d003a09a423780cf04de1fc4111816101ca0a2c6128c270c8a2f3a0b4c16901a63d1404d81bb1e6601748ce80c11ced05a67a58097043a47747aa4133883a38442078f4b1ea6030c7538f3308ba4d547ab4117ab924c82082cadd049a2fc207dc8fb131903a60d481b5067a43fc17140db8b6e066a062c65f22cd02761ed80db037e041423180cf001a22c4134928306c203140999521021e0274074876881b7036c01884e30b3204140068193134203be06795250019036e12d81b107b600c42718015095a05a41018e37037e429c08b81c9038603bc07d80da837f041407941b184d2041406741ab84161174767418f8e7a451a079c0cf2c32003202fc359203100de1d48870806b4c84866879109d24ab2017c02f1bd216fc0a480350036017a01ac0350037443c00d95fe806b53b4228857e805f00d42c38057005e41ec0c7402f9f1200d4749858704a2017c20f81b5005e3f0201ac149006a108402f403583563f0401b8f8904a236fc31883b10712075c38b8d5d1ec20c2462f8541006a12343ce80f30fde3c74137849708663f9c05592fb00620d7425141ab9f1218c420f8fe100be18e4228854d02923f940558a5b004208e405c418f883a3e24749858704a23f0422a802f0a9e3e2431881b1036a3f8431c8fe514b600841b0818f017100be01781491ec2317c2a0879d0fde09bc19a835d10ed01a699980688343)))) (q (q (ReplayFast.packedGroup 6 0x49c2d680110ca2005422780670bd601f40044015800a16b432c8001000e135c43d80bf00b226c40128017007d00465d480008013337c27b40078296001426b8001021e54e413482bf10f6161a000c0090002001c01e80112a9a005c0598586800f05240164001800a16b4004865909b654b44f5803d0002005400c80070036009c1808005003a00c4337862f20424c02013c005003a044200dc001016d00660038cb30296001c01e8015000a0064004952d0b5a27ac32c801d2a421cf41b08068803300142d6800913d6196400e80ad0295005600395390059003e00285ad008a03d2003c00f2506001c0d8400f800200f400480052a5a16b432c801d0cde000401e80050b5a002432c952d09b6179c099800f210e480c00a400f800a000400e800f072600f400280092a5a1714003801d006205240bd400f800a0024a9685e70e3200042e280270b5a196400384db0062003c00d8149041e54941b08cb7075e00640ec830b010a49f200dc7190b8a009c00285ad02964c041b6801b130e07040e38689053a0064245812a80370db4980871900620c4c14c89d1068247e43c0400f807a001426d85ad00121964000952d0bce04cc38c85c5004e27ac003803101021f541c1801b00ea0d04856836706c2555a000c03d00120014a9685c5004e16b44f58659003a00c42cb80010462234c03c800f2506053c2f380b10232261c0e5836102ad003e00284db000e0024a9685c5004e00f400088d3003600742d6865913d601e41188031001e0b9c0c88042801f001c006800509b60024a9685c5004e00f400088d3003600742d6865913d601e400795ef0386070403682e9022d003e002801d0b5a19644f580790462165ca9685c5004e00c41d381f3035e275c0e0817d0625000600480050b2e00f4a9685c5004e16b44f58659000e00c401c841701c2422400782e5038e070c21880010a9e072c27b815909d619843989343128e05ca01cc005007a001c00e803100724a0c0c8800d0dc6014c002801d0062001c371803d1fb6001400e8031025211bc76940398012015c27580550012001401e952d0b8a009c00384db0062033c077800d07121c5c01c872d0a961a94330923f02f1015e00480050b2e00f42d689eb2a5a001c00e80310dc6010c1e382dd0295014e01584b71dcd012600285ad038e090c151830b23e900f6015800701fe03ca016c007033d00961348005036e105c023804880370ce42834009800e09a40cf400789ae0016018800900360014003899503c2134401295390a2a0c141c3873d061a0c9c1968605047600b426689a5031a130c052402d8996457416f842d08e100960f084d1001200ec264914700a60712003c01b0292001c05595392a9a32b4085803a800f001c39a80091bd1001e0048586800b006c0a48009000a4a0cb0c81d7041e4b8ca9285c50bb6009c003857d21c6040412d88d31ca5001e004801b0cb24b8c0fa9619004a4c0c003800f232601dc00a40258012006c97185c5004e075c0c981f50e3213040c3401b829605dc00d92f7016e018a00dc01b0b06001404e8031007a0ddc0128c4705fa00b45b786710fba1d5437e866d01da4c04624402d806202740028c4705fa0ddc2cc858306ca2674624834b108e214c3ee80dd0ef21d5415286fd175a19b44a24025803600940168005013a325c018803b032603e4264915d099614ec0f382e905ee0bf417881df16da03a45d5403d803600b4002809d192e00c45ef8be328e231b40678b87004a00ec07c84c922ba132c29d806103ce096c174817103be03a408140258012534c303865680370274004819301761ca400d400982ee0014134825f013a002411f81dc803700ec264818680130ddc3314005807a0014004801b0376077a00dc009000a00f4012805700ba116403d814b0036026203dc00500ae017422c803d004a06f40da862524e2052a02ec25b007a192402b8599000a017403d842f001200ec7e981df00b202cc04b407b88a6171403d4057813e017401e85990b46275c46a8056813f13b427a80d30cae4c643ea90c5013e10c2069d30311a60a8404fc007001e01dc65b405d891a064a004c48d01a5001601d8025091a00f486095e72be601042be814b000a002401881f502d6043426586050211010621685dd08ad00f6012848d013e010401e92a902fd0106012848d013e0b0c12d8f1d013e049424680410e32064c0c391d700ba048c28c8077192e001c40640418082027c24680312b9e475c0c34041824a038c0728025013e22c412d848d058600c409d8265250616ec4ac813900823ef209dc48d024a096c012809f11620b0c0a88155152606840a54125804a123404f812508b217a405d412583ee1892091d1d30775034e01d84c90325027e246809f2466059c849882302960096246802500c3217c03093012592152c05dc193007613240c4402582ee00940f1825b0076537c71f4025831e048c01280bb2b1652d205dc18f0176048c0a4848d17ee31b45c7802d02ee0524018825b03ba034c11f94d3039a0e340c286070c0a1ec4a6b8e3c804b009405d8149024a2aac5fb815f01a504960c780bb02ee052409d836906ca0494542413b831e19dc012812302ee051412d878d0f22207480d876b28ea031c2e2808908b2127c09e4025831e02ec09181770c62) (ReplayFast.packedGroup 6 0x1ecc53a407380b6029c018801d002600cc5c089af1669016e018801d072a016c2aa811280b700741bb8031005e248c0b78029028e2b7c01986af15c100ce3d9802e805300bc23c801d04a60d1cb1085cf01261f6c3ef87ad10121dac43381eb0e4a110c06681350cfe053419081cf0a6609842ad9441109e00cc83e879905720854014867503b5009e0398275005e00741ca8027019e0db4356871904a60c0406b8f7f00b600fc07c920902ca16d409b833b033a02a2039c02f003a0e5401380cf06da1ab41bb871904a6035c02d811b0329016e017803100b61df459a405b806201cc89f402786da1ab438c80ff00b624e4013801d2c0e1e3440e802f01fe050c018809f188e0274570409f803a581c3c6881d005e03fc0a180310dc2515453f8b23013b13e437a4027806200bc61c86e1004d016e018802f003a24945c0814328aa2a3c00d8aea8003000402d409b8002030204cc0010209025e000809a812b000408340878002021a042c00102b9020e000957c810300041d5407d8002045203dc001026101e600082d880ef00040ea407580021802039c001025d01c6000832480df00044764069800203da033c001215d018e0008bf080c3000462d405d8002246a02cc00117b9015e0008a5e80a7000461e405180022b42027c00103d9002e000800a809b000456d404980022b72023c001148501160008a20808700045374041800229c201fc00104d500f600080b880730004234403780022fba017c031000200741ca8095006e316440a8b2d005e01c42ec402f800200dc62c801d27261e4c45283770e76184440a8b2d0ea6158c80687d90f1a406c3b6809513d229b401e804308d200bc62b4037800200749c9900d0fb2025401b8a6d007a0d24234803f2222315a01bc0010e360e5403880f7014e006c62b93a1165900beaad836b0bf22edca43893703550076000801d007200c40178a6d006e3164a70881500821e345968c570eda07a456c859b106e048201bc001003a00e40188045005e29b40108c57008e00dc56c937f0efe403486c932105da2eda023c001007200c4017801d14da008462b850307162cb405b82f319b62b64a9c8970808b000400e8039006200bc536846900ca17149718c570f0e000400e803900623164234802f14da315c09f85af2a0e2b6201cc14b005f000400e814900622fb200ec031003900b68058072803b000400e8149005e1c6c0228bd508f21df42138b010722239c5f98713005a13fc2e58013003606e401c90d901121e349d2880920361dc45ef843f091e51d2022c045003a11d400a83b0808b00bc00e814915521fa4580839111ce2fcca269132805f00740a48180804f30e4a2a8b18803b052c018801d004e402c53a804503d200ba022c001006202dc05c81b2805f00c462e835d04b2415c3c69321028200440064027803a00c4805847515c2054c12880c901f203fc0048c52803b433c00e802708ea3b74add8227225e00bc39a8de8804f000400e90cf004200c405b8163114e3aec2ea8381004e0e8ca0e4027800202dc7708cdb2c5a433c2ba8629071600c476e8ff312e2092431d841b03350076000962d219e15d41c5871b06ba07540138037016e55bc31491ab230e336c27b93fb01b200741ae962d07161c6c1d69129118e0a0201bc93b0142000449d81d506ba58b438d874d00a220848948667294a00240f84027800207541ae90cf2c5a008438d802704b224ec46a8831006e553433395c0804f0004b1690cf0aea008401880b7230e3b843fa80268037049c00d4043a04a197407340418002538440a878d165a1db4a83937f15b100fe0008a6d272602541bb900d11f206a201ec001045229b201cc00117da07bc97590d8805b06fc00088912b8a2b62013c90d1631009600082530105007613183ae80371fcc0094019a856581a00bc25b0555005600980a30d9d004607c8008801f0bd40b6400989ae00ea003c6cf0025001617e87d28003001c0048717001e001412f85970b5a27aca968001003a00c40a584d7069a043c15080fb11c500260028001002a00240a58007030a001412f952d0b5a0c14a9c89868013003c003800504be54b400084db0b5a00c4004801309ae181408788ad00960614a1c82e501aa070c16b813d00b217dc0fc895a801f001c12f8001000a136c0688011001e06144854011800200140088301002b135c0874011800a136c0009171000e097c2d684d723de581402481c88013001426b800109b616b4941885f07660db44ad8008800f001c008800101f22a6c00a4009834a04f2003c0090002001426b88ad09b616b44ad82650cb203ac2f5807d000d00460048001000a135c43d85ad0022256c13285bf00b201f432c80078002001400384d710f6337c46740118062001c0a48005003a002426b80cf000221ec2c38015017e08fc132864b23de06dc20e80c3009a0d3402340098002001400384d710f6052400e8865001223c475d80110082005400285ad0002001c26b887b1dbe043c15d8149019e0074318804f0c9618bc76a8ee10ab215e41ef852f05923ac2008c0050b5a000400384d710f63b7c66f8edd0292049c26d801d232e3a74008804f22be192c76a90df1dc211340378ed08023049c00080050b5a19443f6806709ee17ac03e40098002001c00284d710f6)) (q (ReplayFast.packedGroup 6 0x3c0048007025a135c26d814b0022004c3a695bb009603c40159553072e0c140004013921e16fa008c007025a046c08e802b009622b40578e9c801f0024003812d09ae136c00682e91bee1d34add804b01e20e5a006c0090006001c147803909b6135c08b8053001a247c888835300a100260bb825b1c7e1cd476e4003800a00c40038475001207fc0bb803b00521e2c07c8081028215cc3c8878f0ed620043bc80c7003e047c045808d01be000c70b87351d61002600480072016003c01092e30b8a007400891110029004600480212016004400981e9016e183c01e8ee28013001c096814b08ea0024b1690cf0d56181c01a802e8013001c8058011025a005c9bd8009158e00cc05b8b1d007a4842004c475000e00240a0802b0f1a1e443b6901b0ed61d5c148934f0032032c0bb84d7035900662e2808908ea18d4233842508ad005e80580111876002401580170496094459b8ae3127654e443c80a0802f001c8058475001203240478ae304c63e22004c0f901fe002400640138022001c01092e300262b1a00ac005000e135c26d8ad7017a2b3a009c5c500390046003809100ca004431a9411283a1d9c18a93908023001c3d3953b062a0ef2007c8db000f0054002800f000e004c02290d50f1e1de4008801902ee0a9486d805c8027001400884750026005626b8018801f004400c8017000a00441c88007001e011c2aa939305fa051c80687cf0fb2211c021400f800a004400c80070042436cb16804300ba1aac07e800f09a2015a008c0070022005400d8046802b001400380110082538480687d918da0174a69860700f6556400a401b800a001c008807b008231b48e5805c80230064008801909ae00140188007201611d40a0878f0ef201cc5228177066600a43c595c705d2025403c8a250baa172451e40198032065c106900b009d006600293210f1e41e407f9471000e00ac025814b1dba096c23a84db0082015c016962c800f001c0a4801b08c6009c012804d000a4c843c790790f1a03fc23a80190c26016423f845b194500b6355903a804f001c012804d09b6096a012c01b02d2118a00dc00721b600c400d8149012e017486c80fd0f1e1de426b83328037001c00bc4d7005d004e0ff805a800f0524002800708ea021c00b801b18da004c02e401b800a018c03082fd19ca1a7c0124017800e11d400b80630aaa012200bc005000e096ca38802c802b005c0024007800a0524003900b29c231b4806805d0fb2004c00a8017a19601bc40d86e100150056018814929a6402c03a86e100fa0014a70878f0ef251c401384628027534c009955b00e9004e00294e1201a1f6480582fd2196211c40d800b0026556c03840138e32006c05b83011d91001e0028149000e1c8438c836d002a155417e8ce5004a01cc024869f0036004c00c803900ba0594231948708c2171401b809a802b001c0a48063002a00fc96485c5002e01ac0bb84d71dba118c0258054802f00143b2876f201a21ac9908017005b135c23140158292001c002806306da1c649649301010a44442f1801b00262f6401681a3172207ec41f84270056171c3c682ad17c6529476884f902ea33742484007829201a4030806b02ee01cc5fb808501062ab4003801501122f640c881ef25d607ea041c083111a135c806932108c5021605b803d24222c12041c005296a136c5f14073853e0012030c00500c2062c031406b8292032c01f80c70112094c3c58007160901a63b2900d264205040088462806b135c01a800c809b436c9a5852708c61aac3038034806f00149c9878d101213e40ba84b9273500a601480048033001425a94710032018c039803680330014a38812705fa4f644908925003201ac18b834301ba002c94f806901060184038804d03a247c2041c6ad0b6a00fa013c4d7004e0022039c36d0d5a068a035c7610009016e01880851fc100fe04c825304a22ab2019c25903a20d7449d82ff01061aa41048199128d00be0028031010a00a612482ee804f03e4199401d84a21b42002c01d072a052c002836d004e00740178253072a00a488888e7123a362c01f8eba80530014013802f2222402c01881a700390016018801d005e0014ae2815a800b00740178031072a00a406782532b8a339486d8004805300741bb8027006200bc1299607016a40343ec839f06320d2c56f8015293a2cca013c031003a00bc1298027005208045d14029803a00c40178253030600cc049801d06ee00bc0b782530062060c0198a730052051c1b5891d0ca900ce00e8377005e05bc013803104a600cc3e98ce4806700741bb8029004e00c401782530066080454e4033805e11e4013801d006601ac02d8ce310c101ae0178027006201ac3d98bbe80d700bc208801c80670074018802f08f2009c12983950f6a004c1d0801900661f7c067886700d62cd45df82eb170101ae98084d1259220f481085c5210a084202dc031003a00bc12993010d3242042e285e30c86181c286806b02c1009e00e837700e600a4017816f00b600c41ca814b004e2b7c0c8877d166501ce00e8031005e01ccae28c3680e7016c018802f06ce1ab48058c3880b700c400e802f04a6016c5b383452029016e00e837700b600c4017892302de01cc5bf8a73002626bc5994073803a0ddc017892300b600c405380730127) (q (ReplayFast.packedGroup 1 0xbec26b800b0842105c20e814b00be3b4476e8cdf19b63b7ca518ed50abe1bc4772845d229a240c7738ee31cb6008c062806701b601fc03b84a08003) (ReplayFast.packedGroup 0 0x280310006001c0968009000201b4147800d0072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33012 : (runProg 6 (evenMask 217) (s33012,get4 s33012 0) p33012).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h39 h64 h72 h76 h79 h80 h84 h103 h108 h112 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u39 (R u15 (R u8 Z309 8) 15) 39)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u111 := (R u112 (R u108 (R u80 Z2468 80) 108) 112)
  have u110 := (R u112 (R u108 (R u80 Z2474 80) 108) 112)
  have u104 := (R u112 (R u108 (R u80 Z2479 80) 108) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s33012 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3656,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1139,Z4731,Z1139,Z1139⟩,⟨Z1834,Z5759,Z1834,Z1834⟩,⟨Z2784,(R Z6756 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z232 65),Z3860,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1304,Z5429,Z1304,Z1304⟩,⟨(R u109 Z2110 109),Z6020,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2970,(R (R Z6981 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨(R u12 Z522 12),Z4370,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u84 Z1441 84),Z5539,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2338 45),(R (R Z6232 u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u108 Z3081 108),Z7239,(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨(R Z960 u20 20),Z4546,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5651,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨Z2626,Z6520,Z2626,Z2626⟩,⟨Z3452,(R Z7644 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3712,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1175,Z5111,Z1175,Z1175⟩,⟨(R u108 Z1864 108),Z5796,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2828,Z6830,Z2828,Z2828⟩⟩,⟨⟨Z292,Z3883,Z292,Z292⟩,⟨Z1344,Z5454,Z1344,Z1344⟩,⟨(R Z2162 u44 44),Z6068,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2994,(R Z7057 u7 7),Z2994,Z2994⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4422,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u29 Z1477 29),Z5568,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2515 113),Z6284,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3158,(R (R Z7291 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u84 Z1021 84),Z4583,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5676,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2666,(R Z6570 u104 104),Z2666,Z2666⟩,⟨Z3498,(R Z7706 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3765,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1203,Z5142,Z1203,Z1203⟩,⟨Z1946,Z5847,Z1946,Z1946⟩,⟨Z2859,(R (R Z6873 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u8 Z369 8),Z4154,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1369,Z5477,Z1369,Z1369⟩,⟨(R u108 Z2217 108),(R Z6124 u7 7),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3028,(R (R Z7120 u7 7) u104 104),Z3028,Z3028⟩⟩,⟨⟨(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47),Z4462,(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47),(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1499 93),Z5594,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2532 49),Z6414,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R (R Z3258 u111 111) u128 128),(R Z7354 u104 104),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R u84 Z1037 84),Z4618,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5708,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2726 113),(R (R (R Z6628 u64 64) u104 104) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3566,(R (R (R Z7747 u64 64) u104 104) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3826,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1236,Z5175,Z1236,Z1236⟩,⟨(R (R u39 Z1998 39) u47 47),Z5954,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u113 Z2927 113),Z6906,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z471 12),Z4318,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1409,Z5507,Z1409,Z1409⟩,⟨(R u112 (R u108 Z2285 108) 112),Z6170,(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨Z3047,(R (R (R Z7166 u7 7) u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R Z907 u20 20),Z4510,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1530 93),Z5618,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2579 49),(R Z6462 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3363,(R (R (R Z7545 u64 64) u104 104) u128 128),Z3363,Z3363⟩⟩,⟨⟨Z1107,Z4687,Z1107,Z1107⟩,⟨Z1789,Z5736,Z1789,Z1789⟩,⟨Z2768,(R (R Z6712 u64 64) u128 128),Z2768,Z2768⟩,⟨Z3618,(R (R (R Z7807 u64 64) u104 104) u128 128),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1143,Z5090,Z1143,Z1143⟩,⟨(R Z1842 u44 44),Z5772,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2791,Z6769,Z2791,Z2791⟩⟩,⟨⟨Z247,Z3866,Z247,Z247⟩,⟨Z1323,Z5434,Z1323,Z1323⟩,⟨(R u109 Z2128 109),(R Z6030 u7 7),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2979,(R (R Z6991 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨Z558,Z4384,Z558,Z558⟩,⟨(R u84 Z1448 84),Z5544,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u49 Z2496 49),Z6248,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u108 Z3092 108),Z7248,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R u84 Z969 84),Z4551,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1581 93),Z5657,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2645,(R (R Z6532 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3458,(R (R (R Z7666 u64 64) u104 104) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3718,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1190,Z5118,Z1190,Z1190⟩,⟨(R u45 Z1879 45),Z5803,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2836 u103 103),Z6839,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z296 u72 72),Z4130,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1350,Z5461,Z1350,Z1350⟩,⟨Z2171,Z6088,Z2171,Z2171⟩,⟨Z2998,(R (R (R Z7094 u7 7) u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4432,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1486 93),Z5575,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2519 113),(R (R Z6292 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3182 u64 64),(R (R Z7331 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u84 Z1025 84),Z4594,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u80 Z1644 80),Z5689,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2671,Z6588,Z2671,Z2671⟩,⟨Z3506,(R (R Z7722 u64 64) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3773,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1210,Z5150,Z1210,Z1210⟩,⟨Z1950,Z5852,Z1950,Z1950⟩,⟨Z2867,(R Z6887 u7 7),Z2867,Z2867⟩⟩,⟨⟨(R (R u8 (R Z377 u7 7) 8) u16 16),Z4163,(R (R u8 (R Z377 u7 7) 8) u16 16),(R (R u8 (R Z377 u7 7) 8) u16 16)⟩,⟨Z1383,Z5488,Z1383,Z1383⟩,⟨(R u108 Z2224 108),(R Z6134 u7 7),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3032,(R (R (R Z7127 u7 7) u64 64) u128 128),Z3032,Z3032⟩⟩,⟨⟨(R u112 (R u80 Z819 80) 112),Z4470,(R u112 (R u80 Z819 80) 112),(R u112 (R u80 Z819 80) 112)⟩,⟨(R u29 Z1503 29),Z5602,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2552 113),Z6428,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3318,Z7364,Z3318,Z3318⟩⟩,⟨⟨(R u84 Z1041 84),Z4662,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1736,Z5714,Z1736,Z1736⟩,⟨Z2743,(R (R Z6670 u64 64) u128 128),Z2743,Z2743⟩,⟨Z3575,(R (R Z7768 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1245 84),Z5181,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R (R u39 (R Z2002 u7 7) 39) u47 47),Z5968,(R (R u39 (R Z2002 u7 7) 39) u47 47),(R (R u39 (R Z2002 u7 7) 39) u47 47)⟩,⟨(R u113 Z2939 113),Z6911,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z491,Z4331,Z491,Z491⟩,⟨Z1413,Z5517,Z1413,Z1413⟩,⟨(R u45 Z2306 45),Z6184,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3051,Z7178,Z3051,Z3051⟩⟩,⟨⟨(R u84 Z922 84),Z4516,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1534 93),Z5624,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2590 49),Z6476,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3394,(R (R Z7577 u64 64) u128 128),Z3394,Z3394⟩⟩,⟨⟨Z1116,Z4709,Z1116,Z1116⟩,⟨(R Z1814 u103 103),Z5741,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2772,(R (R Z6730 u64 64) u128 128),Z2772,Z2772⟩,⟨Z3633,(R (R (R Z7817 u64 64) u104 104) u128 128),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3679,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1147,Z5095,Z1147,Z1147⟩,⟨Z1847,Z5777,Z1847,Z1847⟩,⟨(R u39 Z2801 39),(R (R Z6778 u64 64) u128 128),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u8 Z262 8),Z3875,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1329,Z5441,Z1329,Z1329⟩,⟨Z2145,Z6040,Z2145,Z2145⟩,⟨Z2985,(R Z7013 u104 104),Z2985,Z2985⟩⟩,⟨⟨(R Z562 u76 76),Z4399,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u84 Z1457 84),Z5549,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u113 Z2507 113),Z6258,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3105,(R (R Z7256 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z979,Z4563,Z979,Z979⟩,⟨(R u93 Z1594 93),Z5662,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2653 u20 20),(R Z6540 u104 104),(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3464,(R (R Z7686 u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3724,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1194,Z5124,Z1194,Z1194⟩,⟨(R Z1920 u103 103),Z5811,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2840,(R Z6848 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4135,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1355,Z5466,Z1355,Z1355⟩,⟨Z2182,(R (R Z6100 u64 64) u128 128),Z2182,Z2182⟩,⟨Z3004,(R (R (R Z7106 u7 7) u64 64) u128 128),Z3004,Z3004⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4444,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u93 Z1490 93),Z5583,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2524 49),Z6360,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R Z3207 u110 110) u128 128),Z7341,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R u84 Z1029 84),Z4606,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1659,Z5695,Z1659,Z1659⟩,⟨Z2675,(R (R Z6600 u64 64) u128 128),Z2675,Z2675⟩,⟨Z3533,Z7735,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3795,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u8 Z1217 8),Z5155,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1969,Z5860,Z1969,Z1969⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z6891 u7 7),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z4175,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,Z5495,Z1393,Z1393⟩,⟨(R u112 (R u108 Z2269 108) 112),(R Z6148 u7 7),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3037,(R (R (R Z7136 u7 7) u64 64) u128 128),Z3037,Z3037⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4490,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1507 29),Z5607,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2556 113),Z6444,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3328,(R Z7375 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u93 Z1070 93),Z4668,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1759,Z5719,Z1759,Z1759⟩,⟨Z2751,(R (R Z6686 u64 64) u128 128),Z2751,Z2751⟩,⟨Z3595,(R Z7774 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3847,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u29 Z1261 29),Z5189,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u39 Z2036 39),Z5990,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2952,Z6922,Z2952,Z2952⟩⟩,⟨⟨(R Z507 u76 76),Z4343,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u12 Z1419 12),Z5526,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2324 109),Z6198,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3061,(R (R Z7187 u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨Z926,Z4527,Z926,Z926⟩,⟨Z1553,Z5639,Z1553,Z1553⟩,⟨(R u113 Z2604 113),Z6488,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3401,Z7599,Z3401,Z3401⟩⟩,⟨⟨Z1122,Z4715,Z1122,Z1122⟩,⟨Z1819,Z5749,Z1819,Z1819⟩,⟨Z2776,(R Z6739 u7 7),Z2776,Z2776⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3688,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1169 u7 7),Z5100,(R Z1169 u7 7),(R Z1169 u7 7)⟩,⟨Z1854,Z5785,Z1854,Z1854⟩,⟨Z2817,Z6818,Z2817,Z2817⟩⟩,⟨⟨Z282,Z3879,Z282,Z282⟩,⟨Z1337,Z5448,Z1337,Z1337⟩,⟨(R Z2157 u44 44),Z6056,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2990,(R Z7044 u7 7),Z2990,Z2990⟩⟩,⟨⟨(R u12 Z568 12),Z4411,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1470 29),Z5556,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2511 113),Z6270,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7264 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u84 Z1017 84),Z4574,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1627 u16 16),Z5669,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u84 Z2661 84),Z6560,(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3489,Z7692,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3738,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1198,Z5134,Z1198,Z1198⟩,⟨Z1937,Z5815,Z1937,Z1937⟩,⟨Z2847,(R Z6858 u104 104),Z2847,Z2847⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4147,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1359,Z5471,Z1359,Z1359⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z6108 u7 7),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3011,(R Z7116 u7 7),Z3011,Z3011⟩⟩,⟨⟨(R u80 Z709 80),Z4454,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1495 93),Z5587,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2528 49),(R (R Z6400 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7350,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u84 Z1033 84),Z4612,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5703,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2713 113),(R Z6616 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3542,(R Z7743 u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3808,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1229,Z5161,Z1229,Z1229⟩,⟨(R (R Z1976 u104 104) u110 110),Z5870,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R (R Z2891 u104 104) u128 128),(R Z6898 u7 7),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z452 65),Z4183,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1400,Z5503,Z1400,Z1400⟩,⟨(R u112 (R u108 Z2274 108) 112),(R Z6164 u7 7),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3043,(R (R Z7149 u7 7) u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4502,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1526,Z5613,Z1526,Z1526⟩,⟨Z2575,Z6454,Z2575,Z2575⟩,⟨Z3337,(R (R Z7396 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u93 Z1083 93),Z4679,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1763,Z5724,Z1763,Z1763⟩,⟨Z2757,(R (R Z6700 u64 64) u128 128),Z2757,Z2757⟩,⟨Z3614,(R (R Z7795 u64 64) u128 128),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z218 u7 7) u13 13),Z3855,(R (R Z218 u7 7) u13 13),(R (R Z218 u7 7) u13 13)⟩,⟨(R u93 Z1287 93),Z5422,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2046 8),(R Z6000 u104 104),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2959,(R (R Z6958 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨Z512,Z4358,Z512,Z512⟩,⟨Z1426,Z5532,Z1426,Z1426⟩,⟨(R u45 Z2334 45),Z6220,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3075 u44 44) u64 64),Z7229,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z936,Z4538,Z936,Z936⟩,⟨(R u29 Z1557 29),Z5647,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2614 113),Z6500,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3434,(R Z7635 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z1133,Z4724,Z1133,Z1133⟩,⟨Z1825,Z5754,Z1825,Z1825⟩,⟨Z2780,Z6750,Z2780,Z2780⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3658,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1140,Z4732,Z1140,Z1140⟩,⟨Z1837,Z5760,Z1837,Z1837⟩,⟨Z2785,Z6758,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z233 65),Z3861,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1307,Z5430,Z1307,Z1307⟩,⟨(R u109 Z2115 109),Z6024,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2973,Z6982,Z2973,Z2973⟩⟩,⟨⟨(R u15 Z524 15),Z4374,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1443,Z5540,Z1443,Z1443⟩,⟨(R u45 Z2339 45),Z6238,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3082,(R Z7240 u104 104),Z3082,Z3082⟩⟩,⟨⟨Z962,Z4547,Z962,Z962⟩,⟨(R u29 Z1568 29),Z5652,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2628,Z6524,Z2628,Z2628⟩,⟨Z3454,(R (R Z7651 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3713,Z35,Z35⟩,⟨Z1179,Z5112,Z1179,Z1179⟩,⟨(R Z1867 u104 104),Z5798,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2831,(R Z6831 u104 104),Z2831,Z2831⟩⟩,⟨⟨Z293,Z3884,Z293,Z293⟩,⟨Z1347,Z5455,Z1347,Z1347⟩,⟨(R u108 Z2164 108),(R Z6070 u104 104),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2995,(R Z7059 u7 7),Z2995,Z2995⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4426,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5569,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2516 113),Z6286,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3179 u64 64),(R (R Z7319 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u84 Z1022 84),Z4584,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5677,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u84 Z2667 84),(R Z6572 u104 104),(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3500,(R Z7707 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3767,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u8 Z1204 8),Z5144,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1947,Z5848,Z1947,Z1947⟩,⟨(R Z2864 u64 64),(R (R Z6882 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u8 Z372 8),Z4155,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1370,Z5478,Z1370,Z1370⟩,⟨(R u108 Z2218 108),(R Z6128 u7 7),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3029,(R Z7122 u7 7),Z3029,Z3029⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4463,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨Z1500,Z5595,Z1500,Z1500⟩,⟨(R u113 Z2549 113),Z6416,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3259 u128 128),Z7356,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u84 Z1038 84),Z4650,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1712,Z5710,Z1712,Z1712⟩,⟨Z2731,Z6656,Z2731,Z2731⟩,⟨Z3569,Z7757,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3827,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1238 84),Z5176,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R (R u39 (R Z1999 u7 7) 39) u47 47),(R Z5958 u7 7),(R (R u39 (R Z1999 u7 7) 39) u47 47),(R (R u39 (R Z1999 u7 7) 39) u47 47)⟩,⟨(R u113 Z2928 113),Z6907,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z472 12),Z4322,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1410,Z5508,Z1410,Z1410⟩,⟨(R u108 (R Z2292 u76 76) 108),Z6172,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3048,(R (R (R Z7169 u7 7) u64 64) u128 128),Z3048,Z3048⟩⟩,⟨⟨Z908,Z4512,Z908,Z908⟩,⟨(R u93 Z1531 93),Z5619,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2586 49),(R Z6464 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3368,(R (R Z7565 u64 64) u128 128),Z3368,Z3368⟩⟩,⟨⟨Z1108,Z4688,Z1108,Z1108⟩,⟨Z1801,Z5737,Z1801,Z1801⟩,⟨Z2769,(R Z6713 u7 7),Z2769,Z2769⟩,⟨Z3619,(R (R (R Z7811 u64 64) u104 104) u128 128),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3674,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1144,Z5091,Z1144,Z1144⟩,⟨(R Z1843 u44 44),Z5773,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u39 Z2795 39),Z6770,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R u8 Z249 8),Z3868,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1324,Z5437,Z1324,Z1324⟩,⟨Z2133,(R Z6032 u7 7),Z2133,Z2133⟩,⟨Z2982,(R Z6993 u104 104),Z2982,Z2982⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4386,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u84 Z1450 84),Z5545,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u49 Z2499 49),Z6250,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u108 Z3094 108),(R Z7249 u104 104),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u84 Z970 84),Z4555,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 Z1583 93),Z5659,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2650 u20 20),Z6534,(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3460,(R (R Z7677 u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1191,Z5120,Z1191,Z1191⟩,⟨(R u45 Z1880 45),Z5804,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2837 u103 103),(R Z6840 u104 104),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z297 u72 72),Z4131,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1351,Z5462,Z1351,Z1351⟩,⟨(R u108 Z2176 108),Z6092,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2999,(R Z7095 u7 7),Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4434,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1487 93),Z5576,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2521 113),Z6350,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3183,Z7332,Z3183,Z3183⟩⟩,⟨⟨(R u84 Z1026 84),Z4595,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u80 Z1646 80),Z5690,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u84 Z2672 84),Z6592,(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨Z3527,(R (R Z7726 u64 64) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3774,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u8 Z1211 8),Z5151,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1956,Z5857,Z1956,Z1956⟩,⟨Z2870,(R Z6888 u7 7),Z2870,Z2870⟩⟩,⟨⟨(R (R u8 (R Z378 u7 7) 8) u16 16),Z4164,(R (R u8 (R Z378 u7 7) 8) u16 16),(R (R u8 (R Z378 u7 7) 8) u16 16)⟩,⟨Z1388,Z5490,Z1388,Z1388⟩,⟨(R u108 Z2225 108),(R Z6136 u7 7),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3033,(R Z7128 u7 7),Z3033,Z3033⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z4471,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1504 29),Z5604,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2553 113),Z6432,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3319,(R (R Z7369 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z1042,Z4663,Z1042,Z1042⟩,⟨Z1737,Z5715,Z1737,Z1737⟩,⟨Z2748,(R (R Z6672 u64 64) u128 128),Z2748,Z2748⟩,⟨Z3578,(R Z7770 u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z139,Z3832,Z139,Z139⟩,⟨(R Z1251 u72 72),Z5182,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u39 Z2031 39),Z5980,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2942,Z6912,Z2942,Z2942⟩⟩,⟨⟨Z502,Z4334,Z502,Z502⟩,⟨Z1414,Z5518,Z1414,Z1414⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6188,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3052,Z7179,Z3052,Z3052⟩⟩,⟨⟨(R u84 Z923 84),Z4518,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1535 93),Z5634,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2591 49),Z6478,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3395,(R Z7589 u104 104),Z3395,Z3395⟩⟩,⟨⟨Z1118,Z4710,Z1118,Z1118⟩,⟨Z1815,Z5742,Z1815,Z1815⟩,⟨Z2773,(R Z6736 u7 7),Z2773,Z2773⟩,⟨Z3635,(R (R Z7836 u64 64) u128 128),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3680,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1148,Z5096,Z1148,Z1148⟩,⟨Z1848,Z5778,Z1848,Z1848⟩,⟨(R u39 Z2803 39),Z6809,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u8 Z263 8),Z3876,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1330,Z5443,Z1330,Z1330⟩,⟨Z2153,Z6048,Z2153,Z2153⟩,⟨Z2987,(R (R (R Z7015 u64 64) u104 104) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4406,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R Z1462 u76 76),Z5550,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u113 Z2508 113),Z6260,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7257 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z980,Z4566,Z980,Z980⟩,⟨(R Z1604 u79 79),Z5663,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R Z2654 u20 20),Z6548,(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3465,(R (R Z7687 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1195,Z5125,Z1195,Z1195⟩,⟨Z1924,Z5812,Z1924,Z1924⟩,⟨Z2841,Z6850,Z2841,Z2841⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4138,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1356,Z5467,Z1356,Z1356⟩,⟨(R Z2187 u110 110),(R Z6102 u7 7),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3005,(R Z7107 u7 7),Z3005,Z3005⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4446,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1491 93),Z5584,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2525 49),Z6362,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R (R Z3208 u110 110) u128 128),(R (R Z7342 u64 64) u128 128),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R u84 Z1030 84),Z4607,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5696,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2682 49),(R Z6606 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3536,Z7739,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3797,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u8 Z1221 8),Z5156,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R (R Z1971 u104 104) u110 110),Z5861,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R Z2888 u128 128),(R (R Z6893 u7 7) u104 104),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u65 Z440 65),Z4178,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,Z5496,Z1394,Z1394⟩,⟨(R u108 Z2270 108),(R Z6154 u7 7),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3038,(R (R Z7137 u7 7) u104 104),Z3038,Z3038⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4491,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1508 29),Z5608,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2557 113),(R (R Z6446 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3331,(R (R (R Z7376 u64 64) u104 104) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u93 Z1076 93),Z4671,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1760,Z5721,Z1760,Z1760⟩,⟨Z2754,(R (R Z6688 u64 64) u128 128),Z2754,Z2754⟩,⟨Z3596,(R (R (R Z7775 u64 64) u104 104) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3849,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u29 Z1267 29),Z5190,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u39 (R u8 Z2037 8) 39),Z5992,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨Z2953,Z6923,Z2953,Z2953⟩⟩,⟨⟨(R Z508 u76 76),Z4347,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1420,Z5528,Z1420,Z1420⟩,⟨(R u109 Z2325 109),Z6200,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3067,Z7206,Z3067,Z3067⟩⟩,⟨⟨Z927,Z4529,Z927,Z927⟩,⟨(R u29 Z1554 29),Z5640,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2605 113),(R (R Z6490 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3403,(R (R Z7604 u64 64) u128 128),Z3403,Z3403⟩⟩,⟨⟨Z1128,Z4718,Z1128,Z1128⟩,⟨Z1821,Z5750,Z1821,Z1821⟩,⟨Z2777,(R (R Z6740 u7 7) u104 104),Z2777,Z2777⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3707,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1170,Z5101,Z1170,Z1170⟩,⟨(R u108 Z1858 108),Z5786,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2818,(R Z6821 u104 104),Z2818,Z2818⟩⟩,⟨⟨Z283,Z3880,Z283,Z283⟩,⟨Z1341,Z5450,Z1341,Z1341⟩,⟨(R Z2158 u44 44),Z6060,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2991,(R Z7047 u7 7),Z2991,Z2991⟩⟩,⟨⟨(R u12 Z573 12),Z4414,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1473 29),Z5557,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2512 113),Z6272,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7266 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u84 Z1018 84),Z4575,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1628 u64 64),Z5670,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u84 Z2663 84),Z6564,(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3493,(R (R Z7696 u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3741,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1199,Z5135,Z1199,Z1199⟩,⟨Z1940,Z5816,Z1940,Z1940⟩,⟨Z2852,(R Z6859 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4150,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1360,Z5472,Z1360,Z1360⟩,⟨(R (R Z2211 u44 44) u47 47),(R Z6114 u7 7),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z3018,(R (R (R Z7117 u7 7) u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨(R u80 Z711 80),Z4458,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1496 93),Z5588,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2529 49),Z6404,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7351,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u84 Z1034 84),Z4614,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5704,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2714 113),(R Z6620 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3546,(R Z7744 u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3811,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1231,Z5162,Z1231,Z1231⟩,⟨(R u39 Z1978 39),Z5871,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R (R Z2892 u104 104) u128 128),(R (R (R Z6900 u7 7) u64 64) u128 128),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨Z455,Z4184,Z455,Z455⟩,⟨Z1406,Z5504,Z1406,Z1406⟩,⟨(R u112 (R u108 Z2279 108) 112),(R (R (R Z6166 u7 7) u64 64) u128 128),(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,⟨Z3044,(R (R Z7150 u7 7) u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4503,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1527 93),Z5614,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2576 49),Z6456,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3339,(R (R Z7397 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z1091,Z4683,Z1091,Z1091⟩,⟨Z1765,Z5732,Z1765,Z1765⟩,⟨Z2762,Z6704,Z2762,Z2762⟩,⟨Z3615,(R (R Z7796 u64 64) u128 128),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3857,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1292 93),Z5425,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2049 8),Z6008,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2962,(R (R Z6970 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u12 Z515 12),Z4362,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u12 Z1429 12),Z5535,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2335 45),Z6224,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3077 u44 44) u64 64),(R Z7230 u104 104),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R Z957 u20 20),Z4539,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1564 29),Z5648,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2615 113),(R Z6504 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3437,Z7640,Z3437,Z3437⟩⟩,⟨⟨Z1134,Z4726,Z1134,Z1134⟩,⟨Z1828,Z5755,Z1828,Z1828⟩,⟨Z2781,Z6751,Z2781,Z2781⟩,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3660,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1141,Z5088,Z1141,Z1141⟩,⟨(R Z1839 u44 44),Z5768,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2786,(R (R Z6763 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z239 65),Z3862,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1321,Z5432,Z1321,Z1321⟩,⟨(R u109 Z2121 109),(R (R Z6026 u64 64) u128 128),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2976,(R Z6984 u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z531 15),Z4378,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u84 Z1444 84),Z5541,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u49 Z2490 49),Z6242,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u108 Z3086 108),Z7245,(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨(R u84 Z967 84),Z4548,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5653,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨Z2633,Z6528,Z2633,Z2633⟩,⟨Z3455,(R Z7652 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3715,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1180,Z5114,Z1180,Z1180⟩,⟨Z1871,Z5799,Z1871,Z1871⟩,⟨(R Z2834 u103 103),Z6833,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z294 u72 72),Z3885,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1348,Z5458,Z1348,Z1348⟩,⟨(R u108 Z2165 108),(R Z6072 u104 104),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2996,(R (R Z7060 u7 7) u104 104),Z2996,Z2996⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4430,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u93 Z1484 93),Z5573,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2517 113),Z6288,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3180 u64 64),Z7320,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u84 Z1023 84),Z4587,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u80 Z1638 80),Z5678,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u84 Z2669 84),Z6580,(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3503,(R Z7708 u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3769,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1205,Z5147,Z1205,Z1205⟩,⟨Z1948,Z5849,Z1948,Z1948⟩,⟨(R Z2865 u64 64),(R (R Z6883 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R u8 (R Z374 u7 7) 8) u16 16),Z4156,(R (R u8 (R Z374 u7 7) 8) u16 16),(R (R u8 (R Z374 u7 7) 8) u16 16)⟩,⟨Z1380,Z5479,Z1380,Z1380⟩,⟨(R u108 Z2219 108),(R Z6130 u7 7),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3030,(R Z7124 u7 7),Z3030,Z3030⟩⟩,⟨⟨(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47),Z4466,(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47),(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 Z1501 29),Z5598,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2550 113),(R Z6418 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R (R Z3260 u111 111) u128 128),(R (R Z7361 u64 64) u128 128),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R u84 Z1039 84),Z4651,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1723,Z5711,Z1723,Z1723⟩,⟨Z2734,Z6660,Z2734,Z2734⟩,⟨Z3572,(R (R Z7758 u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3828,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1240 84),Z5179,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u39 (R Z2000 u7 7) 39),Z5964,(R u39 (R Z2000 u7 7) 39),(R u39 (R Z2000 u7 7) 39)⟩,⟨(R u113 Z2933 113),Z6908,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z475 12),Z4326,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1411,Z5511,Z1411,Z1411⟩,⟨(R u45 Z2298 45),Z6180,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3049,(R (R (R Z7171 u7 7) u64 64) u128 128),Z3049,Z3049⟩⟩,⟨⟨(R u84 Z920 84),Z4514,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1532 93),Z5621,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2588 49),Z6470,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3392,Z7567,Z3392,Z3392⟩⟩,⟨⟨Z1111,Z4690,Z1111,Z1111⟩,⟨(R Z1812 u103 103),Z5739,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2770,Z6720,Z2770,Z2770⟩,⟨Z3620,(R (R (R Z7814 u64 64) u104 104) u128 128),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3675,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1145,Z5092,Z1145,Z1145⟩,⟨(R Z1844 u44 44),Z5775,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2796,(R Z6771 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u8 Z258 8),Z3873,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1327,Z5439,Z1327,Z1327⟩,⟨Z2136,Z6034,Z2136,Z2136⟩,⟨Z2983,(R (R Z7000 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4394,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1452,Z5547,Z1452,Z1452⟩,⟨(R u49 Z2505 49),Z6252,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u108 Z3098 108),Z7251,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨(R u84 Z971 84),Z4556,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u93 Z1590 93),Z5660,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2651 u20 20),Z6536,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3462,Z7678,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3721,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1192,Z5121,Z1192,Z1192⟩,⟨(R u109 Z1905 109),Z5805,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2838 u103 103),Z6842,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z298,Z4132,Z298,Z298⟩,⟨Z1353,Z5463,Z1353,Z1353⟩,⟨(R u108 Z2177 108),Z6096,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3002,(R Z7096 u7 7),Z3002,Z3002⟩⟩,⟨⟨Z671,Z4442,Z671,Z671⟩,⟨(R u93 Z1488 93),Z5581,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2522,Z6354,Z2522,Z2522⟩,⟨Z3202,(R Z7335 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u84 Z1027 84),Z4596,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u80 Z1649 80),Z5692,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u84 Z2673 84),Z6596,(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3528,(R (R Z7731 u64 64) u128 128),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u8 Z1215 8),Z5153,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1957,Z5858,Z1957,Z1957⟩,⟨Z2873,(R Z6889 u7 7),Z2873,Z2873⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4167,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1390,Z5492,Z1390,Z1390⟩,⟨Z2235,(R (R Z6138 u7 7) u104 104),Z2235,Z2235⟩,⟨Z3034,(R (R Z7129 u7 7) u104 104),Z3034,Z3034⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4476,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1505 29),Z5605,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2554 113),Z6436,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3320,(R Z7371 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u29 Z1044 29),Z4666,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1750,Z5716,Z1750,Z1750⟩,⟨Z2749,Z6676,Z2749,Z2749⟩,⟨Z3589,(R Z7771 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3842,Z141,Z141⟩,⟨Z1254,Z5187,Z1254,Z1254⟩,⟨(R u39 Z2033 39),Z5982,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2946,Z6915,Z2946,Z2946⟩⟩,⟨⟨Z504,Z4335,Z504,Z504⟩,⟨(R u12 Z1416 12),Z5519,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2322 109),Z6192,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3054,(R Z7180 u104 104),Z3054,Z3054⟩⟩,⟨⟨(R u84 Z924 84),Z4519,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1536 93),Z5635,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2602 113),Z6480,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3397,(R (R Z7596 u64 64) u128 128),Z3397,Z3397⟩⟩,⟨⟨Z1119,Z4711,Z1119,Z1119⟩,⟨(R Z1817 u103 103),Z5747,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2774,(R Z6737 u7 7),Z2774,Z2774⟩,⟨Z3637,(R (R Z7841 u64 64) u128 128),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3682,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1149,Z5098,Z1149,Z1149⟩,⟨(R u108 Z1852 108),Z5783,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u39 Z2807 39),(R Z6810 u104 104),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z267,Z3877,Z267,Z267⟩,⟨Z1335,Z5444,Z1335,Z1335⟩,⟨Z2154,Z6052,Z2154,Z2154⟩,⟨Z2988,(R (R Z7026 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R Z564 u79 79),Z4408,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1468 29),Z5553,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2509 113),(R Z6262 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7259,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z988,Z4567,Z988,Z988⟩,⟨Z1606,Z5666,Z1606,Z1606⟩,⟨Z2659,Z6552,Z2659,Z2659⟩,⟨Z3467,(R Z7689 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1196,Z5128,Z1196,Z1196⟩,⟨Z1930,Z5813,Z1930,Z1930⟩,⟨Z2844,(R (R Z6855 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4142,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1357,Z5469,Z1357,Z1357⟩,⟨Z2189,(R Z6104 u7 7),Z2189,Z2189⟩,⟨Z3006,(R (R Z7110 u7 7) u104 104),Z3006,Z3006⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4447,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1492 93),Z5585,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2526 49),Z6384,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3209 u110 110),Z7344,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u84 Z1031 84),Z4608,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5697,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2705,(R Z6612 u104 104),Z2705,Z2705⟩,⟨Z3538,(R (R Z7740 u64 64) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1223 u20 20),Z5158,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5862,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R Z2889 u104 104),(R Z6895 u7 7),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u65 Z446 65),Z4179,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,Z5497,Z1395,Z1395⟩,⟨(R u108 Z2271 108),(R Z6156 u7 7),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3041,(R (R (R Z7144 u7 7) u64 64) u128 128),Z3041,Z3041⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4492,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1509 29),Z5610,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2558 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3333,(R (R Z7387 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨(R u93 Z1077 93),Z4677,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1761,Z5722,Z1761,Z1761⟩,⟨Z2755,Z6692,Z2755,Z2755⟩,⟨Z3602,Z7785,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3852,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 Z1281 93),Z5191,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 (R u8 Z2040 8) 39),Z5996,(R u39 (R u8 Z2040 8) 39),(R u39 (R u8 Z2040 8) 39)⟩,⟨Z2956,(R Z6924 u104 104),Z2956,Z2956⟩⟩,⟨⟨(R Z509 u76 76),Z4354,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u12 Z1423 12),Z5529,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u109 Z2326 109),Z6212,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3073 u44 44) u64 64),Z7212,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z929,Z4530,Z929,Z929⟩,⟨(R u29 Z1555 29),Z5641,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2612 113),(R (R Z6492 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3432,(R (R (R Z7611 u64 64) u104 104) u128 128),Z3432,Z3432⟩⟩,⟨⟨Z1131,Z4722,Z1131,Z1131⟩,⟨Z1822,Z5751,Z1822,Z1822⟩,⟨Z2778,(R Z6745 u7 7),Z2778,Z2778⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3708,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1172 u7 7),Z5105,(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨(R u108 Z1859 108),Z5787,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2820,(R (R Z6828 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨Z290,Z3881,Z290,Z290⟩,⟨Z1342,Z5451,Z1342,Z1342⟩,⟨(R Z2159 u44 44),Z6062,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2992,(R (R (R Z7052 u7 7) u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨(R u12 Z579 12),Z4418,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1474 29),Z5558,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2513 113),Z6276,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7271 u64 64) u104 104) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z1019 84),Z4579,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5671,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u84 Z2664 84),(R (R Z6566 u64 64) u128 128),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3495,(R Z7697 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1200,Z5137,Z1200,Z1200⟩,⟨Z1943,Z5839,Z1943,Z1943⟩,⟨Z2853,(R Z6860 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u8 Z365 8),Z4151,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1362,Z5474,Z1362,Z1362⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6120 u7 7),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3023,(R Z7118 u7 7),Z3023,Z3023⟩⟩,⟨⟨(R Z722 u110 110),Z4459,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u93 Z1497 93),Z5589,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2530 49),Z6408,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3237 u47 47),(R (R Z7352 u64 64) u128 128),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u84 Z1035 84),Z4615,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5705,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2719 113),(R Z6624 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3547,(R Z7745 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1232 84),Z5172,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u39 Z1983 39),Z5872,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u49 Z2895 49),Z6903,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z459,Z4187,Z459,Z459⟩,⟨Z1407,Z5505,Z1407,Z1407⟩,⟨(R u112 (R u108 Z2280 108) 112),(R (R (R Z6167 u7 7) u64 64) u128 128),(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3045,(R (R (R (R Z7151 u7 7) u64 64) u104 104) u128 128),Z3045,Z3045⟩⟩,⟨⟨Z883,Z4504,Z883,Z883⟩,⟨(R u93 Z1528 93),Z5615,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2577 49),Z6458,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3341,(R (R Z7511 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z1095,Z4684,Z1095,Z1095⟩,⟨(R u39 Z1770 39),Z5734,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2763,(R (R Z6706 u64 64) u128 128),Z2763,Z2763⟩,⟨Z3616,(R Z7805 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3858,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1293 93),Z5427,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,Z6012,Z2083,Z2083⟩,⟨Z2965,Z6971,Z2965,Z2965⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4363,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u12 Z1432 12),Z5536,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2336 45),Z6228,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R Z3078 u44 44) u64 64),Z7235,(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R Z958 u20 20),Z4542,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5649,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2616 113),Z6512,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3439,Z7641,Z3439,Z3439⟩⟩,⟨⟨Z1137,Z4727,Z1137,Z1137⟩,⟨Z1830,Z5757,Z1830,Z1830⟩,⟨Z2782,Z6754,Z2782,Z2782⟩,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3671,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1142,Z5089,Z1142,Z1142⟩,⟨(R Z1840 u44 44),Z5770,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2787,Z6766,Z2787,Z2787⟩⟩,⟨⟨Z244,Z3864,Z244,Z244⟩,⟨Z1322,Z5433,Z1322,Z1322⟩,⟨(R u109 Z2122 109),(R (R Z6028 u64 64) u128 128),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2978,Z6987,Z2978,Z2978⟩⟩,⟨⟨Z554,Z4379,Z554,Z554⟩,⟨Z1446,Z5542,Z1446,Z1446⟩,⟨(R u49 Z2495 49),Z6244,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u108 Z3088 108),(R (R Z7247 u64 64) u128 128),(R u108 Z3088 108),(R u108 Z3088 108)⟩⟩,⟨⟨(R u84 Z968 84),Z4550,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1580 93),Z5656,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2639,(R (R Z6530 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3456,(R (R Z7659 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1184,Z5117,Z1184,Z1184⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5801,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2835,(R (R Z6838 u64 64) u128 128),Z2835,Z2835⟩⟩,⟨⟨(R Z295 u72 72),Z3886,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1349,Z5460,Z1349,Z1349⟩,⟨(R u108 Z2166 108),Z6084,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2997,(R (R (R Z7067 u7 7) u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4431,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1485 93),Z5574,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2518 113),(R (R Z6290 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3181 u64 64),Z7323,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u84 Z1024 84),Z4588,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u80 Z1640 80),Z5679,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u84 Z2670 84),Z6584,(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3505,(R (R (R Z7711 u64 64) u104 104) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3771,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u8 Z1209 8),Z5148,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1949,Z5851,Z1949,Z1949⟩,⟨(R Z2866 u64 64),(R Z6885 u7 7),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R u8 (R Z375 u7 7) 8) u16 16),Z4162,(R (R u8 (R Z375 u7 7) 8) u16 16),(R (R u8 (R Z375 u7 7) 8) u16 16)⟩,⟨Z1381,Z5480,Z1381,Z1381⟩,⟨(R u108 Z2223 108),(R Z6132 u7 7),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3031,(R Z7125 u7 7),Z3031,Z3031⟩⟩,⟨⟨(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),Z4468,(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47)⟩,⟨(R u29 Z1502 29),Z5601,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2551 113),(R Z6420 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R (R Z3261 u111 111) u128 128),(R Z7362 u104 104),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨(R u84 Z1040 84),Z4659,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1735,Z5713,Z1735,Z1735⟩,⟨Z2742,Z6668,Z2742,Z2742⟩,⟨Z3574,(R (R Z7767 u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3829,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1242,Z5180,Z1242,Z1242⟩,⟨(R (R u39 (R Z2001 u7 7) 39) u47 47),Z5966,(R (R u39 (R Z2001 u7 7) 39) u47 47),(R (R u39 (R Z2001 u7 7) 39) u47 47)⟩,⟨(R u113 Z2934 113),(R Z6909 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z478,Z4330,Z478,Z478⟩,⟨Z1412,Z5515,Z1412,Z1412⟩,⟨(R u45 Z2299 45),Z6182,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3050,(R (R (R Z7172 u7 7) u64 64) u128 128),Z3050,Z3050⟩⟩,⟨⟨(R u84 Z921 84),Z4515,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1533 93),Z5622,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2589 49),Z6472,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3393,Z7576,Z3393,Z3393⟩⟩,⟨⟨Z1114,Z4691,Z1114,Z1114⟩,⟨(R Z1813 u103 103),Z5740,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2771,(R Z6723 u104 104),Z2771,Z2771⟩,⟨Z3632,(R (R (R Z7816 u64 64) u104 104) u128 128),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3677,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1146,Z5093,Z1146,Z1146⟩,⟨(R u108 Z1846 108),Z5776,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u39 Z2797 39),Z6773,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R u8 Z261 8),Z3874,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1328,Z5440,Z1328,Z1328⟩,⟨Z2144,Z6036,Z2144,Z2144⟩,⟨Z2984,(R (R Z7008 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4398,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u84 Z1454 84),Z5548,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u113 Z2506 113),Z6256,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3100 u128 128),Z7254,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u84 Z972 84),Z4562,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u93 Z1592 93),Z5661,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2652 u20 20),(R Z6538 u104 104),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3463,(R (R Z7681 u64 64) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1193,Z5123,Z1193,Z1193⟩,⟨(R u109 Z1906 109),Z5806,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2839 u103 103),(R (R Z6847 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z299 u72 72),Z4134,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1354,Z5464,Z1354,Z1354⟩,⟨(R u108 Z2178 108),(R (R Z6098 u64 64) u128 128),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3003,(R (R Z7099 u7 7) u104 104),Z3003,Z3003⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4443,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1489 93),Z5582,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2523 49),Z6356,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R (R Z3205 u110 110) u128 128),Z7337,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u84 Z1028 84),Z4599,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1654 u128 128),Z5694,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u84 Z2674 84),(R (R Z6598 u64 64) u128 128),(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3531,(R Z7733 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3794,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1216,Z5154,Z1216,Z1216⟩,⟨Z1960,Z5859,Z1960,Z1960⟩,⟨Z2879,(R Z6890 u7 7),Z2879,Z2879⟩⟩,⟨⟨(R Z429 u13 13),Z4174,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1391,Z5493,Z1391,Z1391⟩,⟨(R Z2241 u111 111),(R (R Z6140 u7 7) u104 104),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3035,(R Z7133 u7 7),Z3035,Z3035⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4487,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1506 29),Z5606,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2555 113),Z6440,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3325,(R Z7374 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u29 Z1051 29),Z4667,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1755,Z5718,Z1755,Z1755⟩,⟨Z2750,Z6680,Z2750,Z2750⟩,⟨Z3591,(R Z7772 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3843,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u29 Z1255 29),Z5188,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 (R u8 Z2034 8) 39),Z5988,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨Z2949,(R (R Z6916 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R Z506 u76 76),Z4342,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1417,Z5522,Z1417,Z1417⟩,⟨(R u109 Z2323 109),Z6196,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3056,Z7185,Z3056,Z3056⟩⟩,⟨⟨(R u84 Z925 84),Z4526,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1552,Z5637,Z1552,Z1552⟩,⟨(R u113 Z2603 113),Z6484,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3399,(R Z7597 u104 104),Z3399,Z3399⟩⟩,⟨⟨Z1121,Z4714,Z1121,Z1121⟩,⟨Z1818,Z5748,Z1818,Z1818⟩,⟨Z2775,(R Z6738 u7 7),Z2775,Z2775⟩,⟨Z3639,(R (R Z7848 u64 64) u128 128),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3684,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1155,Z5099,Z1155,Z1155⟩,⟨(R u108 Z1853 108),Z5784,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2815,(R (R Z6817 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z281,Z3878,Z281,Z281⟩,⟨Z1336,Z5445,Z1336,Z1336⟩,⟨Z2156,Z6054,Z2156,Z2156⟩,⟨Z2989,(R Z7037 u7 7),Z2989,Z2989⟩⟩,⟨⟨(R u12 Z567 12),Z4410,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1469 29),Z5555,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2510 113),(R Z6264 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7262,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u84 Z1016 84),Z4568,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1617,Z5668,Z1617,Z1617⟩,⟨Z2660,Z6556,Z2660,Z2660⟩,⟨Z3488,Z7691,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3737,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1197,Z5132,Z1197,Z1197⟩,⟨Z1936,Z5814,Z1936,Z1936⟩,⟨Z2846,(R Z6857 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4146,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1358,Z5470,Z1358,Z1358⟩,⟨Z2209,(R Z6106 u7 7),Z2209,Z2209⟩,⟨Z3009,(R Z7115 u7 7),Z3009,Z3009⟩⟩,⟨⟨(R u80 Z708 80),Z4448,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1493 93),Z5586,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2527 49),Z6392,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3211,(R Z7345 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u84 Z1032 84),Z4610,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5702,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2708 113),(R Z6614 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3540,(R Z7742 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3800,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1228 84),Z5159,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R (R Z1974 u104 104) u110 110),Z5869,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R Z2890 u104 104) u128 128),(R Z6897 u7 7),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z447 65),Z4182,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1396,Z5498,Z1396,Z1396⟩,⟨(R u112 (R u108 Z2273 108) 112),(R Z6160 u7 7),(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,⟨Z3042,(R (R Z7147 u7 7) u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4498,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1510 29),Z5611,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2574,Z6452,Z2574,Z2574⟩,⟨Z3335,(R (R Z7394 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R u93 Z1082 93),Z4678,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1762,Z5723,Z1762,Z1762⟩,⟨Z2756,Z6696,Z2756,Z2756⟩,⟨Z3613,(R (R Z7786 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3854,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1286 93),Z5421,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2043 8),(R Z5998 u104 104),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2958,(R (R Z6931 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R Z511 u76 76),Z4355,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u12 Z1425 12),Z5531,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z6216,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨(R Z3074 u64 64),Z7218,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z934,Z4531,Z934,Z934⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5642,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2613 113),Z6496,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3433,(R (R Z7631 u64 64) u128 128),Z3433,Z3433⟩⟩,⟨⟨Z1132,Z4723,Z1132,Z1132⟩,⟨Z1824,Z5752,Z1824,Z1824⟩,⟨Z2779,(R (R (R Z6747 u7 7) u64 64) u128 128),Z2779,Z2779⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3710,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1173 u7 7),Z5109,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z1860,Z5788,Z1860,Z1860⟩,⟨Z2822,Z6829,Z2822,Z2822⟩⟩,⟨⟨Z291,Z3882,Z291,Z291⟩,⟨Z1343,Z5452,Z1343,Z1343⟩,⟨(R Z2160 u44 44),Z6064,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2993,(R Z7056 u7 7),Z2993,Z2993⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4420,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1476 29),Z5566,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2514 113),Z6280,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7282 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z1020 84),Z4580,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5674,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2665,(R (R Z6568 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3496,(R (R Z7704 u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1201,Z5138,Z1201,Z1201⟩,⟨Z1945,Z5842,Z1945,Z1945⟩,⟨Z2856,(R (R (R Z6862 u64 64) u104 104) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u8 Z366 8),Z4152,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1368,Z5475,Z1368,Z1368⟩,⟨(R Z2215 u47 47),(R Z6122 u7 7),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3026,(R Z7119 u7 7),Z3026,Z3026⟩⟩,⟨⟨(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16),Z4460,(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16),(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16)⟩,⟨(R u93 Z1498 93),Z5592,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2531 49),Z6412,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3255,Z7353,Z3255,Z3255⟩⟩,⟨⟨(R u84 Z1036 84),Z4616,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5706,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2720 113),(R (R (R Z6626 u64 64) u104 104) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3564,(R Z7746 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1234 84),Z5174,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u39 Z1989 39),(R Z5883 u7 7),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2921 113),Z6904,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z460 12),Z4314,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1408,Z5506,Z1408,Z1408⟩,⟨(R u108 Z2282 108),(R (R (R Z6168 u7 7) u64 64) u128 128),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3046,(R (R (R Z7162 u7 7) u64 64) u128 128),Z3046,Z3046⟩⟩,⟨⟨(R Z906 u20 20),Z4506,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1529 93),Z5616,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2578 49),Z6460,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3361,(R (R Z7521 u64 64) u128 128),Z3361,Z3361⟩⟩,⟨⟨Z1096,Z4686,Z1096,Z1096⟩,⟨(R u39 Z1783 39),Z5735,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨Z2764,(R (R Z6708 u64 64) u128 128),Z2764,Z2764⟩,⟨Z3617,(R Z7806 u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3859,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1299 93),Z5428,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2084 45),Z6016,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2968,Z6980,Z2968,Z2968⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4366,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1440,Z5538,Z1440,Z1440⟩,⟨(R u45 Z2337 45),(R (R Z6230 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3080,(R (R Z7237 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨(R Z959 u20 20),Z4543,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1566 29),Z5650,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2617 113),Z6516,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3451,(R (R Z7642 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z1138,Z4730,Z1138,Z1138⟩,⟨Z1831,Z5758,Z1831,Z1831⟩,⟨Z2783,Z6755,Z2783,Z2783⟩,Z3654⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33012 ok33012)
